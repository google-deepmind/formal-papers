module

public import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Cumulants
public import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.Edgeworth

import PaperLib.Probability.CentralLimitTheorem.LatticeEdgeworth.LogCharacteristic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Outer-Frequency, Tail, and Weighted `L¹` Fourier Approximations for Lattice Edgeworth CLT

This module completes the Fourier-analytic estimates for the Bhattacharya–Ranga Rao quantitative
lattice Edgeworth local central limit theorem:

1. Iterated derivative norm bounds `ProbabilityTheory.norm_iteratedDeriv_pow_le` for `f ^ n` on
   sub-unit regions `‖f t‖ ≤ ρ ≤ 1`.
2. Exponential tail decay `ProbabilityTheory.tendsto_edgeworthCharFun_tail` for derivatives of
   `edgeworthCharFun γ s n` outside `[-ε √n, ε √n]`.
3. Truncated-exponential-to-Edgeworth inner comparison
   `ProbabilityTheory.exists_radius_cumulantExp_sub_edgeworthCharFun_tendsto`.
4. Full `n ^ ((s - 2) / 2)` weighted `L¹` characteristic convergence
   `ProbabilityTheory.tendsto_lattice_edgeworth_fourier_l1` combining the inner cumulant
   comparison, Edgeworth polynomial congruence modulo `Y ^ (s - 1)`, maximal-span outer
   contraction on `ε √n ≤ |u| ≤ π √n / h`, and Gaussian tail decay.

## References

* Zhen Fu, Jiange Li, *Central limit theorem in Rényi divergence for lattice random variables*,
  arXiv:2608.16144 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Nat Topology

namespace ProbabilityTheory

/-! ### 1. Iterated Derivatives of Powers and Exponential Remainders -/

private lemma choose_mul_factorial_le (m k : ℕ) (hk : k ≤ m) :
    (m.choose k : ℝ) * (k.factorial : ℝ) ≤ (m.factorial : ℝ) := by
  have hEq : m.choose k * k ! * (m - k)! = m ! :=
    Nat.choose_mul_factorial_mul_factorial hk
  have hreal : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
      (m.factorial : ℝ) := by exact_mod_cast hEq
  calc (m.choose k : ℝ) * (k.factorial : ℝ)
      ≤ (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos (m - k))
    _ = (m.factorial : ℝ) := hreal

/-- Iterated derivative norm bound for `f ^ n` when `m ≤ n`, `0 ≤ ρ ≤ 1`, `‖f t‖ ≤ ρ`, and all
derivatives of `f` of order `1 ≤ k ≤ m` at `t` have norm at most `B`. -/
theorem norm_iteratedDeriv_pow_le {m n : ℕ} (hmn : m ≤ n) {f : ℝ → ℂ} {t ρ B : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hB : 0 ≤ B) (hf : ContDiffAt ℝ m f t)
    (hft : ‖f t‖ ≤ ρ) (hder : ∀ k ∈ Finset.Icc 1 m, ‖iteratedDeriv k f t‖ ≤ B) :
    ‖iteratedDeriv m (fun y : ℝ ↦ f y ^ n) t‖ ≤
      (m.factorial : ℝ) * (n : ℝ) ^ m * (1 + B) ^ m * ρ ^ (n - m) := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    cases m with
    | zero =>
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one,
        Nat.sub_zero, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hft n
    | succ m =>
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt (by omega : 0 < n))
      have h1B : 1 ≤ 1 + B := by linarith
      have hderiv_ev : deriv (fun y : ℝ ↦ f y ^ (n' + 1)) =ᶠ[𝓝 t]
          fun y ↦ ((n' + 1 : ℕ) : ℂ) * (f y ^ n' * deriv f y) := by
        filter_upwards [hf.eventually (by simp)] with y hy
        have hdf : HasDerivAt f (deriv f y) y := (hy.differentiableAt (by simp)).hasDerivAt
        change deriv (f ^ (n' + 1)) y = _
        rw [(hdf.pow (n' + 1)).deriv]
        push_cast
        ring
      have hpow_cd : ContDiffAt ℝ m (fun y ↦ f y ^ n') t :=
        (hf.of_le (by exact_mod_cast Nat.le_succ m)).pow n'
      have hder_cd : ContDiffAt ℝ m (deriv f) t :=
        ContDiffAt.derivWithin hf (m := (m : WithTop ℕ∞)) (by simp)
      have hleib := iteratedDeriv_fun_mul (n := m) hpow_cd hder_cd
      have hconst : iteratedDeriv m (fun y ↦ ((n' + 1 : ℕ) : ℂ) * (f y ^ n' * deriv f y)) t =
          ((n' + 1 : ℕ) : ℂ) * iteratedDeriv m (fun y ↦ f y ^ n' * deriv f y) t :=
        iteratedDeriv_const_mul_field ((n' + 1 : ℕ) : ℂ) (fun y ↦ f y ^ n' * deriv f y)
      rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq m, hconst, hleib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.range (m + 1),
          ‖((n' + 1 : ℕ) : ℂ) * ((m.choose k : ℂ) * iteratedDeriv k (fun y ↦ f y ^ n') t *
              iteratedDeriv (m - k) (deriv f) t)‖ ≤
            (m.factorial : ℝ) * ((n' + 1 : ℕ) : ℝ) ^ (m + 1) * (1 + B) ^ (m + 1) *
              ρ ^ (n' + 1 - (m + 1)) := by
        intro k hk
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hih := ih k (Nat.lt_succ_of_le hk_le) (by omega : k ≤ n')
          (hf.of_le (by exact_mod_cast (by omega : k ≤ m + 1)))
          (fun j hj ↦ hder j (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (by omega)⟩))
        have hder_k : ‖iteratedDeriv (m - k) (deriv f) t‖ ≤ 1 + B := by
          rw [← iteratedDeriv_succ']
          exact (hder (m - k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩)).trans
            (by linarith)
        have hρ_pow : ρ ^ (n' - k) ≤ ρ ^ (n' + 1 - (m + 1)) := by
          rw [show n' + 1 - (m + 1) = n' - m by omega]
          exact pow_le_pow_of_le_one hρ₀ hρ₁ (Nat.sub_le_sub_left hk_le n')
        have hn_pow : (n' : ℝ) ^ k ≤ ((n' + 1 : ℕ) : ℝ) ^ m := by
          have h1 : (n' : ℝ) ^ k ≤ ((n' + 1 : ℕ) : ℝ) ^ k := by
            gcongr; exact_mod_cast Nat.le_succ n'
          have h2 : ((n' + 1 : ℕ) : ℝ) ^ k ≤ ((n' + 1 : ℕ) : ℝ) ^ m :=
            pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos n') hk_le
          exact h1.trans h2
        have h1B_pow : (1 + B) ^ k * (1 + B) ≤ (1 + B) ^ (m + 1) := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ h1B (by omega)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
        calc ((n' + 1 : ℕ) : ℝ) * ((m.choose k : ℝ) *
              ‖iteratedDeriv k (fun y ↦ f y ^ n') t‖ * ‖iteratedDeriv (m - k) (deriv f) t‖)
            ≤ ((n' + 1 : ℕ) : ℝ) * ((m.choose k : ℝ) *
                ((k.factorial : ℝ) * (n' : ℝ) ^ k * (1 + B) ^ k * ρ ^ (n' - k)) * (1 + B)) := by
              gcongr
          _ = ((m.choose k : ℝ) * (k.factorial : ℝ)) * (((n' + 1 : ℕ) : ℝ) * (n' : ℝ) ^ k) *
                ((1 + B) ^ k * (1 + B)) * ρ ^ (n' - k) := by ring
          _ ≤ (m.factorial : ℝ) * (((n' + 1 : ℕ) : ℝ) * ((n' + 1 : ℕ) : ℝ) ^ m) *
                (1 + B) ^ (m + 1) * ρ ^ (n' + 1 - (m + 1)) := by
              gcongr
              · exact choose_mul_factorial_le m k hk_le
          _ = (m.factorial : ℝ) * ((n' + 1 : ℕ) : ℝ) ^ (m + 1) * (1 + B) ^ (m + 1) *
                ρ ^ (n' + 1 - (m + 1)) := by ring
      calc ∑ k ∈ Finset.range (m + 1),
              ‖((n' + 1 : ℕ) : ℂ) * ((m.choose k : ℂ) * iteratedDeriv k (fun y ↦ f y ^ n') t *
                iteratedDeriv (m - k) (deriv f) t)‖
          ≤ ∑ _ ∈ Finset.range (m + 1),
              (m.factorial : ℝ) * ((n' + 1 : ℕ) : ℝ) ^ (m + 1) * (1 + B) ^ (m + 1) *
                ρ ^ (n' + 1 - (m + 1)) := Finset.sum_le_sum hterm
        _ = ((m + 1).factorial : ℝ) * ((n' + 1 : ℕ) : ℝ) ^ (m + 1) * (1 + B) ^ (m + 1) *
              ρ ^ (n' + 1 - (m + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ,
              Nat.cast_mul]
            ring

private noncomputable def expTail (r : ℕ) (z : ℂ) : ℂ :=
  Complex.exp z - ∑ k ∈ Finset.range r, z ^ k / (k.factorial : ℂ)

private lemma hasDerivAt_expTail (r : ℕ) (z : ℂ) :
    HasDerivAt (expTail r) (expTail (r - 1) z) z := by
  cases r with
  | zero =>
    have h0 : expTail 0 = Complex.exp := funext fun w ↦ by simp [expTail]
    rw [Nat.zero_sub, h0]
    exact Complex.hasDerivAt_exp z
  | succ r =>
    simp only [Nat.succ_sub_one, expTail]
    have hexp := Complex.hasDerivAt_exp z
    have hsum : HasDerivAt (fun w : ℂ ↦ ∑ k ∈ Finset.range (r + 1), w ^ k / (k.factorial : ℂ))
        (∑ k ∈ Finset.range r, z ^ k / (k.factorial : ℂ)) z := by
      have hterm : ∀ k ∈ Finset.range (r + 1),
          HasDerivAt (fun w : ℂ ↦ w ^ k / (k.factorial : ℂ))
            (if k = 0 then 0 else z ^ (k - 1) / ((k - 1).factorial : ℂ)) z := by
        intro k _
        cases k with
        | zero => simp [hasDerivAt_const]
        | succ j =>
          have hpow := (hasDerivAt_pow (j + 1) z).div_const (((j + 1).factorial : ℕ) : ℂ)
          refine hpow.congr_deriv ?_
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, Nat.factorial_succ]
          push_cast
          have hne : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
          field_simp [hne]
      have hs := HasDerivAt.fun_sum hterm
      refine hs.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp
    exact hexp.sub hsum

private lemma norm_expTail_le (r : ℕ) (z : ℂ) :
    ‖expTail r z‖ ≤ ‖z‖ ^ r / (r.factorial : ℝ) * Real.exp ‖z‖ := by
  have hsum : HasSum (fun k : ℕ ↦ z ^ k / (k.factorial : ℂ)) (Complex.exp z) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z
  have hshift := (hasSum_nat_add_iff' r).mpr hsum
  have htail : HasSum (fun j : ℕ ↦ z ^ (j + r) / ((j + r).factorial : ℂ)) (expTail r z) := by
    simpa [expTail, sub_eq_add_neg, add_comm] using hshift
  have hreal : HasSum (fun j : ℕ ↦ ‖z‖ ^ r / (r.factorial : ℝ) * (‖z‖ ^ j / (j.factorial : ℝ)))
      (‖z‖ ^ r / (r.factorial : ℝ) * Real.exp ‖z‖) := by
    have h1 : HasSum (fun j : ℕ ↦ ‖z‖ ^ j / (j.factorial : ℝ)) (Real.exp ‖z‖) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ‖z‖
    exact h1.mul_left _
  refine le_of_tendsto_of_tendsto htail.norm hreal (Eventually.of_forall fun s ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [norm_div, norm_pow, Complex.norm_natCast, add_comm j r, pow_add]
  have hfac : (r.factorial : ℝ) * (j.factorial : ℝ) ≤ ((r + j).factorial : ℝ) := by
    have hpos : 0 < (r + j).choose r := Nat.choose_pos (Nat.le_add_right r j)
    have hmul : (r + j).choose r * r ! * j ! = (r + j)! := by
      simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r j)
    exact_mod_cast (Nat.le_mul_of_pos_left (r ! * j !) hpos).trans_eq
      (by simpa [mul_assoc] using hmul)
  calc ‖z‖ ^ r * ‖z‖ ^ j / ((r + j).factorial : ℝ)
      ≤ ‖z‖ ^ r * ‖z‖ ^ j / ((r.factorial : ℝ) * (j.factorial : ℝ)) := by gcongr
    _ = ‖z‖ ^ r / (r.factorial : ℝ) * (‖z‖ ^ j / (j.factorial : ℝ)) := by ring

private lemma contDiff_expTail (r : ℕ) : ContDiff ℂ ⊤ (expTail r) := by
  have hexp : ContDiff ℂ ⊤ Complex.exp := Complex.contDiff_exp
  have hpoly : ContDiff ℂ ⊤ (fun z : ℂ ↦ ∑ k ∈ Finset.range r, z ^ k / (k.factorial : ℂ)) := by
    refine ContDiff.sum fun k _ ↦ ?_
    exact (contDiff_id.pow k).div_const _
  exact hexp.sub hpoly

private lemma norm_iteratedDeriv_expTail_comp_le {m r : ℕ} {w : ℝ → ℂ} {u M : ℝ} (hM : 0 ≤ M)
    (hw : ContDiffAt ℝ m w u) (hwu : ‖w u‖ ≤ M)
    (hder : ∀ j ∈ Finset.Icc 1 m, ‖iteratedDeriv j w u‖ ≤ M) :
    ‖iteratedDeriv m (expTail r ∘ w) u‖ ≤
      (m.factorial : ℝ) * (1 + M) ^ m * M ^ r * Real.exp ‖w u‖ := by
  induction m using Nat.strong_induction_on generalizing r with
  | ind m ih =>
    cases m with
    | zero =>
      simp only [iteratedDeriv_zero, Function.comp_apply, Nat.factorial_zero, Nat.cast_one,
        one_mul, pow_zero]
      refine (norm_expTail_le r (w u)).trans ?_
      have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have hpow : ‖w u‖ ^ r / (r.factorial : ℝ) ≤ M ^ r :=
        (div_le_self (pow_nonneg (norm_nonneg _) _) hfac).trans
          (pow_le_pow_left₀ (norm_nonneg _) hwu r)
      exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    | succ m =>
      have h1M : 1 ≤ 1 + M := by linarith
      have hderiv_ev : deriv (expTail r ∘ w) =ᶠ[𝓝 u]
          fun y ↦ expTail (r - 1) (w y) * deriv w y := by
        filter_upwards [hw.eventually (by simp)] with y hy
        have hdy := (hy.differentiableAt (by simp)).hasDerivAt
        have hdt := (hasDerivAt_expTail r (w y)).scomp y hdy
        rw [hdt.deriv, smul_eq_mul, mul_comm]
      have htail_cd : ContDiffAt ℝ m (expTail (r - 1) ∘ w) u :=
        (((contDiff_expTail (r - 1)).restrict_scalars ℝ).of_le le_top).contDiffAt.comp u
          (hw.of_le (by exact_mod_cast Nat.le_succ m))
      have hder_cd : ContDiffAt ℝ m (deriv w) u :=
        ContDiffAt.derivWithin hw (m := (m : WithTop ℕ∞)) (by simp)
      have hleib := iteratedDeriv_fun_mul (n := m) htail_cd hder_cd
      rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq m,
        show (fun y ↦ expTail (r - 1) (w y) * deriv w y) =
          fun y ↦ (expTail (r - 1) ∘ w) y * deriv w y from rfl, hleib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.range (m + 1),
          ‖(m.choose k : ℂ) * iteratedDeriv k (expTail (r - 1) ∘ w) u *
              iteratedDeriv (m - k) (deriv w) u‖ ≤
            (m.factorial : ℝ) * (1 + M) ^ (m + 1) * M ^ r * Real.exp ‖w u‖ := by
        intro k hk
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hih := ih k (Nat.lt_succ_of_le hk_le) (r := r - 1)
          (hw.of_le (by exact_mod_cast (by omega : k ≤ m + 1)))
          (fun j hj ↦ hder j (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (by omega)⟩))
        have hdw : ‖iteratedDeriv (m - k) (deriv w) u‖ ≤ M := by
          rw [← iteratedDeriv_succ']
          exact hder (m - k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩)
        have hMr : M ^ (r - 1) * M ≤ (1 + M) * M ^ r := by
          cases r with
          | zero => simp
          | succ r =>
            simp only [Nat.succ_sub_one]
            rw [← pow_succ]
            exact le_mul_of_one_le_left (pow_nonneg hM _) h1M
        have h1M_pow : (1 + M) ^ k * (1 + M) ≤ (1 + M) ^ (m + 1) := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ h1M (by omega)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        calc (m.choose k : ℝ) * ‖iteratedDeriv k (expTail (r - 1) ∘ w) u‖ *
              ‖iteratedDeriv (m - k) (deriv w) u‖
            ≤ (m.choose k : ℝ) *
                ((k.factorial : ℝ) * (1 + M) ^ k * M ^ (r - 1) * Real.exp ‖w u‖) * M := by
              gcongr
          _ = ((m.choose k : ℝ) * (k.factorial : ℝ)) * (1 + M) ^ k * (M ^ (r - 1) * M) *
                Real.exp ‖w u‖ := by ring
          _ ≤ (m.factorial : ℝ) * (1 + M) ^ k * ((1 + M) * M ^ r) * Real.exp ‖w u‖ := by
              gcongr
              · exact choose_mul_factorial_le m k hk_le
          _ = (m.factorial : ℝ) * ((1 + M) ^ k * (1 + M)) * M ^ r * Real.exp ‖w u‖ := by ring
          _ ≤ (m.factorial : ℝ) * (1 + M) ^ (m + 1) * M ^ r * Real.exp ‖w u‖ := by gcongr
      calc ∑ k ∈ Finset.range (m + 1),
              ‖(m.choose k : ℂ) * iteratedDeriv k (expTail (r - 1) ∘ w) u *
                iteratedDeriv (m - k) (deriv w) u‖
          ≤ ∑ _ ∈ Finset.range (m + 1),
              (m.factorial : ℝ) * (1 + M) ^ (m + 1) * M ^ r * Real.exp ‖w u‖ :=
            Finset.sum_le_sum hterm
        _ = ((m + 1).factorial : ℝ) * (1 + M) ^ (m + 1) * M ^ r * Real.exp ‖w u‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.factorial_succ,
              Nat.cast_mul]
            ring

/-! ### 2. Gaussian Integrability, Polynomial Bounds, and Edgeworth Tail Decay -/

open scoped Pointwise in
private lemma integrable_abs_pow_mul_exp_neg_mul_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (-b * x ^ 2)) := by
  have hr := integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hp : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-b * x ^ 2)) (Ici 0) :=
    hr.integrableOn.congr_fun (fun x (hx : 0 ≤ x) ↦ by
      dsimp only; rw [Real.rpow_natCast, abs_of_nonneg hx]) measurableSet_Ici
  have hn : IntegrableOn (fun x : ℝ ↦ |x| ^ k * Real.exp (-b * x ^ 2)) (Iic 0) := by
    have hc := hp.comp_neg
    rw [show -(Ici (0 : ℝ)) = Iic (0 : ℝ) by ext y; simp] at hc
    exact hc.congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Iic
  have hu := hn.union hp
  rwa [Iic_union_Ici, integrableOn_univ] at hu

private lemma integrable_one_add_abs_pow_mul_exp_neg_mul_sq (N : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ N * Real.exp (-b * x ^ 2)) := by
  have h0 : Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq 0 hb).congr (ae_of_all _ fun _ ↦ by simp)
  have hdom : Integrable (fun x : ℝ ↦
      (2 : ℝ) ^ N * Real.exp (-b * x ^ 2) + (2 : ℝ) ^ N * (|x| ^ N * Real.exp (-b * x ^ 2))) :=
    (h0.const_mul ((2 : ℝ) ^ N)).add
      ((integrable_abs_pow_mul_exp_neg_mul_sq N hb).const_mul ((2 : ℝ) ^ N))
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) _)
    (Real.exp_pos _).le)]
  have hpow : (1 + |x|) ^ N ≤ (2 : ℝ) ^ N * (1 + |x| ^ N) := by
    rcases le_total |x| 1 with hx | hx
    · calc (1 + |x|) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ ≤ (2 : ℝ) ^ N * (1 + |x| ^ N) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg x) N])
    · calc (1 + |x|) ^ N ≤ (2 * |x|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = (2 : ℝ) ^ N * |x| ^ N := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ N * (1 + |x| ^ N) := by
          gcongr; linarith [pow_nonneg (abs_nonneg x) N]
  calc (1 + |x|) ^ N * Real.exp (-b * x ^ 2)
      ≤ (2 : ℝ) ^ N * (1 + |x| ^ N) * Real.exp (-b * x ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (2 : ℝ) ^ N * Real.exp (-b * x ^ 2) + (2 : ℝ) ^ N * (|x| ^ N * Real.exp (-b * x ^ 2)) := by
        ring

private lemma tendsto_rpow_mul_exp_neg_nat {p b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-b * (n : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p b hb).comp tendsto_natCast_atTop_atTop

private lemma tendsto_rpow_mul_pow_nat {p ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * ρ ^ (n - m)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hρ₀ with rfl | hρ_pos
  · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩)
    dsimp only
    rw [zero_pow (Nat.sub_ne_zero_of_lt (by omega : m < n)), mul_zero]
  · have hb : 0 < -Real.log ρ := neg_pos.mpr (Real.log_neg hρ_pos hρ₁)
    have hlim := ((tendsto_rpow_mul_exp_neg_nat (p := p) hb).const_mul (ρ ^ (-(m : ℝ))))
    rw [mul_zero] at hlim
    refine hlim.congr' (eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩)
    have hnm : ρ ^ (n - m) = ρ ^ (-(m : ℝ)) * Real.exp (-(-Real.log ρ) * (n : ℝ)) := by
      rw [neg_neg, Real.exp_mul, Real.exp_log hρ_pos, Real.rpow_natCast,
        ← Real.rpow_natCast ρ n, ← Real.rpow_natCast ρ (n - m), ← Real.rpow_add hρ_pos,
        neg_add_eq_sub, ← Nat.cast_sub (by omega : m ≤ n)]
    dsimp only
    rw [hnm]; ring

private lemma norm_poly_eval_le (Q : Polynomial ℂ) (u : ℝ) :
    ‖Q.eval (u : ℂ)‖ ≤ (∑ j ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff j‖) *
      (1 + |u|) ^ Q.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_le : j ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |u| ^ j ≤ (1 + |u|) ^ Q.natDegree :=
    (pow_le_pow_left₀ (abs_nonneg _) (by linarith) j).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg u]) hj_le)
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

private lemma contDiff_ofReal_poly_eval (Q : Polynomial ℂ) :
    ContDiff ℝ ⊤ (fun y : ℝ ↦ Q.eval (y : ℂ)) := by
  have hsum : (fun y : ℝ ↦ Q.eval (y : ℂ)) =
      fun y : ℝ ↦ ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * (y : ℂ) ^ j := by
    ext y; exact Q.eval_eq_sum_range (y : ℂ)
  rw [hsum]
  refine ContDiff.sum fun j _ ↦ ?_
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.pow j)

private lemma exists_poly_mul_gaussianCF_deriv_bound (Q : Polynomial ℂ) (m : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      (∀ u : ℝ, ‖iteratedDeriv m (fun y : ℝ ↦ Q.eval (y : ℂ) *
        Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u‖ ≤
          C * (1 + |u|) ^ N * Real.exp (-(u ^ 2 / 2))) := by
  have hQ : ∀ m' : ℕ, ∃ Q' : Polynomial ℂ, ∀ u : ℝ,
      iteratedDeriv m' (fun y : ℝ ↦ Q.eval (y : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u =
        Q'.eval (u : ℂ) * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ)) := by
    intro m'
    induction m' generalizing Q with
    | zero => exact ⟨Q, fun u ↦ by simp⟩
    | succ m' ih =>
      obtain ⟨Q₁, hQ₁⟩ := ih Q
      refine ⟨Polynomial.derivative Q₁ - Polynomial.X * Q₁, fun u ↦ ?_⟩
      rw [iteratedDeriv_succ, funext hQ₁]
      have hp := (Q₁.hasDerivAt (u : ℂ)).comp_ofReal
      have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)))
          (-(u : ℂ) * Complex.exp (-((u ^ 2 / 2 : ℝ) : ℂ))) u := by
        have hr : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-u) u := by
          convert (((hasDerivAt_pow 2 u).div_const 2).neg) using 1; ring
        simpa [mul_comm] using hr.ofReal_comp.cexp
      have hm := hp.mul he
      change deriv ((fun y : ℝ ↦ Q₁.eval (y : ℂ)) *
        fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u = _
      rw [hm.deriv]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      ring
  obtain ⟨Q', hQ'⟩ := hQ m
  refine ⟨∑ j ∈ Finset.range (Q'.natDegree + 1), ‖Q'.coeff j‖, Q'.natDegree,
    Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _), fun u ↦ ?_⟩
  rw [hQ', norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (norm_poly_eval_le Q' u) (Real.exp_pos _).le

private lemma exists_edgeworthCharFun_deriv_bound (γ : ℕ → ℝ) (s m : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ,
      ‖iteratedDeriv m (edgeworthCharFun γ s n) u‖ ≤
        C * (1 + |u|) ^ N * Real.exp (-(u ^ 2 / 2)) := by
  let Pℓ : ℕ → Polynomial ℂ := fun ℓ ↦
    ((edgeworthCharPoly γ ℓ).map (algebraMap ℝ ℂ)).comp (Polynomial.C Complex.I * Polynomial.X)
  have hQ : ∀ ℓ : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ u : ℝ,
      ‖iteratedDeriv m (fun y : ℝ ↦ (Pℓ ℓ).eval (y : ℂ) *
        Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u‖ ≤
          C * (1 + |u|) ^ N * Real.exp (-(u ^ 2 / 2)) :=
    fun ℓ ↦ exists_poly_mul_gaussianCF_deriv_bound (Pℓ ℓ) m
  choose Cℓ Nℓ hCℓ hbound using hQ
  let N0 : ℕ := (Finset.Icc 0 (s - 2)).sup Nℓ
  let Ctot : ℝ := Cℓ 0 + ∑ ℓ ∈ Finset.Icc 1 (s - 2), Cℓ ℓ
  have hCtot : 0 ≤ Ctot := add_nonneg (hCℓ 0) (Finset.sum_nonneg fun _ _ ↦ hCℓ _)
  refine ⟨Ctot, N0, hCtot, fun n hn u ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
  have hfun : edgeworthCharFun γ s n =
      fun y : ℝ ↦ (Pℓ 0).eval (y : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)) +
        ∑ ℓ ∈ Finset.Icc 1 (s - 2), (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) *
          ((Pℓ ℓ).eval (y : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) := by
    ext y
    rw [edgeworthCharFun_def, mul_add, mul_one, Finset.mul_sum]
    have hP0 : (Pℓ 0).eval (y : ℂ) = 1 := by simp [Pℓ]
    rw [hP0, one_mul]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    have haev : Polynomial.aeval (Complex.I * (y : ℂ)) (edgeworthCharPoly γ ℓ) =
        (Pℓ ℓ).eval (y : ℂ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      simp [Pℓ]
    rw [haev]; ring
  have hcd_term : ∀ ℓ : ℕ, ContDiff ℝ (m : WithTop ℕ∞)
      (fun y : ℝ ↦ (Pℓ ℓ).eval (y : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) := fun ℓ ↦ by
    have hpr : ContDiff ℝ ⊤ (fun y : ℝ ↦ (Pℓ ℓ).eval (y : ℂ)) := contDiff_ofReal_poly_eval _
    have he : ContDiff ℝ ⊤ (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) :=
      Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2 / 2))).neg
    exact (hpr.mul he).of_le le_top
  rw [hfun]
  have hterm_cd : ∀ ℓ ∈ Finset.Icc 1 (s - 2), ContDiffAt ℝ m (fun y : ℝ ↦
      (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) *
        ((Pℓ ℓ).eval (y : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)))) u := fun ℓ _ ↦
    contDiffAt_const.mul (hcd_term ℓ).contDiffAt
  have hsum_cd : ContDiffAt ℝ m (fun y : ℝ ↦ ∑ ℓ ∈ Finset.Icc 1 (s - 2),
      (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) *
        ((Pℓ ℓ).eval (y : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)))) u :=
    ContDiffAt.sum hterm_cd
  rw [iteratedDeriv_fun_add (hcd_term 0).contDiffAt hsum_cd, iteratedDeriv_fun_sum hterm_cd]
  have h0_le : ‖iteratedDeriv m (fun y : ℝ ↦ (Pℓ 0).eval (y : ℂ) *
        Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u‖ ≤
      Cℓ 0 * (1 + |u|) ^ N0 * Real.exp (-(u ^ 2 / 2)) := by
    refine (hbound 0 u).trans ?_
    gcongr
    · exact hCℓ 0
    · linarith [abs_nonneg u]
    · exact Finset.le_sup (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
  have hterm_le : ∀ ℓ ∈ Finset.Icc 1 (s - 2),
      ‖iteratedDeriv m (fun y : ℝ ↦ (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) *
          ((Pℓ ℓ).eval (y : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)))) u‖ ≤
        Cℓ ℓ * (1 + |u|) ^ N0 * Real.exp (-(u ^ 2 / 2)) := fun ℓ hℓ ↦ by
    rw [iteratedDeriv_const_mul_field]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hcoeff : (Real.sqrt n)⁻¹ ^ ℓ ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_le_one_of_one_le₀ hn1)
    have hN : Nℓ ℓ ≤ N0 := Finset.le_sup (Finset.mem_Icc.mpr
      ⟨Nat.zero_le _, (Finset.mem_Icc.mp hℓ).2⟩)
    calc (Real.sqrt n)⁻¹ ^ ℓ * ‖iteratedDeriv m (fun y : ℝ ↦ (Pℓ ℓ).eval (y : ℂ) *
          Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u‖
        ≤ 1 * (Cℓ ℓ * (1 + |u|) ^ Nℓ ℓ * Real.exp (-(u ^ 2 / 2))) := by
          gcongr; exact hbound ℓ u
      _ ≤ Cℓ ℓ * (1 + |u|) ^ N0 * Real.exp (-(u ^ 2 / 2)) := by
          rw [one_mul]
          gcongr
          · exact hCℓ ℓ
          · linarith [abs_nonneg u]
  refine (norm_add_le _ _).trans ?_
  calc _ ≤ Cℓ 0 * (1 + |u|) ^ N0 * Real.exp (-(u ^ 2 / 2)) +
        ∑ ℓ ∈ Finset.Icc 1 (s - 2), Cℓ ℓ * (1 + |u|) ^ N0 * Real.exp (-(u ^ 2 / 2)) :=
        add_le_add h0_le ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le))
    _ = Ctot * (1 + |u|) ^ N0 * Real.exp (-(u ^ 2 / 2)) := by
        simp only [Ctot, ← Finset.sum_mul, add_mul]

/-- Exponential decay of the outer-tail `L¹` norm of `iteratedDeriv m (edgeworthCharFun γ s n)`
outside `[-ε √n, ε √n]`, weighted by `n ^ ((s - 2) / 2)`. -/
theorem tendsto_edgeworthCharFun_tail (γ : ℕ → ℝ) (s m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ∫ u in (Set.Icc (-(ε * Real.sqrt n)) (ε * Real.sqrt n))ᶜ,
          ‖iteratedDeriv m (edgeworthCharFun γ s n) u‖) atTop (𝓝 0) := by
  obtain ⟨C, N, hC, hbd⟩ := exists_edgeworthCharFun_deriv_bound γ s m
  have hintG : Integrable (fun u : ℝ ↦ (1 + |u|) ^ N * Real.exp (-(u ^ 2 / 4))) := by
    refine (integrable_one_add_abs_pow_mul_exp_neg_mul_sq N (b := 1 / 4) (by norm_num)).congr
      (ae_of_all _ fun u ↦ ?_)
    dsimp only; congr 2; ring
  let I : ℝ := ∫ u : ℝ, (1 + |u|) ^ N * Real.exp (-(u ^ 2 / 4))
  have hI : 0 ≤ I := integral_nonneg fun u ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      (C * I * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)))) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_nat (p := ((s : ℝ) - 2) / 2)
      (b := ε ^ 2 / 4) (by positivity)).const_mul (C * I)
    rw [mul_zero] at h0
    refine h0.congr fun n ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_atTop.mpr ⟨1, fun n _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (setIntegral_nonneg (measurableSet_Icc.compl) fun _ _ ↦ norm_nonneg _)⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hbound_tail : ∫ u in (Set.Icc (-(ε * Real.sqrt n)) (ε * Real.sqrt n))ᶜ,
        ‖iteratedDeriv m (edgeworthCharFun γ s n) u‖ ≤
      C * I * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) := by
    let g : ℝ → ℝ := fun u ↦ C * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) *
      ((1 + |u|) ^ N * Real.exp (-(u ^ 2 / 4)))
    have hg_int : Integrable g := (hintG.const_mul _).congr (ae_of_all _ fun _ ↦ rfl)
    have hmono : ∀ u ∈ (Set.Icc (-(ε * Real.sqrt n)) (ε * Real.sqrt n))ᶜ,
        ‖iteratedDeriv m (edgeworthCharFun γ s n) u‖ ≤ g u := by
      intro u hu
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hu
      have hu2 : ε ^ 2 * (n : ℝ) ≤ u ^ 2 := by
        have hsq : (ε * Real.sqrt n) ^ 2 = ε ^ 2 * (n : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [← hsq]
        rcases hu with hu | hu
        · nlinarith [mul_pos hε (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))]
        · nlinarith [mul_pos hε (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))]
      have hexp : Real.exp (-(u ^ 2 / 2)) ≤
          Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) * Real.exp (-(u ^ 2 / 4)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc ‖iteratedDeriv m (edgeworthCharFun γ s n) u‖
          ≤ C * (1 + |u|) ^ N * Real.exp (-(u ^ 2 / 2)) := hbd n hn u
        _ ≤ C * (1 + |u|) ^ N *
              (Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) * Real.exp (-(u ^ 2 / 4))) := by gcongr
        _ = g u := by dsimp [g]; ring
    have h1 : ∫ u in (Set.Icc (-(ε * Real.sqrt n)) (ε * Real.sqrt n))ᶜ,
          ‖iteratedDeriv m (edgeworthCharFun γ s n) u‖ ≤
        ∫ u in (Set.Icc (-(ε * Real.sqrt n)) (ε * Real.sqrt n))ᶜ, g u :=
      setIntegral_mono_on ((integrable_iteratedDeriv_edgeworthCharFun γ s n m).norm.integrableOn)
        hg_int.integrableOn measurableSet_Icc.compl hmono
    have h2 : ∫ u in (Set.Icc (-(ε * Real.sqrt n)) (ε * Real.sqrt n))ᶜ, g u ≤ ∫ u : ℝ, g u :=
      setIntegral_le_integral hg_int (ae_of_all _ fun u ↦
        mul_nonneg (mul_nonneg hC (Real.exp_pos _).le)
          (mul_nonneg (by positivity) (Real.exp_pos _).le))
    have h3 : ∫ u : ℝ, g u = C * I * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) := by
      dsimp only [g, I]
      rw [integral_const_mul]
      ring
    exact h1.trans (h2.trans_eq h3)
  exact mul_le_mul_of_nonneg_left hbound_tail (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-! ### 3. Cumulant-Exponential to Edgeworth Characteristic Function Comparison -/

private lemma iteratedDeriv_ofReal_pow_eq (r k : ℕ) (u : ℝ) :
    iteratedDeriv r (fun y : ℝ ↦ (y : ℂ) ^ k) u =
      if r ≤ k then ((k.descFactorial r : ℕ) : ℂ) * (u : ℂ) ^ (k - r) else 0 := by
  induction r generalizing k with
  | zero => simp
  | succ r' ih' =>
    have h1 : deriv (fun y : ℝ ↦ (y : ℂ) ^ k) = fun y : ℝ ↦ (k : ℂ) * (y : ℂ) ^ (k - 1) := by
      ext y
      cases k with
      | zero => simp
      | succ k' => simpa using ((hasDerivAt_pow (k' + 1) (y : ℂ)).comp_ofReal).deriv
    rw [iteratedDeriv_succ', h1, iteratedDeriv_const_mul_field (k : ℂ), ih' (k - 1)]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      split_ifs with h1 h2
      · rw [Nat.succ_descFactorial_succ, Nat.succ_sub_succ]
        push_cast; ring
      · omega
      · omega
      · ring

/-- Inner-region comparison replacing the truncated cumulant exponential by `edgeworthCharFun γ s n`
via the Edgeworth polynomial congruence modulo `Y ^ (s - 1)`. -/
theorem exists_radius_cumulantExp_sub_edgeworthCharFun_tendsto (γ : ℕ → ℝ) {s m : ℕ}
    (hs : 2 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ε₂ ≤ ε ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ∫ u in Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n),
          ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) +
              ∑ ℓ ∈ Finset.Icc 1 (s - 2),
                ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
                  (Complex.I * (y : ℂ)) ^ (ℓ + 2) *
                  (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ))) u -
            iteratedDeriv m (edgeworthCharFun γ s n) u‖) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hs with rfl | hs3
  · refine ⟨ε, hε, le_rfl, ?_⟩
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hfun : (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) +
        ∑ ℓ ∈ Finset.Icc 1 (2 - 2),
          ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            (Complex.I * (y : ℂ)) ^ (ℓ + 2) *
            (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ))) = edgeworthCharFun γ 2 n := by
      ext y; simp [edgeworthCharFun_of_le]
    rw [hfun]
    simp only [sub_self, norm_zero, integral_zero, mul_zero]
  let K : ℕ := s - 2
  have hK_eq : K + 1 = s - 1 := by omega
  let sumW : ℝ := ∑ ℓ ∈ Finset.Icc 1 K, |γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ)
  have hsumW : 0 ≤ sumW := Finset.sum_nonneg fun _ _ ↦ by positivity
  let ε₂ : ℝ := min ε (min 1 (1 / (8 * (sumW + 1))))
  have hε₂_pos : 0 < ε₂ := lt_min hε (lt_min zero_lt_one (by positivity))
  have hε₂_le : ε₂ ≤ ε := min_le_left _ _
  have hε₂_le_one : ε₂ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨ε₂, hε₂_pos, hε₂_le, ?_⟩
  obtain ⟨R, hR⟩ := dvd_sub_edgeworthCharPoly_trunc_exp γ K
  have hR_poly : ∀ n : ℕ, 1 ≤ n →
      (fun y : ℝ ↦ (∑ k ∈ Finset.range (K + 1), (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
          (∑ ℓ ∈ Finset.Icc 1 K,
            ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
              (Complex.I * (y : ℂ)) ^ (ℓ + 2) *
              (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)) ^ k) -
        (∑ ℓ ∈ Finset.range (K + 1),
          Polynomial.aeval (Complex.I * (y : ℂ)) (edgeworthCharPoly γ ℓ) *
            (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ))) =
      fun y : ℝ ↦ (((Real.sqrt n)⁻¹ ^ (K + 1) : ℝ) : ℂ) *
        ∑ j ∈ R.support, (((Real.sqrt n)⁻¹ ^ j : ℝ) : ℂ) *
          Polynomial.aeval (Complex.I * (y : ℂ)) (R.coeff j) := by
    intro n _
    ext y
    let eInner : Polynomial ℝ →+* ℂ :=
      Polynomial.eval₂RingHom (algebraMap ℝ ℂ) (Complex.I * (y : ℂ))
    let eOuter : Polynomial (Polynomial ℝ) →+* ℂ :=
      Polynomial.eval₂RingHom eInner (((Real.sqrt n)⁻¹ : ℝ) : ℂ)
    have hR_ev := congrArg eOuter hR
    have heInner_eq : ∀ p : Polynomial ℝ, eInner p = Polynomial.aeval (Complex.I * (y : ℂ)) p :=
      fun _ ↦ rfl
    have heOuter_LHS :
        eOuter (∑ k ∈ Finset.range (K + 1),
            Polynomial.C (Polynomial.C ((k.factorial : ℝ)⁻¹)) *
              (∑ r ∈ Finset.Icc 1 K,
                Polynomial.C (Polynomial.C (γ (r + 2) / ((r + 2).factorial : ℝ)) *
                  Polynomial.X ^ (r + 2)) * Polynomial.X ^ r) ^ k) =
          ∑ k ∈ Finset.range (K + 1), (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
            (∑ ℓ ∈ Finset.Icc 1 K,
              ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
                (Complex.I * (y : ℂ)) ^ (ℓ + 2) *
                (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)) ^ k := by
      simp only [map_sum, map_mul, map_pow, eOuter, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [heInner_eq]
      simp only [map_inv₀, map_natCast, Polynomial.aeval_C,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      congr 2
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [eInner, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, Complex.coe_algebraMap, Complex.ofReal_pow, Complex.ofReal_inv]
    have heOuter_Q :
        eOuter (∑ ℓ ∈ Finset.range (K + 1),
            Polynomial.C (edgeworthCharPoly γ ℓ) * Polynomial.X ^ ℓ) =
          ∑ ℓ ∈ Finset.range (K + 1),
            Polynomial.aeval (Complex.I * (y : ℂ)) (edgeworthCharPoly γ ℓ) *
              (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) := by
      simp only [map_sum, map_mul, map_pow, eOuter, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [heInner_eq, Complex.ofReal_pow, Complex.ofReal_inv]
    have heOuter_RHS :
        eOuter (Polynomial.X ^ (K + 1) * R) =
          (((Real.sqrt n)⁻¹ ^ (K + 1) : ℝ) : ℂ) *
            ∑ j ∈ R.support, (((Real.sqrt n)⁻¹ ^ j : ℝ) : ℂ) *
              Polynomial.aeval (Complex.I * (y : ℂ)) (R.coeff j) := by
      rw [map_mul, map_pow]
      have hX : eOuter Polynomial.X = (((Real.sqrt n)⁻¹ : ℝ) : ℂ) := by
        simp [eOuter]
      rw [hX, Complex.ofReal_pow, Complex.ofReal_inv]
      congr 1
      conv_lhs => rw [← Polynomial.sum_C_mul_X_pow_eq R]
      rw [Polynomial.sum_def, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_mul, map_pow, eOuter, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.eval₂_X, heInner_eq, Complex.ofReal_pow, Complex.ofReal_inv]
      ring
    rw [map_sub, heOuter_LHS, heOuter_Q, heOuter_RHS] at hR_ev
    exact hR_ev
  have hB1 : ∃ C₁ : ℝ, ∃ N₁ : ℕ, 0 ≤ C₁ ∧ ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ,
      ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)) *
        ((∑ k ∈ Finset.range (K + 1), (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
            (∑ ℓ ∈ Finset.Icc 1 K,
              ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
                (Complex.I * (y : ℂ)) ^ (ℓ + 2) *
                (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)) ^ k) -
          (∑ ℓ ∈ Finset.range (K + 1),
            Polynomial.aeval (Complex.I * (y : ℂ)) (edgeworthCharPoly γ ℓ) *
              (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)))) u‖ ≤
        C₁ * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * (1 + |u|) ^ N₁ * Real.exp (-(u ^ 2 / 2)) := by
    let P_j : ℕ → Polynomial ℂ := fun j ↦
      ((R.coeff j).map (algebraMap ℝ ℂ)).comp (Polynomial.C Complex.I * Polynomial.X)
    have hP_j : ∀ j : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ u : ℝ,
        ‖iteratedDeriv m (fun y : ℝ ↦ (P_j j).eval (y : ℂ) *
          Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u‖ ≤
            C * (1 + |u|) ^ N * Real.exp (-(u ^ 2 / 2)) :=
      fun j ↦ exists_poly_mul_gaussianCF_deriv_bound (P_j j) m
    choose Cj Nj hCj hbdj using hP_j
    let N1 : ℕ := R.support.sup Nj
    let C1 : ℝ := ∑ j ∈ R.support, Cj j
    refine ⟨C1, N1, Finset.sum_nonneg (fun _ _ ↦ hCj _), fun n hn u ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
    simp_rw [congrFun (hR_poly n hn)]
    have hrewrite : (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)) *
          ((((Real.sqrt n)⁻¹ ^ (K + 1) : ℝ) : ℂ) *
            ∑ j ∈ R.support, (((Real.sqrt n)⁻¹ ^ j : ℝ) : ℂ) *
              Polynomial.aeval (Complex.I * (y : ℂ)) (R.coeff j))) =
        fun y : ℝ ↦ ∑ j ∈ R.support,
          (((Real.sqrt n)⁻¹ ^ (K + 1 + j) : ℝ) : ℂ) *
            ((P_j j).eval (y : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) := by
      ext y
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have haev : Polynomial.aeval (Complex.I * (y : ℂ)) (R.coeff j) = (P_j j).eval (y : ℂ) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        simp [P_j]
      simp only [haev, pow_add, Complex.ofReal_mul]
      ring
    have hcd_j : ∀ j ∈ R.support, ContDiffAt ℝ m (fun y : ℝ ↦
        (((Real.sqrt n)⁻¹ ^ (K + 1 + j) : ℝ) : ℂ) *
          ((P_j j).eval (y : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)))) u := fun j _ ↦ by
      have hpr : ContDiff ℝ ⊤ (fun y : ℝ ↦ (P_j j).eval (y : ℂ)) := contDiff_ofReal_poly_eval _
      have he : ContDiff ℝ ⊤ (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) :=
        Complex.contDiff_exp.comp
          (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2 / 2))).neg
      exact contDiffAt_const.mul ((hpr.mul he).contDiffAt.of_le le_top)
    rw [hrewrite, iteratedDeriv_fun_sum hcd_j]
    refine (norm_sum_le _ _).trans ?_
    have hpow_n : (Real.sqrt n)⁻¹ ^ (K + 1) = (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) := by
      rw [inv_pow, ← Real.rpow_natCast (Real.sqrt n) (K + 1), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]
      congr 1; push_cast [hK_eq, Nat.cast_sub (by omega : 1 ≤ s)]; ring
    have hterm : ∀ j ∈ R.support,
        ‖iteratedDeriv m (fun y : ℝ ↦ (((Real.sqrt n)⁻¹ ^ (K + 1 + j) : ℝ) : ℂ) *
            ((P_j j).eval (y : ℂ) * Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)))) u‖ ≤
          Cj j * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * (1 + |u|) ^ N1 * Real.exp (-(u ^ 2 / 2)) := by
      intro j hj
      rw [iteratedDeriv_const_mul_field]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), pow_add]
      have hj_le : (Real.sqrt n)⁻¹ ^ j ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_le_one_of_one_le₀ hn1)
      have hNj : Nj j ≤ N1 := Finset.le_sup hj
      calc (Real.sqrt n)⁻¹ ^ (K + 1) * (Real.sqrt n)⁻¹ ^ j *
            ‖iteratedDeriv m (fun y : ℝ ↦ (P_j j).eval (y : ℂ) *
              Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u‖
          ≤ (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * 1 *
              (Cj j * (1 + |u|) ^ Nj j * Real.exp (-(u ^ 2 / 2))) := by
            rw [hpow_n]; gcongr; exact hbdj j u
        _ ≤ Cj j * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * (1 + |u|) ^ N1 *
              Real.exp (-(u ^ 2 / 2)) := by
            rw [mul_one]
            have h1u : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
            calc (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) *
                  (Cj j * (1 + |u|) ^ Nj j * Real.exp (-(u ^ 2 / 2)))
                ≤ (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) *
                    (Cj j * (1 + |u|) ^ N1 * Real.exp (-(u ^ 2 / 2))) := by
                  gcongr; exact hCj j
              _ = _ := by ring
    exact (Finset.sum_le_sum hterm).trans_eq (by simp only [C1, ← Finset.sum_mul])
  have hB2 : ∃ C₂ : ℝ, ∃ N₂ : ℕ, 0 ≤ C₂ ∧ ∀ n : ℕ, 1 ≤ n → ∀ u : ℝ,
      |u| ≤ ε₂ * Real.sqrt n →
      ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)) *
          expTail (K + 1) (∑ ℓ ∈ Finset.Icc 1 K,
            ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
              (Complex.I * (y : ℂ)) ^ (ℓ + 2) *
              (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ))) u‖ ≤
        C₂ * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * (1 + |u|) ^ N₂ *
          Real.exp (-(3 / 8 : ℝ) * u ^ 2) := by
    let Cw : ℝ := 1 + ∑ ℓ ∈ Finset.Icc 1 K, |γ (ℓ + 2)|
    have hCw : 0 ≤ Cw := by positivity
    have hgauss_bd : ∀ k : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ u : ℝ,
        ‖iteratedDeriv k (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u‖ ≤
          C * (1 + |u|) ^ N * Real.exp (-(u ^ 2 / 2)) := fun k ↦ by
      simpa using exists_poly_mul_gaussianCF_deriv_bound (1 : Polynomial ℂ) k
    choose Cg Ng hCg hg_bd using hgauss_bd
    let N₂ : ℕ := (Finset.range (m + 1)).sup Ng + (K + 2) * m + (K + 2) * (K + 1)
    let C₂ : ℝ := ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * Cg k * (((m - k).factorial : ℝ) * (1 + Cw) ^ m * Cw ^ (K + 1))
    refine ⟨C₂, N₂, Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCg k)) (by positivity), fun n hn u hu ↦ ?_⟩
    have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hn1 : (1 : ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hn)
    have hinv1 : (Real.sqrt n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
    let w : ℝ → ℂ := fun y ↦ ∑ ℓ ∈ Finset.Icc 1 K,
      ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
        (Complex.I * (y : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)
    have hw_cd : ContDiff ℝ ⊤ w := by
      refine ContDiff.sum fun ℓ _ ↦ ?_
      exact ((contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow (ℓ + 2))).mul
        contDiff_const)
    have hg_cd : ContDiff ℝ ⊤ (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) :=
      Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2 / 2))).neg
    let M : ℝ := Cw * (1 + |u|) ^ (K + 2) * (Real.sqrt n)⁻¹
    have hM : 0 ≤ M := by positivity
    have hM_le : M ≤ Cw * (1 + |u|) ^ (K + 2) := by
      dsimp only [M]
      exact mul_le_of_le_one_right (by positivity) hinv1
    have h1u : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
    have hw_der_bd : ∀ j : ℕ, ‖iteratedDeriv j w u‖ ≤ M := fun j ↦ by
      have hcd_term : ∀ ℓ ∈ Finset.Icc 1 K, ContDiffAt ℝ j (fun y : ℝ ↦
          ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            (Complex.I * (y : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)) u := fun ℓ _ ↦
        (((contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow (ℓ + 2))).mul
          contDiff_const).contDiffAt).of_le le_top
      change ‖iteratedDeriv j (fun y ↦ ∑ ℓ ∈ Finset.Icc 1 K, _) u‖ ≤ M
      rw [iteratedDeriv_fun_sum hcd_term]
      refine (norm_sum_le _ _).trans ?_
      have hterm_j : ∀ ℓ ∈ Finset.Icc 1 K,
          ‖iteratedDeriv j (fun y : ℝ ↦
            ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
              (Complex.I * (y : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)) u‖ ≤
            |γ (ℓ + 2)| * (1 + |u|) ^ (K + 2) * (Real.sqrt n)⁻¹ := fun ℓ hℓ ↦ by
        have hℓ_mem := Finset.mem_Icc.mp hℓ
        have hrew : (fun y : ℝ ↦
              ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
                (Complex.I * (y : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)) =
            fun y : ℝ ↦ (((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
              Complex.I ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)) *
              (y : ℂ) ^ (ℓ + 2) := by
          ext y; rw [mul_pow]; ring
        rw [hrew, iteratedDeriv_const_mul_field, iteratedDeriv_ofReal_pow_eq]
        split_ifs with hjℓ
        · have hfac_pos : (0 : ℝ) < ((ℓ + 2).factorial : ℝ) := by positivity
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_I, one_pow, mul_one, abs_div, abs_of_pos hfac_pos,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Complex.norm_natCast]
          have hdesc : ((ℓ + 2).descFactorial j : ℝ) / ((ℓ + 2).factorial : ℝ) ≤ 1 :=
            (div_le_one hfac_pos).mpr (by
              exact_mod_cast (Nat.le_mul_of_pos_left ((ℓ + 2).descFactorial j)
                (Nat.factorial_pos (ℓ + 2 - j))).trans_eq (Nat.factorial_mul_descFactorial hjℓ))
          have hinv_l : (Real.sqrt n)⁻¹ ^ ℓ ≤ (Real.sqrt n)⁻¹ :=
            calc (Real.sqrt n)⁻¹ ^ ℓ ≤ (Real.sqrt n)⁻¹ ^ 1 :=
                  pow_le_pow_of_le_one (inv_nonneg.mpr (Real.sqrt_nonneg _)) hinv1 hℓ_mem.1
              _ = (Real.sqrt n)⁻¹ := pow_one _
          have hupow : |u| ^ (ℓ + 2 - j) ≤ (1 + |u|) ^ (K + 2) :=
            (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _).trans
              (pow_le_pow_right₀ h1u (by omega))
          calc |γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ) * (Real.sqrt n)⁻¹ ^ ℓ *
                (((ℓ + 2).descFactorial j : ℝ) * |u| ^ (ℓ + 2 - j))
              = |γ (ℓ + 2)| * (((ℓ + 2).descFactorial j : ℝ) / ((ℓ + 2).factorial : ℝ)) *
                  |u| ^ (ℓ + 2 - j) * (Real.sqrt n)⁻¹ ^ ℓ := by ring
            _ ≤ |γ (ℓ + 2)| * 1 * (1 + |u|) ^ (K + 2) * (Real.sqrt n)⁻¹ := by gcongr
            _ = _ := by ring
        · rw [mul_zero, norm_zero]; positivity
      refine (Finset.sum_le_sum hterm_j).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      dsimp only [M, Cw]
      gcongr
      linarith
    have hw_exp_bd : ‖w u‖ ≤ (1 / 8 : ℝ) * u ^ 2 := by
      dsimp only [w]
      refine (norm_sum_le _ _).trans ?_
      have hterm0 : ∀ ℓ ∈ Finset.Icc 1 K,
          ‖((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
            (Complex.I * (u : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)‖ ≤
            (|γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ)) * ε₂ * u ^ 2 := fun ℓ hℓ ↦ by
        have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        have hfac_pos : (0 : ℝ) < ((ℓ + 2).factorial : ℝ) := by positivity
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos hfac_pos, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_pow,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), pow_add, sq_abs]
        have hrat : |u| ^ ℓ * (Real.sqrt n)⁻¹ ^ ℓ ≤ ε₂ := by
          rw [← mul_pow]
          have hbu : |u| * (Real.sqrt n)⁻¹ ≤ ε₂ := by
            rwa [← div_eq_mul_inv, div_le_iff₀ hn_pos]
          calc (|u| * (Real.sqrt n)⁻¹) ^ ℓ ≤ ε₂ ^ ℓ := pow_le_pow_left₀ (by positivity) hbu ℓ
            _ ≤ ε₂ ^ 1 := pow_le_pow_of_le_one hε₂_pos.le hε₂_le_one hℓ1
            _ = ε₂ := pow_one _
        calc |γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ) * (|u| ^ ℓ * u ^ 2) * (Real.sqrt n)⁻¹ ^ ℓ
            = (|γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ)) *
                (|u| ^ ℓ * (Real.sqrt n)⁻¹ ^ ℓ) * u ^ 2 := by ring
          _ ≤ (|γ (ℓ + 2)| / ((ℓ + 2).factorial : ℝ)) * ε₂ * u ^ 2 := by gcongr
      refine (Finset.sum_le_sum hterm0).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      change sumW * ε₂ * u ^ 2 ≤ (1 / 8 : ℝ) * u ^ 2
      have hε₂_bd : sumW * ε₂ ≤ 1 / 8 := by
        calc sumW * ε₂ ≤ sumW * (1 / (8 * (sumW + 1))) :=
              mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hsumW
          _ ≤ 1 / 8 := by rw [div_eq_mul_inv]; field_simp; linarith [hsumW]
      exact mul_le_mul_of_nonneg_right hε₂_bd (sq_nonneg u)
    have htail_cd : ContDiff ℝ ⊤ (expTail (K + 1) ∘ w) :=
      ((contDiff_expTail (K + 1)).restrict_scalars ℝ).comp hw_cd
    have hleib := iteratedDeriv_fun_mul (n := m)
      ((hg_cd.contDiffAt (x := u)).of_le le_top) ((htail_cd.contDiffAt (x := u)).of_le le_top)
    change ‖iteratedDeriv m (fun y : ℝ ↦
        Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ)) * (expTail (K + 1) ∘ w) y) u‖ ≤ _
    rw [hleib]
    refine (norm_sum_le _ _).trans ?_
    have hpow_n : (Real.sqrt n)⁻¹ ^ (K + 1) = (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) := by
      rw [inv_pow, ← Real.rpow_natCast (Real.sqrt n) (K + 1), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n)]
      congr 1; push_cast [hK_eq, Nat.cast_sub (by omega : 1 ≤ s)]; ring
    have hterm_k : ∀ k ∈ Finset.range (m + 1),
        ‖(m.choose k : ℂ) *
            iteratedDeriv k (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u *
            iteratedDeriv (m - k) (expTail (K + 1) ∘ w) u‖ ≤
          (m.choose k : ℝ) * Cg k * (((m - k).factorial : ℝ) * (1 + Cw) ^ m * Cw ^ (K + 1)) *
            (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * (1 + |u|) ^ N₂ *
            Real.exp (-(3 / 8 : ℝ) * u ^ 2) := fun k hk ↦ by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h0 : ‖w u‖ ≤ M := by
        simpa only [iteratedDeriv_zero] using hw_der_bd 0
      have htail_bd := norm_iteratedDeriv_expTail_comp_le (m := m - k) (r := K + 1) hM
        (hw_cd.contDiffAt.of_le le_top) h0 (fun j _ ↦ hw_der_bd j)
      have h1M_pow : (1 + M) ^ (m - k) ≤ (1 + Cw) ^ m * (1 + |u|) ^ ((K + 2) * m) := by
        have h1M1 : 1 + M ≤ (1 + Cw) * (1 + |u|) ^ (K + 2) := by
          have h1p : 1 ≤ (1 + |u|) ^ (K + 2) := one_le_pow₀ h1u
          nlinarith [hM_le]
        calc (1 + M) ^ (m - k) ≤ ((1 + Cw) * (1 + |u|) ^ (K + 2)) ^ (m - k) :=
              pow_le_pow_left₀ (by positivity) h1M1 _
          _ ≤ ((1 + Cw) * (1 + |u|) ^ (K + 2)) ^ m :=
              pow_le_pow_right₀
                (by have : 1 ≤ (1 + |u|) ^ (K + 2) := one_le_pow₀ h1u; nlinarith)
                (Nat.sub_le m k)
          _ = (1 + Cw) ^ m * (1 + |u|) ^ ((K + 2) * m) := by rw [mul_pow, ← pow_mul]
      have hMK_eq : M ^ (K + 1) =
          Cw ^ (K + 1) * (1 + |u|) ^ ((K + 2) * (K + 1)) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) := by
        dsimp only [M]
        rw [mul_pow, mul_pow, ← pow_mul, hpow_n]
      have hexp_mul : Real.exp (-(u ^ 2 / 2)) * Real.exp ‖w u‖ ≤
          Real.exp (-(3 / 8 : ℝ) * u ^ 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hNg : Ng k ≤ (Finset.range (m + 1)).sup Ng := Finset.le_sup hk
      have hupow : (1 + |u|) ^ Ng k * (1 + |u|) ^ ((K + 2) * m) *
            (1 + |u|) ^ ((K + 2) * (K + 1)) ≤ (1 + |u|) ^ N₂ := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ h1u (by dsimp only [N₂]; omega)
      have hCgk : 0 ≤ Cg k := hCg k
      have hgk := hg_bd k u
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc (m.choose k : ℝ) *
            ‖iteratedDeriv k (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))) u‖ *
            ‖iteratedDeriv (m - k) (expTail (K + 1) ∘ w) u‖
          ≤ (m.choose k : ℝ) * (Cg k * (1 + |u|) ^ Ng k * Real.exp (-(u ^ 2 / 2))) *
              (((m - k).factorial : ℝ) * (1 + M) ^ (m - k) * M ^ (K + 1) *
                Real.exp ‖w u‖) := by gcongr
        _ ≤ (m.choose k : ℝ) * (Cg k * (1 + |u|) ^ Ng k * Real.exp (-(u ^ 2 / 2))) *
              (((m - k).factorial : ℝ) * ((1 + Cw) ^ m * (1 + |u|) ^ ((K + 2) * m)) *
                (Cw ^ (K + 1) * (1 + |u|) ^ ((K + 2) * (K + 1)) *
                  (n : ℝ) ^ (-(((s : ℝ) - 1) / 2))) *
                Real.exp ‖w u‖) := by
            rw [← hMK_eq]
            gcongr
        _ = (m.choose k : ℝ) * Cg k * (((m - k).factorial : ℝ) * (1 + Cw) ^ m * Cw ^ (K + 1)) *
              (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) *
              ((1 + |u|) ^ Ng k * (1 + |u|) ^ ((K + 2) * m) *
                (1 + |u|) ^ ((K + 2) * (K + 1))) *
              (Real.exp (-(u ^ 2 / 2)) * Real.exp ‖w u‖) := by ring
        _ ≤ (m.choose k : ℝ) * Cg k * (((m - k).factorial : ℝ) * (1 + Cw) ^ m * Cw ^ (K + 1)) *
              (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * (1 + |u|) ^ N₂ *
              Real.exp (-(3 / 8 : ℝ) * u ^ 2) := by gcongr
    exact (Finset.sum_le_sum hterm_k).trans_eq (by
      simp only [C₂, ← Finset.sum_mul])
  obtain ⟨C₁, N₁, hC₁, hbd₁⟩ := hB1
  obtain ⟨C₂, N₂, hC₂, hbd₂⟩ := hB2
  let Ntot : ℕ := max N₁ N₂
  have hint_B : Integrable (fun u : ℝ ↦ (1 + |u|) ^ Ntot * Real.exp (-(3 / 8 : ℝ) * u ^ 2)) :=
    integrable_one_add_abs_pow_mul_exp_neg_mul_sq Ntot (b := 3 / 8) (by norm_num)
  let I_B : ℝ := ∫ u : ℝ, (1 + |u|) ^ Ntot * Real.exp (-(3 / 8 : ℝ) * u ^ 2)
  have hI_B : 0 ≤ I_B := integral_nonneg fun u ↦ mul_nonneg (by positivity) (Real.exp_pos _).le
  have hhalf_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ (C₁ + C₂) * I_B * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa [mul_zero] using hhalf_lim.const_mul ((C₁ + C₂) * I_B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_atTop.mpr ⟨1, fun n _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  let w : ℝ → ℂ := fun y ↦ ∑ ℓ ∈ Finset.Icc 1 K,
    ((γ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
      (Complex.I * (y : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)
  let gfn : ℝ → ℂ := fun y ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ))
  let B1fn : ℝ → ℂ := fun y ↦ gfn y *
    ((∑ k ∈ Finset.range (K + 1), (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * w y ^ k) -
      (∑ ℓ ∈ Finset.range (K + 1),
        Polynomial.aeval (Complex.I * (y : ℂ)) (edgeworthCharPoly γ ℓ) *
          (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)))
  let B2fn : ℝ → ℂ := fun y ↦ gfn y * expTail (K + 1) (w y)
  have hsplit_fn : (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) + w y) -
        edgeworthCharFun γ s n y) = B1fn + B2fn := by
    ext y
    dsimp only [B1fn, B2fn, gfn, Pi.add_apply]
    have hedge_sum : edgeworthCharFun γ s n y = gfn y * ∑ ℓ ∈ Finset.range (K + 1),
        Polynomial.aeval (Complex.I * (y : ℂ)) (edgeworthCharPoly γ ℓ) *
          (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ) := by
      rw [edgeworthCharFun_def, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K),
        show Finset.Ico 1 (K + 1) = Finset.Icc 1 K from Finset.Ico_succ_right_eq_Icc 1 K,
        show s - 2 = K from rfl]
      simp [gfn]
    have hexp_sum : Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) + w y) =
        gfn y * ((∑ k ∈ Finset.range (K + 1), (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * w y ^ k) +
          expTail (K + 1) (w y)) := by
      rw [Complex.exp_add]
      congr 1
      dsimp only [expTail]
      have hdiv : ∀ k : ℕ, (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) * w y ^ k =
          w y ^ k / (k.factorial : ℂ) := fun k ↦ by
        push_cast; ring
      simp_rw [hdiv]
      ring
    rw [hexp_sum, hedge_sum]
    ring
  have hcd_lhs : ContDiff ℝ ⊤ (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) + w y)) := by
    refine Complex.contDiff_exp.comp ?_
    have hw_cd : ContDiff ℝ ⊤ w := ContDiff.sum fun ℓ _ ↦
      (contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow (ℓ + 2))).mul
        contDiff_const
    have hg_cd : ContDiff ℝ ⊤ (fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2 / 2))).neg
    exact hg_cd.add hw_cd
  have hcd_edge : ContDiff ℝ ⊤ (edgeworthCharFun γ s n) := contDiff_edgeworthCharFun γ s n
  have hcd_B1 : ContDiff ℝ ⊤ B1fn := by
    have hw_cd : ContDiff ℝ ⊤ w := ContDiff.sum fun ℓ _ ↦
      (contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow (ℓ + 2))).mul
        contDiff_const
    have hg_cd : ContDiff ℝ ⊤ gfn :=
      Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2 / 2))).neg
    have hp_cd : ContDiff ℝ ⊤ (fun y : ℝ ↦ ∑ ℓ ∈ Finset.range (K + 1),
        Polynomial.aeval (Complex.I * (y : ℂ)) (edgeworthCharPoly γ ℓ) *
          (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ)) := by
      refine ContDiff.sum fun ℓ _ ↦ ContDiff.mul ?_ contDiff_const
      let Qℓ : Polynomial ℂ :=
        ((edgeworthCharPoly γ ℓ).map (algebraMap ℝ ℂ)).comp (Polynomial.C Complex.I * Polynomial.X)
      have heq :
          (fun y : ℝ ↦ Polynomial.aeval (Complex.I * (y : ℂ)) (edgeworthCharPoly γ ℓ)) =
            fun y : ℝ ↦ Qℓ.eval (y : ℂ) := by
        ext y
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        simp [Qℓ]
      rw [heq]
      exact contDiff_ofReal_poly_eval Qℓ
    exact hg_cd.mul ((ContDiff.sum fun k _ ↦ contDiff_const.mul (hw_cd.pow k)).sub hp_cd)
  have hcd_B2 : ContDiff ℝ ⊤ B2fn := by
    have hw_cd : ContDiff ℝ ⊤ w := ContDiff.sum fun ℓ _ ↦
      (contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow (ℓ + 2))).mul
        contDiff_const
    have hg_cd : ContDiff ℝ ⊤ gfn :=
      Complex.contDiff_exp.comp
        (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2 / 2))).neg
    exact hg_cd.mul (((contDiff_expTail (K + 1)).restrict_scalars ℝ).comp hw_cd)
  have hint_lhs : Integrable (fun u : ℝ ↦
      ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) + w y)) u -
        iteratedDeriv m (edgeworthCharFun γ s n) u‖)
      (volume.restrict (Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n))) := by
    have hc1 := hcd_lhs.continuous_iteratedDeriv m (by simp)
    have hc2 := hcd_edge.continuous_iteratedDeriv m (by simp)
    exact (hc1.sub hc2).norm.continuousOn.integrableOn_Icc
  have hmono : ∀ u ∈ Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n),
      ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) + w y)) u -
        iteratedDeriv m (edgeworthCharFun γ s n) u‖ ≤
      ((C₁ + C₂) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2))) *
        ((1 + |u|) ^ Ntot * Real.exp (-(3 / 8 : ℝ) * u ^ 2)) := fun u hu ↦ by
    have hu_abs : |u| ≤ ε₂ * Real.sqrt n := abs_le.mpr hu
    have hsub_eq : iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) + w y)) u -
        iteratedDeriv m (edgeworthCharFun γ s n) u =
        iteratedDeriv m B1fn u + iteratedDeriv m B2fn u := by
      rw [← iteratedDeriv_fun_sub (hcd_lhs.contDiffAt.of_le le_top)
        (hcd_edge.contDiffAt.of_le le_top)]
      change iteratedDeriv m (fun y ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) + w y) -
        edgeworthCharFun γ s n y) u = _
      rw [hsplit_fn, iteratedDeriv_add (hcd_B1.contDiffAt.of_le le_top)
        (hcd_B2.contDiffAt.of_le le_top)]
    have h1u : 1 ≤ 1 + |u| := by linarith [abs_nonneg u]
    have hexp_le : Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (-(3 / 8 : ℝ) * u ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
    have hb1 : ‖iteratedDeriv m B1fn u‖ ≤
        C₁ * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * (1 + |u|) ^ Ntot *
          Real.exp (-(3 / 8 : ℝ) * u ^ 2) := by
      refine (hbd₁ n hn u).trans ?_
      gcongr
      · exact le_max_left _ _
    have hb2 : ‖iteratedDeriv m B2fn u‖ ≤
        C₂ * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * (1 + |u|) ^ Ntot *
          Real.exp (-(3 / 8 : ℝ) * u ^ 2) := by
      refine (hbd₂ n hn u hu_abs).trans ?_
      gcongr
      · exact le_max_right _ _
    rw [hsub_eq]
    refine (norm_add_le _ _).trans ?_
    calc ‖iteratedDeriv m B1fn u‖ + ‖iteratedDeriv m B2fn u‖
        ≤ C₁ * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * (1 + |u|) ^ Ntot *
            Real.exp (-(3 / 8 : ℝ) * u ^ 2) +
          C₂ * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) * (1 + |u|) ^ Ntot *
            Real.exp (-(3 / 8 : ℝ) * u ^ 2) := add_le_add hb1 hb2
      _ = ((C₁ + C₂) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2))) *
            ((1 + |u|) ^ Ntot * Real.exp (-(3 / 8 : ℝ) * u ^ 2)) := by ring
  have hint_rhs : IntegrableOn
      (fun u : ℝ ↦ ((C₁ + C₂) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2))) *
        ((1 + |u|) ^ Ntot * Real.exp (-(3 / 8 : ℝ) * u ^ 2)))
      (Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n)) :=
    (hint_B.const_mul ((C₁ + C₂) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)))).integrableOn
  have hset := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hmono
  have hle_tot : ∫ u in Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n),
        ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) + w y)) u -
          iteratedDeriv m (edgeworthCharFun γ s n) u‖ ≤
      ((C₁ + C₂) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2))) * I_B := by
    refine hset.trans ?_
    refine (setIntegral_le_integral (hint_B.const_mul _) (ae_of_all _ fun u ↦ ?_)).trans_eq ?_
    · positivity
    · exact integral_const_mul _ _
  have hpow_comb : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2)) =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]
    congr 1; ring
  have hres : (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ∫ u in Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n),
          ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) + w y)) u -
            iteratedDeriv m (edgeworthCharFun γ s n) u‖ ≤
      (C₁ + C₂) * I_B * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
          ∫ u in Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n),
            ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) + w y)) u -
              iteratedDeriv m (edgeworthCharFun γ s n) u‖
        ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
            (((C₁ + C₂) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2))) * I_B) :=
          mul_le_mul_of_nonneg_left hle_tot (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (C₁ + C₂) * I_B *
            ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * (n : ℝ) ^ (-(((s : ℝ) - 1) / 2))) := by ring
      _ = (C₁ + C₂) * I_B * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hpow_comb]
  simpa only [w, K] using hres

/-! ### 4. Full `L¹` Characteristic Approximation -/

/-- Weighted `L¹` convergence of `iteratedDeriv m (fun y ↦ (charFun μ (y / √n)) ^ n)` to
`iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n)` on `[-π √n / h, π √n / h]` plus
the Edgeworth frequency tail outside `[-π √n / h, π √n / h]`, at rate `o(n ^ (-(s - 2) / 2))`. -/
theorem tendsto_lattice_edgeworth_fourier_l1 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a h : ℝ} (hmax : IsMaximalLatticeSpan μ a h) {s m : ℕ} (hs : 2 ≤ s) (hms : m ≤ s)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ s) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ((∫ u in Set.Icc (-(Real.pi * Real.sqrt n / h)) (Real.pi * Real.sqrt n / h),
          ‖iteratedDeriv m (fun y : ℝ ↦ (charFun μ (y / Real.sqrt n)) ^ n) u -
            iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖) +
         ∫ u in (Set.Icc (-(Real.pi * Real.sqrt n / h)) (Real.pi * Real.sqrt n / h))ᶜ,
          ‖iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖))
      atTop (𝓝 0) := by
  have hh_pos : 0 < h := hmax.isLatticeLaw.pos_span
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨ε₀, hε₀_pos, _, hA⟩ :=
    exists_radius_charFun_pow_sub_cumulantExp_le hs hms hint hmean hvar (η / 5) (by positivity)
  let ε₁ : ℝ := min ε₀ (Real.pi / h)
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos (div_pos Real.pi_pos hh_pos)
  obtain ⟨ε₂, hε₂_pos, hε₂_le, hB⟩ :=
    exists_radius_cumulantExp_sub_edgeworthCharFun_tendsto
      (measureMomentCumulant μ) (m := m) hs hε₁_pos
  have hε₂_le₀ : ε₂ ≤ ε₀ := hε₂_le.trans (min_le_left _ _)
  have hε₂_le_pi : ε₂ ≤ Real.pi / h := hε₂_le.trans (min_le_right _ _)
  have hB_ev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ∫ u in Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n),
          ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) +
              ∑ ℓ ∈ Finset.Icc 1 (s - 2),
                ((measureMomentCumulant μ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
                  (Complex.I * (y : ℂ)) ^ (ℓ + 2) *
                  (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ))) u -
            iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖ < η / 5 := by
    have hbm := eventually_atTop.mpr (Metric.tendsto_atTop.mp hB (η / 5) (by positivity))
    filter_upwards [hbm, eventually_ge_atTop 1] with n hn _
    have hnn : 0 ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ∫ u in Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n),
          ‖iteratedDeriv m (fun y : ℝ ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) +
              ∑ ℓ ∈ Finset.Icc 1 (s - 2),
                ((measureMomentCumulant μ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
                  (Complex.I * (y : ℂ)) ^ (ℓ + 2) *
                  (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ))) u -
            iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖ :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
  have htail_edge_ev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ∫ u in (Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n))ᶜ,
          ‖iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖ < η / 5 := by
    have ht := tendsto_edgeworthCharFun_tail (measureMomentCumulant μ) s m hε₂_pos
    have htm := eventually_atTop.mpr (Metric.tendsto_atTop.mp ht (η / 5) (by positivity))
    filter_upwards [htm] with n hn
    have hnn : 0 ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ∫ u in (Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n))ᶜ,
          ‖iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖ :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (setIntegral_nonneg measurableSet_Icc.compl fun _ _ ↦ norm_nonneg _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
  have htail_pi_ev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ∫ u in (Set.Icc (-(Real.pi * Real.sqrt n / h)) (Real.pi * Real.sqrt n / h))ᶜ,
          ‖iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖ < η / 5 := by
    have ht := tendsto_edgeworthCharFun_tail
      (measureMomentCumulant μ) s m (div_pos Real.pi_pos hh_pos)
    have htm := eventually_atTop.mpr (Metric.tendsto_atTop.mp ht (η / 5) (by positivity))
    filter_upwards [htm] with n hn
    have hnn : 0 ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
        ∫ u in (Set.Icc (-(Real.pi / h * Real.sqrt n)) (Real.pi / h * Real.sqrt n))ᶜ,
          ‖iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖ :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (setIntegral_nonneg measurableSet_Icc.compl fun _ _ ↦ norm_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
    simpa only [mul_div_right_comm, neg_div] using hn
  obtain ⟨ρ, hρ_mem, hρ_bd⟩ := hmax.exists_norm_charFun_le hε₂_pos
  have hρ₀ : 0 ≤ ρ := hρ_mem.1
  have hρ₁ : ρ < 1 := hρ_mem.2
  let B : ℝ := 1 + ∫ x : ℝ, |x| ^ s ∂μ
  have hB_nn : 0 ≤ B := by
    have hint_nn : 0 ≤ ∫ x : ℝ, |x| ^ s ∂μ := integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) s
    linarith
  have hmom_le : ∀ k ∈ Finset.Icc 1 m, ∫ x : ℝ, |x| ^ k ∂μ ≤ B := fun k hk ↦ by
    have hk_le : k ≤ s := (Finset.mem_Icc.mp hk).2.trans hms
    have hk_int : Integrable (fun x : ℝ ↦ |x| ^ k) μ :=
      ((integrable_const (1 : ℝ)).add hint).mono'
        (by fun_prop : Continuous (fun x : ℝ ↦ |x| ^ k)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) _)]
          dsimp only [Pi.add_apply]
          rcases le_or_gt |x| 1 with hx | hx
          · linarith [pow_le_one₀ (abs_nonneg x) hx (n := k), pow_nonneg (abs_nonneg x) s]
          · linarith [pow_le_pow_right₀ hx.le hk_le])
    have hmono := integral_mono hk_int ((integrable_const (1 : ℝ)).add hint) fun x ↦ by
      dsimp only [Pi.add_apply]
      rcases le_or_gt |x| 1 with hx | hx
      · linarith [pow_le_one₀ (abs_nonneg x) hx (n := k), pow_nonneg (abs_nonneg x) s]
      · linarith [pow_le_pow_right₀ hx.le hk_le]
    simpa [B, integral_add (integrable_const 1) hint, integral_const, probReal_univ] using hmono
  let C_out : ℝ := (m.factorial : ℝ) * (1 + B) ^ m * (2 * Real.pi / h)
  have hC_out : 0 ≤ C_out := by positivity
  have hout_ev : ∀ᶠ n : ℕ in atTop,
      C_out * ((n : ℝ) ^ (((s : ℝ) - 1) / 2 + (m : ℝ)) * ρ ^ (n - m)) < η / 5 := by
    have hlim := ((tendsto_rpow_mul_pow_nat (p := ((s : ℝ) - 1) / 2 + (m : ℝ))
      hρ₀ hρ₁ m).const_mul C_out)
    rw [mul_zero] at hlim
    have hm := eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim (η / 5) (by positivity))
    filter_upwards [hm, eventually_ge_atTop m] with n hn _
    have hnn : 0 ≤ C_out * ((n : ℝ) ^ (((s : ℝ) - 1) / 2 + (m : ℝ)) * ρ ^ (n - m)) := by
      positivity
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn
  have hall := (hB_ev.and (htail_edge_ev.and (htail_pi_ev.and
    (hout_ev.and (eventually_ge_atTop (max 1 m))))))
  rw [eventually_atTop] at hall
  obtain ⟨N, hN⟩ := hall
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hBn, htail_e, htail_p, hout_n, hnm⟩ := hN n hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hnm
  have hmn : m ≤ n := (le_max_right _ _).trans hnm
  have hn_pos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hφ : ContDiff ℝ s (charFun μ) := contDiff_charFun_of_integrable_abs_pow hint
  have hφ_n : ContDiff ℝ m (fun y : ℝ ↦ (charFun μ (y / Real.sqrt n)) ^ n) :=
    ((hφ.comp (contDiff_id.div_const _)).pow n).of_le (by exact_mod_cast hms)
  have hedge_cd : ContDiff ℝ m (edgeworthCharFun (measureMomentCumulant μ) s n) :=
    (contDiff_edgeworthCharFun (measureMomentCumulant μ) s n).of_le le_top
  let J : Set ℝ := Set.Icc (-(Real.pi * Real.sqrt n / h)) (Real.pi * Real.sqrt n / h)
  let J₁ : Set ℝ := Set.Icc (-(ε₂ * Real.sqrt n)) (ε₂ * Real.sqrt n)
  let J₀ : Set ℝ := Set.Icc (-(ε₀ * Real.sqrt n)) (ε₀ * Real.sqrt n)
  have hJ₁_sub_J : J₁ ⊆ J := fun u hu ↦ by
    have h1 : -(Real.pi * Real.sqrt n / h) ≤ -(ε₂ * Real.sqrt n) := by
      rw [neg_le_neg_iff, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hε₂_le_pi hn_pos.le
    have h2 : ε₂ * Real.sqrt n ≤ Real.pi * Real.sqrt n / h := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right hε₂_le_pi hn_pos.le
    exact ⟨h1.trans hu.1, hu.2.trans h2⟩
  have hJ₁_sub_J₀ : J₁ ⊆ J₀ := fun u hu ↦ by
    have h1 : -(ε₀ * Real.sqrt n) ≤ -(ε₂ * Real.sqrt n) := by
      rw [neg_le_neg_iff]; exact mul_le_mul_of_nonneg_right hε₂_le₀ hn_pos.le
    have h2 : ε₂ * Real.sqrt n ≤ ε₀ * Real.sqrt n :=
      mul_le_mul_of_nonneg_right hε₂_le₀ hn_pos.le
    exact ⟨h1.trans hu.1, hu.2.trans h2⟩
  let D : ℝ → ℝ := fun u ↦ ‖iteratedDeriv m (fun y : ℝ ↦ (charFun μ (y / Real.sqrt n)) ^ n) u -
    iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖
  have hD_cont : Continuous D :=
    ((hφ_n.continuous_iteratedDeriv m le_rfl).sub
      (hedge_cd.continuous_iteratedDeriv m le_rfl)).norm
  have hD_int_J : IntegrableOn D J := hD_cont.continuousOn.integrableOn_Icc
  have hD_split : ∫ u in J, D u = (∫ u in J₁, D u) + (∫ u in J \ J₁, D u) := by
    have hcompl := setIntegral_sdiff measurableSet_Icc hD_int_J hJ₁_sub_J
    linarith
  have hinner_bd : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J₁, D u < 2 * (η / 5) := by
    let Pfn : ℝ → ℂ := fun y ↦ Complex.exp (-((y ^ 2 / 2 : ℝ) : ℂ) +
      ∑ ℓ ∈ Finset.Icc 1 (s - 2),
        ((measureMomentCumulant μ (ℓ + 2) / ((ℓ + 2).factorial : ℝ) : ℝ) : ℂ) *
          (Complex.I * (y : ℂ)) ^ (ℓ + 2) * (((Real.sqrt n)⁻¹ ^ ℓ : ℝ) : ℂ))
    let DA : ℝ → ℝ := fun u ↦
      ‖iteratedDeriv m (fun y : ℝ ↦ (charFun μ (y / Real.sqrt n)) ^ n) u - iteratedDeriv m Pfn u‖
    let DB : ℝ → ℝ := fun u ↦
      ‖iteratedDeriv m Pfn u - iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖
    have hPfn_cd : ContDiff ℝ m Pfn := by
      refine (Complex.contDiff_exp.comp ?_).of_le le_top
      have hq : ContDiff ℝ ⊤ (fun y : ℝ ↦ -((y ^ 2 / 2 : ℝ) : ℂ)) :=
        (Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ⊤ (fun y : ℝ ↦ y ^ 2 / 2))).neg
      refine hq.add (ContDiff.sum fun ℓ _ ↦ ?_)
      exact (contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow (ℓ + 2))).mul
        contDiff_const
    have hDA_int_J₀ : IntegrableOn DA J₀ :=
      (((hφ_n.continuous_iteratedDeriv m le_rfl).sub
        (hPfn_cd.continuous_iteratedDeriv m le_rfl)).norm.continuousOn).integrableOn_Icc
    have hDA_int_J₁ : IntegrableOn DA J₁ := hDA_int_J₀.mono_set hJ₁_sub_J₀
    have hDB_int_J₁ : IntegrableOn DB J₁ :=
      (((hPfn_cd.continuous_iteratedDeriv m le_rfl).sub
        (hedge_cd.continuous_iteratedDeriv m le_rfl)).norm.continuousOn).integrableOn_Icc
    have hD_le_AB : ∫ u in J₁, D u ≤ (∫ u in J₁, DA u) + ∫ u in J₁, DB u := by
      rw [← integral_add hDA_int_J₁ hDB_int_J₁]
      refine setIntegral_mono_on (hD_int_J.mono_set hJ₁_sub_J) (hDA_int_J₁.add hDB_int_J₁)
        measurableSet_Icc fun u _ ↦ ?_
      dsimp only [D, DA, DB]
      simpa using norm_sub_le_norm_sub_add_norm_sub
        (iteratedDeriv m (fun y ↦ (charFun μ (y / Real.sqrt n)) ^ n) u)
        (iteratedDeriv m Pfn u)
        (iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u)
    have hDA_J₀ : ∫ u in J₁, DA u ≤ ∫ u in J₀, DA u :=
      setIntegral_mono_set hDA_int_J₀ (ae_of_all _ fun u ↦ norm_nonneg _)
        (Eventually.of_forall fun u hu ↦ hJ₁_sub_J₀ hu)
    have hAn : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J₁, DA u ≤ η / 5 :=
      (mul_le_mul_of_nonneg_left hDA_J₀
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (hA n hn1)
    change (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J₁, DB u < η / 5 at hBn
    have hstep1 : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J₁, D u ≤
        ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J₁, DA u) +
          (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J₁, DB u := by
      calc (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J₁, D u
          ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ((∫ u in J₁, DA u) + ∫ u in J₁, DB u) :=
            mul_le_mul_of_nonneg_left hD_le_AB (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J₁, DA u) +
              (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J₁, DB u := by ring
    linarith
  have houter_bd : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J \ J₁, D u < 2 * (η / 5) := by
    let Dφ : ℝ → ℝ := fun u ↦ ‖iteratedDeriv m (fun y : ℝ ↦ (charFun μ (y / Real.sqrt n)) ^ n) u‖
    let Dq : ℝ → ℝ := fun u ↦ ‖iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖
    have hDφ_int : IntegrableOn Dφ (J \ J₁) :=
      ((hφ_n.continuous_iteratedDeriv m le_rfl).norm.continuousOn.integrableOn_Icc).mono_set
        sdiff_subset
    have hDq_int_compl : IntegrableOn Dq J₁ᶜ :=
      (integrable_iteratedDeriv_edgeworthCharFun (measureMomentCumulant μ) s n m).norm.integrableOn
    have hDq_int : IntegrableOn Dq (J \ J₁) :=
      hDq_int_compl.mono_set (fun u hu ↦ hu.2)
    have hD_le_out : ∫ u in J \ J₁, D u ≤ (∫ u in J \ J₁, Dφ u) + ∫ u in J \ J₁, Dq u := by
      rw [← integral_add hDφ_int hDq_int]
      refine setIntegral_mono_on (hD_int_J.mono_set sdiff_subset) (hDφ_int.add hDq_int)
        (measurableSet_Icc.diff measurableSet_Icc) fun u _ ↦ norm_sub_le _ _
    have hDq_le : ∫ u in J \ J₁, Dq u ≤ ∫ u in J₁ᶜ, Dq u :=
      setIntegral_mono_set hDq_int_compl (ae_of_all _ fun u ↦ norm_nonneg _)
        (Eventually.of_forall fun u hu ↦ hu.2)
    have hDφ_pt : ∀ u ∈ J \ J₁, Dφ u ≤
        (m.factorial : ℝ) * (n : ℝ) ^ m * (1 + B) ^ m * ρ ^ (n - m) := by
      intro u hu
      have huJ := hu.1
      have huJ₁ := hu.2
      have hu_pi : |u / Real.sqrt n| ≤ Real.pi / h := by
        have huJ' := huJ
        rw [Set.mem_Icc] at huJ'
        have hpi_eq : Real.pi * Real.sqrt n / h = Real.pi / h * Real.sqrt n := by ring
        rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos, abs_le]
        constructor <;> linarith [huJ'.1, huJ'.2, hpi_eq]
      have hu_eps : ε₂ ≤ |u / Real.sqrt n| := by
        rw [abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos]
        by_contra hlt
        push Not at hlt
        exact huJ₁ (abs_le.mp hlt.le)
      have hfu : ‖charFun μ (u / Real.sqrt n)‖ ≤ ρ := hρ_bd (u / Real.sqrt n) hu_eps hu_pi
      have hcd_f : ContDiffAt ℝ m (fun y : ℝ ↦ charFun μ (y / Real.sqrt n)) u :=
        (hφ.comp (contDiff_id.div_const _)).contDiffAt.of_le (by exact_mod_cast hms)
      have hder_f : ∀ k ∈ Finset.Icc 1 m,
          ‖iteratedDeriv k (fun y : ℝ ↦ charFun μ (y / Real.sqrt n)) u‖ ≤ B := fun k hk ↦ by
        have hrew : (fun y : ℝ ↦ charFun μ (y / Real.sqrt n)) =
            fun y : ℝ ↦ charFun μ ((Real.sqrt n)⁻¹ * y) := by
          ext y; rw [div_eq_inv_mul]
        rw [hrew, TauCeti.iteratedDeriv_comp_mul_left, norm_smul, norm_pow, Real.norm_eq_abs,
          abs_inv, abs_of_pos hn_pos]
        have h1 : (Real.sqrt n)⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hn_pos.le)
          (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by exact_mod_cast hn1)))
        have h2 := (norm_iteratedDeriv_charFun_le
          ((Finset.mem_Icc.mp hk).2.trans hms) hint ((Real.sqrt n)⁻¹ * u)).trans (hmom_le k hk)
        calc (Real.sqrt n)⁻¹ ^ k * ‖iteratedDeriv k (charFun μ) ((Real.sqrt n)⁻¹ * u)‖
            ≤ 1 * B := by gcongr
          _ = B := one_mul _
      exact norm_iteratedDeriv_pow_le hmn hρ₀ hρ₁.le hB_nn hcd_f hfu hder_f
    have hvol_J : volume.real J = 2 * Real.pi * Real.sqrt n / h := by
      rw [Real.volume_real_Icc_of_le (by linarith [div_pos (mul_pos Real.pi_pos hn_pos) hh_pos])]
      ring
    have hDφ_int_le : ∫ u in J \ J₁, Dφ u ≤
        (m.factorial : ℝ) * (n : ℝ) ^ m * (1 + B) ^ m * ρ ^ (n - m) *
          (2 * Real.pi * Real.sqrt n / h) := by
      have hconst_int : IntegrableOn
          (fun _ : ℝ ↦ (m.factorial : ℝ) * (n : ℝ) ^ m * (1 + B) ^ m * ρ ^ (n - m)) (J \ J₁) :=
        integrableOn_const (hs := measure_Icc_lt_top.trans_le' (measure_mono sdiff_subset) |>.ne)
      refine (setIntegral_mono_on hDφ_int hconst_int
        (measurableSet_Icc.diff measurableSet_Icc) hDφ_pt).trans ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real (J \ J₁))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (measureReal_mono sdiff_subset measure_Icc_lt_top.ne).trans_eq hvol_J
    have hpow_alg : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ((n : ℝ) ^ m * Real.sqrt n) =
        (n : ℝ) ^ (((s : ℝ) - 1) / 2 + (m : ℝ)) := by
      rw [← Real.rpow_natCast (n : ℝ) m, Real.sqrt_eq_rpow,
        ← Real.rpow_add (Nat.cast_pos.mpr hn1), ← Real.rpow_add (Nat.cast_pos.mpr hn1)]
      congr 1; ring
    have hDφ_tot : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J \ J₁, Dφ u < η / 5 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hDφ_int_le
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
      have hrew : (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
            ((m.factorial : ℝ) * (n : ℝ) ^ m * (1 + B) ^ m * ρ ^ (n - m) *
              (2 * Real.pi * Real.sqrt n / h)) =
          C_out * (((n : ℝ) ^ (((s : ℝ) - 2) / 2) *
            ((n : ℝ) ^ m * Real.sqrt n)) * ρ ^ (n - m)) := by
        dsimp only [C_out]; ring
      rwa [hrew, hpow_alg]
    have hDq_tot : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J \ J₁, Dq u < η / 5 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hDq_le
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) htail_e
    have hstep2 : (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J \ J₁, D u ≤
        ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J \ J₁, Dφ u) +
          (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J \ J₁, Dq u := by
      calc (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J \ J₁, D u
          ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ((∫ u in J \ J₁, Dφ u) + ∫ u in J \ J₁, Dq u) :=
            mul_le_mul_of_nonneg_left hD_le_out (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = ((n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J \ J₁, Dφ u) +
              (n : ℝ) ^ (((s : ℝ) - 2) / 2) * ∫ u in J \ J₁, Dq u := by ring
    linarith
  have hnonneg : 0 ≤ (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      ((∫ u in J, D u) +
        ∫ u in Jᶜ, ‖iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (add_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
        (setIntegral_nonneg measurableSet_Icc.compl fun _ _ ↦ norm_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  change (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      ((∫ u in J, D u) +
        ∫ u in Jᶜ, ‖iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖) < η
  change (n : ℝ) ^ (((s : ℝ) - 2) / 2) *
      ∫ u in Jᶜ, ‖iteratedDeriv m (edgeworthCharFun (measureMomentCumulant μ) s n) u‖ <
        η / 5 at htail_p
  rw [hD_split, mul_add, mul_add]
  linarith

end ProbabilityTheory
