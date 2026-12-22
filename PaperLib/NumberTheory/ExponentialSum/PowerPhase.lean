module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import PaperLib.NumberTheory.ExponentialSum.KthDerivative
import PaperLib.NumberTheory.ExponentialSum.KusminLandau

/-!
# Van der Corput Exponential Sum Bounds for Real-Power Monomial Phases

This module specializes van der Corput's $k$-th derivative exponential sum estimates and the
Kusmin--Landau first-derivative inequality to real-power monomial phases $\alpha x^\theta$
($\theta > 1$, $\theta \notin \mathbb{Z}$):

- `CircleMethod.norm_sum_Ioc_stdExp_rpow_le`: dyadic power-saving bound for
  $\sum_{\lfloor X \rfloor < x \le \lfloor 2X \rfloor} e(\alpha x^\theta)$.
- `CircleMethod.norm_sum_Icc_one_stdExp_rpow_le`: full-prefix power-saving bound for
  $\sum_{1 \le x \le P} e(\alpha x^\theta)$.
- `CircleMethod.not_norm_sum_Ioc_stdExp_rpow_le_of_nat` and
  `CircleMethod.not_norm_sum_Ioc_stdExp_rpow_le_at_two`: sharpness of the non-integrality
  hypothesis at integer exponents $\theta \in \mathbb{N}$ (and $\theta = 2$).

## References

* Ataleshvara Bhargava, *Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem*,
  arXiv:2608.18356 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace CircleMethod

/-! ### Monomial real-exponent specialization -/

section RealPower

private lemma iteratedDeriv_const_mul_rpow_of_pos (α θ : ℝ) :
    ∀ (j : ℕ) {x : ℝ}, 0 < x →
      iteratedDeriv j (fun t : ℝ ↦ α * t ^ θ) x =
        α * (∏ i ∈ Finset.range j, (θ - (i : ℝ))) * x ^ (θ - (j : ℝ))
  | 0, x, _ => by simp
  | j + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (fun t : ℝ ↦ α * t ^ θ) =ᶠ[nhds x]
        fun t : ℝ ↦ α * (∏ i ∈ Finset.range j, (θ - (i : ℝ))) * t ^ (θ - (j : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact iteratedDeriv_const_mul_rpow_of_pos α θ j ht
    rw [hev.deriv_eq,
      (((Real.hasDerivAt_rpow_const (p := θ - (j : ℝ)) (Or.inl hx.ne')).const_mul _)).deriv,
      Finset.prod_range_succ, Nat.cast_succ]; ring_nf

private lemma rpow_interval_bounds {x X e : ℝ} (hX : 0 < X) (hx_lo : X / 2 ≤ x)
    (hx_hi : x ≤ 2 * X) :
    (2 : ℝ) ^ (-|e|) * X ^ e ≤ x ^ e ∧ x ^ e ≤ (2 : ℝ) ^ |e| * X ^ e := by
  have hx_pos : 0 < x := by linarith
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he]
    refine ⟨?_, (Real.rpow_le_rpow hx_pos.le hx_hi he).trans_eq (Real.mul_rpow zero_le_two hX.le)⟩
    calc (2 : ℝ) ^ (-e) * X ^ e = (X / 2) ^ e := by
          rw [div_eq_mul_inv, Real.mul_rpow hX.le (by norm_num), ← Real.rpow_neg_one 2,
            ← Real.rpow_mul zero_le_two, mul_comm (X ^ e), neg_one_mul]
      _ ≤ x ^ e := Real.rpow_le_rpow (by positivity) hx_lo he
  · rw [abs_of_neg he]
    refine ⟨?_, ?_⟩
    · rw [show (2 : ℝ) ^ (- -e) = (2 : ℝ) ^ e by rw [neg_neg], ← Real.mul_rpow zero_le_two hX.le]
      exact Real.rpow_le_rpow_of_nonpos hx_pos hx_hi he.le
    · calc x ^ e ≤ (X / 2) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) hx_lo he.le
        _ = (2 : ℝ) ^ (-e) * X ^ e := by
            rw [div_eq_mul_inv, Real.mul_rpow hX.le (by norm_num), ← Real.rpow_neg_one 2,
              ← Real.rpow_mul zero_le_two, mul_comm (X ^ e), neg_one_mul]

private lemma rpow_deriv_on_dyadic {θ X α : ℝ} (j : ℕ) (hθ_nint : ∀ m : ℤ, θ ≠ m)
    (hX : 1 ≤ X) (hα : α ≠ 0) :
    let Pj := |∏ i ∈ Finset.range j, (θ - (i : ℝ))|
    let aj := Pj * (2 : ℝ) ^ (-|θ - (j : ℝ)|)
    let cj := (2 : ℝ) ^ (2 * |θ - (j : ℝ)|)
    ⌊X⌋₊ ≤ ⌊2 * X⌋₊ ∧ 0 < aj * |α| * X ^ (θ - (j : ℝ)) ∧ 1 ≤ cj ∧
      ContDiffOn ℝ ⊤ (fun t : ℝ ↦ α * t ^ θ) (Set.Icc (⌊X⌋₊ : ℝ) (⌊2 * X⌋₊ : ℝ)) ∧
      ∀ x ∈ Set.Ioo (⌊X⌋₊ : ℝ) (⌊2 * X⌋₊ : ℝ),
        aj * |α| * X ^ (θ - (j : ℝ)) ≤ |iteratedDeriv j (fun t : ℝ ↦ α * t ^ θ) x| ∧
          |iteratedDeriv j (fun t : ℝ ↦ α * t ^ θ) x| ≤ cj * (aj * |α| * X ^ (θ - (j : ℝ))) := by
  intro Pj aj cj
  have hPj : 0 < Pj := by
    rw [abs_pos, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ sub_ne_zero.mpr (by exact_mod_cast hθ_nint i)
  have hX_pos : 0 < X := by linarith
  have hM1 : (1 : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by simpa using hX)
  refine ⟨Nat.floor_mono (by linarith),
    mul_pos (mul_pos (mul_pos hPj (by positivity)) (abs_pos.mpr hα))
      (Real.rpow_pos_of_pos hX_pos _),
    Real.one_le_rpow one_le_two (by positivity),
    fun t ht ↦ (contDiffAt_const.mul
      (Real.contDiffAt_rpow_const_of_ne (by linarith [ht.1]))).contDiffWithinAt,
    fun x hx ↦ ?_⟩
  have hX_lt := Nat.lt_floor_add_one X; have hN_le := Nat.floor_le (by linarith : 0 ≤ 2 * X)
  have hx_pos : 0 < x := by linarith [hx.1]
  have hx_lo : X / 2 ≤ x := by linarith [hx.1]
  have hx_hi : x ≤ 2 * X := by linarith [hx.2]
  have hpow := rpow_interval_bounds (e := θ - (j : ℝ)) hX_pos hx_lo hx_hi
  rw [iteratedDeriv_const_mul_rpow_of_pos α θ j hx_pos, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
  have hcj_eq : cj * aj = Pj * (2 : ℝ) ^ |θ - (j : ℝ)| := by
    dsimp [cj, aj]; rw [mul_comm (2 ^ (2 * |θ - (j : ℝ)|)), mul_assoc Pj,
      ← Real.rpow_add two_pos, show -|θ - (j : ℝ)| + 2 * |θ - (j : ℝ)| = |θ - (j : ℝ)| by ring]
  refine ⟨(mul_le_mul_of_nonneg_left hpow.1 (by positivity)).trans_eq' (by dsimp [aj]; ring),
    (mul_le_mul_of_nonneg_left hpow.2 (by positivity)).trans_eq ?_⟩
  rw [show cj * (aj * |α| * X ^ (θ - (j : ℝ))) = |α| * (cj * aj) * X ^ (θ - (j : ℝ)) by ring,
    hcj_eq]; ring

private lemma rpow_kth_deriv_step {θ d u_prev v σ : ℝ} {r : ℕ} (hr : 2 ≤ r)
    (hθ_nint : ∀ m : ℤ, θ ≠ m) (hd : 0 < d)
    (hexp_hi : (θ - (r : ℝ) + v) / ((2 ^ r - 2 : ℕ) : ℝ) ≤ -σ)
    (hexp_lo : 1 - 1 / ((2 ^ (r - 2) : ℕ) : ℝ) +
        (u_prev + (r : ℝ) - θ) / ((2 ^ r - 2 : ℕ) : ℝ) ≤ 1 - σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X α : ℝ), 1 ≤ X → d * X ^ (-u_prev) ≤ |α| → |α| ≤ X ^ v →
      ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤ C * X ^ (1 - σ) := by
  set Pr := |∏ i ∈ Finset.range r, (θ - (i : ℝ))|
  set ar := Pr * (2 : ℝ) ^ (-|θ - (r : ℝ)|); set cr := (2 : ℝ) ^ (2 * |θ - (r : ℝ)|)
  have hPr : 0 < Pr := by
    rw [abs_pos, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ sub_ne_zero.mpr (by exact_mod_cast hθ_nint i)
  have har : 0 < ar := mul_pos hPr (by positivity)
  obtain ⟨Cr, hCr_pos, hCr_bd⟩ := norm_sum_Ioc_stdExp_le_kth_deriv hr
    (Real.one_le_rpow one_le_two (by positivity) : 1 ≤ cr)
  set Kr : ℕ := 2 ^ r - 2; set Rr : ℕ := 2 ^ (r - 2)
  have hKr_pos : (0 : ℝ) < (Kr : ℝ) := by
    have : 4 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right two_pos hr
    exact_mod_cast (by omega : 0 < Kr)
  have hRr_ge1 : (1 : ℝ) ≤ (Rr : ℝ) := by exact_mod_cast Nat.one_le_pow (r - 2) 2 two_pos
  set C : ℝ := Cr * (2 * ar ^ (1 / (Kr : ℝ)) +
    (2 : ℝ) ^ (1 - 1 / (Rr : ℝ)) * (ar * d) ^ (-1 / (Kr : ℝ)))
  refine ⟨C, by positivity, fun X α hX hα_lo hα_hi ↦ ?_⟩
  have hX_pos : 0 < X := by linarith
  have hα_pos : 0 < |α| := lt_of_lt_of_le (mul_pos hd (Real.rpow_pos_of_pos hX_pos _)) hα_lo
  obtain ⟨hMN, hlam_pos, _, hcont, hbd_on⟩ := rpow_deriv_on_dyadic r hθ_nint hX (abs_pos.mp hα_pos)
  set lam : ℝ := ar * |α| * X ^ (θ - (r : ℝ))
  have hL_le : ((⌊2 * X⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) ≤ 2 * X := by
    have := Nat.floor_le (by linarith : 0 ≤ 2 * X)
    rw [Nat.cast_sub hMN]; linarith [Nat.cast_nonneg (α := ℝ) ⌊X⌋₊]
  have hlam_hi : lam ≤ ar * X ^ (θ - (r : ℝ) + v) := by
    calc lam = ar * |α| * X ^ (θ - (r : ℝ)) := rfl
      _ ≤ ar * X ^ v * X ^ (θ - (r : ℝ)) := by gcongr
      _ = ar * X ^ (θ - (r : ℝ) + v) := by rw [mul_assoc, ← Real.rpow_add hX_pos]; ring_nf
  have hrpow_hi : lam ^ (1 / (Kr : ℝ)) ≤ ar ^ (1 / (Kr : ℝ)) * X ^ ((θ - (r : ℝ) + v) / (Kr : ℝ)) :=
    (Real.rpow_le_rpow hlam_pos.le hlam_hi (by positivity)).trans_eq
      (by rw [Real.mul_rpow har.le (by positivity), ← Real.rpow_mul hX_pos.le]; congr 2; ring)
  have hterm1 : ((⌊2 * X⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) * lam ^ (1 / (Kr : ℝ)) ≤
      2 * ar ^ (1 / (Kr : ℝ)) * X ^ (1 - σ) := calc
    _ ≤ (2 * X) * (ar ^ (1 / (Kr : ℝ)) * X ^ ((θ - (r : ℝ) + v) / (Kr : ℝ))) :=
        mul_le_mul hL_le hrpow_hi (by positivity) (by positivity)
    _ = 2 * ar ^ (1 / (Kr : ℝ)) * X ^ (1 + (θ - (r : ℝ) + v) / (Kr : ℝ)) := by
        rw [show (2 * X) * (ar ^ (1 / (Kr : ℝ)) * X ^ ((θ - (r : ℝ) + v) / (Kr : ℝ))) =
          2 * ar ^ (1 / (Kr : ℝ)) * (X ^ (1 : ℝ) * X ^ ((θ - (r : ℝ) + v) / (Kr : ℝ))) by
          rw [Real.rpow_one]; ring, ← Real.rpow_add hX_pos]
    _ ≤ 2 * ar ^ (1 / (Kr : ℝ)) * X ^ (1 - σ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)
  have hexp_nn : 0 ≤ 1 - 1 / (Rr : ℝ) := by linarith [div_le_one_of_le₀ hRr_ge1 (by positivity)]
  have hlam_lo : (ar * d) * X ^ (θ - (r : ℝ) - u_prev) ≤ lam := by
    calc (ar * d) * X ^ (θ - (r : ℝ) - u_prev)
        = ar * (d * X ^ (-u_prev)) * X ^ (θ - (r : ℝ)) := by
          rw [show θ - (r : ℝ) - u_prev = -u_prev + (θ - (r : ℝ)) by ring, Real.rpow_add hX_pos]
          ring
      _ ≤ lam := by dsimp [lam]; gcongr
  have hrpow_lo : lam ^ (-1 / (Kr : ℝ)) ≤
      (ar * d) ^ (-1 / (Kr : ℝ)) * X ^ ((u_prev + (r : ℝ) - θ) / (Kr : ℝ)) :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) hlam_lo
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))).trans_eq
      (by rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hX_pos.le]; congr 2; ring)
  have hterm2 : ((⌊2 * X⌋₊ - ⌊X⌋₊ : ℕ) : ℝ) ^ (1 - 1 / (Rr : ℝ)) * lam ^ (-1 / (Kr : ℝ)) ≤
      (2 : ℝ) ^ (1 - 1 / (Rr : ℝ)) * (ar * d) ^ (-1 / (Kr : ℝ)) * X ^ (1 - σ) := calc
    _ ≤ ((2 : ℝ) ^ (1 - 1 / (Rr : ℝ)) * X ^ (1 - 1 / (Rr : ℝ))) *
          ((ar * d) ^ (-1 / (Kr : ℝ)) * X ^ ((u_prev + (r : ℝ) - θ) / (Kr : ℝ))) :=
        mul_le_mul ((Real.rpow_le_rpow (Nat.cast_nonneg _) hL_le hexp_nn).trans_eq
          (Real.mul_rpow zero_le_two hX_pos.le)) hrpow_lo (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (1 - 1 / (Rr : ℝ)) * (ar * d) ^ (-1 / (Kr : ℝ)) *
          X ^ (1 - 1 / (Rr : ℝ) + (u_prev + (r : ℝ) - θ) / (Kr : ℝ)) := by
        rw [show ((2 : ℝ) ^ (1 - 1 / (Rr : ℝ)) * X ^ (1 - 1 / (Rr : ℝ))) *
            ((ar * d) ^ (-1 / (Kr : ℝ)) * X ^ ((u_prev + (r : ℝ) - θ) / (Kr : ℝ))) =
          (2 : ℝ) ^ (1 - 1 / (Rr : ℝ)) * (ar * d) ^ (-1 / (Kr : ℝ)) *
            (X ^ (1 - 1 / (Rr : ℝ)) * X ^ ((u_prev + (r : ℝ) - θ) / (Kr : ℝ))) by ring,
          ← Real.rpow_add hX_pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hexp_lo) (by positivity)
  exact (hCr_bd ⌊X⌋₊ ⌊2 * X⌋₊ (fun t : ℝ ↦ α * t ^ θ) lam hMN hlam_pos hcont hbd_on).trans
    ((mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hCr_pos.le).trans_eq
      (by dsimp [C]; ring))

private lemma rpow_lo_exp_bound {θ σ : ℝ} {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r ≤ k)
    (hσ_half : σ ≤ 1 / 2) (hσ_rterm2 : σ ≤ 3 / ((2 ^ k : ℝ) * ((2 ^ k - 2 : ℕ) : ℝ))) :
    1 - 1 / ((2 ^ (r - 2) : ℕ) : ℝ) +
      ((if r - 1 ≤ 1 then θ - 1 else θ - ((r - 1 : ℕ) : ℝ) + 1 / 2) + (r : ℝ) - θ) /
        ((2 ^ r - 2 : ℕ) : ℝ) ≤ 1 - σ := by
  by_cases hreq2 : r = 2
  · subst hreq2; norm_num; linarith [hσ_half]
  have hu_eq : (if r - 1 ≤ 1 then θ - 1 else θ - ((r - 1 : ℕ) : ℝ) + 1 / 2) =
      θ - ((r - 1 : ℕ) : ℝ) + 1 / 2 := ite_eq_right_iff.mpr fun h ↦ by omega
  have hcast_r1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    simpa using Nat.cast_sub (show 1 ≤ r by omega)
  rw [show ((if r - 1 ≤ 1 then θ - 1 else θ - ((r - 1 : ℕ) : ℝ) + 1 / 2) + (r : ℝ) - θ) /
    ((2 ^ r - 2 : ℕ) : ℝ) = (3 / 2) / ((2 ^ r - 2 : ℕ) : ℝ) by rw [hu_eq, hcast_r1]; congr 1; ring]
  set Kr : ℕ := 2 ^ r - 2; set Rr : ℕ := 2 ^ (r - 2); set Kmax : ℕ := 2 ^ k - 2
  have h4_le : 4 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right two_pos hr2
  have hKr_pos : (0 : ℝ) < (Kr : ℝ) := by exact_mod_cast (by omega : 0 < Kr)
  have hKr_le : (Kr : ℝ) ≤ (Kmax : ℝ) := by
    have := Nat.pow_le_pow_right two_pos hrk; exact_mod_cast (by dsimp [Kr, Kmax]; omega)
  have hRr_eq : (2 ^ r : ℝ) = 4 * (Rr : ℝ) := by
    have h1 : 2 ^ r = 4 * Rr := by
      conv_lhs => rw [show r = (r - 2) + 2 by omega, pow_add]
      dsimp [Rr]; ring
    exact_mod_cast h1
  have h2r_ge8 : (8 : ℝ) ≤ 2 ^ r := by
    exact_mod_cast (show 8 ≤ 2 ^ r by simpa using Nat.pow_le_pow_right two_pos (by omega : 3 ≤ r))
  have h2r_le_2k : (2 ^ r : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.pow_le_pow_right two_pos hrk
  have hcalc : (3 : ℝ) / ((2 ^ k : ℝ) * Kmax) ≤ 1 / (Rr : ℝ) - (3 / 2) / (Kr : ℝ) := by
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul h2r_le_2k hKr_le (by positivity) (by positivity))).trans ?_
    rw [hRr_eq, show 1 / (Rr : ℝ) - 3 / 2 / (Kr : ℝ) =
      (4 * (Kr : ℝ) - 3 / 2 * (4 * (Rr : ℝ))) / (4 * (Rr : ℝ) * (Kr : ℝ)) by
      field_simp [show (Rr : ℝ) ≠ 0 by positivity, hKr_pos.ne']]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hKr_eq2 : (Kr : ℝ) = (2 ^ r : ℝ) - 2 := by
      dsimp [Kr]; exact_mod_cast (Nat.cast_sub (by omega : 2 ≤ 2 ^ r))
    rw [hKr_eq2, ← hRr_eq]; linarith
  linarith [hσ_rterm2]

private lemma rpow_first_deriv_step {θ δ₁ σ X α : ℝ} (hθ : 1 < θ)
    (hσ_δ₁ : σ ≤ δ₁) (hσ_half : σ ≤ 1 / 2) (hX : 1 ≤ X) (hα_lo : X ^ (-θ + δ₁) ≤ |α|)
    (hsmall : |α| ≤ (1 / (4 * θ * (2 : ℝ) ^ (θ - 1))) * X ^ (-(θ - 1))) :
    ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤
      (1 + 1 / θ) * X ^ (1 - σ) := by
  have hX_pos : 0 < X := by linarith
  have hα_pos : 0 < |α| := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hα_lo
  wlog hα_gt : 0 < α generalizing α
  · have hneg := this (α := -α) (by simpa using hα_lo) (by simpa using hsmall)
      (by simpa using hα_pos) (lt_of_le_of_ne (not_lt.mp hα_gt) (abs_pos.mp hα_pos) |> neg_pos.mpr)
    have heq : ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ =
        ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (-α * (x : ℝ) ^ θ)‖ := by
      rw [← norm_star, star_sum]; congr 1
      exact Finset.sum_congr rfl fun x _ ↦ by rw [star_stdExp, neg_mul]
    rwa [heq]
  rw [abs_of_pos hα_gt] at hα_lo hsmall hα_pos
  set lam₁ : ℝ := α * θ * X ^ (θ - 1)
  have hlam₁_pos : 0 < lam₁ := by positivity
  have hstep_bd : ∀ n ∈ Finset.Ico (⌊X⌋₊ + 1) ⌊2 * X⌋₊,
      lam₁ ≤ α * ((n + 1 : ℕ) : ℝ) ^ θ - α * (n : ℝ) ^ θ ∧
        α * ((n + 1 : ℕ) : ℝ) ^ θ - α * (n : ℝ) ^ θ ≤ 1 / 4 := fun n hn ↦ by
    rw [Finset.mem_Ico] at hn
    have hX_lt_n : X ≤ (n : ℝ) := (Nat.lt_floor_add_one X).le.trans (by exact_mod_cast hn.1)
    have hn1_le_2X : ((n + 1 : ℕ) : ℝ) ≤ 2 * X :=
      (by exact_mod_cast hn.2 : ((n + 1 : ℕ) : ℝ) ≤ ⌊2 * X⌋₊).trans (Nat.floor_le (by linarith))
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ θ) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn
    have hderiv : ∀ t ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ θ) (θ * t ^ (θ - 1)) t := fun t ht ↦
      Real.hasDerivAt_rpow_const (p := θ) (Or.inl (lt_of_le_of_lt (Nat.cast_nonneg _) ht.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ θ)
      (fun t ↦ θ * t ^ (θ - 1)) (by exact_mod_cast Nat.lt_succ_self n) hcont hderiv
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring, div_one] at hslope
    have hξ_lo : X ^ (θ - 1) ≤ ξ ^ (θ - 1) :=
      Real.rpow_le_rpow hX_pos.le (hX_lt_n.trans hξ.1.le) (by linarith)
    have hξ_hi : ξ ^ (θ - 1) ≤ (2 * X) ^ (θ - 1) :=
      Real.rpow_le_rpow (by linarith [hξ.1]) (hξ.2.le.trans hn1_le_2X) (by linarith)
    have h2X : (2 * X) ^ (θ - 1) = (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1) :=
      Real.mul_rpow zero_le_two hX_pos.le
    rw [← mul_sub, ← hslope]
    refine ⟨?_, ?_⟩
    · calc lam₁ = α * (θ * X ^ (θ - 1)) := by dsimp [lam₁]; ring
        _ ≤ α * (θ * ξ ^ (θ - 1)) := by gcongr
    · calc α * (θ * ξ ^ (θ - 1)) ≤ α * (θ * (2 * X) ^ (θ - 1)) := by gcongr
        _ = α * (θ * ((2 : ℝ) ^ (θ - 1) * X ^ (θ - 1))) := by rw [h2X]
        _ ≤ (1 / (4 * θ * (2 : ℝ) ^ (θ - 1)) * X ^ (-(θ - 1))) *
              (θ * ((2 : ℝ) ^ (θ - 1) * X ^ (θ - 1))) := by gcongr
        _ = (1 / 4) * (X ^ (-(θ - 1)) * X ^ (θ - 1)) := by field_simp
        _ = 1 / 4 := by rw [← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hmono : ∀ n₁ ∈ Finset.Ico (⌊X⌋₊ + 1) ⌊2 * X⌋₊, ∀ n₂ ∈ Finset.Ico (⌊X⌋₊ + 1) ⌊2 * X⌋₊,
      n₁ ≤ n₂ → α * ((n₁ + 1 : ℕ) : ℝ) ^ θ - α * (n₁ : ℝ) ^ θ ≤
        α * ((n₂ + 1 : ℕ) : ℝ) ^ θ - α * (n₂ : ℝ) ^ θ := fun n₁ hn₁ n₂ hn₂ hle ↦ by
    rcases hle.eq_or_lt with rfl | hlt; · exact le_rfl
    have hcont : ContinuousOn (fun t : ℝ ↦ (t + 1) ^ θ - t ^ θ) (Set.Icc (n₁ : ℝ) (n₂ : ℝ)) :=
      ((continuous_id.add continuous_const).rpow_const (fun _ ↦ Or.inr (by linarith))).sub
        (continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))) |>.continuousOn
    have hderiv : ∀ t ∈ Set.Ioo (n₁ : ℝ) (n₂ : ℝ),
        HasDerivAt (fun x : ℝ ↦ (x + 1) ^ θ - x ^ θ)
          (θ * ((t + 1) ^ (θ - 1) - t ^ (θ - 1))) t := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg _) ht.1
      have hd := (((Real.hasDerivAt_rpow_const (p := θ) (Or.inl (by linarith : t + 1 ≠ 0))).comp t
        ((hasDerivAt_id t).add_const 1)).sub (Real.hasDerivAt_rpow_const (p := θ)
        (Or.inl ht_pos.ne')))
      refine hd.congr_deriv ?_; ring
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ (t + 1) ^ θ - t ^ θ)
      (fun t ↦ θ * ((t + 1) ^ (θ - 1) - t ^ (θ - 1))) (by exact_mod_cast hlt) hcont hderiv
    have hξ_pos : 0 < ξ := lt_of_le_of_lt (Nat.cast_nonneg _) hξ.1
    have hder_nn : 0 ≤ θ * ((ξ + 1) ^ (θ - 1) - ξ ^ (θ - 1)) := mul_nonneg (by linarith)
      (sub_nonneg.mpr (Real.rpow_le_rpow hξ_pos.le (by linarith) (by linarith)))
    have hnum_nn : 0 ≤ ((n₂ : ℝ) + 1) ^ θ - (n₂ : ℝ) ^ θ - (((n₁ : ℝ) + 1) ^ θ - (n₁ : ℝ) ^ θ) :=
      (div_nonneg_iff.mp (hslope.symm ▸ hder_nn)).elim (fun h ↦ h.1)
        (fun h ↦ absurd h.2 (not_le.mpr (sub_pos.mpr (by exact_mod_cast hlt))))
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith
  have hlam₁_le : lam₁ ≤ 1 / 4 := by
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (θ - 1) := Real.one_le_rpow one_le_two (by linarith)
    calc lam₁ = α * θ * 1 * X ^ (θ - 1) := by dsimp [lam₁]; ring
      _ ≤ α * θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1) := by gcongr
      _ ≤ (1 / (4 * θ * (2 : ℝ) ^ (θ - 1)) * X ^ (-(θ - 1))) *
            θ * (2 : ℝ) ^ (θ - 1) * X ^ (θ - 1) := by gcongr
      _ = (1 / 4) * (X ^ (-(θ - 1)) * X ^ (θ - 1)) := by field_simp
      _ = 1 / 4 := by rw [← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hkl := norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) (φ := fun n ↦ α * (n : ℝ) ^ θ)
    hlam₁_pos (hlam₁_le.trans (by norm_num))
    (fun n hn ↦ by
      have h := hstep_bd n hn; simp only [Int.cast_zero, zero_add]
      exact ⟨h.1, by linarith [h.2]⟩)
    (Or.inl hmono)
  have hinv_le : 1 / lam₁ ≤ (1 / θ) * X ^ (1 - δ₁) := by
    have hα_inv : α⁻¹ ≤ X ^ (θ - δ₁) := (inv_anti₀ (Real.rpow_pos_of_pos hX_pos _) hα_lo).trans_eq
      (by rw [← Real.rpow_neg hX_pos.le]; congr 1; ring)
    calc 1 / lam₁ = (1 / θ) * α⁻¹ * X ^ (-(θ - 1)) := by
          dsimp [lam₁]; rw [Real.rpow_neg hX_pos.le]; field_simp
      _ ≤ (1 / θ) * X ^ (θ - δ₁) * X ^ (-(θ - 1)) := by gcongr
      _ = (1 / θ) * X ^ (1 - δ₁) := by rw [mul_assoc, ← Real.rpow_add hX_pos]; congr 2; ring
  have h1_le : (1 : ℝ) ≤ X ^ (1 - σ) := Real.one_le_rpow hX (by linarith)
  have hX_mono : X ^ (1 - δ₁) ≤ X ^ (1 - σ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  calc ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (α * (x : ℝ) ^ θ)‖
      ≤ 1 + (1 / θ) * X ^ (1 - δ₁) := by linarith
    _ ≤ 1 * X ^ (1 - σ) + (1 / θ) * X ^ (1 - σ) := by gcongr; linarith
    _ = (1 + 1 / θ) * X ^ (1 - σ) := by ring

private lemma norm_sum_Ioc_stdExp_rpow_le_aux {θ δ₁ : ℝ} (hθ : 1 < θ)
    (hθ_nint : ∀ m : ℤ, θ ≠ m) (hδ₁0 : 0 < δ₁) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (X α : ℝ), 1 ≤ X →
        X ^ (-θ + δ₁) ≤ |α| → |α| ≤ X ^ (((Nat.ceil θ : ℝ) - θ) / 2) →
        ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤ C * X ^ (1 - σ) := by
  set k : ℕ := Nat.ceil θ
  have hk_ge2 : 2 ≤ k := by
    by_contra! hk_lt; have : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
    linarith [Nat.le_ceil θ]
  have hθ_lt_k : θ < (k : ℝ) := lt_of_le_of_ne (Nat.le_ceil θ) (by exact_mod_cast hθ_nint k)
  set Kmax : ℕ := 2 ^ k - 2
  have hKmax_pos : (0 : ℝ) < (Kmax : ℝ) := by
    have : 4 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right two_pos hk_ge2
    exact_mod_cast (by omega : 0 < Kmax)
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  set σ : ℝ := min (min δ₁ (1 / 2))
    (min ((k - θ) / (2 * (Kmax : ℝ))) (min (1 / (2 * (Kmax : ℝ))) (3 / ((2 ^ k : ℝ) * Kmax))))
  have hσ_pos : 0 < σ := lt_min (lt_min hδ₁0 (by norm_num))
    (lt_min (div_pos (by linarith) (by positivity)) (lt_min (by positivity) (by positivity)))
  have hσ_δ₁ : σ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hσ_half : σ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hσ_kterm1 : σ ≤ (k - θ) / (2 * (Kmax : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
  have hσ_rterm1 : σ ≤ 1 / (2 * (Kmax : ℝ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_rterm2 : σ ≤ 3 / ((2 ^ k : ℝ) * Kmax) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let u : ℕ → ℝ := fun r ↦ if r ≤ 1 then θ - 1 else θ - (r : ℝ) + 1 / 2
  have hstep_r : ∀ (m : ℕ), m ≤ k - 2 → ∀ (d : ℝ), 0 < d → ∃ C : ℝ, 0 < C ∧
      ∀ (X α : ℝ), 1 ≤ X → d * X ^ (-u (k - m - 1)) ≤ |α| → |α| ≤ X ^ (((k : ℝ) - θ) / 2) →
        ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤ C * X ^ (1 - σ) := by
    intro m; induction m with
    | zero =>
      intro _ d hd
      have hhi : (θ - (k : ℝ) + ((k : ℝ) - θ) / 2) / ((2 ^ k - 2 : ℕ) : ℝ) ≤ -σ := by
        rw [show θ - (k : ℝ) + ((k : ℝ) - θ) / 2 = -((k - θ) / 2) by ring, neg_div,
          show ((k - θ) / 2) / (Kmax : ℝ) = (k - θ) / (2 * (Kmax : ℝ)) by ring]
        linarith [hσ_kterm1]
      exact rpow_kth_deriv_step hk_ge2 hθ_nint hd hhi
        (rpow_lo_exp_bound hk_ge2 le_rfl hσ_half hσ_rterm2)
    | succ s ih_s =>
      intro hs_le d hd
      obtain ⟨Cnext, _, hCnext_bd⟩ := ih_s (by omega) 1 one_pos
      set r : ℕ := k - (s + 1); have hr_ge2 : 2 ≤ r := by dsimp [r]; omega
      have hr_lt_k : r < k := by dsimp [r]; omega
      have hur_eq : u r = θ - (r : ℝ) + 1 / 2 := by
        dsimp [u]; exact ite_eq_right_iff.mpr fun h ↦ by omega
      have hhi : (θ - (r : ℝ) + (-u r)) / ((2 ^ r - 2 : ℕ) : ℝ) ≤ -σ := by
        rw [hur_eq, show θ - (r : ℝ) + -(θ - (r : ℝ) + 1 / 2) = -(1 / 2) by ring, neg_div]
        have hKr_le : ((2 ^ r - 2 : ℕ) : ℝ) ≤ (Kmax : ℝ) := by
          have := Nat.pow_le_pow_right two_pos hr_lt_k.le
          exact_mod_cast (by dsimp [Kmax]; omega : 2 ^ r - 2 ≤ Kmax)
        have hKr_pos : (0 : ℝ) < ((2 ^ r - 2 : ℕ) : ℝ) := by
          have : 4 ≤ 2 ^ r := by simpa using Nat.pow_le_pow_right two_pos hr_ge2
          exact_mod_cast (by omega : 0 < 2 ^ r - 2)
        have h1 := one_div_le_one_div_of_le (by positivity : 0 < 2 * ((2 ^ r - 2 : ℕ) : ℝ))
          (mul_le_mul_of_nonneg_left hKr_le zero_le_two)
        linarith [hσ_rterm1,
          show (1 / 2 : ℝ) / ((2 ^ r - 2 : ℕ) : ℝ) = 1 / (2 * ((2 ^ r - 2 : ℕ) : ℝ)) by ring]
      obtain ⟨Ccur, hCcur_pos, hCcur_bd⟩ := rpow_kth_deriv_step hr_ge2 hθ_nint hd hhi
        (rpow_lo_exp_bound hr_ge2 hr_lt_k.le hσ_half hσ_rterm2)
      refine ⟨max Ccur Cnext, lt_max_of_lt_left hCcur_pos, fun X α hX hα_lo hα_hi ↦ ?_⟩
      by_cases hupper : |α| ≤ X ^ (-u r)
      · exact (hCcur_bd X α hX hα_lo hupper).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · push Not at hupper
        have hlo_next : 1 * X ^ (-u (k - s - 1)) ≤ |α| := by
          rw [one_mul, show k - s - 1 = r by dsimp [r]; omega]; exact hupper.le
        exact (hCnext_bd X α hX hlo_next hα_hi).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  set d₁ : ℝ := 1 / (4 * θ * (2 : ℝ) ^ (θ - 1))
  obtain ⟨C₂, _, hC₂_bd⟩ := hstep_r (k - 2) le_rfl d₁ (by positivity)
  set C₁ : ℝ := 1 + 1 / θ
  refine ⟨σ, hσ_pos, hσ_half, max C₁ C₂, lt_max_of_lt_left (by positivity),
    fun X α hX hα_lo hα_hi ↦ ?_⟩
  by_cases hsmall : |α| ≤ d₁ * X ^ (-(θ - 1))
  · exact (rpow_first_deriv_step hθ hσ_δ₁ hσ_half hX hα_lo hsmall).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hsmall
    have hlo2 : d₁ * X ^ (-u (k - (k - 2) - 1)) ≤ |α| := by
      rw [show k - (k - 2) - 1 = 1 by omega]
      simpa only [u, show (1 : ℕ) ≤ 1 by decide, ↓reduceIte] using hsmall.le
    exact (hC₂_bd X α hX hlo2 hα_hi).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Monomial real-exponent exponential sum bound** (dyadic interval): for any non-integer real
exponent $\theta > 1$ and $\delta > 0$, letting $\delta' = (\lceil \theta \rceil - \theta) / 4 > 0$,
there exist $\sigma > 0$ and $C > 0$ (depending only on $\theta$ and $\delta$) such that for all
$X \ge 1$ and all $\alpha \in \mathbb{R}$ with $X^{-\theta + \delta} \le |\alpha| \le X^{\delta'}$,
$$\left|\sum_{\lfloor X \rfloor < x \le \lfloor 2X \rfloor} e(\alpha x^\theta)\right|
\le C\, X^{1 - \sigma}.$$ -/
theorem norm_sum_Ioc_stdExp_rpow_le {θ δ : ℝ} (hθ : 1 < θ)
    (hθ_nint : ∀ m : ℤ, θ ≠ m) (hδ : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (X α : ℝ), 1 ≤ X →
        X ^ (-θ + δ) ≤ |α| → |α| ≤ X ^ (((Nat.ceil θ : ℝ) - θ) / 4) →
        ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤
          C * X ^ (1 - σ) := by
  set δ₁ : ℝ := min δ (min (θ / 2) (1 / 2))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (lt_min (by linarith) (by norm_num))
  have hδ₁_le : δ₁ ≤ δ := min_le_left _ _
  obtain ⟨σ, hσ_pos, _, C, hC_pos, hbd⟩ := norm_sum_Ioc_stdExp_rpow_le_aux hθ hθ_nint hδ₁_pos
  refine ⟨σ, hσ_pos, C, hC_pos, fun X α hX hα_lo hα_hi ↦ ?_⟩
  have hθ_lt_k : θ < (Nat.ceil θ : ℝ) :=
    lt_of_le_of_ne (Nat.le_ceil θ) (by exact_mod_cast hθ_nint (Nat.ceil θ))
  exact hbd X α hX
    ((Real.rpow_le_rpow_of_exponent_le hX (by linarith)).trans hα_lo)
    (hα_hi.trans (Real.rpow_le_rpow_of_exponent_le hX (by linarith)))

private lemma sum_Icc_one_dyadic_split {P : ℝ} (hP : 0 ≤ P) (f : ℕ → ℂ) :
    ∀ J : ℕ, ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, f x =
      (∑ x ∈ Finset.Icc 1 ⌊P / 2 ^ J⌋₊, f x) +
        ∑ j ∈ Finset.range J, ∑ x ∈ Finset.Ioc ⌊P / 2 ^ (j + 1)⌋₊ ⌊P / 2 ^ j⌋₊, f x
  | 0 => by simp
  | J + 1 => by
    rw [sum_Icc_one_dyadic_split hP f J, Finset.sum_range_succ]
    have hle : ⌊P / 2 ^ (J + 1)⌋₊ ≤ ⌊P / 2 ^ J⌋₊ := Nat.floor_mono
      (by rw [pow_succ, ← div_div]; exact div_le_self (div_nonneg hP (by positivity)) one_le_two)
    have hunion : Finset.Icc 1 ⌊P / 2 ^ J⌋₊ =
        Finset.Icc 1 ⌊P / 2 ^ (J + 1)⌋₊ ∪ Finset.Ioc ⌊P / 2 ^ (J + 1)⌋₊ ⌊P / 2 ^ J⌋₊ := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊P / 2 ^ (J + 1)⌋₊)
        (Finset.Ioc ⌊P / 2 ^ (J + 1)⌋₊ ⌊P / 2 ^ J⌋₊) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]; ring

/-- **Full-prefix real-exponent exponential sum bound**: for any non-integer real exponent
$\theta > 1$ and $\delta > 0$, letting $\delta' = (\lceil \theta \rceil - \theta) / 4 > 0$, there
exist $\sigma > 0$ and $C > 0$ (depending only on $\theta$ and $\delta$) such that for all
$P \ge 1$ and all $\alpha \in \mathbb{R}$ with $P^{-\theta + \delta} \le |\alpha| \le P^{\delta'}$,
$$\left|\sum_{1 \le x \le P} e(\alpha x^\theta)\right| \le C\, P^{1 - \sigma}.$$ -/
theorem norm_sum_Icc_one_stdExp_rpow_le {θ δ : ℝ} (hθ : 1 < θ)
    (hθ_nint : ∀ m : ℤ, θ ≠ m) (hδ : 0 < δ) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (P α : ℝ), 1 ≤ P →
        P ^ (-θ + δ) ≤ |α| → |α| ≤ P ^ (((Nat.ceil θ : ℝ) - θ) / 4) →
        ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤
          C * P ^ (1 - σ) := by
  set δ₁ : ℝ := min δ (min (θ / 2) (1 / 2))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (lt_min (by linarith) (by norm_num))
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
  have hδ₁_le_θ : δ₁ ≤ θ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_le_half : δ₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨σ₁, hσ₁_pos, hσ₁_half, C₁, hC₁_pos, hbd⟩ := norm_sum_Ioc_stdExp_rpow_le_aux
    hθ hθ_nint (half_pos hδ₁_pos)
  set σ₀ : ℝ := min (1 / 2) (δ₁ / (4 * θ))
  have hσ₀_pos : 0 < σ₀ := lt_min (by norm_num) (by positivity)
  have hσ₀_half : σ₀ ≤ 1 / 2 := min_le_left _ _
  have h1σ₀_pos : 0 < 1 - σ₀ := by linarith
  have hσ₀_θ : σ₀ ≤ δ₁ / (4 * θ) := min_le_right _ _
  set σ : ℝ := min σ₀ σ₁
  set r : ℝ := (2 : ℝ) ^ (-(1 - σ₁))
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set C : ℝ := 2 + C₁ / (1 - r)
  refine ⟨σ, lt_min hσ₀_pos hσ₁_pos, C, by positivity, fun P α hP hα_lo hα_hi ↦ ?_⟩
  have hP_pos : 0 < P := by linarith
  have hex_J : ∃ J : ℕ, P / 2 ^ (J + 1) < P ^ (1 - σ₀) := by
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt P one_lt_two
    refine ⟨J, lt_of_lt_of_le ?_ (Real.one_le_rpow hP (by linarith))⟩
    rw [div_lt_one (by positivity), pow_succ]; linarith [show (1 : ℝ) < 2 ^ J by linarith]
  classical
  set J : ℕ := Nat.find hex_J
  have hJ_spec : P / 2 ^ (J + 1) < P ^ (1 - σ₀) := Nat.find_spec hex_J
  have hJ_min : ∀ j < J, P ^ (1 - σ₀) ≤ P / 2 ^ (j + 1) := fun j hj ↦
    not_lt.mp (Nat.find_min hex_J hj)
  have hPJ_bound : P / 2 ^ J < 2 * P ^ (1 - σ₀) := by
    rw [show P / 2 ^ J = 2 * (P / 2 ^ (J + 1)) by rw [pow_succ]; ring]; linarith
  have hsplit := sum_Icc_one_dyadic_split (P := P) hP_pos.le (fun x ↦ stdExp (α * (x : ℝ) ^ θ)) J
  have hprefix : ‖∑ x ∈ Finset.Icc 1 ⌊P / 2 ^ J⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤
      2 * P ^ (1 - σ) := by
    have h1 : ‖∑ x ∈ Finset.Icc 1 ⌊P / 2 ^ J⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤ (⌊P / 2 ^ J⌋₊ : ℝ) :=
      (norm_sum_le _ _).trans_eq (by simp [Nat.card_Icc])
    have h2 : (⌊P / 2 ^ J⌋₊ : ℝ) ≤ P / 2 ^ J := Nat.floor_le (by positivity)
    have h3 : P ^ (1 - σ₀) ≤ P ^ (1 - σ) :=
      Real.rpow_le_rpow_of_exponent_le hP (by linarith [show σ ≤ σ₀ from min_le_left _ _])
    linarith
  have hdyadic_term : ∀ j ∈ Finset.range J,
      ‖∑ x ∈ Finset.Ioc ⌊P / 2 ^ (j + 1)⌋₊ ⌊P / 2 ^ j⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤
        C₁ * P ^ (1 - σ₁) * r ^ (j + 1) := fun j hj ↦ by
    set X : ℝ := P / 2 ^ (j + 1)
    have hX_ge : P ^ (1 - σ₀) ≤ X := hJ_min j (Finset.mem_range.mp hj)
    have hX_ge1 : 1 ≤ X := (Real.one_le_rpow hP (by linarith)).trans hX_ge
    have hX_pos : 0 < X := by linarith
    have h2X : 2 * X = P / 2 ^ j := by dsimp [X]; rw [pow_succ]; ring
    have hP_le_X : P ≤ X ^ (1 / (1 - σ₀)) := by
      have h1 : (P ^ (1 - σ₀)) ^ (1 / (1 - σ₀)) ≤ X ^ (1 / (1 - σ₀)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hP_pos.le _) hX_ge (by positivity)
      rwa [← Real.rpow_mul hP_pos.le, mul_one_div_cancel h1σ₀_pos.ne', Real.rpow_one] at h1
    have hα_lo_X : X ^ (-θ + δ₁ / 2) ≤ |α| := by
      have h1 : X ^ ((-θ + δ₁) / (1 - σ₀)) ≤ P ^ (-θ + δ₁) := by
        rw [show ((-θ + δ₁) / (1 - σ₀)) = (1 / (1 - σ₀)) * (-θ + δ₁) by ring,
          Real.rpow_mul hX_pos.le]
        exact Real.rpow_le_rpow_of_nonpos hP_pos hP_le_X (by linarith)
      have h3 : -θ + δ₁ / 2 ≤ (-θ + δ₁) / (1 - σ₀) := by
        rw [le_div_iff₀ h1σ₀_pos]
        have hmul : σ₀ * (θ - δ₁ / 2) ≤ δ₁ / 4 := (mul_le_mul hσ₀_θ
          (by linarith : θ - δ₁ / 2 ≤ θ) (by linarith : 0 ≤ θ - δ₁ / 2)
          (by positivity)).trans_eq (by field_simp)
        linarith
      exact (Real.rpow_le_rpow_of_exponent_le hX_ge1 h3).trans
        (h1.trans ((Real.rpow_le_rpow_of_exponent_le hP (by linarith)).trans hα_lo))
    have hα_hi_X : |α| ≤ X ^ (((Nat.ceil θ : ℝ) - θ) / 2) := by
      have hk_nn : 0 ≤ (Nat.ceil θ : ℝ) - θ := sub_nonneg.mpr (Nat.le_ceil θ)
      have h1 : P ^ (((Nat.ceil θ : ℝ) - θ) / 4) ≤
          X ^ (((Nat.ceil θ : ℝ) - θ) / (4 * (1 - σ₀))) := by
        rw [show ((Nat.ceil θ : ℝ) - θ) / (4 * (1 - σ₀)) =
          (1 / (1 - σ₀)) * (((Nat.ceil θ : ℝ) - θ) / 4) by field_simp [h1σ₀_pos.ne'],
          Real.rpow_mul hX_pos.le]
        exact Real.rpow_le_rpow hP_pos.le hP_le_X (by positivity)
      exact hα_hi.trans (h1.trans (Real.rpow_le_rpow_of_exponent_le hX_ge1
        (div_le_div_of_nonneg_left hk_nn (by norm_num) (by linarith))))
    rw [← h2X]; refine (hbd X α hX_ge1 hα_lo_X hα_hi_X).trans_eq ?_
    dsimp [X, r]
    rw [Real.div_rpow hP_pos.le (by positivity), ← Real.rpow_natCast (2 : ℝ) (j + 1),
      ← Real.rpow_mul zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 - σ₁))) (j + 1), ← Real.rpow_mul zero_le_two]
    ring_nf
  have hgeom : ∑ j ∈ Finset.range J, r ^ (j + 1) ≤ 1 / (1 - r) := by
    have h1 : (1 - r) * ∑ j ∈ Finset.range J, r ^ (j + 1) = r * (1 - r ^ J) := calc
      (1 - r) * ∑ j ∈ Finset.range J, r ^ (j + 1)
          = ∑ j ∈ Finset.range J, (1 - r) * r ^ (j + 1) := Finset.mul_sum _ _ _
      _ = ∑ j ∈ Finset.range J, r * (r ^ j * (1 - r)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
      _ = r * ((∑ j ∈ Finset.range J, r ^ j) * (1 - r)) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = r * (1 - r ^ J) := by rw [geom_sum_mul_neg]
    exact (le_div_iff₀' (by linarith : 0 < 1 - r)).mpr
      (h1.trans_le (by nlinarith [pow_nonneg hr_pos.le J]))
  have hdyadic_sum : ‖∑ j ∈ Finset.range J,
        ∑ x ∈ Finset.Ioc ⌊P / 2 ^ (j + 1)⌋₊ ⌊P / 2 ^ j⌋₊, stdExp (α * (x : ℝ) ^ θ)‖ ≤
      (C₁ / (1 - r)) * P ^ (1 - σ) := by
    have h1 := (norm_sum_le _ _).trans (Finset.sum_le_sum hdyadic_term)
    rw [← Finset.mul_sum] at h1
    exact h1.trans (((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hP (by linarith [show σ ≤ σ₁ from min_le_right _ _]))
        (by positivity)))
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hprefix hdyadic_sum).trans_eq (by dsimp [C]; ring))

private lemma seven_halves_ne_int (m : ℤ) : (7 : ℝ) / 2 ≠ m := fun hm ↦ by
  have : (7 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (7 : ℝ) = 2 * m)
  omega

/-- Concrete non-vacuity witness for `CircleMethod.norm_sum_Ioc_stdExp_rpow_le` at $\theta = 7/2$
and $\delta = 1/2$ (where $\lceil 7/2 \rceil = 4$ and $(\lceil \theta \rceil - \theta)/4 = 1/8$). -/
theorem exists_norm_sum_Ioc_stdExp_rpow_seven_halves_le :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (X α : ℝ), 1 ≤ X → X ^ (-(3 : ℝ)) ≤ |α| → |α| ≤ X ^ ((1 : ℝ) / 8) →
        ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (α * (x : ℝ) ^ ((7 : ℝ) / 2))‖ ≤
          C * X ^ (1 - σ) := by
  have hceil : Nat.ceil ((7 : ℝ) / 2) = 4 :=
    (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨σ, hσ, C, hC, hbd⟩ := norm_sum_Ioc_stdExp_rpow_le (by norm_num : (1 : ℝ) < 7 / 2)
    seven_halves_ne_int (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨σ, hσ, C, hC, fun X α hX hlo hhi ↦ hbd X α hX ?_ ?_⟩
  · rw [show -(7 / 2 : ℝ) + 1 / 2 = -3 by norm_num]; exact hlo
  · simpa [hceil, show ((4 : ℝ) - 7 / 2) / 4 = 1 / 8 by norm_num] using hhi

/-- Concrete non-vacuity witness for `CircleMethod.norm_sum_Icc_one_stdExp_rpow_le` at
$\theta = 7/2$ and $\delta = 1/2$. -/
theorem exists_norm_sum_Icc_one_stdExp_rpow_seven_halves_le :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (P α : ℝ), 1 ≤ P → P ^ (-(3 : ℝ)) ≤ |α| → |α| ≤ P ^ ((1 : ℝ) / 8) →
        ‖∑ x ∈ Finset.Icc 1 ⌊P⌋₊, stdExp (α * (x : ℝ) ^ ((7 : ℝ) / 2))‖ ≤
          C * P ^ (1 - σ) := by
  have hceil : Nat.ceil ((7 : ℝ) / 2) = 4 :=
    (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨σ, hσ, C, hC, hbd⟩ := norm_sum_Icc_one_stdExp_rpow_le (by norm_num : (1 : ℝ) < 7 / 2)
    seven_halves_ne_int (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨σ, hσ, C, hC, fun P α hP hlo hhi ↦ hbd P α hP ?_ ?_⟩
  · rw [show -(7 / 2 : ℝ) + 1 / 2 = -3 by norm_num]; exact hlo
  · simpa [hceil, show ((4 : ℝ) - 7 / 2) / 4 = 1 / 8 by norm_num] using hhi

/-- Sharpness witness for the non-integrality hypothesis in
`CircleMethod.norm_sum_Ioc_stdExp_rpow_le`: at the integer exponent $\theta = 2$ (with $\delta = 1$
and $\alpha = 1$), the exponential sum equals $\lfloor 2X \rfloor - \lfloor X \rfloor$, so no power
saving $O(X^{1 - \sigma})$ with $\sigma > 0$ holds. -/
theorem not_norm_sum_Ioc_stdExp_rpow_le_at_two :
    ¬ ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (X α : ℝ), 1 ≤ X →
        X ^ (-(2 : ℝ) + 1) ≤ |α| → |α| ≤ X ^ (((Nat.ceil (2 : ℝ) : ℝ) - 2) / 4) →
        ‖∑ x ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, stdExp (α * (x : ℝ) ^ (2 : ℝ))‖ ≤
          C * X ^ (1 - σ) := by
  rintro ⟨σ, hσ, C, hC, hbd⟩
  have hceil : Nat.ceil (2 : ℝ) = 2 := (Nat.ceil_eq_iff (by decide)).mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_rpow_atTop hσ) (C + 1)
  obtain ⟨N, hN⟩ := exists_nat_ge (max M 1)
  have hN1 : 1 ≤ N := by exact_mod_cast (le_max_right M 1).trans hN
  have hCN : C < (N : ℝ) ^ σ := by linarith [hM (N : ℝ) ((le_max_left M 1).trans hN)]
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlo : (N : ℝ) ^ (-(2 : ℝ) + 1) ≤ |(1 : ℝ)| := by
    rw [abs_one, show -(2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ hN_ge1
  have hhi : |(1 : ℝ)| ≤ (N : ℝ) ^ (((Nat.ceil (2 : ℝ) : ℝ) - 2) / 4) := by simp
  have hspec := hbd (N : ℝ) 1 hN_ge1 hlo hhi
  have hsum_eq : ∑ x ∈ Finset.Ioc ⌊(N : ℝ)⌋₊ ⌊2 * (N : ℝ)⌋₊,
      stdExp (1 * (x : ℝ) ^ (2 : ℝ)) = (N : ℂ) := by
    rw [Nat.floor_natCast, show 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring,
      Nat.floor_natCast]
    have h1 : ∀ x : ℕ, stdExp (1 * (x : ℝ) ^ (2 : ℝ)) = 1 := fun x ↦ by
      rw [one_mul, show (x : ℝ) ^ (2 : ℝ) = ((x ^ 2 : ℕ) : ℝ) by norm_cast, stdExp_natCast]
    simp only [h1, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one,
      show 2 * N - N = N by omega]
  rw [hsum_eq, Complex.norm_natCast] at hspec
  have hlt : C * (N : ℝ) ^ (1 - σ) < (N : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hCN (Real.rpow_pos_of_pos hN_pos (1 - σ))
    rwa [← Real.rpow_add hN_pos, add_sub_cancel, Real.rpow_one] at hmul
  linarith

end RealPower

end CircleMethod
