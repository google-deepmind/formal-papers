module

public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import PaperLib.Dynamics.NilfactorGowers.Nilmanifold

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Interval-Localized Gowers Norms, Homogeneous Coset Metrics, and $U^2[N]$ Inverse Theorems

Under standard Lean axioms, higher-order Fourier and homogeneous-quotient foundations for
`PaperLib.Dynamics.NilfactorGowers`: interval-localized Gowers $U^k[N]$ norms via cyclic
zero-padding in $\mathbb{Z}/2^{k+1}N\mathbb{Z}$, homogeneous coset pseudometrics on $G/\Gamma$,
the canonical $1$-step circle nilmanifold $\mathrm{Multiplicative}\,\mathbb{R}/\mathbb{Z}$ with
a $1$-Lipschitz bounded character observable, and quantitative $U^2[N]$ Fourier and $1$-step
nilsequence inverse theorems.

## Main declarations
* `AddCommGroup.intervalExt`, `AddCommGroup.gowersNorm_intervalExt_one_pos`,
  `AddCommGroup.intervalGowersNorm`, `AddCommGroup.intervalGowersNorm_one_eq_norm_avg`,
  `AddCommGroup.intervalGowersNorm_linearPhase_eq_one`,
  `AddCommGroup.intervalGowersNorm_single_spike_ge`.
* `QuotientGroup.cosetDist`, `QuotientGroup.cosetDist_mk_of_rightInv`,
  `QuotientGroup.cosetDist_triangle`, `QuotientGroup.cosetDist_eq_zero_iff`,
  `QuotientGroup.realMulMetricSpace`, `QuotientGroup.circleIntSubgroup`,
  `QuotientGroup.isNilmanifoldLattice_circleIntSubgroup`, `QuotientGroup.circleExpObs`,
  `QuotientGroup.norm_circleExpObs_le_one`, `QuotientGroup.dist_circleExpObs_le_cosetDist`.
* `AddCommGroup.u2_interval_fourier_inverse`, `AddCommGroup.u2_interval_nilsequence_inverse`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace AddCommGroup

/-! ### Section 1: Interval-Localized Gowers $U^k[N]$ Norm -/

section IntervalExt
/-- Zero-padded cyclic extension of $f : \mathbb{N} \to \mathbb{C}$ from $[1, N]$ to
`ZMod N'`, evaluating $f(z.\mathrm{val})$ for $0 < N'$ and $1 \le z.\mathrm{val} \le N$, and $0$
otherwise (including the degenerate modulus $N' = 0$). -/
def intervalExt (N N' : ℕ) (f : ℕ → ℂ) (z : ZMod N') : ℂ :=
  if 0 < N' ∧ 1 ≤ z.val ∧ z.val ≤ N then f z.val else 0

/-- Definitional unfolding of `AddCommGroup.intervalExt`. -/
lemma intervalExt_def (N N' : ℕ) (f : ℕ → ℂ) :
    intervalExt N N' f = fun z : ZMod N' ↦
      if 0 < N' ∧ 1 ≤ z.val ∧ z.val ≤ N then f z.val else 0 := rfl

/-- Pointwise evaluation of `AddCommGroup.intervalExt`. -/
@[simp, grind =] lemma intervalExt_apply (N N' : ℕ) (f : ℕ → ℂ) (z : ZMod N') :
    intervalExt N N' f z = if 0 < N' ∧ 1 ≤ z.val ∧ z.val ≤ N then f z.val else 0 := rfl

/-- `intervalExt N 0 f` is identically zero at the degenerate modulus `0`. -/
@[simp, grind =] lemma intervalExt_zero_mod (N : ℕ) (f : ℕ → ℂ) :
    intervalExt N 0 f = 0 := by ext z; simp [intervalExt_apply]

/-- Pointwise evaluation of `AddCommGroup.intervalExt` for a nonzero modulus `N'`. -/
lemma intervalExt_apply_of_neZero (N N' : ℕ) [NeZero N'] (f : ℕ → ℂ) (z : ZMod N') :
    intervalExt N N' f z = if 1 ≤ z.val ∧ z.val ≤ N then f z.val else 0 := by
  simp [intervalExt_apply, NeZero.pos N']

/-- `AddCommGroup.intervalExt` sends the zero function to `0`. -/
@[simp, grind =] lemma intervalExt_zero (N N' : ℕ) :
    intervalExt N N' (0 : ℕ → ℂ) = 0 := by ext z; simp [intervalExt_apply]

/-- `AddCommGroup.intervalExt` commutes with scalar multiplication. -/
lemma intervalExt_smul (N N' : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    intervalExt N N' (c • f) = c • intervalExt N N' f := by
  ext z; simp only [intervalExt_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- `AddCommGroup.intervalExt` distributes over addition. -/
lemma intervalExt_add (N N' : ℕ) (f g : ℕ → ℂ) :
    intervalExt N N' (f + g) = intervalExt N N' f + intervalExt N N' g := by
  ext z; simp only [intervalExt_apply, Pi.add_apply]; split_ifs <;> simp

/-- Pointwise norm bound on `intervalExt N N' f` from a uniform bound on $[1, N]$. -/
lemma norm_intervalExt_le {N N' : ℕ} {f : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ C) (z : ZMod N') : ‖intervalExt N N' f z‖ ≤ C := by
  rw [intervalExt_apply]; split_ifs with hz
  · exact hf z.val (Finset.mem_Icc.mpr hz.2)
  · simpa using hC

/-- `intervalExt N N' f` vanishes at any residue $z \in \mathbb{Z}/N'\mathbb{Z}$ with
$N < z.\mathrm{val}$. -/
lemma intervalExt_eq_zero_of_gt {N N' : ℕ} (f : ℕ → ℂ) {z : ZMod N'}
    (hz : N < z.val) : intervalExt N N' f z = 0 := by
  rw [intervalExt_apply, ite_eq_right]; omega

private lemma parityConj_ofReal (m : ℕ) (r : ℝ) : parityConj m (r : ℂ) = (r : ℂ) := by
  rw [parityConj_def]; split_ifs <;> simp

private lemma gowersBoxDiag_ofReal_re {k N' : ℕ} [NeZero N'] (g : ZMod N' → ℝ) :
    (gowersBoxDiag k (fun z : ZMod N' ↦ (g z : ℂ))).re =
      𝔼 x : ZMod N', 𝔼 h : (Fin k → ZMod N'), ∏ ω : (Fin k → Bool), g (x + cubeShift ω h) := by
  have hbox : gowersBoxDiag k (fun z : ZMod N' ↦ (g z : ℂ)) =
      (((𝔼 x : ZMod N', 𝔼 h : (Fin k → ZMod N'),
        ∏ ω : (Fin k → Bool), g (x + cubeShift ω h)) : ℝ) : ℂ) := by
    rw [gowersBoxDiag_def, gowersBoxInner_def, Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_; rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun h _ ↦ ?_; rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun ω _ ↦ parityConj_ofReal _ _
  rw [hbox, Complex.ofReal_re]

private lemma sum_intervalExt_eq_sum_Icc {N N' : ℕ} [NeZero N'] (hNN' : N < N') (f : ℕ → ℂ) :
    ∑ z : ZMod N', intervalExt N N' f z = ∑ n ∈ Finset.Icc 1 N, f n := by
  simp_rw [intervalExt_apply_of_neZero]
  rw [← Finset.sum_filter (p := fun z : ZMod N' ↦ 1 ≤ z.val ∧ z.val ≤ N)]
  refine (Finset.sum_nbij (fun n : ℕ ↦ (n : ZMod N')) ?_ ?_ ?_ ?_).symm
  · intro n hn; obtain ⟨h1, hN⟩ := Finset.mem_Icc.mp hn
    have hval : ((n : ZMod N').val) = n := ZMod.val_natCast_of_lt (lt_of_le_of_lt hN hNN')
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro n₁ hn₁ n₂ hn₂ hEq
    have h1 := ZMod.val_natCast_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hn₁).2 hNN')
    have h2 := ZMod.val_natCast_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hn₂).2 hNN')
    rw [← h1, ← h2]; exact congrArg ZMod.val hEq
  · intro z hz; obtain ⟨_, h1, hN⟩ := Finset.mem_filter.mp hz
    exact ⟨z.val, Finset.mem_Icc.mpr ⟨h1, hN⟩, ZMod.natCast_zmod_val z⟩
  · intro n hn; rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hn).2 hNN')]

private lemma sum_ind_eq_natCast {N N' : ℕ} [NeZero N'] (hNN' : N < N') :
    (∑ x : ZMod N', if 1 ≤ x.val ∧ x.val ≤ N then (1 : ℝ) else 0) = (N : ℝ) := by
  have hcast : (((∑ x : ZMod N', if 1 ≤ x.val ∧ x.val ≤ N then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ∑ x : ZMod N', intervalExt N N' (fun _ ↦ 1) x := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [intervalExt_apply_of_neZero]; split_ifs <;> simp
  rw [sum_intervalExt_eq_sum_Icc hNN', Finset.sum_const, Nat.card_Icc] at hcast
  exact Complex.ofReal_inj.mp (by simpa using hcast)

/-- Positivity of the cyclic Gowers $U^k$ norm of the interval indicator $\mathbf{1}_{[1, N]}$
in `ZMod N'` whenever $1 \le k$ and $1 \le N < N'$. -/
theorem gowersNorm_intervalExt_one_pos {k N N' : ℕ} [NeZero N'] (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hNN' : N < N') : 0 < gowersNorm k (intervalExt N N' (fun _ ↦ 1)) := by
  let ind : ZMod N' → ℝ := fun z ↦ if 1 ≤ z.val ∧ z.val ≤ N then 1 else 0
  have hind_eq : intervalExt N N' (fun _ ↦ 1) = fun z ↦ (ind z : ℂ) := by
    ext z; simp only [intervalExt_apply_of_neZero, ind]; split_ifs <;> simp
  have hind_nonneg (z : ZMod N') : 0 ≤ ind z := by dsimp [ind]; split_ifs <;> norm_num
  have h1val : ((1 : ZMod N').val) = 1 :=
    (ZMod.val_one_eq_one_mod _).trans (Nat.mod_eq_of_lt (by omega))
  have hterm_pos :
      0 < ∏ ω : (Fin k → Bool), ind ((1 : ZMod N') + cubeShift ω (0 : Fin k → ZMod N')) :=
    Finset.prod_pos fun ω _ ↦ by
      simp only [cubeShift_zero_right, add_zero, ind, h1val]
      rw [ite_eq_left ⟨le_rfl, hN⟩]; norm_num
  have hre_pos : 0 < (gowersBoxDiag k (intervalExt N N' (fun _ ↦ 1))).re := by
    rw [hind_eq, gowersBoxDiag_ofReal_re, Fintype.expect_eq_sum_div_card]
    refine div_pos (Finset.sum_pos' (fun x _ ↦ Finset.expect_nonneg fun h _ ↦
        Finset.prod_nonneg fun ω _ ↦ hind_nonneg _)
      ⟨(1 : ZMod N'), Finset.mem_univ _, ?_⟩) (Nat.cast_pos.mpr Fintype.card_pos)
    rw [Fintype.expect_eq_sum_div_card]
    exact div_pos (Finset.sum_pos' (fun h _ ↦ Finset.prod_nonneg fun ω _ ↦ hind_nonneg _)
      ⟨0, Finset.mem_univ _, hterm_pos⟩) (Nat.cast_pos.mpr Fintype.card_pos)
  have hpow : 0 < (gowersNorm k (intervalExt N N' (fun _ ↦ 1))) ^ (2 ^ k) := by
    rw [gowersNorm_pow_two_pow hk]; exact hre_pos
  exact lt_of_le_of_ne (gowersNorm_nonneg hk _) fun h0 ↦ by
    rw [← h0, zero_pow (by positivity)] at hpow; exact lt_irrefl 0 hpow
end IntervalExt

section IntervalGowersNorm
/-- Interval-localized Gowers uniformity norm $\|f\|_{U^k[N]}$, defined for $k \ge 1$ and
$N \ge 1$ as $\|f \mathbf{1}_{[1, N]}\|_{U^k(\mathbb{Z}/2^{k+1}N\mathbb{Z})} /
\|\mathbf{1}_{[1, N]}\|_{U^k(\mathbb{Z}/2^{k+1}N\mathbb{Z})}$, and $0$ when $k = 0$ or $N = 0$. -/
noncomputable def intervalGowersNorm (k N : ℕ) (f : ℕ → ℂ) : ℝ :=
  if h : 1 ≤ k ∧ 1 ≤ N then
    have : NeZero (2 ^ (k + 1) * N) := ⟨by have := h.2; positivity⟩
    gowersNorm k (intervalExt N (2 ^ (k + 1) * N) f) /
      gowersNorm k (intervalExt N (2 ^ (k + 1) * N) (fun _ ↦ 1))
  else 0

/-- Definitional unfolding of `AddCommGroup.intervalGowersNorm`. -/
lemma intervalGowersNorm_def (k N : ℕ) (f : ℕ → ℂ) :
    intervalGowersNorm k N f =
      if h : 1 ≤ k ∧ 1 ≤ N then
        have : NeZero (2 ^ (k + 1) * N) := ⟨by have := h.2; positivity⟩
        gowersNorm k (intervalExt N (2 ^ (k + 1) * N) f) /
          gowersNorm k (intervalExt N (2 ^ (k + 1) * N) (fun _ ↦ 1))
      else 0 := rfl

/-- Formula for `AddCommGroup.intervalGowersNorm` when $k \ge 1$ and $N \ge 1$. -/
lemma intervalGowersNorm_of_pos {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    [NeZero (2 ^ (k + 1) * N)] (f : ℕ → ℂ) :
    intervalGowersNorm k N f =
      gowersNorm k (intervalExt N (2 ^ (k + 1) * N) f) /
        gowersNorm k (intervalExt N (2 ^ (k + 1) * N) (fun _ ↦ 1)) := by
  simp only [intervalGowersNorm_def, dite_eq_left (And.intro hk hN)]

/-- At degree $k = 0$, `intervalGowersNorm 0 N f` vanishes identically. -/
@[simp, grind =] lemma intervalGowersNorm_zero_left (N : ℕ) (f : ℕ → ℂ) :
    intervalGowersNorm 0 N f = 0 := by simp [intervalGowersNorm_def]

/-- At scale $N = 0$, `intervalGowersNorm k 0 f` vanishes identically. -/
@[simp, grind =] lemma intervalGowersNorm_zero_right (k : ℕ) (f : ℕ → ℂ) :
    intervalGowersNorm k 0 f = 0 := by simp [intervalGowersNorm_def]

/-- Nonnegativity $\|f\|_{U^k[N]} \ge 0$ for all $k, N \in \mathbb{N}$ and
$f : \mathbb{N} \to \mathbb{C}$. -/
theorem intervalGowersNorm_nonneg (k N : ℕ) (f : ℕ → ℂ) : 0 ≤ intervalGowersNorm k N f := by
  by_cases h : 1 ≤ k ∧ 1 ≤ N
  · have : NeZero (2 ^ (k + 1) * N) := ⟨by have := h.2; positivity⟩
    rw [intervalGowersNorm_of_pos h.1 h.2]
    exact div_nonneg (gowersNorm_nonneg h.1 _) (gowersNorm_nonneg h.1 _)
  · simp [intervalGowersNorm_def, h]

/-- The interval Gowers norm of the zero function is $0$. -/
@[simp, grind =] theorem intervalGowersNorm_zero (k N : ℕ) :
    intervalGowersNorm k N (0 : ℕ → ℂ) = 0 := by
  by_cases h : 1 ≤ k ∧ 1 ≤ N
  · have : NeZero (2 ^ (k + 1) * N) := ⟨by have := h.2; positivity⟩
    rw [intervalGowersNorm_of_pos h.1 h.2, intervalExt_zero, gowersNorm_zero h.1, zero_div]
  · simp [intervalGowersNorm_def, h]

private lemma lt_two_pow_succ_mul {k N : ℕ} (hN : 1 ≤ N) : N < 2 ^ (k + 1) * N :=
  lt_mul_of_one_lt_left (by omega) (one_lt_pow₀ (by decide : (1 : ℕ) < 2) (Nat.succ_ne_zero k))

/-- Constant unit function has interval Gowers norm $\|1\|_{U^k[N]} = 1$ for $k, N \ge 1$. -/
theorem intervalGowersNorm_one {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    intervalGowersNorm k N (fun _ ↦ 1) = 1 := by
  have : NeZero (2 ^ (k + 1) * N) := ⟨by positivity⟩
  rw [intervalGowersNorm_of_pos hk hN]
  exact div_self (gowersNorm_intervalExt_one_pos hk hN (lt_two_pow_succ_mul (k := k) hN)).ne'

/-- Scalar homogeneity $\|c \cdot f\|_{U^k[N]} = \|c\|\,\|f\|_{U^k[N]}$. -/
theorem intervalGowersNorm_smul (k N : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    intervalGowersNorm k N (c • f) = ‖c‖ * intervalGowersNorm k N f := by
  by_cases h : 1 ≤ k ∧ 1 ≤ N
  · have : NeZero (2 ^ (k + 1) * N) := ⟨by have := h.2; positivity⟩
    rw [intervalGowersNorm_of_pos h.1 h.2, intervalGowersNorm_of_pos h.1 h.2,
      intervalExt_smul, gowersNorm_smul h.1, mul_div_assoc]
  · simp [intervalGowersNorm_def, h]

/-- Triangle inequality $\|f + g\|_{U^k[N]} \le \|f\|_{U^k[N]} + \|g\|_{U^k[N]}$. -/
theorem intervalGowersNorm_add_le (k N : ℕ) (f g : ℕ → ℂ) :
    intervalGowersNorm k N (f + g) ≤ intervalGowersNorm k N f + intervalGowersNorm k N g := by
  by_cases h : 1 ≤ k ∧ 1 ≤ N
  · have : NeZero (2 ^ (k + 1) * N) := ⟨by have := h.2; positivity⟩
    rw [intervalGowersNorm_of_pos h.1 h.2, intervalGowersNorm_of_pos h.1 h.2,
      intervalGowersNorm_of_pos h.1 h.2, intervalExt_add, ← add_div]
    exact div_le_div_of_nonneg_right (gowersNorm_add_le h.1 _ _) (gowersNorm_nonneg h.1 _)
  · simp [intervalGowersNorm_def, h]

/-- Pointwise $1$-bounded functions on $[1, N]$ satisfy $\|f\|_{U^k[N]} \le 1$. -/
theorem intervalGowersNorm_le_one_of_norm_le_one (k N : ℕ) {f : ℕ → ℂ}
    (hf : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) : intervalGowersNorm k N f ≤ 1 := by
  by_cases h : 1 ≤ k ∧ 1 ≤ N
  · have : NeZero (2 ^ (k + 1) * N) := ⟨by have := h.2; positivity⟩
    rw [intervalGowersNorm_of_pos h.1 h.2]
    set N' := 2 ^ (k + 1) * N
    have hpos := gowersNorm_intervalExt_one_pos (k := k) h.1 h.2 (lt_two_pow_succ_mul (k := k) h.2)
    rw [div_le_one hpos, gowersNorm_def, gowersNorm_def]
    refine Real.rpow_le_rpow (gowersBoxDiag_re_nonneg h.1 _) ?_ (by positivity)
    let ind : ZMod N' → ℝ := fun z ↦ if 1 ≤ z.val ∧ z.val ≤ N then 1 else 0
    have hind_eq : intervalExt N N' (fun _ ↦ 1) = fun z ↦ (ind z : ℂ) := by
      ext z; simp only [intervalExt_apply_of_neZero, ind]; split_ifs <;> simp
    rw [hind_eq, gowersBoxDiag_ofReal_re]
    refine (Complex.re_le_norm _).trans ?_
    rw [gowersBoxDiag_def, gowersBoxInner_def]
    have hnorm_expect {ι : Type} (s : Finset ι) (u : ι → ℂ) :
        ‖𝔼 i ∈ s, u i‖ ≤ 𝔼 i ∈ s, ‖u i‖ := by
      simp only [Finset.expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_le s u) (Nat.cast_nonneg _)
    refine (hnorm_expect Finset.univ _).trans (Finset.expect_le_expect fun x _ ↦ ?_)
    refine (hnorm_expect Finset.univ _).trans (Finset.expect_le_expect fun h' _ ↦ ?_)
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun ω _ ↦ by
      rw [norm_parityConj, intervalExt_apply_of_neZero]; dsimp [ind]; split_ifs with hz
      · exact hf _ (Finset.mem_Icc.mpr hz)
      · simp
  · simp [intervalGowersNorm_def, h]

/-- At degree $k = 1$, $\|f\|_{U^1[N]} = \bigl|N^{-1} \sum_{n=1}^N f(n)\bigr|$ for $N \ge 1$. -/
theorem intervalGowersNorm_one_eq_norm_avg {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℂ) :
    intervalGowersNorm 1 N f = ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f n‖ := by
  have : NeZero (2 ^ (1 + 1) * N) := ⟨by positivity⟩
  rw [intervalGowersNorm_of_pos (le_refl 1) hN]
  set N' := 2 ^ (1 + 1) * N
  have hNN' : N < N' := lt_two_pow_succ_mul (k := 1) hN
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (NeZero.pos N')
  rw [gowersNorm_one_eq_norm_expect, gowersNorm_one_eq_norm_expect, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, ZMod.card, sum_intervalExt_eq_sum_Icc hNN',
    sum_intervalExt_eq_sum_Icc hNN']
  have hsum1 : (∑ _n ∈ Finset.Icc 1 N, (1 : ℂ)) = (N : ℂ) := by
    rw [Finset.sum_const, Nat.card_Icc]; simp
  rw [hsum1, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    div_div_div_cancel_right₀ hN'_pos.ne', norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_eq_div]

private def flipCoord {k : ℕ} (j : Fin k) : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun ω := Function.update ω j (!ω j)
  invFun ω := Function.update ω j (!ω j)
  left_inv ω := by ext i; by_cases hij : i = j <;> simp [hij]
  right_inv ω := by ext i; by_cases hij : i = j <;> simp [hij]

private lemma cubeWeight_flipCoord {k : ℕ} (j : Fin k) (ω : Fin k → Bool) :
    (-1 : ℝ) ^ (cubeWeight (flipCoord j ω)) = -((-1 : ℝ) ^ (cubeWeight ω)) := by
  have hcard : ∀ (u : Fin k → Bool), u j = false →
      cubeWeight (Function.update u j true) = cubeWeight u + 1 := fun u hu ↦ by
    rw [cubeWeight_def, cubeWeight_def]
    have hset : Finset.filter (fun i ↦ Function.update u j true i) Finset.univ =
        insert j (Finset.filter (fun i ↦ u i) Finset.univ) := by
      ext i; by_cases hij : i = j <;> simp [hij, hu]
    rw [hset, Finset.card_insert_of_notMem (by simp [hu])]
  dsimp [flipCoord]; cases hω : ω j
  · simp only [Bool.not_false]; rw [hcard ω hω, pow_succ]; ring
  · simp only [Bool.not_true]
    have hback : Function.update (Function.update ω j false) j true = ω := by
      ext i; by_cases hij : i = j <;> simp [hij, hω]
    have hstep := hcard (Function.update ω j false) (by simp)
    rw [hback] at hstep; rw [hstep, pow_succ]; ring

private lemma sum_neg_one_pow_cubeWeight {k : ℕ} (hk : 1 ≤ k) :
    ∑ ω : (Fin k → Bool), (-1 : ℝ) ^ (cubeWeight ω) = 0 := by
  let j : Fin k := ⟨0, by omega⟩
  have hsymm : (∑ ω : (Fin k → Bool), (-1 : ℝ) ^ (cubeWeight ω)) =
      -(∑ ω : (Fin k → Bool), (-1 : ℝ) ^ (cubeWeight ω)) := by
    rw [← Finset.sum_neg_distrib]
    exact (Fintype.sum_equiv (flipCoord j) _ _ fun ω ↦ (cubeWeight_flipCoord j ω).symm).symm
  linarith

private lemma sum_ite_neg_one_pow_cubeWeight {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    ∑ ω : (Fin k → Bool), (if ω i then (-1 : ℝ) ^ (cubeWeight ω) else 0) = 0 := by
  let j : Fin k := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hij : i ≠ j := by
    intro h; have hval := congrArg Fin.val h
    dsimp [j] at hval; split_ifs at hval with hi0 <;> simp at hval <;> omega
  have hsymm : (∑ ω : (Fin k → Bool), (if ω i then (-1 : ℝ) ^ (cubeWeight ω) else 0)) =
      -(∑ ω : (Fin k → Bool), (if ω i then (-1 : ℝ) ^ (cubeWeight ω) else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv (flipCoord j) _ _ fun ω ↦ ?_).symm
    have hfix : (flipCoord j ω) i = ω i := by simp [flipCoord, hij]
    rw [hfix, cubeWeight_flipCoord j ω]; split_ifs <;> simp
  linarith

private lemma conj_exp_two_pi_I_mul (r : ℝ) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma parityConj_exp_two_pi_I_mul (m : ℕ) (r : ℝ) :
    parityConj m (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (((-1 : ℝ) ^ m * r : ℝ) : ℂ)) := by
  rw [parityConj_def]; split_ifs with hm
  · rw [hm.neg_one_pow, one_mul]
  · rw [(Nat.not_even_iff_odd.mp hm).neg_one_pow, neg_one_mul, conj_exp_two_pi_I_mul]
    congr 1; push_cast; ring

/-- Every linear phase $n \mapsto e^{2\pi i \alpha n}$ has exact interval Gowers norm
$\|e^{2\pi i \alpha \cdot}\|_{U^k[N]} = 1$ for $k \ge 2$, $N \ge 1$, $\alpha \in \mathbb{R}$. -/
theorem intervalGowersNorm_linearPhase_eq_one {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) (α : ℝ) :
    intervalGowersNorm k N
      (fun n ↦ Complex.exp (2 * Real.pi * Complex.I * (α * (n : ℝ)))) = 1 := by
  have hk1 : 1 ≤ k := by omega
  have : NeZero (2 ^ (k + 1) * N) := ⟨by positivity⟩
  set N' := 2 ^ (k + 1) * N
  let e : ℕ → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I * (α * (n : ℝ)))
  have hdiag : gowersBoxDiag k (intervalExt N N' e) =
      gowersBoxDiag k (intervalExt N N' (fun _ ↦ 1)) := by
    rw [gowersBoxDiag_def, gowersBoxDiag_def, gowersBoxInner_def, gowersBoxInner_def]
    refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun h _ ↦ ?_
    by_cases hall : ∀ ω : (Fin k → Bool),
        1 ≤ (x + cubeShift ω h).val ∧ (x + cubeShift ω h).val ≤ N
    · have hx : 1 ≤ x.val ∧ x.val ≤ N := by
        simpa [cubeShift_const_false] using hall (fun _ ↦ false)
      let d : Fin k → ℤ := fun i ↦ ((x + h i).val : ℤ) - (x.val : ℤ)
      have hd_cast (i : Fin k) : ((d i : ℤ) : ZMod N') = h i := by
        dsimp [d]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel_left]
      have hd_bdd (i : Fin k) : -(N : ℤ) < d i ∧ d i < (N : ℤ) := by
        let ei : Fin k → Bool := fun j ↦ decide (j = i)
        have hxi := hall ei; rw [show cubeShift ei h = h i by rw [cubeShift_def]; simp [ei]] at hxi
        dsimp [d]; omega
      have hval_eq (ω : Fin k → Bool) :
          ((x + cubeShift ω h).val : ℤ) = (x.val : ℤ) + ∑ i : Fin k, if ω i then d i else 0 := by
        let S : ℤ := (x.val : ℤ) + ∑ i : Fin k, if ω i then d i else 0
        have hS_cast : (S : ZMod N') = x + cubeShift ω h := by
          dsimp [S]; push_cast; rw [ZMod.natCast_zmod_val, cubeShift_def]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> [exact hd_cast i; simp]
        have hdvd : (N' : ℤ) ∣ S - ((x + cubeShift ω h).val : ℤ) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
            push_cast; rw [hS_cast, ZMod.natCast_zmod_val, sub_self])
        have hsum_abs : |∑ i : Fin k, if ω i then d i else 0| ≤ (k : ℤ) * (N : ℤ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
            split_ifs <;> [exact le_of_lt (abs_lt.mpr (hd_bdd i)); simp]).trans_eq (by simp)
        have hN'_gt : ((k + 1 : ℕ) : ℤ) * (N : ℤ) < (N' : ℤ) := by
          dsimp [N']; exact_mod_cast Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by omega)
        have hω := hall ω
        have hbound : |S - ((x + cubeShift ω h).val : ℤ)| < (N' : ℤ) := by
          have habs := abs_le.mp hsum_abs
          rw [abs_lt]; constructor <;> dsimp [S] <;> push_cast at hN'_gt <;> linarith
        obtain ⟨q, hq⟩ := hdvd
        have hq0 : q = 0 := by
          by_contra hne
          have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hne
          have hge : (N' : ℤ) ≤ |S - ((x + cubeShift ω h).val : ℤ)| := by
            rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg N')]; nlinarith
          omega
        linarith [show S - ((x + cubeShift ω h).val : ℤ) = 0 by rw [hq, hq0, mul_zero]]
      have hrhs : (∏ ω : (Fin k → Bool),
          parityConj (cubeWeight ω) (intervalExt N N' (fun _ ↦ 1) (x + cubeShift ω h))) = 1 :=
        Finset.prod_eq_one fun ω _ ↦ by
          rw [intervalExt_apply_of_neZero, ite_eq_left (hall ω), parityConj_one_right]
      have hlhs : (∏ ω : (Fin k → Bool),
          parityConj (cubeWeight ω) (intervalExt N N' e (x + cubeShift ω h))) =
          Complex.exp (2 * Real.pi * Complex.I *
            ((α * ∑ ω : (Fin k → Bool),
              (-1 : ℝ) ^ (cubeWeight ω) * ((x + cubeShift ω h).val : ℝ) : ℝ) : ℂ)) := by
        have hfac (ω : Fin k → Bool) :
            parityConj (cubeWeight ω) (intervalExt N N' e (x + cubeShift ω h)) =
              Complex.exp (2 * Real.pi * Complex.I *
                ((α * ((-1 : ℝ) ^ (cubeWeight ω) * ((x + cubeShift ω h).val : ℝ)) : ℝ) : ℂ)) := by
          rw [intervalExt_apply_of_neZero, ite_eq_left (hall ω)]; dsimp [e]
          rw [show (α : ℂ) * ((x + cubeShift ω h).val : ℂ) =
              (((α * ((x + cubeShift ω h).val : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
            parityConj_exp_two_pi_I_mul]
          congr 2; push_cast; ring
        simp_rw [hfac, ← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
      have hexp_zero : ∑ ω : (Fin k → Bool),
          (-1 : ℝ) ^ (cubeWeight ω) * ((x + cubeShift ω h).val : ℝ) = 0 := by
        have hcast (ω : Fin k → Bool) : ((x + cubeShift ω h).val : ℝ) =
            (x.val : ℝ) + ∑ i : Fin k, if ω i then (d i : ℝ) else 0 := by
          simpa [apply_ite] using congrArg (Int.cast (R := ℝ)) (hval_eq ω)
        simp_rw [hcast, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_neg_one_pow_cubeWeight hk1, zero_mul, zero_add, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hterm : (∑ ω : (Fin k → Bool),
            (-1 : ℝ) ^ (cubeWeight ω) * (if ω i then (d i : ℝ) else 0)) =
            (d i : ℝ) * ∑ ω : (Fin k → Bool), (if ω i then (-1 : ℝ) ^ (cubeWeight ω) else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
        rw [hterm, sum_ite_neg_one_pow_cubeWeight hk i, mul_zero]
      rw [hrhs, hlhs, hexp_zero, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    · push Not at hall; obtain ⟨ω₀, hω₀⟩ := hall
      have hnot : ¬ (1 ≤ (x + cubeShift ω₀ h).val ∧ (x + cubeShift ω₀ h).val ≤ N) := fun h1 ↦
        lt_irrefl _ (lt_of_le_of_lt h1.2 (hω₀ h1.1))
      rw [Finset.prod_eq_zero (Finset.mem_univ ω₀)
          (by rw [intervalExt_apply_of_neZero, ite_eq_right hnot, parityConj_zero_right]),
        Finset.prod_eq_zero (Finset.mem_univ ω₀)
          (by rw [intervalExt_apply_of_neZero, ite_eq_right hnot, parityConj_zero_right])]
  rw [intervalGowersNorm_of_pos hk1 hN, gowersNorm_def, gowersNorm_def, hdiag]
  exact div_self (by
    rw [← gowersNorm_def]
    exact (gowersNorm_intervalExt_one_pos hk1 hN (lt_two_pow_succ_mul (k := k) hN)).ne')

/-- Single-spike lower bound for $\|M \mathbf{1}_{\{1\}}\|_{U^k[N]}$ ($k, N \ge 1$, $M \ge 0$),
witnessing unboundedness of the $U^k[N]$ norm when the $L^\infty$ bound is dropped. -/
theorem intervalGowersNorm_single_spike_ge {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    {M : ℝ} (hM : 0 ≤ M) :
    M / ((2 ^ (k + 1) * N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))) ≤
      intervalGowersNorm k N (fun n ↦ if n = 1 then (M : ℂ) else 0) := by
  have : NeZero (2 ^ (k + 1) * N) := ⟨by positivity⟩
  rw [intervalGowersNorm_of_pos hk hN]
  set N' := 2 ^ (k + 1) * N
  have hNN' : N < N' := lt_two_pow_succ_mul (k := k) hN
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr (NeZero.pos N')
  have hden_pos : 0 < gowersNorm k (intervalExt N N' (fun _ ↦ 1)) :=
    gowersNorm_intervalExt_one_pos hk hN hNN'
  have hden_le : gowersNorm k (intervalExt N N' (fun _ ↦ 1)) ≤ 1 :=
    gowersNorm_le_one_of_norm_le_one hk fun z ↦
      norm_intervalExt_le zero_le_one (fun _ _ ↦ by simp) z
  refine le_trans ?_ ((le_div_iff₀ hden_pos).mpr
    (mul_le_of_le_one_right (gowersNorm_nonneg hk _) hden_le))
  let sp : ZMod N' → ℝ := fun z ↦ if z.val = 1 then M else 0
  have hsp_eq : intervalExt N N' (fun n ↦ if n = 1 then (M : ℂ) else 0) = fun z ↦ (sp z : ℂ) := by
    ext z; by_cases hz : z.val = 1 <;> simp [sp, hz, hN, NeZero.pos N']
  have hsp_nonneg (z : ZMod N') : 0 ≤ sp z := by dsimp [sp]; split_ifs <;> linarith
  have h1val : ((1 : ZMod N').val) = 1 :=
    (ZMod.val_one_eq_one_mod _).trans (Nat.mod_eq_of_lt (by omega))
  have hre_ge : M ^ (2 ^ k) / (N' : ℝ) ^ (k + 1) ≤
      (gowersBoxDiag k (intervalExt N N' (fun n ↦ if n = 1 then (M : ℂ) else 0))).re := by
    rw [hsp_eq, gowersBoxDiag_ofReal_re, Fintype.expect_eq_sum_div_card, ZMod.card,
      show M ^ (2 ^ k) / (N' : ℝ) ^ (k + 1) = (M ^ (2 ^ k) / (N' : ℝ) ^ k) / (N' : ℝ) by
        rw [div_div, pow_succ]]
    refine div_le_div_of_nonneg_right ?_ hN'_pos.le
    have hprod_one : (∏ ω : (Fin k → Bool),
        sp ((1 : ZMod N') + cubeShift ω (0 : Fin k → ZMod N'))) = M ^ (2 ^ k) := by
      rw [Finset.prod_congr rfl fun ω _ ↦ (by
            rw [cubeShift_zero_right, add_zero]; dsimp [sp]; exact ite_eq_left h1val :
            sp ((1 : ZMod N') + cubeShift ω (0 : Fin k → ZMod N')) = M),
        Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hsingle_h : M ^ (2 ^ k) / (N' : ℝ) ^ k ≤
        𝔼 h : (Fin k → ZMod N'), ∏ ω : (Fin k → Bool), sp ((1 : ZMod N') + cubeShift ω h) := by
      rw [Fintype.expect_eq_sum_div_card, show (Fintype.card (Fin k → ZMod N') : ℝ) = (N' : ℝ) ^ k
        by simp [ZMod.card], ← hprod_one]
      exact div_le_div_of_nonneg_right (Finset.single_le_sum
        (f := fun h : Fin k → ZMod N' ↦ ∏ ω : (Fin k → Bool), sp ((1 : ZMod N') + cubeShift ω h))
        (fun h _ ↦ Finset.prod_nonneg fun ω _ ↦ hsp_nonneg _) (Finset.mem_univ _)) (by positivity)
    exact hsingle_h.trans (Finset.single_le_sum
      (f := fun x : ZMod N' ↦
        𝔼 h : (Fin k → ZMod N'), ∏ ω : (Fin k → Bool), sp (x + cubeShift ω h))
      (fun x _ ↦ Finset.expect_nonneg fun h _ ↦ Finset.prod_nonneg fun ω _ ↦ hsp_nonneg _)
      (Finset.mem_univ (1 : ZMod N')))
  have hrt := Real.rpow_le_rpow (by positivity) hre_ge
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ k : ℝ))
  rw [← gowersNorm_def] at hrt
  refine le_trans (le_of_eq ?_) hrt
  rw [Real.div_rpow (pow_nonneg hM _) (pow_nonneg hN'_pos.le _),
    show ((1 : ℝ) / (2 ^ k : ℝ)) = (((2 ^ k : ℕ) : ℝ))⁻¹ by
      rw [one_div, Nat.cast_pow, Nat.cast_ofNat],
    Real.pow_rpow_inv_natCast hM (by positivity), ← Real.rpow_natCast (N' : ℝ) (k + 1),
    ← Real.rpow_mul hN'_pos.le, ← div_eq_mul_inv,
    show (N' : ℝ) = (2 ^ (k + 1) * N : ℝ) by dsimp [N']; push_cast; rfl]
  congr 2; push_cast; ring
end IntervalGowersNorm

end AddCommGroup

namespace QuotientGroup

/-! ### Section 2: Homogeneous Coset Metric and 1-Step Circle Nilmanifold -/

section CosetDist
/-- Homogeneous coset pseudodistance
$d_{G/\Gamma}(x\Gamma, y\Gamma) = \inf_{\gamma_1, \gamma_2 \in \Gamma} d(x\gamma_1, y\gamma_2)$
on a left coset space $G/\Gamma$. -/
noncomputable def cosetDist {G : Type*} [Group G] [PseudoMetricSpace G] (Γ : Subgroup G)
    (x y : G ⧸ Γ) : ℝ :=
  Quotient.liftOn₂' x y
    (fun a b ↦ sInf {r : ℝ | ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, r = dist (a * γ₁) (b * γ₂)})
    (fun a₁ b₁ a₂ b₂ ha hb ↦ congrArg sInf <| Set.ext fun r ↦
      ⟨fun ⟨γ₁, h₁, γ₂, h₂, hr⟩ ↦
        ⟨(a₁⁻¹ * a₂)⁻¹ * γ₁, Γ.mul_mem (Γ.inv_mem ((QuotientGroup.leftRel_apply).mp ha)) h₁,
          (b₁⁻¹ * b₂)⁻¹ * γ₂, Γ.mul_mem (Γ.inv_mem ((QuotientGroup.leftRel_apply).mp hb)) h₂,
          by rw [hr]; congr 1 <;> group⟩,
       fun ⟨γ₁, h₁, γ₂, h₂, hr⟩ ↦
        ⟨a₁⁻¹ * a₂ * γ₁, Γ.mul_mem ((QuotientGroup.leftRel_apply).mp ha) h₁,
          b₁⁻¹ * b₂ * γ₂, Γ.mul_mem ((QuotientGroup.leftRel_apply).mp hb) h₂,
          by rw [hr]; congr 1 <;> group⟩⟩)

/-- Definitional unfolding of `QuotientGroup.cosetDist`. -/
lemma cosetDist_def {G : Type*} [Group G] [PseudoMetricSpace G] (Γ : Subgroup G) (x y : G ⧸ Γ) :
    cosetDist Γ x y = Quotient.liftOn₂' x y
      (fun a b ↦ sInf {r : ℝ | ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, r = dist (a * γ₁) (b * γ₂)})
      (fun a₁ b₁ a₂ b₂ ha hb ↦ congrArg sInf <| Set.ext fun r ↦
        ⟨fun ⟨γ₁, h₁, γ₂, h₂, hr⟩ ↦
          ⟨(a₁⁻¹ * a₂)⁻¹ * γ₁, Γ.mul_mem (Γ.inv_mem ((QuotientGroup.leftRel_apply).mp ha)) h₁,
            (b₁⁻¹ * b₂)⁻¹ * γ₂, Γ.mul_mem (Γ.inv_mem ((QuotientGroup.leftRel_apply).mp hb)) h₂,
            by rw [hr]; congr 1 <;> group⟩,
         fun ⟨γ₁, h₁, γ₂, h₂, hr⟩ ↦
          ⟨a₁⁻¹ * a₂ * γ₁, Γ.mul_mem ((QuotientGroup.leftRel_apply).mp ha) h₁,
            b₁⁻¹ * b₂ * γ₂, Γ.mul_mem ((QuotientGroup.leftRel_apply).mp hb) h₂,
            by rw [hr]; congr 1 <;> group⟩⟩) := rfl

/-- Evaluation of `QuotientGroup.cosetDist` on coset representatives `a, b : G`. -/
@[simp, grind =] lemma cosetDist_mk {G : Type*} [Group G] [PseudoMetricSpace G]
    (Γ : Subgroup G) (a b : G) :
    cosetDist Γ (QuotientGroup.mk a) (QuotientGroup.mk b) =
      sInf {r : ℝ | ∃ γ₁ ∈ Γ, ∃ γ₂ ∈ Γ, r = dist (a * γ₁) (b * γ₂)} := rfl

/-- Nonnegativity $0 \le d_{G/\Gamma}(x, y)$ of the homogeneous coset distance. -/
theorem cosetDist_nonneg {G : Type*} [Group G] [PseudoMetricSpace G] (Γ : Subgroup G)
    (x y : G ⧸ Γ) : 0 ≤ cosetDist Γ x y := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [cosetDist_mk]; exact Real.sInf_nonneg fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg

/-- Reflexivity $d_{G/\Gamma}(x, x) = 0$ of the homogeneous coset distance. -/
@[simp, grind =] theorem cosetDist_self {G : Type*} [Group G] [PseudoMetricSpace G]
    (Γ : Subgroup G) (x : G ⧸ Γ) : cosetDist Γ x x = 0 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  refine le_antisymm ?_ (cosetDist_nonneg Γ _ _)
  rw [cosetDist_mk]
  exact csInf_le ⟨0, fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg⟩
    ⟨1, Γ.one_mem, 1, Γ.one_mem, by simp⟩

/-- Symmetry $d_{G/\Gamma}(x, y) = d_{G/\Gamma}(y, x)$ of the homogeneous coset distance. -/
theorem cosetDist_comm {G : Type*} [Group G] [PseudoMetricSpace G] (Γ : Subgroup G)
    (x y : G ⧸ Γ) : cosetDist Γ x y = cosetDist Γ y x := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [cosetDist_mk, cosetDist_mk]; congr 1; ext r
  exact ⟨fun ⟨γ₁, h₁, γ₂, h₂, hr⟩ ↦ ⟨γ₂, h₂, γ₁, h₁, hr.trans (dist_comm _ _)⟩,
    fun ⟨γ₁, h₁, γ₂, h₂, hr⟩ ↦ ⟨γ₂, h₂, γ₁, h₁, hr.trans (dist_comm _ _)⟩⟩

/-- Projection contraction $d_{G/\Gamma}(a\Gamma, b\Gamma) \le d(a, b)$. -/
theorem cosetDist_le_dist {G : Type*} [Group G] [PseudoMetricSpace G] (Γ : Subgroup G)
    (a b : G) : cosetDist Γ (QuotientGroup.mk a) (QuotientGroup.mk b) ≤ dist a b := by
  rw [cosetDist_mk]
  exact csInf_le ⟨0, fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg⟩
    ⟨1, Γ.one_mem, 1, Γ.one_mem, by simp⟩

/-- Under a right-invariant pseudometric on $G$, `cosetDist` reduces to a single infimum
$\inf_{\gamma \in \Gamma} d(a\gamma, b)$. -/
theorem cosetDist_mk_of_rightInv {G : Type*} [Group G] [PseudoMetricSpace G]
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) (Γ : Subgroup G) (a b : G) :
    cosetDist Γ (QuotientGroup.mk a) (QuotientGroup.mk b) =
      sInf {r : ℝ | ∃ γ ∈ Γ, r = dist (a * γ) b} := by
  rw [cosetDist_mk]; congr 1; ext r; constructor
  · rintro ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩
    refine ⟨γ₁ * γ₂⁻¹, Γ.mul_mem hγ₁ (Γ.inv_mem hγ₂), ?_⟩
    rw [← mul_assoc, ← hinv (a * γ₁) (b * γ₂) γ₂⁻¹, mul_inv_cancel_right]
  · rintro ⟨γ, hγ, rfl⟩; exact ⟨γ, hγ, 1, Γ.one_mem, by simp⟩

/-- Triangle inequality for `cosetDist` under a right-invariant pseudometric on $G$. -/
theorem cosetDist_triangle {G : Type*} [Group G] [PseudoMetricSpace G]
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) (Γ : Subgroup G) (x y z : G ⧸ Γ) :
    cosetDist Γ x z ≤ cosetDist Γ x y + cosetDist Γ y z := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective z
  have hstep (γ₁ γ₂ : G) (hγ₁ : γ₁ ∈ Γ) (hγ₂ : γ₂ ∈ Γ) :
      cosetDist Γ (QuotientGroup.mk a) (QuotientGroup.mk c) ≤
        dist (a * γ₁) b + dist (b * γ₂) c := by
    rw [cosetDist_mk_of_rightInv hinv Γ a c]
    refine (csInf_le (s := {r : ℝ | ∃ γ ∈ Γ, r = dist (a * γ) c})
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ dist_nonneg⟩ ⟨γ₁ * γ₂, Γ.mul_mem hγ₁ hγ₂, rfl⟩).trans ?_
    rw [← mul_assoc]; exact (dist_triangle _ (b * γ₂) c).trans_eq (by rw [hinv])
  have hstep₂ (γ₂ : G) (hγ₂ : γ₂ ∈ Γ) :
      cosetDist Γ (QuotientGroup.mk a) (QuotientGroup.mk c) - dist (b * γ₂) c ≤
        cosetDist Γ (QuotientGroup.mk a) (QuotientGroup.mk b) := by
    rw [cosetDist_mk_of_rightInv hinv Γ a b]
    exact le_csInf ⟨dist (a * 1) b, 1, Γ.one_mem, rfl⟩ fun _ ⟨γ₁, hγ₁, hr⟩ ↦ by
      linarith [hstep γ₁ γ₂ hγ₁ hγ₂]
  have hfinal : cosetDist Γ (QuotientGroup.mk a) (QuotientGroup.mk c) -
      cosetDist Γ (QuotientGroup.mk a) (QuotientGroup.mk b) ≤
      cosetDist Γ (QuotientGroup.mk b) (QuotientGroup.mk c) := by
    rw [cosetDist_mk_of_rightInv hinv Γ b c]
    exact le_csInf ⟨dist (b * 1) c, 1, Γ.one_mem, rfl⟩ fun _ ⟨γ₂, hγ₂, hr⟩ ↦ by
      linarith [hstep₂ γ₂ hγ₂]
  linarith

/-- Separation of points: when $G$ is a metric space with separately continuous multiplication
and right-invariant metric and $\Gamma \le G$ is closed, $d_{G/\Gamma}(x, y) = 0 \iff x = y$. -/
theorem cosetDist_eq_zero_iff {G : Type*} [Group G] [MetricSpace G] [SeparatelyContinuousMul G]
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y)
    {Γ : Subgroup G} (hclosed : IsClosed (Γ : Set G)) (x y : G ⧸ Γ) :
    cosetDist Γ x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ hxy ▸ cosetDist_self Γ x⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [cosetDist_mk_of_rightInv hinv Γ a b] at h0
  have haΓ_closed : IsClosed ((a * ·) '' (Γ : Set G)) :=
    (Homeomorph.mulLeft a).isClosed_image.mpr hclosed
  have hb_cl : b ∈ closure ((a * ·) '' (Γ : Set G)) := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨r, ⟨γ, hγ, rfl⟩, hrε⟩ :=
      (csInf_lt_iff (s := {r : ℝ | ∃ γ ∈ Γ, r = dist (a * γ) b})
        ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ dist_nonneg⟩ ⟨dist (a * 1) b, 1, Γ.one_mem, rfl⟩).mp
        (by linarith)
    exact ⟨a * γ, ⟨γ, hγ, rfl⟩, by rwa [dist_comm]⟩
  rw [haΓ_closed.closure_eq] at hb_cl
  obtain ⟨γ, hγ, hab⟩ := hb_cl
  exact QuotientGroup.eq.mpr (by rwa [← hab, inv_mul_cancel_left])
end CosetDist

section CircleNilmanifold
/-- Canonical Euclidean `MetricSpace` structure on `Multiplicative ℝ`, compatible definitionally
with `instUniformSpaceMultiplicative` and `instTopologicalSpaceMultiplicative`. -/
@[instance_reducible] noncomputable def realMulMetricSpace : MetricSpace (Multiplicative ℝ) :=
  inferInstanceAs (MetricSpace ℝ)

/-- Distance formula for `QuotientGroup.realMulMetricSpace` on `Multiplicative ℝ`. -/
lemma realMulMetricSpace_dist (x y : Multiplicative ℝ) :
    @dist _ realMulMetricSpace.toDist x y = |Multiplicative.toAdd x - Multiplicative.toAdd y| :=
  rfl

/-- Right-invariance of `realMulMetricSpace` on `Multiplicative ℝ`. -/
theorem realMulMetricSpace_dist_rightInv (x y z : Multiplicative ℝ) :
    @dist _ realMulMetricSpace.toDist (x * z) (y * z) =
      @dist _ realMulMetricSpace.toDist x y := by
  simp only [realMulMetricSpace_dist, toAdd_mul, add_sub_add_right_eq_sub]

/-- `Multiplicative ℝ` equipped with `realMulMetricSpace` is a topological group. -/
theorem isTopologicalGroup_realMulMetricSpace :
    @IsTopologicalGroup (Multiplicative ℝ)
      realMulMetricSpace.toUniformSpace.toTopologicalSpace _ := inferInstance

/-- `Multiplicative ℝ` equipped with `realMulMetricSpace` is connected. -/
theorem connectedSpace_realMulMetricSpace :
    @ConnectedSpace (Multiplicative ℝ) realMulMetricSpace.toUniformSpace.toTopologicalSpace :=
  inferInstanceAs (ConnectedSpace ℝ)

/-- Canonical integer lattice $\mathbb{Z} \le \mathrm{Multiplicative}\,\mathbb{R}$ generated by
$\mathrm{ofAdd}(1)$. -/
def circleIntSubgroup : Subgroup (Multiplicative ℝ) :=
  Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))

/-- Definitional unfolding of `QuotientGroup.circleIntSubgroup`. -/
lemma circleIntSubgroup_def :
    circleIntSubgroup = Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ)) := rfl

/-- Membership in `circleIntSubgroup` means `Multiplicative.toAdd x` is an integer. -/
@[simp, grind =] lemma mem_circleIntSubgroup_iff {x : Multiplicative ℝ} :
    x ∈ circleIntSubgroup ↔ ∃ n : ℤ, Multiplicative.toAdd x = (n : ℝ) := by
  rw [circleIntSubgroup_def, Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by rw [← hn]; simp⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, Multiplicative.toAdd.injective (by simp [hn])⟩⟩

private lemma circleIntSubgroup_eq_toSubgroup_zmultiples :
    circleIntSubgroup = AddSubgroup.toSubgroup (AddSubgroup.zmultiples (1 : ℝ)) := by
  ext x; rw [mem_circleIntSubgroup_iff]
  change (∃ n : ℤ, Multiplicative.toAdd x = (n : ℝ)) ↔
    Multiplicative.toAdd x ∈ AddSubgroup.zmultiples (1 : ℝ)
  rw [AddSubgroup.mem_zmultiples_iff]; simp [eq_comm]

/-- `Group.lowerCentralFiltration (Multiplicative ℝ)` has filtration degree $1$. -/
theorem hasFiltrationDegree_lowerCentralFiltration_realMul :
    Group.HasFiltrationDegree (Group.lowerCentralFiltration (Multiplicative ℝ)) 1 := by
  rw [Group.hasFiltrationDegree_lowerCentralFiltration_iff, Subgroup.top_lowerCentralSeries_one]
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mpr fun x _ y _ ↦ mul_comm y x

/-- The integer subgroup `circleIntSubgroup` is a compact $1$-step nilmanifold lattice in
`Multiplicative ℝ`. -/
theorem isNilmanifoldLattice_circleIntSubgroup :
    @Subgroup.IsNilmanifoldLattice (Multiplicative ℝ) _
      realMulMetricSpace.toUniformSpace.toTopologicalSpace 1 circleIntSubgroup := by
  have hhomeoSub : ↥circleIntSubgroup ≃ₜ AddSubgroup.zmultiples (1 : ℝ) :=
    { toFun := fun x ↦
        ⟨Multiplicative.toAdd x.val, circleIntSubgroup_eq_toSubgroup_zmultiples.le x.property⟩
      invFun := fun y ↦
        ⟨Multiplicative.ofAdd y.val, circleIntSubgroup_eq_toSubgroup_zmultiples.ge y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_toAdd.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_ofAdd.comp continuous_subtypeVal).subtype_mk _ }
  have hhomeoQuot : Multiplicative ℝ ⧸ circleIntSubgroup ≃ₜ
      ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ) :=
    Homeomorph.Quotient.congr
      ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩ fun x y ↦ by
        rw [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply,
          circleIntSubgroup_eq_toSubgroup_zmultiples]; rfl
  have hdisc : DiscreteTopology circleIntSubgroup :=
    hhomeoSub.discreteTopology_iff.mpr inferInstance
  have hcocomp : circleIntSubgroup.IsCocompact := ⟨hhomeoQuot.symm.compactSpace⟩
  exact (Subgroup.isNilmanifoldLattice_iff 1 circleIntSubgroup).mpr
    ⟨hasFiltrationDegree_lowerCentralFiltration_realMul, ⟨hdisc⟩⟩

/-- Scaled character observable $\Phi(t + \mathbb{Z}) = (1 + 2\pi)^{-1} e^{2\pi i t}$ on the
$1$-step circle nilmanifold $\mathrm{Multiplicative}\,\mathbb{R} / \mathbb{Z}$. -/
noncomputable def circleExpObs (x : Multiplicative ℝ ⧸ circleIntSubgroup) : ℂ :=
  Quotient.liftOn' x
    (fun a ↦ (1 + 2 * Real.pi : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd a : ℝ) : ℂ)))
    (fun a b hab ↦ by
      obtain ⟨n, hn⟩ := mem_circleIntSubgroup_iff.mp ((QuotientGroup.leftRel_apply).mp hab)
      have hsub : Multiplicative.toAdd b = Multiplicative.toAdd a + (n : ℝ) := by
        simp only [toAdd_mul, toAdd_inv] at hn; linarith
      congr 1; rw [hsub]; push_cast
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (((Multiplicative.toAdd a : ℝ) : ℂ) + (n : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * ((Multiplicative.toAdd a : ℝ) : ℂ) +
            (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one])

/-- Definitional unfolding of `QuotientGroup.circleExpObs`. -/
lemma circleExpObs_def (x : Multiplicative ℝ ⧸ circleIntSubgroup) :
    circleExpObs x = Quotient.liftOn' x
      (fun a ↦ (1 + 2 * Real.pi : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd a : ℝ) : ℂ)))
      (fun a b hab ↦ by
        obtain ⟨n, hn⟩ := mem_circleIntSubgroup_iff.mp ((QuotientGroup.leftRel_apply).mp hab)
        have hsub : Multiplicative.toAdd b = Multiplicative.toAdd a + (n : ℝ) := by
          simp only [toAdd_mul, toAdd_inv] at hn; linarith
        congr 1; rw [hsub]; push_cast
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (((Multiplicative.toAdd a : ℝ) : ℂ) + (n : ℂ)) =
            2 * (Real.pi : ℂ) * Complex.I * ((Multiplicative.toAdd a : ℝ) : ℂ) +
              (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
          Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I,
          one_zpow, mul_one]) := rfl

/-- Evaluation of `QuotientGroup.circleExpObs` on a coset representative `a : Multiplicative ℝ`. -/
@[simp, grind =] lemma circleExpObs_mk (a : Multiplicative ℝ) :
    circleExpObs (QuotientGroup.mk (s := circleIntSubgroup) a) =
      (1 + 2 * Real.pi : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((Multiplicative.toAdd a : ℝ) : ℂ)) := rfl

private lemma norm_one_add_two_pi : ‖(1 + 2 * Real.pi : ℂ)‖ = 1 + 2 * Real.pi := by
  rw [show (1 + 2 * Real.pi : ℂ) = ((1 + 2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by linarith [Real.pi_pos])]

/-- Uniform $1$-boundedness $\|\Phi(x)\| \le 1$ of `circleExpObs`. -/
theorem norm_circleExpObs_le_one (x : Multiplicative ℝ ⧸ circleIntSubgroup) :
    ‖circleExpObs x‖ ≤ 1 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  rw [circleExpObs_mk, norm_mul, norm_inv, norm_one_add_two_pi,
    show 2 * (Real.pi : ℂ) * Complex.I * ((Multiplicative.toAdd a : ℝ) : ℂ) =
      (((2 * Real.pi * Multiplicative.toAdd a : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact inv_le_one_of_one_le₀ (by linarith [Real.pi_pos])

/-- Chord-length estimate $\|e^{it} - 1\| \le |t|$ for all $t \in \mathbb{R}$. -/
theorem _root_.Complex.norm_exp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ≤ |t| := by
  rw [mul_comm, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- $1$-Lipschitz regularity of `circleExpObs` with respect to the homogeneous coset metric on
$\mathrm{Multiplicative}\,\mathbb{R} / \mathbb{Z}$. -/
theorem dist_circleExpObs_le_cosetDist (x y : Multiplicative ℝ ⧸ circleIntSubgroup) :
    dist (circleExpObs x) (circleExpObs y) ≤
      @cosetDist _ _ realMulMetricSpace.toPseudoMetricSpace circleIntSubgroup x y := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x; obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [@cosetDist_mk_of_rightInv _ _ realMulMetricSpace.toPseudoMetricSpace
    realMulMetricSpace_dist_rightInv]
  refine le_csInf ⟨@dist _ realMulMetricSpace.toDist (a * 1) b, 1, circleIntSubgroup.one_mem, rfl⟩
    fun r ⟨γ, hγ, hr⟩ ↦ ?_
  subst hr
  rw [show (QuotientGroup.mk (s := circleIntSubgroup) a) =
        QuotientGroup.mk (s := circleIntSubgroup) (a * γ) from
      QuotientGroup.eq.mpr (by simpa using hγ),
    circleExpObs_mk, circleExpObs_mk, dist_eq_norm, ← mul_sub, norm_mul, norm_inv,
    norm_one_add_two_pi, realMulMetricSpace_dist]
  set u : ℝ := Multiplicative.toAdd (a * γ); set v : ℝ := Multiplicative.toAdd b
  rw [show Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (v : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (v : ℂ)) *
        (Complex.exp (Complex.I * ((2 * Real.pi * (u - v) : ℝ) : ℂ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
    norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) = (((2 * Real.pi * v : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hlip := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (u - v))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlip
  have hpi := Real.pi_pos
  exact (mul_le_mul_of_nonneg_left hlip (by positivity)).trans <| by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ (by linarith)).mpr (by linarith))
      (abs_nonneg _)).trans_eq (one_mul _)
end CircleNilmanifold

end QuotientGroup

namespace AddCommGroup

/-! ### Section 3: standard Lean axioms $U^2[N]$ Fourier and Nilsequence Inverse Theorems -/

section U2IntervalInverse
private lemma gowersNorm_two_intervalExt_one_pow_four_ge {N : ℕ} (hN : 1 ≤ N) [NeZero (8 * N)] :
    (1 : ℝ) / 1024 ≤ (gowersNorm 2 (intervalExt N (8 * N) (fun _ ↦ 1))) ^ 4 := by
  have hNM : N < 8 * N := by omega
  have hM_pos : (0 : ℝ) < ((8 * N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let ind : ZMod (8 * N) → ℝ := fun z ↦ if 1 ≤ z.val ∧ z.val ≤ N then 1 else 0
  let c : ZMod (8 * N) → ℝ := fun t ↦ ∑ x : ZMod (8 * N), ind (x + t) * ind x
  have hderiv_norm (t : ZMod (8 * N)) :
      ‖𝔼 x : ZMod (8 * N), mulDeriv t (intervalExt N (8 * N) (fun _ ↦ 1)) x‖ =
        c t / ((8 * N : ℕ) : ℝ) := by
    have hmul (x : ZMod (8 * N)) :
        mulDeriv t (intervalExt N (8 * N) (fun _ ↦ 1)) x = ((ind (x + t) * ind x : ℝ) : ℂ) := by
      rw [mulDeriv_apply, intervalExt_apply_of_neZero, intervalExt_apply_of_neZero]
      dsimp [ind]; split_ifs <;> simp
    simp_rw [hmul, ← Complex.ofReal_expect, Fintype.expect_eq_sum_div_card, ZMod.card]
    have hc_nonneg : 0 ≤ c t := Finset.sum_nonneg fun x _ ↦
      mul_nonneg (by dsimp [ind]; split_ifs <;> norm_num) (by dsimp [ind]; split_ifs <;> norm_num)
    exact Complex.norm_of_nonneg (div_nonneg hc_nonneg hM_pos.le)
  rw [gowersNorm_two_pow_four_eq_expect, Fintype.expect_eq_sum_div_card, ZMod.card]
  simp_rw [hderiv_norm, div_pow, ← Finset.sum_div, div_div, ← pow_succ]
  let S : Finset (ZMod (8 * N)) :=
    (Finset.Ico (-(N : ℤ)) (N : ℤ)).image (fun k : ℤ ↦ (k : ZMod (8 * N)))
  have hS_card : (S.card : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (Finset.card_image_le (s := Finset.Ico (-(N : ℤ)) (N : ℤ))).trans_eq
      (by rw [Int.card_Ico]; omega)
  have hsupp (t : ZMod (8 * N)) (ht : t ∉ S) : c t = 0 := Finset.sum_eq_zero fun x _ ↦ by
    by_cases h1 : 1 ≤ (x + t).val ∧ (x + t).val ≤ N
    · by_cases h2 : 1 ≤ x.val ∧ x.val ≤ N
      · exfalso; exact ht <| Finset.mem_image.mpr ⟨((x + t).val : ℤ) - (x.val : ℤ),
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
            push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_sub_cancel_left]⟩
      · simp [ind, h2]
    · simp [ind, h1]
  have hsum_ind : ∑ x : ZMod (8 * N), ind x = (N : ℝ) := sum_ind_eq_natCast hNM
  have hsum_c : ∑ t ∈ S, c t = (N : ℝ) ^ 2 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun t _ ht ↦ hsupp t ht]
    dsimp [c]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
    have hshift (x : ZMod (8 * N)) : (∑ t : ZMod (8 * N), ind (x + t)) = (N : ℝ) := by
      rw [Fintype.sum_equiv (Equiv.addLeft x) (fun t ↦ ind (x + t)) ind (fun _ ↦ rfl), hsum_ind]
    simp_rw [hshift, ← Finset.mul_sum, hsum_ind, sq]
  have hcs : ((N : ℝ) ^ 2) ^ 2 ≤ (2 * (N : ℝ)) * ∑ t : ZMod (8 * N), c t ^ 2 :=
    (show ((N : ℝ) ^ 2) ^ 2 ≤ (S.card : ℝ) * ∑ t ∈ S, c t ^ 2 by
        simpa [hsum_c] using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) c).trans
      (mul_le_mul hS_card (Finset.sum_le_univ_sum_of_nonneg fun t ↦ sq_nonneg (c t))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  rw [show ((8 * N : ℕ) : ℝ) ^ 3 = 512 * (N : ℝ) ^ 3 by push_cast; ring,
    div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1024) (by positivity)]
  nlinarith

private lemma star_zmodAddEquiv_natCast {M : ℕ} [NeZero M] (a : ZMod M) (n : ℕ) :
    starRingEnd ℂ ((AddChar.zmodAddEquiv a : AddChar (ZMod M) ℂ) (n : ZMod M)) =
      Complex.exp (-2 * Real.pi * Complex.I * ((a.val : ℝ) * (n : ℝ) / (M : ℝ))) := by
  change starRingEnd ℂ (ZMod.stdAddChar (a * (n : ZMod M))) = _
  rw [show a * (n : ZMod M) = (((a.val * n : ℕ) : ℤ) : ZMod M) by
    push_cast; rw [ZMod.natCast_zmod_val], ZMod.stdAddChar_coe, ← Complex.exp_conj]
  congr 1; simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]; push_cast; ring

/-- **standard Lean axioms $U^2[N]$ Fourier inverse theorem**: any $1$-bounded $f : \mathbb{N}
\to \mathbb{C}$
with $\|f\|_{U^2[N]} \ge \delta > 0$ correlates by at least $\delta^2 / 2$ with a cyclic linear
phase $n \mapsto e^{-2\pi i r n / (8N)}$ for some $r < 8N$. -/
theorem u2_interval_fourier_inverse {N : ℕ} (hN : 1 ≤ N) {f : ℕ → ℂ}
    (hf : ∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hnorm : δ ≤ intervalGowersNorm 2 N f) :
    ∃ r : ℕ, r < 8 * N ∧
      δ ^ 2 / 2 ≤ ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        f n * Complex.exp (-2 * Real.pi * Complex.I * ((r : ℝ) * (n : ℝ) / (8 * N : ℝ)))‖ := by
  have : NeZero (8 * N) := ⟨by positivity⟩
  have hNN' : N < 8 * N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let F : ZMod (8 * N) → ℂ := intervalExt N (8 * N) f
  let ones : ZMod (8 * N) → ℂ := intervalExt N (8 * N) (fun _ ↦ 1)
  have h1_pos : 0 < gowersNorm 2 ones := gowersNorm_intervalExt_one_pos (by decide) hN hNN'
  rw [intervalGowersNorm_of_pos (by decide : 1 ≤ 2) hN] at hnorm
  have hF_ge : δ * gowersNorm 2 ones ≤ gowersNorm 2 F :=
    (le_div_iff₀ h1_pos).mp (by simpa [F, ones] using hnorm)
  have hF4_ge : δ ^ 4 / 1024 ≤ (gowersNorm 2 F) ^ 4 := by
    calc δ ^ 4 / 1024 = δ ^ 4 * (1 / 1024) := by ring
      _ ≤ δ ^ 4 * (gowersNorm 2 ones) ^ 4 :=
          mul_le_mul_of_nonneg_left (gowersNorm_two_intervalExt_one_pow_four_ge hN) (by positivity)
      _ = (δ * gowersNorm 2 ones) ^ 4 := by ring
      _ ≤ (gowersNorm 2 F) ^ 4 := pow_le_pow_left₀ (by positivity) hF_ge 4
  obtain ⟨χ, _, hsup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun ψ : AddChar (ZMod (8 * N)) ℂ ↦ ‖AddChar.charFourierCoeff F ψ‖ ^ 2)
  have hL2 : (𝔼 x : ZMod (8 * N), ‖F x‖ ^ 2) ≤ (1 : ℝ) / 8 := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card]
    have hsum_le : (∑ x : ZMod (8 * N), ‖F x‖ ^ 2) ≤ (N : ℝ) :=
      (Finset.sum_le_sum fun x _ ↦ by
        change ‖intervalExt N (8 * N) f x‖ ^ 2 ≤ _
        rw [intervalExt_apply_of_neZero]; split_ifs with hx
        · exact pow_le_one₀ (norm_nonneg _) (hf x.val (Finset.mem_Icc.mpr hx))
        · simp).trans_eq (sum_ind_eq_natCast hNN')
    calc (∑ x : ZMod (8 * N), ‖F x‖ ^ 2) / ((8 * N : ℕ) : ℝ)
        ≤ (N : ℝ) / ((8 * N : ℕ) : ℝ) := div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = 1 / 8 := by push_cast; field_simp [hN_pos.ne']
  have hinv := AddChar.gowersNorm_two_pow_four_le_sup_mul_expect F
  rw [hsup] at hinv
  have hχ_sq : δ ^ 4 / 128 ≤ ‖AddChar.charFourierCoeff F χ‖ ^ 2 := by
    linarith [hF4_ge.trans (hinv.trans (mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)))]
  obtain ⟨a, rfl⟩ := (AddChar.zmodAddEquiv (n := 8 * N)).surjective χ
  refine ⟨a.val, a.val_lt, ?_⟩
  have hcoeff : AddChar.charFourierCoeff F (AddChar.zmodAddEquiv a) =
      (8 : ℂ)⁻¹ * (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        f n * Complex.exp (-2 * Real.pi * Complex.I *
          ((a.val : ℝ) * (n : ℝ) / (8 * N : ℝ)))) := by
    rw [AddChar.charFourierCoeff_apply, Fintype.expect_eq_sum_div_card, ZMod.card]
    have hfun : (fun x : ZMod (8 * N) ↦ F x * starRingEnd ℂ ((AddChar.zmodAddEquiv a) x)) =
        intervalExt N (8 * N)
          (fun n ↦ f n * starRingEnd ℂ ((AddChar.zmodAddEquiv a) (n : ZMod (8 * N)))) := by
      ext x; dsimp [F]; split_ifs with hx
      · rw [ZMod.natCast_zmod_val]
      · simp
    rw [hfun, sum_intervalExt_eq_sum_Icc hNN', div_eq_inv_mul, ← mul_assoc]
    congr 1
    · push_cast; rw [mul_inv, mul_comm]
    · exact Finset.sum_congr rfl fun n _ ↦ by rw [star_zmodAddEquiv_natCast]; push_cast; rfl
  rw [hcoeff, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow, inv_pow] at hχ_sq
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (by nlinarith)

/-- **standard Lean axioms $U^2[N]$ nilsequence inverse theorem**: exact step-$1$ case of the
Green–Tao–Ziegler inverse theorem, witnessed by the $1$-step circle nilmanifold
$\mathrm{Multiplicative}\,\mathbb{R} / \mathbb{Z}$ and `QuotientGroup.circleExpObs`. -/
theorem u2_interval_nilsequence_inverse {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (c : ℝ)
      (G : Fin K → Type)
      (_ : ∀ m, Group (G m))
      (_ : ∀ m, MetricSpace (G m))
      (_ : ∀ m, IsTopologicalGroup (G m))
      (_ : ∀ m, ConnectedSpace (G m))
      (Γ : ∀ m, Subgroup (G m))
      (_ : ∀ m, (Γ m).IsNilmanifoldLattice 1)
      (F : ∀ m, ℕ → Subgroup (G m)),
      0 < c ∧
      (∀ m (x y z : G m), dist (x * z) (y * z) = dist x y) ∧
      (∀ m, Group.IsFiltration (F m) ∧ Group.HasFiltrationDegree (F m) 1) ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (f : ℕ → ℂ),
        (∀ n ∈ Finset.Icc 1 N, ‖f n‖ ≤ 1) →
        δ ≤ intervalGowersNorm 2 N f →
        ∃ (m : Fin K) (g : ℤ → G m) (Φ : G m ⧸ Γ m → ℂ),
          Group.IsPolySeq (F m) g ∧
          (∀ x, ‖Φ x‖ ≤ 1) ∧
          (∀ x y, dist (Φ x) (Φ y) ≤ QuotientGroup.cosetDist (Γ m) x y) ∧
          c ≤ ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
            f n * starRingEnd ℂ (Φ (QuotientGroup.mk (s := Γ m) (g n)))‖ := by
  refine ⟨1, δ ^ 2 / (2 * (1 + 2 * Real.pi)), fun _ ↦ Multiplicative ℝ, fun _ ↦ inferInstance,
    fun _ ↦ QuotientGroup.realMulMetricSpace,
    fun _ ↦ QuotientGroup.isTopologicalGroup_realMulMetricSpace,
    fun _ ↦ QuotientGroup.connectedSpace_realMulMetricSpace,
    fun _ ↦ QuotientGroup.circleIntSubgroup,
    fun _ ↦ QuotientGroup.isNilmanifoldLattice_circleIntSubgroup,
    fun _ ↦ Group.lowerCentralFiltration (Multiplicative ℝ),
    div_pos (sq_pos_of_pos hδ) (by linarith [Real.pi_pos]),
    fun _ x y z ↦ QuotientGroup.realMulMetricSpace_dist_rightInv x y z,
    fun _ ↦ ⟨Group.isFiltration_lowerCentralFiltration _,
      QuotientGroup.hasFiltrationDegree_lowerCentralFiltration_realMul⟩,
    fun N hN f hf hnorm ↦ ?_⟩
  obtain ⟨r, _, hcorr⟩ := u2_interval_fourier_inverse hN hf hδ hnorm
  let g : ℤ → Multiplicative ℝ := fun n ↦ Multiplicative.ofAdd ((r : ℝ) / (8 * N : ℝ)) ^ n * 1
  refine ⟨0, g, QuotientGroup.circleExpObs,
    Group.isPolySeq_zpow_mul (Group.isFiltration_lowerCentralFiltration _) _ _,
    QuotientGroup.norm_circleExpObs_le_one, QuotientGroup.dist_circleExpObs_le_cosetDist, ?_⟩
  have hterm (n : ℕ) : f n * starRingEnd ℂ (QuotientGroup.circleExpObs
      (QuotientGroup.mk (s := QuotientGroup.circleIntSubgroup) (g (n : ℤ)))) =
      (1 + 2 * Real.pi : ℂ)⁻¹ *
        (f n * Complex.exp (-2 * Real.pi * Complex.I * ((r : ℝ) * (n : ℝ) / (8 * N : ℝ)))) := by
    rw [QuotientGroup.circleExpObs_mk, map_mul, map_inv₀,
      show starRingEnd ℂ (1 + 2 * Real.pi : ℂ) = (1 + 2 * Real.pi : ℂ) by
        rw [show (1 + 2 * Real.pi : ℂ) = ((1 + 2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.conj_ofReal],
      show Multiplicative.toAdd (g (n : ℤ)) = (r : ℝ) * (n : ℝ) / (8 * N : ℝ) by simp [g]; ring,
      conj_exp_two_pi_I_mul]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_left_comm, norm_mul, norm_inv, QuotientGroup.norm_one_add_two_pi]
  exact (show δ ^ 2 / (2 * (1 + 2 * Real.pi)) = (1 + 2 * Real.pi)⁻¹ * (δ ^ 2 / 2) by
    rw [div_eq_mul_inv, mul_inv]; ring) ▸ mul_le_mul_of_nonneg_left hcorr (by positivity)
end U2IntervalInverse

end AddCommGroup
