module

public import PaperLib.Dynamics.LyapunovSpectrum.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Upper Lyapunov Exponents, Normal Fundamental Systems, and Lyapunov Spectrum

Theory of upper Lyapunov characteristic exponents, sublevel solution filtrations, normal and
incompressible fundamental systems of solutions (Gaishun's equivalence and existence theorems), and
the well-defined Lyapunov spectrum of discrete-time linear systems $x(n + 1) = A(n)\,x(n)$ on
$\mathbb{R}^s$.

## Main declarations

- `Dynamics.lyapExp`, `Dynamics.lyapExp_def`, `Dynamics.bddAbove_expAvg_of_isLinearDiscreteSol`,
  `Dynamics.bddBelow_expAvg_of_isLinearDiscreteSol`, `Dynamics.lyapExp_le_log_lyapBound`,
  `Dynamics.neg_log_lyapBound_le_lyapExp`, `Dynamics.lyapExp_smul_eq`,
  `Dynamics.lyapExp_add_le`, `Dynamics.lyapExp_add_eq_max_of_ne`,
  `Dynamics.linearIndependent_of_strictMono_lyapExp`: upper Lyapunov exponents, finite growth
  bounds, non-cancellation identity, and linear independence of solutions with strictly
  increasing exponents.
- `Dynamics.lyapSubspace`, `Dynamics.lyapSubspace_def`, `Dynamics.mem_lyapSubspace_iff`:
  sublevel solution filtration at time `1`.
- `Dynamics.IsNormalFSS`, `Dynamics.isNormalFSS_def`, `Dynamics.isNormalFSS_iff_forall_level`,
  `Dynamics.exists_isNormalFSS`, `Dynamics.IsIncompressibleFSS`, `Dynamics.isIncompressibleFSS_def`,
  `Dynamics.isNormalFSS_iff_isIncompressibleFSS`, `Dynamics.isNormalFSS_of_pairwise_ne`:
  Gaishun's equivalence between normality and incompressibility, existence of normal FSS, and
  normality of systems with pairwise distinct exponents.
- `Dynamics.lyapSpectrum`, `Dynamics.lyapSpectrum_eq_sort_of_isNormalFSS`,
  `Dynamics.lyapSpectrum_eq_of_isNormalFSS`: well-definedness and uniqueness of the Lyapunov
  spectrum across all normal fundamental systems of solutions.

## References

* Adam Czornik, Evgenii Makarov, Michal Niezabitowski, Svetlana Popova, Vasilii Zaitsev,
  *Lyapunov spectra behavior for linear discrete-time systems under small perturbations*,
  arXiv:2106.14691 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator

namespace Dynamics

section LyapunovExponents

/-- The upper Lyapunov exponent $\limsup_{n \to \infty} \frac{\log \|x(n)\|}{n}$ of a sequence
`x : ℕ+ → EuclideanSpace ℝ (Fin s)`. -/
noncomputable def lyapExp {s : ℕ} (x : ℕ+ → EuclideanSpace ℝ (Fin s)) : ℝ :=
  Filter.limsup (fun n : ℕ+ ↦ Real.log ‖x n‖ / (n : ℝ)) Filter.atTop

/-- Definitional unfolding of `Dynamics.lyapExp`. -/
lemma lyapExp_def {s : ℕ} (x : ℕ+ → EuclideanSpace ℝ (Fin s)) :
    lyapExp x = Filter.limsup (fun n : ℕ+ ↦ Real.log ‖x n‖ / (n : ℝ)) Filter.atTop := rfl

private lemma tendsto_const_div_pnatCast_zero (c : ℝ) :
    Tendsto (fun n : ℕ+ ↦ c / (n : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop <| tendsto_atTop_atTop.mpr fun r ↦
    let ⟨k, hk⟩ := exists_nat_gt r
    ⟨⟨k + 1, Nat.succ_pos k⟩, fun _ hn ↦
      (hk.trans (by exact_mod_cast Nat.lt_succ_self k)).le.trans (Nat.cast_le.mpr hn)⟩

private lemma norm_toEuclideanLin_le {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ)
    (v : EuclideanSpace ℝ (Fin s)) :
    ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin s) (n := Fin s)).trans
    LinearMap.toContinuousLinearMap A).le_opNorm v

private lemma apply_ne_zero_of_isLinearDiscreteSol {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : ∀ k : ℕ+, IsUnit (A k))
    {x : ℕ+ → EuclideanSpace ℝ (Fin s)} (hx : IsLinearDiscreteSol A x)
    (hx0 : x ≠ 0) (n : ℕ+) :
    x n ≠ 0 := fun hxn ↦ hx0 <| by
  ext m i; simp [(isLinearDiscreteSol_iff_eq_transitionMatrix hA x).mp hx m n, hxn]

private lemma expAvg_bounds_of_isLinearDiscreteSol {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    {x : ℕ+ → EuclideanSpace ℝ (Fin s)} (hx : IsLinearDiscreteSol A x)
    (hx0 : x ≠ 0) (n : ℕ+) :
    -Real.log (lyapBound A) + Real.log ‖x 1‖ / (n : ℝ) ≤ Real.log ‖x n‖ / (n : ℝ) ∧
      Real.log ‖x n‖ / (n : ℝ) ≤ Real.log (lyapBound A) + Real.log ‖x 1‖ / (n : ℝ) := by
  have hb1 : 1 ≤ lyapBound A := one_le_lyapBound hA
  have hb_pos : 0 < lyapBound A := zero_lt_one.trans_le hb1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have habs_n1 : Int.natAbs ((n : ℤ) - (1 : ℤ)) ≤ (n : ℕ) := by
    change Int.natAbs ((n : ℤ) - (1 : ℕ)) ≤ (n : ℕ)
    rw [← Int.ofNat_sub n.pos, Int.natAbs_natCast]; exact Nat.sub_le _ _
  have habs_1n : Int.natAbs ((1 : ℤ) - (n : ℤ)) ≤ (n : ℕ) := by
    rw [← Int.neg_sub (n : ℤ) 1, Int.natAbs_neg]; exact habs_n1
  have hlog_step : ∀ a b : ℕ+, Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ (n : ℕ) →
      Real.log ‖x a‖ ≤ (n : ℝ) * Real.log (lyapBound A) + Real.log ‖x b‖ := by
    intro a b hab
    have ha_pos : 0 < ‖x a‖ :=
      norm_pos_iff.mpr (apply_ne_zero_of_isLinearDiscreteSol hA.1 hx hx0 a)
    have hb_pos' : 0 < ‖x b‖ :=
      norm_pos_iff.mpr (apply_ne_zero_of_isLinearDiscreteSol hA.1 hx hx0 b)
    have htr : ‖transitionMatrix A a b‖ ≤ (lyapBound A) ^ (n : ℕ) :=
      (norm_transitionMatrix_le hA a b).trans (pow_le_pow_right₀ hb1 hab)
    have hnorm : ‖x a‖ ≤ (lyapBound A) ^ (n : ℕ) * ‖x b‖ := by
      rw [(isLinearDiscreteSol_iff_eq_transitionMatrix hA.1 x).mp hx a b]
      exact (norm_toEuclideanLin_le _ _).trans (mul_le_mul_of_nonneg_right htr (norm_nonneg _))
    exact (Real.log_le_log ha_pos hnorm).trans_eq
      (by rw [Real.log_mul (pow_pos hb_pos (n : ℕ)).ne' hb_pos'.ne', Real.log_pow])
  have hlog_upper := hlog_step n 1 habs_n1
  have hlog_lower := hlog_step 1 n habs_1n
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hn_pos]; nlinarith [div_mul_cancel₀ (Real.log ‖x 1‖) hn_pos.ne']
  · rw [div_le_iff₀ hn_pos]; nlinarith [div_mul_cancel₀ (Real.log ‖x 1‖) hn_pos.ne']

private lemma abs_div_pnat_le (c : ℝ) (n : ℕ+) : |c / (n : ℝ)| ≤ |c| := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  rw [abs_div, abs_of_pos (zero_lt_one.trans_le hn1)]
  exact div_le_self (abs_nonneg _) hn1

/-- The sequence $\frac{\log \|x(n)\|}{n}$ is bounded above for any solution `x` of a Lyapunov
sequence. -/
theorem bddAbove_expAvg_of_isLinearDiscreteSol {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    {x : ℕ+ → EuclideanSpace ℝ (Fin s)} (hx : IsLinearDiscreteSol A x) :
    BddAbove (Set.range fun n : ℕ+ ↦ Real.log ‖x n‖ / (n : ℝ)) := by
  by_cases hx0 : x = 0
  · exact ⟨0, by rintro _ ⟨n, rfl⟩; simp [hx0]⟩
  · refine ⟨Real.log (lyapBound A) + |Real.log ‖x 1‖|, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hdiv : Real.log ‖x 1‖ / (n : ℝ) ≤ |Real.log ‖x 1‖| :=
      (le_abs_self _).trans (abs_div_pnat_le _ n)
    exact (expAvg_bounds_of_isLinearDiscreteSol hA hx hx0 n).2.trans (by gcongr)

/-- The sequence $\frac{\log \|x(n)\|}{n}$ is bounded below for any nonzero solution `x` of a
Lyapunov sequence. -/
theorem bddBelow_expAvg_of_isLinearDiscreteSol {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    {x : ℕ+ → EuclideanSpace ℝ (Fin s)} (hx : IsLinearDiscreteSol A x) (hx0 : x ≠ 0) :
    BddBelow (Set.range fun n : ℕ+ ↦ Real.log ‖x n‖ / (n : ℝ)) := by
  refine ⟨-Real.log (lyapBound A) - |Real.log ‖x 1‖|, ?_⟩
  rintro _ ⟨n, rfl⟩
  linarith [(expAvg_bounds_of_isLinearDiscreteSol hA hx hx0 n).1,
    (abs_le.mp (abs_div_pnat_le (Real.log ‖x 1‖) n)).1]

private lemma isBoundedUnder_of_bddAbove {α : Type*} (f : Filter α) {u : α → ℝ}
    (h : BddAbove (Set.range u)) : f.IsBoundedUnder (· ≤ ·) u :=
  let ⟨M, hM⟩ := h
  ⟨M, Filter.eventually_map.mpr (Eventually.of_forall fun x ↦ hM ⟨x, rfl⟩)⟩

private lemma isCoboundedUnder_of_bddBelow {α : Type*} (f : Filter α) [NeBot f] {u : α → ℝ}
    (h : BddBelow (Set.range u)) : f.IsCoboundedUnder (· ≤ ·) u :=
  let ⟨m, hm⟩ := h
  ⟨m, fun _ hb ↦
    let ⟨x, hx⟩ := (Filter.eventually_map.mp hb).exists
    (hm ⟨x, rfl⟩).trans hx⟩

/-- Upper bound $\chi(x) \le \log(\mathrm{lyapBound}\ A)$ for nonzero solutions of a Lyapunov
sequence. -/
theorem lyapExp_le_log_lyapBound {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {x : ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hx : IsLinearDiscreteSol A x) (hx0 : x ≠ 0) :
    lyapExp x ≤ Real.log (lyapBound A) := by
  have htend : Tendsto (fun n : ℕ+ ↦ Real.log (lyapBound A) + Real.log ‖x 1‖ / (n : ℝ))
      atTop (nhds (Real.log (lyapBound A))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_pnatCast_zero (Real.log ‖x 1‖))
  exact (Filter.limsup_le_limsup
    (Eventually.of_forall fun n ↦ (expAvg_bounds_of_isLinearDiscreteSol hA hx hx0 n).2)
    (isCoboundedUnder_of_bddBelow atTop (bddBelow_expAvg_of_isLinearDiscreteSol hA hx hx0))
    htend.isBoundedUnder_le).trans_eq htend.limsup_eq

/-- Lower bound $-\log(\mathrm{lyapBound}\ A) \le \chi(x)$ for nonzero solutions of a Lyapunov
sequence. -/
theorem neg_log_lyapBound_le_lyapExp {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {x : ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hx : IsLinearDiscreteSol A x) (hx0 : x ≠ 0) :
    -Real.log (lyapBound A) ≤ lyapExp x := by
  have htend : Tendsto (fun n : ℕ+ ↦ -Real.log (lyapBound A) + Real.log ‖x 1‖ / (n : ℝ))
      atTop (nhds (-Real.log (lyapBound A))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_pnatCast_zero (Real.log ‖x 1‖))
  exact htend.limsup_eq.symm.trans_le (Filter.limsup_le_limsup
    (Eventually.of_forall fun n ↦ (expAvg_bounds_of_isLinearDiscreteSol hA hx hx0 n).1)
    htend.isCoboundedUnder_le
    (isBoundedUnder_of_bddAbove atTop (bddAbove_expAvg_of_isLinearDiscreteSol hA hx)))

private lemma limsup_le_of_tendsto_abs_sub {α : Type*} {f : Filter α}
    {u v : α → ℝ} (h : ∀ ε > 0, ∀ᶠ n in f, |v n - u n| ≤ ε) :
    Filter.limsup v f ≤ Filter.limsup u f := by
  have hshift : ∀ {p q : α → ℝ} {a ε : ℝ}, (∀ᶠ n in f, |q n - p n| ≤ ε) →
      (∀ᶠ n in f, p n ≤ a) → ∀ᶠ n in f, q n ≤ a + ε := fun hqp hp ↦ by
    filter_upwards [hp, hqp] with n h1 h2; linarith [(abs_le.mp h2).2]
  have hsub' : ∀ ε > 0, ∀ᶠ n in f, |u n - v n| ≤ ε := fun ε hε ↦ by
    filter_upwards [h ε hε] with n hn; rwa [abs_sub_comm]
  rw [Filter.limsup_eq, Filter.limsup_eq]
  set Su : Set ℝ := { a : ℝ | ∀ᶠ n in f, u n ≤ a }
  set Sv : Set ℝ := { a : ℝ | ∀ᶠ n in f, v n ≤ a }
  have hne : Su.Nonempty ↔ Sv.Nonempty :=
    ⟨fun ⟨a, ha⟩ ↦ ⟨a + 1, hshift (h 1 zero_lt_one) ha⟩,
     fun ⟨a, ha⟩ ↦ ⟨a + 1, hshift (hsub' 1 zero_lt_one) ha⟩⟩
  have hbdd : BddBelow Su ↔ BddBelow Sv :=
    ⟨fun ⟨b, hb⟩ ↦ ⟨b - 1, fun a ha ↦ by linarith [hb (hshift (hsub' 1 zero_lt_one) ha)]⟩,
     fun ⟨b, hb⟩ ↦ ⟨b - 1, fun a ha ↦ by linarith [hb (hshift (h 1 zero_lt_one) ha)]⟩⟩
  by_cases hcond : Su.Nonempty ∧ BddBelow Su
  · exact le_csInf hcond.1 fun a ha ↦ le_of_forall_pos_le_add fun ε hε ↦
      csInf_le (hbdd.mp hcond.2) (hshift (h ε hε) ha)
  · have hnotv : ¬ (Sv.Nonempty ∧ BddBelow Sv) := fun hv ↦ hcond ⟨hne.mpr hv.1, hbdd.mpr hv.2⟩
    have hsInf_eq : ∀ {S : Set ℝ}, ¬ (S.Nonempty ∧ BddBelow S) → sInf S = 0 := fun {S} hS ↦
      (not_and_or.mp hS).elim
        (fun h1 ↦ by rw [Set.not_nonempty_iff_eq_empty.mp h1, Real.sInf_empty])
        Real.sInf_of_not_bddBelow
    rw [hsInf_eq hcond, hsInf_eq hnotv]

private lemma limsup_eq_of_tendsto_abs_sub {α : Type*} {f : Filter α}
    {u v : α → ℝ} (h : ∀ ε > 0, ∀ᶠ n in f, |v n - u n| ≤ ε) :
    Filter.limsup v f = Filter.limsup u f :=
  le_antisymm (limsup_le_of_tendsto_abs_sub h)
    (limsup_le_of_tendsto_abs_sub fun ε hε ↦ by
      filter_upwards [h ε hε] with n hn; rwa [abs_sub_comm])

/-- Scaling a sequence by a nonzero real constant leaves its upper Lyapunov exponent unchanged. -/
@[simp]
theorem lyapExp_smul_eq {s : ℕ} {c : ℝ} (hc : c ≠ 0) (x : ℕ+ → EuclideanSpace ℝ (Fin s)) :
    lyapExp (c • x) = lyapExp x := by
  refine limsup_eq_of_tendsto_abs_sub fun ε hε ↦ ?_
  have htend := tendsto_const_div_pnatCast_zero (|(Real.log |c|)|)
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with n hn
  by_cases hxn : x n = 0
  · simp [hxn, hε.le]
  · have hnorm : ‖(c • x) n‖ = |c| * ‖x n‖ := by rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    have hdiff : Real.log ‖(c • x) n‖ / (n : ℝ) - Real.log ‖x n‖ / (n : ℝ) =
        Real.log |c| / (n : ℝ) := by
      rw [hnorm, Real.log_mul (abs_ne_zero.mpr hc) (norm_ne_zero_iff.mpr hxn)]; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    rw [hdiff, abs_div, abs_of_pos hn_pos]
    exact hn.le

/-- Subadditivity of upper Lyapunov exponents for sums of solutions:
$\chi(x + y) \le \max(\chi(x), \chi(y))$. -/
theorem lyapExp_add_le {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {x y : ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hx : IsLinearDiscreteSol A x) (hy : IsLinearDiscreteSol A y) (hxy : x + y ≠ 0) :
    lyapExp (x + y) ≤ max (lyapExp x) (lyapExp y) := by
  by_cases hx0 : x = 0; · simp [hx0]
  by_cases hy0 : y = 0; · simp [hy0]
  have hxy_sol : IsLinearDiscreteSol A (x + y) := isLinearDiscreteSol_add hx hy
  have hle : ∀ n : ℕ+, Real.log ‖(x + y) n‖ / (n : ℝ) ≤
      Real.log 2 / (n : ℝ) +
        max (Real.log ‖x n‖ / (n : ℝ)) (Real.log ‖y n‖ / (n : ℝ)) := by
    intro n
    have hxn_pos : 0 < ‖x n‖ :=
      norm_pos_iff.mpr (apply_ne_zero_of_isLinearDiscreteSol hA.1 hx hx0 n)
    have hyn_pos : 0 < ‖y n‖ :=
      norm_pos_iff.mpr (apply_ne_zero_of_isLinearDiscreteSol hA.1 hy hy0 n)
    have hxyn_pos : 0 < ‖(x + y) n‖ :=
      norm_pos_iff.mpr (apply_ne_zero_of_isLinearDiscreteSol hA.1 hxy_sol hxy n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hnorm : ‖(x + y) n‖ ≤ 2 * max ‖x n‖ ‖y n‖ :=
      (norm_add_le _ _).trans
        ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)
    have hlog_max : Real.log (max ‖x n‖ ‖y n‖) = max (Real.log ‖x n‖) (Real.log ‖y n‖) := by
      rcases le_total ‖x n‖ ‖y n‖ with hle_n | hle_n
      · rw [max_eq_right hle_n, max_eq_right (Real.log_le_log hxn_pos hle_n)]
      · rw [max_eq_left hle_n, max_eq_left (Real.log_le_log hyn_pos hle_n)]
    have hlog : Real.log ‖(x + y) n‖ ≤ Real.log 2 + max (Real.log ‖x n‖) (Real.log ‖y n‖) :=
      (Real.log_le_log hxyn_pos hnorm).trans_eq
        (by rw [Real.log_mul (by norm_num) (lt_max_of_lt_left hxn_pos).ne', hlog_max])
    calc Real.log ‖(x + y) n‖ / (n : ℝ)
        ≤ (Real.log 2 + max (Real.log ‖x n‖) (Real.log ‖y n‖)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hlog hn_pos.le
      _ = Real.log 2 / (n : ℝ) +
          max (Real.log ‖x n‖ / (n : ℝ)) (Real.log ‖y n‖ / (n : ℝ)) := by
          rw [add_div, div_eq_mul_inv (max _ _),
            max_mul_of_nonneg _ _ (inv_nonneg.mpr hn_pos.le), ← div_eq_mul_inv, ← div_eq_mul_inv]
  set u : ℕ+ → ℝ := fun n ↦ Real.log ‖x n‖ / (n : ℝ)
  set v : ℕ+ → ℝ := fun n ↦ Real.log ‖y n‖ / (n : ℝ)
  have hu_bdd := isBoundedUnder_of_bddAbove atTop (bddAbove_expAvg_of_isLinearDiscreteSol hA hx)
  have hv_bdd := isBoundedUnder_of_bddAbove atTop (bddAbove_expAvg_of_isLinearDiscreteSol hA hy)
  have hu_cobdd :=
    isCoboundedUnder_of_bddBelow atTop (bddBelow_expAvg_of_isLinearDiscreteSol hA hx hx0)
  have hv_cobdd :=
    isCoboundedUnder_of_bddBelow atTop (bddBelow_expAvg_of_isLinearDiscreteSol hA hy hy0)
  have hmax_bdd : atTop.IsBoundedUnder (· ≤ ·)
      (fun n : ℕ+ ↦ Real.log 2 / (n : ℝ) + max (u n) (v n)) := by
    obtain ⟨M, hM⟩ := (hu_bdd.sup hv_bdd).eventually_le
    refine ⟨Real.log 2 + M, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hM] with n hn
    exact add_le_add (div_le_self (Real.log_nonneg (by norm_num)) (Nat.one_le_cast.mpr n.pos)) hn
  have hxy_cobdd :=
    isCoboundedUnder_of_bddBelow atTop (bddBelow_expAvg_of_isLinearDiscreteSol hA hxy_sol hxy)
  have hshift : Filter.limsup (fun n : ℕ+ ↦ Real.log 2 / (n : ℝ) + max (u n) (v n)) atTop =
      Filter.limsup (fun n : ℕ+ ↦ max (u n) (v n)) atTop := by
    refine limsup_eq_of_tendsto_abs_sub fun ε hε ↦ ?_
    filter_upwards [(tendsto_const_div_pnatCast_zero (Real.log 2)).eventually
      (gt_mem_nhds hε)] with n hn
    have hnonneg : 0 ≤ Real.log 2 / (n : ℝ) :=
      div_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
    simpa [abs_of_nonneg hnonneg] using hn.le
  calc lyapExp (x + y)
      ≤ Filter.limsup (fun n : ℕ+ ↦ Real.log 2 / (n : ℝ) + max (u n) (v n)) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hle) hxy_cobdd hmax_bdd
    _ = Filter.limsup (fun n : ℕ+ ↦ max (u n) (v n)) atTop := hshift
    _ = max (lyapExp x) (lyapExp y) := limsup_max hu_cobdd hv_cobdd hu_bdd hv_bdd

private lemma neg_smul_eq_of_add_eq_zero {s : ℕ}
    {x y : ℕ+ → EuclideanSpace ℝ (Fin s)} (h : x + y = 0) :
    y = (-1 : ℝ) • x := by
  ext n i
  have hni := PiLp.ext_iff.mp (congrFun h n) i
  simp only [Pi.add_apply, PiLp.add_apply, Pi.zero_apply, PiLp.zero_apply] at hni
  simp [eq_neg_of_add_eq_zero_right hni]

/-- Strict inequality of upper Lyapunov exponents yields exact equality $\chi(x + y) =
\max(\chi(x), \chi(y))$. -/
theorem lyapExp_add_eq_max_of_ne {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {x y : ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hx : IsLinearDiscreteSol A x) (hy : IsLinearDiscreteSol A y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hne : lyapExp x ≠ lyapExp y) :
    lyapExp (x + y) = max (lyapExp x) (lyapExp y) := by
  have hxy0 : x + y ≠ 0 := fun hsum ↦
    hne (by rw [neg_smul_eq_of_add_eq_zero hsum, lyapExp_smul_eq (by norm_num : (-1 : ℝ) ≠ 0)])
  wlog hlt : lyapExp y < lyapExp x generalizing x y
  · rw [add_comm, max_comm]
    exact this hy hx hy0 hx0 hne.symm (by rwa [add_comm]) (lt_of_le_of_ne (not_lt.mp hlt) hne)
  refine le_antisymm (lyapExp_add_le hA hx hy hxy0) ?_
  rw [max_eq_left hlt.le]
  have hx_eq : x = (x + y) + (-1 : ℝ) • y := by ext n i; simp
  have hsub := lyapExp_add_le hA (isLinearDiscreteSol_add hx hy)
    (isLinearDiscreteSol_smul (-1) hy) (by simpa [← hx_eq] using hx0)
  rw [← hx_eq, lyapExp_smul_eq (by norm_num : (-1 : ℝ) ≠ 0)] at hsub
  exact (le_max_iff.mp hsub).resolve_right (not_le.mpr hlt)

private lemma lyapExp_sum_eq_sup'_of_injOn {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (c : ι → ℝ) (v : ι → ℕ+ → EuclideanSpace ℝ (Fin s))
    (hsol : ∀ i ∈ J, IsLinearDiscreteSol A (v i))
    (hv0 : ∀ i ∈ J, v i ≠ 0) (hc : ∀ i ∈ J, c i ≠ 0)
    (hinj : Set.InjOn (fun i ↦ lyapExp (v i)) J) :
    (∑ i ∈ J, c i • v i ≠ 0) ∧
      lyapExp (∑ i ∈ J, c i • v i) = J.sup' hJ (fun i ↦ lyapExp (v i)) := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a =>
    have ha0 : c a • v a ≠ 0 := smul_ne_zero (hc a (mem_singleton_self a))
      (hv0 a (mem_singleton_self a))
    exact ⟨by simpa using ha0, by simp [lyapExp_smul_eq (hc a (mem_singleton_self a))]⟩
  | cons a J' haJ' hJ' ih =>
    have hsub : ∀ i ∈ J', i ∈ cons a J' haJ' := fun i hi ↦ mem_cons_of_mem hi
    obtain ⟨hS0, hSexp⟩ := ih (fun i hi ↦ hsol i (hsub i hi)) (fun i hi ↦ hv0 i (hsub i hi))
      (fun i hi ↦ hc i (hsub i hi)) (hinj.mono (by simp [Set.subset_insert]))
    set S := ∑ i ∈ J', c i • v i
    have ha_mem : a ∈ cons a J' haJ' := mem_cons_self a J'
    have ha0 : c a • v a ≠ 0 := smul_ne_zero (hc a ha_mem) (hv0 a ha_mem)
    obtain ⟨b, hbJ', hb_sup⟩ := Finset.exists_mem_eq_sup' hJ' (fun i ↦ lyapExp (v i))
    have hne_exp : lyapExp (c a • v a) ≠ lyapExp S := by
      rw [lyapExp_smul_eq (hc a ha_mem), hSexp, hb_sup]
      exact hinj.ne ha_mem (hsub b hbJ') (fun h ↦ haJ' (h ▸ hbJ'))
    have hsum0 : c a • v a + S ≠ 0 := fun hzero ↦
      hne_exp (by
        rw [neg_smul_eq_of_add_eq_zero hzero, lyapExp_smul_eq (by norm_num : (-1 : ℝ) ≠ 0)])
    have hsum_exp := lyapExp_add_eq_max_of_ne hA
      (isLinearDiscreteSol_smul (c a) (hsol a ha_mem))
      (isLinearDiscreteSol_sum J' fun i hi ↦ isLinearDiscreteSol_smul (c i) (hsol i (hsub i hi)))
      ha0 hS0 hne_exp
    rw [Finset.sum_cons]
    refine ⟨hsum0, ?_⟩
    rw [hsum_exp, lyapExp_smul_eq (hc a ha_mem), hSexp, Finset.sup'_cons hJ']

private lemma sum_filter_ne_zero {s : ℕ} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (c : Fin s → ℝ) (f : Fin s → M) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ c i ≠ 0), c i • f i = ∑ i, c i • f i :=
  Finset.sum_subset (Finset.filter_subset _ _) fun i hi1 hi2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi2
    simp [hi2]

/-- Solutions of a Lyapunov sequence with strictly increasing upper Lyapunov exponents are
linearly independent over `ℝ`. -/
theorem linearIndependent_of_strictMono_lyapExp {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    {k : ℕ} {v : Fin k → ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hsol : ∀ i, IsLinearDiscreteSol A (v i)) (hv0 : ∀ i, v i ≠ 0)
    (hmono : StrictMono (fun i ↦ lyapExp (v i))) :
    LinearIndependent ℝ v := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  by_contra hne
  push Not at hne
  set J : Finset (Fin k) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hJ : J.Nonempty := ⟨hne.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.choose_spec⟩⟩
  have hnonzero := (lyapExp_sum_eq_sup'_of_injOn hA J hJ c v (fun i hi ↦ hsol i)
    (fun i hi ↦ hv0 i) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun i hi1 j hi2 hij ↦ hmono.injective hij)).1
  exact hnonzero ((sum_filter_ne_zero c v).trans hc)

end LyapunovExponents

section NormalFSSAndSpectrum

/-- The sublevel solution subspace at time `1` for level `α : ℝ`, consisting of `0` together with
all initial vectors `w` whose trajectory has upper Lyapunov exponent `≤ α`. -/
noncomputable def lyapSubspace {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (α : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin s)) :=
  Submodule.span ℝ
    { w : EuclideanSpace ℝ (Fin s) | w = 0 ∨ lyapExp (solOfInit A 1 w) ≤ α }

/-- Definitional unfolding of `Dynamics.lyapSubspace`. -/
lemma lyapSubspace_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) (α : ℝ) :
    lyapSubspace A α =
      Submodule.span ℝ
        { w : EuclideanSpace ℝ (Fin s) | w = 0 ∨ lyapExp (solOfInit A 1 w) ≤ α } := rfl

/-- Membership in `Dynamics.lyapSubspace A α` for a Lyapunov sequence `A`. -/
@[simp]
theorem mem_lyapSubspace_iff {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {α : ℝ} {w : EuclideanSpace ℝ (Fin s)} :
    w ∈ lyapSubspace A α ↔ w = 0 ∨ lyapExp (solOfInit A 1 w) ≤ α := by
  let S : Set (EuclideanSpace ℝ (Fin s)) :=
    { u | u = 0 ∨ lyapExp (solOfInit A 1 u) ≤ α }
  let M : Submodule ℝ (EuclideanSpace ℝ (Fin s)) :=
    { carrier := S
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro u v hu hv
        by_cases hu0 : u = 0
        · simpa [hu0] using hv
        by_cases hv0 : v = 0
        · simpa [hv0] using hu
        by_cases huv0 : u + v = 0
        · exact Or.inl huv0
        have hne_s : NeZero s := ⟨by rintro rfl; exact hu0 (Subsingleton.elim u 0)⟩
        have hsol_uv : solOfInit A 1 u + solOfInit A 1 v ≠ 0 :=
          fun hzero ↦ huv0 (by simpa using congrFun hzero 1)
        refine Or.inr ?_
        rw [solOfInit_add]
        exact (lyapExp_add_le hA (isLinearDiscreteSol_solOfInit hA.1 1 u)
          (isLinearDiscreteSol_solOfInit hA.1 1 v) hsol_uv).trans
          (max_le (hu.resolve_left hu0) (hv.resolve_left hv0))
      smul_mem' := by
        intro c u hu
        by_cases hc : c = 0
        · simp [S, hc]
        rcases hu with rfl | hu'
        · simp [S]
        · exact Or.inr (by rw [solOfInit_smul, lyapExp_smul_eq hc]; exact hu') }
  have hspan : Submodule.span ℝ S = M :=
    le_antisymm (Submodule.span_le.mpr fun u hu ↦ hu) Submodule.subset_span
  change w ∈ Submodule.span ℝ S ↔ w ∈ M
  rw [hspan]

private lemma lyapSubspace_mono {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    {α β : ℝ} (hab : α ≤ β) :
    lyapSubspace A α ≤ lyapSubspace A β :=
  Submodule.span_mono fun _ hw ↦ hw.imp id fun h ↦ h.trans hab

private lemma lyapSubspace_eq_bot_of_lt {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {α : ℝ} (hα : α < -Real.log (lyapBound A)) :
    lyapSubspace A α = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [mem_lyapSubspace_iff hA] at hw
  rcases hw with rfl | hw
  · exact Submodule.zero_mem _
  · by_contra hw0
    have hsol0 : solOfInit A 1 w ≠ 0 := fun h ↦ hw0 (by simpa using congrFun h 1)
    linarith [neg_log_lyapBound_le_lyapExp hA (isLinearDiscreteSol_solOfInit hA.1 1 w) hsol0]

private lemma lyapSubspace_eq_top_of_le {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {α : ℝ} (hα : Real.log (lyapBound A) ≤ α) :
    lyapSubspace A α = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro w
  rw [mem_lyapSubspace_iff hA]
  by_cases hw0 : w = 0
  · exact Or.inl hw0
  · have hsol0 : solOfInit A 1 w ≠ 0 := fun h ↦ hw0 (by simpa using congrFun h 1)
    exact Or.inr
      ((lyapExp_le_log_lyapBound hA (isLinearDiscreteSol_solOfInit hA.1 1 w) hsol0).trans hα)

private lemma exists_pos_lyapSubspace_add_eq {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) (μ : ℝ) :
    ∃ δ > 0, lyapSubspace A (μ + δ) = lyapSubspace A μ := by
  let d : ℕ → ℕ := fun n ↦ Module.finrank ℝ (lyapSubspace A (μ + 1 / (n + 1 : ℝ)))
  have hmono_div : ∀ {a b : ℕ}, a ≤ b →
      lyapSubspace A (μ + 1 / (b + 1 : ℝ)) ≤ lyapSubspace A (μ + 1 / (a + 1 : ℝ)) := by
    intro a b hab
    have ha_pos : (0 : ℝ) < (a + 1 : ℝ) := Nat.cast_add_one_pos a
    have hab' : (a + 1 : ℝ) ≤ (b + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hab 1
    have hdiv := one_div_le_one_div_of_le ha_pos hab'
    exact lyapSubspace_mono A (by gcongr)
  have hd_anti : Antitone d := fun m n hmn ↦ Submodule.finrank_mono (hmono_div hmn)
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty d)
  have hd_const : ∀ n ≥ N, lyapSubspace A (μ + 1 / (n + 1 : ℝ)) =
      lyapSubspace A (μ + 1 / (N + 1 : ℝ)) := by
    intro n hn
    have hle_d : d N ≤ d n := hN ▸ (Nat.sInf_le ⟨n, rfl⟩ : sInf (Set.range d) ≤ d n)
    exact Submodule.eq_of_le_of_finrank_eq (hmono_div hn) (le_antisymm (hd_anti hn) hle_d)
  refine ⟨1 / (N + 1 : ℝ), one_div_pos.mpr (Nat.cast_add_one_pos N),
    le_antisymm (fun w hw ↦ ?_) (lyapSubspace_mono A (le_add_of_nonneg_right (by positivity)))⟩
  rw [mem_lyapSubspace_iff hA]
  by_cases hw0 : w = 0
  · exact Or.inl hw0
  have hw' : lyapExp (solOfInit A 1 w) ≤ μ + 1 / (N + 1 : ℝ) :=
    ((mem_lyapSubspace_iff hA).mp hw).resolve_left hw0
  refine Or.inr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let n := max N k
  have hwn : w ∈ lyapSubspace A (μ + 1 / (n + 1 : ℝ)) := by
    rw [hd_const n (le_max_left N k), mem_lyapSubspace_iff hA]; exact Or.inr hw'
  have hwn' : lyapExp (solOfInit A 1 w) ≤ μ + 1 / (n + 1 : ℝ) :=
    ((mem_lyapSubspace_iff hA).mp hwn).resolve_left hw0
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := Nat.cast_add_one_pos k
  have hnk' : (k + 1 : ℝ) ≤ (n + 1 : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (le_max_right N k) 1
  linarith [one_div_le_one_div_of_le hk_pos hnk']

/-- A fundamental system of solutions `Φ` is normal if for every `α : ℝ`, the number of basis
solutions with upper Lyapunov exponent `≤ α` equals `Module.finrank ℝ (lyapSubspace A α)`. -/
def IsNormalFSS {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) : Prop :=
  ∀ α : ℝ, (Finset.univ.filter fun i ↦ lyapExp (Φ i) ≤ α).card =
    Module.finrank ℝ (lyapSubspace A α)

/-- Definitional unfolding of `Dynamics.IsNormalFSS`. -/
lemma isNormalFSS_def {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) :
    IsNormalFSS A Φ ↔
      ∀ α : ℝ, (Finset.univ.filter fun i ↦ lyapExp (Φ i) ≤ α).card =
        Module.finrank ℝ (lyapSubspace A α) := Iff.rfl

private lemma card_filter_lyapExp_le_finrank {s : ℕ}
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : IsFSS A Φ) (α : ℝ) :
    (Finset.univ.filter fun i ↦ lyapExp (Φ i) ≤ α).card ≤
      Module.finrank ℝ (lyapSubspace A α) := by
  set I : Finset (Fin s) := Finset.univ.filter fun i ↦ lyapExp (Φ i) ≤ α
  have hsub : Submodule.span ℝ (Set.range fun i : I ↦ Φ i.val 1) ≤ lyapSubspace A α := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    dsimp only
    change Φ i 1 ∈ lyapSubspace A α
    rw [mem_lyapSubspace_iff hA, ← eq_solOfInit_of_isLinearDiscreteSol hA.1 (hΦ.1 i) 1]
    exact Or.inr (Finset.mem_filter.mp hi).2
  have hli : LinearIndependent ℝ (fun i : I ↦ Φ i.val 1) :=
    ((isFSS_iff_linearIndependent_at hA.1 hΦ.1 1).mp hΦ).comp Subtype.val Subtype.val_injective
  have hcard : I.card = Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : I ↦ Φ i.val 1)) := by
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  exact hcard ▸ Submodule.finrank_mono hsub

private lemma lyapSubspace_jump_of_ne_bot {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {α : ℝ} (hbot : lyapSubspace A α ≠ ⊥) :
    ∃ lam ≤ α, lyapSubspace A lam = lyapSubspace A α ∧
      ∀ β < lam, lyapSubspace A β < lyapSubspace A lam := by
  let S : Set ℝ := { γ : ℝ | γ ≤ α ∧ lyapSubspace A γ = lyapSubspace A α }
  have hS_ne : S.Nonempty := ⟨α, le_rfl, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-Real.log (lyapBound A) - 1, fun γ hγ ↦ ?_⟩
    by_contra! hlt
    exact hbot (hγ.2.symm.trans (lyapSubspace_eq_bot_of_lt hA (by linarith)))
  set lam := sInf S
  have hlam_le : lam ≤ α := csInf_le hS_bdd ⟨le_rfl, rfl⟩
  obtain ⟨δ, hδ, hright⟩ := exists_pos_lyapSubspace_add_eq hA lam
  obtain ⟨γ, hγS, hγlt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right lam hδ)
  have hL_eq : lyapSubspace A lam = lyapSubspace A α :=
    le_antisymm (lyapSubspace_mono A hlam_le) (hγS.2 ▸ hright ▸ lyapSubspace_mono A hγlt.le)
  refine ⟨lam, hlam_le, hL_eq, fun β hβ ↦ lt_of_le_of_ne (lyapSubspace_mono A hβ.le) fun heq ↦ ?_⟩
  exact hβ.not_ge (csInf_le hS_bdd ⟨hβ.le.trans hlam_le, heq.trans hL_eq⟩)

private lemma lyapExp_mem_jumps {s : ℕ} {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {x : ℕ+ → EuclideanSpace ℝ (Fin s)}
    (hx : IsLinearDiscreteSol A x) (hx0 : x ≠ 0) :
    ∀ β < lyapExp x, lyapSubspace A β < lyapSubspace A (lyapExp x) := by
  intro β hβ
  refine lt_of_le_of_ne (lyapSubspace_mono A hβ.le) fun heq ↦ ?_
  have hx1_mem : x 1 ∈ lyapSubspace A (lyapExp x) := by
    rw [mem_lyapSubspace_iff hA, ← eq_solOfInit_of_isLinearDiscreteSol hA.1 hx 1]
    exact Or.inr le_rfl
  rw [← heq, mem_lyapSubspace_iff hA, ← eq_solOfInit_of_isLinearDiscreteSol hA.1 hx 1] at hx1_mem
  rcases hx1_mem with hx1_0 | hle
  · exact apply_ne_zero_of_isLinearDiscreteSol hA.1 hx hx0 1 hx1_0
  · exact hβ.not_ge hle

/-- A fundamental system of solutions is normal iff at every spectral jump level `Λ j` of the
ordered spectrum $\Lambda_0 < \dots < \Lambda_{r-1}$, the cumulative multiplicity sum
$\sum_{k \le j} \#\{i \mid \chi(\Phi_i) = \Lambda_k\}$ equals
`Module.finrank ℝ (lyapSubspace A (Λ j))`. -/
theorem isNormalFSS_iff_forall_level {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : IsFSS A Φ)
    {r : ℕ} {Λ : Fin r → ℝ} (hΛ : StrictMono Λ)
    (hrange : Set.range Λ = { lam : ℝ | ∀ β < lam, lyapSubspace A β < lyapSubspace A lam }) :
    IsNormalFSS A Φ ↔
      ∀ j : Fin r,
        ∑ k ∈ Finset.univ.filter (· ≤ j),
          (Finset.univ.filter fun i ↦ lyapExp (Φ i) = Λ k).card =
        Module.finrank ℝ (lyapSubspace A (Λ j)) := by
  have hsum_eq : ∀ j : Fin r,
      ∑ k ∈ Finset.univ.filter (· ≤ j),
        (Finset.univ.filter fun i ↦ lyapExp (Φ i) = Λ k).card =
      (Finset.univ.filter fun i ↦ lyapExp (Φ i) ≤ Λ j).card := by
    intro j
    rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun i h1 h2 ↦
      hne (hΛ.injective ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
    congr 1; ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨k, hkj, hik⟩ ↦ hik ▸ hΛ.monotone hkj, fun hij ↦ ?_⟩
    have hjump : lyapExp (Φ i) ∈ Set.range Λ := by
      rw [hrange]; exact lyapExp_mem_jumps hA (hΦ.1 i) (hΦ.2.ne_zero i)
    obtain ⟨k, hk⟩ := hjump
    exact ⟨k, hΛ.le_iff_le.mp (hk ▸ hij), hk.symm⟩
  simp_rw [hsum_eq]
  refine ⟨fun hN j ↦ hN (Λ j), fun hlevel α ↦ ?_⟩
  refine le_antisymm (card_filter_lyapExp_le_finrank hA hΦ α) ?_
  by_cases hbot : lyapSubspace A α = ⊥
  · rw [hbot, finrank_bot]; exact Nat.zero_le _
  obtain ⟨lam, hlam_le, hL_eq, hjump⟩ := lyapSubspace_jump_of_ne_bot hA hbot
  have hmem : lam ∈ Set.range Λ := by rw [hrange]; exact hjump
  obtain ⟨j, rfl⟩ := hmem
  rw [← hL_eq, ← hlevel j]
  exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hlam_le⟩

private def AdaptedBasis {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin s))) : Prop :=
  ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℝ (Fin s)),
    LinearIndependent ℝ v ∧ Submodule.span ℝ (Set.range v) = W ∧
      ∀ γ : ℝ, Nat.card { j : Fin m // v j ∈ lyapSubspace A γ } =
        Module.finrank ℝ ↥(W ⊓ lyapSubspace A γ)

private lemma adaptedBasis_bot {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    AdaptedBasis A (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin s))) := by
  refine ⟨0, Fin.elim0, linearIndependent_empty_type, by simp, fun γ ↦ ?_⟩
  have : IsEmpty { j : Fin 0 // Fin.elim0 j ∈ lyapSubspace A γ } := ⟨fun ⟨j, _⟩ ↦ j.elim0⟩
  rw [Nat.card_of_isEmpty, bot_inf_eq, finrank_bot]

private lemma adaptedBasis_step {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) (α : ℝ) (hadapt : AdaptedBasis A (lyapSubspace A α))
    (hlt : lyapSubspace A α < ⊤) :
    ∃ lam : ℝ, lyapSubspace A α < lyapSubspace A lam ∧ AdaptedBasis A (lyapSubspace A lam) := by
  set L : ℝ → Submodule ℝ (EuclideanSpace ℝ (Fin s)) := lyapSubspace A
  let S : Set ℝ := { β : ℝ | L α < L β }
  have hS_ne : S.Nonempty :=
    ⟨Real.log (lyapBound A), by simpa [S, L, lyapSubspace_eq_top_of_le hA]⟩
  have hS_bdd : BddBelow S :=
    ⟨α, fun β hβ ↦ (lt_of_not_ge fun hle ↦ hβ.not_ge (lyapSubspace_mono A hle)).le⟩
  set lam := sInf S
  obtain ⟨δ, hδ, hright⟩ := exists_pos_lyapSubspace_add_eq hA lam
  obtain ⟨β, hβS, hβlt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right lam hδ)
  have hL_lt : L α < L lam := by
    refine lt_of_lt_of_le hβS ?_
    change lyapSubspace A β ≤ lyapSubspace A lam
    rw [← hright]; exact lyapSubspace_mono A hβlt.le
  have halt_lam : α < lam := lt_of_not_ge fun hle ↦ hL_lt.not_ge (lyapSubspace_mono A hle)
  have hconst_mid : ∀ γ : ℝ, α ≤ γ → γ < lam → lyapSubspace A γ = lyapSubspace A α :=
    fun γ hαγ hgam_lt ↦
      (eq_of_le_of_not_lt (lyapSubspace_mono A hαγ) fun hlt' ↦
        hgam_lt.not_ge (csInf_le hS_bdd hlt')).symm
  have hexp_eq : ∀ w ∈ L lam, w ∉ L α → lyapExp (solOfInit A 1 w) = lam := by
    intro w hw_lam hwα
    have hw0 : w ≠ 0 := fun h ↦ hwα (h ▸ Submodule.zero_mem _)
    refine le_antisymm ((mem_lyapSubspace_iff hA).mp hw_lam |>.resolve_left hw0)
      (le_of_not_gt fun hlt_w ↦ ?_)
    have hLγ := hconst_mid (max α (lyapExp (solOfInit A 1 w))) (le_max_left _ _)
      (max_lt halt_lam hlt_w)
    exact hwα (by
      change w ∈ lyapSubspace A α
      rw [← hLγ, mem_lyapSubspace_iff hA]
      exact Or.inr (le_max_right _ _))
  obtain ⟨m₁, v₁, hv₁_li, hv₁_sp, hv₁_cnt⟩ := hadapt
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl ((L α).comap (L lam).subtype)
  set C : Submodule ℝ (EuclideanSpace ℝ (Fin s)) := C'.map (L lam).subtype
  have hdisj : L α ⊓ C = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxα, y, hyC', rfl⟩
    have hybot : y ∈ (L α).comap (L lam).subtype ⊓ C' := ⟨hxα, hyC'⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at hybot; simp [hybot]
  have hsup : L α ⊔ C = L lam := by
    refine le_antisymm (sup_le hL_lt.le (Submodule.map_subtype_le (L lam) C')) fun x hx_lam ↦ ?_
    obtain ⟨y₁, hy₁, y₂, hy₂, hy_eq⟩ := Submodule.mem_sup.mp
      (hC'.sup_eq_top ▸ Submodule.mem_top : (⟨x, hx_lam⟩ : L lam) ∈ _ ⊔ _)
    rw [← Subtype.coe_mk x hx_lam, ← hy_eq]
    exact Submodule.add_mem_sup hy₁ (Submodule.mem_map_of_mem hy₂)
  set m₂ := Module.finrank ℝ C
  set bC : Module.Basis (Fin m₂) ℝ C := Module.finBasis ℝ C
  let v₂ : Fin m₂ → EuclideanSpace ℝ (Fin s) := fun k ↦ (bC k : EuclideanSpace ℝ (Fin s))
  have hv₂_li : LinearIndependent ℝ v₂ :=
    bC.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  have hv₂_sp : Submodule.span ℝ (Set.range v₂) = C := by
    have hrange : Set.range v₂ = C.subtype '' Set.range bC := by ext x; simp [v₂]
    rw [hrange, ← Submodule.map_span, bC.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hv₂_exp : ∀ k : Fin m₂, lyapExp (solOfInit A 1 (v₂ k)) = lam := fun k ↦
    hexp_eq (v₂ k) (Submodule.map_subtype_le (L lam) C' (bC k).property) fun hmem ↦
      bC.ne_zero k (Subtype.ext ((Submodule.mem_bot ℝ).mp (hdisj ▸ ⟨hmem, (bC k).property⟩)))
  let v : Fin (m₁ + m₂) → EuclideanSpace ℝ (Fin s) := Fin.addCases v₁ v₂
  have hv_li : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    simp only [v, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right] at hc
    set s₁ := ∑ j : Fin m₁, c (Fin.castAdd m₂ j) • v₁ j
    have hs₁_bot : s₁ ∈ L α ⊓ C :=
      ⟨hv₁_sp ▸ Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)),
        (eq_neg_of_add_eq_zero_left hc) ▸ Submodule.neg_mem _ (hv₂_sp ▸
          Submodule.sum_mem _ fun k _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k)))⟩
    rw [hdisj, Submodule.mem_bot] at hs₁_bot
    have hc₁ := Fintype.linearIndependent_iff.mp hv₁_li _ hs₁_bot
    have hc₂ := Fintype.linearIndependent_iff.mp hv₂_li _ (by simpa [s₁, hs₁_bot] using hc)
    intro i; induction i using Fin.addCases with
    | left j => exact hc₁ j
    | right k => exact hc₂ k
  have hv_sp : Submodule.span ℝ (Set.range v) = L lam := by
    have hrange_v : Set.range v = Set.range v₁ ∪ Set.range v₂ := by
      ext x; refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
      · induction i using Fin.addCases with
        | left j => exact Or.inl ⟨j, by simpa [v] using hi⟩
        | right k => exact Or.inr ⟨k, by simpa [v] using hi⟩
      · rcases hx with ⟨j, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨Fin.castAdd m₂ j, by simp [v]⟩
        · exact ⟨Fin.natAdd m₁ k, by simp [v]⟩
    rw [hrange_v, Submodule.span_union, hv₁_sp, hv₂_sp, hsup]
  refine ⟨lam, hL_lt, m₁ + m₂, v, hv_li, hv_sp, fun γ ↦ ?_⟩
  rcases lt_or_ge γ lam with hgam_lt | hlam_le
  · have hnot_inr : ∀ k : Fin m₂, v (Fin.natAdd m₁ k) ∉ L γ := fun k hk ↦
      hgam_lt.not_ge (hv₂_exp k ▸ (mem_lyapSubspace_iff hA).mp
        (by simpa [v] using hk : v₂ k ∈ L γ) |>.resolve_left (hv₂_li.ne_zero k))
    have hex : ∀ i : Fin (m₁ + m₂), v i ∈ L γ → ∃ j : Fin m₁, i = Fin.castAdd m₂ j := by
      intro i hi; induction i using Fin.addCases with
      | left j => exact ⟨j, rfl⟩
      | right k => exact False.elim (hnot_inr k hi)
    let e : { i : Fin (m₁ + m₂) // v i ∈ L γ } ≃ { j : Fin m₁ // v₁ j ∈ L γ } :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨(hex i hi).choose, by
          have hi' := hi; rw [(hex i hi).choose_spec] at hi'; simpa [v] using hi'⟩
        invFun := fun ⟨j, hj⟩ ↦ ⟨Fin.castAdd m₂ j, by simpa [v] using hj⟩
        left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (hex i hi).choose_spec.symm
        right_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.castAdd_inj.mp
          (hex (Fin.castAdd m₂ j) (by simpa [v] using hj)).choose_spec.symm) }
    have hinf_eq : L lam ⊓ L γ = L α ⊓ L γ := by
      dsimp only [L]
      rw [inf_of_le_right (lyapSubspace_mono A hgam_lt.le)]
      rcases le_total γ α with hγα | hαγ
      · exact (inf_of_le_right (lyapSubspace_mono A hγα)).symm
      · rw [hconst_mid γ hαγ hgam_lt, inf_idem]
    rw [Nat.card_congr e, hv₁_cnt γ, hinf_eq]
  · have hL_le : L lam ≤ L γ := lyapSubspace_mono A hlam_le
    let e : { i : Fin (m₁ + m₂) // v i ∈ L γ } ≃ Fin (m₁ + m₂) :=
      { toFun := Subtype.val
        invFun := fun i ↦ ⟨i, hL_le (hv_sp ▸ Submodule.subset_span (Set.mem_range_self i))⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin,
      inf_of_le_left hL_le, ← hv_sp, finrank_span_eq_card hv_li, Fintype.card_fin]

private lemma exists_adaptedBasis_top {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) :
    AdaptedBasis A (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin s))) := by
  have hmain : ∀ (k : ℕ) (α : ℝ),
      s - Module.finrank ℝ (lyapSubspace A α) = k → AdaptedBasis A (lyapSubspace A α) →
      AdaptedBasis A (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin s))) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α hk hadapt
      by_cases htop : lyapSubspace A α = ⊤
      · rwa [htop] at hadapt
      obtain ⟨lam, hL_lt, hadapt'⟩ := adaptedBasis_step hA α hadapt (lt_of_le_of_ne le_top htop)
      have hfin_lt := Submodule.finrank_lt_finrank_of_lt hL_lt
      have hfin_le : Module.finrank ℝ (lyapSubspace A lam) ≤ s := by
        simpa using Submodule.finrank_le (lyapSubspace A lam)
      exact ih (s - Module.finrank ℝ (lyapSubspace A lam)) (by omega) lam rfl hadapt'
  set α₀ := -Real.log (lyapBound A) - 1
  exact hmain (s - Module.finrank ℝ (lyapSubspace A α₀)) α₀ rfl
    (lyapSubspace_eq_bot_of_lt hA (sub_one_lt _) ▸ adaptedBasis_bot A)

/-- Every Lyapunov sequence in positive dimension admits a normal fundamental system of
solutions. -/
theorem exists_isNormalFSS {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) :
    ∃ Φ, IsFSS A Φ ∧ IsNormalFSS A Φ := by
  classical
  obtain ⟨m, v, hv_li, hv_sp, hv_cnt⟩ := exists_adaptedBasis_top hA
  have hms : m = s := by
    have h1 := finrank_span_eq_card hv_li; rw [hv_sp, Fintype.card_fin] at h1; simpa using h1.symm
  let w : Fin s → EuclideanSpace ℝ (Fin s) := v ∘ Fin.cast hms.symm
  have hw_li : LinearIndependent ℝ w := hv_li.comp _ (Fin.cast_injective _)
  let Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s) := fun i ↦ solOfInit A 1 (w i)
  have hΦ_sol : ∀ i, IsLinearDiscreteSol A (Φ i) :=
    fun i ↦ isLinearDiscreteSol_solOfInit hA.1 1 (w i)
  have hΦ_fss : IsFSS A Φ :=
    (isFSS_iff_linearIndependent_at hA.1 hΦ_sol 1).mpr (by simpa [Φ] using hw_li)
  refine ⟨Φ, hΦ_fss, fun α ↦ ?_⟩
  let e : { i : Fin s // w i ∈ lyapSubspace A α } ≃ { j : Fin m // v j ∈ lyapSubspace A α } :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨Fin.cast hms.symm i, hi⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨Fin.cast hms j, by simpa [w] using hj⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  have hcnt := hv_cnt α
  rw [top_inf_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype] at hcnt
  rw [← hcnt]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_lyapSubspace_iff hA, Φ]
  exact (or_iff_right (hw_li.ne_zero i)).symm

/-- A fundamental system of solutions `Φ` is incompressible if every nontrivial linear
combination $\sum_i c_i \Phi_i$ has upper Lyapunov exponent equal to
$\max_{c_i \neq 0} \chi(\Phi_i)$. -/
def IsIncompressibleFSS {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) : Prop :=
  ∀ c : Fin s → ℝ, (hc : ∃ i, c i ≠ 0) →
    lyapExp (∑ i, c i • Φ i) =
      (Finset.univ.filter fun i ↦ c i ≠ 0).sup'
        (Finset.filter_nonempty_iff.mpr (by simpa using hc))
        (fun i ↦ lyapExp (Φ i))

/-- Definitional unfolding of `Dynamics.IsIncompressibleFSS`. -/
lemma isIncompressibleFSS_def {s : ℕ} (Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)) :
    IsIncompressibleFSS Φ ↔
      ∀ c : Fin s → ℝ, (hc : ∃ i, c i ≠ 0) →
        lyapExp (∑ i, c i • Φ i) =
          (Finset.univ.filter fun i ↦ c i ≠ 0).sup'
            (Finset.filter_nonempty_iff.mpr (by simpa using hc))
            (fun i ↦ lyapExp (Φ i)) := Iff.rfl

private lemma lyapExp_sum_le_sup' {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {ι : Type*} (J : Finset ι) (hJ : J.Nonempty)
    (c : ι → ℝ) (v : ι → ℕ+ → EuclideanSpace ℝ (Fin s))
    (hsol : ∀ i ∈ J, IsLinearDiscreteSol A (v i))
    (hc : ∀ i ∈ J, c i ≠ 0) (hsum0 : ∑ i ∈ J, c i • v i ≠ 0) :
    lyapExp (∑ i ∈ J, c i • v i) ≤ J.sup' hJ (fun i ↦ lyapExp (v i)) := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton a => simp [lyapExp_smul_eq (hc a (mem_singleton_self a))]
  | cons a J' haJ' hJ' ih =>
    have hsub : ∀ i ∈ J', i ∈ cons a J' haJ' := fun i hi ↦ mem_cons_of_mem hi
    set S := ∑ i ∈ J', c i • v i
    rw [Finset.sum_cons] at hsum0 ⊢
    by_cases hS0 : S = 0
    · rw [show c a • v a + S = c a • v a by simp [hS0],
        lyapExp_smul_eq (hc a (mem_cons_self a _)), Finset.sup'_cons hJ']
      exact le_sup_left
    have hS_le := ih (fun i hi ↦ hsol i (hsub i hi)) (fun i hi ↦ hc i (hsub i hi)) hS0
    have hle := lyapExp_add_le hA (isLinearDiscreteSol_smul (c a) (hsol a (mem_cons_self a _)))
      (isLinearDiscreteSol_sum J' fun i hi ↦ isLinearDiscreteSol_smul (c i) (hsol i (hsub i hi)))
      hsum0
    rw [lyapExp_smul_eq (hc a (mem_cons_self a _))] at hle
    rw [Finset.sup'_cons hJ']; exact hle.trans (sup_le_sup le_rfl hS_le)

/-- A fundamental system of solutions of a Lyapunov sequence is normal if and only if it is
incompressible. -/
theorem isNormalFSS_iff_isIncompressibleFSS {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : IsFSS A Φ) :
    IsNormalFSS A Φ ↔ IsIncompressibleFSS Φ := by
  set b : Module.Basis (Fin s) ℝ (EuclideanSpace ℝ (Fin s)) := hΦ.basisAt hA.1 1
  have hΦ_eq : ∀ i, Φ i = solOfInit A 1 (b i) := fun i ↦ by
    simpa [b] using eq_solOfInit_of_isLinearDiscreteSol hA.1 (hΦ.1 i) 1
  have hW_sub : ∀ α : ℝ,
      Submodule.span ℝ (Set.range fun i : Finset.univ.filter (fun i ↦ lyapExp (Φ i) ≤
        α) ↦ b i.val) ≤
        lyapSubspace A α := by
    intro α; refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    dsimp only; change b i ∈ lyapSubspace A α
    rw [mem_lyapSubspace_iff hA, ← hΦ_eq i]
    exact Or.inr (Finset.mem_filter.mp hi).2
  refine ⟨fun hN c hc ↦ ?_, fun hInc α ↦ ?_⟩
  · set J : Finset (Fin s) := Finset.univ.filter fun i ↦ c i ≠ 0
    have hJ : J.Nonempty := Finset.filter_nonempty_iff.mpr (by simpa using hc)
    set x := ∑ i : Fin s, c i • Φ i
    have hx1 : x 1 = ∑ i : Fin s, c i • b i := by simp [x, b]
    have hx0 : x ≠ 0 := fun hzero ↦ hc.choose_spec
      (Fintype.linearIndependent_iff.mp b.linearIndependent c
        (by simpa [hx1] using congrFun hzero 1) hc.choose)
    have hle : lyapExp x ≤ J.sup' hJ (fun i ↦ lyapExp (Φ i)) := by
      dsimp only [x]; rw [← sum_filter_ne_zero c Φ]
      exact lyapExp_sum_le_sup' hA J hJ c Φ (fun i hi ↦ hΦ.1 i)
        (fun i hi ↦ (Finset.mem_filter.mp hi).2) ((sum_filter_ne_zero c Φ).symm ▸ hx0)
    refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
    set α := lyapExp x
    set I : Finset (Fin s) := Finset.univ.filter fun i ↦ lyapExp (Φ i) ≤ α
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin s)) :=
      Submodule.span ℝ (Set.range fun i : I ↦ b i.val)
    have hli_I : LinearIndependent ℝ (fun i : I ↦ b i.val) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    have hW_eq : W = lyapSubspace A α := Submodule.eq_of_le_of_finrank_eq (hW_sub α)
      (by rw [finrank_span_eq_card hli_I, Fintype.card_coe]; exact hN α)
    have hx_sol : x = solOfInit A 1 (x 1) := by
      rw [hx1, solOfInit_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [solOfInit_smul, hΦ_eq i]
    have hx1_mem : x 1 ∈ W := by
      rw [hW_eq, mem_lyapSubspace_iff hA, ← hx_sol]; exact Or.inr le_rfl
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx1_mem
    let d' : Fin s → ℝ := fun i ↦ if hi : i ∈ I then d ⟨i, hi⟩ else 0
    have hd' : ∑ i : Fin s, d' i • b i = x 1 := by
      rw [← hd, ← sum_filter_ne_zero d' b]
      have hsub_d : Finset.univ.filter (fun i ↦ d' i ≠ 0) ⊆ I := by
        intro i hi; by_contra hiI
        have hne_d : d' i ≠ 0 := (Finset.mem_filter.mp hi).2
        by_cases hmem : i ∈ I
        · exact hiI hmem
        · simp [d', hmem] at hne_d
      rw [Finset.sum_subset hsub_d fun i hi hi0 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi0; simp [hi0]]
      rw [← Finset.sum_coe_sort I (fun i ↦ d' i • b i)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp [d']; split_ifs with h
        · rfl
        · exact absurd i.property h
    have hsum_sub : ∑ i : Fin s, (d' i - c i) • b i = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hd', hx1, sub_self]
    have hcoeff : ∀ i, d' i = c i := fun i ↦
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ d' i - c i)
        hsum_sub i)
    obtain ⟨i₀, hi₀J, hi₀_sup⟩ := Finset.exists_mem_eq_sup' hJ (fun i ↦ lyapExp (Φ i))
    have hi₀_not_I : i₀ ∉ I := fun hi₀I ↦
      (hi₀_sup ▸ not_le.mpr hlt) (Finset.mem_filter.mp hi₀I).2
    exact (Finset.mem_filter.mp hi₀J).2 (by rw [← hcoeff i₀]; simp [d', hi₀_not_I])
  · refine le_antisymm (card_filter_lyapExp_le_finrank hA hΦ α) ?_
    set I : Finset (Fin s) := Finset.univ.filter fun i ↦ lyapExp (Φ i) ≤ α
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin s)) :=
      Submodule.span ℝ (Set.range fun i : I ↦ b i.val)
    have hli_I : LinearIndependent ℝ (fun i : I ↦ b i.val) :=
      b.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [← (by rw [finrank_span_eq_card hli_I, Fintype.card_coe] : Module.finrank ℝ W = I.card)]
    refine Submodule.finrank_mono fun w hw ↦ ?_
    rw [mem_lyapSubspace_iff hA] at hw
    rcases hw with rfl | hw
    · exact Submodule.zero_mem _
    let c : Fin s → ℝ := fun i ↦ b.repr w i
    have hw_rep : w = ∑ i : Fin s, c i • b i := (b.sum_repr w).symm
    by_cases hc : ∃ i, c i ≠ 0
    · have hsol_w : solOfInit A 1 w = ∑ i : Fin s, c i • Φ i := by
        conv_lhs => rw [hw_rep, solOfInit_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [solOfInit_smul, hΦ_eq i]
      have hexp_w := hInc c hc
      rw [← hsol_w] at hexp_w
      have hw_I : w = ∑ i : I, c i.val • b i.val := by
        rw [hw_rep, Finset.sum_coe_sort I (fun i ↦ c i • b i)]
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun i hi1 hi2 ↦ ?_).symm
        have hci : c i = 0 := by_contra fun hne ↦ hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.le_sup' (fun j ↦ lyapExp (Φ j))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)).trans (hexp_w ▸ hw)⟩)
        simp [hci]
      rw [hw_I]
      exact Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    · push Not at hc; rw [show w = 0 by simp [hw_rep, hc]]; exact Submodule.zero_mem _

/-- Any fundamental system of solutions with pairwise distinct upper Lyapunov exponents is
normal. -/
theorem isNormalFSS_of_pairwise_ne {s : ℕ} [NeZero s] {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ}
    (hA : IsLyapunovSeq A) {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : IsFSS A Φ)
    (hne : Pairwise fun i j ↦ lyapExp (Φ i) ≠ lyapExp (Φ j)) :
    IsNormalFSS A Φ := by
  rw [isNormalFSS_iff_isIncompressibleFSS hA hΦ]
  intro c hc
  set J : Finset (Fin s) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hJ : J.Nonempty := Finset.filter_nonempty_iff.mpr (by simpa using hc)
  rw [← sum_filter_ne_zero c Φ]
  exact (lyapExp_sum_eq_sup'_of_injOn hA J hJ c Φ (fun i hi ↦ hΦ.1 i)
    (fun i hi ↦ hΦ.2.ne_zero i) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    (fun i hi1 j hi2 hij ↦ by_contra fun hne_ij ↦ hne hne_ij hij)).2

/-- The Lyapunov spectrum of `A`, ordered monotonically in `Fin s → ℝ`. -/
noncomputable def lyapSpectrum {s : ℕ} (A : ℕ+ → Matrix (Fin s) (Fin s) ℝ) :
    { μ : Fin s → ℝ // Monotone μ } := by
  classical
  exact if h : s ≠ 0 ∧ IsLyapunovSeq A then
    have hne : NeZero s := ⟨h.1⟩
    let Φ := Classical.choose (exists_isNormalFSS h.2)
    ⟨(fun i ↦ lyapExp (Φ i)) ∘ Tuple.sort (fun i ↦ lyapExp (Φ i)),
      Tuple.monotone_sort (fun i ↦ lyapExp (Φ i))⟩
  else
    ⟨(0 : Fin s → ℝ), monotone_const⟩

/-- The Lyapunov spectrum equals the sorted tuple of upper Lyapunov exponents of any normal
fundamental system of solutions. -/
theorem lyapSpectrum_eq_sort_of_isNormalFSS {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : IsFSS A Φ) (hN : IsNormalFSS A Φ) :
    (lyapSpectrum A).val = (fun i ↦ lyapExp (Φ i)) ∘ Tuple.sort (fun i ↦ lyapExp (Φ i)) := by
  rw [lyapSpectrum]
  split_ifs with h
  · set Ψ := Classical.choose (exists_isNormalFSS h.2)
    have hΨN : IsNormalFSS A Ψ := (Classical.choose_spec (exists_isNormalFSS h.2)).2
    have hperm : ∀ (χ : Fin s → ℝ) (a : ℝ),
        (Finset.univ.filter fun i ↦ (χ ∘ Tuple.sort χ) i ≤ a).card =
          (Finset.univ.filter fun i ↦ χ i ≤ a).card := fun χ a ↦
      Finset.card_equiv (Tuple.sort χ) fun i ↦ by simp
    have hcard_eq : ∀ a : ℝ,
        (Finset.univ.filter fun i ↦
          ((fun k ↦ lyapExp (Ψ k)) ∘ Tuple.sort (fun k ↦ lyapExp (Ψ k))) i ≤ a).card =
        (Finset.univ.filter fun i ↦
          ((fun k ↦ lyapExp (Φ k)) ∘ Tuple.sort (fun k ↦ lyapExp (Φ k))) i ≤ a).card :=
      fun a ↦ by
        rw [hperm _ a, hperm _ a, hΨN a,
          le_antisymm (card_filter_lyapExp_le_finrank hA hΦ a) (hN a).ge]
    ext j
    have hle_iff : ∀ a : ℝ,
        ((fun k ↦ lyapExp (Ψ k)) ∘ Tuple.sort (fun k ↦ lyapExp (Ψ k))) j ≤ a ↔
        ((fun k ↦ lyapExp (Φ k)) ∘ Tuple.sort (fun k ↦ lyapExp (Φ k))) j ≤ a := fun a ↦ by
      rw [← Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort _),
        ← Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort _), hcard_eq a]
    exact le_antisymm ((hle_iff _).mpr le_rfl) ((hle_iff _).mp le_rfl)
  · exact absurd ⟨NeZero.ne s, hA⟩ h

/-- If the upper Lyapunov exponents of a normal fundamental system of solutions are already
monotone, they coincide directly with the Lyapunov spectrum. -/
theorem lyapSpectrum_eq_of_isNormalFSS {s : ℕ} [NeZero s]
    {A : ℕ+ → Matrix (Fin s) (Fin s) ℝ} (hA : IsLyapunovSeq A)
    {Φ : Fin s → ℕ+ → EuclideanSpace ℝ (Fin s)} (hΦ : IsFSS A Φ)
    (hN : IsNormalFSS A Φ) (hmono : Monotone fun i ↦ lyapExp (Φ i)) :
    (lyapSpectrum A).val = fun i ↦ lyapExp (Φ i) := by
  rw [lyapSpectrum_eq_sort_of_isNormalFSS hA hΦ hN, Tuple.sort_eq_refl_iff_monotone.mpr hmono]
  rfl

end NormalFSSAndSpectrum

end Dynamics
