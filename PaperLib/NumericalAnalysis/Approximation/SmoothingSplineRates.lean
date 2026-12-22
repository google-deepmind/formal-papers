module

public import PaperLib.NumericalAnalysis.Approximation.IntervalSobolevRKHS
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.Sobolev.IntervalInterpolation
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Ragozin Deterministic Error Bounds and Bias--Variance Decomposition for Smoothing Splines

Deterministic $L^2$ derivative convergence rates and stochastic bias--variance decompositions for
order-$m$ smoothing splines on bounded intervals $[a, b] \subset \mathbb{R}$, following Ragozin
(1983) and Wahba (1990): knot mesh geometry (`extKnot`, `knotDeltaMax`, `knotDeltaMin`),
Rolle--Lagrange window estimates and $L^2$ Gagliardo--Nirenberg interpolation (`derivL2Sq`,
`window_eval_l2_le`, `global_eval_l2_le`, `derivL2Sq_interp_le`), Ragozin's deterministic error
bound across all derivative orders $0 \le j \le m$ (`ragozin_error_bound`), and the exact
stochastic bias--variance decomposition (`smoothingSpline_bias_variance_eq`,
`smoothingSpline_variance_le_sum_basis`, `smoothingSpline_bias_variance`).

## References

* Parsa Moradi, Behrooz Tahmasebi, Mohammad Ali Maddah-Ali, *Coded Computing for Resilient
  Distributed Computing: A Learning-Theoretic Framework*, arXiv:2406.00300 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped InnerProductSpace ENNReal NNReal Polynomial Matrix

namespace SmoothingSpline

private lemma eval_eq_derivK_zero {a b : ℝ} {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : IntervalHm a b m E) (x : ℝ) : u.eval x = u.derivK 0 x := rfl

private lemma telescope_sub : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
    (∑ i : Fin k, (f i.succ - f i.castSucc)) = f (Fin.last k) - f 0
  | 0, _ => by simp [Fin.last]
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hsub := telescope_sub k (fun i ↦ f i.castSucc)
    simp only [Fin.castSucc_zero] at hsub
    rw [show (∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc)) =
        ∑ i : Fin k, (f i.succ.castSucc - f i.castSucc.castSucc) from
        Finset.sum_congr rfl fun _ _ ↦ rfl, hsub, Fin.succ_last]
    ring

/-! ### 1. Knot Mesh Gaps and Quasi-Uniformity -/

/-- Strictly increasing knot sequences of length `n ≥ m` contain `m` distinct knots. -/
theorem distinctKnots_of_strictMono {m n : ℕ} {t : Fin n → ℝ} (hm_le : m ≤ n)
    (hmono : StrictMono t) : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx) :=
  ⟨Fin.castLEEmb hm_le, hmono.injective.comp (Fin.castLEEmb hm_le).injective⟩

/-- Extended knot sequence `(a, t_0, …, t_{n-1}, b)` indexed by `Fin (n + 2)`. -/
def extKnot {n : ℕ} (a b : ℝ) (t : Fin n → ℝ) (i : Fin (n + 2)) : ℝ :=
  if _h0 : i.val = 0 then a else if _hn1 : i.val = n + 1 then b else t ⟨i.val - 1, by omega⟩

@[simp, grind =] theorem extKnot_zero {n : ℕ} (a b : ℝ) (t : Fin n → ℝ) :
    extKnot a b t 0 = a := rfl

@[simp, grind =] theorem extKnot_last {n : ℕ} (a b : ℝ) (t : Fin n → ℝ) :
    extKnot a b t ⟨n + 1, by omega⟩ = b := by simp [extKnot]

@[simp, grind =] theorem extKnot_succ {n : ℕ} (a b : ℝ) (t : Fin n → ℝ) (i : Fin n) :
    extKnot a b t ⟨i.val + 1, by omega⟩ = t i := by
  have h1 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)).val ≠ 0 := by simp
  have h2 : (⟨i.val + 1, by omega⟩ : Fin (n + 2)).val ≠ n + 1 := by simp; omega
  simp only [extKnot, h1, ↓reduceDIte, h2]
  exact congrArg t (Fin.ext (by simp))

private lemma extKnot_of_pos_le {n : ℕ} (a b : ℝ) (t : Fin n → ℝ) {k : ℕ} (hk0 : 1 ≤ k)
    (hkn : k ≤ n) : extKnot a b t ⟨k, by omega⟩ = t ⟨k - 1, by omega⟩ := by
  rw [show (⟨k, by omega⟩ : Fin (n + 2)) = ⟨(k - 1) + 1, by omega⟩ from Fin.ext (by simp; omega)]
  exact extKnot_succ a b t ⟨k - 1, by omega⟩

/-- Monotonicity of `extKnot a b t` when `t` is monotone in `[a, b]`. -/
theorem monotone_extKnot {n : ℕ} {a b : ℝ} {t : Fin n → ℝ} (hab : a ≤ b)
    (hmono : Monotone t) (ht : ∀ i, t i ∈ Icc a b) : Monotone (extKnot a b t) := by
  intro i j hij; unfold extKnot
  split_ifs <;> first | exact le_rfl | exact hab | exact (ht _).1 | exact (ht _).2 | omega |
    exact hmono (Fin.mk_le_mk.mpr (by omega))

/-- Maximum consecutive mesh gap
`Δ_max = max_{0 ≤ i ≤ n} (extKnot_{i+1} - extKnot_i)` on `[a, b]`. -/
def knotDeltaMax {n : ℕ} (a b : ℝ) (t : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun i : Fin (n + 1) ↦ extKnot a b t i.succ - extKnot a b t i.castSucc

/-- Every consecutive extended mesh gap is bounded above by `knotDeltaMax a b t`. -/
theorem extKnot_gap_le_knotDeltaMax {n : ℕ} (a b : ℝ) (t : Fin n → ℝ) (i : Fin (n + 1)) :
    extKnot a b t i.succ - extKnot a b t i.castSucc ≤ knotDeltaMax a b t :=
  Finset.le_sup' (fun j : Fin (n + 1) ↦ extKnot a b t j.succ - extKnot a b t j.castSucc)
    (Finset.mem_univ i)

/-- Telescoping sum of all `n + 1` consecutive extended mesh gaps equals `b - a`. -/
theorem sum_extKnot_gaps {n : ℕ} (a b : ℝ) (t : Fin n → ℝ) :
    (∑ i : Fin (n + 1), (extKnot a b t i.succ - extKnot a b t i.castSucc)) = b - a := by
  simpa [Fin.last] using telescope_sub (n + 1) (extKnot a b t)

/-- Pigeonhole lower bound `(b - a) / (n + 1) ≤ knotDeltaMax a b t`. -/
theorem div_le_knotDeltaMax {n : ℕ} (a b : ℝ) (t : Fin n → ℝ) :
    (b - a) / (n + 1 : ℝ) ≤ knotDeltaMax a b t := by
  rw [div_le_iff₀ (by positivity), ← sum_extKnot_gaps a b t]
  exact (Finset.sum_le_sum fun i _ ↦ extKnot_gap_le_knotDeltaMax a b t i).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Positivity of `knotDeltaMax a b t` whenever `a < b`. -/
theorem knotDeltaMax_pos {n : ℕ} {a b : ℝ} (hab : a < b) (t : Fin n → ℝ) :
    0 < knotDeltaMax a b t :=
  lt_of_lt_of_le (div_pos (sub_pos.mpr hab) (by positivity)) (div_le_knotDeltaMax a b t)

/-- Minimum consecutive interior knot gap $\Delta_{\min} = \min_{0 \le i < n - 1} (t_{i+1} - t_i)$
for `2 ≤ n` (totalized to `0` when `n < 2`). -/
def knotDeltaMin {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  if h : 2 ≤ n then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun i : Fin (n - 1) ↦ t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩)
  else 0

/-- Every consecutive interior knot gap is bounded below by `knotDeltaMin t` (`2 ≤ n`). -/
theorem knotDeltaMin_le_gap {n : ℕ} (hn2 : 2 ≤ n) (t : Fin n → ℝ) (i : Fin (n - 1)) :
    knotDeltaMin t ≤ t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩ := by
  simp only [knotDeltaMin, hn2, ↓reduceDIte]; exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Every distinct pair `i < j` of monotone knots is separated by at least `knotDeltaMin t`. -/
theorem knotDeltaMin_le_sub {n : ℕ} {t : Fin n → ℝ} (hn2 : 2 ≤ n) (hmono : Monotone t)
    {i j : Fin n} (hij : i < j) : knotDeltaMin t ≤ t j - t i := by
  have hle : t ⟨i.val + 1, by omega⟩ ≤ t j := hmono (Fin.mk_le_mk.mpr (by omega))
  linarith [knotDeltaMin_le_gap hn2 t ⟨i.val, by omega⟩]

/-- Positivity of `knotDeltaMin t` for strictly increasing knots (`2 ≤ n`). -/
theorem knotDeltaMin_pos {n : ℕ} {t : Fin n → ℝ} (hn2 : 2 ≤ n) (hmono : StrictMono t) :
    0 < knotDeltaMin t := by
  simp only [knotDeltaMin, hn2, ↓reduceDIte, Finset.lt_inf'_iff]
  exact fun i _ ↦ sub_pos.mpr (hmono (Fin.mk_lt_mk.mpr (by omega)))

/-- `knotDeltaMin t ≤ knotDeltaMax a b t` whenever `2 ≤ n`. -/
theorem knotDeltaMin_le_knotDeltaMax {n : ℕ} {a b : ℝ} {t : Fin n → ℝ} (hn2 : 2 ≤ n) :
    knotDeltaMin t ≤ knotDeltaMax a b t := by
  have hgap := knotDeltaMin_le_gap hn2 t ⟨0, by omega⟩
  have hext := extKnot_gap_le_knotDeltaMax a b t ⟨1, by omega⟩
  rw [show extKnot a b t (⟨1, by omega⟩ : Fin (n + 1)).succ = t ⟨1, by omega⟩ from
    extKnot_succ a b t ⟨1, by omega⟩,
    show extKnot a b t (⟨1, by omega⟩ : Fin (n + 1)).castSucc = t ⟨0, by omega⟩ from
    extKnot_succ a b t ⟨0, by omega⟩] at hext
  linarith

/-- Sum bound `(n - 1) * knotDeltaMin t ≤ b - a` when all knots lie in `[a, b]` (`2 ≤ n`). -/
theorem mul_knotDeltaMin_le_sub {n : ℕ} {a b : ℝ} {t : Fin n → ℝ} (hn2 : 2 ≤ n)
    (ht : ∀ i, t i ∈ Icc a b) : ((n - 1 : ℕ) : ℝ) * knotDeltaMin t ≤ b - a := by
  have htel := telescope_sub (n - 1) (fun j : Fin ((n - 1) + 1) ↦ t ⟨j.val, by omega⟩)
  calc ((n - 1 : ℕ) : ℝ) * knotDeltaMin t
      = ∑ _i : Fin (n - 1), knotDeltaMin t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin (n - 1), (t ⟨i.val + 1, by omega⟩ - t ⟨i.val, by omega⟩) :=
        Finset.sum_le_sum fun i _ ↦ knotDeltaMin_le_gap hn2 t i
    _ = t ⟨n - 1, by omega⟩ - t ⟨0, by omega⟩ := htel
    _ ≤ b - a := by linarith [(ht ⟨n - 1, by omega⟩).2, (ht ⟨0, by omega⟩).1]

/-- Upper bound `knotDeltaMin t ≤ 2 * (b - a) / n` for `2 ≤ n` knots in `[a, b]`. -/
theorem knotDeltaMin_le_two_mul_div {n : ℕ} {a b : ℝ} {t : Fin n → ℝ}
    (hn2 : 2 ≤ n) (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc a b) :
    knotDeltaMin t ≤ 2 * (b - a) / (n : ℝ) := by
  have hd := knotDeltaMin_pos hn2 hmono
  have hn : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
  rw [le_div_iff₀ (by positivity)]
  calc knotDeltaMin t * (n : ℝ) ≤ knotDeltaMin t * (2 * ((n - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hn hd.le
    _ = 2 * (((n - 1 : ℕ) : ℝ) * knotDeltaMin t) := by ring
    _ ≤ 2 * (b - a) := mul_le_mul_of_nonneg_left (mul_knotDeltaMin_le_sub hn2 ht) (by norm_num)

/-- Quasi-uniform upper bound `knotDeltaMax a b t ≤ 2 * B * (b - a) / n`. -/
theorem knotDeltaMax_le_of_ratio_le {n : ℕ} {a b B : ℝ} {t : Fin n → ℝ}
    (hab : a < b) (hn2 : 2 ≤ n) (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc a b)
    (hB : knotDeltaMax a b t / knotDeltaMin t ≤ B) :
    knotDeltaMax a b t ≤ 2 * B * (b - a) / (n : ℝ) := by
  have hd := knotDeltaMin_pos hn2 hmono
  have hB_pos : 0 < B := lt_of_lt_of_le (div_pos (knotDeltaMax_pos hab t) hd) hB
  calc knotDeltaMax a b t ≤ B * knotDeltaMin t := (div_le_iff₀ hd).mp hB
    _ ≤ B * (2 * (b - a) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (knotDeltaMin_le_two_mul_div hn2 hmono ht) hB_pos.le
    _ = 2 * B * (b - a) / (n : ℝ) := by ring

/-- Quasi-uniform lower bound `(b - a) / (2 * B * n) ≤ knotDeltaMin t`. -/
theorem div_le_knotDeltaMin_of_ratio_le {n : ℕ} {a b B : ℝ} {t : Fin n → ℝ}
    (hab : a < b) (hn2 : 2 ≤ n) (hmono : StrictMono t) (hB_pos : 0 < B)
    (hB : knotDeltaMax a b t / knotDeltaMin t ≤ B) :
    (b - a) / (2 * B * (n : ℝ)) ≤ knotDeltaMin t := by
  have hd := knotDeltaMin_pos hn2 hmono
  have h1 : knotDeltaMax a b t ≤ B * knotDeltaMin t := (div_le_iff₀ hd).mp hB
  have h2 : (b - a) / (2 * (n : ℝ)) ≤ knotDeltaMax a b t :=
    (div_le_div_of_nonneg_left (sub_pos.mpr hab).le (by positivity)
      (by exact_mod_cast (by omega : n + 1 ≤ 2 * n))).trans (div_le_knotDeltaMax a b t)
  rw [div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).mp (h2.trans h1)]

/-! ### 2. Derivative $L^2$ Seminorms, Rolle--Lagrange Window Bound, and Interpolation -/

/-- Squared $L^2(a, b)$ seminorm of the $j$-th derivative of `u : IntervalHm a b m ℝ`
(`0` for `j > m`). -/
def derivL2Sq {a b : ℝ} {m : ℕ} (j : ℕ) (u : IntervalHm a b m ℝ) : ℝ :=
  if j < m then ∫ x in Ioo a b, (u.derivK j x) ^ 2
  else if j = m then ‖u.derivM‖ ^ 2 else 0

/-- Nonnegativity of `derivL2Sq j u`. -/
theorem derivL2Sq_nonneg {a b : ℝ} {m : ℕ} (j : ℕ) (u : IntervalHm a b m ℝ) :
    0 ≤ derivL2Sq j u := by
  unfold derivL2Sq; split_ifs
  · exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  · exact sq_nonneg _
  · exact le_rfl

/-- Characterization of `derivL2Sq j u` for `j < m`. -/
theorem derivL2Sq_lt {a b : ℝ} {m j : ℕ} (hj : j < m) (u : IntervalHm a b m ℝ) :
    derivL2Sq j u = ∫ x in Ioo a b, (u.derivK j x) ^ 2 := by simp [derivL2Sq, hj]

/-- Characterization of `derivL2Sq 0 u` for `1 ≤ m`. -/
theorem derivL2Sq_zero_eq {a b : ℝ} {m : ℕ} (hm : 1 ≤ m) (u : IntervalHm a b m ℝ) :
    derivL2Sq 0 u = ∫ x in Ioo a b, (u.eval x) ^ 2 := by
  simp_rw [derivL2Sq_lt hm, eval_eq_derivK_zero]

/-- Characterization of `derivL2Sq m u`. -/
@[simp, grind =] theorem derivL2Sq_self {a b : ℝ} {m : ℕ} (u : IntervalHm a b m ℝ) :
    derivL2Sq m u = ‖u.derivM‖ ^ 2 := by simp [derivL2Sq]

/-- Integral representation of `derivL2Sq m u` over `Ioo a b`. -/
theorem derivL2Sq_self_eq_integral {a b : ℝ} {m : ℕ} (u : IntervalHm a b m ℝ) :
    derivL2Sq m u = ∫ x in Ioo a b, ((u.derivM : ℝ → ℝ) x) ^ 2 := by
  rw [derivL2Sq_self, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_Ioc_eq_integral_Ioo]
  simp_rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

@[simp, grind =] theorem derivL2Sq_zero_right {a b : ℝ} {m : ℕ} (_hab : a ≤ b) (j : ℕ) :
    derivL2Sq j (0 : IntervalHm a b m ℝ) = 0 := by
  unfold derivL2Sq; split_ifs
  · refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have h0 : (0 : IntervalHm a b m ℝ).derivK j x = 0 := by
      simpa using (0 : IntervalHm a b m ℝ).derivK_smul 0 j (Ioo_subset_Icc_self hx)
    rw [h0, zero_pow (by norm_num)]
  · simp
  · rfl

/-- Scalar homogeneity `derivL2Sq j (c • u) = c ^ 2 * derivL2Sq j u`. -/
theorem derivL2Sq_smul {a b : ℝ} {m : ℕ} (_hab : a ≤ b) (j : ℕ) (c : ℝ)
    (u : IntervalHm a b m ℝ) : derivL2Sq j (c • u) = c ^ 2 * derivL2Sq j u := by
  unfold derivL2Sq; split_ifs
  · rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [u.derivK_smul c j (Ioo_subset_Icc_self hx), smul_eq_mul, mul_pow]
  · rw [IntervalHm.smul_derivM, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  · ring

private lemma derivK_sub_eq_integral {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (u : IntervalHm a b m ℝ) {k : ℕ} (hk : k + 1 < m) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    u.derivK k y - u.derivK k x = ∫ r in x..y, u.derivK (k + 1) r := by
  rw [u.derivK_lt_pred hab hk hy, u.derivK_lt_pred hab hk hx, add_sub_add_left_eq_sub]
  have hint : ∀ z ∈ Icc a b, IntervalIntegrable (u.derivK (k + 1)) volume a z := fun z hz ↦
    ((u.continuousOn_derivK hab (k + 1)).intervalIntegrable_of_Icc hab).mono_set
      (uIcc_subset_uIcc_left (Icc_subset_uIcc hz))
  have hxy : IntervalIntegrable (u.derivK (k + 1)) volume x y :=
    ((u.continuousOn_derivK hab (k + 1)).intervalIntegrable_of_Icc hab).mono_set
      (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))
  linarith [intervalIntegral.integral_add_adjacent_intervals (hint x hx) hxy]

private lemma derivK_pred_sub_eq_integral {a b : ℝ} {m : ℕ} (hab : a ≤ b) (hm : 1 ≤ m)
    (u : IntervalHm a b m ℝ) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    u.derivK (m - 1) y - u.derivK (m - 1) x = ∫ r in x..y, (u.derivM : ℝ → ℝ) r := by
  rw [u.derivK_pred hm y, u.derivK_pred hm x, add_sub_add_left_eq_sub]
  have hint : ∀ z ∈ Icc a b, IntervalIntegrable (u.derivM : ℝ → ℝ) volume a z := fun z hz ↦
    (u.intervalIntegrable_derivM hab).mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hz))
  have hxy : IntervalIntegrable (u.derivM : ℝ → ℝ) volume x y :=
    (u.intervalIntegrable_derivM hab).mono_set
      (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))
  linarith [intervalIntegral.integral_add_adjacent_intervals (hint x hx) hxy]

private lemma abs_intervalIntegral_le_setIntegral_Ioo {c d x y : ℝ} (hx : x ∈ Icc c d)
    (hy : y ∈ Icc c d) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo c d) volume) :
    |∫ t in y..x, f t| ≤ ∫ t in Ioo c d, |f t| := by
  have hu : uIoc y x ⊆ Ioc c d := fun _ ht ↦
    ⟨lt_of_le_of_lt (le_min hy.1 hx.1) ht.1, le_trans ht.2 (max_le hy.2 hx.2)⟩
  refine (Real.norm_eq_abs _ ▸ intervalIntegral.norm_integral_le_integral_norm_uIoc).trans <|
    (setIntegral_mono_set ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hf.norm)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ht ↦ hu ht)).trans_eq
      (by rw [integral_Ioc_eq_integral_Ioo]; simp_rw [Real.norm_eq_abs])

private lemma exists_strictMono_zeros_derivK {a b c d : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hc : a ≤ c) (hd : d ≤ b) (w : IntervalHm a b m ℝ) {s : Fin m → ℝ} (hmono : StrictMono s)
    (hs : ∀ r, s r ∈ Icc c d) (hzero : ∀ r, w.eval (s r) = 0) :
    ∀ k < m, ∃ z : Fin (m - k) → ℝ, StrictMono z ∧ (∀ r, z r ∈ Icc c d) ∧
      ∀ r, w.derivK k (z r) = 0 := by
  have hab : a ≤ b := hc.trans ((hs ⟨0, hm⟩).1.trans ((hs ⟨0, hm⟩).2.trans hd))
  intro k; induction k with
  | zero => exact fun _ ↦ ⟨s, hmono, hs, fun r ↦ by simpa [eval_eq_derivK_zero] using hzero r⟩
  | succ k ih =>
    intro hk1; obtain ⟨z, hz_mono, hz_mem, hz_zero⟩ := ih (by omega)
    have hrolle : ∀ r : Fin (m - (k + 1)),
        ∃ ξ ∈ Ioo (z ⟨r.val, by omega⟩) (z ⟨r.val + 1, by omega⟩), w.derivK (k + 1) ξ = 0 := by
      intro r
      let r₀ : Fin (m - k) := ⟨r.val, by omega⟩; let r₁ : Fin (m - k) := ⟨r.val + 1, by omega⟩
      have hlt : z r₀ < z r₁ := hz_mono (Fin.mk_lt_mk.mpr (by omega))
      have hsub : Icc (z r₀) (z r₁) ⊆ Icc a b :=
        (Icc_subset_Icc (hz_mem r₀).1 (hz_mem r₁).2).trans (Icc_subset_Icc hc hd)
      exact exists_hasDerivAt_eq_zero hlt ((w.continuousOn_derivK hab k).mono hsub)
        (by rw [hz_zero r₀, hz_zero r₁]) fun x hx ↦ w.hasDerivAt_derivK hab hk1
          (Ioo_subset_Ioo (hsub ⟨le_rfl, hlt.le⟩).1 (hsub ⟨hlt.le, le_rfl⟩).2 hx)
    refine ⟨fun r ↦ (hrolle r).choose, fun p q hpq ↦ ?_, fun r ↦ ?_,
      fun r ↦ (hrolle r).choose_spec.2⟩
    · have hmid : z ⟨p.val + 1, by omega⟩ ≤ z ⟨q.val, by omega⟩ :=
        hz_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [(hrolle p).choose_spec.1.2, (hrolle q).choose_spec.1.1]
    · have hr := (hrolle r).choose_spec.1
      exact ⟨(hz_mem ⟨r.val, by omega⟩).1.trans hr.1.le,
        hr.2.le.trans (hz_mem ⟨r.val + 1, by omega⟩).2⟩

/-- **Pointwise Rolle zero-bound on `IntervalHm`**: if `u` vanishes at `m` strictly increasing
points in `[c, d] ⊆ [a, b]`, then
`(u(x))^2 ≤ (d - c)^{2m - 1} ∫_{c}^{d} (u^{(m)})^2` on `[c, d]`. -/
theorem eval_sq_le_of_strictMono_zeros {a b c d : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) (u : IntervalHm a b m ℝ)
    {s : Fin m → ℝ} (hmono : StrictMono s) (hs : ∀ r, s r ∈ Icc c d)
    (hzero : ∀ r, u.eval (s r) = 0) {x : ℝ} (hx : x ∈ Icc c d) :
    (u.eval x) ^ 2 ≤ (d - c) ^ (2 * m - 1) * ∫ r in Ioo c d, ((u.derivM : ℝ → ℝ) r) ^ 2 := by
  have hab : a ≤ b := hc.trans (hcd.trans hd)
  have hzeros := exists_strictMono_zeros_derivK hm hc hd u hmono hs hzero
  set Icd : ℝ := ∫ r in Ioo c d, ((u.derivM : ℝ → ℝ) r) ^ 2
  have hI_nn : 0 ≤ Icd := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have _ : IsFiniteMeasure (volume.restrict (Ioo c d)) := ⟨by simp [Real.volume_Ioo]⟩
  have hdm_l2 : MemLp (u.derivM : ℝ → ℝ) 2 (volume.restrict (Ioo c d)) :=
    (Lp.memLp u.derivM).mono_measure
      (Measure.restrict_mono ((Ioo_subset_Ioo hc hd).trans Ioo_subset_Ioc_self) le_rfl)
  have hdm_int : IntegrableOn (u.derivM : ℝ → ℝ) (Ioo c d) volume := hdm_l2.integrable one_le_two
  have hcs : ∫ r in Ioo c d, |(u.derivM : ℝ → ℝ) r| ≤ Real.sqrt (d - c) * Real.sqrt Icd := by
    have hle := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using (memLp_const 1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo c d))))
      (by simpa using hdm_l2)
    simpa [Icd, Real.volume_Ioo, max_eq_left (sub_nonneg.mpr hcd),
      Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using hle
  have hstep : ∀ n k, m - 1 - k = n → k < m → ∀ y ∈ Icc c d,
      |u.derivK k y| ≤ (d - c) ^ n * Real.sqrt (d - c) * Real.sqrt Icd := by
    intro n; induction n with
    | zero =>
      intro k hnk _ y hy; have hkm : k = m - 1 := by omega
      subst hkm; obtain ⟨z, _, hz_mem, hz_zero⟩ := hzeros (m - 1) (by omega)
      have hftc := derivK_pred_sub_eq_integral hab hm u
        (Icc_subset_Icc hc hd (hz_mem ⟨0, by omega⟩)) (Icc_subset_Icc hc hd hy)
      rw [hz_zero ⟨0, by omega⟩, sub_zero] at hftc; rw [pow_zero, one_mul, hftc]
      exact (abs_intervalIntegral_le_setIntegral_Ioo hy (hz_mem ⟨0, by omega⟩) hdm_int).trans hcs
    | succ n ih =>
      intro k hnk hk y hy; have hk1 : k + 1 < m := by omega
      obtain ⟨z, _, hz_mem, hz_zero⟩ := hzeros k hk; have hξ_cd := hz_mem ⟨0, by omega⟩
      have hftc := derivK_sub_eq_integral hab u hk1
        (Icc_subset_Icc hc hd hξ_cd) (Icc_subset_Icc hc hd hy)
      rw [hz_zero ⟨0, by omega⟩, sub_zero] at hftc
      set M : ℝ := (d - c) ^ n * Real.sqrt (d - c) * Real.sqrt Icd
      have hM_nn : 0 ≤ M := by have := sub_nonneg.mpr hcd; positivity
      have hbd : |∫ r in z ⟨0, by omega⟩..y, u.derivK (k + 1) r| ≤
          M * |y - z ⟨0, by omega⟩| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
        rw [Real.norm_eq_abs]
        exact ih (k + 1) (by omega) hk1 r (uIcc_subset_Icc hξ_cd hy (uIoc_subset_uIcc hr))
      have hyξ : |y - z ⟨0, by omega⟩| ≤ d - c :=
        abs_sub_le_iff.mpr ⟨by linarith [hy.2, hξ_cd.1], by linarith [hξ_cd.2, hy.1]⟩
      rw [hftc, pow_succ]
      exact (hbd.trans (mul_le_mul_of_nonneg_left hyξ hM_nn)).trans_eq (by dsimp [M]; ring)
  have h0 := hstep (m - 1) 0 (by omega) hm x hx; rw [← eval_eq_derivK_zero] at h0
  calc (u.eval x) ^ 2 = |u.eval x| ^ 2 := (sq_abs _).symm
    _ ≤ ((d - c) ^ (m - 1) * Real.sqrt (d - c) * Real.sqrt Icd) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h0 2
    _ = (d - c) ^ (2 * (m - 1)) * (d - c) * Icd := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hcd), Real.sq_sqrt hI_nn, ← pow_mul]
        ring
    _ = (d - c) ^ (2 * m - 1) * Icd := by
        rw [← pow_succ, show 2 * (m - 1) + 1 = 2 * m - 1 by omega]

/-- **Window Rolle--Lagrange $L^2$ inequality**: on any subinterval `[c, d] ⊆ [a, b]` containing
`m` strictly increasing nodes `s` separated by at least `δ > 0`, the squared $L^2(c, d)$ norm of `u`
is bounded by discrete node values plus `(d - c)^{2m}` times the $m$-th derivative $L^2(c, d)$
seminorm (with derivative constant `2`, independent of `δ`). -/
theorem window_eval_l2_le {a b c d δ : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hc : a ≤ c) (hcd : c < d) (hd : d ≤ b) (hδ : 0 < δ) (u : IntervalHm a b m ℝ)
    {s : Fin m → ℝ} (hmono : StrictMono s) (hs : ∀ r, s r ∈ Icc c d)
    (hgap : ∀ p q : Fin m, p < q → δ ≤ s q - s p) :
    (∫ x in Ioo c d, (u.eval x) ^ 2) ≤
      2 * (m : ℝ) * ((d - c) / δ) ^ (2 * (m - 1)) * (d - c) * (∑ r : Fin m, (u.eval (s r)) ^ 2) +
        2 * (d - c) ^ (2 * m) * ∫ x in Ioo c d, ((u.derivM : ℝ → ℝ) x) ^ 2 := by
  have hab : a ≤ b := hc.trans (hcd.le.trans hd)
  let sa : Fin m → ℝ := fun r ↦ s r - a
  have hsa_inj : Set.InjOn sa (Finset.univ : Finset (Fin m)) :=
    fun _ _ _ _ hpq ↦ hmono.injective (sub_left_inj.mp hpq)
  let P : ℝ[X] := Lagrange.interpolate Finset.univ sa (fun r ↦ u.eval (s r))
  let qPoly : IntervalHm a b m ℝ :=
    IntervalHm.ofPoly a b (fun j : Fin m ↦ (j.val.factorial : ℝ) * P.coeff j.val)
  have hq_eval : ∀ x ∈ Icc a b, qPoly.eval x = P.eval (x - a) := fun x hx ↦ by
    rw [IntervalHm.ofPoly_eval hm _ hx]; rcases eq_or_ne P 0 with hP0 | hP0
    · simp [hP0]
    · have hP_deg : P.degree < m := by
        simpa [P] using Lagrange.degree_interpolate_lt (fun r ↦ u.eval (s r)) hsa_inj
      rw [Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hP_deg),
        ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by
        have hfac : (j.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)
        simp only [smul_eq_mul]; field_simp [hfac]
  let w : IntervalHm a b m ℝ := u - qPoly
  have hw_zero : ∀ r : Fin m, w.eval (s r) = 0 := fun r ↦ by
    have hsr : s r ∈ Icc a b := Icc_subset_Icc hc hd (hs r)
    rw [IntervalHm.eval_sub u qPoly hsr, hq_eval (s r) hsr,
      show P.eval (s r - a) = u.eval (s r) from
        Lagrange.eval_interpolate_at_node (fun q ↦ u.eval (s q)) hsa_inj (Finset.mem_univ r),
      sub_self]
  have hw_dm : w.derivM = u.derivM := sub_zero u.derivM
  have hbasis_bd : ∀ (r : Fin m) {x : ℝ}, x ∈ Icc c d →
      |(Lagrange.basis Finset.univ sa r).eval (x - a)| ≤ ((d - c) / δ) ^ (m - 1) := by
    intro r x hx; rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod,
      ← show (Finset.univ.erase r).card = m - 1 by simp [Finset.card_erase_of_mem]]
    calc ∏ q ∈ Finset.univ.erase r, |(Lagrange.basisDivisor (sa r) (sa q)).eval (x - a)|
        ≤ ∏ _q ∈ Finset.univ.erase r, (d - c) / δ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun q hq ↦ ?_
          have hqr : q ≠ r := Finset.ne_of_mem_erase hq
          simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_sub, Polynomial.eval_X, sa]
          rw [show (x - a) - (s q - a) = x - s q by ring,
            show (s r - a) - (s q - a) = s r - s q by ring, abs_mul, abs_inv]
          have hden : δ ≤ |s r - s q| := by
            rcases lt_or_gt_of_ne hqr with hlt | hgt
            · rw [abs_of_pos (sub_pos.mpr (hmono hlt))]; exact hgap q r hlt
            · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hmono hgt))]; exact hgap r q hgt
          have hnum : |x - s q| ≤ d - c :=
            abs_sub_le_iff.mpr ⟨by linarith [hx.2, (hs q).1], by linarith [(hs q).2, hx.1]⟩
          exact (mul_le_mul (inv_anti₀ hδ hden) hnum (abs_nonneg _)
            (inv_nonneg.mpr hδ.le)).trans_eq (by ring)
      _ = ((d - c) / δ) ^ (Finset.univ.erase r).card := Finset.prod_const _
  set C_q : ℝ := (m : ℝ) * ((d - c) / δ) ^ (2 * (m - 1)) * ∑ r : Fin m, (u.eval (s r)) ^ 2
  set C_w : ℝ := (d - c) ^ (2 * m - 1) * ∫ r in Ioo c d, ((u.derivM : ℝ → ℝ) r) ^ 2
  have hpt : ∀ x ∈ Ioo c d, (u.eval x) ^ 2 ≤ 2 * C_q + 2 * C_w := fun x hx ↦ by
    have hx_cd := Ioo_subset_Icc_self hx; have hx_ab := Icc_subset_Icc hc hd hx_cd
    have hw_x := eval_sq_le_of_strictMono_zeros hm hc hcd.le hd w hmono hs hw_zero hx_cd
    rw [hw_dm] at hw_x
    have hq_x : (qPoly.eval x) ^ 2 ≤ C_q := by
      rw [hq_eval x hx_ab]; dsimp [P]; rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      calc (∑ r : Fin m, u.eval (s r) * (Lagrange.basis Finset.univ sa r).eval (x - a)) ^ 2
          ≤ (∑ _r : Fin m, (1 : ℝ) ^ 2) *
              ∑ r : Fin m, (u.eval (s r) * (Lagrange.basis Finset.univ sa r).eval (x - a)) ^ 2 := by
            simpa only [one_mul] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
              (fun _ ↦ (1 : ℝ))
              (fun r ↦ u.eval (s r) * (Lagrange.basis Finset.univ sa r).eval (x - a))
        _ ≤ (m : ℝ) * ∑ r : Fin m, (u.eval (s r)) ^ 2 * (((d - c) / δ) ^ (m - 1)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [one_pow, mul_one]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (Nat.cast_nonneg m)
            rw [mul_pow, ← sq_abs ((Lagrange.basis Finset.univ sa r).eval (x - a))]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hbasis_bd r hx_cd) 2) (sq_nonneg _)
        _ = C_q := by dsimp [C_q]; rw [← Finset.sum_mul, ← pow_mul]; ring
    have heq : u.eval x = qPoly.eval x + w.eval x := by
      dsimp [w]; rw [IntervalHm.eval_sub u qPoly hx_ab]; ring
    have hw_x' : (w.eval x) ^ 2 ≤ C_w := hw_x
    have hsq_sum : (qPoly.eval x + w.eval x) ^ 2 ≤ 2 * (qPoly.eval x) ^ 2 + 2 * (w.eval x) ^ 2 := by
      nlinarith [sq_nonneg (qPoly.eval x - w.eval x)]
    rw [heq]; linarith
  have hint : IntegrableOn (fun x ↦ (u.eval x) ^ 2) (Ioo c d) volume :=
    (((u.continuousOn_eval hab).pow 2).mono (Icc_subset_Icc hc hd)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hmono_int := setIntegral_mono_on hint
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    measurableSet_Ioo hpt
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_pos.mpr hcd).le] at hmono_int
  calc (∫ x in Ioo c d, (u.eval x) ^ 2) ≤ (d - c) * (2 * C_q + 2 * C_w) := hmono_int
    _ = 2 * (m : ℝ) * ((d - c) / δ) ^ (2 * (m - 1)) * (d - c) *
          (∑ r : Fin m, (u.eval (s r)) ^ 2) + 2 * ((d - c) * (d - c) ^ (2 * m - 1)) *
          ∫ x in Ioo c d, ((u.derivM : ℝ → ℝ) x) ^ 2 := by dsimp [C_q, C_w]; ring
    _ = _ := by rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]

private lemma sum_intervalIntegral_adjacent {g : ℝ → ℝ} : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
    (∀ p q : Fin (k + 1), p ≤ q → IntervalIntegrable g volume (f p) (f q)) →
    (∑ j : Fin k, ∫ x in f j.castSucc..f j.succ, g x) = ∫ x in f 0..f (Fin.last k), g x
  | 0, _, _ => by simp [Fin.last]
  | k + 1, f, hfi => by
    rw [Fin.sum_univ_castSucc]
    have hsub := sum_intervalIntegral_adjacent k (fun j ↦ f j.castSucc)
      (fun p q h ↦ hfi p.castSucc q.castSucc h)
    simp only [Fin.castSucc_zero] at hsub
    rw [show (∑ i : Fin k, ∫ x in f i.castSucc.castSucc..f i.castSucc.succ, g x) =
        ∑ j : Fin k, ∫ x in f j.castSucc.castSucc..f j.succ.castSucc, g x from
        Finset.sum_congr rfl fun _ _ ↦ rfl, hsub, Fin.succ_last]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hfi 0 (Fin.last k).castSucc (Fin.zero_le _))
      (hfi (Fin.last k).castSucc (Fin.last (k + 1)) (Fin.le_last _))

private lemma sum_setIntegral_Ioo_adjacent {N : ℕ} {e : Fin (N + 1) → ℝ} (he : Monotone e)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo (e 0) (e (Fin.last N))) volume) :
    (∑ k : Fin N, ∫ x in Ioo (e k.castSucc) (e k.succ), g x) =
      ∫ x in Ioo (e 0) (e (Fin.last N)), g x := by
  have hii : ∀ p q : Fin (N + 1), p ≤ q → IntervalIntegrable g volume (e p) (e q) :=
    fun p q hpq ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le (he hpq)).mpr
      (hg.mono_set (Ioo_subset_Ioo (he (Fin.zero_le p)) (he (Fin.le_last q))))
  have h1 := sum_intervalIntegral_adjacent N e hii
  rw [intervalIntegral.integral_of_le (he (Fin.zero_le _)), integral_Ioc_eq_integral_Ioo] at h1
  rw [← h1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_of_le (he k.castSucc_le_succ), integral_Ioc_eq_integral_Ioo]

private lemma extKnot_gap_telescope {n : ℕ} (a b : ℝ) (t : Fin n → ℝ) (k : ℕ) :
    ∀ q (hq : k + q ≤ n + 1),
      extKnot a b t ⟨k + q, by omega⟩ - extKnot a b t ⟨k, by omega⟩ ≤
        (q : ℝ) * knotDeltaMax a b t
  | 0, _ => by simp
  | q + 1, hq => by
    have hgap := extKnot_gap_le_knotDeltaMax a b t ⟨k + q, by omega⟩
    have hprev := extKnot_gap_telescope a b t k q (by omega)
    rw [show extKnot a b t (⟨k + q, by omega⟩ : Fin (n + 1)).succ =
        extKnot a b t ⟨k + (q + 1), by omega⟩ from congrArg _ (Fin.ext (by simp; omega)),
      show extKnot a b t (⟨k + q, by omega⟩ : Fin (n + 1)).castSucc =
        extKnot a b t ⟨k + q, by omega⟩ from rfl] at hgap
    push_cast; linarith

/-- **Global discrete-to-continuous $L^2$ bound on `IntervalHm`**: for `m ≤ n` and `2 ≤ n`
strictly increasing knots in `[a, b]`, `derivL2Sq 0 u` is controlled by the normalized knot sum
and `knotDeltaMax a b t ^ (2 * m) * derivL2Sq m u`. -/
theorem global_eval_l2_le {a b : ℝ} {m n : ℕ} (hab : a < b) (hm : 1 ≤ m)
    (hm_le : m ≤ n) (hn2 : 2 ≤ n) {t : Fin n → ℝ} (hmono : StrictMono t)
    (ht : ∀ i, t i ∈ Icc a b) (u : IntervalHm a b m ℝ) :
    derivL2Sq 0 u ≤
      2 * (m : ℝ) ^ 2 * (m + 1 : ℝ) ^ (2 * m - 1) *
        (knotDeltaMax a b t / knotDeltaMin t) ^ (2 * (m - 1)) *
        ((n : ℝ) * knotDeltaMax a b t) * ((1 / (n : ℝ)) * ∑ i : Fin n, (u.eval (t i)) ^ 2) +
        2 * (m + 1 : ℝ) ^ (2 * m + 1) * knotDeltaMax a b t ^ (2 * m) * derivL2Sq m u := by
  have hext_mono := monotone_extKnot hab.le hmono.monotone ht
  have hd_min := knotDeltaMin_pos hn2 hmono; have hd_max := knotDeltaMax_pos hab t
  set Δmax := knotDeltaMax a b t; set Δmin := knotDeltaMin t
  let pIdx : Fin (n - m + 2) → Fin (n + 2) := fun j ↦
    ⟨if j.val = 0 then 0 else j.val + m, by have hj := j.isLt; split_ifs <;> omega⟩
  let p : Fin (n - m + 2) → ℝ := fun j ↦ extKnot a b t (pIdx j)
  have hp_mono : Monotone p := fun i j hij ↦
    hext_mono (Fin.mk_le_mk.mpr (by have : i.val ≤ j.val := hij; split_ifs <;> omega))
  have hp0 : p 0 = a := by simp [p, pIdx]
  have hplast : p (Fin.last (n - m + 1)) = b := by
    have hidx : (pIdx (Fin.last (n - m + 1))).val = n + 1 := by simp [pIdx, Fin.last]; omega
    exact (congrArg (extKnot a b t) (Fin.ext hidx)).trans (extKnot_last a b t)
  let c : Fin (n - m + 1) → ℝ := fun k ↦ extKnot a b t ⟨k.val, by have := k.isLt; omega⟩
  let d : Fin (n - m + 1) → ℝ := fun k ↦ extKnot a b t ⟨k.val + m + 1, by have := k.isLt; omega⟩
  have hcd_lt : ∀ k : Fin (n - m + 1), c k < d k := fun k ↦ by
    have hk : k.val ≤ n - m := Nat.le_of_lt_succ k.isLt
    let i0 : ℕ := if k.val < n - 1 then k.val else n - 2
    have hi0 : i0 + 1 < n := by dsimp [i0]; split_ifs <;> omega
    have h1 : c k ≤ t ⟨i0, by omega⟩ := by
      rw [← extKnot_succ a b t ⟨i0, by omega⟩]
      exact hext_mono (Fin.mk_le_mk.mpr (by dsimp [i0]; split_ifs <;> omega))
    have h2 : t ⟨i0 + 1, hi0⟩ ≤ d k := by
      rw [← extKnot_succ a b t ⟨i0 + 1, hi0⟩]
      exact hext_mono (Fin.mk_le_mk.mpr (by dsimp [i0]; split_ifs <;> omega))
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le (hmono (Fin.mk_lt_mk.mpr (by omega))) h2)
  have hcd_len : ∀ k : Fin (n - m + 1), d k - c k ≤ (m + 1 : ℝ) * Δmax := fun k ↦ by
    have hk : k.val ≤ n - m := Nat.le_of_lt_succ k.isLt
    simpa [c, d, add_assoc] using extKnot_gap_telescope a b t k.val (m + 1) (by omega)
  let g_eval : ℝ → ℝ := fun x ↦ (u.eval x) ^ 2
  let g_dm : ℝ → ℝ := fun x ↦ ((u.derivM : ℝ → ℝ) x) ^ 2
  have hg_dm_int : IntegrableOn g_dm (Ioo a b) volume := by
    have _ : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact (integrableOn_Ioc_iff_integrableOn_Ioo).mp
      ((memLp_two_iff_integrable_sq (Lp.memLp u.derivM).aestronglyMeasurable).mp
        (Lp.memLp u.derivM))
  set K_d : ℝ := 2 * (m : ℝ) * (m + 1 : ℝ) ^ (2 * m - 1) * (Δmax / Δmin) ^ (2 * (m - 1)) * Δmax
  set K_m : ℝ := 2 * (m + 1 : ℝ) ^ (2 * m) * Δmax ^ (2 * m)
  have hwin : ∀ k : Fin (n - m + 1), (∫ x in Ioo (p k.castSucc) (p k.succ), g_eval x) ≤
      K_d * (∑ r : Fin m, (u.eval (t ⟨k.val + r.val, by have := k.isLt; omega⟩)) ^ 2) +
        K_m * ∫ x in Ioo (c k) (d k), g_dm x := fun k ↦ by
    have hk : k.val ≤ n - m := Nat.le_of_lt_succ k.isLt
    have hca : a ≤ c k := hext_mono (Fin.zero_le _)
    have hdb : d k ≤ b := by
      simpa using hext_mono (show (⟨k.val + m + 1, by omega⟩ : Fin (n + 2)) ≤ ⟨n + 1, by omega⟩ from
        Fin.mk_le_mk.mpr (by omega))
    have hsub : Ioo (p k.castSucc) (p k.succ) ⊆ Ioo (c k) (d k) := Ioo_subset_Ioo
      (hext_mono (Fin.mk_le_mk.mpr (by dsimp [pIdx]; split_ifs <;> omega)))
      (hext_mono (Fin.mk_le_mk.mpr (by
        dsimp [pIdx]; change (if k.val + 1 = 0 then 0 else k.val + 1 + m) ≤ k.val + m + 1
        split_ifs <;> omega)))
    have hI_le := setIntegral_mono_set
      ((ContinuousOn.integrableOn_Icc (μ := volume) ((u.continuousOn_eval hab.le).pow 2)).mono_set
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc hca hdb)))
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hx ↦ hsub hx)
    have hlen := hcd_len k; have hlen_pos := sub_pos.mpr (hcd_lt k)
    have hd1 : 2 * (m : ℝ) * ((d k - c k) / Δmin) ^ (2 * (m - 1)) * (d k - c k) ≤ K_d := by
      have hrat : ((d k - c k) / Δmin) ^ (2 * (m - 1)) ≤
          (m + 1 : ℝ) ^ (2 * (m - 1)) * (Δmax / Δmin) ^ (2 * (m - 1)) := by
        calc _ ≤ (((m + 1 : ℝ) * Δmax) / Δmin) ^ (2 * (m - 1)) :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlen hd_min.le) _
          _ = _ := by rw [mul_div_assoc, mul_pow]
      calc _ ≤ 2 * (m : ℝ) * ((m + 1 : ℝ) ^ (2 * (m - 1)) * (Δmax / Δmin) ^ (2 * (m - 1))) *
              ((m + 1 : ℝ) * Δmax) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrat (by positivity)) hlen hlen_pos.le
              (by positivity)
        _ = K_d := by
            dsimp [K_d]; rw [show ((m : ℝ) + 1) ^ (2 * m - 1) =
              ((m : ℝ) + 1) ^ (2 * (m - 1)) * ((m : ℝ) + 1) from by
              rw [← pow_succ, show 2 * (m - 1) + 1 = 2 * m - 1 by omega]]; ring
    have hd2 : 2 * (d k - c k) ^ (2 * m) ≤ K_m :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlen_pos.le hlen _) (by norm_num)).trans_eq
        (by dsimp [K_m]; rw [mul_pow]; ring)
    refine hI_le.trans <| (window_eval_l2_le hm hca (hcd_lt k) hdb hd_min u
      (fun r₁ r₂ hr ↦ hmono (Fin.mk_lt_mk.mpr (by omega))) (fun r ↦ ?_)
      (fun r₁ r₂ hr ↦ knotDeltaMin_le_sub hn2 hmono.monotone
        (Fin.mk_lt_mk.mpr (by omega)))).trans <|
      add_le_add (mul_le_mul_of_nonneg_right hd1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_le_mul_of_nonneg_right hd2
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
    rw [← extKnot_succ a b t ⟨k.val + r.val, by omega⟩]
    exact ⟨hext_mono (Fin.mk_le_mk.mpr (by change k.val ≤ k.val + r.val + 1; omega)),
      hext_mono (Fin.mk_le_mk.mpr (by change k.val + r.val + 1 ≤ k.val + m + 1; omega))⟩
  have hLHS : derivL2Sq 0 u =
      ∑ k : Fin (n - m + 1), ∫ x in Ioo (p k.castSucc) (p k.succ), g_eval x := by
    rw [derivL2Sq_zero_eq hm]
    have hsum := sum_setIntegral_Ioo_adjacent hp_mono (g := g_eval) (by
      rw [hp0, hplast]; exact ((u.continuousOn_eval hab.le).pow 2).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
    rw [hp0, hplast] at hsum; exact hsum.symm
  have hsum_data :
      (∑ k : Fin (n - m + 1),
        ∑ r : Fin m, (u.eval (t ⟨k.val + r.val, by have := k.isLt; omega⟩)) ^ 2) ≤
      (m : ℝ) * ∑ i : Fin n, (u.eval (t i)) ^ 2 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun r _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    let emb : Fin (n - m + 1) ↪ Fin n := ⟨fun k ↦ ⟨k.val + r.val, by have := k.isLt; omega⟩,
      fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    rw [show (∑ k : Fin (n - m + 1), (u.eval (t ⟨k.val + r.val, by have := k.isLt; omega⟩)) ^ 2) =
        ∑ i ∈ Finset.univ.map emb, (u.eval (t i)) ^ 2 by rw [Finset.sum_map]; rfl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hsum_dm : (∑ k : Fin (n - m + 1), ∫ x in Ioo (c k) (d k), g_dm x) ≤
      (m + 1 : ℝ) * derivL2Sq m u := by
    have hsplit : ∀ k : Fin (n - m + 1), (∫ x in Ioo (c k) (d k), g_dm x) =
        ∑ q : Fin (m + 1), ∫ x in Ioo (extKnot a b t ⟨k.val + q.val, by have := k.isLt; omega⟩)
          (extKnot a b t ⟨k.val + q.val + 1, by have := k.isLt; omega⟩), g_dm x := fun k ↦ by
      have hk : k.val ≤ n - m := Nat.le_of_lt_succ k.isLt
      let ek : Fin (m + 2) → ℝ := fun q ↦ extKnot a b t ⟨k.val + q.val, by omega⟩
      have hl : ek (Fin.last (m + 1)) = d k :=
        congrArg (extKnot a b t) (Fin.ext (by simp [Fin.last]; omega))
      have h1 := sum_setIntegral_Ioo_adjacent (e := ek)
        (fun _ _ hq ↦ hext_mono (Fin.mk_le_mk.mpr (by simp; omega))) (g := g_dm)
        (by
          change IntegrableOn g_dm (Ioo (c k) (ek (Fin.last (m + 1)))) volume; rw [hl]
          exact hg_dm_int.mono_set (Ioo_subset_Ioo (hext_mono (Fin.zero_le _)) (by
            simpa using hext_mono
              (show (⟨k.val + m + 1, by omega⟩ : Fin (n + 2)) ≤ ⟨n + 1, by omega⟩
                from Fin.mk_le_mk.mpr (by omega)))))
      rw [show ek 0 = c k from rfl, hl] at h1; exact h1.symm
    simp_rw [hsplit]; rw [Finset.sum_comm]
    have hfull : (∑ j : Fin (n + 1),
        ∫ x in Ioo (extKnot a b t j.castSucc) (extKnot a b t j.succ), g_dm x) = derivL2Sq m u := by
      rw [derivL2Sq_self_eq_integral]
      simpa [Fin.last] using sum_setIntegral_Ioo_adjacent hext_mono (g := g_dm)
        (by simpa [Fin.last] using hg_dm_int)
    have hconst : (∑ _q : Fin (m + 1), derivL2Sq m u) = (m + 1 : ℝ) * derivL2Sq m u := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
    refine (Finset.sum_le_sum fun q _ ↦ ?_).trans_eq hconst
    let emb : Fin (n - m + 1) ↪ Fin (n + 1) :=
      ⟨fun k ↦ ⟨k.val + q.val, by have := k.isLt; omega⟩,
        fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    rw [← hfull, show (∑ k : Fin (n - m + 1),
        ∫ x in Ioo (extKnot a b t ⟨k.val + q.val, by have := k.isLt; omega⟩)
          (extKnot a b t ⟨k.val + q.val + 1, by have := k.isLt; omega⟩), g_dm x) =
        ∑ j ∈ Finset.univ.map emb,
          ∫ x in Ioo (extKnot a b t j.castSucc) (extKnot a b t j.succ), g_dm x by
      rw [Finset.sum_map]; rfl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [hLHS]
  calc _ ≤ ∑ k : Fin (n - m + 1),
          (K_d * (∑ r : Fin m, (u.eval (t ⟨k.val + r.val, by have := k.isLt; omega⟩)) ^ 2) +
            K_m * ∫ x in Ioo (c k) (d k), g_dm x) := Finset.sum_le_sum fun k _ ↦ hwin k
    _ = K_d * (∑ k : Fin (n - m + 1),
            ∑ r : Fin m, (u.eval (t ⟨k.val + r.val, by have := k.isLt; omega⟩)) ^ 2) +
          K_m * ∑ k : Fin (n - m + 1), ∫ x in Ioo (c k) (d k), g_dm x := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ K_d * ((m : ℝ) * ∑ i : Fin n, (u.eval (t i)) ^ 2) +
          K_m * ((m + 1 : ℝ) * derivL2Sq m u) :=
        add_le_add (mul_le_mul_of_nonneg_left hsum_data (by positivity))
          (mul_le_mul_of_nonneg_left hsum_dm (by positivity))
    _ = _ := by
        dsimp [K_d, K_m, Δmax, Δmin]
        rw [show ((m : ℝ) + 1) ^ (2 * m + 1) = ((m : ℝ) + 1) ^ (2 * m) * ((m : ℝ) + 1) from
          pow_succ _ _]
        field_simp [hn_ne]

private lemma step_l2_deriv_interp {a b ℓ : ℝ} (hab : a < b) (hℓ_pos : 0 < ℓ)
    (hℓ_le : ℓ ≤ b - a) {v v' v'' : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Icc a b)) (hv'_cont : ContinuousOn v' (Icc a b))
    (hv''_l2 : MemLp v'' 2 (volume.restrict (Ioo a b)))
    (hftc0 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, v y - v x = ∫ t in x..y, v' t)
    (hftc1 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, v' y - v' x = ∫ t in x..y, v'' t) :
    (∫ x in Ioo a b, (v' x) ^ 2) ≤
      1026 * ((ℓ⁻¹) ^ 2 * (∫ x in Ioo a b, (v x) ^ 2) + ℓ ^ 2 * ∫ x in Ioo a b, (v'' x) ^ 2) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  set I0 := ∫ x in Ioo a b, (v x) ^ 2; set I1 := ∫ x in Ioo a b, (v' x) ^ 2
  set I2 := ∫ x in Ioo a b, (v'' x) ^ 2
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hv_l2 := hv_cont.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self 2
  have hv'_l2 := hv'_cont.memLp_restrict_of_subset_isCompact (μ := volume) isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self 2
  have hend_gen : ∀ {h h' : ℝ → ℝ}, ContinuousOn h (Icc a b) →
      MemLp h' 2 (volume.restrict (Ioo a b)) →
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, h y - h x = ∫ t in x..y, h' t) →
      ∀ {c d x : ℝ}, a ≤ c → c < d → d ≤ b → x ∈ Icc c d →
      (h x) ^ 2 ≤
        2 * (d - c)⁻¹ * (∫ t in Ioo a b, (h t) ^ 2) + (d - c) * ∫ t in Ioo a b, (h' t) ^ 2 := by
    intro h h' hh_c hh'_m hh_ftc c d x hc hcd hd hx_cd
    have hsub := Ioo_subset_Ioo hc hd
    have hsq := MeasureTheory.leoni_scalar_sq_le_avg_add_two_sqrt hcd
      (hh_c.mono (Icc_subset_Icc hc hd)) (hh'_m.mono_measure (Measure.restrict_mono hsub le_rfl))
      (fun p hp q hq ↦ hh_ftc p (Icc_subset_Icc hc hd hp) q (Icc_subset_Icc hc hd hq)) hx_cd
    set Jh := ∫ t in Ioo c d, (h t) ^ 2; set Jh' := ∫ t in Ioo c d, (h' t) ^ 2
    have hJh : 0 ≤ Jh := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hJh' : 0 ≤ Jh' := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hδ : 0 < d - c := sub_pos.mpr hcd
    have hamgm : 2 * Real.sqrt Jh * Real.sqrt Jh' ≤ (d - c)⁻¹ * Jh + (d - c) * Jh' := by
      have hsq_d :
          0 ≤ (Real.sqrt (d - c)⁻¹ * Real.sqrt Jh - Real.sqrt (d - c) * Real.sqrt Jh') ^ 2 :=
        sq_nonneg _
      have hp : Real.sqrt (d - c)⁻¹ * Real.sqrt (d - c) = 1 := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr hδ.le), inv_mul_cancel₀ hδ.ne', Real.sqrt_one]
      have hexp : (Real.sqrt (d - c)⁻¹ * Real.sqrt Jh - Real.sqrt (d - c) * Real.sqrt Jh') ^ 2 =
          (d - c)⁻¹ * Jh + (d - c) * Jh' - 2 * Real.sqrt Jh * Real.sqrt Jh' := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hδ.le), Real.sq_sqrt hJh,
          Real.sq_sqrt hδ.le, Real.sq_sqrt hJh']
        calc _ = (d - c)⁻¹ * Jh - 2 * (Real.sqrt (d - c)⁻¹ * Real.sqrt (d - c)) *
              (Real.sqrt Jh * Real.sqrt Jh') + (d - c) * Jh' := by ring
          _ = _ := by rw [hp]; ring
      linarith
    have hh_sq_int : IntegrableOn (fun t ↦ (h t) ^ 2) (Ioo a b) volume :=
      (ContinuousOn.integrableOn_Icc (μ := volume) (hh_c.pow 2)).mono_set Ioo_subset_Icc_self
    have hIh_le := mul_le_mul_of_nonneg_left (setIntegral_mono_set hh_sq_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ ht ↦ hsub ht))
      (by positivity : 0 ≤ 2 * (d - c)⁻¹)
    have hIh'_le := mul_le_mul_of_nonneg_left (setIntegral_mono_set
      ((memLp_two_iff_integrable_sq hh'_m.aestronglyMeasurable).mp hh'_m)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ ht ↦ hsub ht)) hδ.le
    change (h x) ^ 2 ≤ (d - c)⁻¹ * Jh + 2 * Real.sqrt Jh * Real.sqrt Jh' at hsq
    change 2 * (d - c)⁻¹ * Jh ≤ 2 * (d - c)⁻¹ * ∫ t in Ioo a b, (h t) ^ 2 at hIh_le
    change (d - c) * Jh' ≤ (d - c) * ∫ t in Ioo a b, (h' t) ^ 2 at hIh'_le
    linarith
  have hend : ∀ {h h' : ℝ → ℝ}, ContinuousOn h (Icc a b) → MemLp h' 2 (volume.restrict (Ioo a b)) →
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, h y - h x = ∫ t in x..y, h' t) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ b - a → ∀ {x : ℝ}, x = a ∨ x = b →
      (h x) ^ 2 ≤ 2 * δ⁻¹ * (∫ t in Ioo a b, (h t) ^ 2) + δ * ∫ t in Ioo a b, (h' t) ^ 2 := by
    intro h h' hh_c hh'_m hh_ftc δ hδ_pos hδ_le x hx
    rcases hx with rfl | rfl
    · simpa [add_sub_cancel_left] using hend_gen hh_c hh'_m hh_ftc (c := x) (d := x + δ)
        le_rfl (by linarith) (by linarith) ⟨le_rfl, (by linarith : x ≤ x + δ)⟩
    · simpa [sub_sub_cancel] using hend_gen hh_c hh'_m hh_ftc (c := x - δ) (d := x)
        (by linarith) (by linarith) le_rfl ⟨by linarith, le_rfl⟩
  have hva := hend hv_cont hv'_l2 hftc0 (by positivity : 0 < ℓ / 16) (by linarith) (Or.inl rfl)
  have hvb := hend hv_cont hv'_l2 hftc0 (by positivity : 0 < ℓ / 16) (by linarith) (Or.inr rfl)
  have hv'a := hend hv'_cont hv''_l2 hftc1 hℓ_pos hℓ_le (Or.inl rfl)
  have hv'b := hend hv'_cont hv''_l2 hftc1 hℓ_pos hℓ_le (Or.inr rfl)
  have hbnd : ∀ x, x = a ∨ x = b →
      |v x * v' x| ≤ 128 * (ℓ⁻¹) ^ 2 * I0 + (3 / 8 : ℝ) * I1 + (1 / 16 : ℝ) * ℓ ^ 2 * I2 := by
    intro x hx
    have hvx : (v x) ^ 2 ≤ 2 * (ℓ / 16)⁻¹ * I0 + (ℓ / 16) * I1 := by
      rcases hx with rfl | rfl <;> assumption
    have hv'x : (v' x) ^ 2 ≤ 2 * ℓ⁻¹ * I1 + ℓ * I2 := by rcases hx with rfl | rfl <;> assumption
    have hyoung : |v x * v' x| ≤ 4 * ℓ⁻¹ * (v x) ^ 2 + (ℓ / 16) * (v' x) ^ 2 := by
      rw [abs_mul]
      have h1 : 0 ≤ (2 * Real.sqrt ℓ⁻¹ * |v x| - (1 / 4 : ℝ) * Real.sqrt ℓ * |v' x|) ^ 2 :=
        sq_nonneg _
      have hp : Real.sqrt ℓ⁻¹ * Real.sqrt ℓ = 1 := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr hℓ_pos.le), inv_mul_cancel₀ hℓ_pos.ne', Real.sqrt_one]
      have hexp : (2 * Real.sqrt ℓ⁻¹ * |v x| - (1 / 4 : ℝ) * Real.sqrt ℓ * |v' x|) ^ 2 =
          4 * ℓ⁻¹ * (v x) ^ 2 + (1 / 16 : ℝ) * ℓ * (v' x) ^ 2 - |v x| * |v' x| := by
        rw [sub_sq, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hℓ_pos.le),
          Real.sq_sqrt hℓ_pos.le, sq_abs, sq_abs]
        calc _ = 4 * ℓ⁻¹ * (v x) ^ 2 - (Real.sqrt ℓ⁻¹ * Real.sqrt ℓ) * (|v x| * |v' x|) +
              (1 / 16 : ℝ) * ℓ * (v' x) ^ 2 := by ring
          _ = _ := by rw [hp]; ring
      linarith
    have := mul_le_mul_of_nonneg_left hvx (by positivity : 0 ≤ 4 * ℓ⁻¹)
    have := mul_le_mul_of_nonneg_left hv'x (by positivity : 0 ≤ ℓ / 16)
    have halg1 : 4 * ℓ⁻¹ * (2 * (ℓ / 16)⁻¹ * I0 + (ℓ / 16) * I1) =
        128 * (ℓ⁻¹) ^ 2 * I0 + (1 / 4 : ℝ) * I1 := by field_simp [hℓ_pos.ne']; ring
    have halg2 : (ℓ / 16) * (2 * ℓ⁻¹ * I1 + ℓ * I2) =
        (1 / 8 : ℝ) * I1 + (1 / 16 : ℝ) * ℓ ^ 2 * I2 := by field_simp [hℓ_pos.ne']; ring
    linarith
  have hv'_ii :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr (hv'_l2.integrable one_le_two)
  have hv''_ii :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr (hv''_l2.integrable one_le_two)
  have hac_mk : ∀ {h h' : ℝ → ℝ}, (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, h y - h x = ∫ t in x..y, h' t) →
      IntervalIntegrable h' volume a b →
      AbsolutelyContinuousOnInterval h a b ∧ ∀ᵐ t, t ∈ uIoc a b → HasDerivAt h (h' t) t := by
    intro h h' hftc hii
    refine ⟨(((LipschitzWith.const (h a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr fun t ht ↦ by
        simp only [Pi.add_apply]; rw [← hftc a ⟨le_rfl, hab.le⟩ t (uIcc_of_le hab.le ▸ ht),
          add_sub_cancel], ?_⟩
    filter_upwards [hii.ae_hasDerivAt_integral, volume.ae_ne b] with t ht htb hmem
    have htIoc : t ∈ Ioc a b := uIoc_of_le hab.le ▸ hmem
    refine ((ht (uIoc_subset_uIcc hmem) a left_mem_uIcc).const_add (h a)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htIoc.1 (lt_of_le_of_ne htIoc.2 htb)] with s hs
    rw [← hftc a ⟨le_rfl, hab.le⟩ s (Ioo_subset_Icc_self hs), add_sub_cancel]
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (hac_mk hftc0 hv'_ii).1 (hac_mk hftc1 hv''_ii).1 (hac_mk hftc0 hv'_ii).2
    (hac_mk hftc1 hv''_ii).2
  have hI1_eq : I1 = (v b * v' b - v a * v' a) - ∫ t in a..b, v t * v'' t := by
    have : (∫ t in a..b, v' t * v' t) = I1 := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
      simp_rw [← sq]; rfl
    linarith
  have hcs_int :
      |∫ t in a..b, v t * v'' t| ≤ (1 / 2 : ℝ) * (ℓ⁻¹) ^ 2 * I0 + (1 / 2 : ℝ) * ℓ ^ 2 * I2 := by
    have h1 := abs_intervalIntegral_le_setIntegral_Ioo ⟨hab.le, le_rfl⟩ ⟨le_rfl, hab.le⟩
      ((hv_l2.mul hv''_l2).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 1))
    have h2 : ∫ t in Ioo a b, |v t * v'' t| ≤ Real.sqrt I0 * Real.sqrt I2 := by
      have hle := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using hv_l2) (by simpa using hv''_l2)
      simpa [I0, I2, Real.norm_eq_abs, abs_mul, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using hle
    have h3 :
        Real.sqrt I0 * Real.sqrt I2 ≤ (1 / 2 : ℝ) * (ℓ⁻¹) ^ 2 * I0 + (1 / 2 : ℝ) * ℓ ^ 2 * I2 := by
      have hsq := sq_nonneg (ℓ⁻¹ * Real.sqrt I0 - ℓ * Real.sqrt I2)
      have hp : ℓ⁻¹ * ℓ = 1 := inv_mul_cancel₀ hℓ_pos.ne'
      have hexp : (ℓ⁻¹ * Real.sqrt I0 - ℓ * Real.sqrt I2) ^ 2 =
          (ℓ⁻¹) ^ 2 * I0 + ℓ ^ 2 * I2 - 2 * (Real.sqrt I0 * Real.sqrt I2) := by
        rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hI0_nn, Real.sq_sqrt hI2_nn]
        calc _ = (ℓ⁻¹) ^ 2 * I0 - 2 * (ℓ⁻¹ * ℓ) * (Real.sqrt I0 * Real.sqrt I2) + ℓ ^ 2 * I2 := by
              ring
          _ = _ := by rw [hp]; ring
      linarith
    exact (h1.trans h2).trans h3
  have hba := hbnd a (Or.inl rfl); have hbb := hbnd b (Or.inr rfl)
  have htri : I1 ≤ |v b * v' b| + |v a * v' a| + |∫ t in a..b, v t * v'' t| := by
    rw [hI1_eq]; linarith [le_abs_self (v b * v' b), neg_le_abs (v a * v' a),
      neg_le_abs (∫ t in a..b, v t * v'' t)]
  nlinarith

/-- Recursive Gagliardo--Nirenberg $L^2$ derivative interpolation constant on `IntervalHm`. -/
def interpConst : ℕ → ℕ → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | m + 2, j =>
    let K := interpConst (m + 1) m
    let η := (1 + 2052 * K)⁻¹
    let Ctop := 2052 * K * (η⁻¹) ^ (2 * m)
    if j = 0 ∨ j = m + 2 then 1 else if j = m + 1 then Ctop else interpConst (m + 1) j * (1 + Ctop)

private lemma interpConst_ge_one (m j : ℕ) : 1 ≤ interpConst m j := by
  induction m generalizing j with
  | zero => simp [interpConst]
  | succ m ih =>
    cases m with
    | zero => simp [interpConst]
    | succ m =>
      simp only [interpConst]
      have hK := ih m
      have hη_inv : 1 ≤ ((1 + 2052 * interpConst (m + 1) m)⁻¹)⁻¹ := by rw [inv_inv]; linarith
      have hCtop : 1 ≤ 2052 * interpConst (m + 1) m *
          (((1 + 2052 * interpConst (m + 1) m)⁻¹)⁻¹) ^ (2 * m) :=
        by nlinarith [one_le_pow₀ (n := 2 * m) hη_inv]
      split_ifs <;> [exact le_rfl; exact hCtop; nlinarith [ih j]]

private lemma seq_interp_le {L : ℝ} {I : ℕ → ℝ} (hI : ∀ k, 0 ≤ I k) (M : ℕ)
    (hstep : ∀ k, k + 2 ≤ M → ∀ δ, 0 < δ → δ ≤ L →
      I (k + 1) ≤ 1026 * ((δ⁻¹) ^ 2 * I k + δ ^ 2 * I (k + 2))) :
    ∀ j ≤ M, ∀ ℓ, 0 < ℓ → ℓ ≤ L →
      I j ≤ interpConst M j * ((ℓ⁻¹) ^ (2 * j) * I 0 + ℓ ^ (2 * (M - j)) * I M) := by
  induction M with
  | zero =>
    intro j hj ℓ _ _; have : j = 0 := by omega
    subst this; simp [interpConst]; linarith [hI 0]
  | succ M ih =>
    cases M with
    | zero =>
      intro j hj ℓ hℓ _; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [interpConst, zero_add, mul_zero, pow_zero, one_mul, tsub_zero, mul_one]
        exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg ℓ) (hI 1))
      · simp only [interpConst, zero_add, mul_one, inv_pow, tsub_self, mul_zero, pow_zero, one_mul]
        exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr (sq_nonneg ℓ)) (hI 0))
    | succ m =>
      have ih' := ih (fun k hk ↦ hstep k (by omega))
      set K := interpConst (m + 1) m; have hK1 := interpConst_ge_one (m + 1) m
      set η := (1 + 2052 * K)⁻¹
      have hη_pos : 0 < η := by dsimp [η]; positivity
      have hη_lt : η < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      set Ctop := 2052 * K * (η⁻¹) ^ (2 * m)
      have htop : ∀ ℓ, 0 < ℓ → ℓ ≤ L →
          I (m + 1) ≤ Ctop * ((ℓ⁻¹) ^ (2 * (m + 1)) * I 0 + ℓ ^ 2 * I (m + 2)) :=
        fun ℓ hℓ hℓL ↦ by
        have hs1 := hstep m (by omega) ℓ hℓ hℓL
        have hs2 := ih' m (by omega) (η * ℓ) (by positivity) (by nlinarith)
        simp only [Nat.add_sub_cancel_left] at hs2
        have hη_sq : 1026 * K * η ^ 2 ≤ (1 / 2 : ℝ) := by
          have hη_le : η ≤ (2052 * K)⁻¹ := inv_anti₀ (by positivity) (by linarith)
          have hhalf : 1026 * K * (2052 * K)⁻¹ = (1 / 2 : ℝ) := by
            field_simp [show K ≠ 0 by linarith]; ring
          nlinarith [show η ^ 2 ≤ η by nlinarith]
        have hmul : 1026 * (ℓ⁻¹) ^ 2 * I m ≤
            1026 * K * (η⁻¹) ^ (2 * m) * (ℓ⁻¹) ^ (2 * (m + 1)) * I 0 +
              (1 / 2 : ℝ) * I (m + 1) := by
          calc _ ≤ 1026 * (ℓ⁻¹) ^ 2 *
                  (K * (((η * ℓ)⁻¹) ^ (2 * m) * I 0 + (η * ℓ) ^ 2 * I (m + 1))) :=
                mul_le_mul_of_nonneg_left hs2 (by positivity)
            _ = 1026 * K * (η⁻¹) ^ (2 * m) * ((ℓ⁻¹) ^ 2 * (ℓ⁻¹) ^ (2 * m)) * I 0 +
                  (1026 * K * η ^ 2) * ((ℓ⁻¹ * ℓ) ^ 2) * I (m + 1) := by
                rw [mul_inv, mul_pow, mul_pow]; ring
            _ = 1026 * K * (η⁻¹) ^ (2 * m) * (ℓ⁻¹) ^ (2 * (m + 1)) * I 0 +
                  (1026 * K * η ^ 2) * I (m + 1) := by
                rw [inv_mul_cancel₀ hℓ.ne', one_pow, mul_one, ← pow_add,
                  show 2 + 2 * m = 2 * (m + 1) by omega]
            _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hη_sq (hI (m + 1))) _
        have hCtop_ge : 2052 ≤ Ctop := by
          have := one_le_pow₀ (n := 2 * m) ((one_le_inv₀ hη_pos).mpr hη_lt.le)
          dsimp [Ctop]; nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hCtop_ge (mul_nonneg (sq_nonneg ℓ) (hI (m + 2)))]
      intro j hj ℓ hℓ hℓL; simp only [interpConst]; split_ifs with h02 hm1
      · rcases h02 with rfl | rfl
        · simp only [mul_zero, pow_zero, one_mul, Nat.sub_zero]
          exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hℓ.le _) (hI _))
        · simp only [Nat.sub_self, mul_zero, pow_zero, one_mul]
          exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg (inv_nonneg.mpr hℓ.le) _) (hI 0))
      · subst hm1; have hres := htop ℓ hℓ hℓL; simp only [K, η, Ctop, inv_inv] at hres
        simpa [show m + 2 - (m + 1) = 1 by omega] using hres
      · have hj1 := ih' j (by omega) ℓ hℓ hℓL; have hj2 := htop ℓ hℓ hℓL
        have hpow1 : ℓ ^ (2 * (m + 1 - j)) * (ℓ⁻¹) ^ (2 * (m + 1)) = (ℓ⁻¹) ^ (2 * j) := by
          rw [show 2 * (m + 1) = 2 * (m + 1 - j) + 2 * j by omega, pow_add, ← mul_assoc,
            ← mul_pow, mul_inv_cancel₀ hℓ.ne', one_pow, one_mul]
        have hpow2 : ℓ ^ (2 * (m + 1 - j)) * ℓ ^ 2 = ℓ ^ (2 * (m + 2 - j)) := by
          rw [← pow_add, show 2 * (m + 1 - j) + 2 = 2 * (m + 2 - j) by omega]
        have hm_sub : ℓ ^ (2 * (m + 1 - j)) * I (m + 1) ≤
            Ctop * ((ℓ⁻¹) ^ (2 * j) * I 0 + ℓ ^ (2 * (m + 2 - j)) * I (m + 2)) := by
          calc _ ≤ ℓ ^ (2 * (m + 1 - j)) *
                  (Ctop * ((ℓ⁻¹) ^ (2 * (m + 1)) * I 0 + ℓ ^ 2 * I (m + 2))) :=
                mul_le_mul_of_nonneg_left hj2 (pow_nonneg hℓ.le _)
            _ = Ctop * ((ℓ ^ (2 * (m + 1 - j)) * (ℓ⁻¹) ^ (2 * (m + 1))) * I 0 +
                  (ℓ ^ (2 * (m + 1 - j)) * ℓ ^ 2) * I (m + 2)) := by ring
            _ = _ := by rw [hpow1, hpow2]
        have hcomb : (ℓ⁻¹) ^ (2 * j) * I 0 + ℓ ^ (2 * (m + 1 - j)) * I (m + 1) ≤
            (1 + Ctop) * ((ℓ⁻¹) ^ (2 * j) * I 0 + ℓ ^ (2 * (m + 2 - j)) * I (m + 2)) := by
          linarith [mul_nonneg (pow_nonneg hℓ.le (2 * (m + 2 - j))) (hI (m + 2))]
        exact hj1.trans ((mul_le_mul_of_nonneg_left hcomb
          (le_trans zero_le_one (interpConst_ge_one _ _))).trans_eq (by ring))

/-- **Higher-order Gagliardo--Nirenberg $L^2$ derivative interpolation on `IntervalHm`**:
for every `0 ≤ j ≤ m` and scale `0 < ℓ ≤ b - a`,
`derivL2Sq j u` is bounded by `interpConst m j` times the boundary-scale interpolation sum. -/
theorem derivL2Sq_interp_le {a b ℓ : ℝ} {m j : ℕ} (hab : a < b) (hj : j ≤ m)
    (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ b - a) (u : IntervalHm a b m ℝ) :
    derivL2Sq j u ≤
      interpConst m j *
        ((ℓ⁻¹) ^ (2 * j) * derivL2Sq 0 u + ℓ ^ (2 * (m - j)) * derivL2Sq m u) := by
  refine seq_interp_le (I := fun k ↦ derivL2Sq k u) (fun k ↦ derivL2Sq_nonneg k u) m
    (fun k hk2 δ hδ_pos hδ_le ↦ ?_) j hj ℓ hℓ_pos hℓ_le
  rw [derivL2Sq_lt (by omega), derivL2Sq_lt (by omega)]
  by_cases hk2_lt : k + 2 < m
  · rw [derivL2Sq_lt hk2_lt]
    exact step_l2_deriv_interp hab hδ_pos hδ_le (u.continuousOn_derivK hab.le k)
      (u.continuousOn_derivK hab.le (k + 1))
      ((u.continuousOn_derivK hab.le (k + 2)).memLp_restrict_of_subset_isCompact
        isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)
      (fun x hx y hy ↦ derivK_sub_eq_integral hab.le u (by omega) hx hy)
      (fun x hx y hy ↦ derivK_sub_eq_integral hab.le u hk2_lt hx hy)
  · have hkm : k + 2 = m := by omega
    subst hkm; rw [derivL2Sq_self_eq_integral]
    exact step_l2_deriv_interp hab hδ_pos hδ_le (u.continuousOn_derivK hab.le k)
      (u.continuousOn_derivK hab.le (k + 1))
      ((Lp.memLp u.derivM).mono_measure (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
      (fun x hx y hy ↦ derivK_sub_eq_integral hab.le u (by omega) hx hy)
      (fun x hx y hy ↦ by
        simpa [show k + 2 - 1 = k + 1 by omega] using
          derivK_pred_sub_eq_integral hab.le (by omega) u hx hy)

/-! ### 3. Ragozin Deterministic Smoothing-Spline Error Bound -/

/-- Ragozin discrete-data polynomial prefactor $P_m(x) = 2 m^2 (m + 1)^{2m - 1} x^{2(m - 1)}$. -/
def ragozinP (m : ℕ) (x : ℝ) : ℝ :=
  2 * (m : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ (2 * m - 1) * x ^ (2 * (m - 1))

/-- Ragozin continuous-remainder mesh constant $D_m = 2 (m + 1)^{2m + 1}$. -/
def ragozinD (m : ℕ) : ℝ := 2 * ((m + 1 : ℕ) : ℝ) ^ (2 * m + 1)

/-- Ragozin combined scale parameter $L = P_m(\Delta_{\max} / \Delta_{\min}) (n \Delta_{\max})
(\lambda / 2) + D_m \Delta_{\max}^{2m}$. -/
def ragozinL {n : ℕ} (a b : ℝ) (m : ℕ) (t : Fin n → ℝ) (lam : ℝ) : ℝ :=
  ragozinP m (knotDeltaMax a b t / knotDeltaMin t) * ((n : ℝ) * knotDeltaMax a b t) * (lam / 2) +
    ragozinD m * knotDeltaMax a b t ^ (2 * m)

/-- Ragozin derivative-order interpolation prefactor $H_{m, j} = 2 C_{\mathrm{GN}}(m, j)$. -/
def ragozinH (m j : ℕ) : ℝ := 2 * interpConst m j

/-- Nonnegativity of `ragozinP m x` for all `m : ℕ` and `x : ℝ`. -/
theorem ragozinP_nonneg (m : ℕ) (x : ℝ) : 0 ≤ ragozinP m x := by
  unfold ragozinP; rw [pow_mul]; exact mul_nonneg (by positivity) (pow_nonneg (sq_nonneg x) _)

/-- Monotonicity of `ragozinP m` on `[0, ∞)`. -/
theorem ragozinP_mono (m : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ragozinP m x ≤ ragozinP m y := by
  unfold ragozinP; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (by positivity)

/-- Strict positivity of `ragozinD m`. -/
theorem ragozinD_pos (m : ℕ) : 0 < ragozinD m := by unfold ragozinD; positivity

/-- Strict positivity of `ragozinL a b m t lam` whenever `a < b` and `0 ≤ lam`. -/
theorem ragozinL_pos {n : ℕ} {a b : ℝ} (hab : a < b) (m : ℕ) (t : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) : 0 < ragozinL a b m t lam := by
  unfold ragozinL; have hd := knotDeltaMax_pos hab t
  linarith [mul_nonneg (mul_nonneg (ragozinP_nonneg m (knotDeltaMax a b t / knotDeltaMin t))
    (mul_nonneg (Nat.cast_nonneg n) hd.le)) (div_nonneg hlam zero_le_two),
    mul_pos (ragozinD_pos m) (pow_pos hd (2 * m))]

/-- Lower bound `2 ≤ ragozinH m j`. -/
theorem two_le_ragozinH (m j : ℕ) : 2 ≤ ragozinH m j := by
  unfold ragozinH; linarith [interpConst_ge_one m j]

/-- Strict positivity of `ragozinH m j`. -/
theorem ragozinH_pos (m j : ℕ) : 0 < ragozinH m j := lt_of_lt_of_le two_pos (two_le_ragozinH m j)

/-- **Global discrete-to-continuous $L^2$ bound in Ragozin constants** for all `1 ≤ m ≤ n`. -/
theorem derivL2Sq_zero_le_ragozin {a b : ℝ} {m n : ℕ} (hab : a < b) (hm : 1 ≤ m) (hm_le : m ≤ n)
    {t : Fin n → ℝ} (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc a b) (u : IntervalHm a b m ℝ) :
    derivL2Sq 0 u ≤ ragozinP m (knotDeltaMax a b t / knotDeltaMin t) *
      ((n : ℝ) * knotDeltaMax a b t) * ((1 / (n : ℝ)) * ∑ i : Fin n, (u.eval (t i)) ^ 2) +
        ragozinD m * knotDeltaMax a b t ^ (2 * m) * derivL2Sq m u := by
  by_cases hn2 : 2 ≤ n
  · refine (global_eval_l2_le hab hm hm_le hn2 hmono ht u).trans_eq ?_
    unfold ragozinP ragozinD; push_cast; rfl
  · obtain ⟨rfl, rfl⟩ : m = 1 ∧ n = 1 := ⟨by omega, by omega⟩
    have hwin := window_eval_l2_le (a := a) (b := b) (c := a) (d := b) (δ := 1) (m := 1)
      le_rfl le_rfl hab le_rfl one_pos u hmono ht (fun _ _ hpq ↦ by omega)
    rw [← derivL2Sq_zero_eq le_rfl, ← derivL2Sq_self_eq_integral] at hwin
    have hd : b - a ≤ 2 * knotDeltaMax a b t := by
      have h := div_le_knotDeltaMax a b t; norm_num at h; linarith
    unfold ragozinP ragozinD; norm_num at hwin ⊢
    nlinarith [show (b - a) ^ 2 ≤ 4 * knotDeltaMax a b t ^ 2 by nlinarith [sub_pos.mpr hab],
      Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin 1))) ↦ sq_nonneg (u.eval (t i)),
      derivL2Sq_nonneg 1 u]

section NoiselessEnergy
variable {a b : ℝ} {m n : ℕ} (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc a b)
  (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx)) {lam : ℝ} (hlam : 0 < lam)

/-- **Exact noiseless variational energy identity** for $e = f - \hat{f}_\lambda$. -/
theorem smoothingSpline_noiseless_energy_eq (f : IntervalHm a b m ℝ) :
    (2 / (n : ℝ)) * (∑ i : Fin n, ((f - smoothingSplineHm hab hm t ht hdistinct hlam
          (fun i ↦ f.eval (t i))).eval (t i)) ^ 2) +
      lam * derivL2Sq m (smoothingSplineHm hab hm t ht hdistinct hlam (fun i ↦ f.eval (t i))) +
      lam * derivL2Sq m
        (f - smoothingSplineHm hab hm t ht hdistinct hlam (fun i ↦ f.eval (t i))) =
      lam * derivL2Sq m f := by
  set y : Fin n → ℝ := fun i ↦ f.eval (t i); set s := smoothingSplineHm hab hm t ht hdistinct hlam y
  have hex := smoothingSplineHmObjective_sub_minimizer hab hm t ht hdistinct hlam y f
  have hobj_f : smoothingSplineHmObjective t y lam f = lam * derivL2Sq m f := by
    change (1 / (n : ℝ)) * (∑ i : Fin n, ‖f.eval (t i) - y i‖ ^ 2) + lam * ‖f.derivM‖ ^ 2 = _
    simp [y, derivL2Sq_self]
  have hobj_s : smoothingSplineHmObjective t y lam s =
      (1 / (n : ℝ)) * (∑ i : Fin n, ((f - s).eval (t i)) ^ 2) + lam * derivL2Sq m s := by
    change (1 / (n : ℝ)) * (∑ i : Fin n, ‖s.eval (t i) - y i‖ ^ 2) + lam * ‖s.derivM‖ ^ 2 = _
    rw [derivL2Sq_self]
    refine congrArg (· + _) (congrArg ((1 / (n : ℝ)) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
    rw [Real.norm_eq_abs, sq_abs, IntervalHm.eval_sub f s (ht i)]; dsimp [y]; ring
  have hbilin : smoothingSplineHmBilin hab hm t ht lam (f - s) (f - s) =
      (1 / (n : ℝ)) * (∑ i : Fin n, ((f - s).eval (t i)) ^ 2) + lam * derivL2Sq m (f - s) := by
    rw [smoothingSplineHmBilin_apply, derivL2Sq_self]
    simp_rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [hobj_f, hobj_s, hbilin] at hex; rw [show (2 / (n : ℝ)) = 2 * (1 / (n : ℝ)) by ring]; linarith

private lemma noiseless_error_bounds (f : IntervalHm a b m ℝ) :
    (1 / (n : ℝ)) * (∑ i : Fin n, ((f - smoothingSplineHm hab hm t ht hdistinct hlam
        (fun i ↦ f.eval (t i))).eval (t i)) ^ 2) ≤ (lam / 2) * derivL2Sq m f ∧
      derivL2Sq m (f - smoothingSplineHm hab hm t ht hdistinct hlam (fun i ↦ f.eval (t i))) ≤
        derivL2Sq m f := by
  have hen := smoothingSpline_noiseless_energy_eq hab hm t ht hdistinct hlam f
  rw [show (2 / (n : ℝ)) = 2 * (1 / (n : ℝ)) by ring] at hen
  set s := smoothingSplineHm hab hm t ht hdistinct hlam (fun i ↦ f.eval (t i))
  have hdata := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / n)
    (Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
      sq_nonneg ((f - s).eval (t i)))
  have hs := mul_nonneg hlam.le (derivL2Sq_nonneg m s)
  have he := mul_nonneg hlam.le (derivL2Sq_nonneg m (f - s))
  exact ⟨by linarith, le_of_mul_le_mul_left (by linarith) hlam⟩

/-- **Exact polynomial zero-error property** for degree-$< m$ elements `IntervalHm.ofPoly`. -/
theorem ragozin_error_eq_zero_ofPoly (c : Fin m → ℝ) (j : ℕ) :
    IntervalHm.ofPoly a b c - smoothingSplineHm hab hm t ht hdistinct hlam
        (fun i ↦ (IntervalHm.ofPoly a b c).eval (t i)) = 0 ∧
      derivL2Sq j (IntervalHm.ofPoly a b c - smoothingSplineHm hab hm t ht hdistinct hlam
        (fun i ↦ (IntervalHm.ofPoly a b c).eval (t i))) = 0 := by
  have hsub : IntervalHm.ofPoly a b c - smoothingSplineHm hab hm t ht hdistinct hlam
      (fun i ↦ (IntervalHm.ofPoly a b c).eval (t i)) = 0 := by
    rw [funext fun i ↦ IntervalHm.ofPoly_eval hm c (ht i),
      smoothingSplineHm_ofPoly hab hm t ht hdistinct hlam c, sub_self]
  exact ⟨hsub, by rw [hsub, derivL2Sq_zero_right hab j]⟩
end NoiselessEnergy

section RagozinBounds
variable {a b : ℝ} {m n : ℕ} (hab : a < b) (hm : 1 ≤ m) (hm_le : m ≤ n)
  {t : Fin n → ℝ} (hmono : StrictMono t) (ht : ∀ i, t i ∈ Icc a b) {lam : ℝ} (hlam : 0 < lam)

/-- **Ragozin $L^2$ smoothing-spline error bound ($j = 0$)** for noiseless evaluations. -/
theorem ragozin_l2_error_bound (f : IntervalHm a b m ℝ) :
    derivL2Sq 0 (f - smoothingSplineHm hab.le hm t ht (distinctKnots_of_strictMono hm_le hmono)
        hlam (fun i ↦ f.eval (t i))) ≤ ragozinL a b m t lam * derivL2Sq m f := by
  set hdist := distinctKnots_of_strictMono hm_le hmono
  obtain ⟨havg, hdm⟩ := noiseless_error_bounds hab.le hm t ht hdist hlam f
  refine ((derivL2Sq_zero_le_ragozin hab hm hm_le hmono ht _).trans
    (add_le_add (mul_le_mul_of_nonneg_left havg (mul_nonneg (ragozinP_nonneg m _)
        (mul_nonneg (Nat.cast_nonneg n) (knotDeltaMax_pos hab t).le)))
      (mul_le_mul_of_nonneg_left hdm (mul_nonneg (ragozinD_pos m).le
        (pow_nonneg (knotDeltaMax_pos hab t).le _))))).trans_eq ?_
  unfold ragozinL; ring

/-- **Ragozin (1983) deterministic smoothing-spline derivative error bound** for $0 \le j \le m$. -/
theorem ragozin_error_bound {j : ℕ} (hj : j ≤ m) (f : IntervalHm a b m ℝ) :
    derivL2Sq j (f - smoothingSplineHm hab.le hm t ht (distinctKnots_of_strictMono hm_le hmono)
        hlam (fun i ↦ f.eval (t i))) ≤
      ragozinH m j * (1 + ragozinL a b m t lam / (b - a) ^ (2 * m)) ^ ((j : ℝ) / (m : ℝ)) *
        (ragozinL a b m t lam) ^ (((m - j : ℕ) : ℝ) / (m : ℝ)) * derivL2Sq m f := by
  set hdist := distinctKnots_of_strictMono hm_le hmono
  set e := f - smoothingSplineHm hab.le hm t ht hdist hlam (fun i ↦ f.eval (t i))
  set L := ragozinL a b m t lam; set A := (b - a) ^ (2 * m)
  have hba_pos : 0 < b - a := sub_pos.mpr hab; have hA_pos : 0 < A := pow_pos hba_pos (2 * m)
  have hL_pos : 0 < L := ragozinL_pos hab m t hlam.le; have hm_pos : 0 < (m : ℝ) := by positivity
  set S := A * L / (A + L); have hS_pos : 0 < S := div_pos (mul_pos hA_pos hL_pos) (by positivity)
  have hS_le_A : S ≤ A := by dsimp [S]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hS_le_L : S ≤ L := by dsimp [S]; rw [div_le_iff₀ (by positivity)]; nlinarith
  set ℓ := S ^ (1 / (2 * (m : ℝ))); have hℓ_pos : 0 < ℓ := Real.rpow_pos_of_pos hS_pos _
  have hℓ_le : ℓ ≤ b - a := (Real.rpow_le_rpow hS_pos.le hS_le_A (by positivity)).trans_eq <| by
    dsimp [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul hba_pos.le,
      show ((2 * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 1 by push_cast; field_simp [hm_pos.ne'],
      Real.rpow_one]
  set target := (1 + L / A) ^ ((j : ℝ) / (m : ℝ)) * L ^ (((m - j : ℕ) : ℝ) / (m : ℝ))
  have hterm1 : (ℓ⁻¹) ^ (2 * j) * L = target := by
    have h1 : (ℓ⁻¹) ^ (2 * j) = (S⁻¹) ^ ((j : ℝ) / (m : ℝ)) := by
      dsimp [ℓ]; rw [← Real.inv_rpow hS_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul (inv_nonneg.mpr hS_pos.le)]; congr 1; push_cast; field_simp [hm_pos.ne']
    have hS_inv : S⁻¹ = (1 + L / A) * L⁻¹ := by dsimp [S]; rw [inv_div]; field_simp [hA_pos.ne']
    have hL_prod : (L⁻¹) ^ ((j : ℝ) / (m : ℝ)) * L = L ^ (((m - j : ℕ) : ℝ) / (m : ℝ)) := by
      rw [Real.inv_rpow hL_pos.le, ← Real.rpow_neg hL_pos.le,
        show L ^ (-((j : ℝ) / (m : ℝ))) * L = L ^ (-((j : ℝ) / (m : ℝ))) * L ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hL_pos]
      congr 1; rw [Nat.cast_sub hj]; field_simp [hm_pos.ne']; ring
    rw [h1, hS_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hL_pos.le), mul_assoc, hL_prod]
  have hterm2 : ℓ ^ (2 * (m - j)) ≤ target := by
    have h2 : ℓ ^ (2 * (m - j)) = S ^ (((m - j : ℕ) : ℝ) / (m : ℝ)) := by
      dsimp [ℓ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le]
      congr 1; push_cast; field_simp [hm_pos.ne']
    rw [h2]; exact (Real.rpow_le_rpow hS_pos.le hS_le_L (by positivity)).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
        (Real.one_le_rpow (by linarith [div_pos hL_pos hA_pos]) (by positivity))
        (Real.rpow_nonneg hL_pos.le _)))
  have hC_nn : 0 ≤ interpConst m j := le_trans zero_le_one (interpConst_ge_one m j)
  refine ((derivL2Sq_interp_le hab hj hℓ_pos hℓ_le e).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (ragozin_l2_error_bound hab hm hm_le hmono ht hlam f)
        (pow_nonneg (inv_nonneg.mpr hℓ_pos.le) _))
      (mul_le_mul_of_nonneg_left (noiseless_error_bounds hab.le hm t ht hdist hlam f).2
        (pow_nonneg hℓ_pos.le _))) hC_nn)).trans ?_
  calc interpConst m j * ((ℓ⁻¹) ^ (2 * j) * (L * derivL2Sq m f) + ℓ ^ (2 * (m - j)) * derivL2Sq m f)
      ≤ interpConst m j * ((2 * target) * derivL2Sq m f) := by
        rw [show (ℓ⁻¹) ^ (2 * j) * (L * derivL2Sq m f) + ℓ ^ (2 * (m - j)) * derivL2Sq m f =
          ((ℓ⁻¹) ^ (2 * j) * L + ℓ ^ (2 * (m - j))) * derivL2Sq m f by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [hterm1, hterm2])
          (derivL2Sq_nonneg m f)) hC_nn
    _ = ragozinH m j * (1 + L / A) ^ ((j : ℝ) / (m : ℝ)) *
          L ^ (((m - j : ℕ) : ℝ) / (m : ℝ)) * derivL2Sq m f := by dsimp [ragozinH, target]; ring
end RagozinBounds

/-! ### 4. Stochastic Bias--Variance Decomposition -/

/-- Symmetric bilinear $j$-th derivative $L^2(a, b)$ inner product on `IntervalHm a b m ℝ`. -/
def derivL2Inner {a b : ℝ} {m : ℕ} (j : ℕ) (u v : IntervalHm a b m ℝ) : ℝ :=
  if j < m then ∫ x in Ioo a b, u.derivK j x * v.derivK j x
  else if j = m then ⟪u.derivM, v.derivM⟫_ℝ else 0

section Bilinear
variable {a b : ℝ} {m : ℕ}

private lemma derivL2Inner_self (j : ℕ) (u : IntervalHm a b m ℝ) :
    derivL2Inner j u u = derivL2Sq j u := by
  unfold derivL2Inner derivL2Sq; split_ifs <;>
    [simp_rw [← sq]; exact real_inner_self_eq_norm_sq u.derivM; rfl]

private lemma derivL2Inner_comm (j : ℕ) (u v : IntervalHm a b m ℝ) :
    derivL2Inner j u v = derivL2Inner j v u := by
  unfold derivL2Inner; split_ifs <;>
    [exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _;
     exact real_inner_comm _ _; rfl]

private lemma derivL2Inner_smul_left (_hab : a ≤ b) (j : ℕ) (c : ℝ) (u v : IntervalHm a b m ℝ) :
    derivL2Inner j (c • u) v = c * derivL2Inner j u v := by
  unfold derivL2Inner; split_ifs
  · rw [← MeasureTheory.integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo
      fun x hx ↦ by rw [IntervalHm.derivK_smul c u j (Ioo_subset_Icc_self hx), smul_eq_mul,
        mul_assoc]
  · rw [IntervalHm.smul_derivM, real_inner_smul_left]
  · ring

private lemma derivL2Inner_add_left (hab : a ≤ b) (j : ℕ) (u₁ u₂ v : IntervalHm a b m ℝ) :
    derivL2Inner j (u₁ + u₂) v = derivL2Inner j u₁ v + derivL2Inner j u₂ v := by
  unfold derivL2Inner; split_ifs
  · have hi : ∀ w : IntervalHm a b m ℝ,
        IntegrableOn (fun x ↦ w.derivK j x * v.derivK j x) (Ioo a b) volume := fun w ↦
      (((w.continuousOn_derivK hab j).mul (v.continuousOn_derivK hab j)).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    rw [← MeasureTheory.integral_add (hi u₁) (hi u₂)]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [IntervalHm.derivK_add u₁ u₂ j (Ioo_subset_Icc_self hx), add_mul]
  · rw [IntervalHm.add_derivM, inner_add_left]
  · ring

private lemma derivL2Inner_sub_left (hab : a ≤ b) (j : ℕ) (u₁ u₂ v : IntervalHm a b m ℝ) :
    derivL2Inner j (u₁ - u₂) v = derivL2Inner j u₁ v - derivL2Inner j u₂ v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ u₂, derivL2Inner_add_left hab,
    derivL2Inner_smul_left hab]; ring

private lemma derivL2Inner_sum_left {ι : Type*} (hab : a ≤ b) (j : ℕ) (s : Finset ι)
    (g : ι → IntervalHm a b m ℝ) (v : IntervalHm a b m ℝ) :
    derivL2Inner j (∑ i ∈ s, g i) v = ∑ i ∈ s, derivL2Inner j (g i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using derivL2Inner_smul_left hab j 0 0 v
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, derivL2Inner_add_left hab, ih, Finset.sum_insert hi]

private lemma derivL2Sq_sub_eq (hab : a ≤ b) (j : ℕ) (u v : IntervalHm a b m ℝ) :
    derivL2Sq j (u - v) = derivL2Sq j u - 2 * derivL2Inner j u v + derivL2Sq j v := by
  rw [← derivL2Inner_self, derivL2Inner_sub_left hab, derivL2Inner_comm j u (u - v),
    derivL2Inner_sub_left hab, derivL2Inner_comm j v (u - v), derivL2Inner_sub_left hab,
    derivL2Inner_comm j v u, derivL2Inner_self, derivL2Inner_self]; ring

private lemma derivL2Sq_sum_smul {n : ℕ} (hab : a ≤ b) (j : ℕ) (z : Fin n → ℝ)
    (ψ : Fin n → IntervalHm a b m ℝ) :
    derivL2Sq j (∑ i : Fin n, z i • ψ i) =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, (z i₁ * z i₂) * derivL2Inner j (ψ i₁) (ψ i₂) := by
  rw [← derivL2Inner_self, derivL2Inner_sum_left hab]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [derivL2Inner_smul_left hab, derivL2Inner_comm, derivL2Inner_sum_left hab, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [derivL2Inner_smul_left hab, derivL2Inner_comm, mul_assoc]
end Bilinear

private lemma integrable_and_integral_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ ∧
      (∫ ω, (∑ i ∈ s, g i ω) ∂μ) = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hi_s, hI_s⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have ha_int := hg a (Finset.mem_insert_self a s)
    rw [show (fun ω ↦ ∑ i ∈ insert a s, g i ω) = g a + fun ω ↦ ∑ i ∈ s, g i ω from
      funext fun _ ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨ha_int.add hi_s, (MeasureTheory.integral_add ha_int hi_s).trans (by rw [hI_s])⟩

section Stochastic
variable {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
  {a b : ℝ} {m n : ℕ} (hab : a ≤ b) (hm : 1 ≤ m) (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Icc a b)
  (hdistinct : ∃ idx : Fin m ↪ Fin n, Function.Injective (t ∘ idx)) {lam : ℝ} (hlam : 0 < lam)

private lemma smoothingSplineHmLinear_eq_sum_basis (z : Fin n → ℝ) :
    smoothingSplineHmLinear hab hm t ht hdistinct hlam z =
      ∑ i : Fin n, z i •
        smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single i (1 : ℝ)) := by
  have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := funext fun r ↦ by
    rw [Finset.sum_apply, Finset.sum_eq_single r (fun i _ hne ↦ by
      simp [Pi.single_eq_of_ne (Ne.symm hne)]) (fun hr ↦ False.elim (hr (Finset.mem_univ r)))]
    simp
  conv_lhs => rw [hz]; rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _

private lemma noise_derivL2Sq_eq (j : ℕ) (z : Fin n → ℝ) :
    derivL2Sq j (smoothingSplineHmLinear hab hm t ht hdistinct hlam z) =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, (z i₁ * z i₂) * derivL2Inner j
        (smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single i₁ (1 : ℝ)))
        (smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single i₂ (1 : ℝ))) := by
  rw [smoothingSplineHmLinear_eq_sum_basis hab hm t ht hdistinct hlam z, derivL2Sq_sum_smul hab]

private lemma noisy_error_derivL2Sq_eq (j : ℕ) (f : IntervalHm a b m ℝ) (z : Fin n → ℝ) :
    derivL2Sq j (f - smoothingSplineHmLinear hab hm t ht hdistinct hlam
        (fun i ↦ f.eval (t i) + z i)) =
      (derivL2Sq j (f - smoothingSplineHmLinear hab hm t ht hdistinct hlam (fun i ↦ f.eval (t i))) -
        2 * ∑ i : Fin n, z i * derivL2Inner j
          (f - smoothingSplineHmLinear hab hm t ht hdistinct hlam (fun i ↦ f.eval (t i)))
          (smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single i (1 : ℝ)))) +
      derivL2Sq j (smoothingSplineHmLinear hab hm t ht hdistinct hlam z) := by
  rw [show (fun i ↦ f.eval (t i) + z i) = (fun i ↦ f.eval (t i)) + z from rfl,
    map_add, sub_add_eq_sub_sub, derivL2Sq_sub_eq hab]; congr 2
  rw [smoothingSplineHmLinear_eq_sum_basis hab hm t ht hdistinct hlam z,
    derivL2Inner_comm, derivL2Inner_sum_left hab]
  exact congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ ↦ by
    rw [derivL2Inner_smul_left hab, derivL2Inner_comm])

/-- Square-integrability of componentwise noise implies integrability of the pure-noise spline
$j$-th derivative squared $L^2$ norm. -/
theorem integrable_derivL2Sq_smoothingSpline_noise (j : ℕ) {ε : Ω → Fin n → ℝ}
    (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ) :
    Integrable (fun ω ↦
      derivL2Sq j (smoothingSplineHmLinear hab hm t ht hdistinct hlam (ε ω))) ℙ := by
  simp_rw [noise_derivL2Sq_eq hab hm t ht hdistinct hlam j]
  exact (integrable_and_integral_sum _ fun i₁ _ ↦ (integrable_and_integral_sum _ fun i₂ _ ↦
    ((hε_mem i₁).integrable_mul (hε_mem i₂)).mul_const _).1).1

/-- Square-integrability of componentwise noise on a finite measure space implies integrability of
the smoothing-spline $j$-th derivative squared $L^2$ error. -/
theorem integrable_derivL2Sq_smoothingSpline_error [IsFiniteMeasure ℙ] (j : ℕ)
    (f : IntervalHm a b m ℝ) {ε : Ω → Fin n → ℝ}
    (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ) :
    Integrable (fun ω ↦ derivL2Sq j (f - smoothingSplineHmLinear hab hm t ht hdistinct hlam
      (fun i ↦ f.eval (t i) + ε ω i))) ℙ := by
  simp_rw [noisy_error_derivL2Sq_eq hab hm t ht hdistinct hlam j f]
  exact ((integrable_const _).sub ((integrable_and_integral_sum _ fun i _ ↦
    ((hε_mem i).integrable one_le_two).mul_const _).1.const_mul 2)).add
      (integrable_derivL2Sq_smoothingSpline_noise ℙ hab hm t ht hdistinct hlam j hε_mem)

/-- **Exact stochastic smoothing-spline bias--variance identity** under zero-mean square-integrable
observation noise $y_i = f(t_i) + \varepsilon_i$. -/
theorem smoothingSpline_bias_variance_eq [IsProbabilityMeasure ℙ] (j : ℕ) (f : IntervalHm a b m ℝ)
    {ε : Ω → Fin n → ℝ} (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ)
    (hε_mean : ∀ i : Fin n, ∫ ω, ε ω i ∂ℙ = 0) :
    (∫ ω, derivL2Sq j (f - smoothingSplineHmLinear hab hm t ht hdistinct hlam
        (fun i ↦ f.eval (t i) + ε ω i)) ∂ℙ) =
      derivL2Sq j (f - smoothingSplineHmLinear hab hm t ht hdistinct hlam (fun i ↦ f.eval (t i))) +
      ∫ ω, derivL2Sq j (smoothingSplineHmLinear hab hm t ht hdistinct hlam (ε ω)) ∂ℙ := by
  simp_rw [noisy_error_derivL2Sq_eq hab hm t ht hdistinct hlam j f]
  set S_op := smoothingSplineHmLinear (E := ℝ) hab hm t ht hdistinct hlam
  set b_err := f - S_op (fun i ↦ f.eval (t i))
  obtain ⟨hint_mid, hI_mid⟩ := integrable_and_integral_sum (Finset.univ : Finset (Fin n))
    (g := fun i ω ↦ ε ω i * derivL2Inner j b_err (S_op (Pi.single i (1 : ℝ))))
    fun i _ ↦ ((hε_mem i).integrable one_le_two).mul_const _
  have hint_var : Integrable (fun ω ↦ derivL2Sq j (S_op (ε ω))) ℙ :=
    integrable_derivL2Sq_smoothingSpline_noise ℙ hab hm t ht hdistinct hlam j hε_mem
  have hmid_zero : ∫ ω, (∑ i : Fin n,
      ε ω i * derivL2Inner j b_err (S_op (Pi.single i (1 : ℝ)))) ∂ℙ = 0 :=
    hI_mid.trans (Finset.sum_eq_zero fun i _ ↦ by
      rw [MeasureTheory.integral_mul_const, hε_mean i, zero_mul])
  have h1 : Integrable (fun ω : Ω ↦ derivL2Sq j b_err -
      2 * ∑ i : Fin n, ε ω i * derivL2Inner j b_err (S_op (Pi.single i (1 : ℝ)))) ℙ :=
    (integrable_const _).sub (hint_mid.const_mul 2)
  rw [MeasureTheory.integral_add h1 hint_var,
    MeasureTheory.integral_sub (integrable_const _) (hint_mid.const_mul 2),
    MeasureTheory.integral_const, probReal_univ, one_smul, MeasureTheory.integral_const_mul,
    hmid_zero, mul_zero, sub_zero]

/-- **Exact diagonal variance formula** for pairwise uncorrelated observation noise. -/
theorem smoothingSpline_variance_eq_sum_basis (j : ℕ)
    {ε : Ω → Fin n → ℝ} (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ)
    (hε_uncorr : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0) :
    (∫ ω, derivL2Sq j (smoothingSplineHmLinear hab hm t ht hdistinct hlam (ε ω)) ∂ℙ) =
      ∑ i : Fin n, (∫ ω, (ε ω i) ^ 2 ∂ℙ) *
        derivL2Sq j (smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single i (1 : ℝ))) := by
  set S_op := smoothingSplineHmLinear (E := ℝ) hab hm t ht hdistinct hlam
  rw [show (fun ω ↦ derivL2Sq j (S_op (ε ω))) = fun ω ↦ ∑ i₁ : Fin n, ∑ i₂ : Fin n,
      (ε ω i₁ * ε ω i₂) * derivL2Inner j (S_op (Pi.single i₁ (1 : ℝ)))
        (S_op (Pi.single i₂ (1 : ℝ))) from
    funext fun ω ↦ noise_derivL2Sq_eq hab hm t ht hdistinct hlam j (ε ω)]
  have hprod : ∀ i₁ i₂ : Fin n, Integrable (fun ω ↦ (ε ω i₁ * ε ω i₂) *
      derivL2Inner j (S_op (Pi.single i₁ (1 : ℝ))) (S_op (Pi.single i₂ (1 : ℝ)))) ℙ :=
    fun i₁ i₂ ↦ ((hε_mem i₁).integrable_mul (hε_mem i₂)).mul_const _
  rw [(integrable_and_integral_sum (Finset.univ : Finset (Fin n))
    (g := fun i₁ ω ↦ ∑ i₂ : Fin n, (ε ω i₁ * ε ω i₂) *
      derivL2Inner j (S_op (Pi.single i₁ (1 : ℝ))) (S_op (Pi.single i₂ (1 : ℝ))))
    fun i₁ _ ↦ (integrable_and_integral_sum _ fun i₂ _ ↦ hprod i₁ i₂).1).2]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [(integrable_and_integral_sum (Finset.univ : Finset (Fin n))
    (g := fun i₂ ω ↦ (ε ω i₁ * ε ω i₂) *
      derivL2Inner j (S_op (Pi.single i₁ (1 : ℝ))) (S_op (Pi.single i₂ (1 : ℝ))))
    fun i₂ _ ↦ hprod i₁ i₂).2, Finset.sum_eq_single i₁]
  · rw [MeasureTheory.integral_mul_const, derivL2Inner_self]; simp_rw [← sq]
  · intro i₂ _ hne; rw [MeasureTheory.integral_mul_const, hε_uncorr i₁ i₂ hne.symm, zero_mul]
  · intro hi; exact False.elim (hi (Finset.mem_univ i₁))

/-- **Variance upper bound in cardinal basis splines** under pairwise uncorrelated noise with
second moments bounded by $\sigma_0^2$. -/
theorem smoothingSpline_variance_le_sum_basis {σ₀ : ℝ} (j : ℕ)
    {ε : Ω → Fin n → ℝ} (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ)
    (hε_var : ∀ i : Fin n, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ σ₀ ^ 2)
    (hε_uncorr : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0) :
    (∫ ω, derivL2Sq j (smoothingSplineHmLinear hab hm t ht hdistinct hlam (ε ω)) ∂ℙ) ≤
      σ₀ ^ 2 * ∑ i : Fin n,
        derivL2Sq j (smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single i (1 : ℝ))) := by
  rw [smoothingSpline_variance_eq_sum_basis ℙ hab hm t ht hdistinct hlam j hε_mem hε_uncorr,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hε_var i) (derivL2Sq_nonneg j _)

/-- **Combined smoothing-spline bias--variance upper bound** under zero-mean pairwise uncorrelated
observation noise with second moments bounded by $\sigma_0^2$. -/
theorem smoothingSpline_bias_variance [IsProbabilityMeasure ℙ] {σ₀ : ℝ} (j : ℕ)
    (f : IntervalHm a b m ℝ) {ε : Ω → Fin n → ℝ}
    (hε_mem : ∀ i : Fin n, MemLp (fun ω ↦ ε ω i) 2 ℙ)
    (hε_mean : ∀ i : Fin n, ∫ ω, ε ω i ∂ℙ = 0)
    (hε_var : ∀ i : Fin n, ∫ ω, (ε ω i) ^ 2 ∂ℙ ≤ σ₀ ^ 2)
    (hε_uncorr : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∫ ω, ε ω i₁ * ε ω i₂ ∂ℙ = 0) :
    (∫ ω, derivL2Sq j (f - smoothingSplineHmLinear hab hm t ht hdistinct hlam
        (fun i ↦ f.eval (t i) + ε ω i)) ∂ℙ) ≤
      derivL2Sq j (f - smoothingSplineHmLinear hab hm t ht hdistinct hlam (fun i ↦ f.eval (t i))) +
      σ₀ ^ 2 * ∑ i : Fin n,
        derivL2Sq j (smoothingSplineHmLinear hab hm t ht hdistinct hlam (Pi.single i (1 : ℝ))) := by
  rw [smoothingSpline_bias_variance_eq ℙ hab hm t ht hdistinct hlam j f hε_mem hε_mean]
  linarith [smoothingSpline_variance_le_sum_basis ℙ hab hm t ht hdistinct hlam j
    hε_mem hε_var hε_uncorr]

end Stochastic

end SmoothingSpline
