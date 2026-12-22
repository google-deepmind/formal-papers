module

public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import PaperLib.Analysis.BanachLocalTheory.Kahane
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal

/-!
# Weyl Log-Majorization, Horn--Schatten--Hölder Composition, and Pełczyński--Pietsch Equivalence

1. **Convex weak majorization and Weyl's log-majorization:** prefix-sum dominance propagates
   through convex nondecreasing functions, and multiplicative prefix majorization
   (`TauCeti.IsLogMajorizedBy`) propagates through functions nondecreasing on $[0, \infty)$ with
   $t \mapsto \psi(e^t)$ convex, giving $(a_j^r) \prec_w (b_j^r)$ ($r > 0$).
2. **Horn's singular-value inequality and Schatten--Hölder composition:**
   $\prod_{j < k} a_j(S \circ T) \le \prod_{j < k} a_j(S) a_j(T)$ and
   $\|S \circ T\|_{\mathcal{S}_r} \le \|S\|_{\mathcal{S}_p} \|T\|_{\mathcal{S}_q}$ for
   $1 / r = 1 / p + 1 / q$.
3. **Pełczyński--Pietsch coincidence on Hilbert spaces:**
   $\pi_2(T) = \|T\|_{\mathcal{S}_2}$ (`TauCeti.AbsolutelySumming.hilbertSchmidtEquiv`), and for
   all finite $1 \le p < \infty$, $\pi_p(T) \asymp \|T\|_{\mathcal{S}_2}$ and
   $\Pi_p(E, F) = \mathcal{S}_2(E, F)$.

## Main declarations

- `TauCeti.sum_map_le_of_prefixSum_le`, `TauCeti.IsWeaklyMajorizedBy.sum_map_le`,
  `TauCeti.IsLogMajorizedBy`, `TauCeti.IsLogMajorizedBy.sum_map_le`,
  `TauCeti.IsLogMajorizedBy.prefixSum_rpow_le`, `TauCeti.IsLogMajorizedBy.isWeaklyMajorizedBy_rpow`
- `ContinuousLinearMap.prod_singularValue_comp_le`,
  `TauCeti.OperatorIdealFamily.gauge_schatten_comp_le`,
  `ContinuousLinearMap.sum_singularValue_comp_rpow_le`,
  `ContinuousLinearMap.tsum_singularValue_comp_rpow_le`,
  `TauCeti.OperatorIdealFamily.comp_mem_finiteSubmodule_schatten`,
  `TauCeti.OperatorIdealFamily.norm_schatten_carrier_comp_le`,
  `TauCeti.OperatorIdealFamily.gauge_traceClass_comp_le_hilbertSchmidt`
- `TauCeti.AbsolutelySumming.hilbertSchmidtEquiv`,
  `TauCeti.absolutelySummingOperators_eq_hilbertSchmidt`,
  `ContinuousLinearMap.summingENorm_two_eq_gauge_hilbertSchmidt`,
  `TauCeti.absolutelySummingOperators_two_eq_hilbertSchmidt`,
  `ContinuousLinearMap.summingENorm_one_le_sqrt_two_mul_gauge_hilbertSchmidt`,
  `ContinuousLinearMap.gauge_hilbertSchmidt_le_mul_summingENorm_of_le_two_mul`,
  `ContinuousLinearMap.exists_pelczynski_pietsch_constants`,
  `TauCeti.exists_diagonalCLM_separating_schatten_summing`

## References

* Longfa Sun, Zhendong Xu, Hao Zhang, *Hypercontractivity for a family of quantum
  Ornstein-Uhlenbeck semigroups*, arXiv:2602.16329 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Finset Filter Module
open scoped BigOperators ENNReal NNReal InnerProductSpace lp Topology

/-! ### Convex prefix-sum majorization and Weyl's log-majorization principle -/
namespace TauCeti
private lemma prod_filter_val_lt_eq_prod_castLE {M : Type*} [CommMonoid M] {n k : ℕ} (hk : k ≤ n)
    (v : Fin n → M) : (∏ j : Fin n with j.val < k, v j) = ∏ i : Fin k, v (Fin.castLE hk i) := by
  have hmap := prod_map univ (Fin.castLEEmb hk) v; simp only [Fin.castLEEmb_apply] at hmap
  rw [← hmap]; congr 1; ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_map,
    Fin.castLEEmb_apply]; exact ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩

/-- **Convex monotone inequality under prefix-sum dominance:** `∑ j, φ (x j) ≤ ∑ j, φ (y j)` when
`x` is antitone, `prefixSum k x ≤ prefixSum k y` for all `k`, and `φ` is convex monotone. -/
theorem sum_map_le_of_prefixSum_le {m : ℕ} {x y : Fin m → ℝ} (hx : Antitone x)
    (hxy : ∀ k, prefixSum k x ≤ prefixSum k y) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hφ_mono : Monotone φ) : ∑ j, φ (x j) ≤ ∑ j, φ (y j) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  set s : Fin m → ℝ := fun j ↦ derivWithin φ (Set.Ioi (x j)) (x j)
  have hs_nonneg : ∀ j, 0 ≤ s j := fun j ↦ by
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
      (hφ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))) ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : x j < u)
    rw [slope_def_field]; exact div_nonneg (sub_nonneg.2 (hφ_mono hu.le)) (sub_nonneg.2 hu.le)
  have hs_anti : Antitone s := fun _ _ h ↦ hφ.monotoneOn_rightDeriv (by simp) (by simp) (hx h)
  have hsubgrad : ∀ j, φ (x j) - φ (y j) ≤ s j * (x j - y j) := fun j ↦ by
    rcases lt_trichotomy (x j) (y j) with hlt | heq | hgt
    · have h1 := hφ.rightDeriv_le_slope_of_mem_interior (x := x j) (by simp) (Set.mem_univ _) hlt
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at h1; linarith
    · simp [heq]
    · have h3 := (hφ.slope_le_leftDeriv_of_mem_interior (Set.mem_univ _) (by simp) hgt).trans
        (hφ.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at h3; linarith
  set D : ℕ → ℝ := fun k ↦ prefixSum k x - prefixSum k y
  have habp : ∀ k (hk : k ≤ m), ∑ j : Fin m with j.val < k, s j * (D (j.val + 1) - D j.val) ≤
      (if hk0 : 0 < k then s ⟨k - 1, by omega⟩ * D k else 0) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [show univ.filter (fun j : Fin m ↦ j.val < k + 1) =
        insert ⟨k, hk⟩ (univ.filter fun j : Fin m ↦ j.val < k) from by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
        sum_insert (by simp)]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos; · simp [D]
      have ihk := ih (Nat.le_of_succ_le hk)
      simp only [hk_pos, ↓reduceDIte, Nat.succ_pos', Nat.add_sub_cancel] at ihk ⊢
      linarith [mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.2 (hs_anti (Fin.mk_le_mk.2 (by omega)) : s ⟨k, hk⟩ ≤ s ⟨k - 1, by omega⟩))
        (sub_nonpos.2 (hxy k))]
  have hsum_le : ∑ j : Fin m, (φ (x j) - φ (y j)) ≤ 0 :=
    calc ∑ j : Fin m, (φ (x j) - φ (y j))
        ≤ ∑ j : Fin m, s j * (x j - y j) := sum_le_sum fun j _ ↦ hsubgrad j
      _ = ∑ j : Fin m with j.val < m, s j * (D (j.val + 1) - D j.val) := by
          rw [filter_true_of_mem fun j _ ↦ j.isLt]
          exact sum_congr rfl fun j _ ↦ by simp only [D, prefixSum_succ j.isLt]; ring
      _ ≤ s ⟨m - 1, by omega⟩ * D m := by simpa [hm] using habp m le_rfl
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hs_nonneg _) (sub_nonpos.2 (hxy m))
  rw [sum_sub_distrib] at hsum_le; linarith

/-- **Convex monotone inequality for weak majorization.** -/
theorem IsWeaklyMajorizedBy.sum_map_le {m : ℕ} {x y : Fin m → ℝ} (hxy : IsWeaklyMajorizedBy x y)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) (hφ_mono : Monotone φ) :
    ∑ j, φ (x j) ≤ ∑ j, φ (y j) :=
  sum_map_le_of_prefixSum_le hxy.antitone_left hxy.prefixSum_le hφ hφ_mono

/-- Multiplicative prefix majorization (*log-majorization*) of antitone nonnegative real tuples. -/
def IsLogMajorizedBy {m : ℕ} (a b : Fin m → ℝ) : Prop :=
  Antitone a ∧ Antitone b ∧ 0 ≤ a ∧ 0 ≤ b ∧
    ∀ k, (∏ j : Fin m with j.val < k, a j) ≤ ∏ j : Fin m with j.val < k, b j

/-- Definitional unfolding of `TauCeti.IsLogMajorizedBy`. -/
@[grind =] theorem isLogMajorizedBy_iff {m : ℕ} {a b : Fin m → ℝ} :
    IsLogMajorizedBy a b ↔ Antitone a ∧ Antitone b ∧ 0 ≤ a ∧ 0 ≤ b ∧
      ∀ k, (∏ j : Fin m with j.val < k, a j) ≤ ∏ j : Fin m with j.val < k, b j := (Iff.rfl)
namespace IsLogMajorizedBy
variable {m : ℕ} {a b c : Fin m → ℝ}

/-- Left tuple antitonicity from `IsLogMajorizedBy a b`. -/
theorem antitone_left (h : IsLogMajorizedBy a b) : Antitone a := h.1

/-- Right tuple antitonicity from `IsLogMajorizedBy a b`. -/
theorem antitone_right (h : IsLogMajorizedBy a b) : Antitone b := h.2.1

/-- Left tuple nonnegativity from `IsLogMajorizedBy a b`. -/
theorem nonneg_left (h : IsLogMajorizedBy a b) : 0 ≤ a := h.2.2.1

/-- Right tuple nonnegativity from `IsLogMajorizedBy a b`. -/
theorem nonneg_right (h : IsLogMajorizedBy a b) : 0 ≤ b := h.2.2.2.1

/-- Prefix-product inequality at cutoff `k` from `IsLogMajorizedBy a b`. -/
theorem prod_le (h : IsLogMajorizedBy a b) (k : ℕ) :
    (∏ j : Fin m with j.val < k, a j) ≤ ∏ j : Fin m with j.val < k, b j := h.2.2.2.2 k

/-- Reflexivity of `IsLogMajorizedBy` on antitone nonnegative tuples. -/
theorem refl (ha : Antitone a) (ha0 : 0 ≤ a) : IsLogMajorizedBy a a :=
  ⟨ha, ha, ha0, ha0, fun _ ↦ le_rfl⟩

/-- Transitivity of `IsLogMajorizedBy`. -/
@[trans] theorem trans (hab : IsLogMajorizedBy a b) (hbc : IsLogMajorizedBy b c) :
    IsLogMajorizedBy a c := ⟨hab.antitone_left, hbc.antitone_right, hab.nonneg_left,
  hbc.nonneg_right, fun k ↦ (hab.prod_le k).trans (hbc.prod_le k)⟩

/-- Truncating two log-majorized tuples to `Fin k` (`k ≤ m`) preserves log-majorization. -/
theorem take (hab : IsLogMajorizedBy a b) {k : ℕ} (hk : k ≤ m) :
    IsLogMajorizedBy (fun i : Fin k ↦ a (Fin.castLE hk i))
      (fun i : Fin k ↦ b (Fin.castLE hk i)) := by
  refine ⟨hab.antitone_left.comp_monotone (Fin.castLEOrderEmb hk).monotone,
    hab.antitone_right.comp_monotone (Fin.castLEOrderEmb hk).monotone,
    fun _ ↦ hab.nonneg_left _, fun _ ↦ hab.nonneg_right _, fun l ↦ ?_⟩
  have hmin : ∀ v : Fin m → ℝ, (∏ i : Fin k with i.val < l, v (Fin.castLE hk i)) =
      ∏ j : Fin m with j.val < min l k, v j := fun v ↦ by
    have hc : (∏ i : Fin k with i.val < l, v (Fin.castLE hk i)) =
        ∏ i : Fin k with i.val < min l k, v (Fin.castLE hk i) := by congr 1; ext; simp [lt_min_iff]
    rw [hc, prod_filter_val_lt_eq_prod_castLE (min_le_right l k),
      prod_filter_val_lt_eq_prod_castLE ((min_le_right l k).trans hk)]; rfl
  rw [hmin a, hmin b]; exact hab.prod_le (min l k)

/-- **Weyl's multiplicative-to-additive majorization:** `∑ j, ψ (a j) ≤ ∑ j, ψ (b j)` when `a` is
log-majorized by `b`, `ψ` is monotone on `[0, ∞)`, and `t ↦ ψ (Real.exp t)` is convex. -/
theorem sum_map_le (hab : IsLogMajorizedBy a b) {ψ : ℝ → ℝ} (hψ_mono : MonotoneOn ψ (Set.Ici 0))
    (hψ_conv : ConvexOn ℝ Set.univ (fun t ↦ ψ (Real.exp t))) : ∑ j, ψ (a j) ≤ ∑ j, ψ (b j) := by
  classical
  set S : Finset (Fin m) := {j | 0 < a j}; set p : ℕ := S.card
  have hp_le : p ≤ m := (card_le_univ S).trans_eq (Fintype.card_fin m)
  have hS_eq : S = ({j : Fin m | j.val < p} : Finset (Fin m)) := by
    refine eq_of_subset_of_card_le (fun j hj ↦ ?_)
      (by rw [Fin.card_filter_val_lt, min_eq_right hp_le])
    have hcard := card_le_card (s := {i : Fin m | i.val < j.val + 1}) (t := S) fun i hi ↦ by
      simp only [S, mem_filter, mem_univ, true_and] at hj ⊢
      exact hj.trans_le (hab.antitone_left (Fin.le_def.2 (Nat.lt_succ_iff.1 (mem_filter.1 hi).2)))
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_of_lt j.isLt)] at hcard; simp; omega
  have ha_pos : ∀ j : Fin m, j.val < p → 0 < a j := fun j hj ↦ by
    simpa [S] using (hS_eq.symm ▸ by simp [hj] : j ∈ S)
  have ha_zero : ∀ j : Fin m, ¬ j.val < p → a j = 0 := fun j hj ↦ by
    have hmem : j ∉ S := fun h ↦ by
      have h' : j ∈ ({i : Fin m | i.val < p} : Finset (Fin m)) := hS_eq ▸ h; simp [hj] at h'
    exact le_antisymm (not_lt.1 (by simpa [S] using hmem)) (hab.nonneg_left j)
  have hb_pos : ∀ j : Fin m, j.val < p → 0 < b j := fun j hj ↦ by
    have hprod_b := (prod_pos fun i hi ↦ ha_pos i (mem_filter.1 hi).2).trans_le (hab.prod_le p)
    by_contra hle; linarith [prod_eq_zero (s := {i : Fin m | i.val < p}) (by simp [hj])
      (le_antisymm (not_lt.1 hle) (hab.nonneg_right j))]
  have hx_anti : Antitone (fun i : Fin p ↦ Real.log (a (Fin.castLE hp_le i))) := fun _ j hij ↦
    Real.log_le_log (ha_pos _ j.isLt) (hab.antitone_left ((Fin.castLEOrderEmb hp_le).monotone hij))
  have hxy_pref : ∀ k, prefixSum k (fun i : Fin p ↦ Real.log (a (Fin.castLE hp_le i))) ≤
      prefixSum k (fun i : Fin p ↦ Real.log (b (Fin.castLE hp_le i))) := fun k ↦ by
    have hq_le : min k p ≤ p := min_le_right k p
    rw [← prefixSum_min k, ← prefixSum_min k (fun i : Fin p ↦ Real.log (b (Fin.castLE hp_le i))),
      prefixSum_eq_sum_castLE hq_le, prefixSum_eq_sum_castLE hq_le]
    have hsum_eq : ∀ (v : Fin m → ℝ) (hv : ∀ j : Fin m, j.val < p → 0 < v j),
        (∑ i : Fin (min k p), Real.log (v (Fin.castLE hp_le (Fin.castLE hq_le i)))) =
          Real.log (∏ j : Fin m with j.val < min k p, v j) := fun v hv ↦ by
      rw [prod_filter_val_lt_eq_prod_castLE (hq_le.trans hp_le),
        Real.log_prod fun i _ ↦ (hv _ (i.isLt.trans_le hq_le)).ne']; rfl
    rw [hsum_eq a ha_pos, hsum_eq b hb_pos]
    exact Real.log_le_log (prod_pos fun j hj ↦ ha_pos j ((mem_filter.1 hj).2.trans_le hq_le))
      (hab.prod_le (min k p))
  have hpos_sum := sum_map_le_of_prefixSum_le hx_anti hxy_pref hψ_conv fun _ _ ht ↦
    hψ_mono (Real.exp_nonneg _) (Real.exp_nonneg _) (Real.exp_le_exp.2 ht)
  have hbij_pos : ∀ (v : Fin m → ℝ) (hv : ∀ j : Fin m, j.val < p → 0 < v j),
      (∑ i : Fin p, ψ (Real.exp (Real.log (v (Fin.castLE hp_le i))))) =
        ∑ j : Fin m with j.val < p, ψ (v j) := fun v hv ↦ by
    rw [← prefixSum_def, prefixSum_eq_sum_castLE hp_le]
    exact sum_congr rfl fun i _ ↦ by rw [Real.exp_log (hv (Fin.castLE hp_le i) i.isLt)]
  rw [hbij_pos a ha_pos, hbij_pos b hb_pos] at hpos_sum
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin m ↦ j.val < p) (fun j ↦ ψ (a j)),
    ← sum_filter_add_sum_filter_not univ (fun j : Fin m ↦ j.val < p) (fun j ↦ ψ (b j))]
  exact add_le_add hpos_sum (sum_le_sum fun j hj ↦ ha_zero j (mem_filter.1 hj).2 ▸
    hψ_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hab.nonneg_right j)) (hab.nonneg_right j))

/-- **Prefix-sum power inequality under log-majorization.** -/
theorem prefixSum_rpow_le (hab : IsLogMajorizedBy a b) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    prefixSum k (fun j ↦ a j ^ r) ≤ prefixSum k (fun j ↦ b j ^ r) := by
  have hq_le : min k m ≤ m := min_le_right k m
  rw [← prefixSum_min k (fun j ↦ a j ^ r), ← prefixSum_min k (fun j ↦ b j ^ r),
    prefixSum_eq_sum_castLE hq_le, prefixSum_eq_sum_castLE hq_le]
  refine (hab.take hq_le).sum_map_le (fun _ hu _ _ huv ↦ Real.rpow_le_rpow hu huv hr.le) ?_
  rw [show (fun t : ℝ ↦ Real.exp t ^ r) = fun t ↦ Real.exp (r * t) from by
    ext t; rw [← Real.exp_mul, mul_comm]]
  exact convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ r)

/-- **Power weak majorization under log-majorization.** -/
theorem isWeaklyMajorizedBy_rpow (hab : IsLogMajorizedBy a b) {r : ℝ} (hr : 0 < r) :
    IsWeaklyMajorizedBy (fun j ↦ a j ^ r) (fun j ↦ b j ^ r) :=
  ⟨fun _ j hij ↦ Real.rpow_le_rpow (hab.nonneg_left j) (hab.antitone_left hij) hr.le,
    fun _ j hij ↦ Real.rpow_le_rpow (hab.nonneg_right j) (hab.antitone_right hij) hr.le,
    fun i ↦ Real.rpow_nonneg (hab.nonneg_left i) r,
    fun i ↦ Real.rpow_nonneg (hab.nonneg_right i) r, hab.prefixSum_rpow_le hr⟩

end IsLogMajorizedBy

/-- Non-vacuity and non-tautology witnesses for `IsLogMajorizedBy` on `Fin 2 → ℝ`. -/
theorem exists_isLogMajorizedBy_and_not :
    (∃ a b : Fin 2 → ℝ, a ≠ b ∧ IsLogMajorizedBy a b) ∧
    (∃ a b : Fin 2 → ℝ, Antitone a ∧ Antitone b ∧ 0 ≤ a ∧ 0 ≤ b ∧ ¬ IsLogMajorizedBy a b) := by
  let a : Fin 2 → ℝ := ![2, 2]; let b : Fin 2 → ℝ := ![4, 1]
  have ha : Antitone a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hb : Antitone b := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have ha0 : 0 ≤ a := fun i ↦ by fin_cases i <;> simp [a]
  have hb0 : 0 ≤ b := fun i ↦ by fin_cases i <;> simp [b]
  refine ⟨⟨a, b, fun h ↦ by simpa [a, b] using congrFun h 0, ha, hb, ha0, hb0, fun k ↦ ?_⟩,
    ⟨b, a, hb, ha, hb0, ha0, fun h ↦ ?_⟩⟩
  · rcases k with _ | _ | k; · simp
    · rw [prod_filter_val_lt_eq_prod_castLE (by omega : 1 ≤ 2),
        prod_filter_val_lt_eq_prod_castLE (by omega : 1 ≤ 2)]; simp [a, b]; norm_num
    · rw [filter_true_of_mem fun j _ ↦ (by omega : j.val < k + 2),
        Fin.prod_univ_two, Fin.prod_univ_two]; simp [a, b]; norm_num
  · have h1 := h.prod_le 1
    rw [prod_filter_val_lt_eq_prod_castLE (by omega : 1 ≤ 2),
      prod_filter_val_lt_eq_prod_castLE (by omega : 1 ≤ 2)] at h1; simp [a, b] at h1; linarith

end TauCeti

/-! ### Horn's multiplicative singular-value inequality and Schatten--Hölder composition -/
namespace ContinuousLinearMap
section HornInequality
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

private lemma normDet_eq_prod_singularValue {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [FiniteDimensional 𝕜 U]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] (A : U →L[𝕜] V) :
    (A : U →ₗ[𝕜] V).normDet = ∏ i ∈ Finset.range (finrank 𝕜 U), (A.singularValue i : ℝ) := by
  set W : Submodule 𝕜 V := LinearMap.range (A : U →ₗ[𝕜] V)
  have h2 : A.rangeRestrict = W.orthogonalProjectionOnto ∘L A := by
    ext x; change A x = W.starProjection (A x)
    exact (W.starProjection_eq_self_iff.2 (LinearMap.mem_range_self (A : U →ₗ[𝕜] V) x)).symm
  have hsv : ∀ n, A.rangeRestrict.singularValue n = A.singularValue n := fun n ↦ by
    refine le_antisymm ?_ ?_
    · rw [← one_mul (A.singularValue n), h2]
      exact (singularValue_comp_le_left W.orthogonalProjectionOnto A n).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Submodule.orthogonalProjectionOnto_norm_le W)
          zero_le)
    · rw [← one_mul (A.rangeRestrict.singularValue n)]
      exact (singularValue_comp_le_left W.subtypeL A.rangeRestrict n).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast W.norm_subtypeL_le) zero_le)
  rw [← LinearMap.normDet_codRestrict fun x ↦ LinearMap.mem_range_self (A : U →ₗ[𝕜] V) x,
    LinearMap.normDet_eq_prod_singularValues]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have heq := A.rangeRestrict.singularValue_eq_linearMap_singularValues i
  rw [toLinearMap_rangeRestrict] at heq; rw [← heq, hsv i]

/-- **Horn's multiplicative singular-value inequality** for bounded linear operators `T : E →L[𝕜] F`
and `S : F →L[𝕜] G` from a Hilbert space `E` through inner product spaces `F, G`. -/
theorem prod_singularValue_comp_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) (k : ℕ) :
    ∏ j ∈ Finset.range k, (S ∘L T).singularValue j ≤
      ∏ j ∈ Finset.range k, (S.singularValue j * T.singularValue j) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  set ST : E →L[𝕜] G := S ∘L T
  rcases eq_or_lt_of_le (zero_le : 0 ≤ ST.singularValue (k - 1)) with hzero | hpos
  · exact (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.sub_lt hk zero_lt_one)) hzero.symm).trans_le
      zero_le
  · rw [← NNReal.coe_le_coe]; push_cast
    suffices ∀ δ : ℝ, 0 < δ → δ < (ST.singularValue (k - 1) : ℝ) →
        ∏ j ∈ Finset.range k, ((ST.singularValue j : ℝ) - δ) ≤
          ∏ j ∈ Finset.range k, ((S.singularValue j : ℝ) * (T.singularValue j : ℝ)) by
      have hcont : Continuous
          (fun δ : ℝ ↦ ∏ j ∈ Finset.range k, ((ST.singularValue j : ℝ) - δ)) := by fun_prop
      refine le_of_tendsto
        (by simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
      filter_upwards [Ioo_mem_nhdsGT (by exact_mod_cast hpos : (0 : ℝ) < ST.singularValue (k - 1))]
        with δ hδ using this δ hδ.1 hδ.2
    intro δ hδ hδ_lt
    obtain ⟨V₀, _, hV₀⟩ := (TauCeti.HasMinMaxLowerBound.of_completeSpace (𝕜 := 𝕜) (E := E)
      (F := G)).exists_singularValue_le_compression ST k hδ
    set W₀ : Submodule 𝕜 G := V₀.map (ST : E →ₗ[𝕜] G)
    set C₀ : V₀ →L[𝕜] W₀ := W₀.orthogonalProjectionOnto.comp (ST.comp V₀.subtypeL)
    set A₀ : V₀ →ₗ[𝕜] W₀ := (C₀ : V₀ →ₗ[𝕜] W₀)
    have hk_le_dim : k ≤ finrank 𝕜 V₀ := by
      by_contra! hlt
      have h0 := C₀.singularValue_eq_zero_of_rank_domain_le (n := k - 1)
        (by rw [← finrank_eq_rank]; exact_mod_cast Nat.le_sub_one_of_lt hlt)
      linarith [hV₀ (k - 1) (Nat.sub_lt hk zero_lt_one),
        show (C₀.singularValue (k - 1) : ℝ) = 0 by simp [h0]]
    set v := A₀.rightSingularBasis; set s : Finset (Fin (finrank 𝕜 V₀)) := {i | (i : ℕ) < k}
    set U : Submodule 𝕜 E := (v.spanIndices (s : Set (Fin (finrank 𝕜 V₀)))).map V₀.subtype
    have hdimU : finrank 𝕜 U = k := by
      rw [Submodule.finrank_map_subtype_eq, v.finrank_spanIndices, Fin.card_filter_val_lt,
        min_eq_right hk_le_dim]
    have : FiniteDimensional 𝕜 U := FiniteDimensional.of_finrank_pos (by omega)
    set STU : U →L[𝕜] G := ST.comp U.subtypeL
    have hSTU_sv : ∀ j < k, (ST.singularValue j : ℝ) - δ ≤ (STU.singularValue j : ℝ) := fun j hj ↦
      (sub_le_iff_le_add.2 (hV₀ j hj)).trans <| by
        rw [C₀.singularValue_eq_linearMap_singularValues]
        let idx : Fin (j + 1) → Fin (finrank 𝕜 V₀) := Fin.castLE (by omega)
        let w : Fin (j + 1) → U := fun i ↦ ⟨(v (idx i) : E),
          Submodule.mem_map_of_mem (v.mem_spanIndices_of_mem (by simp [s, idx]; omega))⟩
        have hw : LinearIndependent 𝕜 w := by
          refine LinearIndependent.of_comp U.subtype ?_
          rw [show U.subtype ∘ w = V₀.subtype ∘ (v ∘ idx) from rfl]
          exact (v.orthonormal.linearIndependent.comp idx (Fin.castLE_injective _)).map' _
            V₀.ker_subtype
        refine STU.le_singularValue_of_linearIndependent hw fun x hx ↦ ?_
        obtain ⟨y₀, hy₀, hyx⟩ : ∃ y₀ ∈ v.spanIndices {i | (i : ℕ) ≤ j}, (y₀ : E) = (x : E) :=
          Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨v (idx i),
              v.mem_spanIndices_of_mem (by simp [Set.mem_ofPred_eq, idx]; omega), rfl⟩)
            ⟨0, zero_mem _, rfl⟩
            (fun _ _ _ _ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩ ↦ ⟨y₁ + y₂, add_mem hy₁ hy₂, by simp [h₁, h₂]⟩)
            (fun c _ _ ⟨y, hy, h⟩ ↦ ⟨c • y, Submodule.smul_mem _ c hy, by simp [h]⟩) hx
        rw [← show ‖y₀‖ = ‖x‖ from by change ‖(y₀ : E)‖ = ‖(x : E)‖; rw [hyx]]
        exact (A₀.singularValues_mul_norm_le_norm_apply hy₀).trans (by
          change ‖W₀.orthogonalProjectionOnto (ST (y₀ : E))‖ ≤ ‖ST (x : E)‖
          have hmemW₀ : ST (y₀ : E) ∈ W₀ := Submodule.mem_map_of_mem y₀.property
          rw [W₀.norm_orthogonalProjectionOnto_apply hmemW₀, hyx])
    have hlow : ∀ j ∈ Finset.range k, 0 < (ST.singularValue j : ℝ) - δ := fun j hj ↦ by
      have hj' := Finset.mem_range.1 hj
      linarith [show (ST.singularValue (k - 1) : ℝ) ≤ ST.singularValue j by
        exact_mod_cast ST.antitone_singularValue (by omega : j ≤ k - 1)]
    have hprod_le : ∏ j ∈ Finset.range k, ((ST.singularValue j : ℝ) - δ) ≤
        (STU : U →ₗ[𝕜] G).normDet := by
      rw [normDet_eq_prod_singularValue STU, hdimU]
      exact Finset.prod_le_prod₀ (fun j hj ↦ (hlow j hj).le)
        fun j hj ↦ hSTU_sv j (Finset.mem_range.1 hj)
    have hnormDet_pos : 0 < (STU : U →ₗ[𝕜] G).normDet := (Finset.prod_pos hlow).trans_le hprod_le
    set TU : U →L[𝕜] F := T.comp U.subtypeL
    set W : Submodule 𝕜 F := LinearMap.range (TU : U →ₗ[𝕜] F)
    have : FiniteDimensional 𝕜 W := inferInstance; set SW : W →L[𝕜] G := S.comp W.subtypeL
    have hdimW : finrank 𝕜 U = finrank 𝕜 W := by
      symm; by_contra h; refine ((TU : U →ₗ[𝕜] F).normDet_eq_zero_iff_ker_ne_bot.mp
        ((TU : U →ₗ[𝕜] F).normDet_eq_zero_iff_rank_range_ne.mpr h)) ((Submodule.eq_bot_iff _).2 ?_)
      intro x hx; by_contra hx0; refine hnormDet_pos.ne'
        ((STU : U →ₗ[𝕜] G).normDet_eq_zero_iff_ker_ne_bot.mpr
          ((Submodule.ne_bot_iff _).2 ⟨x, ?_, hx0⟩))
      rw [LinearMap.mem_ker]; change S (TU x) = 0; rw [show TU x = 0 from hx, map_zero]
    have hnormDet_mul : (STU : U →ₗ[𝕜] G).normDet =
        (SW : W →ₗ[𝕜] G).normDet * (TU : U →ₗ[𝕜] F).normDet := by
      have h1 : (STU : U →ₗ[𝕜] G).normDet =
          (SW : W →ₗ[𝕜] G).normDet * (TU.rangeRestrict : U →ₗ[𝕜] W).normDet := by
        rw [show (STU : U →ₗ[𝕜] G) = (SW : W →ₗ[𝕜] G) ∘ₗ (TU.rangeRestrict : U →ₗ[𝕜] W) from rfl]
        exact LinearMap.normDet_comp_of_finrank_eq _ _ hdimW
      rwa [toLinearMap_rangeRestrict,
        LinearMap.normDet_codRestrict fun x ↦ LinearMap.mem_range_self (TU : U →ₗ[𝕜] F) x] at h1
    rw [normDet_eq_prod_singularValue SW, normDet_eq_prod_singularValue TU,
      ← hdimW, hdimU, ← Finset.prod_mul_distrib] at hnormDet_mul
    refine hprod_le.trans (hnormDet_mul.le.trans
      (Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))
        fun j _ ↦ mul_le_mul ?_ ?_ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)))
    · exact (by exact_mod_cast singularValue_comp_le_right S W.subtypeL j :
        (SW.singularValue j : ℝ) ≤ (S.singularValue j : ℝ) * ‖W.subtypeL‖).trans
        (mul_le_of_le_one_right (NNReal.coe_nonneg _) W.norm_subtypeL_le)
    · exact (by exact_mod_cast singularValue_comp_le_right T U.subtypeL j :
        (TU.singularValue j : ℝ) ≤ (T.singularValue j : ℝ) * ‖U.subtypeL‖).trans
        (mul_le_of_le_one_right (NNReal.coe_nonneg _) U.norm_subtypeL_le)

/-- **Log-majorization of composition singular values.** -/
theorem isLogMajorizedBy_singularValue_comp (S : F →L[𝕜] G) (T : E →L[𝕜] F) (k : ℕ) :
    TauCeti.IsLogMajorizedBy (fun j : Fin k ↦ ((S ∘L T).singularValue j : ℝ))
      (fun j : Fin k ↦ (S.singularValue j : ℝ) * (T.singularValue j : ℝ)) := by
  refine ⟨fun _ _ hij ↦ by exact_mod_cast (S ∘L T).antitone_singularValue hij,
    fun _ _ hij ↦ mul_le_mul (by exact_mod_cast S.antitone_singularValue hij)
      (by exact_mod_cast T.antitone_singularValue hij) (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
    fun _ ↦ NNReal.coe_nonneg _,
    fun _ ↦ mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _), fun l ↦ ?_⟩
  have hbij : ∀ u : ℕ → ℝ,
      (∏ j : Fin k with j.val < l, u j) = ∏ j ∈ Finset.range (min l k), u j := fun u ↦ by
    have hc : (∏ j : Fin k with j.val < l, u j) = ∏ j : Fin k with j.val < min l k, u j := by
      congr 1; ext; simp [lt_min_iff]
    rw [hc, TauCeti.prod_filter_val_lt_eq_prod_castLE (min_le_right l k),
      ← Fin.prod_univ_eq_prod_range]; rfl
  rw [hbij (fun j ↦ ((S ∘L T).singularValue j : ℝ)),
    hbij (fun j ↦ (S.singularValue j : ℝ) * (T.singularValue j : ℝ))]
  exact_mod_cast prod_singularValue_comp_le S T (min l k)

/-- **Power weak majorization of singular values under composition.** -/
theorem sum_singularValue_comp_rpow_le (S : F →L[𝕜] G) (T : E →L[𝕜] F) {r : ℝ} (hr : 0 < r)
    (k : ℕ) : ∑ j ∈ Finset.range k, ((S ∘L T).singularValue j : ℝ) ^ r ≤
      ∑ j ∈ Finset.range k, ((S.singularValue j : ℝ) ^ r * (T.singularValue j : ℝ) ^ r) := by
  have h := (isLogMajorizedBy_singularValue_comp S T k).prefixSum_rpow_le hr k
  rw [TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
    Fin.sum_univ_eq_sum_range (fun j ↦ ((S ∘L T).singularValue j : ℝ) ^ r),
    Fin.sum_univ_eq_sum_range
      (fun j ↦ ((S.singularValue j : ℝ) * (T.singularValue j : ℝ)) ^ r)] at h
  exact h.trans_eq (Finset.sum_congr rfl fun _ _ ↦
    Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

/-- **Infinite Hölder bound for singular values of a composition** (`1 / r = 1 / p + 1 / q`). -/
theorem tsum_singularValue_comp_rpow_le (S : F →L[𝕜] G) (T : E →L[𝕜] F)
    {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hpqr : 1 / r = 1 / p + 1 / q) :
    (∑' n, ((S ∘L T).singularValue n : ℝ≥0∞) ^ r) ^ (1 / r) ≤
      (∑' n, (S.singularValue n : ℝ≥0∞) ^ p) ^ (1 / p) *
        (∑' n, (T.singularValue n : ℝ≥0∞) ^ q) ^ (1 / q) := by
  have hsum_le : ∑' n, ((S ∘L T).singularValue n : ℝ≥0∞) ^ r ≤
      ∑' n, ((S.singularValue n : ℝ≥0∞) ^ r * (T.singularValue n : ℝ≥0∞) ^ r) := by
    refine ENNReal.tsum_le_of_sum_range_le fun k ↦ ?_
    have hk := ENNReal.ofReal_le_ofReal (sum_singularValue_comp_rpow_le S T hr k)
    have hcoe : ∀ x : ℝ≥0, ENNReal.ofReal ((x : ℝ) ^ r) = (x : ℝ≥0∞) ^ r := fun x ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg NNReal.zero_le_coe hr.le, ENNReal.ofReal_coe_nnreal]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg NNReal.zero_le_coe _,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg
        (Real.rpow_nonneg NNReal.zero_le_coe _) (Real.rpow_nonneg NNReal.zero_le_coe _)] at hk
    simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg NNReal.zero_le_coe _), hcoe] at hk
    exact hk.trans (_root_.sum_le_tsum (Finset.range k))
  have hconj : (p / r).HolderConjugate (q / r) := by
    rw [Real.holderConjugate_iff]; refine ⟨(one_lt_div hr).2 ((one_div_lt_one_div hp hr).1
      (by rw [hpqr]; linarith [one_div_pos.2 hq])), ?_⟩
    rw [show (p / r)⁻¹ + (q / r)⁻¹ = r * (1 / p + 1 / q) by field_simp [hp.ne', hq.ne', hr.ne'],
      ← hpqr, mul_one_div_cancel hr.ne']
  have hholder := ENNReal.inner_le_Lp_mul_Lq_tsum
    (fun n ↦ (S.singularValue n : ℝ≥0∞) ^ r) (fun n ↦ (T.singularValue n : ℝ≥0∞) ^ r) hconj
  have hexp : ∀ {s : ℝ} (x : ℝ≥0∞), (x ^ r) ^ (s / r) = x ^ s := fun x ↦ by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr.ne']
  simp_rw [hexp] at hholder
  calc (∑' n, ((S ∘L T).singularValue n : ℝ≥0∞) ^ r) ^ (1 / r)
      ≤ ((∑' n, (S.singularValue n : ℝ≥0∞) ^ p) ^ (1 / (p / r)) *
          (∑' n, (T.singularValue n : ℝ≥0∞) ^ q) ^ (1 / (q / r))) ^ (1 / r) :=
        ENNReal.rpow_le_rpow (hsum_le.trans hholder) (one_div_nonneg.2 hr.le)
    _ = (∑' n, (S.singularValue n : ℝ≥0∞) ^ p) ^ (1 / p) *
          (∑' n, (T.singularValue n : ℝ≥0∞) ^ q) ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr.le),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; congr 2 <;> field_simp [hp.ne', hq.ne', hr.ne']

end HornInequality
end ContinuousLinearMap
namespace TauCeti.OperatorIdealFamily
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- **Noncommutative Schatten--Hölder inequality** (`1 ≤ p, q, r`, `1 / r = 1 / p + 1 / q`). -/
theorem gauge_schatten_comp_le {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / r = 1 / p + 1 / q) (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (schatten 𝕜 r hr).gauge (S ∘L T) ≤ (schatten 𝕜 p hp).gauge S * (schatten 𝕜 q hq).gauge T := by
  simp only [gauge_schatten]
  exact ContinuousLinearMap.tsum_singularValue_comp_rpow_le S T
    (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hr) hpqr

/-- **Schatten--Hölder ideal membership.** -/
theorem comp_mem_finiteSubmodule_schatten {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / r = 1 / p + 1 / q) {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hS : S ∈ ((schatten 𝕜 p hp).operatorGauge F G).finiteSubmodule)
    (hT : T ∈ ((schatten 𝕜 q hq).operatorGauge E F).finiteSubmodule) :
    S ∘L T ∈ ((schatten 𝕜 r hr).operatorGauge E G).finiteSubmodule := by
  rw [OperatorGauge.mem_finiteSubmodule, operatorGauge_apply] at hS hT ⊢
  exact (gauge_schatten_comp_le hp hq hr hpqr S T).trans_lt (ENNReal.mul_lt_top hS hT)

/-- **Schatten--Hölder norm bound on carriers.** -/
theorem norm_schatten_carrier_comp_le {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / r = 1 / p + 1 / q) (S : ((schatten 𝕜 p hp).operatorGauge F G).Carrier)
    (T : ((schatten 𝕜 q hq).operatorGauge E F).Carrier) :
    ‖(⟨S.toContinuousLinearMap ∘L T.toContinuousLinearMap, comp_mem_finiteSubmodule_schatten
        hp hq hr hpqr S.mem_finiteSubmodule T.mem_finiteSubmodule⟩ :
        ((schatten 𝕜 r hr).operatorGauge E G).Carrier)‖ ≤ ‖S‖ * ‖T‖ := by
  rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def,
    OperatorGauge.Carrier.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top S.gauge_lt_top.ne T.gauge_lt_top.ne) ?_
  simpa only [operatorGauge_apply] using
    gauge_schatten_comp_le hp hq hr hpqr S.toContinuousLinearMap T.toContinuousLinearMap

/-- **Trace-class product of two Hilbert--Schmidt operators.** -/
theorem gauge_traceClass_comp_le_hilbertSchmidt (S : F →L[𝕜] G) (T : E →L[𝕜] F) :
    (traceClass 𝕜).gauge (S ∘L T) ≤ (hilbertSchmidt 𝕜).gauge S * (hilbertSchmidt 𝕜).gauge T := by
  simp_rw [← schatten_one, ← schatten_two]
  exact gauge_schatten_comp_le one_le_two one_le_two le_rfl (by norm_num) S T

end TauCeti.OperatorIdealFamily

/-! ### Pełczyński--Pietsch coincidence of absolutely $p$-summing and Hilbert--Schmidt operators -/
namespace ContinuousLinearMap
section PelczynskiPietsch
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma norm_toLp_rademacher_eq {V α : Type*} [NormedAddCommGroup V] [Fintype α]
    [DecidableEq α] {q : ℝ≥0∞} {r : ℝ} (hr : 0 < r) (hq : q.toReal = r) (v : α → V) :
    ‖WithLp.toLp q (fun ε : α → ℤˣ ↦ ∑ i : α, ε i • v i)‖ =
      (Fintype.card (α → ℤˣ) : ℝ) ^ (1 / r) * TauCeti.rademacherMomentKhintchine r v := by
  have hcard : (0 : ℝ) < Fintype.card (α → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  rw [PiLp.norm_eq_sum (by rw [hq]; exact hr), hq, TauCeti.rademacherMoment_def_khintchine, one_div,
    ← Real.mul_rpow hcard.le (Finset.expect_nonneg fun _ _ ↦ by positivity),
    Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ hcard.ne']

private lemma weakLpNorm_orthonormal_rademacher_le {ι : Type*} [DecidableEq ι]
    (b : HilbertBasis ι 𝕜 E) (s : Finset ι) {m : ℕ} (hm : 1 ≤ m) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q.toReal = 2 * (m : ℝ)) :
    TauCeti.weakLpNorm (𝕜 := 𝕜) q (fun ε : s → ℤˣ ↦ ∑ i : s, ε i • b i.val) ≤
      (Fintype.card (s → ℤˣ) : ℝ) ^ (1 / (2 * (m : ℝ))) * √(2 * (m : ℝ) - 1) := by
  have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm; set y : s → E := fun i ↦ b i.val
  refine (TauCeti.weakLpNorm_le_iff_unitBall q _).2 fun f hf ↦ ?_
  set z := (InnerProductSpace.toDual 𝕜 E).symm f
  have ha_norm : ‖WithLp.toLp 2 (fun i : s ↦ f (y i))‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 (fun i : s ↦ f (y i))‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2, show ∑ i : s, ‖f (y i)‖ ^ 2 = ∑ i ∈ s, ‖⟪b i, z⟫_𝕜‖ ^ 2 from by
        rw [← Finset.sum_coe_sort s (fun i ↦ ‖⟪b i, z⟫_𝕜‖ ^ 2)]
        exact sum_congr rfl fun i _ ↦ by rw [show f (y i) = ⟪z, b i.val⟫_𝕜 by simp [z, y],
          norm_inner_symm]]
      exact (b.orthonormal.sum_inner_products_le z).trans
        (by nlinarith [norm_nonneg z, show ‖z‖ ≤ 1 by simpa [z] using hf])
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : s ↦ f (y i)))]
  have hkhin := PaperLib.BanachLocalTheory.rademacherMoment_two_mul_le hm (fun i : s ↦ f (y i))
  rw [TauCeti.rademacherSecondMoment_eq_norm_toLp_two 𝕜] at hkhin
  rw [show (fun i : s → ℤˣ ↦ f (∑ j : s, i j • y j)) = fun ε ↦ ∑ j : s, ε j • f (y j) from by
      ext ε; simp only [map_sum]; exact sum_congr rfl fun _ _ ↦ by simp [Units.smul_def],
    norm_toLp_rademacher_eq (by positivity : (0 : ℝ) < 2 * (m : ℝ)) hq]
  exact mul_le_mul_of_nonneg_left
    (hkhin.trans (mul_le_of_le_one_right (by positivity) ha_norm)) (by positivity)

private lemma summingENorm_two_le_hilbertSchmidt_gauge (T : E →L[𝕜] F) :
    T.summingENorm 2 ≤ (TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E; obtain ⟨_, u, -⟩ := exists_hilbertBasis 𝕜 F
  rcases eq_or_ne ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T) ∞ with htop | hfin
  · simp [htop]
  rw [TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt T b] at hfin ⊢
  have hTadj_fin : (adjoint T).hilbertSchmidtEnergy u ≠ ∞ := by
    rw [T.hilbertSchmidtEnergy_adjoint b u]; intro h; apply hfin
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)]
  set C : ℝ := (T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ)).toReal
  rw [← ENNReal.ofReal_toReal hfin, summingENorm_le_ofReal_iff ENNReal.toReal_nonneg]; intro n x
  have hsq : ‖WithLp.toLp 2 (fun k ↦ T (x k))‖ ^ 2 ≤
      C ^ 2 * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp_rw [← u.tsum_norm_inner_sq]
    have hsumm : ∀ k : Fin n, Summable (fun j ↦ ‖⟪u j, T (x k)⟫_𝕜‖ ^ 2) :=
      fun k ↦ u.summable_norm_inner_sq (T (x k))
    rw [← Summable.tsum_finsetSum fun k _ ↦ hsumm k]
    have hterm : ∀ j, (∑ k : Fin n, ‖⟪u j, T (x k)⟫_𝕜‖ ^ 2) ≤
        ‖adjoint T (u j)‖ ^ 2 * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x ^ 2 := fun j ↦ by
      set f : StrongDual 𝕜 E := innerSL 𝕜 (adjoint T (u j))
      simp_rw [show ∀ k : Fin n, ‖⟪u j, T (x k)⟫_𝕜‖ = ‖f (x k)‖ from fun k ↦ by
        simp [f, adjoint_inner_left]]
      have hw := TauCeti.sum_norm_eval_rpow_le_weakLpNorm (p := 2) (by norm_num) x f
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, show ‖f‖ = ‖adjoint T (u j)‖ by simp [f],
        mul_pow] at hw; linarith
    calc ∑' j, ∑ k : Fin n, ‖⟪u j, T (x k)⟫_𝕜‖ ^ 2
        ≤ ∑' j, ‖adjoint T (u j)‖ ^ 2 * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x ^ 2 :=
          Summable.tsum_le_tsum hterm (summable_sum fun k _ ↦ hsumm k)
            ((((adjoint T).hilbertSchmidtEnergy_ne_top_iff_summable u).1 hTadj_fin).mul_right _)
      _ = C ^ 2 * TauCeti.weakLpNorm (𝕜 := 𝕜) 2 x ^ 2 := by
          rw [tsum_mul_right]; congr 1; dsimp [C]
          rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one,
            ← T.hilbertSchmidtEnergy_adjoint b u, hilbertSchmidtEnergy_def,
            ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top eNorm_ne_top]
          exact tsum_congr fun _ ↦ by rw [ENNReal.toReal_pow, toReal_eNorm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg ENNReal.toReal_nonneg (apply_nonneg _ _)) two_ne_zero).1 (by rwa [mul_pow])

/-- **Even-moment Khintchine upper bound:** for `1 ≤ p ≤ 2 * m`,
`(hilbertSchmidt 𝕜).gauge T ≤ ENNReal.ofReal √(2 * m - 1) * T.summingENorm p`. -/
theorem gauge_hilbertSchmidt_le_mul_summingENorm_of_le_two_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
    (hpm : p ≤ 2 * (m : ℝ≥0∞)) (T : E →L[𝕜] F) :
    (TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T ≤
      ENNReal.ofReal √(2 * (m : ℝ) - 1) * T.summingENorm p := by
  classical
  have hm : 1 ≤ m := by
    by_contra! hm0; have h10 : (1 : ℝ≥0∞) ≤ 0 := by
      simpa [Nat.lt_one_iff.1 hm0] using (Fact.out : 1 ≤ p).trans hpm
    exact one_ne_zero (le_antisymm h10 zero_le)
  have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  set q : ℝ≥0∞ := 2 * (m : ℝ≥0∞); have : Fact (1 ≤ q) := ⟨(Fact.out : 1 ≤ p).trans hpm⟩
  have hq_toReal : q.toReal = 2 * (m : ℝ) := by simp [q]
  refine (?_ : (TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T ≤
      ENNReal.ofReal √(2 * (m : ℝ) - 1) * T.summingENorm q).trans
    (by gcongr; exact T.summingENorm_le_summingENorm_of_exponent_le hpm)
  rcases eq_or_ne (T.summingENorm q) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 h2m1_pos)).ne']; exact le_top
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt T b]
  have hE_le : T.hilbertSchmidtEnergy b ≤
      ENNReal.ofReal ((√(2 * (m : ℝ) - 1) * (T.summingENorm q).toReal) ^ 2) := by
    rw [hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]; refine iSup_le fun s ↦ ?_
    set y : s → E := fun i ↦ b i.val; set x : (s → ℤˣ) → E := fun ε ↦ ∑ i : s, ε i • y i
    set cardΩ : ℝ := (Fintype.card (s → ℤˣ) : ℝ)
    have hcard_pos : 0 < cardΩ := Nat.cast_pos.2 Fintype.card_pos
    have hweak := weakLpNorm_orthonormal_rademacher_le b s hm hq_toReal
    have hsq_real : ∑ i ∈ s, ‖T (b i)‖ ^ 2 ≤
        (√(2 * (m : ℝ) - 1) * (T.summingENorm q).toReal) ^ 2 := by
      have h1 : √(∑ i ∈ s, ‖T (b i)‖ ^ 2) ≤
          TauCeti.rademacherMomentKhintchine (2 * (m : ℝ)) (fun i : s ↦ T (y i)) := by
        rw [← Finset.sum_coe_sort s (fun i ↦ ‖T (b i)‖ ^ 2),
          ← TauCeti.expect_norm_sum_units_smul_sq (𝕜 := 𝕜) (fun i : s ↦ T (y i)),
          ← TauCeti.rademacherSecondMoment_sq,
          Real.sqrt_sq (TauCeti.rademacherSecondMoment_nonneg _),
          ← TauCeti.rademacherMoment_two_eq_rademacherSecondMoment]
        exact TauCeti.rademacherMoment_mono two_pos (by linarith) _
      have h5 : cardΩ ^ (1 / (2 * (m : ℝ))) * √(∑ i ∈ s, ‖T (b i)‖ ^ 2) ≤
          cardΩ ^ (1 / (2 * (m : ℝ))) * ((T.summingENorm q).toReal * √(2 * (m : ℝ) - 1)) :=
        calc cardΩ ^ (1 / (2 * (m : ℝ))) * √(∑ i ∈ s, ‖T (b i)‖ ^ 2)
            ≤ cardΩ ^ (1 / (2 * (m : ℝ))) *
                TauCeti.rademacherMomentKhintchine (2 * (m : ℝ)) (fun i : s ↦ T (y i)) := by gcongr
          _ = ‖WithLp.toLp q (fun ε : s → ℤˣ ↦ T (x ε))‖ := by
                rw [show (fun ε : s → ℤˣ ↦ T (x ε)) = fun ε ↦ ∑ i : s, ε i • T (y i) from by
                  ext ε; simp only [x, map_sum]; exact sum_congr rfl fun _ _ ↦ by
                    simp [Units.smul_def], norm_toLp_rademacher_eq h2m_pos hq_toReal]
          _ ≤ (T.summingENorm q).toReal * TauCeti.weakLpNorm (𝕜 := 𝕜) q x :=
                T.norm_toLp_le_toReal_summingENorm_mul hfin x
          _ ≤ (T.summingENorm q).toReal *
                (cardΩ ^ (1 / (2 * (m : ℝ))) * √(2 * (m : ℝ) - 1)) := by gcongr
          _ = cardΩ ^ (1 / (2 * (m : ℝ))) *
                ((T.summingENorm q).toReal * √(2 * (m : ℝ) - 1)) := by ring
      have h6 : √(∑ i ∈ s, ‖T (b i)‖ ^ 2) ≤ √(2 * (m : ℝ) - 1) * (T.summingENorm q).toReal := by
        linarith [le_of_mul_le_mul_left h5 (Real.rpow_pos_of_pos hcard_pos _)]
      nlinarith [Real.sq_sqrt (sum_nonneg fun i (_ : i ∈ s) ↦ sq_nonneg ‖T (b i)‖),
        Real.sqrt_nonneg (∑ i ∈ s, ‖T (b i)‖ ^ 2)]
    rw [show (∑ i ∈ s, ‖T (b i)‖ₑ ^ 2) = ENNReal.ofReal (∑ i ∈ s, ‖T (b i)‖ ^ 2) from by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      exact sum_congr rfl fun _ _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]]
    exact ENNReal.ofReal_le_ofReal hsq_real
  calc T.hilbertSchmidtEnergy b ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((√(2 * (m : ℝ) - 1) * (T.summingENorm q).toReal) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hE_le (by positivity)
    _ = ENNReal.ofReal √(2 * (m : ℝ) - 1) * T.summingENorm q := by
        rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]

/-- **Exact isometric identity at $p = 2$:** between Hilbert spaces over `ℝ` or `ℂ`,
`T.summingENorm 2 = (hilbertSchmidt 𝕜).gauge T`. -/
theorem summingENorm_two_eq_gauge_hilbertSchmidt (T : E →L[𝕜] F) :
    T.summingENorm 2 = (TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T := by
  refine le_antisymm (summingENorm_two_le_hilbertSchmidt_gauge T) ?_
  have h := T.gauge_hilbertSchmidt_le_mul_summingENorm_of_le_two_mul (p := 2) (m := 1) (by norm_num)
  norm_num at h; exact h

end PelczynskiPietsch

section LatalaStep

private lemma sum_sqrt_inner_sq_le_sqrt_two_mul {𝕜 E F ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (b : HilbertBasis ι 𝕜 E) (T : E →L[𝕜] F) (S : Finset ι) {n : ℕ} (x : Fin n → E) :
    ∑ k : Fin n, √(∑ i ∈ S, ‖⟪b i, x k⟫_𝕜‖ ^ 2 * ‖T (b i)‖ ^ 2) ≤
      √2 * √(∑ i ∈ S, ‖T (b i)‖ ^ 2) * TauCeti.weakLpNorm (𝕜 := 𝕜) 1 x := by
  classical
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  set Ms : ℝ := √(∑ i ∈ S, ‖T (b i)‖ ^ 2)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ i ∈ S, ‖T (b i)‖ ^ 2)) with hMs0 | hMs_pos
  · have hTb0 : ∀ i ∈ S, ‖T (b i)‖ = 0 := fun i hi ↦ by
      have h0 := congrArg (· ^ 2) hMs0.symm
      rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), zero_pow two_ne_zero] at h0
      exact sq_eq_zero_iff.1 (le_antisymm
        ((single_le_sum (f := fun j ↦ ‖T (b j)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hi).trans_eq h0)
        (sq_nonneg _))
    rw [sum_eq_zero fun k _ ↦ by rw [sum_eq_zero fun i hi ↦ by simp [hTb0 i hi], Real.sqrt_zero]]
    positivity
  · let a : Fin n → S → 𝕜 := fun k i ↦ ((‖T (b i.val)‖ : ℝ) : 𝕜) * ⟪b i.val, x k⟫_𝕜
    simp_rw [show ∀ k : Fin n,
        √(∑ i ∈ S, ‖⟪b i, x k⟫_𝕜‖ ^ 2 * ‖T (b i)‖ ^ 2) = ‖WithLp.toLp 2 (a k)‖ from fun k ↦ by
      rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (a k))), PiLp.norm_sq_eq_of_L2,
        ← Finset.sum_coe_sort S (fun i ↦ ‖⟪b i, x k⟫_𝕜‖ ^ 2 * ‖T (b i)‖ ^ 2)]
      congr 1; refine sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.toLp_apply]; dsimp [a]; rw [norm_mul, RCLike.norm_ofReal, abs_norm]; ring]
    have horth_S : Orthonormal 𝕜 (fun i : S ↦ b i.val) := b.orthonormal.comp _ Subtype.val_injective
    let coef : (S → ℤˣ) → EuclideanSpace 𝕜 S := fun ε ↦
      WithLp.toLp 2 (fun i : S ↦ ((ε i : ℤ) : 𝕜) * ((‖T (b i.val)‖ : ℝ) : 𝕜))
    let w : (S → ℤˣ) → E := fun ε ↦ ((Ms⁻¹ : ℝ) : 𝕜) • horth_S.synthesisMapIsometry (coef ε)
    let f : (S → ℤˣ) → StrongDual 𝕜 E := fun ε ↦ innerSL 𝕜 (w ε)
    have hf_norm : ∀ ε : S → ℤˣ, ‖f ε‖ ≤ 1 := fun ε ↦ by
      rw [show ‖f ε‖ = ‖w ε‖ by simp [f]]
      have hsq : ‖w ε‖ ^ 2 = 1 := by
        dsimp [w]; rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hMs_pos),
          LinearIsometry.norm_map, mul_pow, PiLp.norm_sq_eq_of_L2]
        have hcoef : (∑ i : S, ‖(coef ε).ofLp i‖ ^ 2) = Ms ^ 2 := by
          rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
            ← Finset.sum_coe_sort S (fun i ↦ ‖T (b i)‖ ^ 2)]
          refine sum_congr rfl fun i _ ↦ ?_; dsimp [coef]
          have hε1 : ‖((ε i : ℤ) : 𝕜)‖ ^ 2 = 1 := by
            rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
          rw [norm_mul, mul_pow, hε1, one_mul, RCLike.norm_ofReal, abs_norm]
        rw [hcoef, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hMs_pos.ne')]
      nlinarith [norm_nonneg (w ε)]
    have hf_eval : ∀ (ε : S → ℤˣ) (k : Fin n),
        ‖∑ i : S, ε i • a k i‖ = Ms * ‖f ε (x k)‖ := fun ε k ↦ by
      have hinner : f ε (x k) = ((Ms⁻¹ : ℝ) : 𝕜) * ∑ i : S, ε i • a k i := by
        simp only [f, w, innerSL_apply_apply, inner_smul_left,
          Orthonormal.synthesisMapIsometry_apply, sum_inner, inner_smul_left]
        rw [RCLike.conj_ofReal]; congr 1; refine sum_congr rfl fun i _ ↦ ?_
        dsimp [coef, a]; rw [map_mul, RCLike.conj_ofReal]
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      rw [hinner, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hMs_pos),
        ← mul_assoc, mul_inv_cancel₀ hMs_pos.ne', one_mul]
    calc ∑ k : Fin n, ‖WithLp.toLp 2 (a k)‖
        ≤ ∑ k : Fin n, √2 * 𝔼 ε : S → ℤˣ, (Ms * ‖f ε (x k)‖) := sum_le_sum fun k _ ↦ by
          have h1 :=
            PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one
              (a k)
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hsqrt2_pos, mul_comm,
            TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (expect_le_expect fun ε _ ↦ by rw [Real.rpow_one, hf_eval ε k]) hsqrt2_pos.le)
      _ = √2 * Ms * 𝔼 ε : S → ℤˣ, ∑ k : Fin n, ‖f ε (x k)‖ := by
          rw [← mul_sum]; simp_rw [← mul_expect, ← mul_sum, expect_sum_comm]; ring
      _ ≤ √2 * Ms * 𝔼 _ε : S → ℤˣ, TauCeti.weakLpNorm (𝕜 := 𝕜) 1 x := by
          refine mul_le_mul_of_nonneg_left (expect_le_expect fun ε _ ↦ ?_)
            (mul_nonneg hsqrt2_pos.le hMs_pos.le)
          have hw := TauCeti.norm_eval_le_weakLpNorm 1 x (f ε); rw [PiLp.norm_eq_of_L1] at hw
          exact hw.trans (mul_le_of_le_one_right (apply_nonneg _ _) (hf_norm ε))
      _ = √2 * Ms * TauCeti.weakLpNorm (𝕜 := 𝕜) 1 x := by
          rw [expect_const (univ_nonempty : (univ : Finset (S → ℤˣ)).Nonempty)]

/-- **Latała--Oleszkiewicz $\sqrt{2}$ bound:** `T.summingENorm 1 ≤ ofReal √2 * ‖T‖_{S_2}` between
Hilbert spaces over `ℝ` or `ℂ`. -/
theorem summingENorm_one_le_sqrt_two_mul_gauge_hilbertSchmidt {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F) :
    T.summingENorm 1 ≤
      ENNReal.ofReal √2 * (TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T := by
  have hsqrt2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  rcases eq_or_ne ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hsqrt2_pos).ne']; exact le_top
  obtain ⟨_, b₀, -⟩ := exists_hilbertBasis 𝕜 E
  have hEb₀_fin : T.hilbertSchmidtEnergy b₀ ≠ ∞ := by
    rw [TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt T b₀] at hfin
    intro h; apply hfin; rw [h, ENNReal.top_rpow_of_pos (by norm_num)]
  obtain ⟨I, b, -, hpair⟩ := (T.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    hEb₀_fin).exists_hilbertBasis_pairwise_inner_eq_zero
  have hEb_fin : T.hilbertSchmidtEnergy b ≠ ∞ := by rwa [T.hilbertSchmidtEnergy_indep b b₀]
  set M : ℝ := ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hM_sq : ∑' i : I, ‖T (b i)‖ ^ 2 = M ^ 2 := by
    rw [show M = T.hilbertSchmidtNorm from
        TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt T,
      T.hilbertSchmidtNorm_eq_sqrt b, Real.sq_sqrt ENNReal.toReal_nonneg, hilbertSchmidtEnergy_def,
      ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top eNorm_ne_top]
    exact tsum_congr fun _ ↦ by rw [ENNReal.toReal_pow, toReal_eNorm]
  have hsumm_Tb : Summable (fun i : I ↦ ‖T (b i)‖ ^ 2) :=
    (T.hilbertSchmidtEnergy_ne_top_iff_summable b).1 hEb_fin
  rw [show ENNReal.ofReal √2 * (TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T =
      ENNReal.ofReal (√2 * M) by rw [ENNReal.ofReal_mul hsqrt2_pos.le, ENNReal.ofReal_toReal hfin],
    summingENorm_le_ofReal_iff (mul_nonneg hsqrt2_pos.le hM_nn)]
  intro n x; rw [PiLp.norm_eq_of_L1]
  refine le_of_tendsto
    (tendsto_finsetSum (x := (atTop : Filter (Finset I))) Finset.univ fun k _ ↦ ?_)
    (Eventually.of_forall fun S ↦ (sum_sqrt_inner_sq_le_sqrt_two_mul b T S x).trans ?_)
  · have hc := Real.continuous_sqrt.continuousAt.tendsto.comp
      (b.hasSum_norm_sq_inner_mul_norm_sq_apply hpair (x k))
    rwa [Real.sqrt_sq (norm_nonneg (T (x k)))] at hc
  have hMs_le : √(∑ i ∈ S, ‖T (b i)‖ ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt ((hsumm_Tb.sum_le_tsum S fun _ _ ↦ sq_nonneg _).trans_eq hM_sq)).trans_eq
      (Real.sqrt_sq hM_nn)
  have : 0 ≤ TauCeti.weakLpNorm (𝕜 := 𝕜) 1 x := apply_nonneg _ _
  gcongr

end LatalaStep

/-- **Universal positive constants in the Pełczyński--Pietsch theorem:** for finite `1 ≤ p < ∞`,
universal constants `0 < c ≤ C` bound `T.summingENorm p` by `(hilbertSchmidt 𝕜).gauge T`. -/
theorem exists_pelczynski_pietsch_constants (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ {𝕜 E F : Type*} [RCLike 𝕜]
      [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
      [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] (T : E →L[𝕜] F),
      ENNReal.ofReal c * (TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T ≤
        T.summingENorm p ∧
      T.summingENorm p ≤
        ENNReal.ofReal C * (TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T := by
  by_cases hp2 : p < 2
  · refine ⟨1, √2, one_pos, Real.one_le_sqrt.2 one_le_two, fun T ↦ ⟨?_,
      (T.summingENorm_le_summingENorm_of_exponent_le (Fact.out : 1 ≤ p)).trans
        (summingENorm_one_le_sqrt_two_mul_gauge_hilbertSchmidt T)⟩⟩
    rw [ENNReal.ofReal_one, one_mul, ← summingENorm_two_eq_gauge_hilbertSchmidt]
    exact T.summingENorm_le_summingENorm_of_exponent_le hp2.le
  · push Not at hp2; set m : ℕ := ⌈p.toReal / 2⌉₊
    have hp2_real : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp2
    have hmR : (1 : ℝ) ≤ m :=
      Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith)))
    have hsqrt_ge : (1 : ℝ) ≤ √(2 * (m : ℝ) - 1) := Real.one_le_sqrt.2 (by linarith)
    have hsqrt_pos : (0 : ℝ) < √(2 * (m : ℝ) - 1) := zero_lt_one.trans_le hsqrt_ge
    have hpm : p ≤ 2 * (m : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hp]
      refine (ENNReal.ofReal_le_ofReal (by linarith [Nat.le_ceil (p.toReal / 2)] :
        p.toReal ≤ 2 * (m : ℝ))).trans ?_
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    refine ⟨(√(2 * (m : ℝ) - 1))⁻¹, 1, inv_pos.2 hsqrt_pos, inv_le_one_of_one_le₀ hsqrt_ge, ?_⟩
    intro 𝕜 E F _ _ _ _ _ _ _ T; refine ⟨?_, ?_⟩
    · calc ENNReal.ofReal ((√(2 * (m : ℝ) - 1))⁻¹) *
            (TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).gauge T
          ≤ ENNReal.ofReal ((√(2 * (m : ℝ) - 1))⁻¹) *
              (ENNReal.ofReal √(2 * (m : ℝ) - 1) * T.summingENorm p) :=
            mul_le_mul_of_nonneg_left
              (T.gauge_hilbertSchmidt_le_mul_summingENorm_of_le_two_mul hpm) zero_le
        _ = T.summingENorm p := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hsqrt_pos.le),
              inv_mul_cancel₀ hsqrt_pos.ne', ENNReal.ofReal_one, one_mul]
    · rw [ENNReal.ofReal_one, one_mul, ← summingENorm_two_eq_gauge_hilbertSchmidt]
      exact T.summingENorm_le_summingENorm_of_exponent_le hp2

end ContinuousLinearMap
namespace TauCeti
section SubmoduleCoincidenceAndWitnesses
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- At `p = 2`, `absolutelySummingOperators 𝕜 2 E F` equals the Hilbert--Schmidt submodule. -/
theorem absolutelySummingOperators_two_eq_hilbertSchmidt :
    absolutelySummingOperators 𝕜 2 E F =
      ((OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E F).finiteSubmodule := by
  ext T; simp [ContinuousLinearMap.summingENorm_two_eq_gauge_hilbertSchmidt]

namespace AbsolutelySumming

/-- **Isometric equivalence $\Pi_2(E, F) \simeq_{\ell i} \mathcal{S}_2(E, F)$.** -/
def hilbertSchmidtEquiv :
    AbsolutelySumming 𝕜 2 E F ≃ₗᵢ[𝕜]
      ((OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E F).Carrier where
  toFun T := ⟨T.toContinuousLinearMap, by
    simpa [← absolutelySummingOperators_two_eq_hilbertSchmidt] using T.toContinuousLinearMap_mem⟩
  invFun S := ⟨S.toContinuousLinearMap, by
    simpa [absolutelySummingOperators_two_eq_hilbertSchmidt] using S.mem_finiteSubmodule⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl
  norm_map' T := by
    rw [OperatorGauge.Carrier.norm_def, norm_def, OperatorIdealFamily.operatorGauge_apply,
      ContinuousLinearMap.summingENorm_two_eq_gauge_hilbertSchmidt]; rfl

/-- Definitional action of `TauCeti.AbsolutelySumming.hilbertSchmidtEquiv`. -/
theorem hilbertSchmidtEquiv_def (T : AbsolutelySumming 𝕜 2 E F) :
    hilbertSchmidtEquiv T = ⟨T.toContinuousLinearMap, by
      simpa [← absolutelySummingOperators_two_eq_hilbertSchmidt]
        using T.toContinuousLinearMap_mem⟩ := (rfl)

/-- `TauCeti.AbsolutelySumming.hilbertSchmidtEquiv` preserves the underlying continuous linear
map. -/
@[simp, grind =]
theorem hilbertSchmidtEquiv_toContinuousLinearMap (T : AbsolutelySumming 𝕜 2 E F) :
    (hilbertSchmidtEquiv T).toContinuousLinearMap = T.toContinuousLinearMap := (rfl)

/-- The inverse of `TauCeti.AbsolutelySumming.hilbertSchmidtEquiv` preserves the underlying
continuous linear map. -/
@[simp, grind =]
theorem hilbertSchmidtEquiv_symm_toContinuousLinearMap
    (S : ((OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E F).Carrier) :
    (hilbertSchmidtEquiv.symm S).toContinuousLinearMap = S.toContinuousLinearMap := (rfl)

end AbsolutelySumming

/-- **Pełczyński--Pietsch submodule coincidence** across all finite `1 ≤ p < ∞` (`hp : p ≠ ∞`). -/
theorem absolutelySummingOperators_eq_hilbertSchmidt (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    absolutelySummingOperators 𝕜 p E F =
      ((OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E F).finiteSubmodule := by
  obtain ⟨c, _, hc, _, hbounds⟩ := ContinuousLinearMap.exists_pelczynski_pietsch_constants p hp
  have hc_pos : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.2 hc
  ext T; obtain ⟨hlo, hhi⟩ := hbounds T
  rw [mem_absolutelySummingOperators, OperatorGauge.mem_finiteSubmodule,
    OperatorIdealFamily.operatorGauge_apply]
  refine ⟨fun hT ↦ ?_, fun hHS ↦ hhi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hHS)⟩
  by_contra htop; rw [not_lt_top_iff] at htop
  exact hT.not_ge (by simpa [htop, ENNReal.mul_top hc_pos.ne'] using hlo)

/-- Diagonal operators on $\ell^2(\mathbb{N}, \mathbb{C})$ strictly separating $\mathcal{S}_1$,
$\mathcal{S}_2 = \Pi_p$ ($1 \le p < \infty$), $\mathcal{K}(\ell^2)$, and $\mathcal{B}(\ell^2)$. -/
theorem exists_diagonalCLM_separating_schatten_summing :
    ∃ D₁ D₂ D₃ D₄ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), D₁ ≠ 0 ∧
      D₁ ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)).finiteSubmodule ∧
      D₂ ∈ ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge
        ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)).finiteSubmodule ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
        D₂ ∈ absolutelySummingOperators ℂ p ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)) ∧
      D₂ ∉ ((OperatorIdealFamily.traceClass ℂ).operatorGauge ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)).finiteSubmodule ∧
      IsCompactOperator D₃ ∧
      D₃ ∉ ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge
        ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)).finiteSubmodule ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
        D₃ ∉ absolutelySummingOperators ℂ p ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)) ∧
      D₄ ∈ absolutelySummingOperators ℂ ∞ ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ) ∧ ¬ IsCompactOperator D₄ := by
  let c₁ : ℕ → ℝ≥0 := fun n ↦ ⟨1 / ((n + 1 : ℕ) : ℝ) ^ 2, by positivity⟩
  let c₂ : ℕ → ℝ≥0 := fun n ↦ ⟨1 / ((n + 1 : ℕ) : ℝ), by positivity⟩
  let c₃ : ℕ → ℝ≥0 := fun n ↦ ⟨1 / √((n + 1 : ℕ) : ℝ), by positivity⟩
  obtain ⟨d₁, hd₁⟩ := lp.exists_singularValue_diagonalCLM_eq (p := 2) (𝕜 := ℂ) (c := c₁)
    fun _ _ _ ↦ by change (1 : ℝ) / ((_ + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((_ + 1 : ℕ) : ℝ) ^ 2; gcongr
  obtain ⟨d₂, hd₂⟩ := lp.exists_singularValue_diagonalCLM_eq (p := 2) (𝕜 := ℂ) (c := c₂)
    fun _ _ _ ↦ by change (1 : ℝ) / ((_ + 1 : ℕ) : ℝ) ≤ 1 / ((_ + 1 : ℕ) : ℝ); gcongr
  obtain ⟨d₃, hd₃⟩ := lp.exists_singularValue_diagonalCLM_eq (p := 2) (𝕜 := ℂ) (c := c₃)
    fun _ _ _ ↦ by change (1 : ℝ) / √((_ + 1 : ℕ) : ℝ) ≤ 1 / √((_ + 1 : ℕ) : ℝ); gcongr
  obtain ⟨d₄, hd₄⟩ := lp.exists_singularValue_diagonalCLM_eq (p := 2) (𝕜 := ℂ)
    (c := fun _ : ℕ ↦ (1 : ℝ≥0)) fun _ _ _ ↦ le_rfl
  let D₁ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := lp.diagonalCLM d₁
  let D₂ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := lp.diagonalCLM d₂
  let D₃ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := lp.diagonalCLM d₃
  let D₄ : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := lp.diagonalCLM d₄
  have hsumm_sq : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
      (Real.summable_one_div_nat_pow.2 one_lt_two)
  have hnot_summ_one : ¬ Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) :=
    mt (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).1 Real.not_summable_one_div_natCast
  have hD₁_ne : D₁ ≠ 0 := fun h0 ↦ by
    have h := congrArg NNReal.toReal (congrFun hd₁ 0)
    rw [show lp.diagonalCLM (p := 2) d₁ = 0 from h0, ContinuousLinearMap.zero_singularValue] at h
    linarith [NNReal.coe_zero,
      show (c₁ 0 : ℝ) = 1 by change 1 / ((0 + 1 : ℕ) : ℝ) ^ 2 = 1; norm_num]
  have hD₂_S2 : D₂ ∈ ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge
      ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)).finiteSubmodule := by
    rw [← OperatorIdealFamily.schatten_two, OperatorIdealFamily.mem_finiteSubmodule_schatten_iff,
      show D₂.singularValue = c₂ from hd₂, ← NNReal.summable_coe]
    exact hsumm_sq.congr fun n ↦ by
      rw [NNReal.coe_rpow, Real.rpow_two]
      change 1 / ((n + 1 : ℕ) : ℝ) ^ 2 = (1 / ((n + 1 : ℕ) : ℝ)) ^ 2; ring
  have hD₃_compact : IsCompactOperator D₃ := by
    rw [ContinuousLinearMap.isCompactOperator_iff_tendsto_singularValue,
      show D₃.singularValue = c₃ from hd₃, ← NNReal.tendsto_coe]
    have hlim : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact hlim.congr fun n ↦ by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]; exact (one_div _).symm
  have hD₃_not_S2 : D₃ ∉ ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge
      ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)).finiteSubmodule := by
    rw [← OperatorIdealFamily.schatten_two, OperatorIdealFamily.mem_finiteSubmodule_schatten_iff,
      show D₃.singularValue = c₃ from hd₃, ← NNReal.summable_coe]
    refine fun h ↦ hnot_summ_one (h.congr fun n ↦ ?_); rw [NNReal.coe_rpow, Real.rpow_two]
    change (1 / √((n + 1 : ℕ) : ℝ)) ^ 2 = 1 / ((n + 1 : ℕ) : ℝ)
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hEq : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → absolutelySummingOperators ℂ p ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ) =
      ((OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)).finiteSubmodule :=
    fun p _ hp ↦ absolutelySummingOperators_eq_hilbertSchmidt p hp
  refine ⟨D₁, D₂, D₃, D₄, hD₁_ne, ?_, hD₂_S2, fun p _ hp ↦ (hEq p hp).symm ▸ hD₂_S2, ?_,
    hD₃_compact, hD₃_not_S2, fun p _ hp ↦ (hEq p hp).symm ▸ hD₃_not_S2, ?_, fun h ↦
      one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
        (by rwa [ContinuousLinearMap.isCompactOperator_iff_tendsto_singularValue, hd₄] at h))⟩
  · rwa [OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff, hd₁, ← NNReal.summable_coe]
  · rwa [OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff, hd₂, ← NNReal.summable_coe]
  · rw [mem_absolutelySummingOperators, ContinuousLinearMap.summingENorm_top]; exact eNorm_lt_top

end SubmoduleCoincidenceAndWitnesses
end TauCeti
end
