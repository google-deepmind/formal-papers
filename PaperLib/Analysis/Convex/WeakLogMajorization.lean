/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Weak Log-Majorization, Log-Majorization, and the Power-Mean Limit Criterion

Building on `PaperLib.Analysis.Convex.Majorization`, this module develops unsorted weak
log-majorization $x \prec_{w\,\log} y$ (`Convex.WeaklyLogSubmajorizedBy`) and log-majorization
$x \prec_{\log} y$ (`Convex.LogMajorizedBy`) on finite positive real tuples `Fin n → ℝ`:

1. **Prefix products (`Convex.prefixProd`)**: recurrence, full-product evaluation, monotonicity on
   nonnegative tuples, permutation invariance, and logarithmic correspondence with
   `TauCeti.prefixSum`.
2. **Unsorted weak log-majorization and log-majorization**: definitions, `@[simp, grind =]`
   characterizations, reflexivity, transitivity, permutation invariance, coordinatewise
   monotonicity, logarithmic equivalence with `WeaklySubmajorizedBy` and `MajorizedBy`,
   nonnegative real power preservation, and the softplus product inequality
   `∏ i, (1 + x i ^ p) ≤ ∏ i, (1 + y i ^ p)`.
3. **Power-mean limit bridge**: `Convex.tendsto_powerMean_zero_right` and the limit theorems
   `Convex.WeaklyLogSubmajorizedBy.of_forall_rpow_weaklySubmajorizedBy` and
   `Convex.WeaklyLogSubmajorizedBy.of_forall_Ioo_weaklySubmajorizedBy`.
4. **Separation witnesses**: `Fin 2` witnesses separating `WeaklyLogSubmajorizedBy` from
   `LogMajorizedBy` and from `WeaklySubmajorizedBy`.

## Main declarations

* `Convex.prefixProd`, `Convex.prefixProd_def`, `Convex.prefixProd_zero`,
  `Convex.prefixProd_succ`, `Convex.prefixProd_of_le`, `Convex.log_prefixProd`.
* `Convex.WeaklyLogSubmajorizedBy`, `Convex.weaklyLogSubmajorizedBy_def`,
  `Convex.weaklyLogSubmajorizedBy_iff`, `Convex.LogMajorizedBy`, `Convex.logMajorizedBy_def`,
  `Convex.logMajorizedBy_iff`.
* `Convex.weaklyLogSubmajorizedBy_iff_weaklySubmajorizedBy_log`,
  `Convex.logMajorizedBy_iff_majorizedBy_log`,
  `Convex.WeaklyLogSubmajorizedBy.weaklySubmajorizedBy`,
  `Convex.WeaklyLogSubmajorizedBy.rpow_of_nonneg`,
  `Convex.WeaklyLogSubmajorizedBy.prod_one_add_rpow_le`,
  `TauCeti.MajorizedBy.rpow_neg_weaklySubmajorizedBy`,
  `Convex.WeaklyLogSubmajorizedBy.inv_of_majorizedBy`,
  `TauCeti.WeaklySubmajorizedBy.rpow_of_one_le`,
  `Convex.tendsto_powerMean_zero_right`,
  `Convex.WeaklyLogSubmajorizedBy.of_forall_rpow_weaklySubmajorizedBy`,
  `Convex.WeaklyLogSubmajorizedBy.of_forall_Ioo_weaklySubmajorizedBy`.
* `Convex.exists_weaklyLogSubmajorizedBy_not_logMajorizedBy`,
  `Convex.exists_weaklySubmajorizedBy_not_weaklyLogSubmajorizedBy`.

## References

* Tin-Yau Tam, Pingping Zhang, *Weak log majorization and determinantal inequalities*,
  arXiv:1611.05108 (2016) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function TauCeti Topology

namespace Convex

section PrefixProd

variable {n : ℕ}

/-- The prefix product `∏_{i < k} x i` of the first `k` coordinates of `x : Fin n → ℝ`. -/
def prefixProd (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n with i.val < k, x i

theorem prefixProd_def (k : ℕ) (x : Fin n → ℝ) :
    prefixProd k x = ∏ i : Fin n with i.val < k, x i := by rfl

@[simp, grind =]
theorem prefixProd_zero (x : Fin n → ℝ) : prefixProd 0 x = 1 := by
  simp [prefixProd_def]

theorem prefixProd_succ {k : ℕ} (hk : k < n) (x : Fin n → ℝ) :
    prefixProd (k + 1) x = prefixProd k x * x ⟨k, hk⟩ := by
  have hfilter : univ.filter (fun i : Fin n ↦ (i : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (univ.filter fun i : Fin n ↦ (i : ℕ) < k) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [prefixProd_def, prefixProd_def, hfilter, prod_insert (by simp), mul_comm]

theorem prefixProd_of_le {k : ℕ} (hk : n ≤ k) (x : Fin n → ℝ) : prefixProd k x = ∏ i, x i := by
  rw [prefixProd_def, filter_true_of_mem fun i _ ↦ i.isLt.trans_le hk]

theorem prefixProd_min (k : ℕ) (x : Fin n → ℝ) : prefixProd (min k n) x = prefixProd k x := by
  rcases le_or_gt k n with hkn | hnk
  · rw [min_eq_left hkn]
  · rw [min_eq_right hnk.le, prefixProd_of_le le_rfl, prefixProd_of_le hnk.le]

theorem prefixProd_pos (k : ℕ) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) : 0 < prefixProd k x :=
  Finset.prod_pos fun i _ ↦ hx i

theorem prefixProd_mono (k : ℕ) {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : x ≤ y) :
    prefixProd k x ≤ prefixProd k y := by
  rw [prefixProd_def, prefixProd_def]
  exact Finset.prod_le_prod₀ (fun i _ ↦ hx i) (fun i _ ↦ hxy i)

theorem log_prefixProd (k : ℕ) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (prefixProd k x) = prefixSum k (Real.log ∘ x) := by
  rw [prefixProd_def, prefixSum_def, Real.log_prod fun i _ ↦ (hx i).ne']
  rfl

end PrefixProd

section WeakLogMajorization

variable {n : ℕ} {x y z : Fin n → ℝ}

/-- **Weak log-majorization** (`x ≺_{w log} y`) on positive tuples `x, y : Fin n → ℝ`: both tuples
have strictly positive coordinates and the `k` largest coordinates of `x` have product at most
that of the `k` largest coordinates of `y` for every `k`. -/
def WeaklyLogSubmajorizedBy (x y : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
    ∀ k : ℕ, prefixProd k (decSort x) ≤ prefixProd k (decSort y)

theorem weaklyLogSubmajorizedBy_def :
    WeaklyLogSubmajorizedBy x y ↔
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
        ∀ k : ℕ, prefixProd k (decSort x) ≤ prefixProd k (decSort y) := Iff.rfl

@[simp, grind =]
theorem weaklyLogSubmajorizedBy_iff :
    WeaklyLogSubmajorizedBy x y ↔
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
        ∀ k : ℕ, prefixProd k (decSort x) ≤ prefixProd k (decSort y) := Iff.rfl

/-- **Log-majorization** (`x ≺_{log} y`) on positive tuples `x, y : Fin n → ℝ`:
`x ≺_{w log} y` and `∏ i, x i = ∏ i, y i`. -/
def LogMajorizedBy (x y : Fin n → ℝ) : Prop :=
  WeaklyLogSubmajorizedBy x y ∧ ∏ i, x i = ∏ i, y i

theorem logMajorizedBy_def :
    LogMajorizedBy x y ↔ WeaklyLogSubmajorizedBy x y ∧ ∏ i, x i = ∏ i, y i := Iff.rfl

@[simp, grind =]
theorem logMajorizedBy_iff :
    LogMajorizedBy x y ↔ WeaklyLogSubmajorizedBy x y ∧ ∏ i, x i = ∏ i, y i := Iff.rfl

private lemma decSort_pos {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) (i : Fin n) :
    0 < decSort u i := by
  rw [decSort_eq_comp_sortDesc]; exact hu _

private lemma decSort_log_eq {u : Fin n → ℝ} (hu : ∀ i, 0 < u i) :
    decSort (Real.log ∘ u) = Real.log ∘ decSort u := by
  rw [decSort_eq_comp_sortDesc, decSort_eq_comp_sortDesc]
  exact Tuple.unique_antitone (Tuple.antitone_sortDesc (Real.log ∘ u))
    (fun _ _ hij ↦ Real.log_le_log (hu _) (Tuple.antitone_sortDesc u hij))

theorem WeaklyLogSubmajorizedBy.pos_left (h : WeaklyLogSubmajorizedBy x y) (i : Fin n) : 0 < x i :=
  h.1 i

theorem WeaklyLogSubmajorizedBy.pos_right (h : WeaklyLogSubmajorizedBy x y) (i : Fin n) : 0 < y i :=
  h.2.1 i

theorem WeaklyLogSubmajorizedBy.prod_le (h : WeaklyLogSubmajorizedBy x y) (k : ℕ) :
    prefixProd k (decSort x) ≤ prefixProd k (decSort y) :=
  h.2.2 k

theorem WeaklyLogSubmajorizedBy.total_prod_le (h : WeaklyLogSubmajorizedBy x y) :
    ∏ i, x i ≤ ∏ i, y i := by
  have h1 := h.prod_le n
  rw [prefixProd_of_le le_rfl, prefixProd_of_le le_rfl, decSort_eq_comp_sortDesc,
    decSort_eq_comp_sortDesc] at h1
  simpa only [Function.comp_apply, Equiv.prod_comp] using h1

theorem WeaklyLogSubmajorizedBy.refl (hx : ∀ i, 0 < x i) : WeaklyLogSubmajorizedBy x x :=
  ⟨hx, hx, fun _ ↦ le_rfl⟩

@[trans]
theorem WeaklyLogSubmajorizedBy.trans (hxy : WeaklyLogSubmajorizedBy x y)
    (hyz : WeaklyLogSubmajorizedBy y z) : WeaklyLogSubmajorizedBy x z :=
  ⟨hxy.1, hyz.2.1, fun k ↦ (hxy.prod_le k).trans (hyz.prod_le k)⟩

theorem WeaklyLogSubmajorizedBy.comp_perm_left (h : WeaklyLogSubmajorizedBy x y)
    (σ : Equiv.Perm (Fin n)) : WeaklyLogSubmajorizedBy (x ∘ σ) y :=
  ⟨fun i ↦ h.1 (σ i), h.2.1, fun k ↦ by simpa only [decSort_comp_perm] using h.prod_le k⟩

theorem WeaklyLogSubmajorizedBy.comp_perm_right (h : WeaklyLogSubmajorizedBy x y)
    (σ : Equiv.Perm (Fin n)) : WeaklyLogSubmajorizedBy x (y ∘ σ) :=
  ⟨h.1, fun i ↦ h.2.1 (σ i), fun k ↦ by simpa only [decSort_comp_perm] using h.prod_le k⟩

theorem WeaklyLogSubmajorizedBy.of_le (hx : ∀ i, 0 < x i) (hxy : x ≤ y) :
    WeaklyLogSubmajorizedBy x y :=
  ⟨hx, fun i ↦ (hx i).trans_le (hxy i),
    fun k ↦ prefixProd_mono k (fun i ↦ (decSort_pos hx i).le) (decSort_mono hxy)⟩

/-- Weak log-majorization is equivalent to weak submajorization of the coordinatewise logarithms
together with coordinate positivity. -/
theorem weaklyLogSubmajorizedBy_iff_weaklySubmajorizedBy_log :
    WeaklyLogSubmajorizedBy x y ↔
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
        WeaklySubmajorizedBy (Real.log ∘ x) (Real.log ∘ y) := by
  refine ⟨fun ⟨hx, hy, hprod⟩ ↦ ⟨hx, hy, weaklySubmajorizedBy_def.mpr fun k ↦ ?_⟩,
    fun ⟨hx, hy, hsub⟩ ↦ ⟨hx, hy, fun k ↦ ?_⟩⟩
  · rw [decSort_log_eq hx, decSort_log_eq hy, ← log_prefixProd k (decSort_pos hx),
      ← log_prefixProd k (decSort_pos hy)]
    exact Real.log_le_log (prefixProd_pos k (decSort_pos hx)) (hprod k)
  · have hk := weaklySubmajorizedBy_def.mp hsub k
    rw [decSort_log_eq hx, decSort_log_eq hy, ← log_prefixProd k (decSort_pos hx),
      ← log_prefixProd k (decSort_pos hy)] at hk
    exact (Real.log_le_log_iff (prefixProd_pos k (decSort_pos hx))
      (prefixProd_pos k (decSort_pos hy))).mp hk

/-- Log-majorization is equivalent to majorization of the coordinatewise logarithms together with
coordinate positivity. -/
theorem logMajorizedBy_iff_majorizedBy_log :
    LogMajorizedBy x y ↔
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
        MajorizedBy (Real.log ∘ x) (Real.log ∘ y) := by
  rw [logMajorizedBy_iff, weaklyLogSubmajorizedBy_iff_weaklySubmajorizedBy_log,
    majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨fun ⟨⟨hx, hy, hsub⟩, hprod⟩ ↦ ⟨hx, hy, hsub, ?_⟩,
    fun ⟨hx, hy, hsub, hsum⟩ ↦ ⟨⟨hx, hy, hsub⟩, ?_⟩⟩
  · simp only [Function.comp_apply]
    rw [← Real.log_prod (s := Finset.univ) (f := x) fun i _ ↦ (hx i).ne',
      ← Real.log_prod (s := Finset.univ) (f := y) fun i _ ↦ (hy i).ne', hprod]
  · simp only [Function.comp_apply] at hsum
    rw [← Real.log_prod (s := Finset.univ) (f := x) fun i _ ↦ (hx i).ne',
      ← Real.log_prod (s := Finset.univ) (f := y) fun i _ ↦ (hy i).ne'] at hsum
    exact (Real.log_injOn_pos (Finset.prod_pos fun i _ ↦ hx i)
      (Finset.prod_pos fun i _ ↦ hy i)) hsum

/-- Raising coordinates to a nonnegative real power preserves weak log-majorization. -/
theorem WeaklyLogSubmajorizedBy.rpow_of_nonneg (h : WeaklyLogSubmajorizedBy x y) {p : ℝ}
    (hp : 0 ≤ p) : WeaklyLogSubmajorizedBy (fun i ↦ x i ^ p) (fun i ↦ y i ^ p) := by
  rw [weaklyLogSubmajorizedBy_iff_weaklySubmajorizedBy_log] at h ⊢
  refine ⟨fun i ↦ Real.rpow_pos_of_pos (h.1 i) p, fun i ↦ Real.rpow_pos_of_pos (h.2.1 i) p, ?_⟩
  have hlog : ∀ u : Fin n → ℝ, (∀ i, 0 < u i) →
      (Real.log ∘ fun i ↦ u i ^ p) = p • (Real.log ∘ u) := fun u hu ↦ by
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Real.log_rpow (hu i)]
  rw [hlog x h.1, hlog y h.2.1]
  exact h.2.2.smul hp

/-- **Power-mean limit theorem**: for positive real numbers indexed by a nonempty finset `S`, the
power mean `((1 / S.card) * ∑ i ∈ S, a i ^ r) ^ (1 / r)` converges to the geometric mean
`(∏ i ∈ S, a i) ^ (1 / S.card)` as `r → 0⁺`. -/
theorem tendsto_powerMean_zero_right {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (a : ι → ℝ) (ha : ∀ i ∈ S, 0 < a i) :
    Tendsto (fun r : ℝ ↦ (((1 : ℝ) / S.card) * ∑ i ∈ S, a i ^ r) ^ (1 / r))
      (𝓝[>] (0 : ℝ)) (𝓝 ((∏ i ∈ S, a i) ^ ((1 : ℝ) / S.card))) := by
  set m : ℝ := (S.card : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr hS.card_pos
  let g : ℝ → ℝ := fun r ↦ ((1 : ℝ) / m) * ∑ i ∈ S, a i ^ r
  have hg0 : g 0 = 1 := by simp [g, m, hm.ne']
  have hderiv_sum : HasDerivAt (fun r : ℝ ↦ ∑ i ∈ S, a i ^ r)
      (∑ i ∈ S, Real.log (a i)) 0 := by
    have hterm : ∀ i ∈ S, HasDerivAt (fun r : ℝ ↦ a i ^ r) (Real.log (a i)) 0 := by
      intro i hi
      have hfn : (fun r : ℝ ↦ a i ^ r) = fun r : ℝ ↦ Real.exp (Real.log (a i) * r) := by
        ext r; rw [Real.rpow_def_of_pos (ha i hi)]
      rw [hfn]
      have hlin : HasDerivAt (fun r : ℝ ↦ Real.log (a i) * r) (Real.log (a i)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.log (a i))
      simpa using hlin.exp
    exact HasDerivAt.fun_sum hterm
  have hg_deriv : HasDerivAt g (((1 : ℝ) / m) * ∑ i ∈ S, Real.log (a i)) 0 := by
    simpa [g] using hderiv_sum.const_mul ((1 : ℝ) / m)
  have hlog_deriv : HasDerivAt (fun r : ℝ ↦ Real.log (g r))
      (((1 : ℝ) / m) * ∑ i ∈ S, Real.log (a i)) 0 := by
    have h := hg_deriv.log (by simp [hg0])
    simpa [hg0] using h
  have hslope := hlog_deriv.tendsto_slope_zero_right
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hslope
  have hlim_eq : Real.exp (((1 : ℝ) / m) * ∑ i ∈ S, Real.log (a i)) =
      (∏ i ∈ S, a i) ^ ((1 : ℝ) / S.card) := by
    have hprod_pos : 0 < ∏ i ∈ S, a i := Finset.prod_pos ha
    rw [Real.rpow_def_of_pos hprod_pos, Real.log_prod fun i hi ↦ (ha i hi).ne', mul_comm]
  rw [hlim_eq] at hexp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with r _
  have hgpos : 0 < g r := mul_pos (one_div_pos.mpr hm)
    (Finset.sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (ha i hi) r) hS)
  change Real.exp (r⁻¹ * (Real.log (g (0 + r)) - Real.log (g 0))) = g r ^ (1 / r)
  rw [zero_add, hg0, Real.log_one, sub_zero, Real.rpow_def_of_pos hgpos, one_div, mul_comm]

/-- **Power-mean criterion for weak log-majorization**: if positive tuples `x, y : Fin n → ℝ`
satisfy `(fun i ↦ x i ^ p) ≺_w (fun i ↦ y i ^ p)` for every `p > 0`, then `x ≺_{w log} y`. -/
theorem WeaklyLogSubmajorizedBy.of_forall_rpow_weaklySubmajorizedBy
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hp : ∀ p : ℝ, 0 < p → WeaklySubmajorizedBy (fun i ↦ x i ^ p) (fun i ↦ y i ^ p)) :
    WeaklyLogSubmajorizedBy x y := by
  refine ⟨hx, hy, fun k ↦ ?_⟩
  rw [← prefixProd_min k, ← prefixProd_min k (decSort y)]
  set m := min k n
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · simp [hm0]
  · have hmn : m ≤ n := min_le_right k n
    set S : Finset (Fin n) := univ.filter fun i : Fin n ↦ i.val < m
    have hS : S.Nonempty := ⟨⟨0, hmpos.trans_le hmn⟩, by simp [S, hmpos]⟩
    have hlim_le : (∏ i ∈ S, decSort x i) ^ ((1 : ℝ) / S.card) ≤
        (∏ i ∈ S, decSort y i) ^ ((1 : ℝ) / S.card) := by
      refine le_of_tendsto_of_tendsto
        (tendsto_powerMean_zero_right S hS (decSort x) fun i _ ↦ decSort_pos hx i)
        (tendsto_powerMean_zero_right S hS (decSort y) fun i _ ↦ decSort_pos hy i) ?_
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with r hr
      have hrpos : 0 < r := hr
      have hpow_dec : ∀ u : Fin n → ℝ, (∀ i, 0 < u i) →
          decSort (fun i ↦ u i ^ r) = fun i ↦ (decSort u i) ^ r := fun u hu ↦ by
        rw [decSort_eq_comp_sortDesc, decSort_eq_comp_sortDesc]
        exact Tuple.unique_antitone (Tuple.antitone_sortDesc (fun a ↦ u a ^ r))
          (fun _ _ hij ↦ Real.rpow_le_rpow (hu _).le (Tuple.antitone_sortDesc u hij) hrpos.le)
      have hsub := weaklySubmajorizedBy_def.mp (hp r hrpos) m
      rw [prefixSum_def, prefixSum_def, hpow_dec x hx, hpow_dec y hy] at hsub
      have hsum_le : (((1 : ℝ) / S.card) * ∑ i ∈ S, decSort x i ^ r) ≤
          ((1 : ℝ) / S.card) * ∑ i ∈ S, decSort y i ^ r :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
      exact Real.rpow_le_rpow
        (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (decSort_pos hx i) r).le))
        hsum_le (one_div_nonneg.mpr hrpos.le)
    have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hpow := Real.rpow_le_rpow
      (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ (decSort_pos hx i).le) _)
      hlim_le (Nat.cast_nonneg S.card)
    rw [← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ (decSort_pos hx i).le),
      ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ (decSort_pos hy i).le),
      one_div_mul_cancel hcard_pos.ne', Real.rpow_one, Real.rpow_one] at hpow
    exact hpow

/-- Weak log-majorization implies weak submajorization on positive tuples. -/
theorem WeaklyLogSubmajorizedBy.weaklySubmajorizedBy (h : WeaklyLogSubmajorizedBy x y) :
    WeaklySubmajorizedBy x y := by
  have hexp : ∀ u : Fin n → ℝ, (∀ i, 0 < u i) → Real.exp ∘ (Real.log ∘ u) = u := fun u hu ↦ by
    ext i; exact Real.exp_log (hu i)
  have hlog := (weaklyLogSubmajorizedBy_iff_weaklySubmajorizedBy_log.mp h).2.2
  have hcomp := hlog.comp_convexOn_mono convexOn_exp (Real.exp_monotone.monotoneOn _)
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)
  rwa [hexp x h.1, hexp y h.2.1] at hcomp

/-- Softplus product inequality: if `x ≺_{w log} y` and `p ≥ 0`, then
`∏ i, (1 + x i ^ p) ≤ ∏ i, (1 + y i ^ p)`. -/
theorem WeaklyLogSubmajorizedBy.prod_one_add_rpow_le (h : WeaklyLogSubmajorizedBy x y) {p : ℝ}
    (hp : 0 ≤ p) : ∏ i : Fin n, (1 + x i ^ p) ≤ ∏ i : Fin n, (1 + y i ^ p) := by
  have hp_log := (weaklyLogSubmajorizedBy_iff_weaklySubmajorizedBy_log.mp (h.rpow_of_nonneg hp)).2.2
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + Real.exp t)
  let f' : ℝ → ℝ := fun t ↦ Real.exp t / (1 + Real.exp t)
  let f'' : ℝ → ℝ := fun t ↦ Real.exp t / (1 + Real.exp t) ^ 2
  have hf_cont : ContinuousOn f Set.univ :=
    (Continuous.log (by fun_prop) fun t ↦ by positivity).continuousOn
  have hf' : ∀ t ∈ interior (Set.univ : Set ℝ),
      HasDerivWithinAt f (f' t) (interior Set.univ) t := fun t _ ↦
    ((Real.hasDerivAt_exp t).const_add 1 |>.log (by positivity)).hasDerivWithinAt
  have hf'' : ∀ t ∈ interior (Set.univ : Set ℝ),
      HasDerivWithinAt f' (f'' t) (interior Set.univ) t := fun t _ ↦ by
    have hdiv := (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1) (by positivity)
    have heq : (Real.exp t * (1 + Real.exp t) - Real.exp t * Real.exp t) /
        (1 + Real.exp t) ^ 2 = f'' t := by
      simp only [f'']; ring
    exact heq ▸ hdiv.hasDerivWithinAt
  have hf_conv : ConvexOn ℝ Set.univ f :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ hf_cont hf' hf''
      fun t _ ↦ by dsimp only [f'']; positivity
  have hf_mono : MonotoneOn f Set.univ := fun a _ b _ hab ↦
    Real.log_le_log (by positivity) (add_le_add_right (Real.exp_le_exp.mpr hab) 1)
  have hsum := (hp_log.comp_convexOn_mono hf_conv hf_mono
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _)).sum_le
  simp only [Function.comp_apply] at hsum
  have hterm : ∀ u : Fin n → ℝ, (∀ i, 0 < u i) →
      (∑ i : Fin n, f (Real.log (u i ^ p))) = Real.log (∏ i : Fin n, (1 + u i ^ p)) :=
    fun u hu ↦ by
      have hpos : ∀ i : Fin n, 1 + u i ^ p ≠ 0 := fun i ↦ by
        have hi : 0 < u i ^ p := Real.rpow_pos_of_pos (hu i) p
        linarith
      rw [Real.log_prod (s := Finset.univ) (f := fun i ↦ 1 + u i ^ p) fun i _ ↦ hpos i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [f, Real.exp_log (Real.rpow_pos_of_pos (hu i) p)]
  rw [hterm x h.1, hterm y h.2.1] at hsum
  exact (Real.log_le_log_iff
    (Finset.prod_pos fun i _ ↦ by have hi := Real.rpow_pos_of_pos (h.1 i) p; linarith)
    (Finset.prod_pos fun i _ ↦ by have hi := Real.rpow_pos_of_pos (h.2.1 i) p; linarith)).mp hsum

/-- **Power-mean criterion on `(0, 1)` plus `[1, ∞)`**: if positive tuples `x, y : Fin n → ℝ`
satisfy `x^p ≺_w y^p` for all `p ∈ (0, 1)` and all `p ≥ 1`, then `x ≺_{w log} y`. -/
theorem WeaklyLogSubmajorizedBy.of_forall_Ioo_weaklySubmajorizedBy
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h01 : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      WeaklySubmajorizedBy (fun i ↦ x i ^ p) (fun i ↦ y i ^ p))
    (h1 : ∀ p : ℝ, 1 ≤ p → WeaklySubmajorizedBy (fun i ↦ x i ^ p) (fun i ↦ y i ^ p)) :
    WeaklyLogSubmajorizedBy x y := by
  refine WeaklyLogSubmajorizedBy.of_forall_rpow_weaklySubmajorizedBy hx hy fun p hp ↦ ?_
  rcases lt_or_ge p 1 with hp1 | hp1
  · exact h01 p ⟨hp, hp1⟩
  · exact h1 p hp1

private lemma convexOn_Ioi_rpow {r : ℝ} (hr : r ≤ 0 ∨ 1 ≤ r) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ r) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Ioi (0 : ℝ)) :=
    continuousOn_id.rpow_const fun _ ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne'
  have hf' : ∀ t ∈ interior (Set.Ioi (0 : ℝ)),
      HasDerivWithinAt (fun s : ℝ ↦ s ^ r) (r * t ^ (r - 1)) (interior (Set.Ioi (0 : ℝ))) t := by
    rw [interior_Ioi]
    intro t ht
    exact (Real.hasStrictDerivAt_rpow_const_of_ne ht.ne' r).hasDerivAt.hasDerivWithinAt
  have hf'' : ∀ t ∈ interior (Set.Ioi (0 : ℝ)),
      HasDerivWithinAt (fun s : ℝ ↦ r * s ^ (r - 1)) (r * ((r - 1) * t ^ (r - 1 - 1)))
        (interior (Set.Ioi (0 : ℝ))) t := by
    rw [interior_Ioi]
    intro t ht
    exact ((Real.hasStrictDerivAt_rpow_const_of_ne ht.ne' (r - 1)).hasDerivAt.const_mul
      r).hasDerivWithinAt
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi (0 : ℝ)) hcont hf' hf'' fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  have hcoeff : 0 ≤ r * (r - 1) := by rcases hr with hr0 | hr1 <;> nlinarith
  have hpow : 0 ≤ t ^ (r - 1 - 1) := Real.rpow_nonneg ht.le _
  have heq : r * ((r - 1) * t ^ (r - 1 - 1)) = r * (r - 1) * t ^ (r - 1 - 1) := by ring
  rw [heq]
  exact mul_nonneg hcoeff hpow

/-- **Negative-power majorization transfer**: if positive tuples `x, y : Fin n → ℝ` satisfy
`x ≺ y`, then for every `p ≥ 0`, `(fun i ↦ x i ^ (-p)) ≺_w (fun i ↦ y i ^ (-p))`. -/
theorem rpow_neg_weaklySubmajorizedBy_of_majorizedBy (h : MajorizedBy x y)
    (hy : ∀ i, 0 < y i) {p : ℝ} (hp : 0 ≤ p) :
    WeaklySubmajorizedBy (fun i ↦ x i ^ (-p)) (fun i ↦ y i ^ (-p)) :=
  h.weaklySubmajorizedBy_comp_convexOn (convexOn_Ioi_rpow (Or.inl (neg_nonpos.mpr hp))) hy

/-- **Inverse weak log-majorization from majorization**: if positive tuples `x, y : Fin n → ℝ`
satisfy `x ≺ y`, then `(fun i ↦ (x i)⁻¹) ≺_{w log} (fun i ↦ (y i)⁻¹)`. -/
theorem WeaklyLogSubmajorizedBy.inv_of_majorizedBy (h : MajorizedBy x y)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    WeaklyLogSubmajorizedBy (fun i ↦ (x i)⁻¹) (fun i ↦ (y i)⁻¹) := by
  refine WeaklyLogSubmajorizedBy.of_forall_rpow_weaklySubmajorizedBy
    (fun i ↦ inv_pos.mpr (hx i)) (fun i ↦ inv_pos.mpr (hy i)) fun p hp ↦ ?_
  have hinv_eq : ∀ u : Fin n → ℝ, (∀ i, 0 < u i) →
      (fun i ↦ (u i)⁻¹ ^ p) = (fun i ↦ u i ^ (-p)) := fun u hu ↦ by
    ext i
    rw [Real.inv_rpow (hu i).le p, Real.rpow_neg (hu i).le p]
  rw [hinv_eq x hx, hinv_eq y hy]
  exact rpow_neg_weaklySubmajorizedBy_of_majorizedBy h hy hp.le

/-- **Convex power weak-submajorization transfer**: if nonnegative tuples `x, y : Fin n → ℝ`
satisfy `x ≺_w y`, then for every `p ≥ 1`, `(fun i ↦ x i ^ p) ≺_w (fun i ↦ y i ^ p)`. -/
theorem rpow_of_one_le_of_weaklySubmajorizedBy (h : WeaklySubmajorizedBy x y)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {p : ℝ} (hp : 1 ≤ p) :
    WeaklySubmajorizedBy (fun i ↦ x i ^ p) (fun i ↦ y i ^ p) := by
  have hconv_Ici : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := by
    refine ⟨convex_Ici (0 : ℝ), fun a ha b hb u v hu hv huv ↦ ?_⟩
    have hp_pos : 0 < p := by linarith
    have hlim : ∀ c : ℝ, Tendsto (fun ε : ℝ ↦ (c + ε) ^ p) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ p)) :=
      fun c ↦ by
        have hc : Continuous fun ε : ℝ ↦ (c + ε) ^ p :=
          (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hp_pos.le
        have ht := hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := (0 : ℝ))
        simpa only [add_zero] using ht.tendsto
    refine le_of_tendsto_of_tendsto (hlim (u * a + v * b))
      ((tendsto_const_nhds.mul (hlim a)).add (tendsto_const_nhds.mul (hlim b))) ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε
    have hεpos : 0 < ε := hε
    have heq_arg : (u * a + v * b) + ε = u * (a + ε) + v * (b + ε) := by
      calc (u * a + v * b) + ε
          = (u * a + v * b) + (u + v) * ε := by rw [huv, one_mul]
        _ = u * (a + ε) + v * (b + ε) := by ring
    rw [heq_arg]
    exact (convexOn_Ioi_rpow (Or.inr hp)).2 (show 0 < a + ε by linarith [Set.mem_Ici.mp ha])
      (show 0 < b + ε by linarith [Set.mem_Ici.mp hb]) hu hv huv
  have hmono_Ici : MonotoneOn (fun t : ℝ ↦ t ^ p) (Set.Ici (0 : ℝ)) :=
    fun a ha b _ hab ↦ Real.rpow_le_rpow ha hab (by linarith)
  exact h.comp_convexOn_mono hconv_Ici hmono_Ici hx hy

end WeakLogMajorization

section Witnesses

private lemma decSort_fin2_of_ge {a b : ℝ} (hab : b ≤ a) : decSort ![a, b] = ![a, b] :=
  decSort_eq_self_of_antitone fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

/-- `WeaklyLogSubmajorizedBy` is strictly weaker than `LogMajorizedBy`:
`![1, 1] ≺_{w log} ![2, 2]` holds while `![1, 1] ⊀_{log} ![2, 2]`. -/
theorem exists_weaklyLogSubmajorizedBy_not_logMajorizedBy :
    ∃ x y : Fin 2 → ℝ, WeaklyLogSubmajorizedBy x y ∧ ¬ LogMajorizedBy x y := by
  refine ⟨![1, 1], ![2, 2], ?_, ?_⟩
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num, fun k ↦ ?_⟩
    rw [decSort_fin2_of_ge le_rfl, decSort_fin2_of_ge le_rfl]
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
    · obtain rfl : k = 0 := by omega
      simp
    · have h1 : (Finset.univ.filter fun i : Fin 2 ↦ i.val < 1) = {0} := by
        ext i; fin_cases i <;> simp
      rw [prefixProd_def, prefixProd_def, h1]
      norm_num
    · rw [prefixProd_of_le (by omega), prefixProd_of_le (by omega)]
      norm_num [Fin.prod_univ_two]
  · rintro ⟨_, hprod⟩
    norm_num [Fin.prod_univ_two] at hprod

/-- `WeaklyLogSubmajorizedBy` and `WeaklySubmajorizedBy` are distinct:
`![3, 2] ≺_w ![5, 1]` holds (`3 ≤ 5` and `5 ≤ 6`), while `![3, 2] ⊀_{w log} ![5, 1]`
(`3 * 2 = 6 > 5`). -/
theorem exists_weaklySubmajorizedBy_not_weaklyLogSubmajorizedBy :
    ∃ x y : Fin 2 → ℝ, WeaklySubmajorizedBy x y ∧ ¬ WeaklyLogSubmajorizedBy x y := by
  refine ⟨![3, 2], ![5, 1], ?_, ?_⟩
  · rw [weaklySubmajorizedBy_def]
    intro k
    rw [decSort_fin2_of_ge (by norm_num), decSort_fin2_of_ge (by norm_num)]
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
    · obtain rfl : k = 0 := by omega
      simp
    · have h1 : (Finset.univ.filter fun i : Fin 2 ↦ i.val < 1) = {0} := by
        ext i; fin_cases i <;> simp
      rw [prefixSum_def, prefixSum_def, h1]
      norm_num
    · rw [prefixSum_of_le (by omega), prefixSum_of_le (by omega)]
      norm_num [Fin.sum_univ_two]
  · intro h
    have h2 := h.prod_le 2
    rw [decSort_fin2_of_ge (by norm_num), decSort_fin2_of_ge (by norm_num),
      prefixProd_of_le le_rfl, prefixProd_of_le le_rfl] at h2
    norm_num [Fin.prod_univ_two] at h2

end Witnesses

end Convex

namespace TauCeti.MajorizedBy

/-- **Negative-power majorization transfer**: if positive tuples `x, y : Fin n → ℝ` satisfy
`x ≺ y`, then for every `p ≥ 0`, `(fun i ↦ x i ^ (-p)) ≺_w (fun i ↦ y i ^ (-p))`. -/
theorem rpow_neg_weaklySubmajorizedBy {n : ℕ} {x y : Fin n → ℝ} (h : TauCeti.MajorizedBy x y)
    (hy : ∀ i, 0 < y i) {p : ℝ} (hp : 0 ≤ p) :
    TauCeti.WeaklySubmajorizedBy (fun i ↦ x i ^ (-p)) (fun i ↦ y i ^ (-p)) :=
  Convex.rpow_neg_weaklySubmajorizedBy_of_majorizedBy h hy hp

end TauCeti.MajorizedBy

namespace TauCeti.WeaklySubmajorizedBy

/-- **Convex power weak-submajorization transfer**: if nonnegative tuples `x, y : Fin n → ℝ`
satisfy `x ≺_w y`, then for every `p ≥ 1`, `(fun i ↦ x i ^ p) ≺_w (fun i ↦ y i ^ p)`. -/
theorem rpow_of_one_le {n : ℕ} {x y : Fin n → ℝ} (h : TauCeti.WeaklySubmajorizedBy x y)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {p : ℝ} (hp : 1 ≤ p) :
    TauCeti.WeaklySubmajorizedBy (fun i ↦ x i ^ p) (fun i ↦ y i ^ p) :=
  Convex.rpow_of_one_le_of_weaklySubmajorizedBy h hx hy hp

end TauCeti.WeaklySubmajorizedBy
