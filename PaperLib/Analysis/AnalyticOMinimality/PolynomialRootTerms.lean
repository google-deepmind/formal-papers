/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.Complexification.Weierstrass

/-!
# Term-Function Roots of Monic Polynomials in $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$

Develops algebraic and analytic closure properties of `FirstOrder.Language.IsTermFun` and
`FirstOrder.Language.IsQFDefinableIn` for `Real.anPowerFamily K` (especially `K = ⊥`, the rational
power-field family), and proves that all real roots of monic polynomials of fixed degree `d` are
uniformly parameterized by finitely many `anPowerFamily ⊥`-term functions via Tschirnhaus shift,
weighted blow-up, real Weierstrass preparation, and compactness.

## Main declarations

* `Real.isTFun_neg`, `Real.isTFun_sub`, `Real.isTermFun_inv`, `Real.isTermFun_div`,
  `Real.isTermFun_pow`, `Real.isTermFun_sum`, `Real.isTermFun_prod`, `Real.isTFun_comp`,
  `Real.isTermFun_powerUnaryFun`, `Real.isTermFun_abs_rpow_pos`,
  `Real.exists_isTermFun_eqOn_closedBall_of_analyticOnNhd`: closure properties of term functions
  in `Real.anPowerFamily K`.
* `Real.isQFDefinableIn_preimage_term`, `Real.isQFDefIn_of_semialg`,
  `Real.isQFDefIn_biUnion`, `Real.isQFDefIn_iUnion`: closure properties of
  quantifier-free definable sets in `Real.anPowerFamily K`.
* `Real.exists_termFun_roots_monic`: finite covering of all real roots of degree-`d` monic
  polynomials by `anPowerFamily ⊥`-term functions.
* `Real.exists_termFun_witness_poly_interval`: finite family of `anPowerFamily ⊥`-term functions
  realizing every simultaneous sign pattern of finitely many polynomials on `[-η, η]`.
-/

public section

open FirstOrder FirstOrder.Language Filter Metric Polynomial Set Topology
open scoped Polynomial

namespace Real

/-! ### 1. Closure Properties of Term Functions and QF-Definable Sets -/

theorem ratCast_mem_subfield (K : Subfield ℝ) (q : ℚ) : (q : ℝ) ∈ K := by
  have h : (q : ℝ) = K.subtype (q : K) := by simp
  rw [h]
  exact (q : K).property

theorem isTFun_neg {F : FunctionFamily} {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun F f) : IsTermFun F (fun x ↦ -f x) := by
  have h : (fun x ↦ -f x) = fun x ↦ (-1 : ℝ) * f x := funext fun x ↦ by ring
  rw [h]
  exact (IsTermFun.const (-1 : ℝ)).mul hf

theorem isTFun_sub {F : FunctionFamily} {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun F f) (hg : IsTermFun F g) : IsTermFun F (fun x ↦ f x - g x) := by
  have h : (fun x ↦ f x - g x) = fun x ↦ f x + -g x := funext fun x ↦ sub_eq_add_neg _ _
  rw [h]
  exact hf.add (isTFun_neg hg)

theorem isTermFun_pow {F : FunctionFamily} {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun F f) (k : ℕ) : IsTermFun F (fun x ↦ f x ^ k) := by
  induction k with
  | zero => simpa using IsTermFun.const (F := F) (n := n) (1 : ℝ)
  | succ k ih =>
    have h : (fun x ↦ f x ^ (k + 1)) = fun x ↦ f x ^ k * f x := funext fun x ↦ pow_succ _ _
    rw [h]
    exact ih.mul hf

theorem isTermFun_sum {F : FunctionFamily} {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ s, IsTermFun F (f i)) :
    IsTermFun F (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsTermFun.zero (F := F) (n := n)
  | @insert i s hi ih =>
    have h : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [h]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem isTermFun_prod {F : FunctionFamily} {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ s, IsTermFun F (f i)) :
    IsTermFun F (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsTermFun.const (F := F) (n := n) (1 : ℝ)
  | @insert i s hi ih =>
    have h : (fun x ↦ ∏ j ∈ insert i s, f j x) = fun x ↦ f i x * ∏ j ∈ s, f j x :=
      funext fun x ↦ Finset.prod_insert hi
    rw [h]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem isTFun_comp {F : FunctionFamily} {n k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : IsTermFun F f) {g : Fin k → (Fin n → ℝ) → ℝ}
    (hg : ∀ j : Fin k, IsTermFun F (g j)) :
    IsTermFun F (fun x ↦ f (fun j ↦ g j x)) := by
  induction hf with
  | proj i => exact hg i
  | const r => exact IsTermFun.const r
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | apply h hh _ _ ih => exact IsTermFun.apply h hh _ fun j ↦ ih j

theorem isTFun_mono {F₁ F₂ : FunctionFamily} (hF : ∀ n, F₁ n ⊆ F₂ n)
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun F₁ f) : IsTermFun F₂ f := by
  induction hf with
  | proj i => exact IsTermFun.proj i
  | const r => exact IsTermFun.const r
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | apply h hh _ _ ih => exact IsTermFun.apply h (hF _ hh) _ ih

theorem isTermFun_powerUnaryFun {K : Subfield ℝ} {n : ℕ} {r : ℝ} (hr : r ∈ K)
    {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun (anPowerFamily K) f) :
    IsTermFun (anPowerFamily K) (fun x ↦ powerUnaryFun r ![f x]) := by
  have hmem : powerUnaryFun r ∈ anPowerFamily K 1 :=
    Or.inr (powerUnaryFun_mem_powerFunctionFamily hr)
  convert IsTermFun.apply (powerUnaryFun r) hmem (fun _ ↦ f) (fun _ ↦ hf) using 1
  ext x; congr 1; ext i; fin_cases i; rfl

theorem isTermFun_inv {K : Subfield ℝ} {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun (anPowerFamily K) f) : IsTermFun (anPowerFamily K) (fun x ↦ (f x)⁻¹) := by
  have hm1 : (-1 : ℝ) ∈ K := neg_mem (one_mem K)
  have h1 := isTermFun_powerUnaryFun hm1 hf
  have h2 := isTermFun_powerUnaryFun hm1 (isTFun_neg hf)
  have heq : (fun x ↦ (f x)⁻¹) =
      fun x ↦ powerUnaryFun (-1) ![f x] - powerUnaryFun (-1) ![-f x] := by
    funext x
    have hp : ∀ y : ℝ, powerUnaryFun (-1) ![y] = if 0 < y then y ^ (-1 : ℝ) else 0 := fun y ↦ by
      simp [powerUnaryFun_apply]
    rw [hp (f x), hp (-f x)]
    rcases lt_trichotomy (f x) 0 with hlt | heq | hgt
    · have hneg : 0 < -f x := neg_pos.2 hlt
      rw [ite_eq_right (not_lt.2 hlt.le), ite_eq_left hneg, zero_sub, Real.rpow_neg_one, inv_neg,
        neg_neg]
    · rw [heq, neg_zero, ite_eq_right (lt_irrefl 0), sub_self, inv_zero]
    · rw [ite_eq_left hgt, ite_eq_right (not_lt.2 (neg_nonpos.2 hgt.le)), sub_zero,
        Real.rpow_neg_one]
  rw [heq]
  exact isTFun_sub h1 h2

theorem isTermFun_div {K : Subfield ℝ} {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun (anPowerFamily K) f) (hg : IsTermFun (anPowerFamily K) g) :
    IsTermFun (anPowerFamily K) (fun x ↦ f x / g x) := by
  have h : (fun x ↦ f x / g x) = fun x ↦ f x * (g x)⁻¹ := funext fun x ↦ div_eq_mul_inv _ _
  rw [h]
  exact hf.mul (isTermFun_inv hg)

theorem isTermFun_abs_rpow_pos {K : Subfield ℝ} {n : ℕ} {r : ℝ} (hr : r ∈ K) (hr0 : 0 < r)
    {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun (anPowerFamily K) f) :
    IsTermFun (anPowerFamily K) (fun x ↦ |f x| ^ r) := by
  have h1 := isTermFun_powerUnaryFun hr hf
  have h2 := isTermFun_powerUnaryFun hr (isTFun_neg hf)
  have heq : (fun x ↦ |f x| ^ r) =
      fun x ↦ powerUnaryFun r ![f x] + powerUnaryFun r ![-f x] := by
    funext x
    have hp : ∀ y : ℝ, powerUnaryFun r ![y] = if 0 < y then y ^ r else 0 := fun y ↦ by
      simp [powerUnaryFun_apply]
    rw [hp (f x), hp (-f x)]
    rcases lt_trichotomy (f x) 0 with hlt | heq | hgt
    · rw [ite_eq_right (not_lt.2 hlt.le), ite_eq_left (neg_pos.2 hlt), zero_add, abs_of_neg hlt]
    · rw [heq, neg_zero, ite_eq_right (lt_irrefl 0), add_zero, abs_zero, Real.zero_rpow hr0.ne']
    · rw [ite_eq_left hgt, ite_eq_right (not_lt.2 (neg_nonpos.2 hgt.le)), add_zero, abs_of_pos hgt]
  rw [heq]
  exact h1.add h2

theorem exists_isTermFun_eqOn_closedBall_of_analyticOnNhd {K : Subfield ℝ} {k : ℕ}
    {g : (Fin k → ℝ) → ℝ} {c : Fin k → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : AnalyticOnNhd ℝ g (closedBall c r)) :
    ∃ h : (Fin k → ℝ) → ℝ, IsTermFun (anPowerFamily K) h ∧
      EqOn h g (closedBall c r) := by
  let φ : (Fin k → ℝ) → (Fin k → ℝ) := fun u j ↦ c j + r * u j
  have hφ_an : ∀ u : Fin k → ℝ, AnalyticAt ℝ φ u := fun u ↦
    analyticAt_pi_iff.2 fun j ↦
      analyticAt_const.add (analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j).analyticAt u))
  have hφ_mem : ∀ u ∈ unitCube k, φ u ∈ closedBall c r := fun u hu ↦ by
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr.le]
    intro j
    have hj := mem_unitCube_iff.1 hu j
    have habs : |u j| ≤ 1 := abs_le.2 hj
    simpa [φ, Real.norm_eq_abs, abs_mul, abs_of_pos hr] using
      mul_le_mul_of_nonneg_left habs hr.le
  have hgφ : AnalyticOnNhd ℝ (g ∘ φ) (unitCube k) := fun u hu ↦
    (hg (φ u) (hφ_mem u hu)).comp (hφ_an u)
  let f₀ : (Fin k → ℝ) → ℝ := (unitCube k).indicator (g ∘ φ)
  have hf₀_mem : f₀ ∈ anPowerFamily K k :=
    Or.inl (indicator_unitCube_mem_restrictedAnalyticFamily hgφ)
  let h : (Fin k → ℝ) → ℝ := fun x ↦ f₀ (fun j ↦ (x j - c j) / r)
  refine ⟨h, IsTermFun.apply f₀ hf₀_mem _ fun j ↦
    isTermFun_div (isTFun_sub (IsTermFun.proj j) (IsTermFun.const (c j)))
      (IsTermFun.const r), fun x hx ↦ ?_⟩
  have hu : (fun j ↦ (x j - c j) / r) ∈ unitCube k := by
    rw [mem_unitCube_iff]
    intro j
    have hnorm : |x j - c j| ≤ r := by
      have := (pi_norm_le_iff_of_nonneg hr.le).1 (dist_eq_norm x c ▸ mem_closedBall.1 hx) j
      simpa [Real.norm_eq_abs] using this
    rw [← abs_le, abs_div, abs_of_pos hr]
    exact (div_le_one hr).2 hnorm
  have hφ_inv : φ (fun j ↦ (x j - c j) / r) = x := by
    funext j; simp only [φ]; field_simp [hr.ne']; ring
  simp only [h, f₀, Set.indicator_of_mem hu, Function.comp_apply, hφ_inv]

theorem isQFDefIn_mono {F₁ F₂ : FunctionFamily} (hF : ∀ n, F₁ n ⊆ F₂ n)
    {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsQFDefinableIn F₁ S) : IsQFDefinableIn F₂ S := by
  induction hS with
  | sublevel hf hg => exact IsQFDefinableIn.sublevel (isTFun_mono hF hf) (isTFun_mono hF hg)
  | empty => exact IsQFDefinableIn.empty
  | univ => exact IsQFDefinableIn.univ
  | compl _ ih => exact ih.compl
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂

theorem isQFDefIn_of_semialg (F : FunctionFamily) {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) : IsQFDefinableIn F S :=
  isQFDefIn_mono (fun _ ↦ empty_subset _)
    (isQFDefinableIn_emptyFunctionFamily_iff.2 hS)

theorem isQFDefinableIn_preimage_term {F : FunctionFamily} {n k : ℕ} {S : Set (Fin k → ℝ)}
    (hS : IsQFDefinableIn F S) {g : Fin k → (Fin n → ℝ) → ℝ}
    (hg : ∀ j : Fin k, IsTermFun F (g j)) :
    IsQFDefinableIn F {x : Fin n → ℝ | (fun j ↦ g j x) ∈ S} := by
  induction hS with
  | @sublevel f₁ f₂ hf₁ hf₂ =>
    exact IsQFDefinableIn.sublevel (isTFun_comp hf₁ hg) (isTFun_comp hf₂ hg)
  | empty => exact IsQFDefinableIn.empty.of_eq (by ext; simp)
  | univ => exact IsQFDefinableIn.univ.of_eq (by ext; simp)
  | compl _ ih => exact ih.compl.of_eq (by ext; simp)
  | union _ _ ih₁ ih₂ => exact (ih₁.union ih₂).of_eq (by ext; simp)
  | inter _ _ ih₁ ih₂ => exact (ih₁.inter ih₂).of_eq (by ext; simp)

theorem isQFDefIn_biUnion {F : FunctionFamily} {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (Fin n → ℝ)) (hA : ∀ i ∈ s, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsQFDefinableIn.empty.of_eq (by ext; simp)
  | @insert i s hi ih =>
    refine ((hA i (Finset.mem_insert_self i s)).union
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))).of_eq ?_
    ext x; simp

theorem isQFDefIn_iUnion {F : FunctionFamily} {n : ℕ} {ι : Type*} [Finite ι]
    (A : ι → Set (Fin n → ℝ)) (hA : ∀ i, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋃ i, A i) :=
  (isQFDefIn_biUnion (Set.toFinite (Set.univ : Set ι)).toFinset A fun i _ ↦ hA i).of_eq
    (by ext; simp)

theorem isQFDefinableIn_biInter {F : FunctionFamily} {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Set (Fin n → ℝ)) (hA : ∀ i ∈ s, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsQFDefinableIn.univ.of_eq (by ext; simp)
  | @insert i s hi ih =>
    refine ((hA i (Finset.mem_insert_self i s)).inter
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))).of_eq ?_
    ext x; simp

theorem isQFDefIn_iInter {F : FunctionFamily} {n : ℕ} {ι : Type*} [Finite ι]
    (A : ι → Set (Fin n → ℝ)) (hA : ∀ i, IsQFDefinableIn F (A i)) :
    IsQFDefinableIn F (⋂ i, A i) :=
  (isQFDefinableIn_biInter (Set.toFinite (Set.univ : Set ι)).toFinset A fun i _ ↦ hA i).of_eq
    (by ext; simp)

/-! ### 2. Polynomial Root Bounds, Tschirnhaus Shift, and Vanishing Order -/

private lemma cauchy_root_bound {d : ℕ} {c : Fin d → ℝ} (hc : ∀ i, |c i| ≤ 1)
    {v : ℝ} (hv : (TauCeti.Polynomial.monicOfCoeff c).eval v = 0) : |v| ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have hv1 : 1 < |v| := by linarith
  have hsum : |∑ i : Fin d, c i * v ^ (i : ℕ)| < |v| ^ d := by
    calc |∑ i : Fin d, c i * v ^ (i : ℕ)|
        ≤ ∑ i : Fin d, |c i * v ^ (i : ℕ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, |v| ^ (i : ℕ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_pow]
          exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg v) _) (hc i)
      _ = ∑ i ∈ Finset.range d, |v| ^ i := Fin.sum_univ_eq_sum_range (fun i ↦ |v| ^ i) d
      _ = (|v| ^ d - 1) / (|v| - 1) := by
          have hne : |v| - 1 ≠ 0 := sub_ne_zero.2 hv1.ne'
          rw [eq_div_iff hne, geom_sum_mul]
      _ < |v| ^ d := by
          have hsub : 1 < |v| - 1 := by linarith
          have hpos : 0 < |v| - 1 := by linarith
          rw [div_lt_iff₀ hpos]
          have hpow : 1 ≤ |v| ^ d := one_le_pow₀ hv1.le
          nlinarith
  rw [TauCeti.Polynomial.eval_monicOfCoeff] at hv
  have heq : |v ^ d| = |∑ i : Fin d, c i * v ^ (i : ℕ)| := by
    have : v ^ d = -(∑ i : Fin d, c i * v ^ (i : ℕ)) := eq_neg_of_add_eq_zero_left hv
    rw [this, abs_neg]
  rw [abs_pow] at heq
  linarith

private lemma analyticAt_eval_monicOfCoeff (d : ℕ) (p : (Fin d → ℝ) × ℝ) :
    AnalyticAt ℝ (fun q : (Fin d → ℝ) × ℝ ↦
      (TauCeti.Polynomial.monicOfCoeff q.1).eval q.2) p := by
  have heq : (fun q : (Fin d → ℝ) × ℝ ↦ (TauCeti.Polynomial.monicOfCoeff q.1).eval q.2) =
      fun q ↦ q.2 ^ d + ∑ i : Fin d, q.1 i * q.2 ^ (i : ℕ) := by
    funext q; exact TauCeti.Polynomial.eval_monicOfCoeff q.1 q.2
  rw [heq]
  refine (analyticAt_snd.fun_pow d).add (Finset.analyticAt_fun_sum _ fun i _ ↦ ?_)
  have h1 : AnalyticAt ℝ (fun q : (Fin d → ℝ) × ℝ ↦ q.1 i) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).analyticAt p.1).comp
      analyticAt_fst
  exact h1.fun_mul (analyticAt_snd.fun_pow (i : ℕ))

private lemma analyticOrderAt_poly_lt {d : ℕ} (hd : 2 ≤ d) {c : Fin d → ℝ}
    (hc_last : c ⟨d - 1, by omega⟩ = 0) {i₀ : Fin d} (hci₀ : c i₀ ≠ 0) (v₀ : ℝ) :
    ∃ k < d, analyticOrderAt (fun v : ℝ ↦ (TauCeti.Polynomial.monicOfCoeff c).eval v) v₀ = k := by
  let P : ℝ[X] := TauCeti.Polynomial.monicOfCoeff c
  let Q : ℝ[X] := P.comp (X + C v₀)
  have hP_monic : P.Monic := TauCeti.Polynomial.monic_monicOfCoeff c
  have hP_deg : P.natDegree = d := TauCeti.Polynomial.natDegree_monicOfCoeff c
  have hQ_monic : Q.Monic := hP_monic.comp (monic_X_add_C v₀) (by simp)
  have hQ_deg : Q.natDegree = d := by
    rw [natDegree_comp, hP_deg, natDegree_X_add_C, mul_one]
  have hQ_ne : ∃ j < d, Q.coeff j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hQ_eq : Q = X ^ d := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
      rcases lt_trichotomy m d with hlt | rfl | hgt
      · simp [hall m hlt, hlt.ne]
      · simp [← hQ_deg, hQ_monic.coeff_natDegree]
      · simp [coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt), hgt.ne']
    have hP_eq : P = (X - C v₀) ^ d := by
      have hcomp : P = Q.comp (X - C v₀) := by
        simp [Q, Polynomial.comp_assoc]
      rw [hcomp, hQ_eq, pow_comp, X_comp]
    have hcoeff_last : P.coeff (d - 1) = -((d : ℝ) * v₀) := by
      rw [hP_eq, sub_eq_add_neg, add_pow]
      simp only [finsetSum_coeff]
      have hterm : ∀ m ∈ Finset.range (d + 1),
          (X ^ m * (-C v₀) ^ (d - m) * (d.choose m : ℝ[X])).coeff (d - 1) =
            if m = d - 1 then -((d : ℝ) * v₀) else 0 := by
        intro m hm
        have hmd : m ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        rw [← C_neg, ← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ m),
          coeff_C_mul, coeff_X_pow]
        by_cases h1 : m = d - 1
        · subst h1
          have hd1 : d - (d - 1) = 1 := by omega
          rw [ite_eq_left rfl, ite_eq_left rfl, ← Nat.choose_symm (by omega : d - 1 ≤ d),
            hd1, pow_one, Nat.choose_one_right]
          ring
        · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [show d - 1 ∈ Finset.range (d + 1) from Finset.mem_range.2 (by omega)]
    have hlast0 : P.coeff (d - 1) = 0 := by
      have hidx : d - 1 = ((⟨d - 1, by omega⟩ : Fin d) : ℕ) := rfl
      rw [hidx]
      exact (TauCeti.Polynomial.coeff_monicOfCoeff c ⟨d - 1, by omega⟩).trans hc_last
    have hv₀0 : v₀ = 0 := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
      nlinarith
    have hP_xd : P = X ^ d := by simpa [hv₀0] using hP_eq
    have : c i₀ = 0 := by
      have := congrArg (fun p : ℝ[X] ↦ p.coeff (i₀ : ℕ)) hP_xd
      rw [TauCeti.Polynomial.coeff_monicOfCoeff] at this
      simpa [i₀.isLt.ne] using this
    exact hci₀ this
  classical
  let k : ℕ := Nat.find hQ_ne
  have hk_lt : k < d := (Nat.find_spec hQ_ne).1
  have hk_ne : Q.coeff k ≠ 0 := (Nat.find_spec hQ_ne).2
  have hk_min : ∀ j < k, Q.coeff j = 0 := fun j hj ↦ by
    have h := Nat.find_min hQ_ne hj
    push Not at h
    exact h (hj.trans hk_lt)
  have hQ_div : X ^ k ∣ Q := by
    rw [Polynomial.X_pow_dvd_iff]
    exact hk_min
  obtain ⟨R, hQR⟩ := hQ_div
  have hR0 : R.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    have hcoeff : Q.coeff k = R.coeff 0 := by
      simpa [hQR] using coeff_X_pow_mul R k 0
    exact hcoeff ▸ hk_ne
  refine ⟨k, hk_lt, ?_⟩
  have heq : (fun v : ℝ ↦ P.eval v) = fun v ↦ (v - v₀) ^ k * R.eval (v - v₀) := by
    funext v
    have h1 : P.eval v = Q.eval (v - v₀) := by
      simp [Q, Polynomial.eval_comp]
    rw [h1, hQR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [heq]
  have hR_an : AnalyticAt ℝ (fun v : ℝ ↦ R.eval (v - v₀)) v₀ := by
    simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.analyticAt_fun_sum _ fun n _ ↦
      analyticAt_const.fun_mul ((analyticAt_id.sub analyticAt_const).fun_pow n)
  have hR_ord : analyticOrderAt (fun v : ℝ ↦ R.eval (v - v₀)) v₀ = 0 :=
    hR_an.analyticOrderAt_eq_zero.2 (by simpa using hR0)
  have hsub_an : AnalyticAt ℝ (fun v : ℝ ↦ v - v₀) v₀ := analyticAt_id.sub analyticAt_const
  have hpow_an : AnalyticAt ℝ (fun v : ℝ ↦ (v - v₀) ^ k) v₀ := hsub_an.fun_pow k
  have hpow_ord : analyticOrderAt (fun v : ℝ ↦ (v - v₀) ^ k) v₀ = k := by
    change analyticOrderAt ((fun v : ℝ ↦ v - v₀) ^ k) v₀ = k
    rw [analyticOrderAt_pow hsub_an]
    have hsub : analyticOrderAt (fun v : ℝ ↦ v - v₀) v₀ = 1 :=
      analyticOrderAt_id_sub_const_self (𝕜 := ℝ) (c := v₀)
    rw [hsub, nsmul_eq_mul, mul_one]
  exact (analyticOrderAt_mul hpow_an hR_an).trans (by rw [hpow_ord, hR_ord, add_zero])

private lemma tschirnhaus_shift {d : ℕ} (hd : 2 ≤ d) :
    ∃ (s : (Fin d → ℝ) → ℝ) (b : Fin d → (Fin d → ℝ) → ℝ),
      IsTermFun (anPowerFamily ⊥) s ∧
      (∀ i, IsTermFun (anPowerFamily ⊥) (b i)) ∧
      (∀ a, b ⟨d - 1, by omega⟩ a = 0) ∧
      (∀ a t, (TauCeti.Polynomial.monicOfCoeff a).eval t =
        (TauCeti.Polynomial.monicOfCoeff (fun i ↦ b i a)).eval (t - s a)) := by
  let s : (Fin d → ℝ) → ℝ := fun a ↦ -(a ⟨d - 1, by omega⟩ / (d : ℝ))
  let Q (a : Fin d → ℝ) : ℝ[X] :=
    (TauCeti.Polynomial.monicOfCoeff a).comp (X + C (s a))
  let b : Fin d → (Fin d → ℝ) → ℝ := fun i a ↦ (Q a).coeff (i : ℕ)
  have hs_term : IsTermFun (anPowerFamily ⊥) s :=
    isTFun_neg (isTermFun_div (IsTermFun.proj ⟨d - 1, by omega⟩) (IsTermFun.const (d : ℝ)))
  have hQ_coeff : ∀ (j : ℕ) (a : Fin d → ℝ),
      (Q a).coeff j = (if j ≤ d then (d.choose j : ℝ) * (s a) ^ (d - j) else 0) +
        ∑ i : Fin d, if j ≤ (i : ℕ) then
          a i * ((i : ℕ).choose j : ℝ) * (s a) ^ ((i : ℕ) - j) else 0 := by
    intro j a
    have hcomp_pow : ∀ m : ℕ, ((X + C (s a)) ^ m : ℝ[X]).coeff j =
        if j ≤ m then (m.choose j : ℝ) * (s a) ^ (m - j) else 0 := by
      intro m
      rw [add_pow]
      simp only [finsetSum_coeff]
      have hterm : ∀ r ∈ Finset.range (m + 1),
          (X ^ r * (C (s a)) ^ (m - r) * (m.choose r : ℝ[X])).coeff j =
            if r = j then (m.choose j : ℝ) * (s a) ^ (m - j) else 0 := by
        intro r _
        rw [← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ r),
          coeff_C_mul, coeff_X_pow]
        by_cases h1 : r = j
        · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
        · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hjm : j ≤ m
      · rw [ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le hjm)), ite_eq_left hjm]
      · rw [ite_eq_right (by simp [Finset.mem_range]; omega), ite_eq_right hjm]
    have hmonic_eq : TauCeti.Polynomial.monicOfCoeff a =
        X ^ d + ∑ i : Fin d, C (a i) * X ^ (i : ℕ) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
      rw [coeff_add, coeff_X_pow, finsetSum_coeff]
      simp_rw [coeff_C_mul, coeff_X_pow]
      rcases lt_trichotomy m d with hlt | rfl | hgt
      · rw [TauCeti.Polynomial.coeff_monicOfCoeff a ⟨m, hlt⟩, ite_eq_right hlt.ne, zero_add,
          Finset.sum_eq_single ⟨m, hlt⟩]
        · simp
        · intro i _ hi
          have hne : m ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [TauCeti.Polynomial.coeff_monicOfCoeff_self, ite_eq_left rfl,
          Finset.sum_eq_zero fun i _ ↦ by simp [i.isLt.ne'], add_zero]
      · rw [coeff_eq_zero_of_natDegree_lt
            (by rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; exact hgt),
          ite_eq_right hgt.ne', zero_add,
          Finset.sum_eq_zero (fun i _ ↦ by simp [(i.isLt.trans hgt).ne'])]
    have hsum_comp : ∀ (S : Finset (Fin d)) (g : Fin d → ℝ[X]) (q : ℝ[X]),
        (∑ i ∈ S, g i).comp q = ∑ i ∈ S, (g i).comp q := by
      intro S g q
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih => rw [Finset.sum_insert hi, add_comp, ih, Finset.sum_insert hi]
    have hQa : Q a = (X + C (s a)) ^ d + ∑ i : Fin d, C (a i) * (X + C (s a)) ^ (i : ℕ) := by
      simp only [Q, hmonic_eq, add_comp, pow_comp, X_comp, hsum_comp, mul_comp, C_comp]
    rw [hQa, coeff_add, finsetSum_coeff, hcomp_pow d]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_C_mul, hcomp_pow (i : ℕ)]
    split_ifs <;> ring
  have hb_term : ∀ i : Fin d, IsTermFun (anPowerFamily ⊥) (b i) := by
    intro i
    have heq : b i = fun a ↦ ((d.choose (i : ℕ) : ℝ) * (s a) ^ (d - (i : ℕ))) +
        ∑ k : Fin d, if (i : ℕ) ≤ (k : ℕ) then
          a k * ((k : ℕ).choose (i : ℕ) : ℝ) * (s a) ^ ((k : ℕ) - (i : ℕ)) else 0 := by
      funext a
      simp only [b, hQ_coeff (i : ℕ) a, ite_eq_left i.isLt.le]
    rw [heq]
    refine ((IsTermFun.const _).mul (isTermFun_pow hs_term _)).add
      (isTermFun_sum Finset.univ _ fun k _ ↦ ?_)
    by_cases hik : (i : ℕ) ≤ (k : ℕ)
    · simpa [hik] using ((IsTermFun.proj k).mul (IsTermFun.const _)).mul
        (isTermFun_pow hs_term _)
    · simpa [hik] using IsTermFun.zero
  have hb_last : ∀ a, b ⟨d - 1, by omega⟩ a = 0 := by
    intro a
    simp only [b, hQ_coeff (d - 1) a, ite_eq_left (by omega : d - 1 ≤ d)]
    have hsum : ∑ i : Fin d, (if d - 1 ≤ (i : ℕ) then
        a i * ((i : ℕ).choose (d - 1) : ℝ) * (s a) ^ ((i : ℕ) - (d - 1)) else 0) =
        a ⟨d - 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
      · simp [Nat.choose_self]
      · intro i _ hi
        have hnot : ¬ (d - 1 ≤ (i : ℕ)) := fun hle ↦
          hi (Fin.ext (by dsimp only; omega))
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hd1 : d - (d - 1) = 1 := by omega
    rw [← Nat.choose_symm (by omega : d - 1 ≤ d), hd1, pow_one, Nat.choose_one_right]
    simp only [s]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp [hd0]
    ring
  refine ⟨s, b, hs_term, hb_term, hb_last, fun a t ↦ ?_⟩
  have hQ_monic : (Q a).Monic :=
    (TauCeti.Polynomial.monic_monicOfCoeff a).comp (monic_X_add_C (s a)) (by simp)
  have hQ_deg : (Q a).natDegree = d := by
    rw [natDegree_comp, TauCeti.Polynomial.natDegree_monicOfCoeff, natDegree_X_add_C, mul_one]
  have hQ_eq : TauCeti.Polynomial.monicOfCoeff (fun i ↦ b i a) = Q a :=
    TauCeti.Polynomial.monicOfCoeff_coeff hQ_monic hQ_deg
  rw [hQ_eq]
  simp [Q, Polynomial.eval_comp]

/-! ### 3. Finite Covering of Monic Polynomial Roots by Term Functions -/

/-- **Term-function covering of monic polynomial roots.** For every degree `d : ℕ`, there exist
finitely many `anPowerFamily ⊥`-term functions `ρ : Fin N → (Fin d → ℝ) → ℝ` such that every real
root of `TauCeti.Polynomial.monicOfCoeff a` is attained by `ρ j a` for some `j`. -/
theorem exists_termFun_roots_monic (d : ℕ) :
    ∃ (N : ℕ) (ρ : Fin N → (Fin d → ℝ) → ℝ),
      (∀ j, IsTermFun (anPowerFamily ⊥) (ρ j)) ∧
      (∀ (a : Fin d → ℝ) (t : ℝ),
        (TauCeti.Polynomial.monicOfCoeff a).eval t = 0 → ∃ j : Fin N, ρ j a = t) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases d with _ | _ | d'
    · refine ⟨0, Fin.elim0, fun j ↦ j.elim0, fun a t ht ↦ ?_⟩
      simp at ht
    · refine ⟨1, fun _ a ↦ -a 0, fun _ ↦ isTFun_neg (IsTermFun.proj 0), fun a t ht ↦ ?_⟩
      refine ⟨0, ?_⟩
      simp only [TauCeti.Polynomial.eval_monicOfCoeff, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Fin.val_zero, pow_zero, mul_one, Nat.zero_add, pow_one, add_zero] at ht
      dsimp only
      linarith
    · set d := d' + 2
      have hd : 2 ≤ d := by omega
      obtain ⟨s, b, hs_term, hb_term, hb_last, hshift⟩ := tschirnhaus_shift hd
      have hbranch : ∀ (i₀ : Fin d) (ε : Bool),
          ∃ (M : ℕ) (τ : Fin M → (Fin d → ℝ) → ℝ),
            (∀ m, IsTermFun (anPowerFamily ⊥) (τ m)) ∧
            (∀ (c : Fin d → ℝ) (v : ℝ),
              (∀ i, |c i| ≤ 1) → c i₀ = (if ε then (1 : ℝ) else -1) →
              c ⟨d - 1, by omega⟩ = 0 →
              (TauCeti.Polynomial.monicOfCoeff c).eval v = 0 →
              ∃ m : Fin M, τ m c = v) := by
        intro i₀ ε
        let valε : ℝ := if ε then 1 else -1
        have hvalε_ne : valε ≠ 0 := by cases ε <;> norm_num [valε]
        let K : Set ((Fin d → ℝ) × ℝ) :=
          {p | (∀ i, |p.1 i| ≤ 1) ∧ p.1 i₀ = valε ∧ p.1 ⟨d - 1, by omega⟩ = 0 ∧ |p.2| ≤ 2}
        have hK_cpt : IsCompact K := by
          have hbox : IsCompact ((closedBall (0 : Fin d → ℝ) 1) ×ˢ (closedBall (0 : ℝ) 2)) :=
            (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
          have hK_sub : K ⊆ (closedBall (0 : Fin d → ℝ) 1) ×ˢ (closedBall (0 : ℝ) 2) := by
            rintro ⟨c, v⟩ ⟨hc1, _, _, hv2⟩
            refine ⟨?_, ?_⟩
            · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
              intro i; simpa [Real.norm_eq_abs] using hc1 i
            · simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hv2
          have hK_cl : IsClosed K := by
            have h1 : IsClosed {p : (Fin d → ℝ) × ℝ | ∀ i, |p.1 i| ≤ 1} := by
              rw [Set.ofPred_forall]
              exact isClosed_iInter fun i ↦ isClosed_le
                (((continuous_apply i).comp continuous_fst).abs) continuous_const
            have h2 : IsClosed {p : (Fin d → ℝ) × ℝ | p.1 i₀ = valε} :=
              isClosed_eq ((continuous_apply i₀).comp continuous_fst) continuous_const
            have h3 : IsClosed {p : (Fin d → ℝ) × ℝ | p.1 ⟨d - 1, by omega⟩ = 0} :=
              isClosed_eq ((continuous_apply (⟨d - 1, by omega⟩ : Fin d)).comp continuous_fst)
                continuous_const
            have h4 : IsClosed {p : (Fin d → ℝ) × ℝ | |p.2| ≤ 2} :=
              isClosed_le continuous_snd.abs continuous_const
            exact h1.inter (h2.inter (h3.inter h4))
          exact hbox.of_isClosed_subset hK_cl hK_sub
        have hlocal : ∀ p ∈ K, ∃ (r δ : ℝ), 0 < r ∧ 0 < δ ∧
            ∃ (M : ℕ) (τ : Fin M → (Fin d → ℝ) → ℝ),
              (∀ m, IsTermFun (anPowerFamily ⊥) (τ m)) ∧
              (∀ c ∈ ball p.1 r, ∀ v ∈ ball p.2 δ,
                (TauCeti.Polynomial.monicOfCoeff c).eval v = 0 →
                ∃ m : Fin M, τ m c = v) := by
          rintro ⟨c₀, v₀⟩ ⟨_, hc₀_i₀, hc₀_last, _⟩
          dsimp only at hc₀_i₀ hc₀_last
          have hci₀_ne : c₀ i₀ ≠ 0 := by rw [hc₀_i₀]; exact hvalε_ne
          obtain ⟨k, hk_lt, hk_ord⟩ := analyticOrderAt_poly_lt hd hc₀_last hci₀_ne v₀
          obtain ⟨α, u, hα_at, _, hu_at, hu0, hprep⟩ :=
            (analyticAt_eval_monicOfCoeff d (c₀, v₀)).exists_weierstrassPreparation_real hk_ord
          have hnhd_α : ∀ᶠ c in 𝓝 c₀, ∀ j : Fin k, AnalyticAt ℝ (α j) c :=
            Filter.eventually_all.2 fun j ↦ (hα_at j).eventually_analyticAt
          have hnhd_u : ∀ᶠ q in 𝓝 (c₀, v₀), u q ≠ 0 ∧
              (TauCeti.Polynomial.monicOfCoeff q.1).eval q.2 =
                (TauCeti.Polynomial.monicOfCoeff (fun j ↦ α j q.1)).eval (q.2 - v₀) * u q :=
            (hu_at.continuousAt.eventually_ne hu0).and hprep
          obtain ⟨r₁, hr₁, hball_α⟩ := Metric.mem_nhds_iff.1 hnhd_α
          obtain ⟨r₂, hr₂, hball_u⟩ := Metric.mem_nhds_iff.1 hnhd_u
          let r : ℝ := min (r₁ / 2) (r₂ / 2)
          have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
          have hα_cb : ∀ j : Fin k, AnalyticOnNhd ℝ (α j) (closedBall c₀ r) := fun j c hc ↦
            hball_α ((mem_closedBall.1 hc).trans_lt
              ((min_le_left _ _).trans_lt (half_lt_self hr₁))) j
          choose α_term hα_term hα_eqOn using fun j : Fin k ↦
            exists_isTermFun_eqOn_closedBall_of_analyticOnNhd (K := ⊥) hr (hα_cb j)
          obtain ⟨M, σ, hσ_term, hσ_roots⟩ := ih k hk_lt
          refine ⟨r, r, hr, hr, M, fun m c ↦ v₀ + σ m (fun j ↦ α_term j c),
            fun m ↦ (IsTermFun.const v₀).add (isTFun_comp (hσ_term m) hα_term),
            fun c hc v hv hzero ↦ ?_⟩
          have hq_mem : (c, v) ∈ ball (c₀, v₀) r₂ := by
            rw [mem_ball, Prod.dist_eq]
            exact max_lt ((mem_ball.1 hc).trans ((min_le_right _ _).trans_lt (half_lt_self hr₂)))
              ((mem_ball.1 hv).trans ((min_le_right _ _).trans_lt (half_lt_self hr₂)))
          obtain ⟨hu_ne, hfac⟩ := hball_u hq_mem
          rw [hfac, mul_eq_zero] at hzero
          have hpoly0 : (TauCeti.Polynomial.monicOfCoeff (fun j ↦ α j c)).eval (v - v₀) = 0 :=
            hzero.resolve_right hu_ne
          have hα_eq : (fun j ↦ α_term j c) = fun j ↦ α j c :=
            funext fun j ↦ hα_eqOn j (ball_subset_closedBall hc)
          rw [← hα_eq] at hpoly0
          obtain ⟨m, hm⟩ := hσ_roots (fun j ↦ α_term j c) (v - v₀) hpoly0
          exact ⟨m, by linarith⟩
        choose r δ hr hδ M τ hτ_term hτ_cov using fun p : K ↦ hlocal p.val p.property
        let U : K → Set ((Fin d → ℝ) × ℝ) := fun p ↦ ball p.val.1 (r p) ×ˢ ball p.val.2 (δ p)
        have hU_open : ∀ p : K, IsOpen (U p) := fun p ↦ isOpen_ball.prod isOpen_ball
        have hK_cov : K ⊆ ⋃ p : K, U p := fun p hp ↦
          mem_iUnion.2 ⟨⟨p, hp⟩, ⟨mem_ball_self (hr ⟨p, hp⟩), mem_ball_self (hδ ⟨p, hp⟩)⟩⟩
        obtain ⟨F, hF_cov⟩ := hK_cpt.elim_finite_subcover U hU_open hK_cov
        let Idx := Σ p : F, Fin (M p.val)
        let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
        refine ⟨Fintype.card Idx, fun idx ↦ τ (e.symm idx).1.val (e.symm idx).2,
          fun idx ↦ hτ_term (e.symm idx).1.val (e.symm idx).2,
          fun c v hc1 hci₀ hclast hzero ↦ ?_⟩
        have hv2 : |v| ≤ 2 := cauchy_root_bound hc1 hzero
        have hpK : (c, v) ∈ K := ⟨hc1, hci₀, hclast, hv2⟩
        obtain ⟨p, hpF, hcvU⟩ := mem_iUnion₂.1 (hF_cov hpK)
        obtain ⟨m, hm⟩ := hτ_cov p c hcvU.1 v hcvU.2 hzero
        refine ⟨e ⟨⟨p, hpF⟩, m⟩, ?_⟩
        dsimp only
        rw [Equiv.symm_apply_apply]
        exact hm
      choose M τ hτ_term hτ_cov using hbranch
      let expIdx (i₀ : Fin d) : ℝ := (1 : ℚ) / ((d - (i₀ : ℕ) : ℕ) : ℚ)
      have hexp_mem : ∀ i₀ : Fin d, expIdx i₀ ∈ (⊥ : Subfield ℝ) := fun i₀ ↦ by
        simpa [expIdx] using ratCast_mem_subfield ⊥ ((1 : ℚ) / ((d - (i₀ : ℕ) : ℕ) : ℚ))
      have hexp_pos : ∀ i₀ : Fin d, 0 < expIdx i₀ := fun i₀ ↦ by
        have : (0 : ℝ) < (d - (i₀ : ℕ) : ℕ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt i₀.isLt)
        simp only [expIdx]; push_cast; exact one_div_pos.2 this
      let lam (i₀ : Fin d) (a : Fin d → ℝ) : ℝ := |b i₀ a| ^ expIdx i₀
      have hlam_term : ∀ i₀ : Fin d, IsTermFun (anPowerFamily ⊥) (lam i₀) := fun i₀ ↦
        isTermFun_abs_rpow_pos (hexp_mem i₀) (hexp_pos i₀) (hb_term i₀)
      let cScaled (i₀ : Fin d) (i : Fin d) (a : Fin d → ℝ) : ℝ :=
        b i a / (lam i₀ a) ^ (d - (i : ℕ))
      have hcScaled_term : ∀ i₀ i : Fin d, IsTermFun (anPowerFamily ⊥) (cScaled i₀ i) :=
        fun i₀ i ↦ isTermFun_div (hb_term i) (isTermFun_pow (hlam_term i₀) (d - (i : ℕ)))
      let TotalIdx := Option (Σ p : Fin d × Bool, Fin (M p.1 p.2))
      let eTot : TotalIdx ≃ Fin (Fintype.card TotalIdx) := Fintype.equivFin TotalIdx
      let ρfun : TotalIdx → (Fin d → ℝ) → ℝ
        | none => s
        | some ⟨⟨i₀, ε⟩, m⟩ => fun a ↦ s a + lam i₀ a * τ i₀ ε m (fun i ↦ cScaled i₀ i a)
      have hρ_term : ∀ idx : TotalIdx, IsTermFun (anPowerFamily ⊥) (ρfun idx) := by
        rintro (_ | ⟨⟨i₀, ε⟩, m⟩)
        · exact hs_term
        · exact hs_term.add ((hlam_term i₀).mul
            (isTFun_comp (hτ_term i₀ ε m) (fun i ↦ hcScaled_term i₀ i)))
      refine ⟨Fintype.card TotalIdx, fun idx ↦ ρfun (eTot.symm idx),
        fun idx ↦ hρ_term (eTot.symm idx), fun a t hzero ↦ ?_⟩
      rw [hshift a t] at hzero
      by_cases hall0 : ∀ i : Fin d, b i a = 0
      · have hu0 : (t - s a) ^ d = 0 := by
          simpa [TauCeti.Polynomial.eval_monicOfCoeff, hall0] using hzero
        have hts : t = s a := sub_eq_zero.1 (eq_zero_of_pow_eq_zero hu0)
        exact ⟨eTot none, by simp [ρfun, hts]⟩
      · push Not at hall0
        obtain ⟨i_nz, hi_nz⟩ := hall0
        have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i_nz, Finset.mem_univ _⟩
        obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ lam i a) hne_univ
        have hlam_pos : 0 < lam i₀ a := by
          have hpos_nz : 0 < lam i_nz a :=
            Real.rpow_pos_of_pos (abs_pos.2 hi_nz) _
          exact hpos_nz.trans_le (hi₀_max i_nz (Finset.mem_univ _))
        have hbi₀_ne : b i₀ a ≠ 0 := by
          intro h0
          have : lam i₀ a = 0 := by
            simp only [lam, h0, abs_zero, Real.zero_rpow (hexp_pos i₀).ne']
          linarith
        let ε : Bool := decide (0 < b i₀ a)
        have hc_le1 : ∀ i : Fin d, |cScaled i₀ i a| ≤ 1 := fun i ↦ by
          simp only [cScaled, abs_div, abs_pow, abs_of_pos hlam_pos]
          rw [div_le_one (pow_pos hlam_pos _)]
          have hle : lam i a ≤ lam i₀ a := hi₀_max i (Finset.mem_univ _)
          have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) hle (d - (i : ℕ))
          have hlam_pow : (lam i a) ^ (d - (i : ℕ)) = |b i a| := by
            rw [← Real.rpow_natCast, show lam i a = |b i a| ^ expIdx i from rfl,
              ← Real.rpow_mul (abs_nonneg _)]
            have hd_pos : (0 : ℝ) < (d - (i : ℕ) : ℕ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt i.isLt)
            have hexp_mul : expIdx i * ((d - (i : ℕ) : ℕ) : ℝ) = 1 := by
              simp only [expIdx]; push_cast; field_simp [hd_pos.ne']
            rw [hexp_mul, Real.rpow_one]
          rwa [hlam_pow] at hpow
        have hc_i₀ : cScaled i₀ i₀ a = if ε then (1 : ℝ) else -1 := by
          have hlam_pow : (lam i₀ a) ^ (d - (i₀ : ℕ)) = |b i₀ a| := by
            rw [← Real.rpow_natCast, show lam i₀ a = |b i₀ a| ^ expIdx i₀ from rfl,
              ← Real.rpow_mul (abs_nonneg _)]
            have hd_pos : (0 : ℝ) < (d - (i₀ : ℕ) : ℕ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt i₀.isLt)
            have hexp_mul : expIdx i₀ * ((d - (i₀ : ℕ) : ℕ) : ℝ) = 1 := by
              simp only [expIdx]; push_cast; field_simp [hd_pos.ne']
            rw [hexp_mul, Real.rpow_one]
          simp only [cScaled, hlam_pow, ε]
          rcases lt_or_gt_of_ne hbi₀_ne with hlt | hgt
          · simp [not_lt.2 hlt.le, abs_of_neg hlt, div_neg, div_self hbi₀_ne]
          · simp [hgt, abs_of_pos hgt, div_self hbi₀_ne]
        have hc_last : cScaled i₀ ⟨d - 1, by omega⟩ a = 0 := by
          simp [cScaled, hb_last a]
        let v : ℝ := (t - s a) / lam i₀ a
        have hv_zero : (TauCeti.Polynomial.monicOfCoeff (fun i ↦ cScaled i₀ i a)).eval v = 0 := by
          have hscale : (lam i₀ a) ^ d *
              (TauCeti.Polynomial.monicOfCoeff (fun i ↦ cScaled i₀ i a)).eval v =
              (TauCeti.Polynomial.monicOfCoeff (fun i ↦ b i a)).eval (t - s a) := by
            simp only [TauCeti.Polynomial.eval_monicOfCoeff, mul_add, Finset.mul_sum, v, cScaled]
            congr 1
            · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero d hlam_pos.ne')]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hsplit : (lam i₀ a) ^ d = (lam i₀ a) ^ (d - (i : ℕ)) * (lam i₀ a) ^ (i : ℕ) := by
                rw [← pow_add, Nat.sub_add_cancel i.isLt.le]
              rw [hsplit, div_pow]
              field_simp [hlam_pos.ne']
          rw [hzero] at hscale
          exact (mul_eq_zero.1 hscale).resolve_left (pow_ne_zero d hlam_pos.ne')
        obtain ⟨m, hm⟩ := hτ_cov i₀ ε (fun i ↦ cScaled i₀ i a) v hc_le1 hc_i₀ hc_last hv_zero
        refine ⟨eTot (some ⟨⟨i₀, ε⟩, m⟩), ?_⟩
        simp only [Equiv.symm_apply_apply, ρfun, hm, v]
        rw [mul_div_cancel₀ _ hlam_pos.ne', add_sub_cancel]

/-! ### 4. Simultaneous Polynomial Sign-Pattern Witnesses on Compact Intervals -/

private lemma sign_eq_of_no_zero_Ioo {f : ℝ → ℝ} (hf : Continuous f) {L R t m : ℝ}
    (ht : t ∈ Ioo L R) (hm : m ∈ Ioo L R) (hno : ∀ y ∈ Ioo L R, f y ≠ 0) :
    SignType.sign (f m) = SignType.sign (f t) := by
  have hft : f t ≠ 0 := hno t ht
  have hfm : f m ≠ 0 := hno m hm
  have hnot_opp : ∀ {a b : ℝ}, a ∈ Ioo L R → b ∈ Ioo L R → f a < 0 → 0 < f b → False := by
    intro a b ha hb hfa hfb
    rcases le_total a b with hab | hba
    · have h0 : (0 : ℝ) ∈ Icc (f a) (f b) := ⟨hfa.le, hfb.le⟩
      obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hab hf.continuousOn h0
      exact hno y ⟨ha.1.trans_le hy.1, hy.2.trans_lt hb.2⟩ hfy
    · have h0 : (0 : ℝ) ∈ Icc (f a) (f b) := ⟨hfa.le, hfb.le⟩
      obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc' hba hf.continuousOn h0
      exact hno y ⟨hb.1.trans_le hy.1, hy.2.trans_lt ha.2⟩ hfy
  rcases lt_or_gt_of_ne hft with hft_neg | hft_pos
  · rcases lt_or_gt_of_ne hfm with hfm_neg | hfm_pos
    · rw [sign_neg hfm_neg, sign_neg hft_neg]
    · exact (hnot_opp ht hm hft_neg hfm_pos).elim
  · rcases lt_or_gt_of_ne hfm with hfm_neg | hfm_pos
    · exact (hnot_opp hm ht hfm_neg hft_pos).elim
    · rw [sign_pos hfm_pos, sign_pos hft_pos]

/-- **Simultaneous polynomial sign-pattern Skolemization on `[-η, η]`.** Given finitely many
polynomials in `t` of degree `≤ d` whose coefficients are `anPowerFamily ⊥`-term functions in `x`,
and a radius `η > 0`, there exist finitely many `anPowerFamily ⊥`-term functions `w m x` such that
every point `t ∈ [-η, η]` has a witness `w m x ∈ [-η, η]` with identical signs on all polynomials.
-/
theorem exists_termFun_witness_poly_interval {n s d : ℕ}
    (a : Fin s → Fin (d + 1) → (Fin n → ℝ) → ℝ)
    (ha : ∀ j k, IsTermFun (anPowerFamily ⊥) (a j k)) {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (w : Fin M → (Fin n → ℝ) → ℝ),
      (∀ m, IsTermFun (anPowerFamily ⊥) (w m)) ∧
      (∀ (x : Fin n → ℝ), ∀ t ∈ Icc (-η) η, ∃ m : Fin M, w m x ∈ Icc (-η) η ∧
        ∀ j : Fin s,
          SignType.sign (∑ k : Fin (d + 1), a j k x * (w m x) ^ (k : ℕ)) =
          SignType.sign (∑ k : Fin (d + 1), a j k x * t ^ (k : ℕ))) := by
  classical
  choose N ρ hρ_term hρ_roots using fun r : Fin (d + 1) ↦ exists_termFun_roots_monic r.val
  let RootIdx := (Σ j : Fin s, Σ r : Fin (d + 1), Fin (N r)) ⊕ Bool
  let u : RootIdx → (Fin n → ℝ) → ℝ
    | Sum.inl ⟨j, r, l⟩ => fun x ↦
        ρ r l (fun i : Fin r.val ↦ a j ⟨i.val, by omega⟩ x / a j r x)
    | Sum.inr false => fun _ ↦ -η
    | Sum.inr true => fun _ ↦ η
  have hu_term : ∀ idx : RootIdx, IsTermFun (anPowerFamily ⊥) (u idx) := by
    rintro (⟨j, r, l⟩ | b)
    · exact isTFun_comp (hρ_term r l) fun i ↦
        isTermFun_div (ha j ⟨i.val, by omega⟩) (ha j r)
    · cases b <;> exact IsTermFun.const _
  let WIdx := RootIdx ⊕ (RootIdx × RootIdx)
  let eW : WIdx ≃ Fin (Fintype.card WIdx) := Fintype.equivFin WIdx
  let wfun : WIdx → (Fin n → ℝ) → ℝ
    | Sum.inl p => u p
    | Sum.inr (p, q) => fun x ↦ (u p x + u q x) / 2
  have hw_term : ∀ idx : WIdx, IsTermFun (anPowerFamily ⊥) (wfun idx) := by
    rintro (p | ⟨p, q⟩)
    · exact hu_term p
    · exact isTermFun_div ((hu_term p).add (hu_term q)) (IsTermFun.const 2)
  refine ⟨Fintype.card WIdx, fun m ↦ wfun (eW.symm m),
    fun m ↦ hw_term (eW.symm m), fun x t ht ↦ ?_⟩
  let Sx : Finset ℝ := Finset.univ.image (fun p : RootIdx ↦ u p x) |>.filter (· ∈ Icc (-η) η)
  have hneg_mem : -η ∈ Sx := Finset.mem_filter.2
    ⟨Finset.mem_image.2 ⟨Sum.inr false, Finset.mem_univ _, rfl⟩, ⟨le_rfl, by linarith⟩⟩
  have hpos_mem : η ∈ Sx := Finset.mem_filter.2
    ⟨Finset.mem_image.2 ⟨Sum.inr true, Finset.mem_univ _, rfl⟩, ⟨by linarith, le_rfl⟩⟩
  have hroot_in_Sx : ∀ (j : Fin s) (y : ℝ), y ∈ Icc (-η) η →
      (∃ k : Fin (d + 1), a j k x ≠ 0) →
      (∑ k : Fin (d + 1), a j k x * y ^ (k : ℕ)) = 0 → y ∈ Sx := by
    intro j y hy hne hy0
    let nz : Finset (Fin (d + 1)) := Finset.univ.filter (fun k ↦ a j k x ≠ 0)
    have hnz_ne : nz.Nonempty := by
      obtain ⟨k, hk⟩ := hne; exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    let r : Fin (d + 1) := nz.max' hnz_ne
    have hr_ne : a j r x ≠ 0 := (Finset.mem_filter.1 (nz.max'_mem hnz_ne)).2
    have hr_gt : ∀ k : Fin (d + 1), r < k → a j k x = 0 := fun k hk ↦ by
      by_contra hknz
      have hmem : k ∈ nz := Finset.mem_filter.2 ⟨Finset.mem_univ _, hknz⟩
      exact absurd (nz.le_max' k hmem) (not_le.2 hk)
    have hmonic0 : (TauCeti.Polynomial.monicOfCoeff
        (fun i : Fin r.val ↦ a j ⟨i.val, by omega⟩ x / a j r x)).eval y = 0 := by
      have hsum_eq : ∑ k : Fin (d + 1), a j k x * y ^ (k : ℕ) =
          a j r x * (TauCeti.Polynomial.monicOfCoeff
            (fun i : Fin r.val ↦ a j ⟨i.val, by omega⟩ x / a j r x)).eval y := by
        rw [TauCeti.Polynomial.eval_monicOfCoeff, mul_add, Finset.mul_sum]
        have hsplit : ∑ k : Fin (d + 1), a j k x * y ^ (k : ℕ) =
            a j r x * y ^ (r : ℕ) +
              ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) ↦ k < r),
                a j k x * y ^ (k : ℕ) := by
          have hnotin : r ∉ Finset.univ.filter (fun k : Fin (d + 1) ↦ k < r) := by simp
          have hins := Finset.sum_insert (f := fun k : Fin (d + 1) ↦ a j k x * y ^ (k : ℕ)) hnotin
          rw [← hins]
          refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
            not_lt] at hk
          have hlt : r < k := lt_of_le_of_ne hk.2 (Ne.symm hk.1)
          simp [hr_gt k hlt]
        rw [hsplit]
        congr 1
        refine (Finset.sum_bij (fun (i : Fin r.val) _ ↦ (⟨i.val, by omega⟩ : Fin (d + 1)))
          (fun i _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.1 hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ by field_simp [hr_ne])).symm
      rw [hsum_eq] at hy0
      exact (mul_eq_zero.1 hy0).resolve_left hr_ne
    obtain ⟨l, hl⟩ := hρ_roots r _ y hmonic0
    exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨Sum.inl ⟨j, r, l⟩, Finset.mem_univ _, hl⟩, hy⟩
  by_cases htS : t ∈ Sx
  · obtain ⟨p, _, hp⟩ := Finset.mem_image.1 (Finset.mem_filter.1 htS).1
    refine ⟨eW (Sum.inl p), ?_, fun j ↦ ?_⟩
    · simpa [wfun, hp] using ht
    · simp [wfun, hp]
  · have ht_gt : -η < t := lt_of_le_of_ne ht.1 fun h ↦ htS (h ▸ hneg_mem)
    have ht_lt : t < η := lt_of_le_of_ne ht.2 fun h ↦ htS (h ▸ hpos_mem)
    let Slt : Finset ℝ := Sx.filter (· < t)
    let Sgt : Finset ℝ := Sx.filter (t < ·)
    have hSlt_ne : Slt.Nonempty := ⟨-η, Finset.mem_filter.2 ⟨hneg_mem, ht_gt⟩⟩
    have hSgt_ne : Sgt.Nonempty := ⟨η, Finset.mem_filter.2 ⟨hpos_mem, ht_lt⟩⟩
    let L : ℝ := Slt.max' hSlt_ne
    let R : ℝ := Sgt.min' hSgt_ne
    have hL_Sx : L ∈ Sx := (Finset.mem_filter.1 (Slt.max'_mem hSlt_ne)).1
    have hL_lt : L < t := (Finset.mem_filter.1 (Slt.max'_mem hSlt_ne)).2
    have hR_Sx : R ∈ Sx := (Finset.mem_filter.1 (Sgt.min'_mem hSgt_ne)).1
    have hR_gt : t < R := (Finset.mem_filter.1 (Sgt.min'_mem hSgt_ne)).2
    obtain ⟨p, _, hp⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hL_Sx).1
    obtain ⟨q, _, hq⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hR_Sx).1
    have hL_Icc : L ∈ Icc (-η) η := (Finset.mem_filter.1 hL_Sx).2
    have hR_Icc : R ∈ Icc (-η) η := (Finset.mem_filter.1 hR_Sx).2
    have hno_Sx : ∀ y ∈ Ioo L R, y ∉ Sx := fun y hy hyS ↦ by
      rcases lt_trichotomy y t with hlt | rfl | hgt
      · exact not_le.2 hy.1 (Slt.le_max' y (Finset.mem_filter.2 ⟨hyS, hlt⟩))
      · exact htS hyS
      · exact not_le.2 hy.2 (Sgt.min'_le y (Finset.mem_filter.2 ⟨hyS, hgt⟩))
    have hm_eq : wfun (eW.symm (eW (Sum.inr (p, q)))) x = (L + R) / 2 := by
      simp only [Equiv.symm_apply_apply, wfun, hp, hq]
    refine ⟨eW (Sum.inr (p, q)), ?_, fun j ↦ ?_⟩
    · dsimp only
      rw [hm_eq, mem_Icc]
      constructor <;> linarith [hL_Icc.1, hL_Icc.2, hR_Icc.1, hR_Icc.2]
    · dsimp only
      rw [hm_eq]
      by_cases hne : ∃ k : Fin (d + 1), a j k x ≠ 0
      · have hcont : Continuous (fun y : ℝ ↦ ∑ k : Fin (d + 1), a j k x * y ^ (k : ℕ)) :=
          continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (continuous_pow (k : ℕ))
        refine sign_eq_of_no_zero_Ioo hcont ⟨hL_lt, hR_gt⟩
          ⟨by linarith [hL_lt, hR_gt], by linarith [hL_lt, hR_gt]⟩ fun y hy hy0 ↦ ?_
        have hyIcc : y ∈ Icc (-η) η := ⟨hL_Icc.1.trans hy.1.le, hy.2.le.trans hR_Icc.2⟩
        exact hno_Sx y hy (hroot_in_Sx j y hyIcc hne hy0)
      · push Not at hne
        simp [hne]

end Real
