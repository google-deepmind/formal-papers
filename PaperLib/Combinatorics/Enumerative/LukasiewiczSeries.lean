module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.Enumerative.LukasiewiczWeight

import Mathlib.Algebra.BigOperators.Finprod

/-!
# Weighted Łukasiewicz Generating Series and the Lagrange Functional Equation

Step-size path weights, first-step passage bijections, ordinary generating series of
step-size-weighted Łukasiewicz lattice paths over arbitrary commutative semirings and rings, the
implicit functional equation $L_f(X) = F_f(X L_f(X))$, identification $X L_f(X) = T_{F_f}(X)$ with
`PowerSeries.lagrangeSeries`, and division-free and $\mathbb{Q}$-algebra Lagrange–Bürmann
coefficient formulas.

## Main declarations

- `LukasiewiczPath.upWeight`, `LukasiewiczPath.weight_const_eq_upWeight`: step-size path weight
  $\prod_{j=0}^{\ell-1} f(j)^{u_j(\Gamma)}$ and specialization from `LukasiewiczPath.weight`.
- `LukasiewiczPath.headZeroEquiv`, `LukasiewiczPath.headSuccEquiv`: first-step downward-passage
  bijections for Łukasiewicz paths starting with $0$ and $k + 1$.
- `PowerSeries.lukasiewiczStepSeries`, `PowerSeries.lukasiewiczSeries`,
  `PowerSeries.lukasiewiczWeightSeries_const_eq_lukasiewiczSeries`: step series
  $F_f(X) = 1 + \sum_{j \ge 0} f(j) X^{j+1}$ and Łukasiewicz generating series $L_f(X)$.
- `PowerSeries.lukasiewiczSeries_eq_subst`,
  `PowerSeries.X_mul_lukasiewiczSeries_eq_lagrangeSeries`,
  `PowerSeries.eq_lukasiewiczSeries_iff`, `PowerSeries.existsUnique_lukasiewiczSeries`,
  `PowerSeries.nsmul_coeff_lukasiewiczSeries`, `PowerSeries.coeff_lukasiewiczSeries_eq_div`:
  functional equation $L_f(X) = F_f(X L_f(X))$, identification with `lagrangeSeries`, uniqueness,
  and Lagrange–Bürmann coefficient formulas.
-/

public section

open Finset
open scoped PowerSeries

/-! ### Step-size weights and first-step passage bijections -/

namespace LukasiewiczPath

section UpWeights

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {ℓ ℓ₁ ℓ₂ : ℕ}

/-- The **step-size weight** $\prod_{j=0}^{\ell-1} f(j)^{u_j(\Gamma)}$ of a Łukasiewicz path `p`
of length `ℓ` with respect to a sequence `f : ℕ → R` weighting steps `(1, j)` for `j ≥ 0`. -/
@[expose] def upWeight (f : ℕ → R) (p : LukasiewiczPath ℓ) : R :=
  ∏ j ∈ Finset.range ℓ, f j ^ p.upCount j

/-- Unfolding formula for `LukasiewiczPath.upWeight`. -/
theorem upWeight_def (f : ℕ → R) (p : LukasiewiczPath ℓ) :
    p.upWeight f = ∏ j ∈ Finset.range ℓ, f j ^ p.upCount j := rfl

/-- Extending the product range beyond `ℓ` leaves `upWeight` unchanged. -/
theorem upWeight_eq_prod_range_of_le (f : ℕ → R) (p : LukasiewiczPath ℓ) {N : ℕ} (hN : ℓ ≤ N) :
    p.upWeight f = ∏ j ∈ Finset.range N, f j ^ p.upCount j :=
  Finset.prod_subset (Finset.range_mono hN) fun j _ hnot ↦ by
    rw [p.upCount_eq_zero_of_le (not_lt.mp (Finset.mem_range.not.mp hnot)), pow_zero]

/-- `upWeight` agrees with the finitely supported product `∏ᶠ j : ℕ, f j ^ p.upCount j`. -/
theorem upWeight_eq_finprod (f : ℕ → R) (p : LukasiewiczPath ℓ) :
    p.upWeight f = ∏ᶠ j : ℕ, f j ^ p.upCount j := by
  rw [upWeight_def, eq_comm]
  refine finprod_eq_prod_of_mulSupport_subset (fun j ↦ f j ^ p.upCount j) (s := Finset.range ℓ) ?_
  intro j hj
  rw [Function.mem_mulSupport] at hj
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hj (by rw [p.upCount_eq_zero_of_le (not_lt.mp hge), pow_zero])

@[simp, grind =]
theorem upWeight_empty (f : ℕ → R) : empty.upWeight f = 1 := by simp [upWeight_def]

@[simp, grind =]
theorem upWeight_horizOne (f : ℕ → R) : horizOne.upWeight f = f 0 := by simp [upWeight_def]

@[simp]
theorem upWeight_cast (h : ℓ₁ = ℓ₂) (f : ℕ → R) (p : LukasiewiczPath ℓ₁) :
    (p.cast h).upWeight f = p.upWeight f := by subst h; rfl

@[simp]
theorem upWeight_append (f : ℕ → R) (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂) :
    (p.append q).upWeight f = p.upWeight f * q.upWeight f := by
  rw [p.upWeight_eq_prod_range_of_le f (Nat.le_add_right ℓ₁ ℓ₂),
    q.upWeight_eq_prod_range_of_le f (Nat.le_add_left ℓ₂ ℓ₁), upWeight_def,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [upCount_append, pow_add]

@[simp]
theorem upWeight_const_one (p : LukasiewiczPath ℓ) : p.upWeight (fun _ ↦ (1 : R)) = 1 := by
  simp [upWeight_def]

theorem map_upWeight (φ : R →+* S) (f : ℕ → R) (p : LukasiewiczPath ℓ) :
    φ (p.upWeight f) = p.upWeight (φ ∘ f) := by simp [upWeight_def]

/-- When horizontal weights equal `f 0`, up weights equal `f`, and down weights equal `1`,
`LukasiewiczPath.weight` reduces to `LukasiewiczPath.upWeight f`. -/
theorem weight_const_eq_upWeight (f : ℕ → R) (p : LukasiewiczPath ℓ) :
    p.weight (fun _ ↦ f 0) f (fun _ ↦ 1) = p.upWeight f := by
  rw [weight_def, upWeight_def]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  rw [Finset.prod_pow_eq_pow_sum, p.sum_horizCountAt, p.totalHorizCount_eq_upCount_zero]
  cases ℓ with
  | zero => obtain rfl : p = empty := Subsingleton.elim p empty; simp
  | succ m =>
    have hIcc : ∏ j ∈ Finset.Icc 1 (m + 1), f j ^ p.upCount j =
        ∏ j ∈ Finset.Ico 1 (m + 1), f j ^ p.upCount j := by
      refine (Finset.prod_subset (fun x hx ↦ ?_) fun x hx hnot ↦ ?_).symm
      · simp only [Finset.mem_Ico, Finset.mem_Icc] at hx ⊢; omega
      · simp only [Finset.mem_Icc, Finset.mem_Ico, not_and, not_lt] at hx hnot
        obtain rfl : x = m + 1 := by omega
        rw [p.upCount_eq_zero_of_le le_rfl, pow_zero]
    have hr : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc, hr, Finset.prod_insert (by simp)]

end UpWeights

private def stepFactor {R : Type*} [CommSemiring R] (f : ℕ → R) (s : ℤ) : R :=
  if 0 ≤ s then f s.toNat else 1

private theorem upWeight_eq_prod_steps {R : Type*} [CommSemiring R] {ℓ : ℕ} (f : ℕ → R)
    (p : LukasiewiczPath ℓ) :
    p.upWeight f = ∏ i : Fin ℓ, stepFactor f (p.steps i) := by
  classical
  rw [upWeight_def]
  have hfib : ∀ j ∈ Finset.range ℓ, f j ^ p.upCount j =
      ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ p.steps i = (j : ℤ)),
        stepFactor f (p.steps i) := fun j _ ↦ by
    rw [upCount_def, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [stepFactor, (Finset.mem_filter.mp hi).2]
  rw [Finset.prod_congr rfl hfib, ← Finset.prod_biUnion]
  · refine Finset.prod_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, not_and] at hnot
    by_cases hnn : 0 ≤ p.steps i
    · have hlt := p.steps_lt_length i
      exact False.elim (hnot (p.steps i).toNat (by omega) (by omega))
    · simp [stepFactor, hnn]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro i hi₁ hi₂; rw [Finset.mem_filter] at hi₁ hi₂; omega

section FirstStepDecomp

/-- Bijection between Łukasiewicz paths of length `m + 1` starting with a horizontal step `0` and
Łukasiewicz paths of length `m`. -/
def headZeroEquiv (m : ℕ) :
    { p : LukasiewiczPath (m + 1) // p.steps 0 = 0 } ≃ LukasiewiczPath m where
  toFun p :=
    have hp1 : p.val.prefixHeight 1 = 0 := by
      have h := p.val.intCast_prefixHeight_succ (Nat.succ_pos m)
      change (p.val.prefixHeight 1 : ℤ) = (p.val.prefixHeight 0 : ℤ) + p.val.steps 0 at h
      rw [prefixHeight_zero, Nat.cast_zero, zero_add, p.property] at h; omega
    (p.val.drop 1 (Nat.succ_le_succ (Nat.zero_le m)) hp1).cast (by omega)
  invFun q :=
    ⟨(horizOne.append q).cast (Nat.add_comm 1 m), by
      rw [cast_steps,
        show (0 : Fin (m + 1)).cast (Nat.add_comm 1 m).symm = Fin.castAdd m 0 from rfl,
        steps_append_castAdd, horizOne_steps]⟩
  left_inv p := Subtype.ext <| by
    ext i
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · rw [cast_steps, show i.cast (Nat.add_comm 1 m).symm = Fin.castAdd m 0 from
        Fin.ext (by simp [hi0]), steps_append_castAdd, horizOne_steps,
        show i = 0 from Fin.ext hi0, p.property]
    · rw [cast_steps, show i.cast (Nat.add_comm 1 m).symm =
        Fin.natAdd 1 ⟨i.val - 1, by omega⟩ from Fin.ext (by simp; omega),
        steps_append_natAdd, cast_steps, steps_drop]
      congr 1; ext; simp; omega
  right_inv q := by
    ext i
    rw [cast_steps, steps_drop, cast_steps,
      show (⟨1 + (i.cast _).val, _⟩ : Fin (m + 1)).cast (Nat.add_comm 1 m).symm =
        Fin.natAdd 1 i from Fin.ext (by simp)]
    exact steps_append_natAdd horizOne q i

private theorem sum_ite_lt_succ {n t : ℕ} (ht : t < n) (g : Fin n → ℤ) :
    (∑ i : Fin n, if i.val < t + 1 then g i else 0) =
      (∑ i : Fin n, if i.val < t then g i else 0) + g ⟨t, ht⟩ := by
  have hsingle : g ⟨t, ht⟩ = ∑ i : Fin n, if i = ⟨t, ht⟩ then g i else 0 := by simp
  conv_rhs => rw [hsingle]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy i.val t with h1 | h2 | h3
  · simp [h1, show i.val < t + 1 by omega, Fin.ext_iff, Nat.ne_of_lt h1]
  · simp [h2, Fin.ext_iff]
  · simp [show ¬i.val < t by omega, show ¬i.val < t + 1 by omega, Fin.ext_iff, Nat.ne_of_gt h3]

private def assembleSteps (k : ℕ) {m : ℕ} (r : Fin m) (q₁ : LukasiewiczPath r.val)
    (q₂ : LukasiewiczPath (m - r.val)) (i : Fin (m + 1)) : ℤ :=
  if h0 : i.val = 0 then (k + 1 : ℤ)
  else if h1 : i.val ≤ r.val then q₁.steps ⟨i.val - 1, by omega⟩
  else if h2 : i.val = r.val + 1 then -1
  else q₂.steps ⟨i.val - (r.val + 1), by omega⟩

private theorem sum_assembleSteps_left (k : ℕ) {m : ℕ} (r : Fin m) (q₁ : LukasiewiczPath r.val)
    (q₂ : LukasiewiczPath (m - r.val)) {u : ℕ} (hu : u ≤ r.val) :
    (∑ i : Fin (m + 1), if i.val < u + 1 then assembleSteps k r q₁ q₂ i else 0) =
      (k + 1 : ℤ) + (q₁.prefixHeight u : ℤ) := by
  induction u with
  | zero =>
    rw [sum_ite_lt_succ (Nat.succ_pos m)]; simp [assembleSteps]
  | succ u ih =>
    rw [sum_ite_lt_succ (by have := r.isLt; omega), ih (by omega),
      q₁.intCast_prefixHeight_succ (by omega : u < r.val)]
    simp only [assembleSteps, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hu,
      Nat.add_sub_cancel]; ring

private theorem sum_assembleSteps_right (k : ℕ) {m : ℕ} (r : Fin m) (q₁ : LukasiewiczPath r.val)
    (q₂ : LukasiewiczPath (m - r.val)) (hq₂ : q₂.steps ⟨0, by have := r.isLt; omega⟩ = (k : ℤ))
    {v : ℕ} (hv : v ≤ m - 1 - r.val) :
    (∑ i : Fin (m + 1), if i.val < r.val + 2 + v then assembleSteps k r q₁ q₂ i else 0) =
      (q₂.prefixHeight (v + 1) : ℤ) := by
  induction v with
  | zero =>
    have hq₂1 := q₂.intCast_prefixHeight_succ (k := 0) (by have := r.isLt; omega)
    rw [prefixHeight_zero, Nat.cast_zero, zero_add, hq₂] at hq₂1
    change (∑ i : Fin (m + 1), if i.val < (r.val + 1) + 1 then assembleSteps k r q₁ q₂ i else 0) =
      (q₂.prefixHeight 1 : ℤ)
    rw [sum_ite_lt_succ (by have := r.isLt; omega), sum_assembleSteps_left k r q₁ q₂ le_rfl,
      q₁.prefixHeight_self, Nat.cast_zero, add_zero, hq₂1]
    simp [assembleSteps]
  | succ v ih =>
    change (∑ i : Fin (m + 1),
        if i.val < (r.val + 2 + v) + 1 then assembleSteps k r q₁ q₂ i else 0) = _
    rw [sum_ite_lt_succ (by have := r.isLt; omega), ih (by omega),
      q₂.intCast_prefixHeight_succ (k := v + 1) (by have := r.isLt; omega)]
    simp only [assembleSteps, show r.val + 2 + v ≠ 0 by omega, ↓reduceDIte,
      show ¬r.val + 2 + v ≤ r.val by omega, show r.val + 2 + v ≠ r.val + 1 by omega]
    congr 2; ext; dsimp; omega

private def assembleHeadSucc (k : ℕ) {m : ℕ} (r : Fin m) (q₁ : LukasiewiczPath r.val)
    (q₂ : { q : LukasiewiczPath (m - r.val) //
      q.steps ⟨0, by have := r.isLt; omega⟩ = (k : ℤ) }) :
    { p : LukasiewiczPath (m + 1) // p.steps 0 = (k + 1 : ℤ) } :=
  ⟨{ steps := assembleSteps k r q₁ q₂.val
     step_ge i := by
       simp only [assembleSteps]
       split_ifs <;> [omega; exact q₁.step_ge _; omega; exact q₂.val.step_ge _]
     prefix_nonneg t ht := by
       rcases Nat.eq_zero_or_pos t with rfl | htpos
       · simp
       · by_cases hle : t ≤ r.val + 1
         · have h := sum_assembleSteps_left k r q₁ q₂.val (u := t - 1) (by omega)
           rw [show t - 1 + 1 = t by omega] at h; rw [h]; omega
         · have h := sum_assembleSteps_right k r q₁ q₂.val q₂.property (v :=
             t - (r.val + 2)) (by omega)
           rw [show r.val + 2 + (t - (r.val + 2)) = t by omega] at h; rw [h]; omega
     final_zero := by
       have hall : (∑ i : Fin (m + 1), assembleSteps k r q₁ q₂.val i) =
           ∑ i : Fin (m + 1), if i.val < m + 1 then assembleSteps k r q₁ q₂.val i else 0 :=
         Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
       have hs := sum_assembleSteps_right k r q₁ q₂.val q₂.property (v := m - 1 - r.val) le_rfl
       rw [show r.val + 2 + (m - 1 - r.val) = m + 1 by have := r.isLt; omega,
         show m - 1 - r.val + 1 = m - r.val by have := r.isLt; omega,
         q₂.val.prefixHeight_self] at hs
       exact hall.trans hs },
   by simp [assembleSteps]⟩

private noncomputable def firstDropIdx (k : ℕ) {m : ℕ} (hm : 0 < m)
    (p : LukasiewiczPath (m + 1)) : Fin m :=
  (Finset.univ.filter fun r : Fin m ↦ p.prefixHeight (r.val + 2) ≤ k).min'
    ⟨⟨m - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [show m - 1 + 2 = m + 1 by omega, p.prefixHeight_self]; exact Nat.zero_le k⟩⟩

private theorem firstDropIdx_spec (k : ℕ) {m : ℕ} (hm : 0 < m) (p : LukasiewiczPath (m + 1)) :
    p.prefixHeight ((firstDropIdx k hm p).val + 2) ≤ k :=
  (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun r : Fin m ↦ p.prefixHeight (r.val + 2) ≤ k) _)).2

private theorem firstDropIdx_le (k : ℕ) {m : ℕ} (hm : 0 < m) (p : LukasiewiczPath (m + 1))
    {j : Fin m} (hj : p.prefixHeight (j.val + 2) ≤ k) : firstDropIdx k hm p ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

private theorem prefixHeight_ge_before_firstDropIdx (k : ℕ) {m : ℕ} (hm : 0 < m)
    (p : LukasiewiczPath (m + 1)) (hp0 : p.steps 0 = (k + 1 : ℤ)) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t ≤ (firstDropIdx k hm p).val + 1) : k + 1 ≤ p.prefixHeight t := by
  rcases eq_or_lt_of_le ht1 with rfl | htgt
  · have h1 := p.intCast_prefixHeight_succ (Nat.succ_pos m)
    change (p.prefixHeight 1 : ℤ) = (p.prefixHeight 0 : ℤ) + p.steps 0 at h1
    rw [prefixHeight_zero, Nat.cast_zero, zero_add, hp0] at h1; omega
  · by_contra hlt
    have hmin : (firstDropIdx k hm p).val ≤ t - 2 :=
      Fin.le_iff_val_le_val.mp <|
        firstDropIdx_le k hm p (j := ⟨t - 2, by have := (firstDropIdx k hm p).isLt; omega⟩)
          (by rw [show t - 2 + 2 = t by omega]; omega)
    omega

private theorem firstDropIdx_exact (k : ℕ) {m : ℕ} (hm : 0 < m)
    (p : LukasiewiczPath (m + 1)) (hp0 : p.steps 0 = (k + 1 : ℤ)) :
    p.prefixHeight ((firstDropIdx k hm p).val + 1) = k + 1 ∧
      p.steps ⟨(firstDropIdx k hm p).val + 1, by have := (firstDropIdx k hm p).isLt; omega⟩ = -1 ∧
      p.prefixHeight ((firstDropIdx k hm p).val + 2) = k := by
  have hge := prefixHeight_ge_before_firstDropIdx k hm p hp0 (by omega) le_rfl
  have hle := firstDropIdx_spec k hm p
  have hlt : (firstDropIdx k hm p).val + 1 < m + 1 := by have := (firstDropIdx k hm p).isLt; omega
  have hstep := p.step_ge ⟨(firstDropIdx k hm p).val + 1, hlt⟩
  have hsucc := p.intCast_prefixHeight_succ (k := (firstDropIdx k hm p).val + 1) hlt
  rw [show (firstDropIdx k hm p).val + 1 + 1 = (firstDropIdx k hm p).val + 2 by omega] at hsucc
  omega

private theorem sum_shift_interior {m : ℕ} (p : LukasiewiczPath (m + 1)) {r u : ℕ}
    (hr : r < m) (hu : u ≤ r) :
    (p.prefixHeight (u + 1) : ℤ) =
      p.steps 0 + ∑ i : Fin r, if i.val < u then p.steps ⟨i.val + 1, by omega⟩ else 0 := by
  induction u with
  | zero =>
    have h1 := p.intCast_prefixHeight_succ (Nat.succ_pos m)
    change (p.prefixHeight 1 : ℤ) = (p.prefixHeight 0 : ℤ) + p.steps 0 at h1
    simp [h1]
  | succ u ih =>
    rw [p.intCast_prefixHeight_succ (by omega : u + 1 < m + 1), ih (by omega),
      sum_ite_lt_succ (by omega : u < r), add_assoc]

private theorem sum_shift_tail (k : ℕ) {m : ℕ} (p : LukasiewiczPath (m + 1)) {r t : ℕ}
    (hr : r < m) (hht : p.prefixHeight (r + 2) = k) (ht : t ≤ m - r) :
    (∑ i : Fin (m - r),
        if i.val < t then
          (if i.val = 0 then (k : ℤ) else p.steps ⟨r + 1 + i.val, by omega⟩)
        else 0) =
      if t = 0 then 0 else (p.prefixHeight (r + 1 + t) : ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_ite_lt_succ (by omega : t < m - r), ih (by omega)]
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp [hht]
    · simp only [Nat.ne_of_gt htpos, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [show r + 1 + (t + 1) = (r + 1 + t) + 1 by omega,
        p.intCast_prefixHeight_succ (by omega : r + 1 + t < m + 1)]

private def mkHeadSuccSplit (k : ℕ) {m : ℕ} (r : Fin m) (p : LukasiewiczPath (m + 1))
    (hp0 : p.steps 0 = (k + 1 : ℤ))
    (hbef : ∀ u ≤ r.val, k + 1 ≤ p.prefixHeight (u + 1))
    (hex1 : p.prefixHeight (r.val + 1) = k + 1)
    (hex2 : p.prefixHeight (r.val + 2) = k) :
    Σ j : Fin m, LukasiewiczPath j.val ×
      { q : LukasiewiczPath (m - j.val) //
        q.steps ⟨0, by have := j.isLt; omega⟩ = (k : ℤ) } :=
  let q₁ : LukasiewiczPath r.val :=
    { steps i := p.steps ⟨i.val + 1, by have := r.isLt; omega⟩
      step_ge _ := p.step_ge _
      prefix_nonneg u hu := by
        have hs := sum_shift_interior p r.isLt hu
        have hge := hbef u hu
        rw [hp0] at hs; omega
      final_zero := by
        have hs := sum_shift_interior p r.isLt le_rfl
        have hall : (∑ i : Fin r.val, p.steps ⟨i.val + 1, by have := r.isLt; omega⟩) =
            ∑ i : Fin r.val, if i.val < r.val then
              p.steps ⟨i.val + 1, by have := r.isLt; omega⟩ else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
        rw [← hall, hp0, hex1] at hs; omega }
  let q₂ : LukasiewiczPath (m - r.val) :=
    { steps i := if i.val = 0 then (k : ℤ)
        else p.steps ⟨r.val + 1 + i.val, by have := r.isLt; omega⟩
      step_ge i := by split_ifs <;> [omega; exact p.step_ge _]
      prefix_nonneg t ht := by
        rw [sum_shift_tail k p r.isLt hex2 ht]; split_ifs <;> omega
      final_zero := by
        have hall : (∑ i : Fin (m - r.val),
            if i.val = 0 then (k : ℤ)
            else p.steps ⟨r.val + 1 + i.val, by have := r.isLt; omega⟩) =
            ∑ i : Fin (m - r.val), if i.val < m - r.val then
              (if i.val = 0 then (k : ℤ)
                else p.steps ⟨r.val + 1 + i.val, by have := r.isLt; omega⟩) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
        rw [hall, sum_shift_tail k p r.isLt hex2 le_rfl,
          ite_eq_right (by have := r.isLt; omega),
          show r.val + 1 + (m - r.val) = m + 1 by have := r.isLt; omega, p.prefixHeight_self]
        rfl }
  ⟨r, q₁, ⟨q₂, by simp [q₂]⟩⟩

/-- First-passage decomposition for Łukasiewicz paths of length `m + 1` starting with `k + 1`:
splitting at the least index `r + 2` (`r : Fin m`) where the prefix height reaches `k` yields an
interior Łukasiewicz path of length `r` and a residual Łukasiewicz path of length `m - r` starting
with `k`. -/
noncomputable def headSuccEquiv (k m : ℕ) :
    { p : LukasiewiczPath (m + 1) // p.steps 0 = (k + 1 : ℤ) } ≃
      Σ r : Fin m, LukasiewiczPath r.val ×
        { q : LukasiewiczPath (m - r.val) //
          q.steps ⟨0, by have := r.isLt; omega⟩ = (k : ℤ) } where
  toFun p :=
    have hm : 0 < m := by
      have hle := p.val.steps_le_sub_one_sub 0; rw [p.property] at hle; simp at hle; omega
    have hex := firstDropIdx_exact k hm p.val p.property
    mkHeadSuccSplit k (firstDropIdx k hm p.val) p.val p.property
      (fun u hu ↦ prefixHeight_ge_before_firstDropIdx k hm p.val p.property
        (t := u + 1) (by omega) (by omega))
      hex.1 hex.2.2
  invFun x := assembleHeadSucc k x.1 x.2.1 x.2.2
  left_inv p := Subtype.ext <| by
    have hm : 0 < m := by
      have hle := p.val.steps_le_sub_one_sub 0; rw [p.property] at hle; simp at hle; omega
    have hex := firstDropIdx_exact k hm p.val p.property
    ext i
    dsimp only [assembleHeadSucc, assembleSteps, mkHeadSuccSplit]
    split_ifs with h0 h1 h2 h3
    · rw [show i = 0 from Fin.ext h0, p.property]
    · congr 1; ext; dsimp; omega
    · rw [show i = ⟨(firstDropIdx k hm p.val).val + 1, by omega⟩ from Fin.ext h2, hex.2.1]
    · omega
    · congr 1; ext; dsimp; omega
  right_inv := fun ⟨r, q₁, q₂⟩ ↦ by
    have hm : 0 < m := Nat.zero_lt_of_lt r.isLt
    let p := assembleHeadSucc k r q₁ q₂
    have hr_eq : firstDropIdx k hm p.val = r := by
      refine le_antisymm (firstDropIdx_le k hm p.val ?_) ?_
      · have hs := sum_assembleSteps_right k r q₁ q₂.val q₂.property (v := 0) (by omega)
        have hp_ht := p.val.intCast_prefixHeight (r.val + 2)
        have hq₂1 := q₂.val.intCast_prefixHeight_succ (k := 0) (by have := r.isLt; omega)
        rw [prefixHeight_zero, Nat.cast_zero, zero_add, q₂.property] at hq₂1
        change (p.val.prefixHeight (r.val + 2) : ℤ) =
          ∑ i : Fin (m + 1), if i.val < r.val + 2 then assembleSteps k r q₁ q₂.val i else 0 at hp_ht
        change (∑ i : Fin (m + 1), if i.val < r.val + 2 then assembleSteps k r q₁ q₂.val i else 0) =
          (q₂.val.prefixHeight 1 : ℤ) at hs
        omega
      · by_contra hlt
        let r' := firstDropIdx k hm p.val
        have hr'lt : r'.val < r.val := not_le.mp hlt
        have hspec : p.val.prefixHeight (r'.val + 2) ≤ k := firstDropIdx_spec k hm p.val
        have hs := sum_assembleSteps_left k r q₁ q₂.val (u := r'.val + 1) (by omega)
        have hp_ht := p.val.intCast_prefixHeight (r'.val + 2)
        change (p.val.prefixHeight (r'.val + 2) : ℤ) =
          ∑ i : Fin (m + 1), if i.val < r'.val +
              2 then assembleSteps k r q₁ q₂.val i else 0 at hp_ht
        change (∑ i : Fin (m + 1), if i.val < r'.val +
            2 then assembleSteps k r q₁ q₂.val i else 0) =
          (k + 1 : ℤ) + (q₁.prefixHeight (r'.val + 1) : ℤ) at hs
        omega
    dsimp only
    suffices ∀ (r' : Fin m) (_ : r' = r)
        (hbef : ∀ u ≤ r'.val, k + 1 ≤ p.val.prefixHeight (u + 1))
        (hex1 : p.val.prefixHeight (r'.val + 1) = k + 1)
        (hex2 : p.val.prefixHeight (r'.val + 2) = k),
        mkHeadSuccSplit k r' p.val p.property hbef hex1 hex2 = ⟨r, q₁, q₂⟩ from
      this _ hr_eq _ _ _
    rintro r' rfl _ _ _
    dsimp only [mkHeadSuccSplit]
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (Subtype.ext ?_)))
    · ext i
      change assembleSteps k r' q₁ q₂.val ⟨i.val + 1, _⟩ = q₁.steps i
      simp [assembleSteps, Nat.succ_le_of_lt i.isLt]
    · ext i
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · simp only [hi0, ↓reduceIte]
        rw [show i = ⟨0, by have := r'.isLt; omega⟩ from Fin.ext hi0, q₂.property]
      · simp only [Nat.ne_of_gt hipos, ↓reduceIte]
        change assembleSteps k r' q₁ q₂.val ⟨r'.val + 1 + i.val, _⟩ = q₂.val.steps i
        simp only [assembleSteps, show r'.val + 1 + i.val ≠ 0 by omega, ↓reduceDIte,
          show ¬r'.val + 1 + i.val ≤ r'.val by omega, show r'.val + 1 + i.val ≠ r'.val + 1 by omega]
        congr 1; ext; dsimp; omega

end FirstStepDecomp

end LukasiewiczPath

/-! ### Generating series, functional equation, and Lagrange–Bürmann inversion -/

namespace PowerSeries

private theorem coeff_mul_subst_mul_X {R : Type*} [CommRing R] (A G W : R⟦X⟧) (ℓ : ℕ) :
    coeff ℓ (A * G.subst (X * W)) =
      ∑ s ∈ Finset.range (ℓ + 1), coeff s G * coeff ℓ (A * (X * W) ^ s) := by
  have hXW : HasSubst (X * W) := .of_constantCoeff_zero' (by simp)
  have htrunc : coeff ℓ (A * G.subst (X * W)) =
      coeff ℓ (A * ∑ s ∈ Finset.range (ℓ + 1), C (coeff s G) * (X * W) ^ s) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    congr 1
    have hb : ab.2 ≤ ℓ := (Finset.mem_antidiagonal.mp hab).symm ▸ Nat.le_add_left ab.2 ab.1
    rw [coeff_subst' hXW, map_sum, finsum_eq_sum_of_support_subset (s := Finset.range (ℓ + 1))]
    · exact Finset.sum_congr rfl fun s _ ↦ by rw [coeff_C_mul, smul_eq_mul]
    · intro s hs
      rw [Function.mem_support] at hs
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      refine hs ?_
      rw [mul_pow, coeff_X_pow_mul', ite_eq_right (by omega), smul_zero]
  rw [htrunc, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show A * (C (coeff s G) * (X * W) ^ s) = C (coeff s G) * (A * (X * W) ^ s) by ring,
    coeff_C_mul]

section StepSeriesAndFunctionalEq

open LukasiewiczPath

/-- The **step generating series** $F_f(X) := 1 + \sum_{j=0}^{\infty} f(j) X^{j+1} =
1 + X \cdot \sum_{j=0}^{\infty} f(j) X^j \in R\llbracket X \rrbracket$ associated to a weight
sequence `f : ℕ → R`. -/
@[expose] noncomputable def lukasiewiczStepSeries {R : Type*} [CommSemiring R] (f : ℕ → R) :
    R⟦X⟧ :=
  1 + X * PowerSeries.mk f

/-- Unfolding formula for `PowerSeries.lukasiewiczStepSeries`. -/
theorem lukasiewiczStepSeries_def {R : Type*} [CommSemiring R] (f : ℕ → R) :
    lukasiewiczStepSeries f = 1 + X * PowerSeries.mk f := rfl

@[simp, grind =]
theorem constantCoeff_lukasiewiczStepSeries {R : Type*} [CommSemiring R] (f : ℕ → R) :
    constantCoeff (lukasiewiczStepSeries f) = 1 := by simp [lukasiewiczStepSeries_def]

@[simp, grind =]
theorem coeff_succ_lukasiewiczStepSeries {R : Type*} [CommSemiring R] (f : ℕ → R) (j : ℕ) :
    coeff (j + 1) (lukasiewiczStepSeries f) = f j := by simp [lukasiewiczStepSeries_def]

@[simp]
theorem map_lukasiewiczStepSeries {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : ℕ → R) : (lukasiewiczStepSeries f).map φ = lukasiewiczStepSeries (φ ∘ f) := by
  ext n; cases n <;> simp [lukasiewiczStepSeries_def]

/-- The **ordinary generating series** $L_f(X) := \sum_{\ell \ge 0} \bigl(\sum_{\Gamma \in
\mathcal{L}_\ell} w_f(\Gamma)\bigr) X^\ell \in R\llbracket X \rrbracket$ of step-size-weighted
Łukasiewicz paths. -/
@[expose] def lukasiewiczSeries {R : Type*} [CommSemiring R] (f : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun ℓ ↦ ∑ p : LukasiewiczPath ℓ, p.upWeight f

/-- Unfolding formula for `PowerSeries.lukasiewiczSeries`. -/
theorem lukasiewiczSeries_def {R : Type*} [CommSemiring R] (f : ℕ → R) :
    lukasiewiczSeries f = PowerSeries.mk fun ℓ ↦ ∑ p : LukasiewiczPath ℓ, p.upWeight f := rfl

@[simp, grind =]
theorem coeff_lukasiewiczSeries {R : Type*} [CommSemiring R] (f : ℕ → R) (ℓ : ℕ) :
    coeff ℓ (lukasiewiczSeries f) = ∑ p : LukasiewiczPath ℓ, p.upWeight f :=
  coeff_mk ℓ _

@[simp, grind =]
theorem constantCoeff_lukasiewiczSeries {R : Type*} [CommSemiring R] (f : ℕ → R) :
    constantCoeff (lukasiewiczSeries f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_lukasiewiczSeries, Fintype.sum_unique,
    show (default : LukasiewiczPath 0) = empty from rfl, upWeight_empty]

theorem coeff_one_lukasiewiczSeries {R : Type*} [CommSemiring R] (f : ℕ → R) :
    coeff 1 (lukasiewiczSeries f) = f 0 := by
  rw [coeff_lukasiewiczSeries, Fintype.sum_unique,
    show (default : LukasiewiczPath 1) = horizOne from rfl, upWeight_horizOne]

@[simp]
theorem map_lukasiewiczSeries {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : ℕ → R) : (lukasiewiczSeries f).map φ = lukasiewiczSeries (φ ∘ f) := by
  ext ℓ; simp [map_sum, map_upWeight]

/-- At constant weight `1`, `lukasiewiczSeries` recovers `catalanSeries`. -/
@[simp]
theorem lukasiewiczSeries_const_one (R : Type*) [CommSemiring R] :
    lukasiewiczSeries (fun _ ↦ (1 : R)) = catalanSeries.map (Nat.castRingHom R) := by
  ext ℓ; simp [card_lukasiewiczPath]

/-- When horizontal weights equal `f 0`, up weights equal `f`, and down weights equal `1`,
`lukasiewiczWeightSeries` reduces to `lukasiewiczSeries f`. -/
theorem lukasiewiczWeightSeries_const_eq_lukasiewiczSeries {R : Type*} [CommSemiring R]
    (f : ℕ → R) :
    lukasiewiczWeightSeries (fun _ ↦ f 0) f (fun _ ↦ 1) = lukasiewiczSeries f := by
  ext ℓ; simp [weight_const_eq_upWeight]

private def tailUpWeight {R : Type*} [CommSemiring R] (f : ℕ → R) {m : ℕ}
    (p : LukasiewiczPath (m + 1)) : R :=
  ∏ i : Fin m, stepFactor f (p.steps i.succ)

private theorem upWeight_eq_mul_tailUpWeight {R : Type*} [CommSemiring R] (f : ℕ → R) {k m : ℕ}
    (p : LukasiewiczPath (m + 1)) (hp0 : p.steps 0 = (k : ℤ)) :
    p.upWeight f = f k * tailUpWeight f p := by
  rw [upWeight_eq_prod_steps, Fin.prod_univ_succ, hp0]; simp [stepFactor, tailUpWeight]

private theorem tailUpWeight_headZeroEquiv_symm {R : Type*} [CommSemiring R] (f : ℕ → R) {m : ℕ}
    (q : LukasiewiczPath m) : tailUpWeight f ((headZeroEquiv m).symm q).val = q.upWeight f := by
  rw [upWeight_eq_prod_steps, tailUpWeight]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change stepFactor f (((horizOne.append q).cast (Nat.add_comm 1 m)).steps i.succ) =
    stepFactor f (q.steps i)
  rw [cast_steps,
    show i.succ.cast (Nat.add_comm 1 m).symm = Fin.natAdd 1 i from Fin.ext (by simp; omega),
    steps_append_natAdd]

private theorem tailUpWeight_headSuccEquiv_symm {R : Type*} [CommSemiring R] (f : ℕ → R)
    {k m : ℕ} (r : Fin m) (q₁ : LukasiewiczPath r.val)
    (q₂ : { q : LukasiewiczPath (m - r.val) //
      q.steps ⟨0, by have := r.isLt; omega⟩ = (k : ℤ) }) :
    tailUpWeight f ((headSuccEquiv k m).symm ⟨r, q₁, q₂⟩).val =
      q₁.upWeight f *
        tailUpWeight f
          (q₂.val.cast (show m - r.val = (m - 1 - r.val) + 1 by have := r.isLt; omega)) := by
  rw [upWeight_eq_prod_steps, tailUpWeight, tailUpWeight]
  have hcast : m = (r.val + 1) + (m - 1 - r.val) := by have := r.isLt; omega
  change (∏ i : Fin m, stepFactor f (assembleSteps k r q₁ q₂.val i.succ)) = _
  rw [← Equiv.prod_comp (finCongr hcast.symm), Fin.prod_univ_add, Fin.prod_univ_castSucc]
  have hlast : stepFactor f (assembleSteps k r q₁ q₂.val
      (finCongr hcast.symm (Fin.castAdd _ (Fin.last r.val))).succ) = 1 := by
    simp [assembleSteps, stepFactor]
  rw [hlast, mul_one]
  congr 1
  · exact Finset.prod_congr rfl fun a _ ↦ by
      simp [assembleSteps, Fin.val_castSucc, Nat.succ_le_of_lt a.isLt]
  · refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [cast_steps]
    simp only [finCongr_apply, Fin.val_succ, Fin.val_cast, Fin.val_natAdd, assembleSteps,
      show r.val + 1 + b.val + 1 ≠ 0 by omega, ↓reduceDIte,
      show ¬r.val + 1 + b.val + 1 ≤ r.val by omega, show r.val + 1 + b.val + 1 ≠ r.val + 1 by omega]
    congr 2; ext; dsimp; omega

private theorem sum_tailUpWeight_eq_coeff_pow {R : Type*} [CommSemiring R] (f : ℕ → R) :
    ∀ k m : ℕ,
      (∑ p : { p : LukasiewiczPath (m + 1) // p.steps 0 = (k : ℤ) }, tailUpWeight f p.val) =
        coeff (m + 1) ((X * lukasiewiczSeries f) ^ (k + 1))
  | 0, m => by
    rw [Nat.cast_zero, pow_one, coeff_succ_X_mul, coeff_lukasiewiczSeries,
      ← (headZeroEquiv m).symm.sum_comp
        (fun p : { p : LukasiewiczPath (m + 1) // p.steps 0 = 0 } ↦ tailUpWeight f p.val)]
    exact Finset.sum_congr rfl fun q _ ↦ tailUpWeight_headZeroEquiv_symm f q
  | k + 1, m => by
    rw [Nat.cast_add, Nat.cast_one,
      ← (headSuccEquiv k m).symm.sum_comp
        (fun p : { p : LukasiewiczPath (m + 1) // p.steps 0 = (k : ℤ) + 1 } ↦ tailUpWeight f p.val),
      Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type]
    have hpow : (X * lukasiewiczSeries f) ^ (k + 2) =
        X * (lukasiewiczSeries f * (X * lukasiewiczSeries f) ^ (k + 1)) := by ring
    rw [hpow, coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (lukasiewiczSeries f) * coeff b ((X * lukasiewiczSeries f) ^ (k + 1))),
      Finset.sum_range_succ, Nat.sub_self,
      show coeff 0 ((X * lukasiewiczSeries f) ^ (k + 1)) = 0 by
        rw [mul_pow, coeff_X_pow_mul', ite_eq_right (by omega)],
      mul_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hm_sub : m - r.val = (m - 1 - r.val) + 1 := by have := r.isLt; omega
    let eCast :
        { q : LukasiewiczPath (m - r.val) //
            q.steps ⟨0, by have := r.isLt; omega⟩ = (k : ℤ) } ≃
          { q : LukasiewiczPath ((m - 1 - r.val) + 1) // q.steps 0 = (k : ℤ) } :=
      { toFun q := ⟨q.val.cast hm_sub, by rw [cast_steps]; exact q.property⟩
        invFun q := ⟨q.val.cast hm_sub.symm, by rw [cast_steps]; exact q.property⟩
        left_inv q := Subtype.ext (by simp)
        right_inv q := Subtype.ext (by simp) }
    have hrec := sum_tailUpWeight_eq_coeff_pow f k (m - 1 - r.val)
    rw [show coeff (m - r.val) ((X * lukasiewiczSeries f) ^ (k + 1)) =
          coeff ((m - 1 - r.val) + 1) ((X * lukasiewiczSeries f) ^ (k + 1)) by rw [hm_sub],
      coeff_lukasiewiczSeries, ← hrec, ← eCast.sum_comp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q₂ _ ↦ tailUpWeight_headSuccEquiv_symm f r q₁ q₂

section CommRing

variable {R : Type*} [CommRing R]

/-- **Łukasiewicz functional equation.** Over any commutative ring $R$ and for any weight sequence
`f : ℕ → R`, the Łukasiewicz generating series satisfies
$L_f(X) = F_f\bigl(X \cdot L_f(X)\bigr)$. -/
theorem lukasiewiczSeries_eq_subst (f : ℕ → R) :
    lukasiewiczSeries f = (lukasiewiczStepSeries f).subst (X * lukasiewiczSeries f) := by
  let T : R⟦X⟧ := X * lukasiewiczSeries f
  have hT : HasSubst T := .of_constantCoeff_zero' (by simp [T])
  have hsubst : (lukasiewiczStepSeries f).subst T = 1 + T * (PowerSeries.mk f).subst T := by
    rw [lukasiewiczStepSeries_def, ← coe_substAlgHom hT, map_add, map_mul, map_one,
      coe_substAlgHom, subst_X hT]
  rw [hsubst]
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, constantCoeff_lukasiewiczSeries]
    simp [T]
  | succ m =>
    rw [map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
      coeff_mul_subst_mul_X T (PowerSeries.mk f) (lukasiewiczSeries f) (m + 1),
      coeff_lukasiewiczSeries]
    have hT_mul : ∀ k : ℕ, T * (X * lukasiewiczSeries f) ^ k =
        (X * lukasiewiczSeries f) ^ (k + 1) := fun k ↦ by dsimp [T]; ring
    simp_rw [coeff_mk, hT_mul, ← sum_tailUpWeight_eq_coeff_pow f, Finset.mul_sum]
    have hpart : ∀ p ∈ (Finset.univ : Finset (LukasiewiczPath (m + 1))),
        (p.steps 0).toNat ∈ Finset.range (m + 2) := fun p _ ↦ by
      have h0 := p.steps_zero_nonneg
      have hle := p.steps_le_sub_one_sub 0
      simp only [Fin.val_zero] at hle
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hpart (fun p ↦ p.upWeight f)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let eFib : { p : LukasiewiczPath (m + 1) // p.steps 0 = (k : ℤ) } ≃
        { p : LukasiewiczPath (m + 1) //
          p ∈ Finset.univ.filter (fun p : LukasiewiczPath (m + 1) ↦ (p.steps 0).toNat = k) } :=
      { toFun p := ⟨p.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [p.property]; simp⟩⟩
        invFun p := ⟨p.val, by
          have h := (Finset.mem_filter.mp p.property).2; have h0 := p.val.steps_zero_nonneg; omega⟩
        left_inv _ := Subtype.ext rfl
        right_inv _ := Subtype.ext rfl }
    rw [← Finset.sum_coe_sort, ← eFib.sum_comp]
    exact Finset.sum_congr rfl fun p _ ↦ upWeight_eq_mul_tailUpWeight f p.val p.property

/-- Shifted implicit functional equation $X L_f(X) = X F_f(X L_f(X))$. -/
theorem X_mul_lukasiewiczSeries_eq_X_mul_subst (f : ℕ → R) :
    X * lukasiewiczSeries f = X * (lukasiewiczStepSeries f).subst (X * lukasiewiczSeries f) :=
  congrArg (X * ·) (lukasiewiczSeries_eq_subst f)

/-- **Identification with `PowerSeries.lagrangeSeries`.** Over any commutative ring $R$,
$X \cdot L_f(X)$ equals the Lagrange solution series $T_{F_f}(X)$ of $F_f(X) =
1 + \sum_{j \ge 0} f(j) X^{j+1}$. -/
theorem X_mul_lukasiewiczSeries_eq_lagrangeSeries (f : ℕ → R) :
    X * lukasiewiczSeries f = lagrangeSeries (lukasiewiczStepSeries f) (by simp) :=
  (eq_lagrangeSeries_iff (lukasiewiczStepSeries f) (by simp)).mpr
    ⟨by simp, X_mul_lukasiewiczSeries_eq_X_mul_subst f⟩

/-- Uniqueness characterization of `lukasiewiczSeries f` by $G = F_f(X \cdot G)$. -/
theorem eq_lukasiewiczSeries_iff (f : ℕ → R) {G : R⟦X⟧} :
    G = lukasiewiczSeries f ↔ G = (lukasiewiczStepSeries f).subst (X * G) := by
  constructor
  · rintro rfl; exact lukasiewiczSeries_eq_subst f
  · intro hG
    have hXG : X * G = lagrangeSeries (lukasiewiczStepSeries f) (by simp) :=
      (eq_lagrangeSeries_iff (lukasiewiczStepSeries f) (by simp)).mpr
        ⟨by simp, congrArg (X * ·) hG⟩
    rw [← X_mul_lukasiewiczSeries_eq_lagrangeSeries f] at hXG
    ext n; simpa only [coeff_succ_X_mul] using congrArg (coeff (n + 1)) hXG

/-- Over any commutative ring $R$, there exists a unique formal power series $G \in R\llbracket X
\rrbracket$ satisfying $G = F_f(X \cdot G)$. -/
theorem existsUnique_lukasiewiczSeries (f : ℕ → R) :
    ∃! G : R⟦X⟧, G = (lukasiewiczStepSeries f).subst (X * G) :=
  ⟨lukasiewiczSeries f, lukasiewiczSeries_eq_subst f, fun _ h ↦ (eq_lukasiewiczSeries_iff f).mpr h⟩

/-- **Division-free Lagrange–Bürmann formula for weighted Łukasiewicz paths.** Over any commutative
ring $R$, $(n + 1) \cdot [X^n] L_f(X) = [X^n] F_f(X)^{n+1}$ for all $n \in \mathbb{N}$. -/
theorem nsmul_coeff_lukasiewiczSeries (f : ℕ → R) (n : ℕ) :
    (n + 1) • coeff n (lukasiewiczSeries f) = coeff n (lukasiewiczStepSeries f ^ (n + 1)) := by
  have hlag := nsmul_coeff_succ_lagrangeSeries (lukasiewiczStepSeries f) (by simp) n
  rwa [← X_mul_lukasiewiczSeries_eq_lagrangeSeries f, coeff_succ_X_mul] at hlag

/-- **$\mathbb{Q}$-algebra Lagrange–Bürmann formula for weighted Łukasiewicz paths.** Over any
commutative $\mathbb{Q}$-algebra $R$, $[X^n] L_f(X) = \frac{1}{n + 1} [X^n] F_f(X)^{n+1}$. -/
theorem coeff_lukasiewiczSeries_eq_div [Algebra ℚ R] (f : ℕ → R) (n : ℕ) :
    coeff n (lukasiewiczSeries f) =
      algebraMap ℚ R (1 / (n + 1 : ℚ)) * coeff n (lukasiewiczStepSeries f ^ (n + 1)) := by
  have hlag := coeff_succ_lagrangeSeries (lukasiewiczStepSeries f) (by simp) n
  rwa [← X_mul_lukasiewiczSeries_eq_lagrangeSeries f, coeff_succ_X_mul] at hlag

end CommRing

end StepSeriesAndFunctionalEq

/-! ### Non-vacuity and separation witness -/

/-- Non-vacuity witness over `ℤ`: weighting steps `(1, j)` by `j + 2` gives degree-`2` coefficient
`7` (`(0, 0)` has weight `2^2 = 4` and `(1, -1)` has weight `3`), strictly separating
`lukasiewiczSeries` from the unweighted Catalan count `C_2 = 2`. -/
theorem coeff_two_lukasiewiczSeries_add_two_int :
    coeff 2 (lukasiewiczSeries (fun j : ℕ ↦ (j : ℤ) + 2)) = 7 ∧
      lukasiewiczSeries (fun j : ℕ ↦ (j : ℤ) + 2) ≠
        catalanSeries.map (Nat.castRingHom ℤ) := by
  have hc2 : coeff 2 (lukasiewiczSeries (fun j : ℕ ↦ (j : ℤ) + 2)) = 7 := by
    rw [coeff_lukasiewiczSeries, LukasiewiczPath.sum_lukasiewiczPath_two,
      LukasiewiczPath.horizTwo_def, LukasiewiczPath.upWeight_append,
      LukasiewiczPath.upWeight_horizOne, LukasiewiczPath.upWeight_def, Finset.prod_range_succ,
      Finset.prod_range_one, LukasiewiczPath.upCount_hookPath_ne (by omega) (by omega),
      show (1 : ℕ) = 2 - 1 by rfl, LukasiewiczPath.upCount_hookPath_pred (by omega)]
    norm_num
  refine ⟨hc2, fun heq ↦ ?_⟩
  have hcat : coeff 2 (catalanSeries.map (Nat.castRingHom ℤ)) = 2 := by simp [catalan_two]
  rw [heq, hcat] at hc2; omega

end PowerSeries
