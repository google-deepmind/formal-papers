module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Newton Divided Differences and Nodal Lagrange Weight Bounds

This module develops the algebraic and order-theoretic theory of nodal Lagrange weights and Newton
divided differences on finite sets of distinct nodes over fields and strictly ordered fields:

1. **Nodal Lagrange weights (`nodalWeight`)**: for a finite index set `s : Finset ι`, nodes
   `x : ι → K`, and an index `k : ι`, the nodal weight is
   `∏ i ∈ s.erase k, (x k - x i)⁻¹`. We establish its definitional, singleton, inversion,
   nonvanishing, congruence, and node-erasure API.
2. **Newton divided differences (`dividedDiff`)**: defined by
   `∑ k ∈ s, f (x k) * nodalWeight s x k`, together with its evaluation on empty, singleton, and
   pair sets, linearity, the fundamental two-node recurrence (`dividedDiff_recurrence`), and the
   Leibniz product rule on integer intervals (`dividedDiff_mul`).
3. **Monomials, shifted reciprocals, and positivity**: exact vanishing and normalization for
   monomials `t ^ d` when `d + 1 < s.card` or `d + 1 = s.card`, exact product evaluation for
   shifted reciprocals `(c - t)⁻¹`, and nonnegativity of divided differences of
   `t ^ d * ∏ c ∈ T, (c - t)⁻¹` on nonnegative nodes strictly below `T`.
4. **Partial-sum nodal-weight bounds**: over a strictly ordered field, for strictly increasing
   nodes on `Finset.Icc 1 n`, the sign-exact partial-sum inequality
   `|∑ k ∈ Finset.Icc 1 l, x k ^ d * nodalWeight (Finset.Icc 1 n) x k| ≤`
   `x l ^ d * |nodalWeight (Finset.Icc 1 n) x l|` (for nonnegative nodes) and its reciprocal-node
   dual `|∑ k ∈ Finset.Icc l n, nodalWeight (Finset.Icc 1 n) x k / x k ^ (d + 1)| ≤`
   `|nodalWeight (Finset.Icc 1 n) x l / x l ^ (d + 1)|` (for positive nodes).
5. **Operator-level Lagrange/Vieta decomposition**: the polynomial partition-of-unity evaluation
   `∑ k ∈ s, nodalWeight s x k * ∏ i ∈ s.erase k, (y - x i) = 1` and its module-valued Vieta
   expansion `sum_nodalWeight_smul_powerset_eq`.
6. **Non-vacuity and sharpness witnesses**: concrete witnesses on `ℚ` exhibiting nonvanishing at
   `d = n - 1`, active realization of the ordered-field bounds, and sharpness of the node
   nonnegativity hypothesis.

## Main declarations

* `FiniteDifference.nodalWeight`, `FiniteDifference.nodalWeight_def`,
  `FiniteDifference.nodalWeight_empty`, `FiniteDifference.nodalWeight_singleton`,
  `FiniteDifference.nodalWeight_eq_inv_prod`, `FiniteDifference.nodalWeight_ne_zero`,
  `FiniteDifference.nodalWeight_congr`, `FiniteDifference.nodalWeight_eq_inv_mul_erase`,
  `FiniteDifference.nodalWeight_erase_mul_of_ne`, `FiniteDifference.nodalWeight_erase_mul`:
  nodal Lagrange weights and their core algebraic API.
* `FiniteDifference.dividedDiff`, `FiniteDifference.dividedDiff_def`,
  `FiniteDifference.dividedDiff_empty`, `FiniteDifference.dividedDiff_singleton`,
  `FiniteDifference.dividedDiff_pair`, `FiniteDifference.dividedDiff_congr`,
  `FiniteDifference.dividedDiff_zero`, `FiniteDifference.dividedDiff_add`,
  `FiniteDifference.dividedDiff_sub`, `FiniteDifference.dividedDiff_neg`,
  `FiniteDifference.dividedDiff_const_mul`, `FiniteDifference.dividedDiff_mul_const`,
  `FiniteDifference.dividedDiff_sum`: Newton divided differences and linearity.
* `FiniteDifference.dividedDiff_recurrence`, `FiniteDifference.dividedDiff_mul`: fundamental
  divided-difference recurrence and Leibniz product rule.
* `FiniteDifference.dividedDiff_pow_eq_zero`, `FiniteDifference.dividedDiff_pow_eq_one`,
  `FiniteDifference.dividedDiff_pow_nonneg`, `FiniteDifference.dividedDiff_inv_sub`,
  `FiniteDifference.dividedDiff_inv_sub_pos`, `FiniteDifference.dividedDiff_inv_sub_nonneg`,
  `FiniteDifference.dividedDiff_pow_mul_prod_inv_sub_nonneg`: evaluations and positivity for
  monomials and shifted-reciprocal products.
* `FiniteDifference.sum_pow_mul_nodalWeight_eq_zero`,
  `FiniteDifference.neg_one_pow_mul_sum_pow_mul_nodalWeight_nonneg`,
  `FiniteDifference.abs_sum_pow_mul_nodalWeight_le`,
  `FiniteDifference.abs_sum_nodalWeight_div_pow_le`: partial-sum nodal-weight bounds.
* `FiniteDifference.sum_nodalWeight_mul_prod_sub_eq_one`,
  `FiniteDifference.sum_nodalWeight_smul_powerset_eq`: Lagrange/Vieta decomposition identities.
* `FiniteDifference.exists_dividedDiff_pow_ne_zero_rat`,
  `FiniteDifference.exists_abs_sum_pow_mul_nodalWeight_gt_rat`,
  `FiniteDifference.exists_strictMono_pos_nodalWeight_rat`: non-vacuity and sharpness witnesses on
  `ℚ`.

## References

* Nuha Diab, *Selecting Optimal Sampling Rate for Stable Super-Resolution*, arXiv:2502.06673
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FiniteDifference

section NodalWeight

variable {ι K : Type*} [Field K] [DecidableEq ι]

/-- The nodal Lagrange weight `∏ i ∈ s.erase k, (x k - x i)⁻¹` associated with a finite index set
`s`, node map `x : ι → K`, and index `k`. When `x` is not injective on `s`, repeated-node factors
are totalized via `0⁻¹ = 0` in `K`. -/
noncomputable def nodalWeight (s : Finset ι) (x : ι → K) (k : ι) : K :=
  ∏ i ∈ s.erase k, (x k - x i)⁻¹

/-- Definitional formula for `nodalWeight`. -/
theorem nodalWeight_def (s : Finset ι) (x : ι → K) (k : ι) :
    nodalWeight s x k = ∏ i ∈ s.erase k, (x k - x i)⁻¹ :=
  rfl

/-- On the empty index set, every nodal Lagrange weight equals `1`. -/
@[simp]
theorem nodalWeight_empty (x : ι → K) (k : ι) :
    nodalWeight (∅ : Finset ι) x k = 1 := by
  simp [nodalWeight_def]

/-- On a singleton index set `{k}`, the nodal Lagrange weight at `k` equals `1`. -/
@[simp]
theorem nodalWeight_singleton (x : ι → K) (k : ι) :
    nodalWeight ({k} : Finset ι) x k = 1 := by
  simp [nodalWeight_def]

/-- Writes `nodalWeight s x k` as the inverse of the nodal difference product
`∏ i ∈ s.erase k, (x k - x i)`. -/
theorem nodalWeight_eq_inv_prod (s : Finset ι) (x : ι → K) (k : ι) :
    nodalWeight s x k = (∏ i ∈ s.erase k, (x k - x i))⁻¹ := by
  rw [nodalWeight_def, Finset.prod_inv_distrib]

/-- For nodes injective on `s` and `k ∈ s`, `nodalWeight s x k` is nonzero. -/
theorem nodalWeight_ne_zero {s : Finset ι} {x : ι → K} {k : ι}
    (hx : Set.InjOn x s) (hk : k ∈ s) : nodalWeight s x k ≠ 0 := by
  rw [nodalWeight_def, Finset.prod_ne_zero_iff]
  intro i hi
  rcases Finset.mem_erase.mp hi with ⟨hik, his⟩
  exact inv_ne_zero (sub_ne_zero.mpr (hx.ne hk his hik.symm))

/-- Congruence for `nodalWeight` when two node maps agree on `s` and `k ∈ s`. -/
theorem nodalWeight_congr {s : Finset ι} {x y : ι → K} {k : ι}
    (hk : k ∈ s) (h : ∀ i ∈ s, x i = y i) :
    nodalWeight s x k = nodalWeight s y k := by
  rw [nodalWeight_def, nodalWeight_def]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [h k hk, h i (Finset.mem_of_mem_erase hi)]

/-- Removing a distinct index `a ∈ s` factors `(x k - x a)⁻¹` out of `nodalWeight s x k`. -/
theorem nodalWeight_eq_inv_mul_erase {s : Finset ι} {x : ι → K} {k a : ι}
    (ha : a ∈ s) (hka : k ≠ a) :
    nodalWeight s x k = (x k - x a)⁻¹ * nodalWeight (s.erase a) x k := by
  rw [nodalWeight_def, nodalWeight_def,
    ← Finset.mul_prod_erase (s.erase k) (fun i ↦ (x k - x i)⁻¹)
      (Finset.mem_erase.mpr ⟨hka.symm, ha⟩),
    Finset.erase_right_comm]

/-- Removing a distinct index `a ∈ s` with `x k ≠ x a` multiplies `nodalWeight s x k` by
`x k - x a`. -/
theorem nodalWeight_erase_mul_of_ne {s : Finset ι} {x : ι → K} {k a : ι}
    (ha : a ∈ s) (hka : k ≠ a) (hx : x k ≠ x a) :
    nodalWeight (s.erase a) x k = nodalWeight s x k * (x k - x a) := by
  rw [nodalWeight_eq_inv_mul_erase ha hka, mul_right_comm, inv_mul_cancel₀ (sub_ne_zero.mpr hx),
    one_mul]

/-- For nodes injective on `s` and distinct `k, a ∈ s`, removing `a` multiplies `nodalWeight s x k`
by `x k - x a`. -/
theorem nodalWeight_erase_mul {s : Finset ι} {x : ι → K} {k a : ι}
    (hx : Set.InjOn x s) (hk : k ∈ s) (ha : a ∈ s) (hka : k ≠ a) :
    nodalWeight (s.erase a) x k = nodalWeight s x k * (x k - x a) :=
  nodalWeight_erase_mul_of_ne ha hka (hx.ne hk ha hka)

end NodalWeight

section DividedDiffBasic

variable {ι K : Type*} [Field K] [DecidableEq ι]

/-- The Newton divided difference `∑ k ∈ s, f (x k) * nodalWeight s x k` of `f : K → K` on the
nodes indexed by `s : Finset ι`. -/
noncomputable def dividedDiff (s : Finset ι) (x : ι → K) (f : K → K) : K :=
  ∑ k ∈ s, f (x k) * nodalWeight s x k

/-- Definitional formula for `dividedDiff`. -/
theorem dividedDiff_def (s : Finset ι) (x : ι → K) (f : K → K) :
    dividedDiff s x f = ∑ k ∈ s, f (x k) * nodalWeight s x k :=
  rfl

/-- Divided difference on the empty index set vanishes. -/
@[simp]
theorem dividedDiff_empty (x : ι → K) (f : K → K) :
    dividedDiff (∅ : Finset ι) x f = 0 := by
  simp [dividedDiff_def]

/-- Divided difference on a singleton index set `{k}` evaluates `f` at `x k`. -/
@[simp]
theorem dividedDiff_singleton (x : ι → K) (f : K → K) (k : ι) :
    dividedDiff ({k} : Finset ι) x f = f (x k) := by
  simp [dividedDiff_def]

/-- Divided difference on a two-element index set `{a, b}` with `a ≠ b`. -/
theorem dividedDiff_pair {x : ι → K} {f : K → K} {a b : ι} (hab : a ≠ b) :
    dividedDiff ({a, b} : Finset ι) x f = (f (x b) - f (x a)) / (x b - x a) := by
  rw [dividedDiff_def, Finset.sum_pair hab, nodalWeight_def, nodalWeight_def]
  have ha : ({a, b} : Finset ι).erase a = {b} := by
    ext i; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  have hb : ({a, b} : Finset ι).erase b = {a} := by
    ext i; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
  rw [ha, hb, Finset.prod_singleton, Finset.prod_singleton,
    show x a - x b = -(x b - x a) by ring, inv_neg, div_eq_mul_inv]
  ring

/-- Congruence for `dividedDiff` when two functions agree at all nodes indexed by `s`. -/
theorem dividedDiff_congr {s : Finset ι} {x : ι → K} {f g : K → K}
    (h : ∀ k ∈ s, f (x k) = g (x k)) :
    dividedDiff s x f = dividedDiff s x g := by
  rw [dividedDiff_def, dividedDiff_def]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h k hk]

/-- Divided difference of the constant zero function vanishes. -/
@[simp]
theorem dividedDiff_zero (s : Finset ι) (x : ι → K) :
    dividedDiff s x (fun _ ↦ (0 : K)) = 0 := by
  simp [dividedDiff_def]

/-- Additivity of `dividedDiff` in the function argument. -/
theorem dividedDiff_add (s : Finset ι) (x : ι → K) (f g : K → K) :
    dividedDiff s x (fun t ↦ f t + g t) = dividedDiff s x f + dividedDiff s x g := by
  simp only [dividedDiff_def, add_mul, Finset.sum_add_distrib]

/-- Compatibility of `dividedDiff` with pointwise subtraction. -/
theorem dividedDiff_sub (s : Finset ι) (x : ι → K) (f g : K → K) :
    dividedDiff s x (fun t ↦ f t - g t) = dividedDiff s x f - dividedDiff s x g := by
  simp only [dividedDiff_def, sub_mul, Finset.sum_sub_distrib]

/-- Compatibility of `dividedDiff` with pointwise negation. -/
theorem dividedDiff_neg (s : Finset ι) (x : ι → K) (f : K → K) :
    dividedDiff s x (fun t ↦ -f t) = -dividedDiff s x f := by
  simp only [dividedDiff_def, neg_mul, Finset.sum_neg_distrib]

/-- Left scalar linearity of `dividedDiff`. -/
theorem dividedDiff_const_mul (s : Finset ι) (x : ι → K) (c : K) (f : K → K) :
    dividedDiff s x (fun t ↦ c * f t) = c * dividedDiff s x f := by
  simp only [dividedDiff_def, mul_assoc, Finset.mul_sum]

/-- Right scalar linearity of `dividedDiff`. -/
theorem dividedDiff_mul_const (s : Finset ι) (x : ι → K) (f : K → K) (c : K) :
    dividedDiff s x (fun t ↦ f t * c) = dividedDiff s x f * c := by
  simp only [dividedDiff_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite-sum linearity of `dividedDiff`. -/
theorem dividedDiff_sum {α : Type*} (s : Finset ι) (x : ι → K) (u : Finset α)
    (F : α → K → K) :
    dividedDiff s x (fun t ↦ ∑ j ∈ u, F j t) = ∑ j ∈ u, dividedDiff s x (F j) := by
  simp only [dividedDiff_def, Finset.sum_mul]
  exact Finset.sum_comm

/-- Fundamental recurrence for Newton divided differences: for distinct `a, b ∈ s` with `x`
injective on `s`,
`dividedDiff s x f = (dividedDiff (s.erase a) x f - dividedDiff (s.erase b) x f) / (x b - x a)`.
-/
theorem dividedDiff_recurrence {s : Finset ι} {x : ι → K} {a b : ι}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hx : Set.InjOn x s) (f : K → K) :
    dividedDiff s x f =
      (dividedDiff (s.erase a) x f - dividedDiff (s.erase b) x f) / (x b - x a) := by
  have hba : x b - x a ≠ 0 := sub_ne_zero.mpr (hx.ne hb ha hab.symm)
  rw [eq_div_iff hba]
  have herase : ∀ c ∈ s, dividedDiff (s.erase c) x f =
      ∑ k ∈ s, f (x k) * (nodalWeight s x k * (x k - x c)) := fun c hc ↦ by
    rw [dividedDiff_def,
      ← Finset.add_sum_erase s (fun k ↦ f (x k) * (nodalWeight s x k * (x k - x c))) hc]
    simp only [sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_erase.mp hk with ⟨hkc, hks⟩
    rw [nodalWeight_erase_mul hx hks hc hkc]
  rw [herase a ha, herase b hb, ← Finset.sum_sub_distrib, dividedDiff_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end DividedDiffBasic

private lemma erase_left_Icc (a b : ℕ) :
    (Finset.Icc a b).erase a = Finset.Icc (a + 1) b := by
  ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

private lemma erase_right_Icc {a b : ℕ} (hb : 1 ≤ b) :
    (Finset.Icc a b).erase b = Finset.Icc a (b - 1) := by
  ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

private lemma injOn_Icc_mono {α : Type*} {x : ℕ → α} {a b a' b' : ℕ}
    (hx : Set.InjOn x (Finset.Icc a b)) (ha : a ≤ a') (hb : b' ≤ b) :
    Set.InjOn x (Finset.Icc a' b') :=
  hx.mono (by intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega)

section DividedDiffLeibniz

variable {K : Type*} [Field K]

/-- Leibniz product rule for Newton divided differences on an integer interval `Finset.Icc a b`.
-/
theorem dividedDiff_mul {x : ℕ → K} {a b : ℕ} (hab : a ≤ b)
    (hx : Set.InjOn x (Finset.Icc a b)) (u v : K → K) :
    dividedDiff (Finset.Icc a b) x (fun t ↦ u t * v t) =
      ∑ r ∈ Finset.Icc a b,
        dividedDiff (Finset.Icc a r) x u * dividedDiff (Finset.Icc r b) x v := by
  suffices h : ∀ n a b : ℕ, b - a = n → a ≤ b → Set.InjOn x (Finset.Icc a b) →
      dividedDiff (Finset.Icc a b) x (fun t ↦ u t * v t) =
        ∑ r ∈ Finset.Icc a b,
          dividedDiff (Finset.Icc a r) x u * dividedDiff (Finset.Icc r b) x v from
    h (b - a) a b rfl hab hx
  intro n
  induction n with
  | zero =>
    intro a b hba hab _
    obtain rfl : a = b := by omega
    simp
  | succ n ih =>
    intro a b hba hab hx
    have hlt : a < b := by omega
    have ha_mem : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
    have hba_ne : x b - x a ≠ 0 := sub_ne_zero.mpr (hx.ne hb_mem ha_mem hlt.ne')
    have hrec := dividedDiff_recurrence ha_mem hb_mem hlt.ne hx (fun t ↦ u t * v t)
    rw [erase_left_Icc, erase_right_Icc (by omega), eq_div_iff hba_ne] at hrec
    have hL := ih (a + 1) b (by omega) (by omega) (injOn_Icc_mono hx (by omega) le_rfl)
    have hR := ih a (b - 1) (by omega) (by omega) (injOn_Icc_mono hx le_rfl (by omega))
    have hsum1 :
        ∑ r ∈ Finset.Icc a b,
          (x r - x a) * dividedDiff (Finset.Icc a r) x u * dividedDiff (Finset.Icc r b) x v =
        ∑ r ∈ Finset.Icc (a + 1) b,
          (dividedDiff (Finset.Icc (a + 1) r) x u - dividedDiff (Finset.Icc a (r - 1)) x u) *
            dividedDiff (Finset.Icc r b) x v := by
      rw [← Finset.add_sum_erase _ _ ha_mem, erase_left_Icc]
      simp only [sub_self, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' := Finset.mem_Icc.mp hr
      have hru := dividedDiff_recurrence
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (by omega : a ≠ r) (injOn_Icc_mono hx le_rfl hr'.2) u
      have hxra : x r - x a ≠ 0 :=
        sub_ne_zero.mpr (hx.ne (Finset.mem_Icc.mpr ⟨by omega, hr'.2⟩) ha_mem (by omega))
      rw [erase_left_Icc, erase_right_Icc (by omega), eq_div_iff hxra] at hru
      rw [mul_comm (x r - x a), hru]
    have hsum2 :
        ∑ r ∈ Finset.Icc a b,
          dividedDiff (Finset.Icc a r) x u * ((x b - x r) * dividedDiff (Finset.Icc r b) x v) =
        ∑ r ∈ Finset.Icc a (b - 1),
          dividedDiff (Finset.Icc a r) x u *
            (dividedDiff (Finset.Icc (r + 1) b) x v - dividedDiff (Finset.Icc r (b - 1)) x v) := by
      rw [← Finset.add_sum_erase _ _ hb_mem, erase_right_Icc (by omega)]
      simp only [sub_self, zero_mul, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' := Finset.mem_Icc.mp hr
      have hrv := dividedDiff_recurrence
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        (by omega : r ≠ b) (injOn_Icc_mono hx hr'.1 le_rfl) v
      have hxbr : x b - x r ≠ 0 :=
        sub_ne_zero.mpr (hx.ne hb_mem (Finset.mem_Icc.mpr ⟨hr'.1, by omega⟩) (by omega))
      rw [erase_left_Icc, erase_right_Icc (by omega), eq_div_iff hxbr] at hrv
      rw [mul_comm (x b - x r), hrv]
    have hshift :
        ∑ r ∈ Finset.Icc (a + 1) b,
          dividedDiff (Finset.Icc a (r - 1)) x u * dividedDiff (Finset.Icc r b) x v =
        ∑ r ∈ Finset.Icc a (b - 1),
          dividedDiff (Finset.Icc a r) x u * dividedDiff (Finset.Icc (r + 1) b) x v := by
      refine Finset.sum_nbij (fun r ↦ r - 1) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h
        dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂; omega
      · intro r hr
        refine ⟨r + 1, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc] at hr ⊢; omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        rw [show r - 1 + 1 = r by omega]
    have hmul :
        dividedDiff (Finset.Icc a b) x (fun t ↦ u t * v t) * (x b - x a) =
        (∑ r ∈ Finset.Icc a b,
          dividedDiff (Finset.Icc a r) x u * dividedDiff (Finset.Icc r b) x v) * (x b - x a) := by
      rw [hrec, hL, hR]
      have hsplit :
          (∑ r ∈ Finset.Icc a b,
            dividedDiff (Finset.Icc a r) x u * dividedDiff (Finset.Icc r b) x v) * (x b - x a) =
          (∑ r ∈ Finset.Icc a b,
            (x r - x a) * dividedDiff (Finset.Icc a r) x u * dividedDiff (Finset.Icc r b) x v) +
          (∑ r ∈ Finset.Icc a b,
            dividedDiff (Finset.Icc a r) x u *
              ((x b - x r) * dividedDiff (Finset.Icc r b) x v)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit, hsum1, hsum2]
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hshift]
      ring
    exact mul_right_cancel₀ hba_ne hmul

end DividedDiffLeibniz

section MonomialAndReciprocal

variable {ι K : Type*} [Field K] [DecidableEq ι]

private lemma dividedDiff_eq_coeff_eval {s : Finset ι} {x : ι → K}
    (hx : Set.InjOn x s) {P : Polynomial K} (hP : P.degree < s.card) :
    dividedDiff s x (fun t ↦ P.eval t) = P.coeff (s.card - 1) := by
  rw [Lagrange.coeff_eq_sum hx hP, dividedDiff_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nodalWeight_eq_inv_prod, div_eq_mul_inv]

/-- The divided difference of `t ^ d` vanishes whenever `d + 1 < s.card` and `x` is injective on
`s`. -/
theorem dividedDiff_pow_eq_zero {s : Finset ι} {x : ι → K} {d : ℕ}
    (hx : Set.InjOn x s) (hd : d + 1 < s.card) :
    dividedDiff s x (fun t ↦ t ^ d) = 0 := by
  have hP : ((Polynomial.X : Polynomial K) ^ d).degree < s.card := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (by omega : d < s.card)
  have h := dividedDiff_eq_coeff_eval hx hP
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at h
  rw [h, ite_eq_right_iff.mpr (by omega)]

/-- The divided difference of `t ^ d` equals `1` whenever `s` is nonempty, `d + 1 = s.card`, and
`x` is injective on `s`. -/
theorem dividedDiff_pow_eq_one {s : Finset ι} {x : ι → K} {d : ℕ}
    (hx : Set.InjOn x s) (hs : s.Nonempty) (hd : d + 1 = s.card) :
    dividedDiff s x (fun t ↦ t ^ d) = 1 := by
  have hpos : 0 < s.card := hs.card_pos
  have hP : ((Polynomial.X : Polynomial K) ^ d).degree < s.card := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (by omega : d < s.card)
  have h := dividedDiff_eq_coeff_eval hx hP
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at h
  rw [h, ite_eq_left_iff.mpr (by omega)]

/-- Exact product formula for the divided difference of a shifted reciprocal `(c - t)⁻¹` on a
nonempty set of distinct nodes avoiding `c`. -/
theorem dividedDiff_inv_sub {s : Finset ι} {x : ι → K} {c : K}
    (hx : Set.InjOn x s) (hs : s.Nonempty) (hc : ∀ k ∈ s, x k ≠ c) :
    dividedDiff s x (fun t ↦ (c - t)⁻¹) = ∏ k ∈ s, (c - x k)⁻¹ := by
  suffices h : ∀ n (s : Finset ι), s.card = n → s.Nonempty → Set.InjOn x s →
      (∀ k ∈ s, x k ≠ c) →
      dividedDiff s x (fun t ↦ (c - t)⁻¹) = ∏ k ∈ s, (c - x k)⁻¹ from
    h s.card s rfl hs hx hc
  intro n
  induction n with
  | zero =>
    intro s hcard hs
    exact absurd hcard hs.card_pos.ne'
  | succ n ih =>
    intro s hcard hs hx hc
    cases n with
    | zero =>
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
      simp
    | succ m =>
      have hcard_ge : 2 ≤ s.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
      have hcard_a : (s.erase a).card = m + 1 := by
        rw [Finset.card_erase_of_mem ha, hcard]; omega
      have hcard_b : (s.erase b).card = m + 1 := by
        rw [Finset.card_erase_of_mem hb, hcard]; omega
      have hne_a : (s.erase a).Nonempty := Finset.card_pos.mp (by omega)
      have hne_b : (s.erase b).Nonempty := Finset.card_pos.mp (by omega)
      have hxa : c - x a ≠ 0 := sub_ne_zero.mpr (hc a ha).symm
      have hxb : c - x b ≠ 0 := sub_ne_zero.mpr (hc b hb).symm
      have hxba : x b - x a ≠ 0 := sub_ne_zero.mpr (hx.ne hb ha hab.symm)
      rw [dividedDiff_recurrence ha hb hab hx,
        ih (s.erase a) hcard_a hne_a (hx.mono (Finset.erase_subset a s))
          (fun k hk ↦ hc k (Finset.mem_of_mem_erase hk)),
        ih (s.erase b) hcard_b hne_b (hx.mono (Finset.erase_subset b s))
          (fun k hk ↦ hc k (Finset.mem_of_mem_erase hk))]
      have hprod_a : ∏ k ∈ s.erase a, (c - x k)⁻¹ =
          (c - x b)⁻¹ * ∏ k ∈ (s.erase a).erase b, (c - x k)⁻¹ :=
        (Finset.mul_prod_erase (s.erase a) (fun k ↦ (c - x k)⁻¹)
          (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)).symm
      have hprod_b : ∏ k ∈ s.erase b, (c - x k)⁻¹ =
          (c - x a)⁻¹ * ∏ k ∈ (s.erase a).erase b, (c - x k)⁻¹ := by
        rw [← Finset.mul_prod_erase (s.erase b) (fun k ↦ (c - x k)⁻¹)
          (Finset.mem_erase.mpr ⟨hab, ha⟩), Finset.erase_right_comm]
      have hprod_s : ∏ k ∈ s, (c - x k)⁻¹ =
          (c - x a)⁻¹ * ((c - x b)⁻¹ * ∏ k ∈ (s.erase a).erase b, (c - x k)⁻¹) := by
        rw [← hprod_a, Finset.mul_prod_erase s (fun k ↦ (c - x k)⁻¹) ha]
      rw [hprod_a, hprod_b, hprod_s]
      field_simp
      ring

end MonomialAndReciprocal

section OrderedPositivity

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over a strictly ordered field, the divided difference of `t ^ d` on nonnegative distinct nodes
indexed by `Finset.Icc a b` is nonnegative for every `d : ℕ`. -/
theorem dividedDiff_pow_nonneg {x : ℕ → K} {a b : ℕ} (hab : a ≤ b)
    (hx : Set.InjOn x (Finset.Icc a b)) (hx0 : ∀ k ∈ Finset.Icc a b, 0 ≤ x k) (d : ℕ) :
    0 ≤ dividedDiff (Finset.Icc a b) x (fun t ↦ t ^ d) := by
  induction d generalizing a b with
  | zero =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcard : 0 + 1 < (Finset.Icc a b).card := by
        rw [Nat.card_Icc]; omega
      rw [dividedDiff_pow_eq_zero hx hcard]
  | succ d ih =>
    have hfun : (fun t : K ↦ t ^ (d + 1)) = (fun t ↦ t * t ^ d) := by
      ext t; rw [pow_succ']
    rw [hfun, dividedDiff_mul hab hx]
    refine Finset.sum_nonneg fun r hr ↦ ?_
    have hr' := Finset.mem_Icc.mp hr
    have hx_ar := injOn_Icc_mono hx le_rfl hr'.2
    have h1 : 0 ≤ dividedDiff (Finset.Icc a r) x (fun t ↦ t) := by
      have hid : (fun t : K ↦ t) = (fun t ↦ t ^ 1) := by ext t; simp
      by_cases h0 : r = a
      · subst h0; simpa using hx0 r hr
      · by_cases h1' : r = a + 1
        · subst h1'
          rw [hid, dividedDiff_pow_eq_one hx_ar ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
            (by rw [Nat.card_Icc]; omega)]
          exact zero_le_one
        · rw [hid, dividedDiff_pow_eq_zero hx_ar (by rw [Nat.card_Icc]; omega)]
    have h2 : 0 ≤ dividedDiff (Finset.Icc r b) x (fun t ↦ t ^ d) :=
      ih hr'.2 (injOn_Icc_mono hx hr'.1 le_rfl) fun k hk ↦
        hx0 k (Finset.mem_Icc.mpr ⟨hr'.1.trans (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2⟩)
    exact mul_nonneg h1 h2

/-- Over a strictly ordered field, the divided difference of `(c - t)⁻¹` on a nonempty set of
distinct nodes strictly below `c` is strictly positive. -/
theorem dividedDiff_inv_sub_pos [DecidableEq ι] {s : Finset ι} {x : ι → K} {c : K}
    (hx : Set.InjOn x s) (hs : s.Nonempty) (hc : ∀ k ∈ s, x k < c) :
    0 < dividedDiff s x (fun t ↦ (c - t)⁻¹) := by
  rw [dividedDiff_inv_sub hx hs (fun k hk ↦ (hc k hk).ne)]
  exact Finset.prod_pos fun k hk ↦ inv_pos.mpr (sub_pos.mpr (hc k hk))

/-- Over a strictly ordered field, the divided difference of `(c - t)⁻¹` on distinct nodes strictly
below `c` is nonnegative. -/
theorem dividedDiff_inv_sub_nonneg [DecidableEq ι] {s : Finset ι} {x : ι → K} {c : K}
    (hx : Set.InjOn x s) (hc : ∀ k ∈ s, x k < c) :
    0 ≤ dividedDiff s x (fun t ↦ (c - t)⁻¹) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact (dividedDiff_inv_sub_pos hx hs hc).le

/-- Over a strictly ordered field, for nonnegative distinct nodes on `Finset.Icc a b` strictly
below every pole in a finite set `T`, the divided difference of `t ^ d * ∏ c ∈ T, (c - t)⁻¹` is
nonnegative. -/
theorem dividedDiff_pow_mul_prod_inv_sub_nonneg {x : ℕ → K} {a b : ℕ} (hab : a ≤ b)
    (hx : Set.InjOn x (Finset.Icc a b)) (hx0 : ∀ k ∈ Finset.Icc a b, 0 ≤ x k)
    (d : ℕ) (T : Finset K) (hT : ∀ k ∈ Finset.Icc a b, ∀ c ∈ T, x k < c) :
    0 ≤ dividedDiff (Finset.Icc a b) x (fun t ↦ t ^ d * ∏ c ∈ T, (c - t)⁻¹) := by
  classical
  induction T using Finset.induction_on generalizing a b with
  | empty => simpa using dividedDiff_pow_nonneg hab hx hx0 d
  | @insert c T hcT ih =>
    have hfun : (fun t : K ↦ t ^ d * ∏ c' ∈ insert c T, (c' - t)⁻¹) =
        (fun t ↦ (c - t)⁻¹ * (t ^ d * ∏ c' ∈ T, (c' - t)⁻¹)) := by
      ext t; rw [Finset.prod_insert hcT]; ring
    rw [hfun, dividedDiff_mul hab hx]
    refine Finset.sum_nonneg fun r hr ↦ ?_
    have hr' := Finset.mem_Icc.mp hr
    have h1 : 0 ≤ dividedDiff (Finset.Icc a r) x (fun t ↦ (c - t)⁻¹) :=
      dividedDiff_inv_sub_nonneg (injOn_Icc_mono hx le_rfl hr'.2) fun k hk ↦
        hT k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans hr'.2⟩) c (Finset.mem_insert_self c T)
    have h2 : 0 ≤ dividedDiff (Finset.Icc r b) x (fun t ↦ t ^ d * ∏ c' ∈ T, (c' - t)⁻¹) :=
      ih hr'.2 (injOn_Icc_mono hx hr'.1 le_rfl)
        (fun k hk ↦ hx0 k (Finset.mem_Icc.mpr ⟨hr'.1.trans (Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2⟩))
        (fun k hk c' hc' ↦ hT k (Finset.mem_Icc.mpr ⟨hr'.1.trans (Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2⟩) c' (Finset.mem_insert_of_mem hc'))
    exact mul_nonneg h1 h2

end OrderedPositivity

section NodalWeightBounds

/-- Moment vanishing of nodal weights on `Finset.Icc 1 n` for degrees `d` with `d + 1 < n`. -/
theorem sum_pow_mul_nodalWeight_eq_zero {K : Type*} [Field K] {n d : ℕ} {x : ℕ → K}
    (hx : Set.InjOn x (Finset.Icc 1 n)) (hd : d + 1 < n) :
    ∑ k ∈ Finset.Icc 1 n, x k ^ d * nodalWeight (Finset.Icc 1 n) x k = 0 := by
  have hcard : d + 1 < (Finset.Icc 1 n).card := by rw [Nat.card_Icc]; omega
  exact dividedDiff_pow_eq_zero hx hcard

private lemma nodalWeight_Icc_split {K : Type*} [Field K] {n l k : ℕ} {x : ℕ → K} (hl : l ≤ n)
    (hk : k ∈ Finset.Icc 1 l) :
    nodalWeight (Finset.Icc 1 n) x k =
      (-1 : K) ^ (n - l) * nodalWeight (Finset.Icc 1 l) x k *
        ∏ j ∈ Finset.Icc (l + 1) n, (x j - x k)⁻¹ := by
  rw [nodalWeight_def, nodalWeight_def]
  have hdisj : Disjoint ((Finset.Icc 1 l).erase k) (Finset.Icc (l + 1) n) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj1)).2
    have h2 := (Finset.mem_Icc.mp hj2).1
    omega
  have hunion : (Finset.Icc 1 n).erase k =
      ((Finset.Icc 1 l).erase k) ∪ Finset.Icc (l + 1) n := by
    ext j; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]
    have hk' := Finset.mem_Icc.mp hk; omega
  rw [hunion, Finset.prod_union hdisj]
  have hneg : ∏ j ∈ Finset.Icc (l + 1) n, (x k - x j)⁻¹ =
      (-1 : K) ^ (n - l) * ∏ j ∈ Finset.Icc (l + 1) n, (x j - x k)⁻¹ := by
    have hterm : ∀ j ∈ Finset.Icc (l + 1) n, (x k - x j)⁻¹ = (-1 : K) * (x j - x k)⁻¹ := fun j _ ↦
      by rw [show x k - x j = -(x j - x k) by ring, inv_neg, neg_one_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      show n + 1 - (l + 1) = n - l by omega]
  rw [hneg]; ring

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Sign-exact nonnegativity of the partial sums of `x k ^ d * nodalWeight (Finset.Icc 1 n) x k`
over `Finset.Icc 1 l` for strictly increasing nonnegative nodes. -/
theorem neg_one_pow_mul_sum_pow_mul_nodalWeight_nonneg {n l d : ℕ} {x : ℕ → K}
    (hl : l ≤ n) (hx : StrictMonoOn x (Set.Icc 1 n))
    (hx0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ x k) :
    0 ≤ (-1 : K) ^ (n - l) *
      ∑ k ∈ Finset.Icc 1 l, x k ^ d * nodalWeight (Finset.Icc 1 n) x k := by
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · simp
  · let T : Finset K := (Finset.Icc (l + 1) n).image x
    have hx_inj : Set.InjOn x (Finset.Icc 1 n) := by simpa [Finset.coe_Icc] using hx.injOn
    have hx_tail := injOn_Icc_mono hx_inj (by omega : 1 ≤ l + 1) le_rfl
    have hprod_T : ∀ k ∈ Finset.Icc 1 l,
        ∏ j ∈ Finset.Icc (l + 1) n, (x j - x k)⁻¹ = ∏ c ∈ T, (c - x k)⁻¹ := fun k _ ↦ by
      rw [Finset.prod_image (fun i hi j hj hij ↦ hx_tail hi hj hij)]
    have hsum_eq :
        (-1 : K) ^ (n - l) *
          ∑ k ∈ Finset.Icc 1 l, x k ^ d * nodalWeight (Finset.Icc 1 n) x k =
        dividedDiff (Finset.Icc 1 l) x (fun t ↦ t ^ d * ∏ c ∈ T, (c - t)⁻¹) := by
      rw [Finset.mul_sum, dividedDiff_def]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [nodalWeight_Icc_split hl hk, hprod_T k hk]
      have hsq : (-1 : K) ^ (n - l) * (-1 : K) ^ (n - l) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      calc (-1 : K) ^ (n - l) *
            (x k ^ d * ((-1 : K) ^ (n - l) * nodalWeight (Finset.Icc 1 l) x k *
              ∏ c ∈ T, (c - x k)⁻¹))
          = ((-1 : K) ^ (n - l) * (-1 : K) ^ (n - l)) *
              (x k ^ d * (∏ c ∈ T, (c - x k)⁻¹) * nodalWeight (Finset.Icc 1 l) x k) := by ring
        _ = x k ^ d * (∏ c ∈ T, (c - x k)⁻¹) * nodalWeight (Finset.Icc 1 l) x k := by
            rw [hsq, one_mul]
    rw [hsum_eq]
    refine dividedDiff_pow_mul_prod_inv_sub_nonneg hlpos (injOn_Icc_mono hx_inj le_rfl hl)
      (fun k hk ↦ hx0 k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans hl⟩))
      d T fun k hk c hc ↦ ?_
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
    have hk' := Finset.mem_Icc.mp hk
    have hj' := Finset.mem_Icc.mp hj
    exact hx (Set.mem_Icc.mpr ⟨hk'.1, hk'.2.trans hl⟩)
      (Set.mem_Icc.mpr ⟨by omega, hj'.2⟩) (by omega)

/-- Partial-sum nodal-weight bound for strictly increasing nonnegative nodes: for `1 ≤ l ≤ n` and
any `d : ℕ`,
`|∑ k ∈ Finset.Icc 1 l, x k ^ d * nodalWeight (Finset.Icc 1 n) x k| ≤`
`x l ^ d * |nodalWeight (Finset.Icc 1 n) x l|`. -/
theorem abs_sum_pow_mul_nodalWeight_le {n l d : ℕ} {x : ℕ → K}
    (hl1 : 1 ≤ l) (hln : l ≤ n) (hx : StrictMonoOn x (Set.Icc 1 n))
    (hx0 : ∀ k ∈ Finset.Icc 1 n, 0 ≤ x k) :
    |∑ k ∈ Finset.Icc 1 l, x k ^ d * nodalWeight (Finset.Icc 1 n) x k| ≤
      x l ^ d * |nodalWeight (Finset.Icc 1 n) x l| := by
  let S : ℕ → K := fun m ↦ ∑ k ∈ Finset.Icc 1 m, x k ^ d * nodalWeight (Finset.Icc 1 n) x k
  have hlo : 0 ≤ (-1 : K) ^ (n - l) * S l :=
    neg_one_pow_mul_sum_pow_mul_nodalWeight_nonneg hln hx hx0
  have hprev : 0 ≤ (-1 : K) ^ (n - (l - 1)) * S (l - 1) :=
    neg_one_pow_mul_sum_pow_mul_nodalWeight_nonneg (by omega) hx hx0
  rw [show n - (l - 1) = (n - l) + 1 by omega, pow_succ, mul_neg_one, neg_mul] at hprev
  have hS_split : S l = S (l - 1) + x l ^ d * nodalWeight (Finset.Icc 1 n) x l := by
    dsimp only [S]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hl1, le_rfl⟩), erase_right_Icc hl1,
      add_comm]
  have hhi : (-1 : K) ^ (n - l) * S l ≤
      (-1 : K) ^ (n - l) * (x l ^ d * nodalWeight (Finset.Icc 1 n) x l) := by
    rw [hS_split, mul_add]; linarith
  have habs_sign : ∀ a : K, |(-1 : K) ^ (n - l) * a| = |a| := fun a ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hxl : 0 ≤ x l ^ d := pow_nonneg (hx0 l (Finset.mem_Icc.mpr ⟨hl1, hln⟩)) d
  calc |S l| = |(-1 : K) ^ (n - l) * S l| := (habs_sign (S l)).symm
    _ = (-1 : K) ^ (n - l) * S l := abs_of_nonneg hlo
    _ ≤ (-1 : K) ^ (n - l) * (x l ^ d * nodalWeight (Finset.Icc 1 n) x l) := hhi
    _ = |(-1 : K) ^ (n - l) * (x l ^ d * nodalWeight (Finset.Icc 1 n) x l)| :=
        (abs_of_nonneg (hlo.trans hhi)).symm
    _ = |x l ^ d * nodalWeight (Finset.Icc 1 n) x l| := habs_sign _
    _ = x l ^ d * |nodalWeight (Finset.Icc 1 n) x l| := by rw [abs_mul, abs_of_nonneg hxl]

/-- Reciprocal-node dual of `abs_sum_pow_mul_nodalWeight_le`: for strictly increasing positive
nodes on `Finset.Icc 1 n`, `1 ≤ l ≤ n`, and any `d : ℕ`,
`|∑ k ∈ Finset.Icc l n, nodalWeight (Finset.Icc 1 n) x k / x k ^ (d + 1)| ≤`
`|nodalWeight (Finset.Icc 1 n) x l / x l ^ (d + 1)|`. -/
theorem abs_sum_nodalWeight_div_pow_le {n l d : ℕ} {x : ℕ → K}
    (hl1 : 1 ≤ l) (hln : l ≤ n) (hx : StrictMonoOn x (Set.Icc 1 n))
    (hx0 : ∀ k ∈ Finset.Icc 1 n, 0 < x k) :
    |∑ k ∈ Finset.Icc l n, nodalWeight (Finset.Icc 1 n) x k / x k ^ (d + 1)| ≤
      |nodalWeight (Finset.Icc 1 n) x l / x l ^ (d + 1)| := by
  let z : ℕ → K := fun r ↦ (x (n + 1 - r))⁻¹
  have hz_mono : StrictMonoOn z (Set.Icc 1 n) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    have hr₁' := Set.mem_Icc.mp hr₁; have hr₂' := Set.mem_Icc.mp hr₂
    have hk₁ : n + 1 - r₁ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hk₂ : n + 1 - r₂ ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact inv_strictAnti₀ (hx0 _ hk₂)
      (hx (Finset.mem_Icc.mp hk₂) (Finset.mem_Icc.mp hk₁) (by omega))
  have hz_nonneg : ∀ r ∈ Finset.Icc 1 n, 0 ≤ z r := fun r hr ↦ by
    have hr' := Finset.mem_Icc.mp hr
    exact (inv_pos.mpr (hx0 _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).le
  let P : K := ∏ i ∈ Finset.Icc 1 n, x i
  have hP_pos : 0 < P := Finset.prod_pos fun i hi ↦ hx0 i hi
  let C : K := (-1 : K) ^ (n - 1) * P
  have hC_abs : |C| = P := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hP_pos]
  have hterm : ∀ r ∈ Finset.Icc 1 n,
      z r ^ (n - 1 + d) * nodalWeight (Finset.Icc 1 n) z r =
        C * (nodalWeight (Finset.Icc 1 n) x (n + 1 - r) / x (n + 1 - r) ^ (d + 1)) := by
    intro r hr
    have hr' := Finset.mem_Icc.mp hr
    set k := n + 1 - r with hk_def
    have hk : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hxk_ne : x k ≠ 0 := (hx0 k hk).ne'
    have hweight : nodalWeight (Finset.Icc 1 n) z r =
        ∏ i ∈ (Finset.Icc 1 n).erase k, ((-1 : K) * (x k * x i) * (x k - x i)⁻¹) := by
      rw [nodalWeight_def]
      refine Finset.prod_nbij (fun j ↦ n + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_erase, Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h
        dsimp only at h; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro i hi
        refine ⟨n + 1 - i, ?_, by
          dsimp only; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hi; omega⟩
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc] at hi ⊢; omega
      · intro j hj
        have hj' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)
        have hxi_ne : x (n + 1 - j) ≠ 0 :=
          (hx0 _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).ne'
        have hdiff : z r - z j = -(x k - x (n + 1 - j)) / (x k * x (n + 1 - j)) := by
          dsimp only [z]; rw [← hk_def]; field_simp; ring
        rw [hdiff, inv_div, div_neg, div_eq_mul_inv]; ring
    have hprod_erase : ∏ i ∈ (Finset.Icc 1 n).erase k, x i = P / x k := by
      rw [eq_div_iff hxk_ne, mul_comm]
      exact Finset.mul_prod_erase (Finset.Icc 1 n) x hk
    have hcard_erase : ((Finset.Icc 1 n).erase k).card = n - 1 := by
      rw [Finset.card_erase_of_mem hk, Nat.card_Icc]; omega
    have hweight' : nodalWeight (Finset.Icc 1 n) z r =
        C * (x k ^ (n - 1) / x k) * nodalWeight (Finset.Icc 1 n) x k := by
      rw [hweight, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.prod_const, hcard_erase, hprod_erase, ← nodalWeight_def]
      dsimp only [C]; ring
    rw [hweight']
    have hzr : z r ^ (n - 1 + d) = (x k ^ (n - 1))⁻¹ * (x k ^ d)⁻¹ := by
      dsimp only [z]; rw [← hk_def, pow_add, inv_pow, inv_pow]
    rw [hzr, pow_succ]; field_simp
  have hsum :
      ∑ r ∈ Finset.Icc 1 (n + 1 - l), z r ^ (n - 1 + d) * nodalWeight (Finset.Icc 1 n) z r =
        C * ∑ k ∈ Finset.Icc l n, nodalWeight (Finset.Icc 1 n) x k / x k ^ (d + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun r ↦ n + 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h
      dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Icc] at hr₁ hr₂; omega
    · intro k hk
      refine ⟨n + 1 - k, ?_, by
        dsimp only; simp only [Finset.mem_coe, Finset.mem_Icc] at hk; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega
    · intro r hr
      have hr' := Finset.mem_Icc.mp hr
      exact hterm r (Finset.mem_Icc.mpr ⟨hr'.1, by omega⟩)
  have hbound := abs_sum_pow_mul_nodalWeight_le (n := n) (l := n + 1 - l) (d := n - 1 + d)
    (by omega) (by omega) hz_mono hz_nonneg
  have hzl_nonneg : 0 ≤ z (n + 1 - l) ^ (n - 1 + d) :=
    pow_nonneg (hz_nonneg _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) _
  have hrhs_eq :
      z (n + 1 - l) ^ (n - 1 + d) * |nodalWeight (Finset.Icc 1 n) z (n + 1 - l)| =
        |C * (nodalWeight (Finset.Icc 1 n) x l / x l ^ (d + 1))| := by
    rw [← abs_of_nonneg hzl_nonneg, ← abs_mul,
      hterm (n + 1 - l) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      show n + 1 - (n + 1 - l) = l by omega]
  rw [hsum, hrhs_eq, abs_mul C, abs_mul C, hC_abs] at hbound
  exact le_of_mul_le_mul_left hbound hP_pos

end NodalWeightBounds

section LagrangeVieta

private lemma prod_X_sub_C_eq_sum_powerset {ι K : Type*} [Field K] (t : Finset ι) (x : ι → K) :
    ∏ i ∈ t, (Polynomial.X - Polynomial.C (x i)) =
      ∑ I ∈ t.powerset,
        Polynomial.C ((-1 : K) ^ I.card * ∏ i ∈ I, x i) * Polynomial.X ^ (t.card - I.card) := by
  classical
  have hsub : ∀ i ∈ t, Polynomial.X - Polynomial.C (x i) =
      Polynomial.C (-x i) + Polynomial.X := fun i _ ↦ by
    rw [map_neg, sub_eq_neg_add]
  rw [Finset.prod_congr rfl hsub, Finset.prod_add]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [← map_prod, Finset.prod_neg, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hI)]

variable {ι K : Type*} [Field K] [DecidableEq ι]

private lemma basis_eq_C_nodalWeight_mul_prod (s : Finset ι) (x : ι → K) (k : ι) :
    Lagrange.basis s x k =
      Polynomial.C (nodalWeight s x k) * ∏ i ∈ s.erase k, (Polynomial.X - Polynomial.C (x i)) := by
  rw [Lagrange.basis, nodalWeight_def, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ rfl

/-- Partition-of-unity evaluation identity for nodal Lagrange weights: for nonempty `s`, injective
nodes `x` on `s`, and any `y : K`,
`∑ k ∈ s, nodalWeight s x k * ∏ i ∈ s.erase k, (y - x i) = 1`. -/
theorem sum_nodalWeight_mul_prod_sub_eq_one {s : Finset ι} {x : ι → K}
    (hs : s.Nonempty) (hx : Set.InjOn x s) (y : K) :
    ∑ k ∈ s, nodalWeight s x k * ∏ i ∈ s.erase k, (y - x i) = 1 := by
  have hsum := congr_arg (Polynomial.eval y) (Lagrange.sum_basis hx hs)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_one] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [basis_eq_C_nodalWeight_mul_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- Module-valued Lagrange/Vieta decomposition identity: for any `K`-module `W`, nonempty finite
set `s`, injective nodes `x` on `s`, and sequence `g : ℕ → W`,
`∑ k ∈ s, nodalWeight s x k • (∑ I ∈ (s.erase k).powerset, ((-1) ^ I.card * ∏ i ∈ I, x i) •`
`g (s.card - 1 - I.card)) = g 0`. -/
theorem sum_nodalWeight_smul_powerset_eq {W : Type*} [AddCommGroup W] [Module K W]
    {s : Finset ι} {x : ι → K} (hs : s.Nonempty) (hx : Set.InjOn x s) (g : ℕ → W) :
    ∑ k ∈ s, nodalWeight s x k •
      (∑ I ∈ (s.erase k).powerset,
        ((-1 : K) ^ I.card * ∏ i ∈ I, x i) • g (s.card - 1 - I.card)) = g 0 := by
  have hcoeff : ∀ m : ℕ,
      ∑ k ∈ s, nodalWeight s x k *
        ∑ I ∈ (s.erase k).powerset,
          (if s.card - 1 - I.card = m then (-1 : K) ^ I.card * ∏ i ∈ I, x i else 0) =
      if m = 0 then 1 else 0 := fun m ↦ by
    have hsum := congr_arg (fun P : Polynomial K ↦ P.coeff m) (Lagrange.sum_basis hx hs)
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_one] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [basis_eq_C_nodalWeight_mul_prod, prod_X_sub_C_eq_sum_powerset,
      Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.card_erase_of_mem hk]
    congr 1
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> grind
  have hcard_pos : 0 < s.card := hs.card_pos
  have hstep1 : ∀ k ∈ s,
      nodalWeight s x k •
        (∑ I ∈ (s.erase k).powerset,
          ((-1 : K) ^ I.card * ∏ i ∈ I, x i) • g (s.card - 1 - I.card)) =
      ∑ m ∈ Finset.range s.card,
        (nodalWeight s x k *
          ∑ I ∈ (s.erase k).powerset,
            (if s.card - 1 - I.card = m then (-1 : K) ^ I.card * ∏ i ∈ I, x i else 0)) • g m := by
    intro k _
    rw [Finset.smul_sum]
    have hg_expand : ∀ I ∈ (s.erase k).powerset,
        nodalWeight s x k • (((-1 : K) ^ I.card * ∏ i ∈ I, x i) • g (s.card - 1 - I.card)) =
        ∑ m ∈ Finset.range s.card,
          (nodalWeight s x k *
            (if s.card - 1 - I.card = m then (-1 : K) ^ I.card * ∏ i ∈ I, x i else 0)) • g m := by
      intro I _
      rw [Finset.sum_eq_single (s.card - 1 - I.card)]
      · simp [smul_smul]
      · intro m _ hm; simp [hm.symm]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [Finset.sum_congr rfl hg_expand, Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
  have hrewrite :
      ∑ m ∈ Finset.range s.card,
        ∑ k ∈ s, (nodalWeight s x k *
          ∑ I ∈ (s.erase k).powerset,
            (if s.card - 1 - I.card = m then (-1 : K) ^ I.card * ∏ i ∈ I, x i else 0)) • g m =
      ∑ m ∈ Finset.range s.card, (if m = 0 then (1 : K) else 0) • g m :=
    Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_smul, hcoeff m]
  rw [hrewrite, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; simp [hm]
  · intro hmem; exact absurd (Finset.mem_range.mpr hcard_pos) hmem

end LagrangeVieta

section Witnesses

/-- Non-vacuity witness on `ℚ`: at `d = n - 1` (`n = 2`, `d = 1`), the divided difference of
`t ↦ t ^ d` equals `1 ≠ 0` (showing the threshold `d + 1 < n` in `dividedDiff_pow_eq_zero` is
sharp). -/
theorem exists_dividedDiff_pow_ne_zero_rat :
    ∃ (x : ℕ → ℚ), Set.InjOn x (Finset.Icc 1 2) ∧
      dividedDiff (Finset.Icc 1 2) x (fun t ↦ t ^ 1) ≠ 0 := by
  refine ⟨fun k ↦ (k : ℚ), fun a _ b _ h ↦ Nat.cast_injective h, ?_⟩
  rw [dividedDiff_pow_eq_one (fun a _ b _ h ↦ Nat.cast_injective h)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (by norm_num)]
  exact one_ne_zero

/-- Active non-vacuity witness on `ℚ` realizing the hypotheses of `abs_sum_pow_mul_nodalWeight_le`
and `abs_sum_nodalWeight_div_pow_le` for `n = 3`, `l = 2`, `d = 1`. -/
theorem exists_strictMono_pos_nodalWeight_rat :
    ∃ (x : ℕ → ℚ), StrictMonoOn x (Set.Icc 1 3) ∧
      (∀ k ∈ Finset.Icc 1 3, 0 < x k) ∧
      |∑ k ∈ Finset.Icc 1 2, x k ^ 1 * nodalWeight (Finset.Icc 1 3) x k| ≤
        x 2 ^ 1 * |nodalWeight (Finset.Icc 1 3) x 2| ∧
      |∑ k ∈ Finset.Icc 2 3, nodalWeight (Finset.Icc 1 3) x k / x k ^ 2| ≤
        |nodalWeight (Finset.Icc 1 3) x 2 / x 2 ^ 2| := by
  let x : ℕ → ℚ := fun k ↦ (k : ℚ)
  have hx : StrictMonoOn x (Set.Icc 1 3) := fun a _ b _ h ↦ by
    dsimp only [x]; exact_mod_cast h
  have hx0 : ∀ k ∈ Finset.Icc 1 3, 0 < x k := fun k hk ↦ by
    have hk' := (Finset.mem_Icc.mp hk).1
    dsimp only [x]; exact_mod_cast (by omega : 0 < k)
  exact ⟨x, hx, hx0,
    abs_sum_pow_mul_nodalWeight_le (by omega) (by omega) hx (fun k hk ↦ (hx0 k hk).le),
    abs_sum_nodalWeight_div_pow_le (by omega) (by omega) hx hx0⟩

/-- Sharpness witness on `ℚ` showing that the nonnegativity hypothesis in
`abs_sum_pow_mul_nodalWeight_le` cannot be dropped: for `x 1 = -2` and `x 2 = 1`, `x` is strictly
increasing on `Set.Icc 1 2`, yet at `l = 2`, `d = 1`,
`|∑ k ∈ Finset.Icc 1 2, x k * nodalWeight (Finset.Icc 1 2) x k| = 1 > 1 / 3 =`
`x 2 * |nodalWeight (Finset.Icc 1 2) x 2|`. -/
theorem exists_abs_sum_pow_mul_nodalWeight_gt_rat :
    ∃ (x : ℕ → ℚ), StrictMonoOn x (Set.Icc 1 2) ∧
      x 2 ^ 1 * |nodalWeight (Finset.Icc 1 2) x 2| <
        |∑ k ∈ Finset.Icc 1 2, x k ^ 1 * nodalWeight (Finset.Icc 1 2) x k| := by
  let x : ℕ → ℚ := fun k ↦ 3 * (k : ℚ) - 5
  refine ⟨x, ?_, ?_⟩
  · intro a _ b _ h
    have hq : (a : ℚ) < (b : ℚ) := by exact_mod_cast h
    dsimp only [x]; linarith
  · have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    have hsum : ∑ k ∈ Finset.Icc 1 2, x k ^ 1 * nodalWeight (Finset.Icc 1 2) x k = 1 := by
      have hx_inj : Set.InjOn x (Finset.Icc 1 2) := fun a _ b _ h ↦ by
        dsimp only [x] at h
        exact Nat.cast_injective (by linarith : (a : ℚ) = (b : ℚ))
      exact dividedDiff_pow_eq_one hx_inj ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (by norm_num)
    have hweight : nodalWeight (Finset.Icc 1 2) x 2 = 1 / 3 := by
      rw [nodalWeight_def, hIcc]
      have herase : ({1, 2} : Finset ℕ).erase 2 = {1} := by decide
      rw [herase, Finset.prod_singleton]
      dsimp only [x]; norm_num
    rw [hsum, hweight]
    dsimp only [x]; norm_num

end Witnesses

end FiniteDifference
