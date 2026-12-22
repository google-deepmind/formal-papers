module

public import PaperLib.Probability.SingularSPDE.RoughVariation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid

/-!
# Truncated Tensor Algebra, Rough-Path Completeness, and Signature Shuffles

Under standard Lean axioms, algebraic and analytic infrastructure for `TruncatedTensor`,
`PRoughPath`, and
`smoothSignatureLevel`:

- Associativity, bilinearity, unital inverse `tensorInv`, levelwise norm bounds, and finite
  partition products `tensorRangeProd` (with splitting, one-node coarsening, and telescoping
  identities) on `TruncatedTensor d N`.
- Completeness of `PRoughPath d hp a b` and `GeometricPRoughPath d hp a b` in the inhomogeneous
  $p$-variation metric.
- Combinatorial word shuffles `shuffleWords`, `monomialWords`, and `polySigWords` together with
  the shuffle product identity for `smoothSignatureLevel` and representation of polynomial
  iterated integrals `polySigIntegral` as finite linear combinations of smooth signatures.

## Main declarations

- `ProbabilityTheory.tensorMul_assoc`, `ProbabilityTheory.tensorInv`,
  `ProbabilityTheory.tensorMul_tensorInv`, `ProbabilityTheory.tensorRangeProd`,
  `ProbabilityTheory.tensorRangeProd_sub_erase`, `ProbabilityTheory.tensorRangeProd_sub_eq_sum`.
- `ProbabilityTheory.instCompleteSpacePRoughPath`,
  `ProbabilityTheory.instCompleteSpaceGeometricPRoughPath`.
- `ProbabilityTheory.shuffleWords`, `ProbabilityTheory.monomialWords`,
  `ProbabilityTheory.polySigWords`, `ProbabilityTheory.polySigIntegral`,
  `ProbabilityTheory.smoothSignatureLevel_mul_eq_shuffleWords`,
  `ProbabilityTheory.prod_sub_eq_monomialWords`,
  `ProbabilityTheory.polySigIntegral_eq_polySigWords`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Truncated tensor algebra: associativity, bilinearity, inverse, and partition products -/

section TruncatedTensorOps
variable {d N : ℕ}

/-- Associativity of truncated tensor multiplication on $T^{(N)}(\mathbb{R}^d)$. -/
theorem tensorMul_assoc (u v w : TruncatedTensor d N) :
    tensorMul (tensorMul u v) w = tensorMul u (tensorMul v w) := by
  funext k ξ
  rw [tensorMul_apply, tensorMul_apply]
  simp_rw [tensorMul_apply, Finset.sum_mul, Finset.mul_sum]
  let fL : (Σ j : Fin (k.val + 1), Fin (j.val + 1)) → ℝ := fun q ↦
    (u ⟨q.2.val, by omega⟩ (fun (i : Fin q.2.val) ↦ ξ ⟨i.val, by omega⟩) *
      v ⟨q.1.val - q.2.val, by omega⟩ (fun (i : Fin (q.1.val - q.2.val)) ↦ ξ ⟨q.2.val +
          i.val, by omega⟩)) *
    w ⟨k.val - q.1.val, by omega⟩ (fun (i : Fin (k.val - q.1.val)) ↦ ξ ⟨q.1.val + i.val, by omega⟩)
  let fR : (Σ i : Fin (k.val + 1), Fin (k.val - i.val + 1)) → ℝ := fun p ↦
    u ⟨p.1.val, by omega⟩ (fun (i : Fin p.1.val) ↦ ξ ⟨i.val, by omega⟩) *
    (v ⟨p.2.val, by omega⟩ (fun (i : Fin p.2.val) ↦ ξ ⟨p.1.val + i.val, by omega⟩) *
      w ⟨k.val - p.1.val - p.2.val, by omega⟩
        (fun (i : Fin (k.val - p.1.val - p.2.val)) ↦ ξ ⟨p.1.val + (p.2.val + i.val), by omega⟩))
  let e : (Σ i : Fin (k.val + 1), Fin (k.val - i.val + 1)) ≃
      (Σ j : Fin (k.val + 1), Fin (j.val + 1)) :=
    { toFun := fun p ↦ ⟨⟨p.1.val + p.2.val, by omega⟩, ⟨p.1.val, by dsimp; omega⟩⟩
      invFun := fun q ↦ ⟨⟨q.2.val, by omega⟩, ⟨q.1.val - q.2.val, by dsimp; omega⟩⟩
      left_inv := fun ⟨⟨i, hi⟩, ⟨r, hr⟩⟩ ↦ by
        refine Sigma.ext (Fin.ext rfl) (heq_of_eq (Fin.ext ?_))
        change i + r - i = r; omega
      right_inv := fun ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ↦ by
        dsimp only at hi
        refine Sigma.ext (Fin.ext (by change i + (j - i) = j; omega)) ?_
        have h : i + (j - i) = j := by omega
        apply (Fin.heq_ext_iff (by simp [h])).mpr
        rfl }
  trans ∑ q, fL q
  · exact (Fintype.sum_sigma fL).symm
  trans ∑ p, fR p
  · refine (Fintype.sum_equiv e.symm fL fR fun ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ↦ ?_)
    dsimp only at hi
    dsimp only [e, fL, fR, Equiv.coe_fn_symm_mk]
    have h1 : k.val - i - (j - i) = k.val - j := by omega
    have hcast : ∀ {a b : ℕ} (hab : a = b) (ha : a < N + 1) (hb : b < N + 1)
        (g₁ : Fin a → Fin d) (g₂ : Fin b → Fin d),
        (∀ r : Fin a, g₁ r = g₂ ⟨r.val, hab ▸ r.isLt⟩) →
        w ⟨a, ha⟩ g₁ = w ⟨b, hb⟩ g₂ := by
      rintro a _ rfl _ _ g₁ g₂ h; congr 1; exact funext h
    rw [mul_assoc]
    congr 1; congr 1
    exact (hcast h1 _ _ _ _ fun r ↦ congrArg ξ (Fin.ext (by
      have hr := r.isLt; simp only [h1] at hr; dsimp only; omega))).symm
  · exact Fintype.sum_sigma fR

/-- Level-0 entry of `tensorMul`. -/
theorem tensorMul_zero_apply (u v : TruncatedTensor d N)
    (w : Fin (0 : Fin (N + 1)).val → Fin d) :
    tensorMul u v 0 w = u 0 w * v 0 w := by
  rw [tensorMul_apply, Finset.sum_eq_single (0 : Fin ((0 : Fin (N + 1)).val + 1))]
  · congr 1
    congr 1; funext i; exact False.elim (by have := i.isLt; simp at this)
  · intro j _ hj
    exact absurd (Fin.ext (by have := j.isLt; simp only [Fin.val_zero] at this ⊢; omega)) hj
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Left additivity of `tensorMul`. -/
theorem tensorMul_add_left (u₁ u₂ v : TruncatedTensor d N) :
    tensorMul (u₁ + u₂) v = tensorMul u₁ v + tensorMul u₂ v := by
  funext k w
  simp only [Pi.add_apply, tensorMul_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `tensorMul`. -/
theorem tensorMul_add_right (u v₁ v₂ : TruncatedTensor d N) :
    tensorMul u (v₁ + v₂) = tensorMul u v₁ + tensorMul u v₂ := by
  funext k w
  simp only [Pi.add_apply, tensorMul_apply, mul_add, Finset.sum_add_distrib]

/-- Left negation of `tensorMul`. -/
theorem tensorMul_neg_left (u v : TruncatedTensor d N) :
    tensorMul (-u) v = -tensorMul u v := by
  funext k w
  simp only [Pi.neg_apply, tensorMul_apply, neg_mul, Finset.sum_neg_distrib]

/-- Right negation of `tensorMul`. -/
theorem tensorMul_neg_right (u v : TruncatedTensor d N) :
    tensorMul u (-v) = -tensorMul u v := by
  funext k w
  simp only [Pi.neg_apply, tensorMul_apply, mul_neg, Finset.sum_neg_distrib]

/-- Left subtraction of `tensorMul`. -/
theorem tensorMul_sub_left (u₁ u₂ v : TruncatedTensor d N) :
    tensorMul (u₁ - u₂) v = tensorMul u₁ v - tensorMul u₂ v := by
  rw [sub_eq_add_neg, tensorMul_add_left, tensorMul_neg_left, ← sub_eq_add_neg]

/-- Right subtraction of `tensorMul`. -/
theorem tensorMul_sub_right (u v₁ v₂ : TruncatedTensor d N) :
    tensorMul u (v₁ - v₂) = tensorMul u v₁ - tensorMul u v₂ := by
  rw [sub_eq_add_neg, tensorMul_add_right, tensorMul_neg_right, ← sub_eq_add_neg]

/-- Left zero of `tensorMul`. -/
@[simp]
theorem zero_tensorMul (v : TruncatedTensor d N) : tensorMul (0 : TruncatedTensor d N) v = 0 := by
  funext k w; simp [tensorMul_apply]

/-- Right zero of `tensorMul`. -/
@[simp]
theorem tensorMul_zero (u : TruncatedTensor d N) : tensorMul u (0 : TruncatedTensor d N) = 0 := by
  funext k w; simp [tensorMul_apply]

/-- Levelwise supremum-norm bound for `tensorMul`. -/
theorem norm_tensorMul_apply_le (u v : TruncatedTensor d N) (k : Fin (N + 1)) :
    ‖tensorMul u v k‖ ≤
      ∑ j : Fin (k.val + 1), ‖u ⟨j.val, by omega⟩‖ * ‖v ⟨k.val - j.val, by omega⟩‖ := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)).mpr fun w ↦ ?_
  rw [tensorMul_apply, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (norm_le_pi_norm (u ⟨j.val, by omega⟩) _)
    (norm_le_pi_norm (v ⟨k.val - j.val, by omega⟩) _) (abs_nonneg _) (norm_nonneg _)

/-- Levelwise bound for `tensorMul` when the left factor vanishes at level 0. -/
theorem norm_tensorMul_apply_le_of_left_zero {u v : TruncatedTensor d N}
    (hu0 : u 0 = 0) (k : Fin (N + 1)) :
    ‖tensorMul u v k‖ ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k.val + 1) ↦ 1 ≤ j.val),
        ‖u ⟨j.val, by omega⟩‖ * ‖v ⟨k.val - j.val, by omega⟩‖ := by
  refine (norm_tensorMul_apply_le u v k).trans_eq ?_
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  have hj0 : j.val = 0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj; omega
  have hfin : (⟨j.val, by omega⟩ : Fin (N + 1)) = 0 := Fin.ext hj0
  rw [hfin, hu0, norm_zero, zero_mul]

/-- Recursive multiplicative inverse on unital tensors in $T^{(N)}(\mathbb{R}^d)$. -/
def tensorInvAux (u : TruncatedTensor d N) :
    (k : ℕ) → (hk : k < N + 1) → (Fin k → Fin d) → ℝ
  | 0, _, _ => 1
  | k + 1, hk, w =>
    -∑ j : Fin (k + 1),
      u ⟨j.val + 1, by omega⟩ (fun (i : Fin (j.val + 1)) ↦ w ⟨i.val, by omega⟩) *
        tensorInvAux u (k - j.val) (by omega)
          (fun (i : Fin (k - j.val)) ↦ w ⟨j.val + 1 + i.val, by omega⟩)
termination_by k => k
decreasing_by omega

/-- Multiplicative inverse $u^{-1} \in T^{(N)}(\mathbb{R}^d)$ for unital tensors ($u^{(0)} = 1$). -/
def tensorInv (u : TruncatedTensor d N) : TruncatedTensor d N :=
  fun k w ↦ tensorInvAux u k.val k.isLt w

lemma tensorInv_def (u : TruncatedTensor d N) :
    tensorInv u = fun k w ↦ tensorInvAux u k.val k.isLt w := rfl

@[simp]
theorem tensorInv_zero (u : TruncatedTensor d N) (w : Fin (0 : Fin (N + 1)).val → Fin d) :
    tensorInv u 0 w = 1 := by
  have h : ∀ w' : Fin 0 → Fin d, tensorInvAux u 0 (Nat.zero_lt_succ N) w' = 1 := fun w' ↦ by
    rw [tensorInvAux]
  exact h w

/-- Right-inverse identity $u \otimes u^{-1} = \mathbf{1}$ for unital tensors in $T^{(N)}$. -/
theorem tensorMul_tensorInv {u : TruncatedTensor d N} (hu : ∀ w, u 0 w = 1) :
    tensorMul u (tensorInv u) = tensorOne d N := by
  funext ⟨k, hk⟩ w
  dsimp only at w
  cases k with
  | zero =>
    rw [tensorMul_apply, Finset.sum_eq_single (0 : Fin ((⟨0, hk⟩ : Fin (N + 1)).val + 1))]
    · simp only [tensorOne_apply, ↓reduceIte]
      refine (congrArg₂ (· * ·) ?_ ?_).trans (one_mul 1)
      · exact hu _
      · exact tensorInv_zero u _
    · intro j _ hj
      exact absurd (Fin.ext (by have := j.isLt; dsimp at this; simp only [Fin.val_zero]; omega)) hj
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  | succ k =>
    rw [tensorMul_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, zero_add, Fin.val_succ, tensorOne_apply,
      Nat.succ_ne_zero, ↓reduceIte]
    have hu0 : u ⟨0, by omega⟩ (fun i : Fin 0 ↦ w ⟨i.val, by omega⟩) = 1 := hu _
    rw [hu0, one_mul]
    have hinv : tensorInv u ⟨k + 1, hk⟩ w =
        -∑ x : Fin (k + 1),
          u ⟨x.val + 1, by omega⟩ (fun (i : Fin (x.val + 1)) ↦ w ⟨i.val, by omega⟩) *
            tensorInv u ⟨k - x.val, by omega⟩
              (fun (i : Fin (k - x.val)) ↦ w ⟨x.val + 1 + i.val, by omega⟩) := by
      simp only [tensorInv, tensorInvAux]
    have hcast : ∀ {a b : ℕ} (hab : a = b) (ha : a < N + 1) (hb : b < N + 1)
        (f : Fin a → Fin d) (g : Fin b → Fin d),
        (∀ i : Fin a, f i = g ⟨i.val, hab ▸ i.isLt⟩) →
        tensorInv u ⟨a, ha⟩ f = tensorInv u ⟨b, hb⟩ g := by
      rintro a _ rfl _ _ f g h
      congr 1; exact funext h
    have hsum : ∑ x : Fin (k + 1),
        u ⟨x.val + 1, by omega⟩ (fun (i : Fin (x.val + 1)) ↦ w ⟨i.val, by omega⟩) *
          tensorInv u ⟨k + 1 - (x.val + 1), by omega⟩
            (fun (i : Fin (k + 1 - (x.val + 1))) ↦ w ⟨x.val + 1 + i.val, by omega⟩) =
        ∑ x : Fin (k + 1),
          u ⟨x.val + 1, by omega⟩ (fun (i : Fin (x.val + 1)) ↦ w ⟨i.val, by omega⟩) *
            tensorInv u ⟨k - x.val, by omega⟩
              (fun (i : Fin (k - x.val)) ↦ w ⟨x.val + 1 + i.val, by omega⟩) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      exact hcast (by omega) _ _ _ _ fun _ ↦ rfl
    rw [hsum, hinv, neg_add_cancel]

/-- Pointwise convergence of unital tensors implies pointwise convergence of `tensorInv`. -/
theorem tendsto_tensorInv {un : ℕ → TruncatedTensor d N} {u : TruncatedTensor d N}
    (hlim : ∀ k w, Tendsto (fun n ↦ un n k w) atTop (𝓝 (u k w))) :
    ∀ k w, Tendsto (fun n ↦ tensorInv (un n) k w) atTop (𝓝 (tensorInv u k w)) := by
  have haux : ∀ m (hm : m < N + 1) (w : Fin m → Fin d),
      Tendsto (fun n ↦ tensorInvAux (un n) m hm w) atTop (𝓝 (tensorInvAux u m hm w)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm w
      cases m with
      | zero =>
        simp only [tensorInvAux]
        exact tendsto_const_nhds
      | succ k =>
        simp only [tensorInvAux]
        refine (tendsto_finsetSum _ fun j _ ↦ ?_).neg
        exact (hlim ⟨j.val + 1, by omega⟩ _).mul (ih (k - j.val) (by omega) (by omega) _)
  intro k w
  exact haux k.val k.isLt w

/-- Ordered tensor product $\bigotimes_{i=0}^{m-1} A(y_i, y_{i+1})$ along a node sequence $y$. -/
def tensorRangeProd (A : ℝ → ℝ → TruncatedTensor d N) (y : ℕ → ℝ) : ℕ → TruncatedTensor d N
  | 0 => tensorOne d N
  | m + 1 => tensorMul (tensorRangeProd A y m) (A (y m) (y (m + 1)))

@[simp]
theorem tensorRangeProd_zero (A : ℝ → ℝ → TruncatedTensor d N) (y : ℕ → ℝ) :
    tensorRangeProd A y 0 = tensorOne d N := rfl

@[simp]
theorem tensorRangeProd_one (A : ℝ → ℝ → TruncatedTensor d N) (y : ℕ → ℝ) :
    tensorRangeProd A y 1 = A (y 0) (y 1) := by
  simp [tensorRangeProd]

theorem tensorRangeProd_succ (A : ℝ → ℝ → TruncatedTensor d N) (y : ℕ → ℝ) (m : ℕ) :
    tensorRangeProd A y (m + 1) = tensorMul (tensorRangeProd A y m) (A (y m) (y (m + 1))) := rfl

/-- Level-0 entry of `tensorRangeProd` is identically 1 when $A^{(0)} \equiv 1$. -/
theorem tensorRangeProd_zero_level {A : ℝ → ℝ → TruncatedTensor d N}
    (hA0 : ∀ s t, A s t 0 = fun _ ↦ 1) (y : ℕ → ℝ) :
    ∀ m, tensorRangeProd A y m 0 = fun _ ↦ 1
  | 0 => funext fun _ ↦ rfl
  | m + 1 => funext fun w ↦ by
      rw [tensorRangeProd_succ, tensorMul_zero_apply, tensorRangeProd_zero_level hA0 y m,
        hA0 (y m) (y (m + 1)), one_mul]

/-- Congruence of `tensorRangeProd` under equality of nodes on `Iic m`. -/
theorem tensorRangeProd_congr {A : ℝ → ℝ → TruncatedTensor d N} {y₁ y₂ : ℕ → ℝ} :
    ∀ m, (∀ i ≤ m, y₁ i = y₂ i) → tensorRangeProd A y₁ m = tensorRangeProd A y₂ m
  | 0, _ => rfl
  | m + 1, h => by
      rw [tensorRangeProd_succ, tensorRangeProd_succ,
        tensorRangeProd_congr m (fun i hi ↦ h i (by omega)), h m (by omega), h (m + 1) le_rfl]

/-- Splitting identity for `tensorRangeProd` at index $a$. -/
theorem tensorRangeProd_add (A : ℝ → ℝ → TruncatedTensor d N) (y : ℕ → ℝ) (a : ℕ) :
    ∀ b, tensorRangeProd A y (a + b) =
      tensorMul (tensorRangeProd A y a) (tensorRangeProd A (fun i ↦ y (a + i)) b)
  | 0 => by simp [tensorRangeProd]
  | b + 1 => by
      rw [← Nat.add_assoc, tensorRangeProd_succ, tensorRangeProd_succ,
        tensorRangeProd_add A y a b, tensorMul_assoc]
      rfl

/-- For a Chen-multiplicative map $A$, `tensorRangeProd A y (m + 1) = A (y 0) (y (m + 1))`. -/
theorem tensorRangeProd_eq_of_chen {A : ℝ → ℝ → TruncatedTensor d N}
    (hchen : ∀ s u t, tensorMul (A s u) (A u t) = A s t) (y : ℕ → ℝ) :
    ∀ m, tensorRangeProd A y (m + 1) = A (y 0) (y (m + 1))
  | 0 => by simp
  | m + 1 => by
      rw [tensorRangeProd_succ, tensorRangeProd_eq_of_chen hchen y m, hchen]

/-- Skip-index map omitting index $k$: `i ↦ if i < k then i else i + 1`. -/
def skipIdx (k i : ℕ) : ℕ := if i < k then i else i + 1

theorem skipIdx_mono (k : ℕ) : Monotone (skipIdx k) := by
  intro i j hij; simp only [skipIdx]; split_ifs <;> omega

@[simp]
theorem skipIdx_zero (k : ℕ) (hk : 0 < k) : skipIdx k 0 = 0 := by
  simp [skipIdx, hk]

theorem skipIdx_of_lt {k i : ℕ} (h : i < k) : skipIdx k i = i := by
  simp [skipIdx, h]

theorem skipIdx_of_ge {k i : ℕ} (h : k ≤ i) : skipIdx k i = i + 1 := by
  simp [skipIdx, Nat.not_lt.mpr h]

theorem skipIdx_le_succ (k i : ℕ) : skipIdx k i ≤ i + 1 := by
  simp only [skipIdx]; split_ifs <;> omega

/-- One-node coarsening identity for `tensorRangeProd` when dropping node `y (j + 1)`. -/
theorem tensorRangeProd_sub_erase (A : ℝ → ℝ → TruncatedTensor d N) (y : ℕ → ℝ)
    {m j : ℕ} (hj : j ≤ m) :
    tensorRangeProd A y (m + 2) - tensorRangeProd A (fun i ↦ y (skipIdx (j + 1) i)) (m + 1) =
      tensorMul (tensorMul (tensorRangeProd A y j)
        (tensorMul (A (y j) (y (j + 1))) (A (y (j + 1)) (y (j + 2))) - A (y j) (y (j + 2))))
        (tensorRangeProd A (fun i ↦ y (j + 2 + i)) (m - j)) := by
  have h1 : m + 2 = j + 2 + (m - j) := by omega
  have h2 : m + 1 = j + 1 + (m - j) := by omega
  have hL : tensorRangeProd A (fun i ↦ y (skipIdx (j + 1) i)) j = tensorRangeProd A y j :=
    tensorRangeProd_congr j fun i hi ↦ by simp [skipIdx, show i < j + 1 by omega]
  have hR : tensorRangeProd A (fun i ↦ y (skipIdx (j + 1) (j + 1 + i))) (m - j) =
      tensorRangeProd A (fun i ↦ y (j + 2 + i)) (m - j) :=
    tensorRangeProd_congr (m - j) fun i _ ↦ by
      simp only [skipIdx, show ¬ (j + 1 + i) < j + 1 by omega, ↓reduceIte]
      congr 1; omega
  have hA1 : tensorRangeProd A y (j + 2) =
      tensorMul (tensorRangeProd A y j)
        (tensorMul (A (y j) (y (j + 1))) (A (y (j + 1)) (y (j + 2)))) := by
    rw [tensorRangeProd_succ, tensorRangeProd_succ, tensorMul_assoc]
  have hA2 : tensorRangeProd A (fun i ↦ y (skipIdx (j + 1) i)) (j + 1) =
      tensorMul (tensorRangeProd A y j) (A (y j) (y (j + 2))) := by
    rw [tensorRangeProd_succ, hL]
    simp only [skipIdx, show j < j + 1 by omega, show ¬ (j + 1) < j + 1 by omega, ↓reduceIte]
  rw [h1, tensorRangeProd_add, hA1]
  conv_lhs => rw [h2, tensorRangeProd_add, hA2, hR]
  rw [← tensorMul_sub_left, ← tensorMul_sub_right]

/-- Telescoping identity comparing `tensorRangeProd A y m` and `tensorRangeProd B y m`. -/
theorem tensorRangeProd_sub_eq_sum (A B : ℝ → ℝ → TruncatedTensor d N) (y : ℕ → ℝ) :
    ∀ m, tensorRangeProd A y m - tensorRangeProd B y m =
      ∑ i : Fin m,
        tensorMul (tensorMul (tensorRangeProd A y i.val) (A (y i.val) (y (i.val + 1)) -
          B (y i.val) (y (i.val + 1))))
          (tensorRangeProd B (fun r ↦ y (i.val + 1 + r)) (m - 1 - i.val))
  | 0 => by simp
  | m + 1 => by
      rw [tensorRangeProd_succ, tensorRangeProd_succ, Fin.sum_univ_castSucc]
      have hdecomp :
          tensorMul (tensorRangeProd A y m) (A (y m) (y (m + 1))) -
            tensorMul (tensorRangeProd B y m) (B (y m) (y (m + 1))) =
          tensorMul (tensorRangeProd A y m - tensorRangeProd B y m) (B (y m) (y (m + 1))) +
            tensorMul (tensorRangeProd A y m) (A (y m) (y (m + 1)) - B (y m) (y (m + 1))) := by
        rw [tensorMul_sub_left, tensorMul_sub_right]; abel
      rw [hdecomp, tensorRangeProd_sub_eq_sum A B y m]
      have hsum_mul :
          tensorMul (∑ i : Fin m,
            tensorMul (tensorMul (tensorRangeProd A y i.val) (A (y i.val) (y (i.val + 1)) -
              B (y i.val) (y (i.val + 1))))
              (tensorRangeProd B (fun r ↦ y (i.val + 1 + r)) (m - 1 - i.val))) (B (y m) (y (m +
                  1))) =
          ∑ i : Fin m,
            tensorMul (tensorMul (tensorRangeProd A y i.val) (A (y i.val) (y (i.val + 1)) -
              B (y i.val) (y (i.val + 1))))
              (tensorRangeProd B (fun r ↦ y (i.val + 1 + r)) (m - i.val)) := by
        have hlin : ∀ (s : Finset (Fin m)) (f : Fin m → TruncatedTensor d N)
            (v : TruncatedTensor d N),
            tensorMul (∑ i ∈ s, f i) v = ∑ i ∈ s, tensorMul (f i) v := by
          intro s f v
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.sum_cons, tensorMul_add_left, ih, Finset.sum_cons]
        rw [hlin]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [tensorMul_assoc]
        congr 1
        have hstep : m - i.val = (m - 1 - i.val) + 1 := by omega
        rw [hstep, tensorRangeProd_succ]
        congr 2
        · congr 1; omega
        · congr 1; omega
      rw [hsum_mul]
      congr 1
      simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, tensorRangeProd_zero,
        mul_tensorOne]

end TruncatedTensorOps

/-! ### Completeness of `PRoughPath` and `GeometricPRoughPath` -/

section Completeness
variable {d : ℕ} {p : ℝ} {hp : 1 ≤ p} {a b : ℝ}

private lemma norm_sub_le_dist_pRoughPath (X Y : PRoughPath d hp a b)
    {s t : Set.Icc a b} (hst : s ≤ t) {k : Fin (⌊p⌋₊ + 1)} (hk : 1 ≤ k.val) :
    ‖X.toFun s t k - Y.toFun s t k‖ ≤ dist X Y := by
  have hq : 0 < p / (k.val : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk)
  have hle : ‖X.toFun s t k - Y.toFun s t k‖ₑ ≤ ePVarDist p X.toFun Y.toFun := by
    rw [ePVarDist_def]
    exact (enorm_le_ePVar_of_le hq (fun u v ↦ X.toFun u v k - Y.toFun u v k) hst).trans
      (Finset.single_le_sum (f := fun j : Fin (⌊p⌋₊ + 1) ↦
        ePVar (p / (j.val : ℝ)) (fun u v ↦ X.toFun u v j - Y.toFun u v j))
        (fun _ _ ↦ bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
  rw [dist_pRoughPath_eq, ← ENNReal.toReal_ofReal (norm_nonneg _), ofReal_norm]
  exact ENNReal.toReal_mono (ePVarDist_lt_top hp X.hasFinitePVar Y.hasFinitePVar).ne hle

private lemma ePVar_le_of_dist_pRoughPath (X Y : PRoughPath d hp a b)
    {k : Fin (⌊p⌋₊ + 1)} (hk : 1 ≤ k.val) :
    ePVar (p / (k.val : ℝ)) (fun s t ↦ X.toFun s t k - Y.toFun s t k) ≤
      ENNReal.ofReal (dist X Y) := by
  have hle : ePVar (p / (k.val : ℝ)) (fun s t ↦ X.toFun s t k - Y.toFun s t k) ≤
      ePVarDist p X.toFun Y.toFun := by
    rw [ePVarDist_def]
    exact Finset.single_le_sum (f := fun j : Fin (⌊p⌋₊ + 1) ↦
      ePVar (p / (j.val : ℝ)) (fun u v ↦ X.toFun u v j - Y.toFun u v j))
      (fun _ _ ↦ bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  rw [dist_pRoughPath_eq,
    ENNReal.ofReal_toReal (ePVarDist_lt_top hp X.hasFinitePVar Y.hasFinitePVar).ne]
  exact hle

/-- `PRoughPath d hp a b` is complete under the inhomogeneous $p$-variation metric. -/
noncomputable instance instCompleteSpacePRoughPath : CompleteSpace (PRoughPath d hp a b) := by
  refine Metric.complete_of_cauchySeq_tendsto fun X hX ↦ ?_
  have hcauchy_le : ∀ (s t : Set.Icc a b), s ≤ t → ∀ k w,
      CauchySeq (fun n ↦ (X n).toFun s t k w) := fun s t hst k w ↦ by
    by_cases hk : 1 ≤ k.val
    · rw [Metric.cauchySeq_iff] at hX ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hX ε hε
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      exact (show |(X m).toFun s t k w - (X n).toFun s t k w| ≤
          ‖(X m).toFun s t k - (X n).toFun s t k‖ from by
        simpa [Pi.sub_apply, Real.norm_eq_abs] using
          norm_le_pi_norm ((X m).toFun s t k - (X n).toFun s t k) w).trans_lt
        ((norm_sub_le_dist_pRoughPath (X m) (X n) hst hk).trans_lt (hN₀ m hm n hn))
    · have hk0 : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hk0
      have hconst : (fun n ↦ (X n).toFun s t 0 w) = fun _ ↦ (1 : ℝ) :=
        funext fun n ↦ congrFun ((X n).hasFinitePVar.1.1 s t) w
      rw [hconst]; exact tendsto_const_nhds.cauchySeq
  have hlim_le_exists : ∀ (s t : Set.Icc a b), s ≤ t →
      ∃ L : TruncatedTensor d ⌊p⌋₊,
        ∀ k w, Tendsto (fun n ↦ (X n).toFun s t k w) atTop (𝓝 (L k w)) :=
    fun s t hst ↦ by
      have h1 : ∀ k w, ∃ c : ℝ, Tendsto (fun n ↦ (X n).toFun s t k w) atTop (𝓝 c) :=
        fun k w ↦ cauchySeq_tendsto_of_complete (hcauchy_le s t hst k w)
      choose L hL using h1
      exact ⟨L, hL⟩
  let Lfun : Set.Icc a b → Set.Icc a b → TruncatedTensor d ⌊p⌋₊ := fun s t ↦
    if hst : s ≤ t then (hlim_le_exists s t hst).choose
    else tensorInv (hlim_le_exists t s (le_of_not_ge hst)).choose
  have hlim_all : ∀ (s t : Set.Icc a b) k w,
      Tendsto (fun n ↦ (X n).toFun s t k w) atTop (𝓝 (Lfun s t k w)) := fun s t k w ↦ by
    by_cases hst : s ≤ t
    · simp only [Lfun, hst, ↓reduceDIte]
      exact (hlim_le_exists s t hst).choose_spec k w
    · simp only [Lfun, hst, ↓reduceDIte]
      have hts : t ≤ s := le_of_not_ge hst
      have hinv_eq : ∀ n, (X n).toFun s t = tensorInv ((X n).toFun t s) := fun n ↦ by
        have hu : ∀ ξ, (X n).toFun t s 0 ξ = 1 := fun ξ ↦ congrFun ((X n).hasFinitePVar.1.1 t s) ξ
        exact tensorMul_left_cancel_of_eq_one hu
          (by rw [(X n).hasFinitePVar.1.2 t s t, (X n).hasFinitePVar.1.diag_eq_tensorOne t])
          (tensorMul_tensorInv hu)
      simp_rw [hinv_eq]
      exact tendsto_tensorInv ((hlim_le_exists t s hts).choose_spec) k w
  have hchen : IsTensorChenMultiplicative Lfun := by
    refine ⟨fun s t ↦ funext fun w ↦ ?_, fun s u t ↦ funext fun k ↦ funext fun w ↦ ?_⟩
    · have h1 := hlim_all s t 0 w
      have h2 : (fun n ↦ (X n).toFun s t 0 w) = fun _ ↦ (1 : ℝ) :=
        funext fun n ↦ congrFun ((X n).hasFinitePVar.1.1 s t) w
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    · have h1 : Tendsto (fun n ↦ tensorMul ((X n).toFun s u) ((X n).toFun u t) k w) atTop
          (𝓝 (tensorMul (Lfun s u) (Lfun u t) k w)) := by
        simp only [tensorMul_apply]
        exact tendsto_finsetSum _ fun j _ ↦ (hlim_all s u _ _).mul (hlim_all u t _ _)
      have h2 : (fun n ↦ tensorMul ((X n).toFun s u) ((X n).toFun u t) k w) =
          fun n ↦ (X n).toFun s t k w := funext fun n ↦ by rw [(X n).hasFinitePVar.1.2 s u t]
      rw [h2] at h1
      exact tendsto_nhds_unique h1 (hlim_all s t k w)
  have hlim_ePVar : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k : Fin (⌊p⌋₊ + 1), 1 ≤ k.val →
      ePVar (p / (k.val : ℝ)) (fun s t ↦ (X n).toFun s t k - Lfun s t k) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hX ε hε
    refine ⟨N₀, fun n hn k hk ↦ ?_⟩
    have hq_pos : 0 < p / (k.val : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk)
    rw [ePVar_def, ENNReal.rpow_inv_le_iff hq_pos]
    refine iSup_le fun m ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    have hstep : ∀ l ≥ N₀,
        ∑ i : Fin m, ‖(X n).toFun (t i.castSucc) (t i.succ) k -
            (X l).toFun (t i.castSucc) (t i.succ) k‖ ^ (p / (k.val : ℝ)) ≤
                ε ^ (p / (k.val : ℝ)) := by
      intro l hl
      have he := ePVar_le_of_dist_pRoughPath (X n) (X l) hk
      have he2 : ePVar (p / (k.val : ℝ)) (fun s u ↦ (X n).toFun s u k - (X l).toFun s u k) ≤
          ENNReal.ofReal ε := he.trans (ENNReal.ofReal_le_ofReal (hN₀ n hn l hl).le)
      rw [ePVar_def, ENNReal.rpow_inv_le_iff hq_pos] at he2
      have hpart : ∑ i : Fin m, (‖(X n).toFun (t i.castSucc) (t i.succ) k -
            (X l).toFun (t i.castSucc) (t i.succ) k‖ₑ) ^ (p / (k.val : ℝ)) ≤
          ENNReal.ofReal ε ^ (p / (k.val : ℝ)) := by
        refine le_trans ?_ he2
        exact le_iSup_of_le m (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
      rw [ENNReal.ofReal_rpow_of_nonneg hε.le hq_pos.le] at hpart
      have hsum_eq : ∑ i : Fin m, (‖(X n).toFun (t i.castSucc) (t i.succ) k -
            (X l).toFun (t i.castSucc) (t i.succ) k‖ₑ) ^ (p / (k.val : ℝ)) =
          ENNReal.ofReal (∑ i : Fin m, ‖(X n).toFun (t i.castSucc) (t i.succ) k -
            (X l).toFun (t i.castSucc) (t i.succ) k‖ ^ (p / (k.val : ℝ))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
      rw [hsum_eq] at hpart
      exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hε.le _)).mp hpart
    have htend_sum : Tendsto (fun l ↦ ∑ i : Fin m,
        ‖(X n).toFun (t i.castSucc) (t i.succ) k -
          (X l).toFun (t i.castSucc) (t i.succ) k‖ ^ (p / (k.val : ℝ))) atTop
        (𝓝 (∑ i : Fin m, ‖(X n).toFun (t i.castSucc) (t i.succ) k -
          Lfun (t i.castSucc) (t i.succ) k‖ ^ (p / (k.val : ℝ)))) := by
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      have hpi : Tendsto (fun l ↦ (X l).toFun (t i.castSucc) (t i.succ) k) atTop
          (𝓝 (Lfun (t i.castSucc) (t i.succ) k)) :=
        tendsto_pi_nhds.mpr fun w ↦ hlim_all (t i.castSucc) (t i.succ) k w
      exact ((tendsto_const_nhds.sub hpi).norm).rpow_const (Or.inr hq_pos.le)
    have hreal_le : ∑ i : Fin m, ‖(X n).toFun (t i.castSucc) (t i.succ) k -
        Lfun (t i.castSucc) (t i.succ) k‖ ^ (p / (k.val : ℝ)) ≤ ε ^ (p / (k.val : ℝ)) :=
      le_of_tendsto htend_sum (eventually_atTop.mpr ⟨N₀, hstep⟩)
    rw [ENNReal.ofReal_rpow_of_nonneg hε.le hq_pos.le]
    have hsum_eq' : ∑ i : Fin m, (‖(X n).toFun (t i.castSucc) (t i.succ) k -
          Lfun (t i.castSucc) (t i.succ) k‖ₑ) ^ (p / (k.val : ℝ)) =
        ENNReal.ofReal (∑ i : Fin m, ‖(X n).toFun (t i.castSucc) (t i.succ) k -
          Lfun (t i.castSucc) (t i.succ) k‖ ^ (p / (k.val : ℝ))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
    rw [hsum_eq']
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hfin : HasFinitePVar p Lfun := by
    refine ⟨hchen, fun k hk ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := hlim_ePVar 1 zero_lt_one
    have h1 := hN₀ N₀ le_rfl k hk
    have hrewrite : (fun s t ↦ Lfun s t k) =
        fun s t ↦ (X N₀).toFun s t k + -((X N₀).toFun s t k - Lfun s t k) :=
      funext fun s ↦ funext fun t ↦ by abel
    rw [hrewrite]
    refine lt_of_le_of_lt (ePVar_add_le (one_le_div_of_le_floor hp hk) _ _) ?_
    rw [ePVar_neg]
    exact ENNReal.add_lt_top.mpr ⟨(X N₀).hasFinitePVar.2 k hk,
      lt_of_le_of_lt h1 ENNReal.ofReal_lt_top⟩
  refine ⟨⟨Lfun, hfin⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  set N1 : ℝ := (⌊p⌋₊ : ℝ) + 1
  have hN1_pos : 0 < N1 := by positivity
  obtain ⟨N₀, hN₀⟩ := hlim_ePVar (ε / N1) (div_pos hε hN1_pos)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [dist_pRoughPath_eq]
  have hsum_le : ePVarDist p (X n).toFun Lfun ≤ ENNReal.ofReal (⌊p⌋₊ * (ε / N1)) := by
    rw [ePVarDist_def]
    have hcard : (Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.val)).card ≤ ⌊p⌋₊ := by
      have hsub : Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.val) ⊆
          Finset.univ.erase (0 : Fin (⌊p⌋₊ + 1)) := fun k hk ↦
        Finset.mem_erase.mpr ⟨fun h0 ↦ by
          have hk1 := (Finset.mem_filter.mp hk).2; rw [h0] at hk1; simp at hk1, Finset.mem_univ k⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    calc ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.val),
          ePVar (p / (k.val : ℝ)) (fun s t ↦ (X n).toFun s t k - Lfun s t k)
        ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.val),
            ENNReal.ofReal (ε / N1) := Finset.sum_le_sum fun k hk ↦
              hN₀ n hn k (Finset.mem_filter.mp hk).2
      _ = ((Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.val)).card : ℝ≥0∞) *
            ENNReal.ofReal (ε / N1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (⌊p⌋₊ : ℝ≥0∞) * ENNReal.ofReal (ε / N1) := by
            gcongr
      _ = ENNReal.ofReal (⌊p⌋₊ * (ε / N1)) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hreal : (ePVarDist p (X n).toFun Lfun).toReal ≤ ⌊p⌋₊ * (ε / N1) := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le).trans_eq ?_
    exact ENNReal.toReal_ofReal (by positivity)
  have hlt : (⌊p⌋₊ : ℝ) * (ε / N1) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hN1_pos]
    nlinarith
  exact hreal.trans_lt hlt

/-- `GeometricPRoughPath d hp a b` is a complete metric space (closed subset of `PRoughPath`). -/
noncomputable instance instCompleteSpaceGeometricPRoughPath :
    CompleteSpace (GeometricPRoughPath d hp a b) :=
  (isClosed_closure (s := { X : PRoughPath d hp a b |
    ∃ (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x),
      X = smoothPRoughPath hp a b x hx })).completeSpace_coe

end Completeness

/-! ### Word shuffles and polynomial iterated integrals of smooth signatures -/

section SmoothSignatureShuffles
variable {m : ℕ}

/-- Recursive list of all $(a, b)$-shuffles of two words $u : \mathrm{Fin}\,a \to \mathrm{Fin}\,m$
and $v : \mathrm{Fin}\,b \to \mathrm{Fin}\,m$. -/
def shuffleWords : (a b : ℕ) → (Fin a → Fin m) → (Fin b → Fin m) → List (Fin (a + b) → Fin m)
  | 0, b, _, v => [fun i ↦ v ⟨i.val, by omega⟩]
  | a + 1, 0, u, _ => [fun i ↦ u ⟨i.val, by omega⟩]
  | a + 1, b + 1, u, v =>
    (shuffleWords a (b + 1) (fun i ↦ u i.castSucc) v).map
      (fun (w : Fin (a + (b + 1)) → Fin m) (i : Fin (a + 1 + (b + 1))) ↦
        (Fin.snoc (α := fun _ ↦ Fin m) w (u (Fin.last a))) ⟨i.val, by omega⟩) ++
    (shuffleWords (a + 1) b u (fun i ↦ v i.castSucc)).map
      (fun (w : Fin (a + 1 + b) → Fin m) (i : Fin (a + 1 + (b + 1))) ↦
        (Fin.snoc (α := fun _ ↦ Fin m) w (v (Fin.last b))) ⟨i.val, by omega⟩)

/-- The number of $(a, b)$-shuffles equals $\binom{a + b}{a}$. -/
theorem length_shuffleWords : ∀ (a b : ℕ) (u : Fin a → Fin m) (v : Fin b → Fin m),
    (shuffleWords a b u v).length = Nat.choose (a + b) a
  | 0, b, _, _ => by simp [shuffleWords]
  | a + 1, 0, _, _ => by simp [shuffleWords]
  | a + 1, b + 1, u, v => by
      simp only [shuffleWords, List.length_append, List.length_map,
        length_shuffleWords a (b + 1), length_shuffleWords (a + 1) b]
      have h1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
      have h2 : a + (b + 1) = a + b + 1 := by omega
      have h3 : a + 1 + b = a + b + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (a + b + 1) a]

private lemma list_sum_map_eq_integral_snoc {z : ℝ → Fin m → ℝ} (hz : ContDiff ℝ 1 z)
    (k : ℕ) (s t : ℝ) (c : Fin m) (L : List (Fin k → Fin m)) :
    (L.map (fun w ↦ smoothSignatureLevel z (k + 1) s t (Fin.snoc w c))).sum =
      ∫ r in s..t, (L.map (fun w ↦ smoothSignatureLevel z k s r w)).sum * deriv z r c := by
  induction L with
  | nil => simp
  | cons w tail ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul]
      have hc1 : Continuous (fun r ↦ smoothSignatureLevel z k s r w * deriv z r c) :=
        (continuous_smoothSignatureLevel hz k s w).mul
          ((continuous_apply c).comp (hz.continuous_deriv le_rfl))
      have hc2 : Continuous (fun r ↦
          (tail.map (fun w' ↦ smoothSignatureLevel z k s r w')).sum * deriv z r c) := by
        have hsum_cont : Continuous (fun r ↦
            (tail.map (fun w' ↦ smoothSignatureLevel z k s r w')).sum) := by
          clear ih hc1
          induction tail with
          | nil => exact continuous_const
          | cons hd tl iht =>
            simp only [List.map_cons, List.sum_cons]
            exact (continuous_smoothSignatureLevel hz k s hd).add iht
        exact hsum_cont.mul ((continuous_apply c).comp (hz.continuous_deriv le_rfl))
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable s t) (hc2.intervalIntegrable s t)]
      congr 1
      rw [smoothSignatureLevel_succ]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      simp [Fin.snoc]

private lemma smoothSignatureLevel_cast_eq {z : ℝ → Fin m → ℝ} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (s t : ℝ) (w : Fin n₁ → Fin m) :
    smoothSignatureLevel z n₂ s t (fun i ↦ w ⟨i.val, by omega⟩) =
      smoothSignatureLevel z n₁ s t w := by
  subst h; rfl

/-- **Shuffle product identity for smooth signatures**:
$S^{(a)}(z)_{s, t}(u) \cdot S^{(b)}(z)_{s, t}(v) = \sum_{w \in \mathrm{Sh}(u, v)}
S^{(a + b)}(z)_{s, t}(w)$. -/
theorem smoothSignatureLevel_mul_eq_shuffleWords {z : ℝ → Fin m → ℝ} (hz : ContDiff ℝ 1 z) :
    ∀ (a b : ℕ) (s t : ℝ) (u : Fin a → Fin m) (v : Fin b → Fin m),
      smoothSignatureLevel z a s t u * smoothSignatureLevel z b s t v =
        ((shuffleWords a b u v).map (smoothSignatureLevel z (a + b) s t)).sum
  | 0, b, s, t, u, v => by
      simp only [shuffleWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        smoothSignatureLevel_zero, one_mul]
      exact (smoothSignatureLevel_cast_eq (zero_add b).symm s t v).symm
  | a + 1, 0, s, t, u, v => by
      simp only [shuffleWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        smoothSignatureLevel_zero, mul_one]
  | a + 1, b + 1, s, t, u, v => by
      have hu_hd : ∀ r, HasDerivAt (fun x ↦ smoothSignatureLevel z (a + 1) s x u)
          (smoothSignatureLevel z a s r (fun i ↦ u i.castSucc) * deriv z r (u (Fin.last a))) r :=
        fun r ↦ by
          have hc := (continuous_smoothSignatureLevel hz a s (fun i ↦ u i.castSucc)).mul
            ((continuous_apply (u (Fin.last a))).comp (hz.continuous_deriv le_rfl))
          exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s r)
            (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt
      have hv_hd : ∀ r, HasDerivAt (fun x ↦ smoothSignatureLevel z (b + 1) s x v)
          (smoothSignatureLevel z b s r (fun i ↦ v i.castSucc) * deriv z r (v (Fin.last b))) r :=
        fun r ↦ by
          have hc := (continuous_smoothSignatureLevel hz b s (fun i ↦ v i.castSucc)).mul
            ((continuous_apply (v (Fin.last b))).comp (hz.continuous_deriv le_rfl))
          exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s r)
            (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt
      have hprod_hd : ∀ r, HasDerivAt
          (fun x ↦ smoothSignatureLevel z (a + 1) s x u * smoothSignatureLevel z (b + 1) s x v)
          ((smoothSignatureLevel z a s r (fun i ↦ u i.castSucc) *
              smoothSignatureLevel z (b + 1) s r v) * deriv z r (u (Fin.last a)) +
            (smoothSignatureLevel z (a + 1) s r u *
              smoothSignatureLevel z b s r (fun i ↦ v i.castSucc)) *
                deriv z r (v (Fin.last b))) r :=
        fun r ↦ ((hu_hd r).mul (hv_hd r)).congr_deriv (by ring)
      have hc1 : Continuous (fun r ↦
          (smoothSignatureLevel z a s r (fun i ↦ u i.castSucc) *
            smoothSignatureLevel z (b + 1) s r v) * deriv z r (u (Fin.last a))) :=
        ((continuous_smoothSignatureLevel hz a s _).mul
          (continuous_smoothSignatureLevel hz (b + 1) s v)).mul
          ((continuous_apply _).comp (hz.continuous_deriv le_rfl))
      have hc2 : Continuous (fun r ↦
          (smoothSignatureLevel z (a + 1) s r u *
            smoothSignatureLevel z b s r (fun i ↦ v i.castSucc)) * deriv z r (v (Fin.last b))) :=
        ((continuous_smoothSignatureLevel hz (a + 1) s u).mul
          (continuous_smoothSignatureLevel hz b s _)).mul
          ((continuous_apply _).comp (hz.continuous_deriv le_rfl))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hprod_hd r) ((hc1.add hc2).intervalIntegrable s t)
      rw [smoothSignatureLevel_self_succ, zero_mul, sub_zero,
        intervalIntegral.integral_add (hc1.intervalIntegrable s t)
          (hc2.intervalIntegrable s t)] at hftc
      rw [← hftc]
      have hih1 : ∀ r, smoothSignatureLevel z a s r (fun i ↦ u i.castSucc) *
          smoothSignatureLevel z (b + 1) s r v =
          ((shuffleWords a (b + 1) (fun i ↦ u i.castSucc) v).map
            (smoothSignatureLevel z (a + (b + 1)) s r)).sum :=
        fun r ↦ smoothSignatureLevel_mul_eq_shuffleWords hz a (b + 1) s r _ v
      have hih2 : ∀ r, smoothSignatureLevel z (a + 1) s r u *
          smoothSignatureLevel z b s r (fun i ↦ v i.castSucc) =
          ((shuffleWords (a + 1) b u (fun i ↦ v i.castSucc)).map
            (smoothSignatureLevel z ((a + 1) + b) s r)).sum :=
        fun r ↦ smoothSignatureLevel_mul_eq_shuffleWords hz (a + 1) b s r u _
      simp_rw [hih1, hih2]
      rw [← list_sum_map_eq_integral_snoc hz (a + (b + 1)) s t (u (Fin.last a)),
        ← list_sum_map_eq_integral_snoc hz ((a + 1) + b) s t (v (Fin.last b))]
      simp only [shuffleWords, List.map_append, List.sum_append, List.map_map]
      congr 1
      · congr 1; apply List.map_congr_left; intro w _
        exact (smoothSignatureLevel_cast_eq (by omega) s t _).symm

/-- Recursive list of all $d!$ permutations of $\sigma : \mathrm{Fin}\,d \to \mathrm{Fin}\,m$,
built via iterated shuffles with singleton words. -/
def monomialWords : (d : ℕ) → (Fin d → Fin m) → List (Fin d → Fin m)
  | 0, _ => [Fin.elim0]
  | d + 1, σ =>
    (monomialWords d (fun i ↦ σ i.castSucc)).flatMap fun w ↦
      shuffleWords d 1 w (fun _ ↦ σ (Fin.last d))

/-- Length of `monomialWords d σ` equals $d!$. -/
theorem length_monomialWords : ∀ (d : ℕ) (σ : Fin d → Fin m),
    (monomialWords d σ).length = d.factorial
  | 0, _ => rfl
  | d + 1, σ => by
      simp only [monomialWords, List.length_flatMap]
      have hlen : ∀ w ∈ monomialWords d (fun i ↦ σ i.castSucc),
          (shuffleWords d 1 w (fun _ ↦ σ (Fin.last d))).length = d + 1 := fun w _ ↦ by
        rw [length_shuffleWords, Nat.choose_succ_self_right]
      rw [List.map_congr_left hlen, List.map_const', List.sum_replicate, smul_eq_mul,
        length_monomialWords d, Nat.factorial_succ, mul_comm]

/-- **Monomial increment identity**: $\prod_{a < d} (z_t(\sigma_a) - z_s(\sigma_a))$ equals the
sum of `smoothSignatureLevel z d s t` over `monomialWords d σ`. -/
theorem prod_sub_eq_monomialWords {z : ℝ → Fin m → ℝ} (hz : ContDiff ℝ 1 z) :
    ∀ (d : ℕ) (s t : ℝ) (σ : Fin d → Fin m),
      (∏ a : Fin d, (z t (σ a) - z s (σ a))) =
        ((monomialWords d σ).map (smoothSignatureLevel z d s t)).sum
  | 0, s, t, σ => by simp [monomialWords]
  | d + 1, s, t, σ => by
      rw [Fin.prod_univ_castSucc, prod_sub_eq_monomialWords hz d s t (fun i ↦ σ i.castSucc)]
      have h1 : z t (σ (Fin.last d)) - z s (σ (Fin.last d)) =
          smoothSignatureLevel z 1 s t (fun _ ↦ σ (Fin.last d)) :=
        (smoothSignatureLevel_one hz s t (fun _ ↦ σ (Fin.last d))).symm
      rw [h1, monomialWords, List.map_flatMap]
      generalize monomialWords d (fun i ↦ σ i.castSucc) = L
      induction L with
      | nil => simp
      | cons w tail ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, add_mul, ih]
          congr 1
          exact smoothSignatureLevel_mul_eq_shuffleWords hz d 1 s t w (fun _ ↦ σ (Fin.last d))

/-- Polynomial-increment iterated integral along a $C^1$ path $z$ with base point `base`:
$\int_{s < r_1 < \dots < r_k < t} \prod_{i=1}^k \bigl[\prod_{a < \mathrm{deg}\,i}
(z(r_i)_{\sigma_i(a)} - z(\mathrm{base})_{\sigma_i(a)})\, z'_{\beta_i}(r_i)\bigr]\,\mathrm{d}r$. -/
noncomputable def polySigIntegral (z : ℝ → Fin m → ℝ) (base : ℝ) :
    (k : ℕ) → (deg : Fin k → ℕ) →
    ((i : Fin k) → Fin (deg i) → Fin m) → (Fin k → Fin m) →
    ℝ → ℝ → ℝ
  | 0, _, _, _, _, _ => 1
  | k + 1, deg, σ, β, s, t =>
    ∫ r in s..t,
      polySigIntegral z base k (fun i ↦ deg i.castSucc)
        (fun i ↦ σ i.castSucc) (fun i ↦ β i.castSucc) s r *
      (∏ a : Fin (deg (Fin.last k)), (z r (σ (Fin.last k) a) - z base (σ (Fin.last k) a))) *
      deriv z r (β (Fin.last k))

@[simp]
theorem polySigIntegral_zero (z : ℝ → Fin m → ℝ) (base : ℝ) (deg : Fin 0 → ℕ)
    (σ : (i : Fin 0) → Fin (deg i) → Fin m) (β : Fin 0 → Fin m) (s t : ℝ) :
    polySigIntegral z base 0 deg σ β s t = 1 := rfl

theorem polySigIntegral_succ (z : ℝ → Fin m → ℝ) (base : ℝ) (k : ℕ) (deg : Fin (k + 1) → ℕ)
    (σ : (i : Fin (k + 1)) → Fin (deg i) → Fin m) (β : Fin (k + 1) → Fin m) (s t : ℝ) :
    polySigIntegral z base (k + 1) deg σ β s t =
      ∫ r in s..t,
        polySigIntegral z base k (fun i ↦ deg i.castSucc)
          (fun i ↦ σ i.castSucc) (fun i ↦ β i.castSucc) s r *
        (∏ a : Fin (deg (Fin.last k)), (z r (σ (Fin.last k) a) - z base (σ (Fin.last k) a))) *
        deriv z r (β (Fin.last k)) := rfl

/-- Continuity of `polySigIntegral` in its upper endpoint $t$. -/
theorem continuous_polySigIntegral {z : ℝ → Fin m → ℝ} (hz : ContDiff ℝ 1 z) (base : ℝ) :
    ∀ (k : ℕ) (deg : Fin k → ℕ) (σ : (i : Fin k) → Fin (deg i) → Fin m) (β : Fin k → Fin m)
      (s : ℝ), Continuous (fun t ↦ polySigIntegral z base k deg σ β s t)
  | 0, _, _, _, _ => continuous_const
  | k + 1, deg, σ, β, s => by
      have hc1 := continuous_polySigIntegral hz base k (fun i ↦ deg i.castSucc)
        (fun i ↦ σ i.castSucc) (fun i ↦ β i.castSucc) s
      have hc2 : Continuous (fun r ↦
          ∏ a : Fin (deg (Fin.last k)), (z r (σ (Fin.last k) a) - z base (σ (Fin.last k) a))) :=
        continuous_finsetProd _ fun a _ ↦
          ((continuous_apply (σ (Fin.last k) a)).comp hz.continuous).sub continuous_const
      have hc3 : Continuous (fun r ↦ deriv z r (β (Fin.last k))) :=
        (continuous_apply (β (Fin.last k))).comp (hz.continuous_deriv le_rfl)
      exact intervalIntegral.continuous_primitive
        (fun a b ↦ ((hc1.mul hc2).mul hc3).intervalIntegrable a b) s

/-- Purely combinatorial list of words of length $L = k + \sum_{i < k} \mathrm{deg}\,i$
representing `polySigIntegral z s k deg σ β s t` as a sum of `smoothSignatureLevel z L s t`. -/
def polySigWords : (k : ℕ) → (deg : Fin k → ℕ) →
    ((i : Fin k) → Fin (deg i) → Fin m) → (Fin k → Fin m) →
    List (Fin (k + ∑ i : Fin k, deg i) → Fin m)
  | 0, _, _, _ => [Fin.elim0]
  | k + 1, deg, σ, β =>
    ((polySigWords k (fun i ↦ deg i.castSucc)
        (fun i ↦ σ i.castSucc) (fun i ↦ β i.castSucc)).flatMap fun u ↦
      (monomialWords (deg (Fin.last k)) (σ (Fin.last k))).flatMap fun v ↦
        (shuffleWords (k + ∑ i : Fin k, deg i.castSucc) (deg (Fin.last k)) u v).map
          fun (w : Fin (k + ∑ i : Fin k, deg i.castSucc + deg (Fin.last k)) → Fin m)
              (i : Fin (k + 1 + ∑ i : Fin (k + 1), deg i)) ↦
            (Fin.snoc (α := fun _ ↦ Fin m) w (β (Fin.last k))) ⟨i.val, by
              have hsum : ∑ j : Fin (k + 1), deg j =
                  (∑ j : Fin k, deg j.castSucc) + deg (Fin.last k) := Fin.sum_univ_castSucc deg
              omega⟩)

/-- Exact length formula for `polySigWords`: at most $L!$ where $L = k + \sum_i \mathrm{deg}\,i$. -/
theorem length_polySigWords_le : ∀ (k : ℕ) (deg : Fin k → ℕ)
    (σ : (i : Fin k) → Fin (deg i) → Fin m) (β : Fin k → Fin m),
    (polySigWords k deg σ β).length ≤ (k + ∑ i : Fin k, deg i).factorial
  | 0, _, _, _ => by simp [polySigWords, Fin.sum_univ_zero]
  | k + 1, deg, σ, β => by
      set L0 := k + ∑ i : Fin k, deg i.castSucc
      set dL := deg (Fin.last k)
      have hL_eq : k + 1 + ∑ i : Fin (k + 1), deg i = L0 + dL + 1 := by
        rw [Fin.sum_univ_castSucc]; omega
      rw [polySigWords, List.length_flatMap]
      have hinner : ∀ u ∈ polySigWords k (fun i ↦ deg i.castSucc) (fun i ↦ σ i.castSucc)
            (fun i ↦ β i.castSucc),
          ((monomialWords dL (σ (Fin.last k))).flatMap fun v ↦
            (shuffleWords L0 dL u v).map
              fun (w : Fin (L0 + dL) → Fin m) (i : Fin (k + 1 + ∑ j : Fin (k + 1), deg j)) ↦
                (Fin.snoc (α := fun _ ↦ Fin m) w (β (Fin.last k))) ⟨i.val, by omega⟩).length =
            dL.factorial * Nat.choose (L0 + dL) L0 := fun u _ ↦ by
        rw [List.length_flatMap]
        have h2 : ∀ v ∈ monomialWords dL (σ (Fin.last k)),
            ((shuffleWords L0 dL u v).map
              fun (w : Fin (L0 + dL) → Fin m) (i : Fin (k + 1 + ∑ j : Fin (k + 1), deg j)) ↦
                (Fin.snoc (α := fun _ ↦ Fin m) w (β (Fin.last k))) ⟨i.val, by omega⟩).length =
              Nat.choose (L0 + dL) L0 := fun v _ ↦ by
          rw [List.length_map, length_shuffleWords]
        rw [List.map_congr_left h2, List.map_const', List.sum_replicate, smul_eq_mul,
          length_monomialWords]
      rw [List.map_congr_left hinner, List.map_const', List.sum_replicate, smul_eq_mul, hL_eq]
      have hih := length_polySigWords_le k (fun i ↦ deg i.castSucc) (fun i ↦ σ i.castSucc)
        (fun i ↦ β i.castSucc)
      have hcomb : L0.factorial * (dL.factorial * Nat.choose (L0 + dL) L0) =
          (L0 + dL).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right L0 dL)
        rw [Nat.add_sub_cancel_left] at hch
        linarith
      calc (polySigWords k (fun i ↦ deg i.castSucc) (fun i ↦ σ i.castSucc)
              (fun i ↦ β i.castSucc)).length * (dL.factorial * Nat.choose (L0 + dL) L0)
          ≤ L0.factorial * (dL.factorial * Nat.choose (L0 + dL) L0) :=
            Nat.mul_le_mul_right _ hih
        _ = (L0 + dL).factorial := hcomb
        _ ≤ (L0 + dL + 1).factorial := Nat.factorial_le (Nat.le_succ _)

/-- **Representation of `polySigIntegral` at `base = s` via `polySigWords`**:
every polynomial-increment iterated integral anchored at $s$ is an exact sum of smooth signature
coordinates at level $L = k + \sum_i \mathrm{deg}\,i$. -/
theorem polySigIntegral_eq_polySigWords {z : ℝ → Fin m → ℝ} (hz : ContDiff ℝ 1 z) :
    ∀ (k : ℕ) (deg : Fin k → ℕ) (σ : (i : Fin k) → Fin (deg i) → Fin m) (β : Fin k → Fin m)
      (s t : ℝ),
      polySigIntegral z s k deg σ β s t =
        ((polySigWords k deg σ β).map
          (smoothSignatureLevel z (k + ∑ i : Fin k, deg i) s t)).sum
  | 0, _, _, _, s, t => by
      simp [polySigIntegral, polySigWords, Fin.sum_univ_zero]
  | k + 1, deg, σ, β, s, t => by
      set L0 := k + ∑ i : Fin k, deg i.castSucc
      set dL := deg (Fin.last k)
      have hL_eq : k + 1 + ∑ i : Fin (k + 1), deg i = (L0 + dL) + 1 := by
        rw [Fin.sum_univ_castSucc]; omega
      rw [polySigIntegral_succ]
      have hintegrand : ∀ r,
          polySigIntegral z s k (fun i ↦ deg i.castSucc) (fun i ↦ σ i.castSucc)
              (fun i ↦ β i.castSucc) s r *
            (∏ a : Fin (deg (Fin.last k)), (z r (σ (Fin.last k) a) - z s (σ (Fin.last k) a))) =
          (((polySigWords k (fun i ↦ deg i.castSucc) (fun i ↦ σ i.castSucc)
              (fun i ↦ β i.castSucc)).flatMap fun u ↦
            (monomialWords dL (σ (Fin.last k))).flatMap fun v ↦
              shuffleWords L0 dL u v).map (smoothSignatureLevel z (L0 + dL) s r)).sum := fun r ↦ by
        rw [polySigIntegral_eq_polySigWords hz k (fun i ↦ deg i.castSucc)
              (fun i ↦ σ i.castSucc) (fun i ↦ β i.castSucc) s r,
            prod_sub_eq_monomialWords hz dL s r (σ (Fin.last k))]
        generalize polySigWords k (fun i ↦ deg i.castSucc) (fun i ↦ σ i.castSucc)
          (fun i ↦ β i.castSucc) = Lu
        generalize monomialWords dL (σ (Fin.last k)) = Lv
        induction Lu with
        | nil => simp
        | cons u Lu' ihu =>
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
              List.sum_append, add_mul, ihu]
            congr 1
            clear ihu
            induction Lv with
            | nil => simp
            | cons v Lv' ihv =>
                simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
                  List.sum_append, mul_add, ihv]
                congr 1
                exact smoothSignatureLevel_mul_eq_shuffleWords hz L0 dL s r u v
      simp_rw [hintegrand]
      rw [← list_sum_map_eq_integral_snoc hz (L0 + dL) s t (β (Fin.last k))]
      simp only [polySigWords, List.map_flatMap, List.map_map]
      congr 1
      have hflat : ∀ (L : List (Fin (L0 + dL) → Fin m)),
          L.map (fun w ↦ smoothSignatureLevel z (L0 + dL + 1) s t (Fin.snoc w (β (Fin.last k)))) =
          L.map (smoothSignatureLevel z (k + 1 + ∑ i : Fin (k + 1), deg i) s t ∘
            fun (w : Fin (L0 + dL) → Fin m) (i : Fin (k + 1 + ∑ j : Fin (k + 1), deg j)) ↦
              (Fin.snoc (α := fun _ ↦ Fin m) w (β (Fin.last k))) ⟨i.val, by omega⟩) :=
        fun L ↦ by
          refine List.map_congr_left fun w _ ↦ ?_
          exact (smoothSignatureLevel_cast_eq hL_eq.symm s t _).symm
      congr 1
      funext u
      congr 1
      funext v
      exact hflat _

/-- When all Taylor degrees vanish (`deg = 0`), `polySigIntegral` equals `smoothSignatureLevel`. -/
theorem polySigIntegral_deg_zero {z : ℝ → Fin m → ℝ} (base : ℝ) :
    ∀ (k : ℕ) (σ : (i : Fin k) → Fin 0 → Fin m) (β : Fin k → Fin m) (s t : ℝ),
      polySigIntegral z base k (fun _ ↦ 0) σ β s t = smoothSignatureLevel z k s t β
  | 0, _, _, _, _ => rfl
  | k + 1, σ, β, s, t => by
      rw [polySigIntegral_succ, smoothSignatureLevel_succ]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [polySigIntegral_deg_zero base k (fun i ↦ σ i.castSucc) (fun i ↦ β i.castSucc) s r]
      simp

/-- Norm bound for `polySigIntegral z s k deg σ β s t` in terms of `smoothSignature N z s t`. -/
theorem abs_polySigIntegral_le {z : ℝ → Fin m → ℝ} (hz : ContDiff ℝ 1 z) {N : ℕ}
    (k : ℕ) (deg : Fin k → ℕ) (σ : (i : Fin k) → Fin (deg i) → Fin m) (β : Fin k → Fin m)
    (hL : k + ∑ i : Fin k, deg i ≤ N) (s t : ℝ) :
    |polySigIntegral z s k deg σ β s t| ≤
      ((k + ∑ i : Fin k, deg i).factorial : ℝ) *
        ‖smoothSignature N z s t ⟨k + ∑ i : Fin k, deg i, Nat.lt_succ_of_le hL⟩‖ := by
  rw [polySigIntegral_eq_polySigWords hz]
  set L := k + ∑ i : Fin k, deg i
  have hsum_le : ∀ (ws : List (Fin L → Fin m)),
      |(ws.map (smoothSignatureLevel z L s t)).sum| ≤
        (ws.length : ℝ) * ‖smoothSignature N z s t ⟨L, Nat.lt_succ_of_le hL⟩‖ := by
    intro ws
    induction ws with
    | nil => simp
    | cons w tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        refine (abs_add_le _ _).trans ?_
        have h1 : |smoothSignatureLevel z L s t w| ≤
            ‖smoothSignature N z s t ⟨L, Nat.lt_succ_of_le hL⟩‖ :=
          norm_le_pi_norm (smoothSignature N z s t ⟨L, Nat.lt_succ_of_le hL⟩) w
        linarith
  exact (hsum_le _).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (length_polySigWords_le k deg σ β)) (norm_nonneg _))

/-- Difference norm bound for `polySigIntegral` of two $C^1$ paths $z_1, z_2$. -/
theorem abs_polySigIntegral_sub_le {z₁ z₂ : ℝ → Fin m → ℝ}
    (hz₁ : ContDiff ℝ 1 z₁) (hz₂ : ContDiff ℝ 1 z₂) {N : ℕ}
    (k : ℕ) (deg : Fin k → ℕ) (σ : (i : Fin k) → Fin (deg i) → Fin m) (β : Fin k → Fin m)
    (hL : k + ∑ i : Fin k, deg i ≤ N) (s t : ℝ) :
    |polySigIntegral z₁ s k deg σ β s t - polySigIntegral z₂ s k deg σ β s t| ≤
      ((k + ∑ i : Fin k, deg i).factorial : ℝ) *
        ‖smoothSignature N z₁ s t ⟨k + ∑ i : Fin k, deg i, Nat.lt_succ_of_le hL⟩ -
          smoothSignature N z₂ s t ⟨k + ∑ i : Fin k, deg i, Nat.lt_succ_of_le hL⟩‖ := by
  rw [polySigIntegral_eq_polySigWords hz₁, polySigIntegral_eq_polySigWords hz₂]
  set L := k + ∑ i : Fin k, deg i
  have hsum_le : ∀ (ws : List (Fin L → Fin m)),
      |(ws.map (smoothSignatureLevel z₁ L s t)).sum -
          (ws.map (smoothSignatureLevel z₂ L s t)).sum| ≤
        (ws.length : ℝ) * ‖smoothSignature N z₁ s t ⟨L, Nat.lt_succ_of_le hL⟩ -
          smoothSignature N z₂ s t ⟨L, Nat.lt_succ_of_le hL⟩‖ := by
    intro ws
    induction ws with
    | nil => simp
    | cons w tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [show smoothSignatureLevel z₁ L s t w + (tl.map (smoothSignatureLevel z₁ L s t)).sum -
            (smoothSignatureLevel z₂ L s t w + (tl.map (smoothSignatureLevel z₂ L s t)).sum) =
            (smoothSignatureLevel z₁ L s t w - smoothSignatureLevel z₂ L s t w) +
            ((tl.map (smoothSignatureLevel z₁ L s t)).sum -
              (tl.map (smoothSignatureLevel z₂ L s t)).sum) by ring]
        refine (abs_add_le _ _).trans ?_
        have h1 : |smoothSignatureLevel z₁ L s t w - smoothSignatureLevel z₂ L s t w| ≤
            ‖smoothSignature N z₁ s t ⟨L, Nat.lt_succ_of_le hL⟩ -
              smoothSignature N z₂ s t ⟨L, Nat.lt_succ_of_le hL⟩‖ := by
          simpa [Pi.sub_apply, Real.norm_eq_abs] using
            norm_le_pi_norm (smoothSignature N z₁ s t ⟨L, Nat.lt_succ_of_le hL⟩ -
              smoothSignature N z₂ s t ⟨L, Nat.lt_succ_of_le hL⟩) w
        linarith
  exact (hsum_le _).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (length_polySigWords_le k deg σ β)) (norm_nonneg _))

end SmoothSignatureShuffles

end ProbabilityTheory
