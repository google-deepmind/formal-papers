module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Kamke Ratio Cones and Multivariable Polynomial Domain Maps

This module develops polymorphic simultaneous Newton power-sum maps, bridges them to symmetric
power-sum multivariable polynomials (`MvPolynomial.psum`), defines open weighted-homogeneous ratio
cones (Kamke domains) $U(i_0, a, b) \subseteq \mathbb{R}^n$ for Hilbert--Kamke simultaneous Waring
problems and Vinogradov mean-value systems, and constructs explicit multivariable polynomial maps
carrying the nonnegative orthant $\mathbb{R}_{\ge 0}^d$ into any nonempty Kamke ratio cone.

## Main declarations

* `Pi.newtonPowerSumMap`, `Pi.newtonPowerSumMap_apply`, `Pi.newtonPowerSumMap_zero`,
  `Pi.map_newtonPowerSumMap`, `Pi.natCast_newtonPowerSumMap`, `Pi.intCast_newtonPowerSumMap`,
  `Pi.newtonPowerSumMap_mul`, `Pi.newtonPowerSumMap_smul`: simultaneous Newton power-sum map
  $x \mapsto (\sum_\kappa x_\kappa^{\nu+1})_\nu$ over a finite index type and semiring, ring, or
  commutative semiring, with homomorphism functoriality and weighted homogeneity.
* `MvPolynomial.eval_psum_eq_newtonPowerSumMap`: evaluation of `MvPolynomial.psum` at degree
  $\nu + 1$ agrees with `Pi.newtonPowerSumMap`.
* `MvPolynomial.kamkeRadiusMvPoly`, `MvPolynomial.eval_kamkeRadiusMvPoly`,
  `MvPolynomial.kamkeMvPoly`, `MvPolynomial.eval_kamkeMvPoly`: multivariable polynomials over
  $\mathbb{R}$ representing `Real.kamkeRadius` and `Real.kamkePolyMap`.
* `Real.kamkeDomain`, `Real.isOpen_kamkeDomain`, `Real.pos_of_mem_kamkeDomain`,
  `Real.scale_mem_kamkeDomain`, `Real.newtonPowerSumMap_mul_mem_kamkeDomain`,
  `Real.natCast_newtonPowerSumMap_mul_mem_kamkeDomain`,
  `Real.intCast_newtonPowerSumMap_mul_mem_kamkeDomain`: the open weighted-homogeneous Kamke ratio
  cone $U(i_0, a, b) \subseteq \mathbb{R}^n$, its openness, coordinate positivity, and invariance
  under weighted dilations $s_\nu \mapsto c^{\nu+1} s_\nu$ ($c \ge 1$).
* `Real.kamkeRadius`, `Real.kamkePolyMap`, `Real.kamkePolyMap_mem_kamkeDomain`,
  `Real.kamkeDomain_nonempty_iff`: explicit multivariable polynomial map
  $\mathbb{R}^d \to \mathbb{R}^d$ carrying $\mathbb{R}_{\ge 0}^d$ into $U(i_0, a, b)$ and exact
  nonemptiness characterization of $U(i_0, a, b)$.

## References

* Saveliy V. Skresanov, *On a polynomial bound for the orbital diameter of primitive affine
  groups*, arXiv:2305.03460 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Pi

section Semiring

variable {ι R : Type*} [Fintype ι] [Semiring R]

/-- Let $R$ be a semiring, $\iota$ a finite index type, and $n \in \mathbb{N}$. For an
$\iota$-indexed family $x : \iota \to R$, the simultaneous Newton power-sum map
`Pi.newtonPowerSumMap` at $(n, x)$ has $\nu$-th coordinate
$\sum_{\kappa \in \iota} x_\kappa^{\nu+1}$ for $\nu \in \mathrm{Fin}\,n$. -/
def newtonPowerSumMap (n : ℕ) (x : ι → R) : Fin n → R :=
  fun ν ↦ ∑ κ : ι, x κ ^ (ν.val + 1)

/-- Function-level unfolding of `Pi.newtonPowerSumMap` at $(n, x)$. -/
lemma newtonPowerSumMap_def (n : ℕ) (x : ι → R) :
    newtonPowerSumMap n x = fun ν ↦ ∑ κ : ι, x κ ^ (ν.val + 1) :=
  rfl

/-- Coordinate evaluation of `Pi.newtonPowerSumMap` at $(n, x, \nu)$. -/
@[simp, grind =]
lemma newtonPowerSumMap_apply (n : ℕ) (x : ι → R) (ν : Fin n) :
    newtonPowerSumMap n x ν = ∑ κ : ι, x κ ^ (ν.val + 1) :=
  rfl

/-- Evaluating `Pi.newtonPowerSumMap` at the zero family $0 : \iota \to R$ yields $0 \in R^n$. -/
@[simp, grind =]
lemma newtonPowerSumMap_zero (n : ℕ) :
    newtonPowerSumMap n (0 : ι → R) = 0 := by
  ext ν
  simp

/-- Every semiring homomorphism $f : R \to+* S$ commutes coordinatewise with
`Pi.newtonPowerSumMap`. -/
theorem map_newtonPowerSumMap {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) (x : ι → R)
    (ν : Fin n) :
    f (newtonPowerSumMap n x ν) = newtonPowerSumMap n (fun κ ↦ f (x κ)) ν := by
  simp [newtonPowerSumMap]

/-- Casting the $\nu$-th coordinate of a natural-number `Pi.newtonPowerSumMap` into a semiring $R$
agrees with `Pi.newtonPowerSumMap` evaluated on the cast family $\kappa \mapsto (x_\kappa : R)$. -/
theorem natCast_newtonPowerSumMap (n : ℕ) (x : ι → ℕ) (ν : Fin n) :
    (↑(newtonPowerSumMap n x ν) : R) = newtonPowerSumMap n (fun κ ↦ (x κ : R)) ν :=
  map_newtonPowerSumMap (Nat.castRingHom R) n x ν

end Semiring

section Ring

variable {ι R : Type*} [Fintype ι] [Ring R]

/-- Casting the $\nu$-th coordinate of an integer `Pi.newtonPowerSumMap` into a ring $R$ agrees
with `Pi.newtonPowerSumMap` evaluated on the cast family $\kappa \mapsto (x_\kappa : R)$. -/
theorem intCast_newtonPowerSumMap (n : ℕ) (x : ι → ℤ) (ν : Fin n) :
    (↑(newtonPowerSumMap n x ν) : R) = newtonPowerSumMap n (fun κ ↦ (x κ : R)) ν :=
  map_newtonPowerSumMap (Int.castRingHom R) n x ν

end Ring

section CommSemiring

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- In a commutative semiring $R$, scaling every input coordinate $x_\kappa$ by $c \in R$
multiplies the $\nu$-th coordinate of `Pi.newtonPowerSumMap` by $c^{\nu + 1}$. -/
theorem newtonPowerSumMap_mul (n : ℕ) (c : R) (x : ι → R) (ν : Fin n) :
    newtonPowerSumMap n (fun κ ↦ c * x κ) ν = c ^ (ν.val + 1) * newtonPowerSumMap n x ν := by
  simp only [newtonPowerSumMap_apply, mul_pow, Finset.mul_sum]

/-- In a commutative semiring $R$, scalar multiplication $c \bullet x$ on $x : \iota \to R$
multiplies the $\nu$-th coordinate of `Pi.newtonPowerSumMap` by $c^{\nu + 1}$. -/
theorem newtonPowerSumMap_smul (n : ℕ) (c : R) (x : ι → R) (ν : Fin n) :
    newtonPowerSumMap n (c • x) ν = c ^ (ν.val + 1) * newtonPowerSumMap n x ν :=
  newtonPowerSumMap_mul n c x ν

end CommSemiring

end Pi

namespace Real

section KamkeDomain

/-- Given a dimension $n \in \mathbb{N}$, a threshold $i_0 \in \mathbb{R}$, and lower and upper
ratio-bound vectors $a, b : \mathrm{Fin}(n - 1) \to \mathbb{R}$, the Kamke ratio cone
$U(i_0, a, b) \subseteq \mathbb{R}^n$ consists of all $s : \mathrm{Fin}\,n \to \mathbb{R}$ such
that $i_0 < s_0$ (when $n > 0$) and $a_k s_0^{k+2} < s_{k+1} < b_k s_0^{k+2}$ for all
$k \in \mathrm{Fin}(n - 1)$. -/
def kamkeDomain {n : ℕ} (i₀ : ℝ) (a b : Fin (n - 1) → ℝ) : Set (Fin n → ℝ) :=
  {s : Fin n → ℝ | (∀ h0 : 0 < n, i₀ < s ⟨0, h0⟩) ∧
    ∀ k : Fin (n - 1),
      a k * (s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2) <
          s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ ∧
        s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ <
          b k * (s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2)}

/-- Set-comprehension unfolding of `Real.kamkeDomain` at $(i_0, a, b)$. -/
lemma kamkeDomain_def {n : ℕ} (i₀ : ℝ) (a b : Fin (n - 1) → ℝ) :
    kamkeDomain i₀ a b =
      {s : Fin n → ℝ | (∀ h0 : 0 < n, i₀ < s ⟨0, h0⟩) ∧
        ∀ k : Fin (n - 1),
          a k * (s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2) <
              s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ ∧
            s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ <
              b k *
                (s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2)} :=
  rfl

/-- Membership characterization for `Real.kamkeDomain` in $0$-indexed coordinates on
$\mathrm{Fin}\,n$. -/
@[grind =]
lemma mem_kamkeDomain_iff {n : ℕ} (i₀ : ℝ) (a b : Fin (n - 1) → ℝ) (s : Fin n → ℝ) :
    s ∈ kamkeDomain i₀ a b ↔
      (∀ h0 : 0 < n, i₀ < s ⟨0, h0⟩) ∧
        ∀ k : Fin (n - 1),
          a k * (s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2) <
              s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ ∧
            s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ <
              b k *
                (s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2) :=
  Iff.rfl

/-- If $i_0 \ge 0$ and $a_k > 0$ for all $k \in \mathrm{Fin}(n - 1)$, then every point
$s \in U(i_0, a, b)$ in `Real.kamkeDomain` has strictly positive coordinates $s_\nu > 0$ for all
$\nu \in \mathrm{Fin}\,n$. -/
theorem pos_of_mem_kamkeDomain {n : ℕ} {i₀ : ℝ} {a b : Fin (n - 1) → ℝ}
    (hi₀ : 0 ≤ i₀) (ha : ∀ k : Fin (n - 1), 0 < a k)
    {s : Fin n → ℝ} (hs : s ∈ kamkeDomain i₀ a b) (ν : Fin n) :
    0 < s ν := by
  have h0 : 0 < n := Nat.zero_lt_of_lt ν.isLt
  have hs0 : 0 < s ⟨0, h0⟩ := lt_of_le_of_lt hi₀ (hs.1 h0)
  by_cases hν : 0 < ν.val
  · let k : Fin (n - 1) :=
      ⟨ν.val - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt hν) ν.isLt⟩
    have hlow := (hs.2 k).1
    have hmul : 0 < a k *
        (s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2) :=
      mul_pos (ha k) (pow_pos hs0 _)
    have hk_eq : (⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin n) = ν :=
      Fin.ext (Nat.sub_add_cancel hν)
    rw [hk_eq] at hlow
    exact lt_trans hmul hlow
  · have hν0 : ν = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_not_pos hν)
    rw [hν0]
    exact hs0

/-- If $i_0 \ge 0$ and $a_k > 0$ for all $k \in \mathrm{Fin}(n - 1)$, then `Real.kamkeDomain` at
$(i_0, a, b)$ is contained in the nonnegative orthant $\mathbb{R}_{\ge 0}^n$. -/
theorem kamkeDomain_subset_nonnegOrthant {n : ℕ} {i₀ : ℝ} {a b : Fin (n - 1) → ℝ}
    (hi₀ : 0 ≤ i₀) (ha : ∀ k : Fin (n - 1), 0 < a k) :
    kamkeDomain i₀ a b ⊆ {s : Fin n → ℝ | ∀ ν : Fin n, 0 ≤ s ν} :=
  fun _ hs ν ↦ le_of_lt (pos_of_mem_kamkeDomain hi₀ ha hs ν)

/-- For every dimension $n \in \mathbb{N}$, threshold $i_0 \in \mathbb{R}$, and bound vectors
$a, b : \mathrm{Fin}(n - 1) \to \mathbb{R}$, the Kamke ratio cone `Real.kamkeDomain` at
$(i_0, a, b)$ is an open subset of $\mathbb{R}^n$. -/
theorem isOpen_kamkeDomain {n : ℕ} (i₀ : ℝ) (a b : Fin (n - 1) → ℝ) :
    IsOpen (kamkeDomain i₀ a b) := by
  have heq : kamkeDomain i₀ a b =
      (⋂ h0 : 0 < n, {s : Fin n → ℝ | i₀ < s ⟨0, h0⟩}) ∩
        ⋂ k : Fin (n - 1),
          {s : Fin n → ℝ |
              a k * (s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2) <
                s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩} ∩
            {s : Fin n → ℝ |
              s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ <
                b k *
                  (s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2)} := by
    ext s
    simp [kamkeDomain, forall_and]
  rw [heq]
  refine IsOpen.inter
    (isOpen_iInter_of_finite fun h0 ↦ isOpen_lt continuous_const (continuous_apply _))
    (isOpen_iInter_of_finite fun k ↦ IsOpen.inter ?_ ?_)
  · exact isOpen_lt (continuous_const.mul ((continuous_apply _).pow _)) (continuous_apply _)
  · exact isOpen_lt (continuous_apply _) (continuous_const.mul ((continuous_apply _).pow _))

/-- Weighted homogeneous scaling of `Real.kamkeDomain`: if $s \in U(i_0, a, b)$, $c > 0$, and
$i_0 < c s_0$ (when $n > 0$), then the weighted dilation $\nu \mapsto c^{\nu + 1} s_\nu$ also
belongs to `Real.kamkeDomain` at $(i_0, a, b)$. -/
theorem scale_mem_kamkeDomain_of_pos {n : ℕ} {i₀ : ℝ} {a b : Fin (n - 1) → ℝ}
    {s : Fin n → ℝ} (hs : s ∈ kamkeDomain i₀ a b) {c : ℝ} (hc : 0 < c)
    (hc0 : ∀ h0 : 0 < n, i₀ < c * s ⟨0, h0⟩) :
    (fun ν : Fin n ↦ c ^ (ν.val + 1) * s ν) ∈ kamkeDomain i₀ a b := by
  refine ⟨fun h0 ↦ by simpa using hc0 h0, fun k ↦ ?_⟩
  have hpow : 0 < c ^ (k.val + 2) := pow_pos hc _
  have hlow := mul_lt_mul_of_pos_left (hs.2 k).1 hpow
  have hhigh := mul_lt_mul_of_pos_left (hs.2 k).2 hpow
  constructor
  · calc
      a k *
          (c ^ ((0 : ℕ) + 1) *
            s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2) =
        c ^ (k.val + 2) *
          (a k *
            (s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2)) := by
        ring
      _ < c ^ (k.val + 2) * s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := hlow
  · calc
      c ^ (k.val + 2) * s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ <
        c ^ (k.val + 2) *
          (b k *
            (s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2)) := hhigh
      _ = b k *
            (c ^ ((0 : ℕ) + 1) *
              s ⟨0, Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)⟩) ^ (k.val + 2) := by
          ring

/-- Weighted cone-scaling invariance: if $i_0 \ge 0$, $c \ge 1$, and $s \in U(i_0, a, b)$, then
$(\nu \mapsto c^{\nu + 1} s_\nu)$ belongs to `Real.kamkeDomain` at $(i_0, a, b)$. -/
theorem scale_mem_kamkeDomain {n : ℕ} {i₀ : ℝ} {a b : Fin (n - 1) → ℝ}
    (hi₀ : 0 ≤ i₀) {s : Fin n → ℝ} (hs : s ∈ kamkeDomain i₀ a b) {c : ℝ} (hc : 1 ≤ c) :
    (fun ν : Fin n ↦ c ^ (ν.val + 1) * s ν) ∈ kamkeDomain i₀ a b := by
  refine scale_mem_kamkeDomain_of_pos hs (by linarith) fun h0 ↦ ?_
  have hs0 : 0 < s ⟨0, h0⟩ := lt_of_le_of_lt hi₀ (hs.1 h0)
  have h1 : s ⟨0, h0⟩ ≤ c * s ⟨0, h0⟩ := le_mul_of_one_le_left hs0.le hc
  exact lt_of_lt_of_le (hs.1 h0) h1

/-- Concrete $n = 2$ membership witness where the ratio constraint is active:
$(2, 6)$ belongs to `Real.kamkeDomain` at $i_0 = 1$, $a_0 = 1$, $b_0 = 2$ since $1 < 2$ and
$1 \cdot 2^2 = 4 < 6 < 8 = 2 \cdot 2^2$. -/
theorem mem_kamkeDomain_two :
    ![(2 : ℝ), 6] ∈ kamkeDomain (n := 2) 1 (fun _ ↦ 1) (fun _ ↦ 2) := by
  rw [mem_kamkeDomain_iff]
  refine ⟨fun _ ↦ by norm_num, fun k ↦ ?_⟩
  fin_cases k
  norm_num

/-- Concrete $n = 2$ non-membership witness with $s_0 > i_0$ violating the active ratio bound:
$(2, 3)$ does not belong to `Real.kamkeDomain` at $i_0 = 1$, $a_0 = 1$, $b_0 = 2$ since
$3 < 1 \cdot 2^2 = 4$. -/
theorem not_mem_kamkeDomain_two :
    ![(2 : ℝ), 3] ∉ kamkeDomain (n := 2) 1 (fun _ ↦ 1) (fun _ ↦ 2) := by
  rw [mem_kamkeDomain_iff]
  rintro ⟨_, hratio⟩
  have h0 := (hratio ⟨0, by decide⟩).1
  norm_num at h0

/-- Concrete simultaneous Newton power-sum witness in dimension $n = 2$: the power-sum vector
$S_2(1, 2) = (3, 5)$ belongs to `Real.kamkeDomain` for $i_0 = 2$, $a_0 = 1 / 2$, $b_0 = 1$, since
$2 < 3$ and $\frac{1}{2} \cdot 3^2 = \frac{9}{2} < 5 < 9 = 1 \cdot 3^2$. -/
theorem cast_newtonPowerSumMap_two_mem_kamkeDomain :
    (fun ν : Fin 2 ↦ (↑(Pi.newtonPowerSumMap 2 (![1, 2] : Fin 2 → ℕ) ν) : ℝ)) ∈
      kamkeDomain (n := 2) 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) := by
  have h0 : Pi.newtonPowerSumMap 2 (![1, 2] : Fin 2 → ℕ) 0 = 3 := by decide
  have h1 : Pi.newtonPowerSumMap 2 (![1, 2] : Fin 2 → ℕ) 1 = 5 := by decide
  rw [mem_kamkeDomain_iff]
  refine ⟨fun _ ↦ ?_, fun k ↦ ?_⟩
  · simp only [Fin.zero_eta, h0]
    norm_num
  · fin_cases k
    simp only [Fin.zero_eta, Nat.zero_add, Fin.mk_one, h0, h1]
    norm_num

end KamkeDomain

section KamkePowerSumScaling

variable {ι : Type*} [Fintype ι]

/-- If $i_0 \ge 0$ and the real `Pi.newtonPowerSumMap` of $x : \iota \to \mathbb{R}$ belongs to
`Real.kamkeDomain` at $(i_0, a, b)$, then for every real scalar $c \ge 1$ the scaled power-sum
vector `Pi.newtonPowerSumMap` at $(n, c \cdot x)$ also belongs to `Real.kamkeDomain` at
$(i_0, a, b)$. -/
theorem newtonPowerSumMap_mul_mem_kamkeDomain
    {n : ℕ} {i₀ : ℝ} {a b : Fin (n - 1) → ℝ} (hi₀ : 0 ≤ i₀) {x : ι → ℝ}
    (hx : Pi.newtonPowerSumMap n x ∈ kamkeDomain i₀ a b) {c : ℝ} (hc : 1 ≤ c) :
    Pi.newtonPowerSumMap n (fun κ ↦ c * x κ) ∈ kamkeDomain i₀ a b := by
  convert scale_mem_kamkeDomain hi₀ hx hc using 1
  ext ν
  exact Pi.newtonPowerSumMap_mul n c x ν

/-- If $i_0 \ge 0$ and the real cast of a natural-number `Pi.newtonPowerSumMap` at $(n, x)$ belongs
to `Real.kamkeDomain` at $(i_0, a, b)$, then for every natural number $c \ge 1$ the real cast of
`Pi.newtonPowerSumMap` at $(n, c \cdot x)$ also belongs to `Real.kamkeDomain` at $(i_0, a, b)$. -/
theorem natCast_newtonPowerSumMap_mul_mem_kamkeDomain
    {n : ℕ} {i₀ : ℝ} {a b : Fin (n - 1) → ℝ} (hi₀ : 0 ≤ i₀) {x : ι → ℕ}
    (hx : (fun ν : Fin n ↦ (↑(Pi.newtonPowerSumMap n x ν) : ℝ)) ∈ kamkeDomain i₀ a b) {c : ℕ}
    (hc : 1 ≤ c) :
    (fun ν : Fin n ↦ (↑(Pi.newtonPowerSumMap n (fun κ ↦ c * x κ) ν) : ℝ)) ∈
      kamkeDomain i₀ a b := by
  have hx_real : Pi.newtonPowerSumMap n (fun κ ↦ (x κ : ℝ)) ∈ kamkeDomain i₀ a b := by
    convert hx using 1
    ext ν
    exact (Pi.natCast_newtonPowerSumMap n x ν).symm
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc
  convert newtonPowerSumMap_mul_mem_kamkeDomain hi₀ hx_real hc_real using 1
  ext ν
  rw [Pi.natCast_newtonPowerSumMap]
  simp [Nat.cast_mul]

/-- If $i_0 \ge 0$ and the real cast of an integer `Pi.newtonPowerSumMap` at $(n, x)$ belongs to
`Real.kamkeDomain` at $(i_0, a, b)$, then for every integer $c \ge 1$ the real cast of
`Pi.newtonPowerSumMap` at $(n, c \cdot x)$ also belongs to `Real.kamkeDomain` at $(i_0, a, b)$. -/
theorem intCast_newtonPowerSumMap_mul_mem_kamkeDomain
    {n : ℕ} {i₀ : ℝ} {a b : Fin (n - 1) → ℝ} (hi₀ : 0 ≤ i₀) {x : ι → ℤ}
    (hx : (fun ν : Fin n ↦ (↑(Pi.newtonPowerSumMap n x ν) : ℝ)) ∈ kamkeDomain i₀ a b) {c : ℤ}
    (hc : 1 ≤ c) :
    (fun ν : Fin n ↦ (↑(Pi.newtonPowerSumMap n (fun κ ↦ c * x κ) ν) : ℝ)) ∈
      kamkeDomain i₀ a b := by
  have hx_real : Pi.newtonPowerSumMap n (fun κ ↦ (x κ : ℝ)) ∈ kamkeDomain i₀ a b := by
    convert hx using 1
    ext ν
    exact (Pi.intCast_newtonPowerSumMap n x ν).symm
  have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  convert newtonPowerSumMap_mul_mem_kamkeDomain hi₀ hx_real hc_real using 1
  ext ν
  rw [Pi.intCast_newtonPowerSumMap]
  simp [Int.cast_mul]

end KamkePowerSumScaling

section KamkePolyDefs

/-- For a threshold $i_0 \in \mathbb{R}$ and $t : \mathrm{Fin}\,d \to \mathbb{R}$, the affine
linear Kamke radius $R_{i_0}(t) := i_0 + 1 + \sum_{k \in \mathrm{Fin}\,d} t_k$. -/
def kamkeRadius {d : ℕ} (i₀ : ℝ) (t : Fin d → ℝ) : ℝ :=
  i₀ + 1 + ∑ k : Fin d, t k

/-- Function-level unfolding of `Real.kamkeRadius` at $i_0$. -/
lemma kamkeRadius_def {d : ℕ} (i₀ : ℝ) :
    kamkeRadius (d := d) i₀ = fun t ↦ i₀ + 1 + ∑ k : Fin d, t k :=
  rfl

/-- Pointwise evaluation of `Real.kamkeRadius` at $(i_0, t)$. -/
@[simp, grind =]
lemma kamkeRadius_apply {d : ℕ} (i₀ : ℝ) (t : Fin d → ℝ) :
    kamkeRadius i₀ t = i₀ + 1 + ∑ k : Fin d, t k :=
  rfl

private lemma lt_kamkeRadius_of_nonneg {d : ℕ} (i₀ : ℝ) {t : Fin d → ℝ}
    (ht : ∀ i : Fin d, 0 ≤ t i) :
    i₀ < kamkeRadius i₀ t := by
  have hsum : 0 ≤ ∑ k : Fin d, t k := Finset.sum_nonneg fun k _ ↦ ht k
  simp only [kamkeRadius_apply]
  linarith

/-- The explicit polynomial map $q_{i_0, a, b} : \mathbb{R}^d \to \mathbb{R}^d$ into
`Real.kamkeDomain` at $(i_0, a, b)$, defined by $q_{i_0, a, b}(t)_0 = R_{i_0}(t)$ and
$q_{i_0, a, b}(t)_{k+1} = \frac{1}{2}(a_k + b_k) R_{i_0}(t)^{k+2} +
\frac{1}{2}(b_k - a_k) t_{k+1}^{k+2}$ for $0 \le k < d - 1$. -/
noncomputable def kamkePolyMap {d : ℕ} (i₀ : ℝ) (a b : Fin (d - 1) → ℝ)
    (t : Fin d → ℝ) : Fin d → ℝ :=
  fun ν ↦
    if hν : ν.val = 0 then
      kamkeRadius i₀ t
    else
      let k : Fin (d - 1) :=
        ⟨ν.val - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hν)) ν.isLt⟩
      ((a k + b k) / 2) * (kamkeRadius i₀ t) ^ (ν.val + 1) +
        ((b k - a k) / 2) * (t ν) ^ (ν.val + 1)

/-- Function-level unfolding of `Real.kamkePolyMap` at $(i_0, a, b, t)$. -/
lemma kamkePolyMap_def {d : ℕ} (i₀ : ℝ) (a b : Fin (d - 1) → ℝ) (t : Fin d → ℝ) :
    kamkePolyMap i₀ a b t = fun ν ↦
      if hν : ν.val = 0 then
        kamkeRadius i₀ t
      else
        let k : Fin (d - 1) :=
          ⟨ν.val - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hν)) ν.isLt⟩
        ((a k + b k) / 2) * (kamkeRadius i₀ t) ^ (ν.val + 1) +
          ((b k - a k) / 2) * (t ν) ^ (ν.val + 1) :=
  rfl

/-- Initial-coordinate evaluation of `Real.kamkePolyMap` when $\nu = 0$. -/
@[simp, grind =]
lemma kamkePolyMap_of_val_eq_zero {d : ℕ} (i₀ : ℝ) (a b : Fin (d - 1) → ℝ) (t : Fin d → ℝ)
    {ν : Fin d} (hν : ν.val = 0) :
    kamkePolyMap i₀ a b t ν = kamkeRadius i₀ t := by
  simp [kamkePolyMap, hν]

/-- Successor-coordinate evaluation of `Real.kamkePolyMap` at index $k + 1$ for
$k \in \mathrm{Fin}(d - 1)$. -/
@[simp, grind =]
lemma kamkePolyMap_succ {d : ℕ} (i₀ : ℝ) (a b : Fin (d - 1) → ℝ) (t : Fin d → ℝ)
    (k : Fin (d - 1)) :
    kamkePolyMap i₀ a b t ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ =
      ((a k + b k) / 2) * (kamkeRadius i₀ t) ^ (k.val + 2) +
        ((b k - a k) / 2) *
          (t ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) ^ (k.val + 2) := by
  simp [kamkePolyMap]

end KamkePolyDefs

end Real

namespace MvPolynomial

section PsumBridge

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- Evaluating the symmetric power-sum multivariable polynomial `MvPolynomial.psum` of degree
$\nu + 1$ at $x : \iota \to R$ agrees with the $\nu$-th coordinate of `Pi.newtonPowerSumMap`. -/
theorem eval_psum_eq_newtonPowerSumMap (n : ℕ) (x : ι → R) (ν : Fin n) :
    MvPolynomial.eval x (MvPolynomial.psum ι R (ν.val + 1)) = Pi.newtonPowerSumMap n x ν := by
  simp [MvPolynomial.psum]

end PsumBridge

section KamkeMvPoly

/-- The linear multivariable polynomial $(i_0 + 1) + \sum_{k \in \mathrm{Fin}\,d} X_k$ in
$\mathbb{R}[X_0, \dots, X_{d-1}]$ representing `Real.kamkeRadius` at $i_0$. -/
noncomputable def kamkeRadiusMvPoly (d : ℕ) (i₀ : ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (i₀ + 1) + ∑ k : Fin d, MvPolynomial.X k

/-- Unfolding formula for `MvPolynomial.kamkeRadiusMvPoly` at $(d, i_0)$. -/
lemma kamkeRadiusMvPoly_def (d : ℕ) (i₀ : ℝ) :
    kamkeRadiusMvPoly d i₀ = MvPolynomial.C (i₀ + 1) + ∑ k : Fin d, MvPolynomial.X k :=
  rfl

/-- Evaluating `MvPolynomial.kamkeRadiusMvPoly` at $(d, i_0)$ and $t \in \mathbb{R}^d$ yields
`Real.kamkeRadius` at $(i_0, t)$. -/
@[simp, grind =]
lemma eval_kamkeRadiusMvPoly {d : ℕ} (i₀ : ℝ) (t : Fin d → ℝ) :
    MvPolynomial.eval t (kamkeRadiusMvPoly d i₀) = Real.kamkeRadius i₀ t := by
  simp [kamkeRadiusMvPoly]

/-- The family of multivariable polynomials $\varphi_\nu \in \mathbb{R}[X_0, \dots, X_{d-1}]$
representing the coordinates of `Real.kamkePolyMap` at $(i_0, a, b)$. -/
noncomputable def kamkeMvPoly {d : ℕ} (i₀ : ℝ) (a b : Fin (d - 1) → ℝ)
    (ν : Fin d) : MvPolynomial (Fin d) ℝ :=
  if hν : ν.val = 0 then
    kamkeRadiusMvPoly d i₀
  else
    let k : Fin (d - 1) :=
      ⟨ν.val - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hν)) ν.isLt⟩
    MvPolynomial.C ((a k + b k) / 2) * (kamkeRadiusMvPoly d i₀) ^ (ν.val + 1) +
      MvPolynomial.C ((b k - a k) / 2) * (MvPolynomial.X ν) ^ (ν.val + 1)

/-- Coordinate-level unfolding of `MvPolynomial.kamkeMvPoly` at $(i_0, a, b, \nu)$. -/
lemma kamkeMvPoly_def {d : ℕ} (i₀ : ℝ) (a b : Fin (d - 1) → ℝ) (ν : Fin d) :
    kamkeMvPoly i₀ a b ν =
      if hν : ν.val = 0 then
        kamkeRadiusMvPoly d i₀
      else
        let k : Fin (d - 1) :=
          ⟨ν.val - 1, Nat.sub_lt_sub_right (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hν)) ν.isLt⟩
        MvPolynomial.C ((a k + b k) / 2) * (kamkeRadiusMvPoly d i₀) ^ (ν.val + 1) +
          MvPolynomial.C ((b k - a k) / 2) * (MvPolynomial.X ν) ^ (ν.val + 1) :=
  rfl

/-- Initial-coordinate evaluation of `MvPolynomial.kamkeMvPoly` when $\nu = 0$. -/
@[simp, grind =]
lemma kamkeMvPoly_of_val_eq_zero {d : ℕ} (i₀ : ℝ) (a b : Fin (d - 1) → ℝ)
    {ν : Fin d} (hν : ν.val = 0) :
    kamkeMvPoly i₀ a b ν = kamkeRadiusMvPoly d i₀ := by
  simp [kamkeMvPoly, hν]

/-- Successor-coordinate evaluation of `MvPolynomial.kamkeMvPoly` at index $k + 1$ for
$k \in \mathrm{Fin}(d - 1)$. -/
@[simp, grind =]
lemma kamkeMvPoly_succ {d : ℕ} (i₀ : ℝ) (a b : Fin (d - 1) → ℝ) (k : Fin (d - 1)) :
    kamkeMvPoly i₀ a b ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ =
      MvPolynomial.C ((a k + b k) / 2) * (kamkeRadiusMvPoly d i₀) ^ (k.val + 2) +
        MvPolynomial.C ((b k - a k) / 2) *
          (MvPolynomial.X ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩) ^ (k.val + 2) := by
  simp [kamkeMvPoly]

/-- Evaluating `MvPolynomial.kamkeMvPoly` at $(i_0, a, b, \nu)$ and $t \in \mathbb{R}^d$ yields
`Real.kamkePolyMap` at $(i_0, a, b, t, \nu)$. -/
@[simp, grind =]
lemma eval_kamkeMvPoly {d : ℕ} (i₀ : ℝ) (a b : Fin (d - 1) → ℝ) (t : Fin d → ℝ) (ν : Fin d) :
    MvPolynomial.eval t (kamkeMvPoly i₀ a b ν) = Real.kamkePolyMap i₀ a b t ν := by
  by_cases hν : ν.val = 0 <;> simp [kamkeMvPoly, Real.kamkePolyMap, hν]

end KamkeMvPoly

end MvPolynomial

namespace Real

section KamkePolyTheorems

/-- Every coordinate of `Real.kamkePolyMap` at $(i_0, a, b)$ is given by evaluating a multivariable
polynomial in `MvPolynomial` over $\mathbb{R}$. -/
theorem exists_mvPolynomial_kamkePolyMap {d : ℕ} (i₀ : ℝ) (a b : Fin (d - 1) → ℝ) :
    ∃ φ : Fin d → MvPolynomial (Fin d) ℝ,
      ∀ t : Fin d → ℝ, kamkePolyMap i₀ a b t = fun i ↦ MvPolynomial.eval t (φ i) :=
  ⟨MvPolynomial.kamkeMvPoly i₀ a b,
    fun t ↦ by ext i; exact (MvPolynomial.eval_kamkeMvPoly i₀ a b t i).symm⟩

/-- For every dimension $d \in \mathbb{N}$ and threshold $i_0 \in \mathbb{R}$, the affine linear
radius function `Real.kamkeRadius` at $i_0$ is continuous on $\mathbb{R}^d$. -/
@[continuity, fun_prop]
theorem continuous_kamkeRadius {d : ℕ} (i₀ : ℝ) :
    Continuous (kamkeRadius (d := d) i₀) :=
  (continuous_const.add continuous_const).add
    (continuous_finsetSum _ fun k _ ↦ continuous_apply k)

/-- For every dimension $d \in \mathbb{N}$, threshold $i_0 \in \mathbb{R}$, and bound vectors
$a, b : \mathrm{Fin}(d - 1) \to \mathbb{R}$, the polynomial map `Real.kamkePolyMap` at
$(i_0, a, b)$ is continuous on $\mathbb{R}^d$. -/
@[continuity, fun_prop]
theorem continuous_kamkePolyMap {d : ℕ} (i₀ : ℝ) (a b : Fin (d - 1) → ℝ) :
    Continuous (kamkePolyMap i₀ a b) := by
  have hR : Continuous (kamkeRadius (d := d) i₀) := continuous_kamkeRadius i₀
  refine continuous_pi fun ν ↦ ?_
  by_cases hν : ν.val = 0
  · simp only [kamkePolyMap, hν, ↓reduceDIte]
    exact hR
  · simp only [kamkePolyMap, hν, ↓reduceDIte]
    exact (continuous_const.mul (hR.pow _)).add
      (continuous_const.mul ((continuous_apply ν).pow _))

/-- If $i_0 > -1$ and $a_k < b_k$ for all $k \in \mathrm{Fin}(d - 1)$, then `Real.kamkePolyMap` at
$(i_0, a, b)$ maps every point $t \in \mathbb{R}_{\ge 0}^d$ into `Real.kamkeDomain` at
$(i_0, a, b)$. -/
theorem kamkePolyMap_mem_kamkeDomain {d : ℕ} {i₀ : ℝ} {a b : Fin (d - 1) → ℝ}
    (hi₀ : -1 < i₀) (hab : ∀ k : Fin (d - 1), a k < b k)
    {t : Fin d → ℝ} (ht : ∀ i : Fin d, 0 ≤ t i) :
    kamkePolyMap i₀ a b t ∈ kamkeDomain i₀ a b := by
  refine ⟨fun h0 ↦ ?_, fun k ↦ ?_⟩
  · rw [kamkePolyMap_of_val_eq_zero i₀ a b t rfl]
    exact lt_kamkeRadius_of_nonneg i₀ ht
  · set ν : Fin d := ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
    rw [kamkePolyMap_succ i₀ a b t k, kamkePolyMap_of_val_eq_zero i₀ a b t rfl]
    have hsum : 0 ≤ ∑ j : Fin d, t j := Finset.sum_nonneg fun j _ ↦ ht j
    have hR_pos : 0 < kamkeRadius i₀ t := by
      simp only [kamkeRadius_apply]
      linarith
    have hpow_R_pos : 0 < (kamkeRadius i₀ t) ^ (k.val + 2) := pow_pos hR_pos _
    have ht_nonneg : 0 ≤ (t ν) ^ (k.val + 2) := pow_nonneg (ht ν) _
    have hcoord_lt : t ν < kamkeRadius i₀ t := by
      have hle : t ν ≤ ∑ j : Fin d, t j :=
        Finset.single_le_sum (fun j _ ↦ ht j) (Finset.mem_univ ν)
      simp only [kamkeRadius_apply]
      linarith
    have ht_lt_R : (t ν) ^ (k.val + 2) < (kamkeRadius i₀ t) ^ (k.val + 2) :=
      (pow_lt_pow_iff_left₀ (ht ν) (le_of_lt hR_pos) (by omega)).mpr hcoord_lt
    have hk : a k < b k := hab k
    exact ⟨by nlinarith, by nlinarith⟩

/-- If $i_0 > -1$ and $a_k < b_k$ for all $k \in \mathrm{Fin}(d - 1)$, then the image of the
nonnegative orthant $\mathbb{R}_{\ge 0}^d$ under `Real.kamkePolyMap` at $(i_0, a, b)$ is contained
in `Real.kamkeDomain` at $(i_0, a, b)$. -/
theorem image_kamkePolyMap_subset_kamkeDomain {d : ℕ} {i₀ : ℝ} {a b : Fin (d - 1) → ℝ}
    (hi₀ : -1 < i₀) (hab : ∀ k : Fin (d - 1), a k < b k) :
    kamkePolyMap i₀ a b '' {t : Fin d → ℝ | ∀ i : Fin d, 0 ≤ t i} ⊆ kamkeDomain i₀ a b := by
  rintro _ ⟨t, ht, rfl⟩
  exact kamkePolyMap_mem_kamkeDomain hi₀ hab ht

/-- If $i_0 > -1$ and $a_k < b_k$ for all $k \in \mathrm{Fin}(d - 1)$, then the Kamke ratio cone
`Real.kamkeDomain` at $(i_0, a, b)$ is nonempty. -/
theorem nonempty_kamkeDomain {d : ℕ} {i₀ : ℝ} {a b : Fin (d - 1) → ℝ}
    (hi₀ : -1 < i₀) (hab : ∀ k : Fin (d - 1), a k < b k) :
    (kamkeDomain i₀ a b).Nonempty :=
  ⟨kamkePolyMap i₀ a b 0, kamkePolyMap_mem_kamkeDomain hi₀ hab fun _ ↦ le_rfl⟩

/-- For any dimension $d \in \mathbb{N}$, threshold $i_0 \ge 0$, and bound vectors
$a, b : \mathrm{Fin}(d - 1) \to \mathbb{R}$, the Kamke ratio cone `Real.kamkeDomain` at
$(i_0, a, b)$ is nonempty if and only if $a_k < b_k$ for every $k \in \mathrm{Fin}(d - 1)$. -/
theorem kamkeDomain_nonempty_iff {d : ℕ} {i₀ : ℝ} (hi₀ : 0 ≤ i₀) (a b : Fin (d - 1) → ℝ) :
    (kamkeDomain i₀ a b).Nonempty ↔ ∀ k : Fin (d - 1), a k < b k := by
  constructor
  · rintro ⟨s, hs⟩ k
    have h0 : 0 < d := Nat.zero_lt_of_lt (Nat.add_lt_of_lt_sub k.isLt)
    have hs0 : 0 < s ⟨0, h0⟩ := lt_of_le_of_lt hi₀ (hs.1 h0)
    have hpow : 0 < (s ⟨0, h0⟩) ^ (k.val + 2) := pow_pos hs0 _
    exact lt_of_mul_lt_mul_right ((hs.2 k).1.trans (hs.2 k).2) hpow.le
  · intro hab
    exact nonempty_kamkeDomain (by linarith) hab

end KamkePolyTheorems

end Real
