module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Tensor Matrix Algebra and $\mathfrak{sl}_2$ Purity for Nilpotent Jordan Blocks

Under standard Lean axioms, linear algebra module providing:
- explicit Kronecker/tensor product (`tensorMatrixProd`) and tensor sum (`tensorMatrixSum`)
  of $m$ matrices in $M_n(K)$ indexed by `Fin m → Fin n`, together with multiplicativity,
  trace, transpose, inverse, and product-rule identities;
- the standard lower-shift Jordan block `jordanShiftMatrix K n` ($G_0 e_j = e_{j+1}$) and
  its $m$-fold tensor sum `tensorJordanOp K n m`;
- the explicit $\mathfrak{sl}_2$-triple $(X, H, Y)$ on $K^{\mathrm{Fin}\, m \to \mathrm{Fin}\, n}$
  with $X = G_{0, m}$ proving that every vector in $\ker(G_{0, 2k})$ lies in total weight
  $\ge k(n - 1)$ and every vector in $\ker(G_{0, 2k}^T)$ lies in total weight $\le k(n - 1)$;
- eigenvalue rigidity: if $A_r \in M_n(K)$ are lower-triangular with diagonal
  $(1, q, \dots, q^{n-1})$ and $B_r A_r = I$, then any eigenvalue $\mu$ of $\bigotimes_r A_r$ on
  $\ker(G_{0, 2k})$ has the form $q^{k(n-1) + s}$ ($s \in \mathbb{N}$), any eigenvalue $\nu$ of
  $(\bigotimes_r B_r)^T$ on $\ker(G_{0, 2k}^T)$ satisfies $\nu q^{k(n-1)} = q^{s'}$
  ($s' \in \mathbb{N}$), and hence if $\mu^{-1}$ also occurs on the dual kernel (and $q$ is not a
  root of unity), $\mu = q^{k(n-1)}$.
-/

@[expose] public section

namespace Dwork

open scoped BigOperators Matrix

section TensorMatrix

variable {K : Type*} [CommRing K]

/-- Kronecker / tensor product of `m` matrices of size `n × n`, indexed by `Fin m → Fin n`. -/
def tensorMatrixProd {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) K :=
  fun β α => ∏ r : Fin m, A r (β r) (α r)

/-- Tensor sum (Leibniz derivation operator) of `m` matrices of size `n × n`,
$\sum_{r=0}^{m-1} I \otimes \dots \otimes G_r \otimes \dots \otimes I$. -/
def tensorMatrixSum {n m : ℕ} (G : Fin m → Matrix (Fin n) (Fin n) K) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) K :=
  fun β α =>
    ∑ r : Fin m, G r (β r) (α r) *
      ∏ s ∈ Finset.univ.erase r, if β s = α s then (1 : K) else 0

@[simp]
lemma tensorMatrixProd_apply {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) K)
    (β α : Fin m → Fin n) :
    tensorMatrixProd A β α = ∏ r : Fin m, A r (β r) (α r) := rfl

@[simp]
lemma tensorMatrixSum_apply {n m : ℕ} (G : Fin m → Matrix (Fin n) (Fin n) K)
    (β α : Fin m → Fin n) :
    tensorMatrixSum G β α =
      ∑ r : Fin m, G r (β r) (α r) *
        ∏ s ∈ Finset.univ.erase r, if β s = α s then (1 : K) else 0 := rfl

@[simp]
lemma tensorMatrixProd_one {n m : ℕ} :
    tensorMatrixProd (fun _ : Fin m => (1 : Matrix (Fin n) (Fin n) K)) = 1 := by
  ext β α
  simp only [tensorMatrixProd_apply, Matrix.one_apply]
  by_cases h : β = α
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ r : Fin m, β r ≠ α r := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨r, hr⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)

lemma tensorMatrixProd_mul {n m : ℕ} (A B : Fin m → Matrix (Fin n) (Fin n) K) :
    tensorMatrixProd A * tensorMatrixProd B = tensorMatrixProd (fun r => A r * B r) := by
  ext β α
  simp only [Matrix.mul_apply, tensorMatrixProd_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma tensorMatrixProd_transpose {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) K) :
    (tensorMatrixProd A)ᵀ = tensorMatrixProd (fun r => (A r)ᵀ) := by
  ext β α
  simp [tensorMatrixProd]

lemma tensorMatrixSum_transpose {n m : ℕ} (G : Fin m → Matrix (Fin n) (Fin n) K) :
    (tensorMatrixSum G)ᵀ = tensorMatrixSum (fun r => (G r)ᵀ) := by
  ext β α
  simp only [Matrix.transpose_apply, tensorMatrixSum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  by_cases h : α s = β s
  · simp [h]
  · simp [h, Ne.symm h]

lemma trace_tensorMatrixProd {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) K) :
    Matrix.trace (tensorMatrixProd A) = ∏ r : Fin m, Matrix.trace (A r) := by
  simp only [Matrix.trace, Matrix.diag, tensorMatrixProd_apply]
  rw [Fintype.prod_sum]

lemma tensorMatrixProd_pow {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) K) (d : ℕ) :
    (tensorMatrixProd A) ^ d = tensorMatrixProd (fun r => (A r) ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ih, tensorMatrixProd_mul]
    simp_rw [pow_succ]

lemma tensorMatrixSum_mul_tensorMatrixProd {n m : ℕ}
    (G A : Fin m → Matrix (Fin n) (Fin n) K) :
    tensorMatrixSum G * tensorMatrixProd A =
      ∑ r : Fin m, tensorMatrixProd (Function.update A r (G r * A r)) := by
  ext β α
  simp only [Matrix.mul_apply, tensorMatrixSum_apply, tensorMatrixProd_apply, Matrix.sum_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hterm : ∀ γ : Fin m → Fin n,
      (G r (β r) (γ r) * ∏ s ∈ Finset.univ.erase r, if β s = γ s then (1 : K) else 0) *
        ∏ s : Fin m, A s (γ s) (α s) =
      if ∀ s ∈ Finset.univ.erase r, γ s = β s then
        (G r (β r) (γ r) * A r (γ r) (α r)) *
          ∏ s ∈ Finset.univ.erase r, A s (β s) (α s)
      else 0 := by
    intro γ
    by_cases hγ : ∀ s ∈ Finset.univ.erase r, γ s = β s
    · rw [ite_eq_left hγ]
      have h1 : (∏ s ∈ Finset.univ.erase r, if β s = γ s then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun s hs => by rw [ite_eq_left (hγ s hs).symm]
      rw [h1, mul_one, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      have h2 : (∏ s ∈ Finset.univ.erase r, A s (γ s) (α s)) =
          ∏ s ∈ Finset.univ.erase r, A s (β s) (α s) :=
        Finset.prod_congr rfl fun s hs => by rw [hγ s hs]
      rw [h2]; ring
    · rw [ite_eq_right hγ]
      push Not at hγ
      obtain ⟨s, hs, hne⟩ := hγ
      have h0 : (∏ t ∈ Finset.univ.erase r, if β t = γ t then (1 : K) else 0) = 0 :=
        Finset.prod_eq_zero hs (ite_eq_right (Ne.symm hne))
      rw [h0, mul_zero, zero_mul]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hbij :
      (Finset.univ.filter fun γ : Fin m → Fin n => ∀ s ∈ Finset.univ.erase r, γ s = β s).sum
        (fun γ => (G r (β r) (γ r) * A r (γ r) (α r)) *
          ∏ s ∈ Finset.univ.erase r, A s (β s) (α s)) =
      (Finset.univ : Finset (Fin n)).sum
        (fun k => (G r (β r) k * A r k (α r)) *
          ∏ s ∈ Finset.univ.erase r, A s (β s) (α s)) := by
    refine Finset.sum_nbij' (fun γ => γ r) (fun k => Function.update β r k)
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      intro s hs
      exact Function.update_of_ne hs.1 k β
    · intro γ hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hγ
      funext s
      by_cases hs : s = r
      · subst hs; simp
      · rw [Function.update_of_ne hs, hγ s ⟨hs, trivial⟩]
    · intro k _; simp
    · intro _ _; rfl
  rw [hbij, ← Finset.sum_mul, ← Matrix.mul_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  rw [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]

lemma tensorMatrixProd_mul_tensorMatrixSum {n m : ℕ}
    (A G : Fin m → Matrix (Fin n) (Fin n) K) :
    tensorMatrixProd A * tensorMatrixSum G =
      ∑ r : Fin m, tensorMatrixProd (Function.update A r (A r * G r)) := by
  have h := congrArg Matrix.transpose
    (tensorMatrixSum_mul_tensorMatrixProd (fun r => (G r)ᵀ) (fun r => (A r)ᵀ))
  rw [Matrix.transpose_mul, tensorMatrixProd_transpose, tensorMatrixSum_transpose,
    Matrix.transpose_sum] at h
  simp only [Matrix.transpose_transpose] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [tensorMatrixProd_transpose]
  congr 1
  funext s
  by_cases hs : s = r
  · subst hs; simp [Matrix.transpose_mul]
  · simp [Function.update_of_ne hs]

lemma tensorMatrixProd_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n m : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) R) :
    (tensorMatrixProd A).map f = tensorMatrixProd (fun r => (A r).map f) := by
  ext β α
  simp [tensorMatrixProd, map_prod]

lemma tensorMatrixSum_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n m : ℕ}
    (G : Fin m → Matrix (Fin n) (Fin n) R) :
    (tensorMatrixSum G).map f = tensorMatrixSum (fun r => (G r).map f) := by
  ext β α
  simp only [Matrix.map_apply, tensorMatrixSum_apply, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- Product rule for any derivation `D : K → K` applied entrywise to `tensorMatrixProd A`:
if `D(A_r) + c * G'_r * A_r = A_r * G_r` for every `r`, then the tensor product satisfies
`D(⨂ A_r) + c * (⨁ G'_r) * (⨂ A_r) = (⨂ A_r) * (⨁ G_r)`. -/
lemma tensorMatrixProd_ode_of_factor_ode {n m : ℕ} (D : K → K)
    (hD_mul : ∀ x y, D (x * y) = D x * y + x * D y)
    (hD_one : D 1 = 0)
    (c : K) (A G G' : Fin m → Matrix (Fin n) (Fin n) K)
    (hode : ∀ r : Fin m,
      (A r).map D + c • (G' r * A r) = A r * G r) :
    (tensorMatrixProd A).map D + c • (tensorMatrixSum G' * tensorMatrixProd A) =
      tensorMatrixProd A * tensorMatrixSum G := by
  have hD_prod : ∀ (s : Finset (Fin m)) (f : Fin m → K),
      D (∏ r ∈ s, f r) = ∑ r ∈ s, D (f r) * ∏ t ∈ s.erase r, f t := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp [hD_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, hD_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hra : r ≠ a := fun h => ha (h ▸ hr)
      rw [Finset.erase_insert_of_ne hra.symm, Finset.prod_insert (by simp [ha])]
      ring
  have hD_mat : (tensorMatrixProd A).map D =
      ∑ r : Fin m, tensorMatrixProd (Function.update A r ((A r).map D)) := by
    ext β α
    simp only [Matrix.map_apply, tensorMatrixProd_apply, Matrix.sum_apply]
    rw [hD_prod]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  have hadd_update : ∀ (r : Fin m) (X Y : Matrix (Fin n) (Fin n) K),
      tensorMatrixProd (Function.update A r X) + tensorMatrixProd (Function.update A r Y) =
        tensorMatrixProd (Function.update A r (X + Y)) := by
    intro r X Y
    ext β α
    simp only [Matrix.add_apply, tensorMatrixProd_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      Function.update_self, Function.update_self, Function.update_self, Matrix.add_apply]
    have heq1 : (∏ t ∈ Finset.univ.erase r, Function.update A r X t (β t) (α t)) =
        ∏ t ∈ Finset.univ.erase r, A t (β t) (α t) :=
      Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    have heq2 : (∏ t ∈ Finset.univ.erase r, Function.update A r Y t (β t) (α t)) =
        ∏ t ∈ Finset.univ.erase r, A t (β t) (α t) :=
      Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    have heq3 : (∏ t ∈ Finset.univ.erase r, Function.update A r (X + Y) t (β t) (α t)) =
        ∏ t ∈ Finset.univ.erase r, A t (β t) (α t) :=
      Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    rw [heq1, heq2, heq3, add_mul]
  have hsmul_update : ∀ (r : Fin m) (X : Matrix (Fin n) (Fin n) K),
      c • tensorMatrixProd (Function.update A r X) =
        tensorMatrixProd (Function.update A r (c • X)) := by
    intro r X
    ext β α
    simp only [Matrix.smul_apply, smul_eq_mul, tensorMatrixProd_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      Function.update_self, Function.update_self, Matrix.smul_apply, smul_eq_mul]
    have heq : (∏ t ∈ Finset.univ.erase r, Function.update A r (c • X) t (β t) (α t)) =
        ∏ t ∈ Finset.univ.erase r, Function.update A r X t (β t) (α t) :=
      Finset.prod_congr rfl fun t ht => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ht),
          Function.update_of_ne (Finset.ne_of_mem_erase ht)]
    rw [heq, mul_assoc]
  rw [hD_mat, tensorMatrixSum_mul_tensorMatrixProd, tensorMatrixProd_mul_tensorMatrixSum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hsmul_update, hadd_update, hode r]

end TensorMatrix

section Sl2Purity

/-- Standard lower-shift nilpotent Jordan block $G_0 \in M_n(K)$ with
$(G_0)_{i, j} = \delta_{i, j+1}$. -/
def jordanShiftMatrix (K : Type*) [Semiring K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i.val = j.val + 1 then 1 else 0

/-- $m$-fold tensor sum
$G_{0, m} = \sum_{r=0}^{m-1} I \otimes \dots \otimes G_0 \otimes \dots \otimes I$. -/
def tensorJordanOp (K : Type*) [CommRing K] (n m : ℕ) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) K :=
  tensorMatrixSum (fun _ : Fin m => jordanShiftMatrix K n)

/-- Total weight $w(\alpha) = \sum_{r = 0}^{m - 1} \alpha(r) \in \mathbb{N}$ of a multi-index. -/
def tupleWeight {n m : ℕ} (α : Fin m → Fin n) : ℕ :=
  ∑ r : Fin m, (α r).val

@[simp]
lemma jordanShiftMatrix_apply (K : Type*) [Semiring K] (n : ℕ) (i j : Fin n) :
    jordanShiftMatrix K n i j = if i.val = j.val + 1 then 1 else 0 := rfl

@[simp]
lemma tupleWeight_le {n m : ℕ} (α : Fin m → Fin n) :
    tupleWeight α ≤ m * (n - 1) := by
  have h : ∀ r : Fin m, (α r).val ≤ n - 1 := fun r => Nat.le_sub_one_of_lt (α r).isLt
  calc
    tupleWeight α = ∑ r : Fin m, (α r).val := rfl
    _ ≤ ∑ _ : Fin m, (n - 1) := Finset.sum_le_sum fun r _ => h r
    _ = m * (n - 1) := by simp

/-- Raising partner $Y_0$ of `jordanShiftMatrix K n` in the standard $\mathfrak{sl}_2$-triple
$(X_0, H_0, Y_0)$ on $K^n$: $(Y_0)_{i, j} = j (n - j) \delta_{i + 1, j}$. -/
private def jordanPartnerMatrix (K : Type*) [CommRing K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i.val + 1 = j.val then ((j.val * (n - j.val) : ℕ) : K) else 0

/-- Cartan matrix $H_0 = \mathrm{diag}(2 j - (n - 1))$ on $K^n$. -/
private def jordanCartanMatrix (K : Type*) [CommRing K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then (2 * (j.val : K) - ((n - 1 : ℕ) : K)) else 0

private lemma jordan_sl2_comm_XY (K : Type*) [CommRing K] (n : ℕ) :
    jordanShiftMatrix K n * jordanPartnerMatrix K n -
      jordanPartnerMatrix K n * jordanShiftMatrix K n = jordanCartanMatrix K n := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, jordanShiftMatrix, jordanPartnerMatrix,
    jordanCartanMatrix]
  have h1 : (∑ k : Fin n, (if i.val = k.val + 1 then (1 : K) else 0) *
      (if k.val + 1 = j.val then ((j.val * (n - j.val) : ℕ) : K) else 0)) =
      if i = j then ((j.val * (n - j.val) : ℕ) : K) else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      by_cases hi0 : i.val = 0
      · rw [hi0, zero_mul, Nat.cast_zero]
        refine Finset.sum_eq_zero fun k _ => by simp
      · let k0 : Fin n := ⟨i.val - 1, by omega⟩
        rw [Finset.sum_eq_single k0]
        · have hk0 : i.val = k0.val + 1 := by simp [k0]; omega
          rw [ite_eq_left hk0, ite_eq_left hk0.symm, one_mul]
        · intro k _ hk
          have hne : i.val ≠ k.val + 1 := by
            intro heq; apply hk; ext; simp [k0]; omega
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ k0) hmem
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : i.val = k.val + 1
      · have hne : k.val + 1 ≠ j.val := fun heq => hij (Fin.ext (h.trans heq))
        simp [h, hne]
      · simp [h]
  have h2 : (∑ k : Fin n, (if i.val + 1 = k.val then ((k.val * (n - k.val) : ℕ) : K) else 0) *
      (if k.val = j.val + 1 then (1 : K) else 0)) =
      if i = j then (((j.val + 1) * (n - (j.val + 1)) : ℕ) : K) else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      by_cases hilast : i.val + 1 = n
      · rw [hilast, Nat.sub_self, mul_zero, Nat.cast_zero]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : n ≠ k.val := by have := k.isLt; omega
        rw [ite_eq_right hne, zero_mul]
      · let k0 : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
        rw [Finset.sum_eq_single k0]
        · simp [k0]
        · intro k _ hk
          have hne : i.val + 1 ≠ k.val := fun heq => hk (Fin.ext (by simp [k0, heq.symm]))
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ k0) hmem
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : i.val + 1 = k.val
      · have hne : k.val ≠ j.val + 1 := by
          intro heq; apply hij; ext; omega
        simp [h, hne]
      · simp [h]
  rw [h1, h2]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    have hin : i.val + 1 ≤ n := i.isLt
    have hsub1 : ((n - i.val : ℕ) : K) = (n : K) - (i.val : K) := Nat.cast_sub (by omega)
    have hsub2 : ((n - (i.val + 1) : ℕ) : K) = (n : K) - (i.val : K) - 1 := by
      rw [Nat.cast_sub hin, Nat.cast_add, Nat.cast_one]; ring
    have hn1 : ((n - 1 : ℕ) : K) = (n : K) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    push_cast
    rw [hsub1, hsub2, hn1]
    ring
  · simp [hij]

private lemma jordan_sl2_comm_HY (K : Type*) [CommRing K] (n : ℕ) :
    jordanCartanMatrix K n * jordanPartnerMatrix K n -
      jordanPartnerMatrix K n * jordanCartanMatrix K n =
      -((2 : K) • jordanPartnerMatrix K n) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    jordanCartanMatrix, jordanPartnerMatrix]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm])
      (fun h => absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j (fun k _ hk => by simp [hk])
      (fun h => absurd (Finset.mem_univ j) h)]
  simp only [↓reduceIte]
  by_cases h : i.val + 1 = j.val
  · rw [ite_eq_left h]
    have hcast : (j.val : K) = (i.val : K) + 1 := by rw [← h, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    ring
  · simp [h]

private lemma tensorMatrixSum_comm {K : Type*} [CommRing K] {n m : ℕ}
    (A B : Fin m → Matrix (Fin n) (Fin n) K) :
    tensorMatrixSum A * tensorMatrixSum B - tensorMatrixSum B * tensorMatrixSum A =
      tensorMatrixSum (fun r => A r * B r - B r * A r) := by
  ext β α
  simp only [Matrix.sub_apply, Matrix.mul_apply, tensorMatrixSum_apply]
  have hmul : ∀ (U V : Fin m → Matrix (Fin n) (Fin n) K),
      ∑ γ : Fin m → Fin n,
        (∑ r : Fin m, U r (β r) (γ r) *
          ∏ s ∈ Finset.univ.erase r, if β s = γ s then (1 : K) else 0) *
        (∑ t : Fin m, V t (γ t) (α t) *
          ∏ s ∈ Finset.univ.erase t, if γ s = α s then (1 : K) else 0) =
      (∑ r : Fin m, (U r * V r) (β r) (α r) *
        ∏ s ∈ Finset.univ.erase r, if β s = α s then (1 : K) else 0) +
      ∑ r : Fin m, ∑ t ∈ Finset.univ.erase r,
        U r (β r) (α r) * V t (β t) (α t) *
          ∏ s ∈ (Finset.univ.erase r).erase t, if β s = α s then (1 : K) else 0 := by
    intro U V
    have hexpand : ∀ γ : Fin m → Fin n,
        (∑ r : Fin m, U r (β r) (γ r) *
          ∏ s ∈ Finset.univ.erase r, if β s = γ s then (1 : K) else 0) *
        (∑ t : Fin m, V t (γ t) (α t) *
          ∏ s ∈ Finset.univ.erase t, if γ s = α s then (1 : K) else 0) =
        ∑ r : Fin m, ∑ t : Fin m,
          (U r (β r) (γ r) * ∏ s ∈ Finset.univ.erase r, if β s = γ s then (1 : K) else 0) *
          (V t (γ t) (α t) * ∏ s ∈ Finset.univ.erase t, if γ s = α s then (1 : K) else 0) := by
      intro γ; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hsplit : ∀ r : Fin m,
        ∑ γ : Fin m → Fin n, ∑ t : Fin m,
          (U r (β r) (γ r) * ∏ s ∈ Finset.univ.erase r, if β s = γ s then (1 : K) else 0) *
          (V t (γ t) (α t) * ∏ s ∈ Finset.univ.erase t, if γ s = α s then (1 : K) else 0) =
        ((U r * V r) (β r) (α r) * ∏ s ∈ Finset.univ.erase r, if β s = α s then (1 : K) else 0) +
        ∑ t ∈ Finset.univ.erase r,
          U r (β r) (α r) * V t (β t) (α t) *
            ∏ s ∈ (Finset.univ.erase r).erase t, if β s = α s then (1 : K) else 0 := by
      intro r
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      congr 1
      · by_cases hrest : ∀ s ∈ Finset.univ.erase r, β s = α s
        · have hprod1 : (∏ s ∈ Finset.univ.erase r, if β s = α s then (1 : K) else 0) = 1 :=
            Finset.prod_eq_one fun s hs => by rw [ite_eq_left (hrest s hs)]
          rw [hprod1, mul_one, Matrix.mul_apply]
          have hterm : ∀ γ : Fin m → Fin n,
              (U r (β r) (γ r) * ∏ s ∈ Finset.univ.erase r, if β s = γ s then (1 : K) else 0) *
              (V r (γ r) (α r) * ∏ s ∈ Finset.univ.erase r, if γ s = α s then (1 : K) else 0) =
              if ∀ s ∈ Finset.univ.erase r, γ s = β s then
                U r (β r) (γ r) * V r (γ r) (α r) else 0 := by
            intro γ
            by_cases hγ : ∀ s ∈ Finset.univ.erase r, γ s = β s
            · rw [ite_eq_left hγ]
              have hp1 : (∏ s ∈ Finset.univ.erase r, if β s = γ s then (1 : K) else 0) = 1 :=
                Finset.prod_eq_one fun s hs => by rw [ite_eq_left (hγ s hs).symm]
              have hp2 : (∏ s ∈ Finset.univ.erase r, if γ s = α s then (1 : K) else 0) = 1 :=
                Finset.prod_eq_one fun s hs => by rw [ite_eq_left ((hγ s hs).trans (hrest s hs))]
              rw [hp1, hp2, mul_one, mul_one]
            · rw [ite_eq_right hγ]
              push Not at hγ
              obtain ⟨s, hs, hne⟩ := hγ
              have h0 : (∏ u ∈ Finset.univ.erase r, if β u = γ u then (1 : K) else 0) = 0 :=
                Finset.prod_eq_zero hs (ite_eq_right (Ne.symm hne))
              rw [h0, mul_zero, zero_mul]
          simp_rw [hterm]
          rw [← Finset.sum_filter]
          refine Finset.sum_nbij' (fun γ => γ r) (fun k => Function.update β r k)
            (fun _ _ => Finset.mem_univ _)
            (fun k _ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              intro s hs; exact Function.update_of_ne hs.1 k β)
            (fun γ hγ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hγ
              funext s
              by_cases hs : s = r
              · subst hs; simp
              · rw [Function.update_of_ne hs, hγ s ⟨hs, trivial⟩])
            (fun k _ => by simp) (fun _ _ => rfl)
        · push Not at hrest
          obtain ⟨s, hs, hne⟩ := hrest
          have h0 : (∏ u ∈ Finset.univ.erase r, if β u = α u then (1 : K) else 0) = 0 :=
            Finset.prod_eq_zero hs (ite_eq_right hne)
          rw [h0, mul_zero]
          refine Finset.sum_eq_zero fun γ _ => ?_
          by_cases h1 : β s = γ s
          · have h2 : γ s ≠ α s := fun h => hne (h1.trans h)
            have hz : (∏ u ∈ Finset.univ.erase r, if γ u = α u then (1 : K) else 0) = 0 :=
              Finset.prod_eq_zero hs (ite_eq_right h2)
            rw [hz, mul_zero, mul_zero]
          · have hz : (∏ u ∈ Finset.univ.erase r, if β u = γ u then (1 : K) else 0) = 0 :=
              Finset.prod_eq_zero hs (ite_eq_right h1)
            rw [hz, mul_zero, zero_mul]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have htr : t ≠ r := Finset.ne_of_mem_erase ht
        let γ0 : Fin m → Fin n := Function.update β r (α r)
        rw [Finset.sum_eq_single γ0]
        · have hp1 : (∏ s ∈ Finset.univ.erase r, if β s = γ0 s then (1 : K) else 0) = 1 :=
            Finset.prod_eq_one fun s hs => by
              rw [ite_eq_left (Function.update_of_ne (Finset.ne_of_mem_erase hs) (α r) β).symm]
          have hγ0r : γ0 r = α r := Function.update_self r (α r) β
          have hγ0t : γ0 t = β t := Function.update_of_ne htr (α r) β
          have hp2 : (∏ s ∈ Finset.univ.erase t, if γ0 s = α s then (1 : K) else 0) =
              ∏ s ∈ (Finset.univ.erase r).erase t, if β s = α s then (1 : K) else 0 := by
            have hrmem : r ∈ Finset.univ.erase t :=
              Finset.mem_erase.mpr ⟨htr.symm, Finset.mem_univ r⟩
            rw [← Finset.mul_prod_erase (Finset.univ.erase t) _ hrmem, hγ0r, ite_eq_left rfl,
              one_mul, Finset.erase_right_comm]
            refine Finset.prod_congr rfl fun s hs => ?_
            have hsr : s ≠ r := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)
            simp only [γ0, Function.update_of_ne hsr]
          rw [hp1, mul_one, hγ0r, hγ0t, hp2]; ring
        · intro γ _ hne
          have hdiff : ∃ s : Fin m, γ s ≠ γ0 s := by
            by_contra hall; push Not at hall; exact hne (funext hall)
          obtain ⟨s, hs⟩ := hdiff
          by_cases hsr : s = r
          · subst hsr
            have hne' : γ s ≠ α s := by simpa [γ0] using hs
            have hsmem : s ∈ Finset.univ.erase t :=
              Finset.mem_erase.mpr ⟨htr.symm, Finset.mem_univ s⟩
            have h0 : (∏ u ∈ Finset.univ.erase t, if γ u = α u then (1 : K) else 0) = 0 :=
              Finset.prod_eq_zero hsmem (ite_eq_right hne')
            rw [h0, mul_zero, mul_zero]
          · have hne' : β s ≠ γ s := by
              intro heq; apply hs; simp only [γ0, Function.update_of_ne hsr, heq]
            have hsmem : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩
            have h0 : (∏ u ∈ Finset.univ.erase r, if β u = γ u then (1 : K) else 0) = 0 :=
              Finset.prod_eq_zero hsmem (ite_eq_right hne')
            rw [h0, mul_zero, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ γ0) hmem
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
  rw [hmul A B, hmul B A]
  have hcross :
      (∑ r : Fin m, ∑ t ∈ Finset.univ.erase r,
        A r (β r) (α r) * B t (β t) (α t) *
          ∏ s ∈ (Finset.univ.erase r).erase t, if β s = α s then (1 : K) else 0) =
      (∑ r : Fin m, ∑ t ∈ Finset.univ.erase r,
        B r (β r) (α r) * A t (β t) (α t) *
          ∏ s ∈ (Finset.univ.erase r).erase t, if β s = α s then (1 : K) else 0) := by
    let S : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 ≠ p.2
    have hrew : ∀ (f : Fin m → Fin m → K),
        (∑ r : Fin m, ∑ t ∈ Finset.univ.erase r, f r t) = ∑ p ∈ S, f p.1 p.2 := by
      intro f
      have hsig := Finset.sum_sigma' Finset.univ (fun r : Fin m => Finset.univ.erase r) f
      rw [hsig]
      refine Finset.sum_nbij' (fun x => (x.1, x.2)) (fun p => ⟨p.1, p.2⟩)
        (fun x hx => by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1.symm⟩)
        (fun p hp => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hp.symm, Finset.mem_univ _⟩⟩)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [hrew, hrew]
    refine Finset.sum_nbij' Prod.swap Prod.swap
      (fun p hp => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm)
      (fun p hp => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro p _
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.erase_right_comm]
    ring
  rw [hcross, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.mul_apply, sub_mul]

/-- Fundamental $\mathfrak{sl}_2$ weight bound on $\ker(G_{0, m})$: in characteristic $0$, every
vector in $\ker(G_{0, m})$ has support strictly contained in multi-indices of weight
$\ge m(n - 1) / 2$, i.e. $2 \, w(\alpha) \ge m(n - 1)$. -/
theorem ker_tensorJordanOp_support_weight {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} {v : (Fin m → Fin n) → K}
    (hv : tensorJordanOp K n m *ᵥ v = 0) :
    ∀ α : Fin m → Fin n, v α ≠ 0 → m * (n - 1) ≤ 2 * tupleWeight α := by
  let X : Matrix (Fin m → Fin n) (Fin m → Fin n) K := tensorJordanOp K n m
  let Y : Matrix (Fin m → Fin n) (Fin m → Fin n) K :=
    tensorMatrixSum (fun _ : Fin m => jordanPartnerMatrix K n)
  let H : Matrix (Fin m → Fin n) (Fin m → Fin n) K :=
    tensorMatrixSum (fun _ : Fin m => jordanCartanMatrix K n)
  have hXY : X * Y - Y * X = H := by
    simpa [X, Y, H, tensorJordanOp] using
      tensorMatrixSum_comm (fun _ : Fin m => jordanShiftMatrix K n)
        (fun _ : Fin m => jordanPartnerMatrix K n) |>.trans (by
          congr 1; funext _; exact jordan_sl2_comm_XY K n)
  have hHY : H * Y - Y * H = -((2 : K) • Y) := by
    have h := tensorMatrixSum_comm (fun _ : Fin m => jordanCartanMatrix K n)
      (fun _ : Fin m => jordanPartnerMatrix K n)
    have hrhs : tensorMatrixSum (fun _ : Fin m =>
          jordanCartanMatrix K n * jordanPartnerMatrix K n -
            jordanPartnerMatrix K n * jordanCartanMatrix K n) = -((2 : K) • Y) := by
      ext β α
      simp only [Y, tensorMatrixSum_apply, jordan_sl2_comm_HY, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul, neg_mul, mul_assoc, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
    exact h.trans hrhs
  have hH_diag : ∀ (w : (Fin m → Fin n) → K) (α : Fin m → Fin n),
      (H *ᵥ w) α = (2 * (tupleWeight α : K) - ((m * (n - 1) : ℕ) : K)) * w α := by
    intro w α
    simp only [H, Matrix.mulVec, dotProduct, tensorMatrixSum_apply, jordanCartanMatrix]
    have hdiag : ∀ β : Fin m → Fin n,
        (∑ r : Fin m, (if α r = β r then 2 * ((β r).val : K) - ((n - 1 : ℕ) : K) else 0) *
          ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : K) else 0) =
        if α = β then 2 * (tupleWeight α : K) - ((m * (n - 1) : ℕ) : K) else 0 := by
      intro β
      by_cases h : α = β
      · subst h
        rw [ite_eq_left rfl]
        simp only [↓reduceIte, Finset.prod_const_one, mul_one, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          tupleWeight, Nat.cast_sum, Nat.cast_mul]
      · rw [ite_eq_right h]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr : α r = β r
        · have hex : ∃ s ∈ Finset.univ.erase r, α s ≠ β s := by
            by_contra hall; push Not at hall
            apply h; funext s
            by_cases hsr : s = r
            · subst hsr; exact hr
            · exact hall s (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩)
          obtain ⟨s, hs, hne⟩ := hex
          rw [Finset.prod_eq_zero hs (ite_eq_right hne), mul_zero]
        · simp [hr]
    simp_rw [hdiag]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ.symm])
      (fun h => absurd (Finset.mem_univ α) h)]
    simp
  have hX_shift : ∀ (w : (Fin m → Fin n) → K) (d : ℕ),
      (∀ α, w α ≠ 0 → tupleWeight α = d) →
      ∀ β, (X *ᵥ w) β ≠ 0 → tupleWeight β = d + 1 := by
    intro w d hw β hβ
    by_contra hne
    apply hβ
    simp only [X, tensorJordanOp, Matrix.mulVec, dotProduct, tensorMatrixSum_apply,
      jordanShiftMatrix]
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hw0 : w α = 0
    · simp [hw0]
    · have hwa : tupleWeight α = d := hw α hw0
      suffices h0 : (∑ r : Fin m, (if (β r).val = (α r).val + 1 then (1 : K) else 0) *
          ∏ s ∈ Finset.univ.erase r, if β s = α s then (1 : K) else 0) = 0 by
        rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : (β r).val = (α r).val + 1
      · by_cases hrest : ∀ s ∈ Finset.univ.erase r, β s = α s
        · exfalso; apply hne
          have hwt : tupleWeight β = tupleWeight α + 1 := by
            simp only [tupleWeight]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), hr]
            have hsum : (∑ s ∈ Finset.univ.erase r, (β s).val) =
                ∑ s ∈ Finset.univ.erase r, (α s).val :=
              Finset.sum_congr rfl fun s hs => by rw [hrest s hs]
            rw [hsum]; omega
          omega
        · push Not at hrest
          obtain ⟨s, hs, hns⟩ := hrest
          rw [Finset.prod_eq_zero hs (ite_eq_right hns), mul_zero]
      · simp [hr]
  -- Homogeneous projection onto weight d
  let proj (d : ℕ) (w : (Fin m → Fin n) → K) : (Fin m → Fin n) → K :=
    fun α => if tupleWeight α = d then w α else 0
  have hproj_wt : ∀ k α, proj k v α ≠ 0 → tupleWeight α = k := by
    intro k α hα
    simp only [proj] at hα
    split_ifs at hα with h
    · exact h
    · exact absurd rfl hα
  have hproj_ker : ∀ d : ℕ, X *ᵥ proj d v = 0 := by
    intro d
    ext β
    have hdecomp : v = ∑ k ∈ Finset.range (m * (n - 1) + 1), proj k v := by
      ext α
      simp only [Finset.sum_apply, proj]
      rw [Finset.sum_eq_single (tupleWeight α)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (tupleWeight_le α))) hmem
    have h0 : (X *ᵥ v) β = 0 := by rw [hv]; rfl
    rw [hdecomp, Matrix.mulVec_sum, Finset.sum_apply] at h0
    by_cases hβ : tupleWeight β = d + 1
    · have hsing : (∑ k ∈ Finset.range (m * (n - 1) + 1), (X *ᵥ proj k v) β) =
          if d ∈ Finset.range (m * (n - 1) + 1) then (X *ᵥ proj d v) β else 0 := by
        split_ifs with hd
        · refine Finset.sum_eq_single d (fun k _ hk => ?_) (fun h => absurd hd h)
          by_contra hnz
          have hk1 := hX_shift (proj k v) k (hproj_wt k) β hnz
          omega
        · refine Finset.sum_eq_zero fun k hk => ?_
          by_contra hnz
          have hk1 := hX_shift (proj k v) k (hproj_wt k) β hnz
          have hkd : k = d := by omega
          exact hd (hkd ▸ hk)
      rw [hsing] at h0
      split_ifs at h0 with hd
      · exact h0
      · by_contra hnz
        have hle : d ≤ m * (n - 1) := by
          have : ∃ α, proj d v α ≠ 0 := by
            by_contra hall; push Not at hall
            have hz : proj d v = 0 := funext hall
            rw [hz, Matrix.mulVec_zero] at hnz; exact hnz rfl
          obtain ⟨α, hα⟩ := this
          rw [← hproj_wt d α hα]
          exact tupleWeight_le α
        exact hd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    · by_contra hnz
      exact hβ (hX_shift (proj d v) d (hproj_wt d) β hnz)
  -- For any nonzero weight-d vector u with X *ᵥ u = 0, sl₂ induction proves 2d ≥ m(n-1)
  intro α hα
  let d := tupleWeight α
  let u := proj d v
  have hu_ne : u ≠ 0 := by
    intro h0
    have := congrFun h0 α
    simp only [u, proj, d, ↓reduceIte, Pi.zero_apply] at this
    exact hα this
  have hu_ker : X *ᵥ u = 0 := hproj_ker d
  have hu_H : H *ᵥ u = (2 * (d : K) - ((m * (n - 1) : ℕ) : K)) • u := by
    ext β
    rw [hH_diag, Pi.smul_apply, smul_eq_mul]
    simp only [u, proj]
    split_ifs with h
    · rw [h]
    · simp
  let μ : K := 2 * (d : K) - ((m * (n - 1) : ℕ) : K)
  have hY_H : ∀ r : ℕ, H *ᵥ (Y ^ r *ᵥ u) = (μ - 2 * (r : K)) • (Y ^ r *ᵥ u) := by
    intro r
    induction r with
    | zero => simpa [μ] using hu_H
    | succ r ih =>
      rw [pow_succ']
      have hcomm : H * Y = Y * H - (2 : K) • Y := by
        rw [sub_eq_add_neg, ← hHY]; abel
      have hsmul : ((2 : K) • Y) *ᵥ (Y ^ r *ᵥ u) = (2 : K) • (Y *ᵥ (Y ^ r *ᵥ u)) := by
        ext β
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
          mul_assoc, ← Finset.mul_sum]
      calc
        H *ᵥ ((Y * Y ^ r) *ᵥ u) = H *ᵥ (Y *ᵥ (Y ^ r *ᵥ u)) := by rw [← Matrix.mulVec_mulVec]
        _ = (H * Y) *ᵥ (Y ^ r *ᵥ u) := by rw [Matrix.mulVec_mulVec]
        _ = (Y * H - (2 : K) • Y) *ᵥ (Y ^ r *ᵥ u) := by rw [hcomm]
        _ = Y *ᵥ (H *ᵥ (Y ^ r *ᵥ u)) - (2 : K) • (Y *ᵥ (Y ^ r *ᵥ u)) := by
          rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hsmul]
        _ = (μ - 2 * (r : K)) • (Y *ᵥ (Y ^ r *ᵥ u)) - (2 : K) • (Y *ᵥ (Y ^ r *ᵥ u)) := by
          rw [ih, Matrix.mulVec_smul]
        _ = (μ - 2 * ((r + 1 : ℕ) : K)) • ((Y * Y ^ r) *ᵥ u) := by
          rw [← Matrix.mulVec_mulVec]
          ext β; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
  have hY_X : ∀ r : ℕ, X *ᵥ (Y ^ (r + 1) *ᵥ u) =
      (((r + 1 : ℕ) : K) * (μ - (r : K))) • (Y ^ r *ᵥ u) := by
    intro r
    induction r with
    | zero =>
      rw [pow_one, pow_zero, Matrix.one_mulVec]
      have hcomm : X * Y = Y * X + H := by
        rw [← hXY]; abel
      calc
        X *ᵥ (Y *ᵥ u) = (X * Y) *ᵥ u := Matrix.mulVec_mulVec u X Y
        _ = (Y * X + H) *ᵥ u := by rw [hcomm]
        _ = Y *ᵥ (X *ᵥ u) + H *ᵥ u := by rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
        _ = μ • u := by rw [hu_ker, Matrix.mulVec_zero, zero_add]; exact hu_H
        _ = (((0 + 1 : ℕ) : K) * (μ - ((0 : ℕ) : K))) • u := by simp
    | succ r ih =>
      have hcomm : X * Y = Y * X + H := by
        rw [← hXY]; abel
      calc
        X *ᵥ (Y ^ (r + 1 + 1) *ᵥ u) = (X * Y) *ᵥ (Y ^ (r + 1) *ᵥ u) := by
          rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = (Y * X + H) *ᵥ (Y ^ (r + 1) *ᵥ u) := by rw [hcomm]
        _ = Y *ᵥ (X *ᵥ (Y ^ (r + 1) *ᵥ u)) + H *ᵥ (Y ^ (r + 1) *ᵥ u) := by
          rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
        _ = (((r + 1 : ℕ) : K) * (μ - (r : K))) • (Y *ᵥ (Y ^ r *ᵥ u)) +
            (μ - 2 * ((r + 1 : ℕ) : K)) • (Y ^ (r + 1) *ᵥ u) := by
          rw [ih, Matrix.mulVec_smul, hY_H (r + 1)]
        _ = (((r + 1 + 1 : ℕ) : K) * (μ - ((r + 1 : ℕ) : K))) • (Y ^ (r + 1) *ᵥ u) := by
          rw [Matrix.mulVec_mulVec, ← pow_succ']
          ext β
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
          ring
  -- Y lowers tupleWeight strictly by 1, so Y ^ (d + 1) *ᵥ u = 0!
  have hY_shift : ∀ (w : (Fin m → Fin n) → K) (k : ℕ),
      (∀ β, w β ≠ 0 → tupleWeight β ≤ k) →
      ∀ β, (Y *ᵥ w) β ≠ 0 → tupleWeight β + 1 ≤ k := by
    intro w k hw β hβ
    by_contra hgt
    apply hβ
    simp only [Y, Matrix.mulVec, dotProduct, tensorMatrixSum_apply, jordanPartnerMatrix]
    refine Finset.sum_eq_zero fun γ _ => ?_
    by_cases hw0 : w γ = 0
    · simp [hw0]
    · have hwγ := hw γ hw0
      suffices h0 : (∑ r : Fin m,
          (if (β r).val + 1 = (γ r).val then (((γ r).val * (n - (γ r).val) : ℕ) : K) else 0) *
          ∏ s ∈ Finset.univ.erase r, if β s = γ s then (1 : K) else 0) = 0 by
        rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : (β r).val + 1 = (γ r).val
      · by_cases hrest : ∀ s ∈ Finset.univ.erase r, β s = γ s
        · exfalso; apply hgt
          have hwt : tupleWeight β + 1 = tupleWeight γ := by
            simp only [tupleWeight]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
            have hsum : (∑ s ∈ Finset.univ.erase r, (β s).val) =
                ∑ s ∈ Finset.univ.erase r, (γ s).val :=
              Finset.sum_congr rfl fun s hs => by rw [hrest s hs]
            rw [hsum]; omega
          omega
        · push Not at hrest
          obtain ⟨s, hs, hns⟩ := hrest
          rw [Finset.prod_eq_zero hs (ite_eq_right hns), mul_zero]
      · simp [hr]
  have hY_wt : ∀ r : ℕ, ∀ β, (Y ^ r *ᵥ u) β ≠ 0 → tupleWeight β + r ≤ d := by
    intro r
    induction r with
    | zero =>
      intro β hβ
      simp only [pow_zero, Matrix.one_mulVec, u, proj] at hβ
      split_ifs at hβ with h
      · omega
      · exact absurd rfl hβ
    | succ r ih =>
      intro β hβ
      rw [pow_succ', ← Matrix.mulVec_mulVec] at hβ
      have h1 : ∀ γ, (Y ^ r *ᵥ u) γ ≠ 0 → tupleWeight γ ≤ d - r := by
        intro γ hγ; have := ih γ hγ; omega
      have h2 := hY_shift (Y ^ r *ᵥ u) (d - r) h1 β hβ
      have hrle : r ≤ d := by
        by_contra hgt
        have hzero : Y ^ r *ᵥ u = 0 := by
          ext γ; by_contra hγ; have := ih γ hγ; omega
        rw [hzero, Matrix.mulVec_zero] at hβ; exact hβ rfl
      omega
  have hnil : ∃ r : ℕ, Y ^ (r + 1) *ᵥ u = 0 := by
    refine ⟨d, ?_⟩
    ext β
    by_contra hβ
    have := hY_wt (d + 1) β hβ
    omega
  -- Take the minimal r with Y ^ (r + 1) *ᵥ u = 0
  classical
  let r0 := Nat.find hnil
  have hr0_zero : Y ^ (r0 + 1) *ᵥ u = 0 := Nat.find_spec hnil
  have hr0_ne : Y ^ r0 *ᵥ u ≠ 0 := by
    cases h : r0 with
    | zero => simpa using hu_ne
    | succ k =>
      have hlt : k < r0 := by omega
      exact Nat.find_min hnil hlt
  have heq0 : (((r0 + 1 : ℕ) : K) * (μ - (r0 : K))) • (Y ^ r0 *ᵥ u) = 0 := by
    rw [← hY_X r0, hr0_zero, Matrix.mulVec_zero]
  have hcoeff0 : ((r0 + 1 : ℕ) : K) * (μ - (r0 : K)) = 0 :=
    (smul_eq_zero.mp heq0).resolve_right hr0_ne
  have hne_r0 : ((r0 + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r0)
  have hμ_eq : μ = (r0 : K) := sub_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_left hne_r0)
  -- Translate 2*d - m*(n-1) = r0 in char 0 back to ℕ
  have hnat : ((2 * d : ℕ) : K) = ((m * (n - 1) + r0 : ℕ) : K) := by
    simp only [μ] at hμ_eq
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
    linear_combination hμ_eq
  have hnat' : 2 * d = m * (n - 1) + r0 := Nat.cast_injective hnat
  omega

/-- Dual $\mathfrak{sl}_2$ weight bound on $\ker(G_{0, m}^T)$: every vector in $\ker(G_{0, m}^T)$
has support contained in multi-indices with $2 \, w(\alpha) \le m(n - 1)$. -/
theorem ker_tensorJordanOp_transpose_support_weight {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} {φ : (Fin m → Fin n) → K}
    (hφ : (tensorJordanOp K n m)ᵀ *ᵥ φ = 0) :
    ∀ α : Fin m → Fin n, φ α ≠ 0 → 2 * tupleWeight α ≤ m * (n - 1) := by
  -- Reverse coordinates i ↦ n - 1 - i: conjugates G₀ᵀ to G₀ and sends weight w to m(n-1) - w!
  let revFin : Fin n → Fin n := fun i => ⟨n - 1 - i.val, by omega⟩
  have hrev_inv : ∀ i : Fin n, revFin (revFin i) = i := by
    intro i; ext; simp only [revFin]; omega
  let revTuple : (Fin m → Fin n) → (Fin m → Fin n) := fun α r => revFin (α r)
  have hrev_tuple_inv : ∀ α : Fin m → Fin n, revTuple (revTuple α) = α := by
    intro α; funext r; exact hrev_inv (α r)
  let v : (Fin m → Fin n) → K := fun α => φ (revTuple α)
  have hv : tensorJordanOp K n m *ᵥ v = 0 := by
    ext β
    have h0 : ((tensorJordanOp K n m)ᵀ *ᵥ φ) (revTuple β) = 0 := by rw [hφ]; rfl
    change (tensorJordanOp K n m *ᵥ v) β = 0
    rw [← h0]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, tensorJordanOp,
      tensorMatrixSum_apply, jordanShiftMatrix, v]
    refine Finset.sum_nbij' revTuple revTuple (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _) (fun α _ => hrev_tuple_inv α) (fun α _ => hrev_tuple_inv α) ?_
    intro α _
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    · have hiff : (β r).val = (α r).val + 1 ↔ (revFin (α r)).val = (revFin (β r)).val + 1 := by
        simp only [revFin]; have h1 := (α r).isLt; have h2 := (β r).isLt; omega
      by_cases h : (β r).val = (α r).val + 1
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
    · refine Finset.prod_congr rfl fun s _ => ?_
      have hiff : β s = α s ↔ revFin (α s) = revFin (β s) := by
        constructor
        · intro h; rw [h]
        · intro h; have := congrArg revFin h; rw [hrev_inv, hrev_inv] at this; exact this.symm
      by_cases h : β s = α s
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  intro α hα
  have hv_ne : v (revTuple α) ≠ 0 := by
    simpa [v, hrev_tuple_inv] using hα
  have hbd := ker_tensorJordanOp_support_weight hv (revTuple α) hv_ne
  have hwt : tupleWeight (revTuple α) + tupleWeight α = m * (n - 1) := by
    simp only [tupleWeight, revTuple, revFin]
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ r : Fin m, (n - 1 - (α r).val) + (α r).val = n - 1 := fun r => by
      have := (α r).isLt; omega
    simp [hterm]
  omega

/-- Lower-triangular matrices with diagonal $(1, q, \dots, q^{n-1})$ act on `tensorMatrixProd`
preserving total weight $\ge w$ and scaling the leading graded piece by $q^w$. -/
theorem eigenvalue_tensorJordan_ker {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} {q μ : K}
    (A : Fin (2 * k) → Matrix (Fin n) (Fin n) K)
    (hlower : ∀ (r : Fin (2 * k)) (i j : Fin n), i.val < j.val → A r i j = 0)
    (hdiag : ∀ (r : Fin (2 * k)) (j : Fin n), A r j j = q ^ j.val)
    {v : (Fin (2 * k) → Fin n) → K} (hv_ne : v ≠ 0)
    (hv_ker : tensorJordanOp K n (2 * k) *ᵥ v = 0)
    (hv_eig : tensorMatrixProd A *ᵥ v = μ • v) :
    ∃ s : ℕ, μ = q ^ (k * (n - 1) + s) := by
  classical
  have hsupp : (Finset.univ.filter fun α : Fin (2 * k) → Fin n => v α ≠ 0).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv_ne; ext α
    by_contra hne
    have : α ∈ Finset.univ.filter fun β => v β ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hempty] at this; exact Finset.notMem_empty α this
  obtain ⟨α0, hα0_mem, hα0_min⟩ :=
    Finset.exists_min_image (Finset.univ.filter fun α => v α ≠ 0) tupleWeight hsupp
  have hα0_ne : v α0 ≠ 0 := (Finset.mem_filter.mp hα0_mem).2
  have hwt_ge : k * (n - 1) ≤ tupleWeight α0 := by
    have h := ker_tensorJordanOp_support_weight hv_ker α0 hα0_ne
    rw [mul_assoc] at h
    omega
  have heig_at : (tensorMatrixProd A *ᵥ v) α0 = μ * v α0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hv_eig α0
  have hlhs : (tensorMatrixProd A *ᵥ v) α0 = q ^ (tupleWeight α0) * v α0 := by
    simp only [Matrix.mulVec, dotProduct, tensorMatrixProd_apply]
    rw [Finset.sum_eq_single α0]
    · simp only [hdiag, tupleWeight, Finset.prod_pow_eq_pow_sum]
    · intro β _ hβα
      by_cases hβ0 : v β = 0
      · simp [hβ0]
      · have hwt_le : tupleWeight α0 ≤ tupleWeight β :=
          hα0_min β (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ0⟩)
        have hex : ∃ r : Fin (2 * k), (α0 r).val < (β r).val := by
          by_contra hall
          push Not at hall
          have hall_eq : ∀ r : Fin (2 * k), (β r).val = (α0 r).val := by
            by_contra hne_all
            push Not at hne_all
            obtain ⟨r0, hr0⟩ := hne_all
            have hlt_r0 : (β r0).val < (α0 r0).val := lt_of_le_of_ne (hall r0) hr0
            have hsum_lt : tupleWeight β < tupleWeight α0 :=
              Finset.sum_lt_sum (fun r _ => hall r) ⟨r0, Finset.mem_univ r0, hlt_r0⟩
            omega
          exact hβα (funext fun r => Fin.ext (hall_eq r))
        obtain ⟨r, hr⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (hlower r (α0 r) (β r) hr), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ α0) hmem
  have hμ : μ = q ^ (tupleWeight α0) := mul_right_cancel₀ hα0_ne (heig_at.symm.trans hlhs)
  exact ⟨tupleWeight α0 - k * (n - 1), by rw [hμ, Nat.add_sub_of_le hwt_ge]⟩

/-- Upper-triangular dual matrices `(B_r)ᵀ` with diagonal `(1, q⁻¹, …, q^{-(n-1)})` yield dual
kernel eigenvalues satisfying `ν * q^{k(n-1)} = q^{s'}` for some `s' : ℕ`. -/
theorem eigenvalue_tensorJordan_dual_ker {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} {q ν : K} (hq : q ≠ 0)
    (B : Fin (2 * k) → Matrix (Fin n) (Fin n) K)
    (hlower : ∀ (r : Fin (2 * k)) (i j : Fin n), i.val < j.val → B r i j = 0)
    (hdiag : ∀ (r : Fin (2 * k)) (j : Fin n), B r j j = (q ^ j.val)⁻¹)
    {φ : (Fin (2 * k) → Fin n) → K} (hφ_ne : φ ≠ 0)
    (hφ_ker : (tensorJordanOp K n (2 * k))ᵀ *ᵥ φ = 0)
    (hφ_eig : (tensorMatrixProd B)ᵀ *ᵥ φ = ν • φ) :
    ∃ s' : ℕ, ν * q ^ (k * (n - 1)) = q ^ s' := by
  classical
  have hsupp : (Finset.univ.filter fun α : Fin (2 * k) → Fin n => φ α ≠ 0).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hφ_ne; ext α
    by_contra hne
    have : α ∈ Finset.univ.filter fun β => φ β ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hempty] at this; exact Finset.notMem_empty α this
  obtain ⟨α0, hα0_mem, hα0_max⟩ :=
    Finset.exists_max_image (Finset.univ.filter fun α => φ α ≠ 0) tupleWeight hsupp
  have hα0_ne : φ α0 ≠ 0 := (Finset.mem_filter.mp hα0_mem).2
  have hwt_le : tupleWeight α0 ≤ k * (n - 1) := by
    have h := ker_tensorJordanOp_transpose_support_weight hφ_ker α0 hα0_ne
    rw [mul_assoc] at h
    omega
  have heig_at : ((tensorMatrixProd B)ᵀ *ᵥ φ) α0 = ν * φ α0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hφ_eig α0
  have hlhs : ((tensorMatrixProd B)ᵀ *ᵥ φ) α0 = (q ^ (tupleWeight α0))⁻¹ * φ α0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, tensorMatrixProd_apply]
    rw [Finset.sum_eq_single α0]
    · simp only [hdiag, Finset.prod_inv_distrib, tupleWeight, Finset.prod_pow_eq_pow_sum]
    · intro β _ hβα
      by_cases hβ0 : φ β = 0
      · simp [hβ0]
      · have hwt_ge : tupleWeight β ≤ tupleWeight α0 :=
          hα0_max β (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ0⟩)
        have hex : ∃ r : Fin (2 * k), (β r).val < (α0 r).val := by
          by_contra hall
          push Not at hall
          have hall_eq : ∀ r : Fin (2 * k), (α0 r).val = (β r).val := by
            by_contra hne_all
            push Not at hne_all
            obtain ⟨r0, hr0⟩ := hne_all
            have hlt_r0 : (α0 r0).val < (β r0).val := lt_of_le_of_ne (hall r0) hr0
            have hsum_lt : tupleWeight α0 < tupleWeight β :=
              Finset.sum_lt_sum (fun r _ => hall r) ⟨r0, Finset.mem_univ r0, hlt_r0⟩
            omega
          exact hβα (funext fun r => Fin.ext (hall_eq r).symm)
        obtain ⟨r, hr⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ r) (hlower r (β r) (α0 r) hr), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ α0) hmem
  have hν : ν = (q ^ (tupleWeight α0))⁻¹ := mul_right_cancel₀ hα0_ne (heig_at.symm.trans hlhs)
  refine ⟨k * (n - 1) - tupleWeight α0, ?_⟩
  rw [hν]
  have hpow : q ^ (k * (n - 1)) = q ^ (tupleWeight α0) * q ^ (k * (n - 1) - tupleWeight α0) := by
    rw [← pow_add, Nat.add_sub_of_le hwt_le]
  rw [hpow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq), one_mul]

/-- The inverse of a lower-triangular matrix with nonzero diagonal `d` is lower-triangular with
diagonal `d⁻¹`. -/
lemma inv_lowerTriangular_diag {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (d : Fin n → K) (hd : ∀ j, d j ≠ 0)
    (hlower : ∀ i j : Fin n, i.val < j.val → A i j = 0)
    (hdiag : ∀ j : Fin n, A j j = d j)
    (hBA : B * A = 1) :
    (∀ i j : Fin n, i.val < j.val → B i j = 0) ∧ (∀ j : Fin n, B j j = (d j)⁻¹) := by
  have hBlower : ∀ i j : Fin n, i.val < j.val → B i j = 0 := by
    intro i j hij
    -- Strong induction downwards on j (i.e. on n - 1 - j.1)
    induction hdiff : n - 1 - j.val using Nat.strong_induction_on generalizing j with
    | ind t ih =>
      have h0 : (B * A) i j = 0 := by
        rw [hBA, Matrix.one_apply, ite_eq_right (fun heq => by omega)]
      rw [Matrix.mul_apply] at h0
      have hsing : (∑ k : Fin n, B i k * A k j) = B i j * d j := by
        rw [Finset.sum_eq_single j]
        · rw [hdiag]
        · intro k _ hkj
          by_cases hlt : k.val < j.val
          · rw [hlower k j hlt, mul_zero]
          · have hgt : j.val < k.val := by omega
            have hik : i.val < k.val := by omega
            have hlt_t : n - 1 - k.val < t := by have := k.isLt; omega
            rw [ih (n - 1 - k.val) hlt_t k hik rfl, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      rw [hsing] at h0
      exact (mul_eq_zero.mp h0).resolve_right (hd j)
  refine ⟨hBlower, fun j => ?_⟩
  have h1 : (B * A) j j = 1 := by rw [hBA, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have hsing : (∑ k : Fin n, B j k * A k j) = B j j * d j := by
    rw [Finset.sum_eq_single j]
    · rw [hdiag]
    · intro k _ hkj
      by_cases hlt : k.val < j.val
      · rw [hlower k j hlt, mul_zero]
      · have hgt : j.val < k.val := by omega
        rw [hBlower j k hgt, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  rw [hsing] at h1
  exact eq_inv_of_mul_eq_one_left h1

/-- **Purity Rigidity**: if $q \in K^\times$ is not a root of unity (`∀ m > 0, q^m ≠ 1`), and
$\mu = q^{k(n-1) + s}$ ($s \in \mathbb{N}$) while $\mu^{-1} q^{k(n-1)} = q^{s'}$
($s' \in \mathbb{N}$), then $s = s' = 0$ and $\mu = q^{k(n-1)}$. -/
theorem eigenvalue_eq_of_pairing_purity {K : Type*} [Field K]
    {q μ : K} (hq : q ≠ 0) (hq_nroot : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) {w : ℕ}
    (h1 : ∃ s : ℕ, μ = q ^ (w + s))
    (h2 : ∃ s' : ℕ, μ⁻¹ * q ^ w = q ^ s') :
    μ = q ^ w := by
  obtain ⟨s, rfl⟩ := h1
  obtain ⟨s', hs'⟩ := h2
  have hprod : q ^ (s + s') = 1 := by
    have hmul : q ^ (w + s) * ((q ^ (w + s))⁻¹ * q ^ w) = q ^ (w + s) * q ^ s' := by rw [hs']
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq), one_mul, pow_add] at hmul
    have h1' : q ^ w * 1 = q ^ w * (q ^ s * q ^ s') := by
      calc q ^ w * 1 = q ^ w := mul_one _
        _ = q ^ w * q ^ s * q ^ s' := hmul
        _ = q ^ w * (q ^ s * q ^ s') := mul_assoc _ _ _
    rw [pow_add]
    exact (mul_left_cancel₀ (pow_ne_zero _ hq) h1').symm
  have hs0 : s + s' = 0 := by
    by_contra hne
    exact hq_nroot (s + s') (Nat.pos_of_ne_zero hne) hprod
  have hs : s = 0 := by omega
  rw [hs, add_zero]

end Sl2Purity

end Dwork
