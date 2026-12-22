module

public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import TauCeti.GroupTheory.Perm.SumCongr

import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Jucys--Murphy Elements, Coxeter Braiding, and Central Symmetric Polynomials

Inside the symmetric-group algebra $R[S_n]$, the tower of point-stabilizer subgroups
$S_1 \subset S_2 \subset \dots \subset S_n$ generates the commutative family of Jucys--Murphy
elements $J_k = \sum_{i < k} (i \; k)$ ($k \in [n]$), whose sum is the all-transpositions class
sum $T_n = \sum_{i < k} (i \; k)$ (defined canonically as `Equiv.Perm.jucysMurphy` and
`Equiv.Perm.transpositionSum` in `PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy`):

1. **Jucys--Murphy elements, commutation, and Coxeter braiding**: over any semiring $R$,
   `Equiv.Perm.jucysMurphy` satisfies $J_0 = 0$, $\sum_k J_k = T_n$, explicit coefficient formulas,
   commutation with permutations fixing $\{m \ge k\}$ or swapping points $> k$, pairwise
   commutativity $J_j J_k = J_k J_j$, and the adjacent-transposition braiding relations
   $s_k J_k s_k + s_k = J_{k+1}$, $J_{k+1} s_k = s_k J_k + 1$, $[s_k, J_k + J_{k+1}] = 0$, and
   $[s_k, J_m] = 0$ for $m \notin \{k, k + 1\}$; over any commutative semiring $R$, compatibility
   with the point-stabilizer algebra map $R[S_n] \to R[S_{n+1}]$ and algebra/index transport of
   $T_n$; over any ring $R$, also $[s_k, J_k J_{k+1}] = 0$.
2. **Jucys's centrality theorem**: over any commutative semiring $R$, pairwise commutativity of the
   Jucys--Murphy elements induces a unique $R$-algebra evaluation homomorphism
   `TauCeti.jucysMurphyEval` sending $X_k \mapsto J_k$ with $\mathrm{ev}_J(e_1) = T_n$, and over
   any commutative ring $R$ every symmetric polynomial $P \in R[x_0, \dots, x_{n-1}]^{S_n}$ maps
   into the center $Z(R[S_n])$, including elementary symmetric evaluations $\mathrm{ev}_J(e_r)$ and
   power-sum evaluations $\mathrm{ev}_J(p_r)$.
3. **Separation in $\mathbb{Z}[S_3]$**: the individual element $J_1 = (0 \; 1)$ does not belong to
   $Z(\mathbb{Z}[S_3])$, whereas the symmetric sum $J_0 + J_1 + J_2 = T_3$ belongs to
   $Z(\mathbb{Z}[S_3])$.

## Main declarations

- `Equiv.Perm.jucysMurphy`, `Equiv.Perm.transpositionSum` (re-exported from
  `PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy`), `TauCeti.jucysMurphyEval`:
  Jucys--Murphy elements $J_k$, the all-transpositions class sum $T_n$, and the polynomial
  evaluation algebra homomorphism $\mathrm{ev}_J : R[x_0, \dots, x_{n-1}] \to R[S_n]$.
- `Equiv.Perm.commute_jucysMurphy`, `TauCeti.swap_mul_jucysMurphy_mul_swap_add_swap`,
  `TauCeti.jucysMurphy_succ_mul_swap`, `TauCeti.commute_swap_jucysMurphy_add`,
  `TauCeti.commute_swap_jucysMurphy_mul`: pairwise commutativity and Coxeter braiding laws.
- `TauCeti.jucysMurphyEval_mem_center`, `TauCeti.jucysMurphyEval_esymm_mem_center`,
  `TauCeti.jucysMurphyEval_psum_mem_center`, `Equiv.Perm.transpositionSum_mem_center`: Jucys's
  centrality theorem and specializations.
- `TauCeti.jucysMurphy_one_fin_three_notMem_center`,
  `TauCeti.sum_jucysMurphy_fin_three_eq_transpositionSum`,
  `TauCeti.transpositionSum_three_int_mem_center`: non-centrality vs. centrality separation in
  $\mathbb{Z}[S_3]$.
-/

public section

open scoped BigOperators IsMulCommutative

namespace TauCeti

/-! ### Jucys--Murphy coefficients, commutation, and Coxeter braiding -/

section Semiring

variable (R : Type*) [Semiring R]

/-- Over any semiring `R`, the all-transpositions sum $T_0$ on `Fin 0` equals `0`. -/
@[simp, grind =]
theorem transpositionSum_zero : Equiv.Perm.transpositionSum R 0 = 0 := by
  rw [Equiv.Perm.transpositionSum_def, Finset.sum_eq_zero]; exact fun p ↦ p.1.elim0

/-- Over any semiring `R`, the all-transpositions sum $T_1$ on `Fin 1` equals `0`. -/
@[simp, grind =]
theorem transpositionSum_one : Equiv.Perm.transpositionSum R 1 = 0 := by
  rw [Equiv.Perm.transpositionSum_def, Finset.sum_eq_zero]; intro p hp
  rw [Equiv.Perm.mem_transpositionPairs_iff, Fin.lt_def] at hp
  have := p.1.isLt; have := p.2.isLt; omega

/-- Coefficient of any permutation `σ` in `Equiv.Perm.jucysMurphy R k`. -/
theorem jucysMurphy_coeff {n : ℕ} (k : Fin n) (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.jucysMurphy R k).coeff σ = if ∃ i < k, σ = Equiv.swap i k then 1 else 0 := by
  classical
  rw [Equiv.Perm.jucysMurphy_def, MonoidAlgebra.coeff_sum, sum_apply]
  split_ifs with h
  · obtain ⟨i, hik, rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      rw [Finset.mem_filter] at hj
      have hne : Equiv.swap i k ≠ Equiv.swap j k := fun heq ↦ hik.ne <| by
        have h1 := congrArg (fun π : Equiv.Perm (Fin n) ↦ π i) heq
        rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hji.symm hik.ne, eq_comm] at h1
      simp [MonoidAlgebra.coeff_single, hne]
    · exact fun hi ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik⟩) hi
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : σ ≠ Equiv.swap i k := fun heq ↦ h ⟨i, (Finset.mem_filter.mp hi).2, heq⟩
    simp [MonoidAlgebra.coeff_single, hne]

/-- Coefficient of any permutation `σ` in `Equiv.Perm.transpositionSum R n`. -/
theorem transpositionSum_coeff (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.transpositionSum R n).coeff σ =
      if ∃ p : Fin n × Fin n, p.1 < p.2 ∧ σ = Equiv.swap p.1 p.2 then 1 else 0 := by
  classical
  rw [Equiv.Perm.transpositionSum_def, MonoidAlgebra.coeff_sum, sum_apply]
  split_ifs with h
  · obtain ⟨p, hp, rfl⟩ := h
    rw [Finset.sum_eq_single p]
    · simp
    · intro q hq hqp
      rw [Equiv.Perm.mem_transpositionPairs_iff] at hq
      have hne : Equiv.swap p.1 p.2 ≠ Equiv.swap q.1 q.2 := fun heq ↦ hqp <| by
        have hsupp : ({p.1, p.2} : Finset (Fin n)) = {q.1, q.2} := by
          rw [← Equiv.Perm.supportFinset_swap hp.ne, heq, Equiv.Perm.supportFinset_swap hq.ne]
        have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := hsupp ▸ Finset.mem_insert_self _ _
        have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) :=
          hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h3 : q.1 ∈ ({p.1, p.2} : Finset (Fin n)) := hsupp.symm ▸ Finset.mem_insert_self _ _
        have h4 : q.2 ∈ ({p.1, p.2} : Finset (Fin n)) :=
          hsupp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
        ext <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;>
          have := hp <;> have := hq <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
      simp [MonoidAlgebra.coeff_single, hne]
    · exact fun hp' ↦ absurd (Equiv.Perm.mem_transpositionPairs_iff.mpr hp) hp'
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hne : σ ≠ Equiv.swap p.1 p.2 :=
      fun heq ↦ h ⟨p, Equiv.Perm.mem_transpositionPairs_iff.mp hp, heq⟩
    simp [MonoidAlgebra.coeff_single, hne]

/-- The identity permutation `1` has coefficient `0` in `Equiv.Perm.jucysMurphy R k`. -/
@[simp, grind =]
theorem jucysMurphy_coeff_one {n : ℕ} (k : Fin n) : (Equiv.Perm.jucysMurphy R k).coeff 1 = 0 := by
  rw [jucysMurphy_coeff, ite_eq_right_iff]
  rintro ⟨i, hi, heq⟩; exact absurd (Equiv.swap_eq_one_iff.mp heq.symm) hi.ne

/-- The identity permutation `1` has coefficient `0` in `Equiv.Perm.transpositionSum R n`. -/
@[simp, grind =]
theorem transpositionSum_coeff_one (n : ℕ) : (Equiv.Perm.transpositionSum R n).coeff 1 = 0 := by
  rw [transpositionSum_coeff, ite_eq_right_iff]
  rintro ⟨p, hp, heq⟩; exact absurd (Equiv.swap_eq_one_iff.mp heq.symm) hp.ne

/-- If `σ ∈ S_n` fixes `k` and stabilizes `{0, …, k - 1}`, then `σ` commutes with $J_k$ in
$R[S_n]$. -/
theorem commute_of_jucysMurphy_of_lt_imp {n : ℕ} {k : Fin n} {σ : Equiv.Perm (Fin n)}
    (hk : σ k = k) (hstab : ∀ i < k, σ i < k) :
    Commute (MonoidAlgebra.of R (Equiv.Perm (Fin n)) σ) (Equiv.Perm.jucysMurphy R k) := by
  rw [Commute, SemiconjBy, Equiv.Perm.jucysMurphy_def, Finset.mul_sum, Finset.sum_mul]
  have hinv : ∀ j < k, σ⁻¹ j < k := by
    let f : {i : Fin n // i < k} → {i : Fin n // i < k} := fun x ↦ ⟨σ x.val, hstab x.val x.property⟩
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp
      fun x y h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h))
    intro j hj
    obtain ⟨⟨i, hi⟩, hfi⟩ := hfsurj ⟨j, hj⟩
    have hσi : σ⁻¹ j = i := by
      have h1 : σ i = j := congrArg Subtype.val hfi
      rw [← h1, Equiv.Perm.inv_def, σ.symm_apply_apply]
    rwa [hσi]
  refine Finset.sum_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstab i (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ hij ↦ σ.injective hij)
    (fun j hj ↦ ⟨σ⁻¹ j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hinv j (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)
    fun i _ ↦ by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        one_mul, Equiv.mul_swap_eq_swap_mul, hk]

/-- If `σ ∈ S_n` fixes every `m ≥ k`, then `σ` commutes with $J_k$ in $R[S_n]$. -/
theorem commute_of_jucysMurphy_of_le_imp {n : ℕ} {k : Fin n} {σ : Equiv.Perm (Fin n)}
    (hfix : ∀ m : Fin n, k ≤ m → σ m = m) :
    Commute (MonoidAlgebra.of R (Equiv.Perm (Fin n)) σ) (Equiv.Perm.jucysMurphy R k) :=
  commute_of_jucysMurphy_of_lt_imp R (hfix k le_rfl) fun i hi ↦ by
    by_contra hnot
    have hge : k ≤ σ i := not_lt.mp hnot
    have hσi : σ i = i := σ.injective (hfix (σ i) hge)
    rw [hσi] at hge
    exact hge.not_gt hi

/-- Any transposition $(a \; b)$ with $k < a$ and $k < b$ commutes with $J_k$ in $R[S_n]$. -/
theorem commute_swap_jucysMurphy_of_lt {n : ℕ} {k a b : Fin n} (ha : k < a) (hb : k < b) :
    Commute (MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap a b))
      (Equiv.Perm.jucysMurphy R k) :=
  commute_of_jucysMurphy_of_lt_imp R (Equiv.swap_apply_of_ne_of_ne ha.ne hb.ne) fun i hi ↦ by
    rwa [Equiv.swap_apply_of_ne_of_ne (lt_trans hi ha).ne (lt_trans hi hb).ne]

/-- **Coxeter conjugation recurrence**: for $k + 1 < n$ and $s_k = (k \; k + 1)$,
$s_k J_k s_k + s_k = J_{k+1}$ in $R[S_n]$. -/
theorem swap_mul_jucysMurphy_mul_swap_add_swap {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) *
        Equiv.Perm.jucysMurphy R ⟨k, by omega⟩ *
        MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) +
      MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
      Equiv.Perm.jucysMurphy R ⟨k + 1, hk⟩ := by
  set k₀ : Fin n := ⟨k, by omega⟩
  set k₁ : Fin n := ⟨k + 1, hk⟩
  set s : Equiv.Perm (Fin n) := Equiv.swap k₀ k₁
  have hsplit : Finset.univ.filter (· < k₁) = insert k₀ (Finset.univ.filter (· < k₀)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff, k₀, k₁]; omega
  rw [Equiv.Perm.jucysMurphy_def R k₀, Equiv.Perm.jucysMurphy_def R k₁, hsplit,
    Finset.sum_insert (by simp), Finset.mul_sum, Finset.sum_mul, add_comm,
    MonoidAlgebra.of_apply]
  refine congrArg (MonoidAlgebra.single s (1 : R) + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [Finset.mem_filter] at hi
  simp only [MonoidAlgebra.single_mul_single, one_mul]
  congr 1
  have hik₁ : i ≠ k₁ := (lt_trans hi.2 (Fin.lt_def.mpr (by simp [k₀, k₁]))).ne
  have hsconj : s * Equiv.swap i k₀ = Equiv.swap i k₁ * s := by
    rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_of_ne_of_ne hi.2.ne hik₁,
      Equiv.swap_apply_left]
  rw [hsconj, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- **Coxeter braiding relation**: for $k + 1 < n$ and $s_k = (k \; k + 1)$,
$J_{k+1} s_k = s_k J_k + 1$ in $R[S_n]$. -/
theorem jucysMurphy_succ_mul_swap {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    Equiv.Perm.jucysMurphy R ⟨k + 1, hk⟩ *
        MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
      MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) *
        Equiv.Perm.jucysMurphy R ⟨k, by omega⟩ + 1 := by
  set s := Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩
  have hsq : MonoidAlgebra.of R (Equiv.Perm (Fin n)) s *
      MonoidAlgebra.of R (Equiv.Perm (Fin n)) s = 1 := by
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  rw [← swap_mul_jucysMurphy_mul_swap_add_swap R k hk, add_mul, mul_assoc, hsq, mul_one]

/-- Left-multiplied braiding identity $s_k J_{k+1} = J_k s_k + 1$. -/
theorem swap_mul_jucysMurphy_succ {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) *
        Equiv.Perm.jucysMurphy R ⟨k + 1, hk⟩ =
      Equiv.Perm.jucysMurphy R ⟨k, by omega⟩ *
        MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) + 1 := by
  set s := Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩
  have hsq : MonoidAlgebra.of R (Equiv.Perm (Fin n)) s *
      MonoidAlgebra.of R (Equiv.Perm (Fin n)) s = 1 := by
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  rw [← swap_mul_jucysMurphy_mul_swap_add_swap R k hk, mul_add, ← mul_assoc, ← mul_assoc,
    hsq, one_mul]

/-- For $k + 1 < n$, the adjacent transposition $s_k = (k \; k + 1)$ commutes with
$J_k + J_{k+1}$ in $R[S_n]$. -/
theorem commute_swap_jucysMurphy_add {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    Commute (MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩))
      (Equiv.Perm.jucysMurphy R ⟨k, by omega⟩ + Equiv.Perm.jucysMurphy R ⟨k + 1, hk⟩) := by
  rw [Commute, SemiconjBy, mul_add, add_mul, swap_mul_jucysMurphy_succ R k hk,
    jucysMurphy_succ_mul_swap R k hk]
  ac_rfl

/-- For $k + 1 < n$ and $m \in [n] \setminus \{k, k + 1\}$, the adjacent transposition
$s_k = (k \; k + 1)$ commutes with $J_m$ in $R[S_n]$. -/
theorem commute_swap_jucysMurphy_of_ne {n : ℕ} {k : ℕ} (hk : k + 1 < n) {m : Fin n}
    (hmk : (m : ℕ) ≠ k) (hmk1 : (m : ℕ) ≠ k + 1) :
    Commute (MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩))
      (Equiv.Perm.jucysMurphy R m) := by
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · exact commute_swap_jucysMurphy_of_lt R hlt (by simp [Fin.lt_def]; omega)
  · refine commute_of_jucysMurphy_of_le_imp R fun r hr ↦ ?_
    rw [Fin.le_def] at hr
    exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega)

end Semiring

section Ring

variable (R : Type*) [Ring R]

/-- Over a ring $R$, for $k + 1 < n$, the adjacent transposition $s_k = (k \; k + 1)$
commutes with the product $J_k J_{k+1}$ in $R[S_n]$. -/
theorem commute_swap_jucysMurphy_mul {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    Commute (MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩))
      (Equiv.Perm.jucysMurphy R ⟨k, by omega⟩ * Equiv.Perm.jucysMurphy R ⟨k + 1, hk⟩) := by
  set J₀ := Equiv.Perm.jucysMurphy R (⟨k, by omega⟩ : Fin n)
  set J₁ := Equiv.Perm.jucysMurphy R ⟨k + 1, hk⟩
  set S := MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)
  have hSJ₀ : S * J₀ = J₁ * S - 1 := eq_sub_of_add_eq (jucysMurphy_succ_mul_swap R k hk).symm
  rw [Commute, SemiconjBy, ← mul_assoc, hSJ₀, sub_mul, one_mul, mul_assoc,
    swap_mul_jucysMurphy_succ R k hk, mul_add, mul_one, ← mul_assoc, add_sub_cancel_right,
    Equiv.Perm.jucysMurphy_mul_jucysMurphy R ⟨k + 1, hk⟩ ⟨k, by omega⟩]

/-- Explicit multiplication form of `TauCeti.commute_swap_jucysMurphy_mul`. -/
theorem swap_mul_jucysMurphy_mul_jucysMurphy {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) *
        (Equiv.Perm.jucysMurphy R ⟨k, by omega⟩ * Equiv.Perm.jucysMurphy R ⟨k + 1, hk⟩) =
      (Equiv.Perm.jucysMurphy R ⟨k, by omega⟩ * Equiv.Perm.jucysMurphy R ⟨k + 1, hk⟩) *
        MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) :=
  (commute_swap_jucysMurphy_mul R k hk).eq

end Ring

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- Pushing `Equiv.Perm.transpositionSum` along an algebra map changes coefficients to the target
semiring. -/
theorem mapAlgHom_transpositionSum {S : Type*} [CommSemiring S] [Algebra R S] (n : ℕ) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin n)) (Algebra.ofId R S)
        (Equiv.Perm.transpositionSum R n) =
      Equiv.Perm.transpositionSum S n := by
  rw [Equiv.Perm.transpositionSum_def, Equiv.Perm.transpositionSum_def, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [MonoidAlgebra.mapAlgHom_single, map_one]

/-- Transporting `Equiv.Perm.transpositionSum` along `finCongr` identifies the all-transpositions
sums of equal cardinalities. -/
@[simp]
theorem domCongr_finCongr_transpositionSum {m n : ℕ} (h : m = n) :
    MonoidAlgebra.domCongr R R (finCongr h).permCongrHom (Equiv.Perm.transpositionSum R m) =
      Equiv.Perm.transpositionSum R n := by
  subst h
  have hr : (finCongr (rfl : m = m)).permCongrHom = MulEquiv.refl (Equiv.Perm (Fin m)) := by
    ext σ x; simp
  rw [hr, MonoidAlgebra.domCongr_refl]; rfl

private theorem finSumPerm_one_swap {n : ℕ} (i k : Fin n) :
    Equiv.Perm.finSumPerm (Equiv.swap i k) (1 : Equiv.Perm (Fin 1)) =
      Equiv.swap i.castSucc k.castSucc := by
  ext x
  refine Fin.lastCases ?_ (fun j ↦ ?_) x
  · have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
    rw [hlast, Equiv.Perm.finSumPerm_apply_natAdd, Equiv.Perm.one_apply, ← hlast,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last k).symm]
  · have h1 : Equiv.Perm.finSumPerm (Equiv.swap i k) (1 : Equiv.Perm (Fin 1)) j.castSucc =
        (Equiv.swap i k j).castSucc :=
      Equiv.Perm.finSumPerm_apply_castAdd (Equiv.swap i k) (1 : Equiv.Perm (Fin 1)) j
    rw [h1]
    rcases eq_or_ne j i with rfl | hji
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    rcases eq_or_ne j k with rfl | hjk
    · rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hji hjk,
        Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective n).ne hji)
          ((Fin.castSucc_injective n).ne hjk)]

/-- The point-stabilizer algebra map $R[S_n] \to R[S_{n+1}]$ induced by
`Equiv.Perm.finSumPermHom n 1 ∘ MonoidHom.inl` sends $J_k \mapsto J_k$ (`k.castSucc`). -/
theorem mapDomainAlgHom_finSumPerm_jucysMurphy {n : ℕ} (k : Fin n) :
    MonoidAlgebra.mapDomainAlgHom R R
        ((Equiv.Perm.finSumPermHom n 1).comp (MonoidHom.inl _ _)) (Equiv.Perm.jucysMurphy R k) =
      Equiv.Perm.jucysMurphy R k.castSucc := by
  rw [Equiv.Perm.jucysMurphy_def, Equiv.Perm.jucysMurphy_def, map_sum]
  refine Finset.sum_bij (fun i _ ↦ i.castSucc)
    (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ hij ↦ Fin.castSucc_injective n hij)
    (fun j hj ↦ ⟨⟨j, lt_trans (Fin.lt_def.mp (Finset.mem_filter.mp hj).2) k.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
    fun i _ ↦ by
      simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
        MonoidHom.comp_apply, MonoidHom.inl_apply, Equiv.Perm.finSumPermHom_apply,
        finSumPerm_one_swap]

/-! ### Jucys--Murphy polynomial evaluation and Jucys's centrality theorem -/

private theorem isMulCommutative_adjoin_jucysMurphy (n : ℕ) :
    IsMulCommutative (Algebra.adjoin R (Set.range (Equiv.Perm.jucysMurphy R (n := n)))) :=
  Algebra.isMulCommutative_adjoin R (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact Equiv.Perm.commute_jucysMurphy R i j)

/-- **Jucys--Murphy polynomial evaluation**: the unique $R$-algebra homomorphism
$\mathrm{ev}_J : R[x_0, \dots, x_{n-1}] \to R[S_n]$ sending each indeterminate $X_k$ to the
$k$-th Jucys--Murphy element $J_k$, constructed via the commutative subalgebra generated by
$\{J_0, \dots, J_{n-1}\}$. -/
noncomputable def jucysMurphyEval (n : ℕ) :
    MvPolynomial (Fin n) R →ₐ[R] MonoidAlgebra R (Equiv.Perm (Fin n)) :=
  have := isMulCommutative_adjoin_jucysMurphy R n
  (Algebra.adjoin R (Set.range (Equiv.Perm.jucysMurphy R (n := n)))).val.comp
    (MvPolynomial.aeval fun k : Fin n ↦
      ⟨Equiv.Perm.jucysMurphy R k, Algebra.subset_adjoin ⟨k, rfl⟩⟩)

/-- Explicit definition of `TauCeti.jucysMurphyEval` via `MvPolynomial.aeval` into the commutative
$R$-subalgebra generated by the Jucys--Murphy elements. -/
theorem jucysMurphyEval_def (n : ℕ) :
    have := Algebra.isMulCommutative_adjoin R
      (s := Set.range (Equiv.Perm.jucysMurphy R (n := n)))
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact Equiv.Perm.commute_jucysMurphy R i j)
    jucysMurphyEval R n =
      (Algebra.adjoin R (Set.range (Equiv.Perm.jucysMurphy R (n := n)))).val.comp
        (MvPolynomial.aeval fun k : Fin n ↦
          ⟨Equiv.Perm.jucysMurphy R k, Algebra.subset_adjoin ⟨k, rfl⟩⟩) :=
  (rfl)

/-- Evaluating `TauCeti.jucysMurphyEval R n` on the indeterminate `MvPolynomial.X k` yields
`Equiv.Perm.jucysMurphy R k`. -/
@[simp, grind =]
theorem jucysMurphyEval_X {n : ℕ} (k : Fin n) :
    jucysMurphyEval R n (MvPolynomial.X k) = Equiv.Perm.jucysMurphy R k := by
  have := isMulCommutative_adjoin_jucysMurphy R n
  simp [jucysMurphyEval]

/-- Uniqueness of `TauCeti.jucysMurphyEval`: any $R$-algebra homomorphism out of
`MvPolynomial (Fin n) R` sending $X_k \mapsto J_k$ for all $k$ equals `jucysMurphyEval R n`. -/
theorem jucysMurphyEval_unique {n : ℕ}
    (φ : MvPolynomial (Fin n) R →ₐ[R] MonoidAlgebra R (Equiv.Perm (Fin n)))
    (hφ : ∀ k : Fin n, φ (MvPolynomial.X k) = Equiv.Perm.jucysMurphy R k) :
    φ = jucysMurphyEval R n :=
  MvPolynomial.algHom_ext fun k ↦ by rw [hφ k, jucysMurphyEval_X]

/-- Evaluating the first elementary symmetric polynomial $e_1$ at the Jucys--Murphy elements yields
the all-transpositions sum $T_n$. -/
@[grind =]
theorem jucysMurphyEval_esymm_one (n : ℕ) :
    jucysMurphyEval R n (MvPolynomial.esymm (Fin n) R 1) = Equiv.Perm.transpositionSum R n := by
  rw [MvPolynomial.esymm_one, map_sum]
  simp_rw [jucysMurphyEval_X]
  exact Equiv.Perm.sum_jucysMurphy_eq_transpositionSum R n

end CommSemiring

section CommRing

variable (R : Type*) [CommRing R]

private theorem commute_prod_of_subset {B A : Type*} [CommRing B] [Ring A] (φ : B →+* A)
    {α : Type*} (t U : Finset α) (f : α → B) {s : A}
    (htU : t ⊆ U) (hU : ∀ m ∈ U, Commute s (φ (f m))) :
    Commute s (φ (∏ m ∈ t, f m)) := by
  classical
  refine Finset.induction_on t (by simp)
    (fun x t hxt ih htU ↦ ?_) htU
  rw [Finset.prod_insert hxt, map_mul]
  exact (hU x (htU (Finset.mem_insert_self x t))).mul_right
    (ih (Set.Subset.trans (Finset.subset_insert x t) htU))

private theorem commute_jucysMurphyEval_esymm_swap {n : ℕ} (k : ℕ) (hk : k + 1 < n) (r : ℕ) :
    Commute (MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩))
      (jucysMurphyEval R n (MvPolynomial.esymm (Fin n) R r)) := by
  have := isMulCommutative_adjoin_jucysMurphy R n
  set B := Algebra.adjoin R (Set.range (Equiv.Perm.jucysMurphy R (n := n)))
  let f : Fin n → B := fun i ↦ ⟨Equiv.Perm.jucysMurphy R i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : B →ₐ[R] MonoidAlgebra R (Equiv.Perm (Fin n)) := B.val
  set a : Fin n := ⟨k, by omega⟩
  set b : Fin n := ⟨k + 1, hk⟩
  set s := MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap a b)
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  change Commute s (φ (MvPolynomial.aeval f (MvPolynomial.esymm (Fin n) R r)))
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set U : Finset (Fin n) := (Finset.univ.erase a).erase b
  have hb : b ∈ (Finset.univ : Finset (Fin n)).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hval : (Finset.univ : Finset (Fin n)).val = a ::ₘ b ::ₘ U.val := by
    rw [← Finset.insert_erase (Finset.mem_univ a),
      Finset.insert_val_of_notMem (Finset.notMem_erase a _),
      ← Finset.insert_erase hb, Finset.insert_val_of_notMem (Finset.notMem_erase b _)]
  rw [hval, Multiset.map_cons, Multiset.map_cons]
  have hsum : Commute s (φ (f a) + φ (f b)) := commute_swap_jucysMurphy_add R k hk
  have hprod : Commute s (φ (f a) * φ (f b)) := commute_swap_jucysMurphy_mul R k hk
  have hU : ∀ d : ℕ, Commute s (φ ((U.val.map f).esymm d)) := fun d ↦ by
    rw [Finset.esymm_map_val, map_sum]
    refine Commute.sum_right _ _ _ fun t ht ↦
      commute_prod_of_subset φ.toRingHom t U f (Finset.mem_powersetCard.mp ht).1 fun m hmU ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hmU
    exact commute_swap_jucysMurphy_of_ne R hk (by simpa [Fin.ext_iff, a] using hmU.2.1)
      (by simpa [Fin.ext_iff, b] using hmU.1)
  rcases r with _ | _ | r
  · simp
  · simp only [Multiset.esymm_cons, Multiset.esymm_zero, mul_one, map_add]
    rw [add_assoc, add_comm (φ (f b)) (φ (f a))]
    exact (hU 1).add_right hsum
  · rw [Multiset.esymm_cons, Multiset.esymm_cons, Multiset.esymm_cons]
    have hexp : ((U.val.map f).esymm (r + 2) + f b * (U.val.map f).esymm (r + 1)) +
        f a * ((U.val.map f).esymm (r + 1) + f b * (U.val.map f).esymm r) =
        (U.val.map f).esymm (r + 2) + (f a + f b) * (U.val.map f).esymm (r + 1) +
          (f a * f b) * (U.val.map f).esymm r := by ring
    rw [hexp, map_add, map_add, map_mul, map_mul, map_add, map_mul]
    exact ((hU (r + 2)).add_right (hsum.mul_right (hU (r + 1)))).add_right
      (hprod.mul_right (hU r))

private theorem mem_center_of_commute_adjacent_swap {n : ℕ}
    {z : MonoidAlgebra R (Equiv.Perm (Fin n))}
    (hz : ∀ (k : ℕ) (hk : k + 1 < n),
      Commute (MonoidAlgebra.of R (Equiv.Perm (Fin n)) (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)) z) :
    z ∈ Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin n))) := by
  rw [Subalgebra.mem_center_iff]
  have hperm : ∀ σ : Equiv.Perm (Fin n), Commute (MonoidAlgebra.of R (Equiv.Perm (Fin n)) σ) z := by
    rcases n with _ | m
    · exact fun σ ↦ by rw [Subsingleton.elim σ 1, map_one]; exact Commute.one_left z
    · let H : Submonoid (Equiv.Perm (Fin (m + 1))) :=
        { carrier := {σ | Commute (MonoidAlgebra.of R (Equiv.Perm (Fin (m + 1))) σ) z}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb ↦ by
            change Commute (MonoidAlgebra.of R (Equiv.Perm (Fin (m + 1))) (a * b)) z
            rw [map_mul]; exact ha.mul_left hb }
      have htop : H = ⊤ := eq_top_iff.mpr <| by
        rw [← Equiv.Perm.mclosure_swap_castSucc_succ m, Submonoid.closure_le]
        rintro _ ⟨i, rfl⟩; exact hz i.val (Nat.succ_lt_succ i.isLt)
      intro σ
      have hmem : σ ∈ H := htop ▸ Submonoid.mem_top σ
      exact hmem
  intro b
  refine MonoidAlgebra.induction_linear b (by simp)
    (fun _ _ hx hy ↦ by rw [add_mul, mul_add, hx, hy])
    (fun σ r ↦ ?_)
  have hsmul : MonoidAlgebra.single σ r = r • MonoidAlgebra.of R (Equiv.Perm (Fin n)) σ := by
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hsmul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hperm σ).eq]

/-- **Jucys's centrality theorem for elementary symmetric polynomials**: for every
$r \in \mathbb{N}$, $\mathrm{ev}_J(e_r)$ lies in the center $Z(R[S_n])$. -/
theorem jucysMurphyEval_esymm_mem_center (n r : ℕ) :
    jucysMurphyEval R n (MvPolynomial.esymm (Fin n) R r) ∈
      Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  mem_center_of_commute_adjacent_swap R fun k hk ↦ commute_jucysMurphyEval_esymm_swap R k hk r

/-- **Jucys's Centrality Theorem**: for every symmetric polynomial
$P \in R[x_0, \dots, x_{n-1}]^{S_n}$, the Jucys--Murphy evaluation $\mathrm{ev}_J(P)$ belongs to
the center $Z(R[S_n])$. -/
theorem jucysMurphyEval_mem_center {n : ℕ} {P : MvPolynomial (Fin n) R} (hP : P.IsSymmetric) :
    jucysMurphyEval R n P ∈ Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin n))) := by
  have hQmem : ∀ Q : MvPolynomial (Fin n) R,
      jucysMurphyEval R n
        (MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) R (i + 1)) Q) ∈
        Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin n))) := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
    | add _ _ hp hq => rw [map_add, map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X _ i hp =>
      rw [map_mul, MvPolynomial.aeval_X, map_mul]
      exact Subalgebra.mul_mem _ hp (jucysMurphyEval_esymm_mem_center R n (i + 1))
  obtain ⟨Q, hQ⟩ := MvPolynomial.esymmAlgHom_surjective R (by simp : Fintype.card (Fin n) ≤ n)
    ⟨P, hP⟩
  have hPQ : P = MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) R (i + 1)) Q := by
    rw [← MvPolynomial.esymmAlgHom_apply, hQ]
  exact hPQ ▸ hQmem Q

/-- Every power-sum symmetric polynomial $p_r = \sum_{k \in [n]} x_k^r$ evaluates at the
Jucys--Murphy elements into the center $Z(R[S_n])$. -/
theorem jucysMurphyEval_psum_mem_center (n r : ℕ) :
    jucysMurphyEval R n (MvPolynomial.psum (Fin n) R r) ∈
      Subalgebra.center R (MonoidAlgebra R (Equiv.Perm (Fin n))) :=
  jucysMurphyEval_mem_center R (MvPolynomial.psum_isSymmetric (Fin n) R r)

end CommRing

/-! ### Non-centrality of $J_1$ vs. centrality of $J_0 + J_1 + J_2$ in $\mathbb{Z}[S_3]$ -/

/-- In $\mathbb{Z}[S_3]$, the individual Jucys--Murphy element $J_1 = (0 \; 1)$ does **not** belong
to the center $Z(\mathbb{Z}[S_3])$. -/
theorem jucysMurphy_one_fin_three_notMem_center :
    Equiv.Perm.jucysMurphy ℤ (1 : Fin 3) ∉
      Subalgebra.center ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) := by
  intro hmem
  have h1 : Equiv.Perm.jucysMurphy ℤ (1 : Fin 3) =
      MonoidAlgebra.of ℤ (Equiv.Perm (Fin 3)) (Equiv.swap 0 1) := by
    have hfilt : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
    rw [Equiv.Perm.jucysMurphy_def, hfilt, Finset.sum_singleton, MonoidAlgebra.of_apply]
  have hcomm := Subalgebra.mem_center_iff.mp hmem
    (MonoidAlgebra.of ℤ (Equiv.Perm (Fin 3)) (Equiv.swap 1 2))
  rw [h1, ← map_mul, ← map_mul] at hcomm
  have hne : (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠
      Equiv.swap 0 1 * Equiv.swap 1 2 := fun hστ ↦ by
    have h0 := congrArg (fun π : Equiv.Perm (Fin 3) ↦ π 0) hστ
    exact absurd h0 (by decide)
  have hc := congrArg
    (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) ↦ x.coeff (Equiv.swap 1 2 * Equiv.swap 0 1))
    hcomm
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, hne.symm] at hc

/-- In $\mathbb{Z}[S_3]$, the sum $J_0 + J_1 + J_2$ equals the all-transpositions sum $T_3$. -/
theorem sum_jucysMurphy_fin_three_eq_transpositionSum :
    Equiv.Perm.jucysMurphy ℤ (0 : Fin 3) + Equiv.Perm.jucysMurphy ℤ (1 : Fin 3) +
        Equiv.Perm.jucysMurphy ℤ (2 : Fin 3) =
      Equiv.Perm.transpositionSum ℤ 3 := by
  rw [← Equiv.Perm.sum_jucysMurphy_eq_transpositionSum ℤ 3, Fin.sum_univ_three]

/-- In $\mathbb{Z}[S_3]$, the sum $J_0 + J_1 + J_2 = T_3$ belongs to $Z(\mathbb{Z}[S_3])$. -/
theorem transpositionSum_three_int_mem_center :
    Equiv.Perm.transpositionSum ℤ 3 ∈
      Subalgebra.center ℤ (MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) :=
  Equiv.Perm.transpositionSum_mem_center ℤ 3

end TauCeti
