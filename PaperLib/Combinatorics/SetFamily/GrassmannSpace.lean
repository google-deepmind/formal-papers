module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.LinearAlgebra.Projectivization.FlagKneser

/-!
# Grassmann Slice Spaces, Harmonic Decomposition, and $q$-Kneser Eigenvalues

This module develops the real Hilbert-space harmonic analysis of Grassmannians over finite division
rings and fields (`Grassmann.Slice F V k` and `Grassmann.Space F V k`), and computes the exact
spectrum of the $q$-Kneser and bipartite subspace-disjointness operators via $q$-Möbius inversion,
together with a concrete harmonic eigenvalue witness on `Fin 4 → ZMod 2`.

## Main declarations

- **Gaussian $q$-binomials**: `qBinom_succ_succ_mul_pow_sub_one_ring`,
  `qBinom_succ_succ_mul_pow_sub_one`, `qBinom_mul_qBinom_sub`, `qBinom_le_succ_succ`,
  `qBinom_sub_pred`, `qBinom_hoffman_bipartite_eq`, `sum_neg_one_pow_mul_pow_choose_two_mul_qBinom`.
- **Grassmann spaces & harmonic decomposition (`namespace Grassmann`)**: `Slice`, `Space`,
  `natCard_slice`, `card_slice`, `inner_space_eq`, `kernelOp`, `inclOp`, `inclOpAdj`, `disjOp`,
  `kneserOp`, `inner_inclOp_eq_inner_inclOpAdj`, `inner_disjOp_eq`, `kneserOp_isSymmetric`,
  `inclOp_comp_inclOp`, `inclOpAdj_comp_inclOpAdj`, `inclSubspace`, `harmonicSubspace`,
  `orthogonal_inclSubspace_eq_ker_inclOpAdj`, `ker_inclOpAdj_mono`, `inclSubspace_mono`,
  `inclSubspace_self`, `mem_inclSubspace_zero_iff`, `harmonicSubspace_le_inclSubspace`,
  `harmonicSubspace_orthogonal`, `exists_decomp_inclSubspace`, `norm_sq_eq_sum_of_decomp`,
  `exists_decomp_space`, `norm_sq_harmonic_zero`.
- **$q$-Möbius & spectral theory (`namespace Grassmann`)**: `sum_qMobius_inf_eq_ite_disjoint`,
  `natCard_slice_le_and_disjoint`, `disjOp_comp_inclOp_eq_smul_disjOp`,
  `disjOp_eq_sum_inclOp_comp_inclOpAdj`, `disjOp_inclOp_zero`, `disjOp_inclOp_sub_mem_inclSubspace`,
  `disjOp_mem_inclSubspace`, `disjOp_mem_orthogonal_inclSubspace_zero`,
  `kneserOp_apply_of_mem_harmonicSubspace`, `disjOp_eq_zero_of_mem_harmonicSubspace_of_lt`,
  `disjOp_comp_disjOp_apply_of_mem_harmonicSubspace`,
  `exists_mem_harmonicSubspace_ne_zero_fin_four_zmod_two`.

## References

* Jiaqi Liao, Hong Liu, Guiying Yan, *Isodiametric inequality for vector spaces*,
  arXiv:2503.19239 (2025) (source licensed under CC BY 4.0).
-/

public section

private lemma card_filter_univ_eq_natCard {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] : (Finset.univ.filter P).card = Nat.card {x : α // P x} := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

section GaussianBinomialIdentities

/-- Multiplicative step-absorption identity for Gaussian $q$-binomial coefficients over a ring:
$\binom{n+1}{k+1}_q (q^{k+1} - 1) = \binom{n}{k}_q (q^{n+1} - 1)$. -/
theorem qBinom_succ_succ_mul_pow_sub_one_ring {R : Type*} [Ring R] (q : R) (n k : ℕ) :
    qBinom q (n + 1) (k + 1) * (q ^ (k + 1) - 1) = qBinom q n k * (q ^ (n + 1) - 1) := by
  rcases lt_or_ge n k with hlt | hkn
  · rw [qBinom_eq_zero_of_lt q (Nat.succ_lt_succ hlt), qBinom_eq_zero_of_lt q hlt,
      zero_mul, zero_mul]
  · rw [qBinom_succ_succ, add_mul, mul_assoc, qBinom_mul_pow_sub_one_ring]
    have hc : q ^ (k + 1) * qBinom q n k = qBinom q n k * q ^ (k + 1) :=
      commute_pow_qBinom q (k + 1) n k
    calc
      q ^ (k + 1) * (qBinom q n k * (q ^ (n - k) - 1)) + qBinom q n k * (q ^ (k + 1) - 1)
        = qBinom q n k * (q ^ (k + 1) * (q ^ (n - k) - 1) + (q ^ (k + 1) - 1)) := by
          rw [← mul_assoc, hc, mul_assoc, ← mul_add]
      _ = qBinom q n k * (q ^ (n + 1) - 1) := by
          congr 1; rw [mul_sub, mul_one, ← pow_add, show k + 1 + (n - k) = n + 1 by omega,
            sub_add_sub_cancel]

/-- Multiplicative step-absorption identity for natural-number Gaussian $q$-binomial coefficients:
$\binom{n+1}{k+1}_q (q^{k+1} - 1) = \binom{n}{k}_q (q^{n+1} - 1)$. -/
theorem qBinom_succ_succ_mul_pow_sub_one (q n k : ℕ) :
    qBinom q (n + 1) (k + 1) * (q ^ (k + 1) - 1) = qBinom q n k * (q ^ (n + 1) - 1) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [zero_pow (Nat.succ_ne_zero k), zero_pow (Nat.succ_ne_zero n), Nat.zero_sub, mul_zero,
      mul_zero]
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have hZ := qBinom_succ_succ_mul_pow_sub_one_ring (q : ℤ) n k
    simp only [← qBinom_natCast] at hZ
    zify [Nat.one_le_pow (k + 1) q hq1, Nat.one_le_pow (n + 1) q hq1]; exact hZ

private lemma qBinom_succ_left_mul_pow_sub_one {q n s : ℕ} (hs : s ≤ n) :
    qBinom q (n + 1) s * (q ^ (n + 1 - s) - 1) = qBinom q n s * (q ^ (n + 1) - 1) := by
  rw [← qBinom_symm q (Nat.le_succ_of_le hs), ← qBinom_symm q hs,
    show n + 1 - s = (n - s) + 1 by omega]
  exact qBinom_succ_succ_mul_pow_sub_one q n (n - s)

/-- Trinomial symmetry for natural-number Gaussian $q$-binomial coefficients ($q \ge 2$,
$r + s \le m$): $\binom{m}{r}_q \binom{m - r}{s}_q = \binom{m}{s}_q \binom{m - s}{r}_q$. -/
theorem qBinom_mul_qBinom_sub {q m r s : ℕ} (hq : 2 ≤ q) (hrs : r + s ≤ m) :
    qBinom q m r * qBinom q (m - r) s = qBinom q m s * qBinom q (m - s) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    apply Nat.eq_of_mul_eq_mul_right
      (Nat.sub_pos_of_lt
        (lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (Nat.succ_ne_zero r) q)))
    have hm : m - r = (m - (r + 1)) + 1 := by omega
    calc
      qBinom q m (r + 1) * qBinom q (m - (r + 1)) s * (q ^ (r + 1) - 1)
        = qBinom q m (r + 1) * (q ^ (r + 1) - 1) * qBinom q (m - (r + 1)) s := by ring
      _ = qBinom q m r * (qBinom q (m - (r + 1)) s * (q ^ ((m - (r + 1)) + 1) - 1)) := by
          rw [qBinom_mul_pow_sub_one, hm]; ring
      _ = qBinom q m r * qBinom q (m - r) s * (q ^ (m - s - r) - 1) := by
          rw [← qBinom_succ_left_mul_pow_sub_one (by omega), ← hm,
            show m - r - s = m - s - r by omega]; ring
      _ = qBinom q m s * (qBinom q (m - s) r * (q ^ (m - s - r) - 1)) := by rw [ih (by omega)]; ring
      _ = qBinom q m s * qBinom q (m - s) (r + 1) * (q ^ (r + 1) - 1) := by
          rw [← qBinom_mul_pow_sub_one]; ring

/-- Diagonal monotonicity $\binom{n}{k}_q \le \binom{n+1}{k+1}_q$ on $\mathbb{N}$. -/
theorem qBinom_le_succ_succ (q n k : ℕ) : qBinom q n k ≤ qBinom q (n + 1) (k + 1) := by
  rw [qBinom_succ_succ]; exact Nat.le_add_left _ _

/-- Primary $q$-Pascal difference $\binom{v}{a}_q - \binom{v - 1}{a - 1}_q = q^a \binom{v - 1}{a}_q$
for $1 \le a$ and $1 \le v$. -/
theorem qBinom_sub_pred (q : ℕ) {v a : ℕ} (ha : 1 ≤ a) (hv : 1 ≤ v) :
    qBinom q v a - qBinom q (v - 1) (a - 1) = q ^ a * qBinom q (v - 1) a := by
  rcases v with _ | v; · omega
  rcases a with _ | a; · omega
  change qBinom q (v + 1) (a + 1) - qBinom q v a = q ^ (a + 1) * qBinom q v (a + 1)
  rw [qBinom_succ_succ, Nat.add_sub_cancel_right]

/-- Exact Hoffman eigenvalue-star ratio identity for bipartite $q$-Kneser operators ($q \ge 2$,
$1 \le a$, $1 \le b$, $a + b \le v$). -/
theorem qBinom_hoffman_bipartite_eq {q v a b : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b ≤ v) :
    (q ^ (a * (b - 1)) * qBinom q (v - a - 1) (b - 1)) *
        (qBinom q v a - qBinom q (v - 1) (a - 1)) =
      (q ^ (b * a) * qBinom q (v - b) a) * qBinom q (v - 1) (b - 1) := by
  rw [qBinom_sub_pred q ha (by omega)]
  have hexp : a * (b - 1) + a = b * a := by rw [← mul_add_one, Nat.sub_add_cancel hb, mul_comm]
  have htri := qBinom_mul_qBinom_sub (q := q) (m := v - 1) (r := a) (s := b - 1) hq (by omega)
  rw [show v - 1 - a = v - a - 1 by omega, show v - 1 - (b - 1) = v - b by omega] at htri
  calc
    q ^ (a * (b - 1)) * qBinom q (v - a - 1) (b - 1) * (q ^ a * qBinom q (v - 1) a)
      = (q ^ (a * (b - 1)) * q ^ a) * (qBinom q (v - 1) a * qBinom q (v - a - 1) (b - 1)) := by ring
    _ = q ^ (b * a) * (qBinom q (v - 1) (b - 1) * qBinom q (v - b) a) := by
          rw [← pow_add, hexp, htri]
    _ = q ^ (b * a) * qBinom q (v - b) a * qBinom q (v - 1) (b - 1) := by ring

/-- Gauss's alternating $q$-binomial vanishing identity over any commutative ring $R$:
$\sum_{j=0}^d (-1)^j q^{\binom{j}{2}} \binom{d}{j}_q = [d = 0]$. -/
theorem sum_neg_one_pow_mul_pow_choose_two_mul_qBinom {R : Type*} [CommRing R] (q : R) (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), (-1 : R) ^ j * q ^ (j.choose 2) * qBinom q d j =
      if d = 0 then 1 else 0 := by
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    let f : ℕ → R := fun k ↦ (-1 : R) ^ k * q ^ (k.choose 2 + k) * qBinom q d k
    have hc0 : Nat.choose 0 2 = 0 := rfl
    rw [Finset.sum_range_succ']
    simp only [pow_zero, hc0, one_mul, qBinom_zero_right]
    have hstep : ∑ j ∈ Finset.range (d + 1),
        (-1 : R) ^ (j + 1) * q ^ ((j + 1).choose 2) * qBinom q (d + 1) (j + 1) =
        ∑ j ∈ Finset.range (d + 1), f (j + 1) - ∑ j ∈ Finset.range (d + 1), f j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hch1 : (j + 1).choose 2 = j.choose 2 + j := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      dsimp only [f]
      rw [qBinom_succ_succ, pow_add q ((j + 1).choose 2) (j + 1), hch1, pow_succ (-1 : R)]; ring
    rw [hstep, Finset.sum_range_succ (f := fun j ↦ f (j + 1))]
    have hfd : f (d + 1) = 0 := by simp [f, qBinom_eq_zero_of_lt q (Nat.lt_succ_self d)]
    have hf0 : (1 : R) = f 0 := by simp [f, hc0]
    have hsum0 : f 0 + ∑ x ∈ Finset.range d, f (x + 1) = ∑ j ∈ Finset.range (d + 1), f j := by
      rw [add_comm, ← Finset.sum_range_succ' f d]
    rw [hfd, add_zero, hf0]; linear_combination hsum0

end GaussianBinomialIdentities

namespace Grassmann

open Finset
open scoped RealInnerProductSpace

/-! ### 1. Grassmann Slice Spaces and Incidence / Disjointness Operators -/

/-- The `k`-th Grassmann slice of `V` over `F`: the subtype of `k`-dimensional subspaces of `V`. -/
abbrev Slice (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] (k : ℕ) :=
  {A : Submodule F V // Module.finrank F A = k}

/-- Finite-type instance on `Grassmann.Slice F V k` over a finite division ring. -/
noncomputable instance instFintypeSlice (F V : Type*) [DivisionRing F]
    [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (k : ℕ) :
    Fintype (Slice F V k) :=
  have : Finite V := Module.finite_of_finite F
  Fintype.ofFinite (Slice F V k)

/-- The real Euclidean space indexed by the `k`-th Grassmann slice `Grassmann.Slice F V k`. -/
abbrev Space (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] (k : ℕ) :=
  EuclideanSpace ℝ (Slice F V k)

section Operators

variable (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- The `Nat.card` of `Grassmann.Slice F V k` is $\binom{\dim_F V}{k}_q$. -/
theorem natCard_slice (k : ℕ) :
    Nat.card (Slice F V k) = qBinom (Nat.card F) (Module.finrank F V) k :=
  Submodule.natCard_finrank_eq k

/-- The `Fintype.card` of `Grassmann.Slice F V k` is $\binom{\dim_F V}{k}_q$. -/
theorem card_slice (k : ℕ) :
    Fintype.card (Slice F V k) = qBinom (Nat.card F) (Module.finrank F V) k := by
  rw [← Nat.card_eq_fintype_card, natCard_slice]

/-- Coordinate sum formula for the Euclidean inner product on `Grassmann.Space F V k`. -/
theorem inner_space_eq {k : ℕ} (x y : Space F V k) :
    ⟪x, y⟫ = ∑ A : Slice F V k, x A * y A := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [dotProduct, star_trivial]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Linear operator `Space F V b →ₗ[ℝ] Space F V a` induced by a real kernel `K`. -/
@[expose] noncomputable def kernelOp {a b : ℕ} (K : Slice F V a → Slice F V b → ℝ) :
    Space F V b →ₗ[ℝ] Space F V a where
  toFun g := WithLp.toLp 2 fun A ↦ ∑ B : Slice F V b, K A B * g B
  map_add' f g := by ext A; simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c g := by
    ext A; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

theorem kernelOp_def {a b : ℕ} (K : Slice F V a → Slice F V b → ℝ) (g : Space F V b) :
    kernelOp F V K g = WithLp.toLp 2 fun A ↦ ∑ B : Slice F V b, K A B * g B := rfl

@[simp, grind =] theorem kernelOp_apply {a b : ℕ} (K : Slice F V a → Slice F V b → ℝ)
    (g : Space F V b) (A : Slice F V a) : kernelOp F V K g A = ∑ B : Slice F V b, K A B * g B := rfl

/-- Inclusion operator `D_{i, k} : Space F V i →ₗ[ℝ] Space F V k` summing `(D_{i, k} f)(A)` over
`i`-dimensional subspaces `I ≤ A`. -/
@[expose] noncomputable def inclOp (i k : ℕ) : Space F V i →ₗ[ℝ] Space F V k :=
  kernelOp F V fun A I ↦ @ite ℝ (I.val ≤ A.val) (Classical.propDecidable _) 1 0

/-- Adjoint upward inclusion operator `U_{k, i} : Space F V k →ₗ[ℝ] Space F V i` summing
`(U_{k, i} g)(I)` over `k`-dimensional subspaces `A ≥ I`. -/
@[expose] noncomputable def inclOpAdj (i k : ℕ) : Space F V k →ₗ[ℝ] Space F V i :=
  kernelOp F V fun I A ↦ @ite ℝ (I.val ≤ A.val) (Classical.propDecidable _) 1 0

/-- Bipartite disjointness operator `K_{a, b} : Space F V b →ₗ[ℝ] Space F V a` summing
`(K_{a, b} g)(A)` over `b`-dimensional subspaces `B` disjoint from `A`. -/
@[expose] noncomputable def disjOp (a b : ℕ) : Space F V b →ₗ[ℝ] Space F V a :=
  kernelOp F V fun A B ↦ @ite ℝ (Disjoint A.val B.val) (Classical.propDecidable _) 1 0

/-- Adjacency operator `K_{k, k}` of the $q$-Kneser graph on `Grassmann.Space F V k`. -/
@[expose] noncomputable def kneserOp (k : ℕ) : Space F V k →ₗ[ℝ] Space F V k := disjOp F V k k

theorem inclOp_def (i k : ℕ) : inclOp F V i k =
    kernelOp F V fun A I ↦ @ite ℝ (I.val ≤ A.val) (Classical.propDecidable _) 1 0 := rfl

theorem inclOpAdj_def (i k : ℕ) : inclOpAdj F V i k =
    kernelOp F V fun I A ↦ @ite ℝ (I.val ≤ A.val) (Classical.propDecidable _) 1 0 := rfl

theorem disjOp_def (a b : ℕ) : disjOp F V a b =
    kernelOp F V fun A B ↦ @ite ℝ (Disjoint A.val B.val) (Classical.propDecidable _) 1 0 := rfl

theorem kneserOp_def (k : ℕ) : kneserOp F V k = disjOp F V k k := rfl

@[simp, grind =] theorem inclOp_apply (i k : ℕ) (f : Space F V i) (A : Slice F V k) :
    inclOp F V i k f A =
      ∑ I : Slice F V i, @ite ℝ (I.val ≤ A.val) (Classical.propDecidable _) (f I) 0 := by
  rw [inclOp_def, kernelOp_apply]
  exact sum_congr rfl fun I _ ↦ by by_cases h : I.val ≤ A.val <;> simp [h]

@[simp, grind =] theorem inclOpAdj_apply (i k : ℕ) (g : Space F V k) (I : Slice F V i) :
    inclOpAdj F V i k g I =
      ∑ A : Slice F V k, @ite ℝ (I.val ≤ A.val) (Classical.propDecidable _) (g A) 0 := by
  rw [inclOpAdj_def, kernelOp_apply]
  exact sum_congr rfl fun A _ ↦ by by_cases h : I.val ≤ A.val <;> simp [h]

@[simp, grind =] theorem disjOp_apply (a b : ℕ) (g : Space F V b) (A : Slice F V a) :
    disjOp F V a b g A =
      ∑ B : Slice F V b, @ite ℝ (Disjoint A.val B.val) (Classical.propDecidable _) (g B) 0 := by
  rw [disjOp_def, kernelOp_apply]
  exact sum_congr rfl fun B _ ↦ by by_cases h : Disjoint A.val B.val <;> simp [h]

@[simp, grind =] theorem kneserOp_apply (k : ℕ) (g : Space F V k) (A : Slice F V k) :
    kneserOp F V k g A =
      ∑ B : Slice F V k, @ite ℝ (Disjoint A.val B.val) (Classical.propDecidable _) (g B) 0 := by
  rw [kneserOp_def, disjOp_apply]

/-- Adjointness `⟪inclOp F V i k f, g⟫ = ⟪f, inclOpAdj F V i k g⟫`. -/
theorem inner_inclOp_eq_inner_inclOpAdj (i k : ℕ) (f : Space F V i) (g : Space F V k) :
    ⟪inclOp F V i k f, g⟫ = ⟪f, inclOpAdj F V i k g⟫ := by
  simp only [inner_space_eq, inclOp_apply, inclOpAdj_apply, sum_mul, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun I _ ↦ sum_congr rfl fun A _ ↦ ?_
  by_cases h : I.val ≤ A.val <;> simp [h, mul_comm]

/-- Adjointness `⟪disjOp F V a b g, f⟫ = ⟪g, disjOp F V b a f⟫`. -/
theorem inner_disjOp_eq (a b : ℕ) (g : Space F V b) (f : Space F V a) :
    ⟪disjOp F V a b g, f⟫ = ⟪g, disjOp F V b a f⟫ := by
  simp only [inner_space_eq, disjOp_apply, sum_mul, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ ?_
  by_cases h : Disjoint A.val B.val
  · simp [h, h.symm]
  · simp [h, show ¬ Disjoint B.val A.val from fun hd ↦ h hd.symm]

/-- The $q$-Kneser adjacency operator `kneserOp F V k` is symmetric on `Grassmann.Space F V k`. -/
theorem kneserOp_isSymmetric (k : ℕ) : (kneserOp F V k).IsSymmetric := fun x y ↦ by
  rw [kneserOp_def, inner_disjOp_eq]

/-- Evaluation of the degree-`0` inclusion operator `inclOp F V 0 k`. -/
theorem inclOp_zero_apply (k : ℕ) (f : Space F V 0) (A : Slice F V k) :
    inclOp F V 0 k f A = f ⟨⊥, finrank_bot F V⟩ := by
  let b₀ : Slice F V 0 := ⟨⊥, finrank_bot F V⟩
  rw [inclOp_apply, sum_eq_single b₀
    (fun I _ hI ↦ absurd (Subtype.ext (Submodule.finrank_eq_zero.mp I.property)) hI)
    (fun h ↦ absurd (mem_univ _) h)]; simp [show b₀.val ≤ A.val from bot_le, b₀]

/-- Composition law `D_{m, k} ∘ D_{j, m} = qBinom q (k - j) (m - j) • D_{j, k}` for `j ≤ m`. -/
theorem inclOp_comp_inclOp {j m k : ℕ} (hjm : j ≤ m) (f : Space F V j) :
    inclOp F V m k (inclOp F V j m f) =
      (qBinom (Nat.card F) (k - j) (m - j) : ℝ) • inclOp F V j k f := by
  classical
  ext A; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, inclOp_apply, mul_sum]
  have hswap : ∀ M : Slice F V m,
      (if M.val ≤ A.val then ∑ J : Slice F V j, if J.val ≤ M.val then f J else 0 else 0) =
      ∑ J : Slice F V j, if J.val ≤ M.val ∧ M.val ≤ A.val then f J else 0 := fun M ↦ by
    by_cases hMA : M.val ≤ A.val <;> simp [hMA]
  simp_rw [hswap]; rw [sum_comm]
  refine sum_congr rfl fun J _ ↦ ?_
  by_cases hJA : J.val ≤ A.val
  · simp only [hJA, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul]
    congr 1; rw [card_filter_univ_eq_natCard]
    have hcard : Nat.card {M : Slice F V m // J.val ≤ M.val ∧ M.val ≤ A.val} =
        Nat.card {M : Submodule F V //
          J.val ≤ M ∧ M ≤ A.val ∧ Module.finrank F M = Module.finrank F J.val + (m - j)} :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.val.val, x.property.1, x.property.2, by rw [x.val.property,
            J.property, Nat.add_sub_of_le hjm]⟩
          invFun := fun y ↦
            ⟨⟨y.val, y.property.2.2.trans
                (by rw [J.property, Nat.add_sub_of_le hjm])⟩, y.property.1, y.property.2.1⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl }
    rw [hcard, Submodule.natCard_le_and_le_and_finrank_eq hJA (m -
        j), A.property, J.property, qBinom_natCast]
  · simp only [hJA, ↓reduceIte, mul_zero]
    exact sum_eq_zero fun M _ ↦ by
      simp [show ¬ (J.val ≤ M.val ∧ M.val ≤ A.val) from fun h ↦ hJA (h.1.trans h.2)]

/-- Adjoint composition law `U_{m, j} ∘ U_{k, m} = qBinom q (k - j) (m - j) • U_{k, j}`
(`j ≤ m`). -/
theorem inclOpAdj_comp_inclOpAdj {j m k : ℕ} (hjm : j ≤ m) (g : Space F V k) :
    inclOpAdj F V j m (inclOpAdj F V m k g) =
      (qBinom (Nat.card F) (k - j) (m - j) : ℝ) • inclOpAdj F V j k g := by
  let d : Space F V j := inclOpAdj F V j m (inclOpAdj F V m k g) -
    (qBinom (Nat.card F) (k - j) (m - j) : ℝ) • inclOpAdj F V j k g
  have hinner : ∀ f : Space F V j, ⟪f, d⟫ = 0 := fun f ↦ by
    dsimp only [d]; rw [inner_sub_right, ← inner_inclOp_eq_inner_inclOpAdj,
      ← inner_inclOp_eq_inner_inclOpAdj, inclOp_comp_inclOp F V hjm, inner_smul_left,
      inner_smul_right, inner_inclOp_eq_inner_inclOpAdj]; simp
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ) (x := d)).mp (hinner d))

@[simp] theorem inclOp_self_eq_id (k : ℕ) (f : Space F V k) : inclOp F V k k f = f := by
  ext A; rw [inclOp_apply, sum_eq_single A (fun I _ hIA ↦ by
    simp [show ¬ I.val ≤ A.val from fun h ↦
      hIA (Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (by rw [I.property, A.property])))])
    (fun h ↦ absurd (mem_univ A) h)]; simp

@[simp] theorem inclOpAdj_self_eq_id (k : ℕ) (g : Space F V k) : inclOpAdj F V k k g = g := by
  let d : Space F V k := inclOpAdj F V k k g - g
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ) (x := d)).mp (by
    dsimp only [d]; rw [inner_sub_right, ← inner_inclOp_eq_inner_inclOpAdj, inclOp_self_eq_id,
      sub_self]))

/-- The inclusion operator `inclOp F V i k` vanishes when `k < i`. -/
theorem inclOp_eq_zero_of_lt {i k : ℕ} (hki : k < i) (f : Space F V i) :
    inclOp F V i k f = 0 := by
  ext A; rw [inclOp_apply]; simp only [WithLp.ofLp_zero, Pi.zero_apply]
  refine sum_eq_zero fun I _ ↦ ?_
  have hnot : ¬ I.val ≤ A.val := fun h ↦ by
    have hle := Submodule.finrank_mono h; rw [I.property, A.property] at hle; omega
  simp [hnot]

/-! ### 2. Inclusion Subspaces and Orthogonal Harmonic Decomposition -/

/-- The `i`-th inclusion subspace `W_{k, i} = range (inclOp F V i k)` of `Grassmann.Space F V k`. -/
@[expose] noncomputable def inclSubspace (k i : ℕ) : Submodule ℝ (Space F V k) :=
  LinearMap.range (inclOp F V i k)

/-- The `i`-th harmonic subspace `V_{k, i}` of `Grassmann.Space F V k`, defined by
`V_{k, 0} = W_{k, 0}` and `V_{k, i + 1} = W_{k, i + 1} ⊓ (W_{k, i})ᗮ`. -/
@[expose] noncomputable def harmonicSubspace (k : ℕ) : ℕ → Submodule ℝ (Space F V k)
  | 0 => inclSubspace F V k 0
  | i + 1 => inclSubspace F V k (i + 1) ⊓ (inclSubspace F V k i)ᗮ

end Operators

section HarmonicDecomposition

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

theorem inclSubspace_def (k i : ℕ) :
    inclSubspace F V k i = LinearMap.range (inclOp F V i k) := rfl

@[simp, grind =] theorem mem_inclSubspace_iff {k i : ℕ} {g : Space F V k} :
    g ∈ inclSubspace F V k i ↔ ∃ f : Space F V i, inclOp F V i k f = g := Iff.rfl

theorem harmonicSubspace_def (k i : ℕ) : harmonicSubspace F V k i =
    match i with
    | 0 => inclSubspace F V k 0
    | j + 1 => inclSubspace F V k (j + 1) ⊓ (inclSubspace F V k j)ᗮ := by cases i <;> rfl

@[simp, grind =] theorem harmonicSubspace_zero (k : ℕ) :
    harmonicSubspace F V k 0 = inclSubspace F V k 0 := rfl

@[simp, grind =] theorem harmonicSubspace_succ (k i : ℕ) :
    harmonicSubspace F V k (i + 1) = inclSubspace F V k (i + 1) ⊓ (inclSubspace F V k i)ᗮ := rfl

/-- The orthogonal complement of `inclSubspace F V k i` is `ker (inclOpAdj F V i k)`. -/
theorem orthogonal_inclSubspace_eq_ker_inclOpAdj (k i : ℕ) :
    (inclSubspace F V k i)ᗮ = LinearMap.ker (inclOpAdj F V i k) := by
  ext g
  simp only [Submodule.mem_orthogonal, inclSubspace_def, LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · intro hg; exact (inner_self_eq_zero (𝕜 := ℝ) (x := inclOpAdj F V i k g)).mp
      (by rw [← inner_inclOp_eq_inner_inclOpAdj F V]; exact hg _ ⟨_, rfl⟩)
  · rintro hg u ⟨f, rfl⟩; rw [inner_inclOp_eq_inner_inclOpAdj F V, hg, inner_zero_right]

/-- Monotonicity of kernels of `inclOpAdj` for `j ≤ m ≤ k`. -/
theorem ker_inclOpAdj_mono {j m k : ℕ} (hjm : j ≤ m) (hmk : m ≤ k) {g : Space F V k}
    (hg : inclOpAdj F V m k g = 0) : inclOpAdj F V j k g = 0 := by
  have h := inclOpAdj_comp_inclOpAdj F V hjm g; rw [hg, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left
    (qBinom_pos (q := (Nat.card F : ℝ)) (Nat.cast_nonneg _) (by omega)).ne'

/-- Inclusion subspaces form a monotone chain `W_{k, j} ≤ W_{k, m}` for `j ≤ m ≤ k`. -/
theorem inclSubspace_mono {k j m : ℕ} (hjm : j ≤ m) (hmk : m ≤ k) :
    inclSubspace F V k j ≤ inclSubspace F V k m := by
  rintro g ⟨f, rfl⟩
  have hpos : (0 : ℝ) < (qBinom (Nat.card F) (k - j) (m - j) : ℝ) :=
    qBinom_pos (Nat.cast_nonneg _) (by omega)
  exact ⟨((qBinom (Nat.card F) (k - j) (m - j) : ℝ)⁻¹) • inclOp F V j m f, by
    rw [map_smul, inclOp_comp_inclOp F V hjm, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]⟩

/-- The top inclusion subspace `inclSubspace F V k k` is the entire space `⊤`. -/
@[simp] theorem inclSubspace_self (k : ℕ) : inclSubspace F V k k = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ ⟨g, inclOp_self_eq_id F V k g⟩

/-- Level-`0` inclusion subspace consists precisely of the constant functions on `Slice F V k`. -/
theorem mem_inclSubspace_zero_iff {k : ℕ} {g : Space F V k} :
    g ∈ inclSubspace F V k 0 ↔ ∃ c : ℝ, ∀ A : Slice F V k, g A = c :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ⟨⊥, finrank_bot F V⟩, fun A ↦ hf ▸ inclOp_zero_apply F V k f A⟩,
   fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 fun _ ↦ c, by ext A; rw [inclOp_zero_apply, hc A]⟩⟩

/-- Each harmonic subspace `harmonicSubspace F V k i` is contained in `inclSubspace F V k i`. -/
theorem harmonicSubspace_le_inclSubspace (k i : ℕ) :
    harmonicSubspace F V k i ≤ inclSubspace F V k i := by
  cases i <;> [exact le_rfl; exact inf_le_left]

/-- Distinct harmonic subspaces `V_{k, i}` and `V_{k, j}` (`i, j ≤ k`, `i ≠ j`) are orthogonal. -/
theorem harmonicSubspace_orthogonal {k i j : ℕ} (hik : i ≤ k) (hjk : j ≤ k) (hij : i ≠ j)
    {x y : Space F V k} (hx : x ∈ harmonicSubspace F V k i)
    (hy : y ∈ harmonicSubspace F V k j) : ⟪x, y⟫ = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rcases j with _ | j; · omega
    exact hy.2 x
      (inclSubspace_mono (by omega) (by omega) (harmonicSubspace_le_inclSubspace k i hx))
  · rcases i with _ | i; · omega
    rw [real_inner_comm]
    exact hx.2 y
      (inclSubspace_mono (by omega) (by omega) (harmonicSubspace_le_inclSubspace k j hy))

/-- Every vector in `inclSubspace F V k m` (`m ≤ k`) decomposes over `harmonicSubspace F V k i`. -/
theorem exists_decomp_inclSubspace {k m : ℕ} (hmk : m ≤ k) {g : Space F V k}
    (hg : g ∈ inclSubspace F V k m) :
    ∃ h : Fin (m + 1) → Space F V k,
      (∀ i : Fin (m + 1), h i ∈ harmonicSubspace F V k i.val) ∧ g = ∑ i : Fin (m + 1), h i := by
  induction m generalizing g with
  | zero => exact ⟨fun _ ↦ g, fun i ↦ by rw [Nat.lt_one_iff.mp i.isLt]; exact hg, by simp⟩
  | succ m ih =>
    let g₁ : Space F V k := (inclSubspace F V k m).starProjection g
    have hg₁ : g₁ ∈ inclSubspace F V k m := Submodule.starProjection_apply_mem _ g
    have hg₂ : g - g₁ ∈ harmonicSubspace F V k (m + 1) :=
      ⟨Submodule.sub_mem _ hg (inclSubspace_mono (Nat.le_succ m) hmk hg₁),
        Submodule.sub_starProjection_mem_orthogonal g⟩
    rcases ih (Nat.le_of_succ_le hmk) hg₁ with ⟨h, hh, hg₁_eq⟩
    refine ⟨Fin.snoc h (g - g₁), Fin.lastCases (by simpa using hg₂)
      (fun i ↦ by simpa [Fin.val_castSucc] using hh i), ?_⟩
    rw [Fin.sum_univ_castSucc]; simp [← hg₁_eq]

/-- Pythagorean identity for any orthogonal harmonic decomposition in `Grassmann.Space F V k`. -/
theorem norm_sq_eq_sum_of_decomp {k : ℕ} {g : Space F V k} {h : Fin (k + 1) → Space F V k}
    (hh : ∀ i : Fin (k + 1), h i ∈ harmonicSubspace F V k i.val) (hg : g = ∑ i : Fin (k + 1), h i) :
    ‖g‖ ^ 2 = ∑ i : Fin (k + 1), ‖h i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]; conv_lhs => rw [hg]
  rw [sum_inner]; refine sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, sum_eq_single i (fun j _ hji ↦
    harmonicSubspace_orthogonal (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt)
      (Fin.val_ne_of_ne hji.symm) (hh i) (hh j)) (fun hi ↦ absurd (mem_univ i) hi)]
  exact real_inner_self_eq_norm_sq (h i)

/-- Orthogonal harmonic decomposition of `Grassmann.Space F V k` with Pythagorean norm identity. -/
theorem exists_decomp_space (k : ℕ) (g : Space F V k) :
    ∃ h : Fin (k + 1) → Space F V k, (∀ i : Fin (k + 1), h i ∈ harmonicSubspace F V k i.val) ∧
      g = ∑ i : Fin (k + 1), h i ∧ ‖g‖ ^ 2 = ∑ i : Fin (k + 1), ‖h i‖ ^ 2 := by
  obtain ⟨h, hh, hg⟩ := exists_decomp_inclSubspace le_rfl (by simp : g ∈ inclSubspace F V k k)
  exact ⟨h, hh, hg, norm_sq_eq_sum_of_decomp hh hg⟩

/-- Exact squared-norm formula for the degree-`0` harmonic component `h 0` (`k ≤ finrank F V`). -/
theorem norm_sq_harmonic_zero {k : ℕ} (hkV : k ≤ Module.finrank F V) {g : Space F V k}
    {h : Fin (k + 1) → Space F V k} (hh : ∀ i : Fin (k + 1), h i ∈ harmonicSubspace F V k i.val)
    (hg : g = ∑ i : Fin (k + 1), h i) :
    ‖h 0‖ ^ 2 =
      (∑ A : Slice F V k, g A) ^ 2 / (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) := by
  let e₀ : Space F V k := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have he₀_mem : e₀ ∈ harmonicSubspace F V k 0 := mem_inclSubspace_zero_iff.mpr ⟨1, fun _ ↦ rfl⟩
  obtain ⟨c, hc⟩ := mem_inclSubspace_zero_iff.mp (hh 0)
  have hc_eq : h 0 = c • e₀ := by ext A; simp [e₀, hc A]
  have hinner_g : ⟪e₀, g⟫ = c * ⟪e₀, e₀⟫ := by
    rw [hg, inner_sum, sum_eq_single (0 : Fin (k + 1))
      (fun i _ hi0 ↦ harmonicSubspace_orthogonal (Nat.zero_le k) (Nat.lt_succ_iff.mp i.isLt)
        (fun hval ↦ hi0 (Fin.ext hval.symm)) he₀_mem (hh i))
      (fun h0 ↦ absurd (mem_univ _) h0), hc_eq, inner_smul_right]
  have he₀_sum : ⟪e₀, g⟫ = ∑ A : Slice F V k, g A := by rw [inner_space_eq]; simp [e₀]
  have he₀_sq : ⟪e₀, e₀⟫ = (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) := by
    rw [inner_space_eq]; simp [e₀, card_slice, qBinom_natCast]
  have hpos : (0 : ℝ) < (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) :=
    qBinom_pos (Nat.cast_nonneg _) hkV
  have hc_val :
      c = (∑ A : Slice F V k, g A) / (qBinom (Nat.card F) (Module.finrank F V) k : ℝ) := by
    rw [he₀_sum, he₀_sq] at hinner_g; exact (eq_div_iff hpos.ne').mpr hinner_g.symm
  rw [← real_inner_self_eq_norm_sq, hc_eq, inner_smul_left, inner_smul_right, he₀_sq, hc_val]
  simp only [conj_trivial]; field_simp [hpos.ne']

end HarmonicDecomposition

/-! ### 3. $q$-Möbius Inversion and Exact Eigenvalues of Disjointness Operators -/

section Eigenvalues

private lemma space_sum_apply {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {ι : Type*} {k : ℕ} (s : Finset ι) (v : ι → Space F V k) (A : Slice F V k) :
    (∑ j ∈ s, v j) A = ∑ j ∈ s, v j A := by
  classical
  induction s using Finset.induction_on with | empty => rfl | insert _ _ hj ih => simp [hj, ih]

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- $q$-Möbius inversion identity on finite-dimensional subspaces:
$\sum_{j=0}^{\dim_F I} (-1)^j q^{\binom{j}{2}} \#\{J \le I \sqcap A : \dim_F J = j\} =
[\mathrm{Disjoint}\,I\,A]$. -/
theorem sum_qMobius_inf_eq_ite_disjoint (I A : Submodule F V) [Decidable (Disjoint I A)] :
    ∑ j ∈ range (Module.finrank F I + 1),
      (-1 : ℝ) ^ j * (Nat.card F : ℝ) ^ (j.choose 2) *
        (Nat.card {J : Submodule F V // J ≤ I ⊓ A ∧ Module.finrank F J = j} : ℝ) =
      if Disjoint I A then 1 else 0 := by
  have hcard : ∀ j : ℕ, (Nat.card {J : Submodule F V // J ≤ I ⊓ A ∧ Module.finrank F J = j} : ℝ) =
      qBinom (Nat.card F : ℝ) (Module.finrank F ↥(I ⊓ A)) j := fun j ↦ by
    rw [Submodule.natCard_le_and_finrank_eq (I ⊓ A) j, qBinom_natCast]
  simp_rw [hcard]
  have hd_le : Module.finrank F ↥(I ⊓ A) ≤ Module.finrank F I := Submodule.finrank_mono inf_le_left
  rw [← sum_subset (range_mono (Nat.succ_le_succ hd_le)) fun j _ hj ↦ by
    rw [qBinom_eq_zero_of_lt _ (by simp only [mem_range] at hj; omega), mul_zero]]
  rw [sum_neg_one_pow_mul_pow_choose_two_mul_qBinom]
  have hiff : Module.finrank F ↥(I ⊓ A) = 0 ↔ Disjoint I A := by
    rw [Submodule.finrank_eq_zero, disjoint_iff]
  by_cases h : Disjoint I A <;> simp [h, hiff]

/-- Exact count of `b`-dimensional subspaces containing a fixed `i`-subspace `I` (`i ≤ b`) and
disjoint from a fixed `a`-subspace `A` when `Disjoint I A`:
$q^{a(b - i)} \binom{\dim_F V - a - i}{b - i}_q$. -/
theorem natCard_slice_le_and_disjoint {i a b : ℕ} (hib : i ≤ b) {I A : Submodule F V}
    (hI : Module.finrank F I = i) (hA : Module.finrank F A = a) (hIA : Disjoint I A) :
    Nat.card {B : Slice F V b // I ≤ B.val ∧ Disjoint B.val A} =
      (Nat.card F) ^ (a * (b - i)) *
        qBinom (Nat.card F) (Module.finrank F V - a - i) (b - i) := by
  let W₀ : Submodule F (V ⧸ I) := (I ⊔ A).map I.mkQ
  have hsup_dim : Module.finrank F ↥(I ⊔ A) = i + a := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq I A
    rwa [hIA.eq_bot, finrank_bot, add_zero, hI, hA] at hgrass
  have hW₀ : Module.finrank F W₀ = a := by
    rw [Submodule.finrank_map_mkQ_eq le_sup_left, hsup_dim, hI]; omega
  have hquot_dim : Module.finrank F (V ⧸ I) = Module.finrank F V - i := by
    have hq := I.finrank_quotient_add_finrank; omega
  have hdisj_iff : ∀ {B : Submodule F V} (hIB : I ≤ B),
      Disjoint B A ↔ B.map I.mkQ ⊓ W₀ = ⊥ := fun {B} hIB ↦ by
    rw [← disjoint_iff, Submodule.disjoint_map_mkQ_iff hIB le_sup_left]
    refine ⟨fun hBA ↦ le_antisymm (fun x hx ↦ ?_) (le_inf hIB le_sup_left),
      fun hInt ↦ disjoint_iff.mpr (le_bot_iff.mp fun x hx ↦ ?_)⟩
    · rcases Submodule.mem_inf.mp hx with ⟨hxB, hxIA⟩
      obtain ⟨u, huI, w, hwA, hux⟩ := Submodule.mem_sup.mp hxIA
      rw [← hux] at hxB ⊢
      have hw0 : w = 0 := hBA.le_bot ⟨by simpa using sub_mem hxB (hIB huI), hwA⟩
      rw [hw0, add_zero]; exact huI
    · rcases Submodule.mem_inf.mp hx with ⟨hxB, hxA⟩
      exact hIA.le_bot ⟨hInt ▸ Submodule.mem_inf.mpr ⟨hxB, Submodule.mem_sup_right hxA⟩, hxA⟩
  have hmap_self : ∀ U : Submodule F (V ⧸ I), (U.comap I.mkQ).map I.mkQ = U := fun U ↦
    Submodule.map_comap_eq_self ((Submodule.range_mkQ I).symm ▸ le_top)
  have hbij : Nat.card {B : Slice F V b // I ≤ B.val ∧ Disjoint B.val A} =
      Nat.card {U : Submodule F (V ⧸ I) //
        Module.finrank F U = Module.finrank F (⊥ : Submodule F (V ⧸ I)) + (b - i) ∧ U ⊓ W₀ = ⊥} :=
    Nat.card_congr
      { toFun := fun B ↦ ⟨B.val.val.map I.mkQ,
          by rw [Submodule.finrank_map_mkQ_eq B.property.1, B.val.property, hI, finrank_bot,
              zero_add],
          (hdisj_iff B.property.1).mp B.property.2⟩
        invFun := fun U ↦ ⟨⟨U.val.comap I.mkQ, by
          have h1 := Submodule.finrank_map_mkQ_eq (Submodule.le_comap_mkQ I U.val)
          have h2 := Submodule.finrank_mono (Submodule.le_comap_mkQ I U.val)
          have hU : Module.finrank F U.val = b - i :=
              U.property.1.trans (by rw [finrank_bot, zero_add])
          rw [hmap_self U.val, hU, hI] at h1; rw [hI] at h2; omega⟩,
          Submodule.le_comap_mkQ I U.val, by
            rw [hdisj_iff (Submodule.le_comap_mkQ I U.val), hmap_self U.val]; exact U.property.2⟩
        left_inv := fun B ↦ Subtype.ext (Subtype.ext
          (by simpa [Submodule.comap_map_mkQ I] using sup_eq_right.mpr B.property.1))
        right_inv := fun U ↦ Subtype.ext (hmap_self U.val) }
  rw [hbij, Submodule.natCard_finrank_eq_add_and_inf_eq W₀ ⊥ bot_le (b - i),
    finrank_bot, hW₀, hquot_dim, Nat.sub_zero, mul_comm,
    show Module.finrank F V - i - a = Module.finrank F V - a - i by omega]

/-- Exact intertwining $K_{a, b} \circ D_{i, b} = q^{a(b - i)} \binom{v - a - i}{b - i}_q K_{a, i}$
for `i ≤ b`. -/
theorem disjOp_comp_inclOp_eq_smul_disjOp {a b i : ℕ} (hib : i ≤ b) (f : Space F V i) :
    disjOp F V a b (inclOp F V i b f) =
      ((Nat.card F : ℝ) ^ (a * (b - i)) *
        (qBinom (Nat.card F) (Module.finrank F V - a - i) (b - i) : ℝ)) • disjOp F V a i f := by
  classical
  ext A; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, disjOp_apply, mul_sum]
  have hswap : ∀ B : Slice F V b, (if Disjoint A.val B.val then inclOp F V i b f B else 0) =
      ∑ I : Slice F V i, if I.val ≤ B.val ∧ Disjoint B.val A.val then f I else 0 := fun B ↦ by
    rw [inclOp_apply]; by_cases hAB : Disjoint A.val B.val
    · simp [hAB, hAB.symm]
    · simp [hAB, show ¬ Disjoint B.val A.val from fun h ↦ hAB h.symm]
  simp_rw [hswap]; rw [sum_comm]; refine sum_congr rfl fun I _ ↦ ?_
  by_cases hAI : Disjoint A.val I.val
  · simp only [hAI, ↓reduceIte, ← sum_filter, sum_const, nsmul_eq_mul]
    congr 1; rw [card_filter_univ_eq_natCard, natCard_slice_le_and_disjoint hib I.property
        A.property hAI.symm]
    push_cast; rw [qBinom_natCast]
  · simp only [hAI, ↓reduceIte, mul_zero]
    refine sum_eq_zero fun B _ ↦ ?_
    have hnot : ¬ (I.val ≤ B.val ∧ Disjoint B.val A.val) :=
      fun ⟨hIB, hBA⟩ ↦ hAI (hBA.symm.mono_right hIB)
    simp [hnot]

/-- Operator expansion $K_{a, b} = \sum_{j=0}^b (-1)^j q^{\binom{j}{2}} D_{j, a} \circ U_{b, j}$. -/
theorem disjOp_eq_sum_inclOp_comp_inclOpAdj (a b : ℕ) (g : Space F V b) :
    disjOp F V a b g = ∑ j ∈ range (b + 1),
      ((-1 : ℝ) ^ j * (Nat.card F : ℝ) ^ (j.choose 2)) • inclOp F V j a (inclOpAdj F V j b g) := by
  classical
  ext A; rw [disjOp_apply, space_sum_apply]
  have hmob : ∀ B : Slice F V b, (if Disjoint A.val B.val then g B else 0) =
      ∑ j ∈ range (b + 1), (-1 : ℝ) ^ j * (Nat.card F : ℝ) ^ (j.choose 2) *
        (∑ J : Slice F V j, if J.val ≤ B.val ∧ J.val ≤ A.val then g B else 0) := fun B ↦ by
    have hm := sum_qMobius_inf_eq_ite_disjoint B.val A.val; rw [B.property] at hm
    have hdisj_eq : (if Disjoint A.val B.val then g B else 0) =
        (if Disjoint B.val A.val then (1 : ℝ) else 0) * g B := by
      by_cases h : Disjoint A.val B.val
      · simp [h, h.symm]
      · simp [h, show ¬ Disjoint B.val A.val from fun hd ↦ h hd.symm]
    rw [hdisj_eq, ← hm, sum_mul]; refine sum_congr rfl fun j _ ↦ ?_
    have hJcard :
        (Nat.card {J : Submodule F V // J ≤ B.val ⊓ A.val ∧ Module.finrank F J = j} : ℝ) * g B =
          ∑ J : Slice F V j, if J.val ≤ B.val ∧ J.val ≤ A.val then g B else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_univ_eq_natCard]
      congr 1; exact congr_arg Nat.cast (Nat.card_congr
        { toFun := fun x ↦ ⟨⟨x.val, x.property.2⟩, le_inf_iff.mp x.property.1⟩
          invFun := fun y ↦ ⟨y.val.val, le_inf_iff.mpr y.property, y.val.property⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) })
    rw [mul_assoc (_ * _), hJcard]
  simp_rw [hmob]; rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, inclOp_apply, inclOpAdj_apply]
  rw [← mul_sum]; congr 1
  have hpull : ∀ B : Slice F V b,
      (∑ J : Slice F V j, if J.val ≤ B.val ∧ J.val ≤ A.val then g B else 0) =
        ∑ J : Slice F V j, if J.val ≤ A.val then (if J.val ≤ B.val then g B else 0) else 0 :=
            fun B ↦
    sum_congr rfl fun J _ ↦ by
      by_cases hJA : J.val ≤ A.val <;> by_cases hJB : J.val ≤ B.val <;> simp [hJA, hJB]
  simp_rw [hpull]; rw [sum_comm]
  exact sum_congr rfl fun J _ ↦ by by_cases hJA : J.val ≤ A.val <;> simp [hJA]

/-- Action of `disjOp F V a b` on the degree-`0` inclusion subspace `inclOp F V 0 b`. -/
theorem disjOp_inclOp_zero (a b : ℕ) (f : Space F V 0) :
    disjOp F V a b (inclOp F V 0 b f) =
      ((Nat.card F : ℝ) ^ (a * b) *
        (qBinom (Nat.card F) (Module.finrank F V - a) b : ℝ)) • inclOp F V 0 a f := by
  have hc0 : Nat.choose 0 2 = 0 := rfl
  rw [disjOp_comp_inclOp_eq_smul_disjOp (Nat.zero_le b), disjOp_eq_sum_inclOp_comp_inclOpAdj]
  simp [hc0]

/-- Triangular intertwining of `disjOp F V a b ∘ inclOp F V i b` modulo
`inclSubspace F V a (i - 1)` when `i ≤ b` and `i - 1 ≤ a`. -/
theorem disjOp_inclOp_sub_mem_inclSubspace {a b i : ℕ} (hib : i ≤ b) (hia : i - 1 ≤ a)
    (f : Space F V i) :
    disjOp F V a b (inclOp F V i b f) -
      ((-1 : ℝ) ^ i * (Nat.card F : ℝ) ^ (a * (b - i) + i.choose 2) *
        (qBinom (Nat.card F) (Module.finrank F V - a - i) (b - i) : ℝ)) •
        inclOp F V i a f ∈ inclSubspace F V a (i - 1) := by
  cases i with
  | zero =>
    have hc0 : Nat.choose 0 2 = 0 := rfl; rw [disjOp_inclOp_zero]
    simp only [Nat.sub_zero, pow_zero, hc0, add_zero, one_mul, sub_self]
    exact Submodule.zero_mem _
  | succ m =>
    simp only [Nat.add_sub_cancel] at hia ⊢
    rw [disjOp_comp_inclOp_eq_smul_disjOp hib, disjOp_eq_sum_inclOp_comp_inclOpAdj,
      sum_range_succ, smul_add, inclOpAdj_self_eq_id, smul_smul]
    have hcoeff : (Nat.card F : ℝ) ^ (a * (b - (m + 1))) *
        (qBinom (Nat.card F) (Module.finrank F V - a - (m + 1)) (b - (m + 1)) : ℝ) *
        ((-1 : ℝ) ^ (m + 1) * (Nat.card F : ℝ) ^ ((m + 1).choose 2)) =
        (-1 : ℝ) ^ (m + 1) * (Nat.card F : ℝ) ^ (a * (b - (m + 1)) + (m + 1).choose 2) *
        (qBinom (Nat.card F) (Module.finrank F V - a - (m + 1)) (b - (m + 1)) : ℝ) := by
      rw [pow_add]; ring
    rw [hcoeff, add_sub_cancel_right]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦
      inclSubspace_mono (Nat.lt_succ_iff.mp (mem_range.mp hj)) hia
        (Submodule.smul_mem _ _ ⟨inclOpAdj F V j (m + 1) f, rfl⟩))

/-- The disjointness operator `disjOp F V a b` maps `inclSubspace F V b m` into
`inclSubspace F V a m` whenever `m ≤ a` and `m ≤ b`. -/
theorem disjOp_mem_inclSubspace {a b m : ℕ} (hma : m ≤ a) (hmb : m ≤ b) {x : Space F V b}
    (hx : x ∈ inclSubspace F V b m) : disjOp F V a b x ∈ inclSubspace F V a m := by
  obtain ⟨f, rfl⟩ := hx
  rw [disjOp_comp_inclOp_eq_smul_disjOp hmb, disjOp_eq_sum_inclOp_comp_inclOpAdj]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦
    inclSubspace_mono (Nat.lt_succ_iff.mp (mem_range.mp hj)) hma
      (Submodule.smul_mem _ _ ⟨inclOpAdj F V j m f, rfl⟩))

/-- The disjointness operator `disjOp F V a b` maps the orthogonal complement of
`inclSubspace F V b 0` into the orthogonal complement of `inclSubspace F V a 0`. -/
theorem disjOp_mem_orthogonal_inclSubspace_zero (a b : ℕ) {u : Space F V b}
    (hu : u ∈ (inclSubspace F V b 0)ᗮ) : disjOp F V a b u ∈ (inclSubspace F V a 0)ᗮ := by
  rw [Submodule.mem_orthogonal] at hu ⊢; intro w hw
  rw [real_inner_comm, inner_disjOp_eq, real_inner_comm]
  exact hu _ (disjOp_mem_inclSubspace (Nat.zero_le b) (Nat.zero_le a) hw)

private lemma symmetric_eigenvalue_of_sub_mem {k m : ℕ} {T : Space F V k →ₗ[ℝ] Space F V k}
    (hSymm : T.IsSymmetric) (hInv : ∀ w ∈ inclSubspace F V k m, T w ∈ inclSubspace F V k m)
    {g : Space F V k} (hg_orth : g ∈ (inclSubspace F V k m)ᗮ) {c : ℝ}
    (hsub : T g - c • g ∈ inclSubspace F V k m) : T g = c • g := by
  have hTg_orth : T g ∈ (inclSubspace F V k m)ᗮ := fun w hw ↦ by
    rw [← hSymm w g]; exact hg_orth (T w) (hInv w hw)
  exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp
    (Submodule.sub_mem _ hTg_orth (Submodule.smul_mem _ c hg_orth) _ hsub))

/-- Exact eigenvalue of the $q$-Kneser operator `Grassmann.kneserOp F V k` on
`Grassmann.harmonicSubspace F V k i`:
$\lambda_i = (-1)^i q^{k(k - i) + \binom{i}{2}} \binom{\dim_F V - k - i}{k - i}_q$. -/
theorem kneserOp_apply_of_mem_harmonicSubspace {k i : ℕ} {g : Space F V k}
    (hg : g ∈ harmonicSubspace F V k i) :
    kneserOp F V k g =
      ((-1 : ℝ) ^ i * (Nat.card F : ℝ) ^ (k * (k - i) + i.choose 2) *
        (qBinom (Nat.card F) (Module.finrank F V - k - i) (k - i) : ℝ)) • g := by
  rcases lt_or_ge k i with hlt | hik
  · obtain ⟨f, hf⟩ := harmonicSubspace_le_inclSubspace k i hg
    rw [inclOp_eq_zero_of_lt F V hlt] at hf; rw [← hf, map_zero, smul_zero]
  · cases i with
    | zero =>
      have hc0 : Nat.choose 0 2 = 0 := rfl
      obtain ⟨f, rfl⟩ := hg; rw [kneserOp_def, disjOp_inclOp_zero]; simp [hc0]
    | succ m =>
      obtain ⟨⟨f, rfl⟩, hg_orth⟩ := hg
      refine symmetric_eigenvalue_of_sub_mem (kneserOp_isSymmetric F V k) (fun w hw ↦ ?_) hg_orth ?_
      · rw [kneserOp_def]; exact disjOp_mem_inclSubspace (by omega) (by omega) hw
      · rw [kneserOp_def]; exact disjOp_inclOp_sub_mem_inclSubspace hik (by omega) f

/-- For `a < i`, `disjOp F V a b` annihilates `harmonicSubspace F V b i`. -/
theorem disjOp_eq_zero_of_mem_harmonicSubspace_of_lt {a b i : ℕ} (hai : a < i) {g : Space F V b}
    (hg : g ∈ harmonicSubspace F V b i) : disjOp F V a b g = 0 := by
  rcases lt_or_ge b i with hlt | hib
  · obtain ⟨f, hf⟩ := harmonicSubspace_le_inclSubspace b i hg
    rw [inclOp_eq_zero_of_lt F V hlt] at hf; rw [← hf, map_zero]
  · cases i with
    | zero => omega
    | succ m =>
      have hg_ker : inclOpAdj F V m b g = 0 := by
        have horth := hg.2; rw [orthogonal_inclSubspace_eq_ker_inclOpAdj] at horth
        exact LinearMap.mem_ker.mp horth
      rw [disjOp_eq_sum_inclOp_comp_inclOpAdj]; refine sum_eq_zero fun j _ ↦ ?_
      rcases le_or_gt j a with hja | hgt
      · rw [ker_inclOpAdj_mono (by omega : j ≤ m) (by omega : m ≤ b) hg_ker, map_zero, smul_zero]
      · rw [inclOp_eq_zero_of_lt F V hgt, smul_zero]

/-- Exact eigenvalue of the bipartite composition `disjOp F V b a ∘ disjOp F V a b` on
`Grassmann.harmonicSubspace F V b i` (`i ≤ a`). -/
theorem disjOp_comp_disjOp_apply_of_mem_harmonicSubspace {a b i : ℕ} (hia : i ≤ a)
    {g : Space F V b} (hg : g ∈ harmonicSubspace F V b i) :
    disjOp F V b a (disjOp F V a b g) =
      ((Nat.card F : ℝ) ^ (a * (b - i) + b * (a - i) + 2 * i.choose 2) *
        (qBinom (Nat.card F) (Module.finrank F V - a - i) (b - i) : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - b - i) (a - i) : ℝ)) • g := by
  rcases lt_or_ge b i with hlt | hib
  · obtain ⟨f, hf⟩ := harmonicSubspace_le_inclSubspace b i hg
    rw [inclOp_eq_zero_of_lt F V hlt] at hf; rw [← hf, map_zero, map_zero, smul_zero]
  · cases i with
    | zero =>
      have hc0 : Nat.choose 0 2 = 0 := rfl
      obtain ⟨f, rfl⟩ := hg; rw [disjOp_inclOp_zero, map_smul, disjOp_inclOp_zero, smul_smul]
      congr 1; simp only [Nat.sub_zero, hc0, mul_zero, add_zero, pow_add]; ring
    | succ m =>
      obtain ⟨⟨f, rfl⟩, hg_orth⟩ := hg
      let T : Space F V b →ₗ[ℝ] Space F V b := (disjOp F V b a).comp (disjOp F V a b)
      have hSymm : T.IsSymmetric := fun x y ↦ by
        simp only [T, LinearMap.comp_apply]; rw [inner_disjOp_eq, inner_disjOp_eq]
      have hInv : ∀ w ∈ inclSubspace F V b m, T w ∈ inclSubspace F V b m := fun w hw ↦
        disjOp_mem_inclSubspace (by omega) (by omega)
          (disjOp_mem_inclSubspace (by omega) (by omega) hw)
      let c₁ : ℝ := (-1 : ℝ) ^ (m + 1) *
        (Nat.card F : ℝ) ^ (a * (b - (m + 1)) + (m + 1).choose 2) *
        (qBinom (Nat.card F) (Module.finrank F V - a - (m + 1)) (b - (m + 1)) : ℝ)
      let c₂ : ℝ := (-1 : ℝ) ^ (m + 1) *
        (Nat.card F : ℝ) ^ (b * (a - (m + 1)) + (m + 1).choose 2) *
        (qBinom (Nat.card F) (Module.finrank F V - b - (m + 1)) (a - (m + 1)) : ℝ)
      have h1' := disjOp_mem_inclSubspace (a := b) (b := a) (m := m) (by omega) (by omega)
        (disjOp_inclOp_sub_mem_inclSubspace (a := a) (b := b) (i := m + 1) hib (by omega) f)
      have h2 := disjOp_inclOp_sub_mem_inclSubspace (a := b) (b := a) (i := m + 1) hia (by omega) f
      have hsub : T (inclOp F V (m + 1) b f) - (c₁ * c₂) • inclOp F V (m + 1) b f ∈
          inclSubspace F V b m := by
        rw [show T (inclOp F V (m + 1) b f) - (c₁ * c₂) • inclOp F V (m + 1) b f =
          disjOp F V b a (disjOp F V a b (inclOp F V (m + 1) b f) - c₁ • inclOp F V (m + 1) a f) +
          c₁ • (disjOp F V b a (inclOp F V (m + 1) a f) - c₂ • inclOp F V (m + 1) b f) by
            simp only [T, LinearMap.comp_apply, map_sub, map_smul, smul_sub, smul_smul]; abel]
        exact Submodule.add_mem _ h1' (Submodule.smul_mem _ c₁ h2)
      have heig := symmetric_eigenvalue_of_sub_mem hSymm hInv hg_orth hsub
      change T (inclOp F V (m + 1) b f) = _; rw [heig]; congr 1; dsimp only [c₁, c₂]
      have hneg : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [show (Nat.card F : ℝ) ^ (a * (b - (m + 1)) + b * (a - (m + 1)) + 2 * (m + 1).choose 2) =
        (Nat.card F : ℝ) ^ (a * (b - (m + 1)) + (m + 1).choose 2) *
          (Nat.card F : ℝ) ^ (b * (a - (m + 1)) + (m + 1).choose 2) by
        rw [← pow_add]; congr 1; omega]
      linear_combination (Nat.card F : ℝ) ^ (a * (b - (m + 1)) + (m + 1).choose 2) *
        (Nat.card F : ℝ) ^ (b * (a - (m + 1)) + (m + 1).choose 2) *
        (qBinom (Nat.card F) (Module.finrank F V - a - (m + 1)) (b - (m + 1)) : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - b - (m + 1)) (a - (m + 1)) : ℝ) * hneg

end Eigenvalues

/-! ### 4. Harmonic Witness on `Fin 4 → ZMod 2` -/

section FinFourZModTwoWitness

private abbrev V₂₄ := Fin 4 → ZMod 2

private def stdVec₂₄ (i : Fin 4) : V₂₄ := Pi.single i 1

private lemma stdVec₂₄_ne_zero (i : Fin 4) : stdVec₂₄ i ≠ 0 := by
  intro h; simpa [stdVec₂₄] using congr_fun h i

private lemma notMem_span_stdVec₂₄ {i j : Fin 4} (hij : i ≠ j) :
    stdVec₂₄ i ∉ (ZMod 2 ∙ stdVec₂₄ j) := by
  intro h; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  simpa [stdVec₂₄, Pi.single_eq_of_ne hij] using congr_fun hc i

private def coordLine₂₄ (i : Fin 4) : Submodule (ZMod 2) V₂₄ := ZMod 2 ∙ stdVec₂₄ i

private lemma finrank_coordLine₂₄ (i : Fin 4) : Module.finrank (ZMod 2) (coordLine₂₄ i) = 1 :=
  finrank_span_singleton (stdVec₂₄_ne_zero i)

private def coordPlane₂₄ (i j : Fin 4) : Submodule (ZMod 2) V₂₄ := coordLine₂₄ i ⊔ coordLine₂₄ j

private lemma finrank_coordPlane₂₄ {i j : Fin 4} (hij : i ≠ j) :
    Module.finrank (ZMod 2) (coordPlane₂₄ i j) = 2 :=
  (Submodule.finrank_sup_span_singleton (notMem_span_stdVec₂₄ hij.symm)).trans
    (by rw [finrank_span_singleton (stdVec₂₄_ne_zero i)])

private lemma not_coordLine₂₄_le_coordPlane₂₄ {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) :
    ¬ coordLine₂₄ i ≤ coordPlane₂₄ j k := by
  intro hle
  obtain ⟨u, hu, w, hw, huw⟩ :=
    Submodule.mem_sup.mp (hle (Submodule.mem_span_singleton_self (stdVec₂₄ i)))
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have hi := congr_fun huw i
  simp [stdVec₂₄, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik] at hi

/-- Non-vacuity and eigenvalue witness on `Grassmann.Space (ZMod 2) (Fin 4 → ZMod 2) 2`: there
exists a nonzero harmonic vector $g \in V_1 \setminus V_0$ satisfying $K_2 g = -4 g$. -/
theorem exists_mem_harmonicSubspace_ne_zero_fin_four_zmod_two :
    ∃ g : Space (ZMod 2) (Fin 4 → ZMod 2) 2, g ≠ 0 ∧
      g ∈ harmonicSubspace (ZMod 2) (Fin 4 → ZMod 2) 2 1 ∧
      g ∉ harmonicSubspace (ZMod 2) (Fin 4 → ZMod 2) 2 0 ∧
      kneserOp (ZMod 2) (Fin 4 → ZMod 2) 2 g = (-4 : ℝ) • g := by
  classical
  let L₀ : Slice (ZMod 2) V₂₄ 1 := ⟨coordLine₂₄ 0, finrank_coordLine₂₄ 0⟩
  let L₁ : Slice (ZMod 2) V₂₄ 1 := ⟨coordLine₂₄ 1, finrank_coordLine₂₄ 1⟩
  let P₀₂ : Slice (ZMod 2) V₂₄ 2 := ⟨coordPlane₂₄ 0 2, finrank_coordPlane₂₄ (by decide)⟩
  let d₀ : Space (ZMod 2) V₂₄ 1 := WithLp.toLp 2 (Pi.single L₀ (1 : ℝ))
  let d₁ : Space (ZMod 2) V₂₄ 1 := WithLp.toLp 2 (Pi.single L₁ (1 : ℝ))
  let g := inclOp (ZMod 2) V₂₄ 1 2 (d₀ - d₁)
  have hd_apply : ∀ (L : Slice (ZMod 2) V₂₄ 1) (A : Slice (ZMod 2) V₂₄ 2),
      inclOp (ZMod 2) V₂₄ 1 2 (WithLp.toLp 2 (Pi.single L (1 : ℝ))) A =
        if L.val ≤ A.val then 1 else 0 := fun L A ↦ by
    rw [inclOp_apply, Finset.sum_eq_single L]
    · simp
    · intro J _ hJL; simp [Pi.single_eq_of_ne hJL]
    · intro hL; exact absurd (Finset.mem_univ L) hL
  have hgP : g P₀₂ = 1 := by
    dsimp only [g]; rw [map_sub, PiLp.sub_apply, hd_apply L₀ P₀₂, hd_apply L₁ P₀₂]
    have h0 : L₀.val ≤ P₀₂.val := le_sup_left
    have h1 : ¬ L₁.val ≤ P₀₂.val := not_coordLine₂₄_le_coordPlane₂₄ (by decide) (by decide)
    simp [h0, h1]
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have h0 : g P₀₂ = 0 := congr_fun (congr_arg WithLp.ofLp hg0) P₀₂; linarith
  have hg_mem1 : g ∈ harmonicSubspace (ZMod 2) V₂₄ 2 1 := by
    refine ⟨⟨d₀ - d₁, rfl⟩, fun w hw ↦ ?_⟩
    obtain ⟨c, hc⟩ := mem_inclSubspace_zero_iff.mp hw
    let e₂ : Space (ZMod 2) V₂₄ 2 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    rw [show w = c • e₂ by ext A; simp [e₂, hc A], inner_smul_left, conj_trivial]
    have hsingle : ∀ L : Slice (ZMod 2) V₂₄ 1,
        ⟪WithLp.toLp 2 (Pi.single L (1 : ℝ)), inclOpAdj (ZMod 2) V₂₄ 1 2 e₂⟫ =
          (qBinom 2 3 1 : ℝ) := fun L ↦ by
      rw [inner_space_eq, Finset.sum_eq_single L]
      · simp only [Pi.single_eq_same, one_mul, inclOpAdj_apply, e₂]
        have hcnt := natCard_slice_le_and_disjoint (F := ZMod 2) (V := V₂₄) (b := 2)
          (by decide : 1 ≤ 2) L.property (finrank_bot (ZMod 2) V₂₄) disjoint_bot_right
        rw [Nat.card_zmod, Module.finrank_fin_fun] at hcnt
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_filter_univ_eq_natCard]
        have heq_card : Nat.card {A : Slice (ZMod 2) V₂₄ 2 // L.val ≤ A.val} =
            Nat.card {A : Slice (ZMod 2) V₂₄ 2 //
              L.val ≤ A.val ∧ Disjoint A.val (⊥ : Submodule (ZMod 2) V₂₄)} :=
          Nat.card_congr
            { toFun := fun x ↦ ⟨x.val, x.property, disjoint_bot_right⟩, invFun :=
                fun y ↦ ⟨y.val, y.property.1⟩
              left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
        rw [heq_card, hcnt]; norm_num [qBinom_natCast]
      · intro J _ hJL; simp [Pi.single_eq_of_ne hJL]
      · intro hL; exact absurd (Finset.mem_univ L) hL
    dsimp only [g, d₀, d₁]
    rw [real_inner_comm, inner_inclOp_eq_inner_inclOpAdj, inner_sub_left,
      hsingle L₀, hsingle L₁, sub_self, mul_zero]
  refine ⟨g, hg_ne, hg_mem1, fun hg_mem0 ↦ hg_ne (inner_self_eq_zero (𝕜 := ℝ).mp
    (harmonicSubspace_orthogonal (by decide : 0 ≤ 2) (by decide : 1 ≤ 2)
      (by decide : 0 ≠ 1) hg_mem0 hg_mem1)), ?_⟩
  rw [kneserOp_apply_of_mem_harmonicSubspace hg_mem1, Nat.card_zmod,
    Module.finrank_fin_fun, ← qBinom_natCast, qBinom_self]
  congr 1; norm_num

end FinFourZModTwoWitness

end Grassmann

end
