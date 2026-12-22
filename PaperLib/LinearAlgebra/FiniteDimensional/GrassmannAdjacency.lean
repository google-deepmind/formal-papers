module

public import PaperLib.LinearAlgebra.FiniteDimensional.GrassmannScheme

import PaperLib.LinearAlgebra.FiniteDimensional.Hsieh
import Mathlib.FieldTheory.Finiteness

/-!
# Spectral Theory of the Grassmann Adjacency Operator and Grassmann Poincaré Inequality

This module develops the adjacency operator of the Grassmann graph on `GrassmannScheme.Space F V k`
over a finite division ring $F$ of cardinality $q = |F|$ and a finite left $F$-vector space $V$ of
dimension $n = \dim_F V$:

- **Grassmann adjacency and degree**: `GrassmannScheme.grassmannGraphDegree`
  ($d = q \binom{n - k}{1}_q \binom{k}{1}_q$), the unnormalized adjacency operator
  `GrassmannScheme.adjOp` summing $x(B)$ over neighbors $B$ with $\dim_F(A \sqcap B) + 1 = k$, and
  the normalized Markov adjacency operator `GrassmannScheme.normAdjOp`.
- **Inclusion-adjoint factorization**: for every $1 \le k$,
  $W_{k - 1, k}^{\top} \circ W_{k - 1, k} = \binom{k}{1}_q I + \mathrm{adjOp}\, k$
  (`GrassmannScheme.inclOpAdj_comp_inclOp_pred`).
- **Exact harmonic spectrum (Brouwer–Cohen–Neumaier Thm. 9.3.3; Godsil–Meagher Thm. 9.6.3)**:
  every harmonic subspace $V_{k, i}$ ($0 \le i \le k$) is an eigenspace of `adjOp k` with explicit
  eigenvalue `GrassmannScheme.adjEigenvalue`
  $\mu_i(q, n, k) = \bigl(\binom{n - k + 1}{1}_q - \binom{i}{1}_q\bigr) \binom{k - i}{1}_q -
  \binom{k}{1}_q$ (`GrassmannScheme.adjOp_eq_smul_of_mem_harmonicSubspace`), and for $1 \le i \le k
  < n$ and $q \ge 1$ the normalized eigenvalue satisfies $\mu_i / d \le 1 / q$
  (`GrassmannScheme.adjEigenvalue_mul_le_degree`).
- **Grassmann Poincaré inequality**: for $q \ge 2$, every $f \in \mathrm{Space}\, F\, V\, k$
  satisfies $\langle f, (I - T_{\mathsf{Gr}}) f \rangle \ge (1 - 1/q) \|f - f_0\|^2 \ge
  \frac{1}{2} \|f - f_0\|^2$ (`GrassmannScheme.poincare_normAdjOp`), together with `[Nontrivial]`
  evaluation and sharpness witnesses on `Fin 4 → ZMod 2`.

## Main declarations

- `GrassmannScheme.grassmannGraphDegree`, `GrassmannScheme.adjOp`,
  `GrassmannScheme.normAdjOp`, `GrassmannScheme.adjEigenvalue`.
- `GrassmannScheme.inclOpAdj_comp_inclOp_pred`, `GrassmannScheme.adjOp_self_inner_symm`,
  `GrassmannScheme.normAdjOp_self_inner_symm`.
- `GrassmannScheme.adjOp_eq_smul_of_mem_harmonicSubspace`,
  `GrassmannScheme.normAdjOp_eq_smul_of_mem_harmonicSubspace`,
  `GrassmannScheme.adjEigenvalue_mul_le_degree`, `GrassmannScheme.poincare_normAdjOp_sharp`,
  `GrassmannScheme.poincare_normAdjOp`.
- `GrassmannScheme.adjEigenvalue_two_four_two_eval`,
  `GrassmannScheme.exists_adj_eigen_witness_zmod_two_fin_four`.

## References

* Yuval Filmus, Anqi Li, Dor Minzer, *An FKN Theorem for the Binary Grassmann Scheme*,
  arXiv:2608.11320 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace GrassmannScheme

/-! ### 1. Adjacency degree, operators, and eigenvalues -/

section Defs

/-- The vertex degree $q \binom{n - k}{1}_q \binom{k}{1}_q$ of the Grassmann graph on
$k$-dimensional subspaces of an $n$-dimensional vector space over $\mathbb{F}_q$ (equal to $0$ when
$k = 0$ or $n \le k$). -/
def grassmannGraphDegree (q n k : ℕ) : ℕ :=
  q * qBinom q (n - k) 1 * qBinom q k 1

/-- Definitional unfolding of `GrassmannScheme.grassmannGraphDegree`. -/
theorem grassmannGraphDegree_def (q n k : ℕ) :
    grassmannGraphDegree q n k = q * qBinom q (n - k) 1 * qBinom q k 1 := by rfl

@[simp, grind =]
theorem grassmannGraphDegree_zero (q n : ℕ) : grassmannGraphDegree q n 0 = 0 := by
  simp [grassmannGraphDegree_def]

/-- When $n \le k$, the Grassmann graph degree vanishes. -/
theorem grassmannGraphDegree_of_le {q n k : ℕ} (hnk : n ≤ k) :
    grassmannGraphDegree q n k = 0 := by
  simp [grassmannGraphDegree_def, Nat.sub_eq_zero_of_le hnk]

/-- For $q \ge 1$ and $1 \le k < n$, the Grassmann graph degree is strictly positive. -/
theorem grassmannGraphDegree_pos {q n k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hkn : k < n) :
    0 < grassmannGraphDegree q n k := by
  rw [grassmannGraphDegree_def]
  exact Nat.mul_pos (Nat.mul_pos hq (Nat.qBinom_pos q (by omega : 1 ≤ n - k)))
    (Nat.qBinom_pos q hk)

/-- The $i$-th eigenvalue of the unnormalized Grassmann adjacency operator `adjOp k` on the harmonic
subspace $V_{k, i}$:
$\mu_i(q, n, k) = \bigl(\binom{n - k + 1}{1}_q - \binom{i}{1}_q\bigr)\binom{k - i}{1}_q -
\binom{k}{1}_q$. -/
def adjEigenvalue (q n k i : ℕ) : ℝ :=
  ((qBinom q (n - k + 1) 1 : ℝ) - (qBinom q i 1 : ℝ)) * (qBinom q (k - i) 1 : ℝ) -
    (qBinom q k 1 : ℝ)

/-- Definitional unfolding of `GrassmannScheme.adjEigenvalue`. -/
theorem adjEigenvalue_def (q n k i : ℕ) :
    adjEigenvalue q n k i =
      ((qBinom q (n - k + 1) 1 : ℝ) - (qBinom q i 1 : ℝ)) * (qBinom q (k - i) 1 : ℝ) -
        (qBinom q k 1 : ℝ) := by rfl

/-- At $i = 0$, `adjEigenvalue q n k 0` equals the vertex degree `grassmannGraphDegree q n k`. -/
@[simp, grind =]
theorem adjEigenvalue_zero (q n k : ℕ) :
    adjEigenvalue q n k 0 = (grassmannGraphDegree q n k : ℝ) := by
  have hcast (a b : ℕ) : qBinom (q : ℝ) a b = ((qBinom q a b : ℕ) : ℝ) :=
    (RingHom.map_qBinom (Nat.castRingHom ℝ) q a b).symm
  rw [adjEigenvalue_def, grassmannGraphDegree_def, Nat.sub_zero]
  simp only [hcast]
  have hpas : qBinom q (n - k + 1) 1 = q * qBinom q (n - k) 1 + 1 := by
    simpa [qBinom_zero_right] using qBinom_succ_succ q (n - k) 0
  have hzero : qBinom q 0 1 = 0 := rfl
  rw [hpas, hzero]
  push_cast
  ring

section Operators

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [Fintype V]

/-- Unnormalized adjacency operator of the Grassmann graph on `GrassmannScheme.Space F V k`,
summing $x(B)$ over neighbors $B$ satisfying $\dim_F(A \sqcap B) + 1 = k$. -/
noncomputable def adjOp (k : ℕ) : Space F V k →ₗ[ℝ] Space F V k :=
  kernelOp fun A B ↦
    { U : Submodule F V | Module.finrank F ↥(A.submodule ⊓ U) + 1 = k }.indicator 1 B.submodule

/-- Definitional unfolding of `GrassmannScheme.adjOp`. -/
theorem adjOp_def (k : ℕ) :
    adjOp (F := F) (V := V) k =
      kernelOp fun A B ↦
        { U : Submodule F V | Module.finrank F ↥(A.submodule ⊓ U) + 1 = k }.indicator
          1 B.submodule := by rfl

@[simp, grind =]
theorem adjOp_apply (k : ℕ) (x : Space F V k) (A : Grassmannian F k V) :
    adjOp k x A =
      ∑ B : Grassmannian F k V,
        { U : Submodule F V | Module.finrank F ↥(A.submodule ⊓ U) + 1 = k }.indicator
          1 B.submodule * x B := by rfl

/-- Filtered-sum evaluation of `GrassmannScheme.adjOp`. -/
theorem adjOp_apply_filter (k : ℕ) (x : Space F V k) (A : Grassmannian F k V)
    [DecidablePred fun B : Grassmannian F k V ↦
      Module.finrank F ↥(A.submodule ⊓ B.submodule) + 1 = k] :
    adjOp k x A =
      ∑ B ∈ Finset.univ.filter
        (fun B : Grassmannian F k V ↦
          Module.finrank F ↥(A.submodule ⊓ B.submodule) + 1 = k), x B := by
  rw [adjOp_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun B _ ↦ by
    by_cases h : Module.finrank F ↥(A.submodule ⊓ B.submodule) + 1 = k <;> simp [h]

/-- Self-adjointness of `GrassmannScheme.adjOp k` on `GrassmannScheme.Space F V k`. -/
theorem adjOp_self_inner_symm (k : ℕ) (x y : Space F V k) :
    @inner ℝ (Space F V k) _ (adjOp k x) y = @inner ℝ (Space F V k) _ x (adjOp k y) := by
  classical
  simp only [inner_space_eq_sum, adjOp_apply_filter, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ by
    rw [inf_comm A.submodule B.submodule]

/-- Normalized Markov adjacency operator $T_{\mathsf{Gr}} = d^{-1} \mathrm{adjOp}\, k$ on
`GrassmannScheme.Space F V k` (equal to $0$ when the vertex degree is $0$). -/
noncomputable def normAdjOp [Fintype F] (k : ℕ) : Space F V k →ₗ[ℝ] Space F V k :=
  (grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k : ℝ)⁻¹ • adjOp k

/-- Definitional unfolding of `GrassmannScheme.normAdjOp`. -/
theorem normAdjOp_def [Fintype F] (k : ℕ) :
    normAdjOp (F := F) (V := V) k =
      (grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k : ℝ)⁻¹ • adjOp k := by rfl

@[simp, grind =]
theorem normAdjOp_apply [Fintype F] (k : ℕ) (x : Space F V k) :
    normAdjOp (F := F) (V := V) k x =
      (grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k : ℝ)⁻¹ • adjOp k x := by rfl

/-- Self-adjointness of `GrassmannScheme.normAdjOp k` on `GrassmannScheme.Space F V k`. -/
theorem normAdjOp_self_inner_symm [Fintype F] (k : ℕ) (x y : Space F V k) :
    @inner ℝ (Space F V k) _ (normAdjOp k x) y =
      @inner ℝ (Space F V k) _ x (normAdjOp k y) := by
  simp only [normAdjOp_apply, real_inner_smul_left, real_inner_smul_right, adjOp_self_inner_symm]

end Operators

section DegreeCount

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

/-- Every vertex $A \in \mathrm{Gr}_F(k, V)$ has exactly `grassmannGraphDegree |F| (dim_F V) k`
neighbors at intersection dimension $k - 1$. -/
theorem card_filter_adj_eq_grassmannGraphDegree {k : ℕ} (A : Grassmannian F k V)
    [DecidablePred fun B : Grassmannian F k V ↦
      Module.finrank F ↥(A.submodule ⊓ B.submodule) + 1 = k] :
    (Finset.univ.filter (fun B : Grassmannian F k V ↦
      Module.finrank F ↥(A.submodule ⊓ B.submodule) + 1 = k)).card =
      grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k := by
  classical
  rw [Finset.filter_congr_decidable]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [grassmannGraphDegree_zero]
  · have hbij :
        (Finset.univ.filter (fun B : Grassmannian F k V ↦
          Module.finrank F ↥(A.submodule ⊓ B.submodule) + 1 = k)).card =
        (Finset.univ.filter (fun B : Submodule F V ↦
          Module.finrank F B = k ∧ Module.finrank F ↥(B ⊓ A.submodule) = k - 1)).card := by
      refine Finset.card_bij (fun B _ ↦ B.submodule) ?_ (fun _ _ _ _ h ↦ Grassmannian.ext h) ?_
      · intro B hB
        have h := (Finset.mem_filter.mp hB).2
        rw [inf_comm] at h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.finrank_submodule, by omega⟩
      · intro B hB
        have h := (Finset.mem_filter.mp hB).2
        refine ⟨⟨B, ⟨Module.Finite.of_finite, h.1⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        change Module.finrank F ↥(A.submodule ⊓ B) + 1 = k
        rw [inf_comm]
        omega
    rw [hbij, Submodule.card_finrank_eq_and_finrank_inf_eq A.submodule (by omega : k - 1 ≤ k),
      A.finrank_submodule, show k - (k - 1) = 1 by omega, one_mul, pow_one,
      qBinom_symm (Fintype.card F) (by omega : 1 ≤ k), grassmannGraphDegree_def]
    ring

end DegreeCount

end Defs

/-! ### 2. Factorization and exact harmonic spectrum -/

section Spectrum

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

@[norm_cast]
private lemma natCast_qBinom {R : Type*} [Semiring R] (q n r : ℕ) :
    ((qBinom q n r : ℕ) : R) = qBinom (q : R) n r :=
  RingHom.map_qBinom (Nat.castRingHom R) q n r

private lemma card_subspaces_contained_in_inf {j : ℕ} (A B : Grassmannian F j V) (m : ℕ)
    [DecidablePred fun S : Grassmannian F m V ↦
      S.submodule ≤ A.submodule ∧ S.submodule ≤ B.submodule] :
    ((Finset.univ.filter (fun S : Grassmannian F m V ↦
        S.submodule ≤ A.submodule ∧ S.submodule ≤ B.submodule)).card : ℝ) =
      (qBinom (Fintype.card F) (Module.finrank F ↥(A.submodule ⊓ B.submodule)) m : ℝ) := by
  classical
  rw [Finset.filter_congr_decidable, ← natCast_qBinom]
  norm_cast
  rw [← Submodule.card_le_and_finrank_eq (A.submodule ⊓ B.submodule) m]
  refine Finset.card_bij (fun S _ ↦ S.submodule)
    (fun S hS ↦ by
      have h := (Finset.mem_filter.mp hS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_inf h.1 h.2, S.finrank_submodule⟩)
    (fun _ _ _ _ h ↦ Grassmannian.ext h)
    (fun U hU ↦ by
      have h := (Finset.mem_filter.mp hU).2
      exact ⟨⟨U, ⟨Module.Finite.of_finite, h.2⟩⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h.1.trans inf_le_left, h.1.trans inf_le_right⟩, rfl⟩)

/-- Fundamental factorization of the downward-upward inclusion composition at step $k - 1 \le k$:
$W_{k - 1, k}^{\top} \circ W_{k - 1, k} = \binom{k}{1}_q I + \mathrm{adjOp}\, k$. -/
theorem inclOpAdj_comp_inclOp_pred {k : ℕ} (hk : 1 ≤ k) :
    (inclOpAdj (F := F) (V := V) (k - 1) k).comp (inclOp (k - 1) k) =
      (qBinom (Fintype.card F) k 1 : ℝ) • LinearMap.id + adjOp k := by
  classical
  ext x A
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inclOpAdj_apply_filter, inclOp_apply_filter,
    adjOp_apply_filter]
  have hswap :
      ∑ S ∈ Finset.univ.filter (fun S : Grassmannian F (k - 1) V ↦ S.submodule ≤ A.submodule),
        ∑ B ∈ Finset.univ.filter (fun B : Grassmannian F k V ↦ S.submodule ≤ B.submodule), x B =
      ∑ B : Grassmannian F k V,
        ((Finset.univ.filter (fun S : Grassmannian F (k - 1) V ↦
          S.submodule ≤ A.submodule ∧ S.submodule ≤ B.submodule)).card : ℝ) * x B := by
    simp_rw [Finset.sum_filter]
    have h1 : ∀ S : Grassmannian F (k - 1) V,
        (if S.submodule ≤ A.submodule then
          ∑ B : Grassmannian F k V, if S.submodule ≤ B.submodule then x B else 0 else 0) =
        ∑ B : Grassmannian F k V,
          if S.submodule ≤ A.submodule ∧ S.submodule ≤ B.submodule then x B else 0 := by
      intro S; by_cases hSA : S.submodule ≤ A.submodule <;> simp [hSA]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hterm (B : Grassmannian F k V) :
      ((Finset.univ.filter (fun S : Grassmannian F (k - 1) V ↦
        S.submodule ≤ A.submodule ∧ S.submodule ≤ B.submodule)).card : ℝ) * x B =
      (if B = A then (qBinom (Fintype.card F) k 1 : ℝ) * x B else 0) +
        (if Module.finrank F ↥(A.submodule ⊓ B.submodule) + 1 = k then x B else 0) := by
    rw [card_subspaces_contained_in_inf A B (k - 1)]
    have hle : Module.finrank F ↥(A.submodule ⊓ B.submodule) ≤ k :=
      (Submodule.finrank_mono (inf_le_left : A.submodule ⊓ B.submodule ≤ A.submodule)).trans_eq
        A.finrank_submodule
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hBA : B = A := Grassmannian.ext
        ((Submodule.eq_of_le_of_finrank_eq inf_le_right
          (heq.trans B.finrank_submodule.symm)).symm.trans
          (Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans A.finrank_submodule.symm)))
      rw [heq, ← natCast_qBinom, qBinom_symm (Fintype.card F) hk, natCast_qBinom]
      simp [hBA]
    · have hne : B ≠ A := by
        rintro rfl
        rw [inf_idem, B.finrank_submodule] at hlt
        exact Nat.lt_irrefl k hlt
      simp only [hne, ↓reduceIte, zero_add]
      rcases eq_or_ne (Module.finrank F ↥(A.submodule ⊓ B.submodule) + 1) k with hadj | hnadj
      · have hdim : Module.finrank F ↥(A.submodule ⊓ B.submodule) = k - 1 := by omega
        rw [hdim, show k - 1 + 1 = k by omega]
        simp
      · have hdim : Module.finrank F ↥(A.submodule ⊓ B.submodule) < k - 1 := by omega
        simp [hnadj, qBinom_eq_zero_of_lt (Fintype.card F : ℝ) hdim]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_filter]

private lemma card_sup_slice_eq {k i : ℕ} (hk : 1 ≤ k) (S : Grassmannian F (k - 1) V)
    (T : Grassmannian F i V)
    [Decidable (T.submodule ≤ S.submodule)]
    [DecidablePred fun B : Grassmannian F k V ↦
      S.submodule ≤ B.submodule ∧ T.submodule ≤ B.submodule] :
    ((Finset.univ.filter (fun B : Grassmannian F k V ↦
        S.submodule ≤ B.submodule ∧ T.submodule ≤ B.submodule)).card : ℝ) =
      if T.submodule ≤ S.submodule then
        (qBinom (Fintype.card F) (Module.finrank F V - (k - 1)) 1 : ℝ)
      else if Module.finrank F ↥(S.submodule ⊓ T.submodule) + 1 = i then 1
      else 0 := by
  classical
  rw [Finset.filter_congr_decidable]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S.submodule T.submodule
  rw [S.finrank_submodule, T.finrank_submodule] at hmod
  have hinf_le : Module.finrank F ↥(S.submodule ⊓ T.submodule) ≤ i :=
    (Submodule.finrank_mono (inf_le_right : S.submodule ⊓ T.submodule ≤ T.submodule)).trans_eq
      T.finrank_submodule
  have hcard :
      (Finset.univ.filter (fun B : Grassmannian F k V ↦
        S.submodule ≤ B.submodule ∧ T.submodule ≤ B.submodule)).card =
      if Module.finrank F ↥(S.submodule ⊔ T.submodule) ≤ k then
        qBinom (Fintype.card F) (Module.finrank F V - Module.finrank F ↥(S.submodule ⊔ T.submodule))
          (k - Module.finrank F ↥(S.submodule ⊔ T.submodule))
      else 0 := by
    by_cases hle : Module.finrank F ↥(S.submodule ⊔ T.submodule) ≤ k
    · simp only [hle, ↓reduceIte]
      have htop := Submodule.card_le_and_le_and_finrank_eq
        (le_top : S.submodule ⊔ T.submodule ≤ (⊤ : Submodule F V))
        (k - Module.finrank F ↥(S.submodule ⊔ T.submodule))
      rw [finrank_top, Nat.add_sub_of_le hle] at htop
      rw [← htop]
      refine Finset.card_bij (fun B _ ↦ B.submodule)
        (fun B hB ↦ by
          have h := (Finset.mem_filter.mp hB).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, sup_le h.1 h.2, le_top, B.finrank_submodule⟩)
        (fun _ _ _ _ h ↦ Grassmannian.ext h)
        (fun B hB ↦ by
          have h := (Finset.mem_filter.mp hB).2
          exact ⟨⟨B, ⟨Module.Finite.of_finite, h.2.2⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_sup_left.trans h.1,
              le_sup_right.trans h.1⟩, rfl⟩)
    · simp only [hle, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B _ hB
      have hd := Submodule.finrank_mono (sup_le hB.1 hB.2)
      rw [B.finrank_submodule] at hd
      exact hle hd
  rw [hcard]
  by_cases hTS : T.submodule ≤ S.submodule
  · have hsup_eq : S.submodule ⊔ T.submodule = S.submodule := sup_eq_left.mpr hTS
    rw [hsup_eq, S.finrank_submodule]
    have hle : k - 1 ≤ k := Nat.sub_le k 1
    simp only [hle, ↓reduceIte, hTS, show k - (k - 1) = 1 by omega, natCast_qBinom]
  · have hlt : Module.finrank F ↥(S.submodule ⊓ T.submodule) < i := by
      by_contra! hge
      have heq := Submodule.eq_of_le_of_finrank_eq
        (inf_le_right : S.submodule ⊓ T.submodule ≤ T.submodule)
        (by rw [T.finrank_submodule]; omega)
      exact hTS (heq ▸ inf_le_left)
    simp only [hTS, ↓reduceIte]
    rcases eq_or_ne (Module.finrank F ↥(S.submodule ⊓ T.submodule) + 1) i with hadj | hnadj
    · have hsup_dim : Module.finrank F ↥(S.submodule ⊔ T.submodule) = k := by omega
      simp [hsup_dim, hadj]
    · have hsup_dim : k < Module.finrank F ↥(S.submodule ⊔ T.submodule) := by omega
      simp [hnadj, Nat.not_le_of_lt hsup_dim]

private lemma card_pred_contained_in_inf {i : ℕ} (hi : 1 ≤ i) (S : Submodule F V)
    (T : Grassmannian F i V)
    [Decidable (T.submodule ≤ S)]
    [DecidablePred fun R : Grassmannian F (i - 1) V ↦
      R.submodule ≤ S ∧ R.submodule ≤ T.submodule] :
    ((Finset.univ.filter (fun R : Grassmannian F (i - 1) V ↦
        R.submodule ≤ S ∧ R.submodule ≤ T.submodule)).card : ℝ) =
      if T.submodule ≤ S then (qBinom (Fintype.card F) i 1 : ℝ)
      else if Module.finrank F ↥(S ⊓ T.submodule) + 1 = i then 1
      else 0 := by
  classical
  rw [Finset.filter_congr_decidable]
  have hbij :
      (Finset.univ.filter (fun R : Grassmannian F (i - 1) V ↦
        R.submodule ≤ S ∧ R.submodule ≤ T.submodule)).card =
      qBinom (Fintype.card F) (Module.finrank F ↥(S ⊓ T.submodule)) (i - 1) := by
    rw [← Submodule.card_le_and_finrank_eq (S ⊓ T.submodule) (i - 1)]
    refine Finset.card_bij (fun R _ ↦ R.submodule)
      (fun R hR ↦ by
        have h := (Finset.mem_filter.mp hR).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_inf h.1 h.2, R.finrank_submodule⟩)
      (fun _ _ _ _ h ↦ Grassmannian.ext h)
      (fun U hU ↦ by
        have h := (Finset.mem_filter.mp hU).2
        exact ⟨⟨U, ⟨Module.Finite.of_finite, h.2⟩⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h.1.trans inf_le_left, h.1.trans inf_le_right⟩, rfl⟩)
  rw [hbij]
  have hinf_le : Module.finrank F ↥(S ⊓ T.submodule) ≤ i :=
    (Submodule.finrank_mono (inf_le_right : S ⊓ T.submodule ≤ T.submodule)).trans_eq
      T.finrank_submodule
  by_cases hTS : T.submodule ≤ S
  · have heq : Module.finrank F ↥(S ⊓ T.submodule) = i := by
      rw [inf_eq_right.mpr hTS, T.finrank_submodule]
    simp only [hTS, ↓reduceIte, heq, qBinom_symm (Fintype.card F) hi, natCast_qBinom]
  · have hlt : Module.finrank F ↥(S ⊓ T.submodule) < i := by
      by_contra! hge
      have heq := Submodule.eq_of_le_of_finrank_eq
        (inf_le_right : S ⊓ T.submodule ≤ T.submodule)
        (by rw [T.finrank_submodule]; omega)
      exact hTS (heq ▸ inf_le_left)
    simp only [hTS, ↓reduceIte]
    rcases eq_or_ne (Module.finrank F ↥(S ⊓ T.submodule) + 1) i with hadj | hnadj
    · have hdim : Module.finrank F ↥(S ⊓ T.submodule) = i - 1 := by omega
      rw [hdim, show i - 1 + 1 = i by omega]
      simp
    · have hdim : Module.finrank F ↥(S ⊓ T.submodule) < i - 1 := by omega
      simp [hnadj, qBinom_eq_zero_of_lt (Fintype.card F) hdim]

private lemma inclOp_pred_comp_inclOpAdj_of_mem_ker {k i : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i)
    {y : Space F V i} (hy : y ∈ LinearMap.ker (inclOp (i - 1) i)) :
    inclOp (k - 1) k (inclOpAdj i k y) =
      ((qBinom (Fintype.card F) (Module.finrank F V - (k - 1)) 1 : ℝ) -
        (qBinom (Fintype.card F) i 1 : ℝ)) • inclOpAdj i (k - 1) y := by
  classical
  ext S
  simp only [PiLp.smul_apply, smul_eq_mul, inclOp_apply_filter, inclOpAdj_apply_filter]
  have h1 :
      ∑ B ∈ Finset.univ.filter (fun B : Grassmannian F k V ↦ S.submodule ≤ B.submodule),
        ∑ T ∈ Finset.univ.filter (fun T : Grassmannian F i V ↦ T.submodule ≤ B.submodule), y T =
      ∑ T : Grassmannian F i V,
        ((Finset.univ.filter (fun B : Grassmannian F k V ↦
          S.submodule ≤ B.submodule ∧ T.submodule ≤ B.submodule)).card : ℝ) * y T := by
    simp_rw [Finset.sum_filter]
    have hs : ∀ B : Grassmannian F k V,
        (if S.submodule ≤ B.submodule then
          ∑ T : Grassmannian F i V, if T.submodule ≤ B.submodule then y T else 0 else 0) =
        ∑ T : Grassmannian F i V,
          if S.submodule ≤ B.submodule ∧ T.submodule ≤ B.submodule then y T else 0 := by
      intro B; by_cases hSB : S.submodule ≤ B.submodule <;> simp [hSB]
    simp_rw [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h0 :
      ∑ R ∈ Finset.univ.filter (fun R : Grassmannian F (i - 1) V ↦ R.submodule ≤ S.submodule),
        inclOp (i - 1) i y R = 0 := by
    rw [LinearMap.mem_ker.mp hy]
    simp
  have h2 :
      ∑ R ∈ Finset.univ.filter (fun R : Grassmannian F (i - 1) V ↦ R.submodule ≤ S.submodule),
        inclOp (i - 1) i y R =
      ∑ T : Grassmannian F i V,
        ((Finset.univ.filter (fun R : Grassmannian F (i - 1) V ↦
          R.submodule ≤ S.submodule ∧ R.submodule ≤ T.submodule)).card : ℝ) * y T := by
    simp_rw [inclOp_apply_filter, Finset.sum_filter]
    have hs : ∀ R : Grassmannian F (i - 1) V,
        (if R.submodule ≤ S.submodule then
          ∑ T : Grassmannian F i V, if R.submodule ≤ T.submodule then y T else 0 else 0) =
        ∑ T : Grassmannian F i V,
          if R.submodule ≤ S.submodule ∧ R.submodule ≤ T.submodule then y T else 0 := by
      intro R; by_cases hRS : R.submodule ≤ S.submodule <;> simp [hRS]
    simp_rw [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h2] at h0
  rw [h1]
  calc
    ∑ T : Grassmannian F i V,
        ((Finset.univ.filter (fun B : Grassmannian F k V ↦
          S.submodule ≤ B.submodule ∧ T.submodule ≤ B.submodule)).card : ℝ) * y T
      = ∑ T : Grassmannian F i V,
          ((Finset.univ.filter (fun B : Grassmannian F k V ↦
            S.submodule ≤ B.submodule ∧ T.submodule ≤ B.submodule)).card : ℝ) * y T -
        ∑ T : Grassmannian F i V,
          ((Finset.univ.filter (fun R : Grassmannian F (i - 1) V ↦
            R.submodule ≤ S.submodule ∧ R.submodule ≤ T.submodule)).card : ℝ) * y T := by
          rw [h0, sub_zero]
    _ = ∑ T : Grassmannian F i V,
          (((Finset.univ.filter (fun B : Grassmannian F k V ↦
            S.submodule ≤ B.submodule ∧ T.submodule ≤ B.submodule)).card : ℝ) * y T -
          ((Finset.univ.filter (fun R : Grassmannian F (i - 1) V ↦
            R.submodule ≤ S.submodule ∧ R.submodule ≤ T.submodule)).card : ℝ) * y T) := by
          rw [← Finset.sum_sub_distrib]
    _ = _ := by
          have hterm : ∀ T : Grassmannian F i V,
              ((Finset.univ.filter (fun B : Grassmannian F k V ↦
                S.submodule ≤ B.submodule ∧ T.submodule ≤ B.submodule)).card : ℝ) * y T -
              ((Finset.univ.filter (fun R : Grassmannian F (i - 1) V ↦
                R.submodule ≤ S.submodule ∧ R.submodule ≤ T.submodule)).card : ℝ) * y T =
              if T.submodule ≤ S.submodule then
                ((qBinom (Fintype.card F) (Module.finrank F V - (k - 1)) 1 : ℝ) -
                  (qBinom (Fintype.card F) i 1 : ℝ)) * y T
              else 0 := fun T ↦ by
            rw [card_sup_slice_eq hk S T, card_pred_contained_in_inf hi S.submodule T]
            split_ifs <;> ring
          simp only [hterm, ← Finset.sum_filter, Finset.mul_sum]

/-- **Spectral Action of the Grassmann Adjacency Operator**: for every $k \in \mathbb{N}$,
$i \le k$, and $v \in V_{k, i}$ (`harmonicSubspace k i`),
$\mathrm{adjOp}\, k\, v = \mu_i(|F|, \dim_F V, k) \cdot v$. -/
theorem adjOp_eq_smul_of_mem_harmonicSubspace {k i : ℕ} (hik : i ≤ k) {v : Space F V k}
    (hv : v ∈ harmonicSubspace k i) :
    adjOp k v = adjEigenvalue (Fintype.card F) (Module.finrank F V) k i • v := by
  classical
  by_cases hkn : k ≤ Module.finrank F V
  · rcases eq_or_ne i 0 with rfl | hi0
    · obtain ⟨c, hc⟩ := mem_inclSubspace_zero_iff.mp hv
      rw [adjEigenvalue_zero]
      ext A
      rw [adjOp_apply_filter, PiLp.smul_apply, smul_eq_mul]
      have hconst :
          ∑ B ∈ Finset.univ.filter (fun B : Grassmannian F k V ↦
            Module.finrank F ↥(A.submodule ⊓ B.submodule) + 1 = k), v B =
          ∑ _B ∈ Finset.univ.filter (fun B : Grassmannian F k V ↦
            Module.finrank F ↥(A.submodule ⊓ B.submodule) + 1 = k), c :=
        Finset.sum_congr rfl fun B _ ↦ hc B
      rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_adj_eq_grassmannGraphDegree A, hc A]
    · have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hk : 1 ≤ k := hi.trans hik
      rw [harmonicSubspace_eq_map_ker hi] at hv
      obtain ⟨y, hy_ker, rfl⟩ := hv
      have hcomp := LinearMap.congr_fun (inclOpAdj_comp_inclOp_pred (F := F) (V := V) hk)
        (inclOpAdj i k y)
      rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        inclOp_pred_comp_inclOpAdj_of_mem_ker hk hi hy_ker, map_smul] at hcomp
      have hfactor :
          inclOpAdj (k - 1) k (inclOpAdj i (k - 1) y) =
            (qBinom (Fintype.card F) (k - i) 1 : ℝ) • inclOpAdj i k y := by
        rcases eq_or_lt_of_le hik with rfl | hik_lt
        · have hzero : inclOpAdj i (i - 1) y = 0 := by
            ext S
            rw [inclOpAdj_apply_filter, PiLp.zero_apply]
            refine Finset.sum_eq_zero fun T hT ↦ ?_
            have hle := Submodule.finrank_mono (Finset.mem_filter.mp hT).2
            rw [T.finrank_submodule, S.finrank_submodule] at hle
            omega
          rw [hzero, map_zero, Nat.sub_self]
          simp [qBinom_zero_left_succ]
        · have hik1 : i ≤ k - 1 := by omega
          have hsub := LinearMap.congr_fun
            (inclOpAdj_comp_inclOpAdj (F := F) (V := V) hik1 k) y
          rw [LinearMap.comp_apply, LinearMap.smul_apply] at hsub
          rw [hsub, show k - 1 - i = (k - i) - 1 by omega,
            ← natCast_qBinom, qBinom_symm (Fintype.card F) (by omega : 1 ≤ k - i),
            natCast_qBinom]
      rw [hfactor, smul_smul] at hcomp
      have hsub_eq : Module.finrank F V - (k - 1) = Module.finrank F V - k + 1 := by omega
      rw [hsub_eq] at hcomp
      have hadj : adjOp k (inclOpAdj i k y) =
          (((qBinom (Fintype.card F) (Module.finrank F V - k + 1) 1 : ℝ) -
              (qBinom (Fintype.card F) i 1 : ℝ)) * (qBinom (Fintype.card F) (k - i) 1 : ℝ) -
            (qBinom (Fintype.card F) k 1 : ℝ)) • inclOpAdj i k y := by
        calc adjOp k (inclOpAdj i k y)
            = ((qBinom (Fintype.card F) k 1 : ℝ) • inclOpAdj i k y + adjOp k (inclOpAdj i k y)) -
                (qBinom (Fintype.card F) k 1 : ℝ) • inclOpAdj i k y := by abel
          _ = (((qBinom (Fintype.card F) (Module.finrank F V - k + 1) 1 : ℝ) -
                (qBinom (Fintype.card F) i 1 : ℝ)) * (qBinom (Fintype.card F) (k - i) 1 : ℝ)) •
                inclOpAdj i k y -
              (qBinom (Fintype.card F) k 1 : ℝ) • inclOpAdj i k y := by rw [← hcomp]
          _ = _ := by rw [← sub_smul]
      exact hadj.trans (by rw [adjEigenvalue_def])
  · have hzero : v = 0 := by
      ext A
      exact absurd (A.finrank_submodule.symm.trans_le (Submodule.finrank_le A.submodule)) hkn
    subst hzero
    simp

/-- Spectral action of the normalized Grassmann adjacency operator `normAdjOp k` on $V_{k, i}$. -/
theorem normAdjOp_eq_smul_of_mem_harmonicSubspace {k i : ℕ} (hik : i ≤ k) {v : Space F V k}
    (hv : v ∈ harmonicSubspace k i) :
    normAdjOp k v =
      ((grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k : ℝ)⁻¹ *
        adjEigenvalue (Fintype.card F) (Module.finrank F V) k i) • v := by
  rw [normAdjOp_apply, adjOp_eq_smul_of_mem_harmonicSubspace hik hv, smul_smul]

/-- **Spectral Gap Bound**: for all $q \ge 1$, $i \ge 1$, and $n, k \in \mathbb{N}$,
$q \cdot \mu_i(q, n, k) \le d(q, n, k)$, i.e., when $1 \le k < n$ the normalized $i$-th adjacency
eigenvalue is at most $1 / q$. -/
theorem adjEigenvalue_mul_le_degree {q n k i : ℕ} (hq : 1 ≤ q) (hi : 1 ≤ i) :
    (q : ℝ) * adjEigenvalue q n k i ≤ (grassmannGraphDegree q n k : ℝ) := by
  have hcast (a b : ℕ) : qBinom (q : ℝ) a b = ((qBinom q a b : ℕ) : ℝ) :=
    (RingHom.map_qBinom (Nat.castRingHom ℝ) q a b).symm
  rw [adjEigenvalue_def, grassmannGraphDegree_def, hcast, hcast, hcast, hcast]
  have hpas : qBinom q (n - k + 1) 1 = q * qBinom q (n - k) 1 + 1 := by
    simpa [qBinom_zero_right] using qBinom_succ_succ q (n - k) 0
  have hi_ge : 1 ≤ qBinom q i 1 := Nat.qBinom_pos q hi
  have h1 : ((qBinom q (n - k + 1) 1 : ℕ) : ℝ) - ((qBinom q i 1 : ℕ) : ℝ) ≤
      (q : ℝ) * ((qBinom q (n - k) 1 : ℕ) : ℝ) := by
    have hnat : qBinom q (n - k + 1) 1 ≤ q * qBinom q (n - k) 1 + qBinom q i 1 := by
      rw [hpas]
      omega
    have hreal : ((qBinom q (n - k + 1) 1 : ℕ) : ℝ) ≤
        (q : ℝ) * ((qBinom q (n - k) 1 : ℕ) : ℝ) + ((qBinom q i 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hk_sum : (q : ℝ) * ((qBinom q (k - i) 1 : ℕ) : ℝ) ≤ ((qBinom q k 1 : ℕ) : ℝ) := by
    rcases le_or_gt i k with hik | hki
    · have hpas_k : qBinom q k 1 = q * qBinom q (k - 1) 1 + 1 := by
        simpa [qBinom_zero_right, show k - 1 + 1 = k by omega] using qBinom_succ_succ q (k - 1) 0
      have hmono : qBinom q (k - i) 1 ≤ qBinom q (k - 1) 1 := by
        rw [qBinom_one_right, qBinom_one_right]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have hnat : q * qBinom q (k - i) 1 ≤ qBinom q k 1 := by
        rw [hpas_k]
        exact (Nat.mul_le_mul_left q hmono).trans (Nat.le_succ _)
      exact_mod_cast hnat
    · rw [show k - i = 0 by omega, show qBinom q 0 1 = 0 by rfl]
      simp only [Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
  have hdeg_nonneg : 0 ≤ (q : ℝ) * ((qBinom q (n - k) 1 : ℕ) : ℝ) := by positivity
  have hki_nonneg : 0 ≤ ((qBinom q (k - i) 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq_nonneg : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hk_nonneg : 0 ≤ ((qBinom q k 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (q : ℝ) * ((((qBinom q (n - k + 1) 1 : ℕ) : ℝ) - ((qBinom q i 1 : ℕ) : ℝ)) *
          ((qBinom q (k - i) 1 : ℕ) : ℝ) - ((qBinom q k 1 : ℕ) : ℝ))
      = (((qBinom q (n - k + 1) 1 : ℕ) : ℝ) - ((qBinom q i 1 : ℕ) : ℝ)) *
          ((q : ℝ) * ((qBinom q (k - i) 1 : ℕ) : ℝ)) - (q : ℝ) * ((qBinom q k 1 : ℕ) : ℝ) := by
          ring
    _ ≤ ((q : ℝ) * ((qBinom q (n - k) 1 : ℕ) : ℝ)) *
          ((q : ℝ) * ((qBinom q (k - i) 1 : ℕ) : ℝ)) -
          (q : ℝ) * ((qBinom q k 1 : ℕ) : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hq_nonneg hki_nonneg)]
    _ ≤ ((q : ℝ) * ((qBinom q (n - k) 1 : ℕ) : ℝ)) * ((qBinom q k 1 : ℕ) : ℝ) - 0 := by
        have hm := mul_le_mul_of_nonneg_left hk_sum hdeg_nonneg
        have hqk : 0 ≤ (q : ℝ) * ((qBinom q k 1 : ℕ) : ℝ) := mul_nonneg hq_nonneg hk_nonneg
        linarith
    _ = ((q * qBinom q (n - k) 1 * qBinom q k 1 : ℕ) : ℝ) := by push_cast; ring

end Spectrum

/-! ### 3. The Grassmann Poincaré inequality -/

section Poincare

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

omit [Fintype F] in
private lemma starProjection_harmonic_zero_eq [Finite F] {k : ℕ} {v : Space F V k}
    {f : ℕ → Space F V k} (hf_mem : ∀ i ≤ k, f i ∈ harmonicSubspace k i)
    (hf_sum : v = ∑ i ∈ Finset.range (k + 1), f i) :
    (harmonicSubspace (F := F) (V := V) k 0).starProjection v = f 0 := by
  have hmem0 : f 0 ∈ harmonicSubspace (F := F) (V := V) k 0 := hf_mem 0 (Nat.zero_le k)
  have horth : v - f 0 ∈ (harmonicSubspace (F := F) (V := V) k 0)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hsum_sub : v - f 0 = ∑ i ∈ Finset.range k, f (i + 1) := by
      rw [hf_sum, Finset.sum_range_succ']
      abel
    rw [hsum_sub, inner_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : i + 1 ≤ k := by rw [Finset.mem_range] at hi; omega
    exact harmonicSubspace_orthogonal (Nat.zero_le k) hi1 (by omega) hu (hf_mem (i + 1) hi1)
  have hproj : (harmonicSubspace (F := F) (V := V) k 0).starProjection (f 0 + (v - f 0)) =
      (harmonicSubspace (F := F) (V := V) k 0).starProjection (f 0) +
      (harmonicSubspace (F := F) (V := V) k 0).starProjection (v - f 0) :=
    map_add _ _ _
  have horth0 : (harmonicSubspace (F := F) (V := V) k 0).starProjection (v - f 0) = 0 := by
    set K := harmonicSubspace (F := F) (V := V) k 0
    have h1 := Submodule.starProjection_inner_eq_zero (v - f 0)
      (K.starProjection (v - f 0)) (K.starProjection_apply_mem _)
    have h2 := (Submodule.mem_orthogonal _ _).mp horth _ (K.starProjection_apply_mem (v - f 0))
    rw [real_inner_comm] at h2
    rw [inner_sub_left, h2, zero_sub, neg_eq_zero, inner_self_eq_zero] at h1
    exact h1
  rw [add_sub_cancel, Submodule.starProjection_eq_self_iff.mpr hmem0, horth0, add_zero] at hproj
  exact hproj

/-- **Sharp Grassmann Poincaré Inequality**: for any finite division ring $F$ of cardinality
$q = |F|$, finite left $F$-vector space $V$, and $k \in \mathbb{N}$, every
$f \in \mathrm{Space}\, F\, V\, k$ satisfies
$\bigl(1 - |F|^{-1}\bigr) \|f - P_{=0} f\|^2 \le \langle f, (I - T_{\mathsf{Gr}}) f \rangle$. -/
theorem poincare_normAdjOp_sharp (k : ℕ) (f : Space F V k) :
    (1 - (Fintype.card F : ℝ)⁻¹) *
        ‖f - (harmonicSubspace (F := F) (V := V) k 0).starProjection f‖ ^ 2 ≤
      @inner ℝ (Space F V k) _ f (f - normAdjOp k f) := by
  by_cases hkn : k < Module.finrank F V
  · rcases eq_or_ne k 0 with rfl | hk0
    · have hconst : f ∈ harmonicSubspace (F := F) (V := V) 0 0 := by
        rw [harmonicSubspace_zero, mem_inclSubspace_zero_iff]
        refine ⟨f (Grassmannian.defaultZero F V), fun A ↦ ?_⟩
        rw [@Subsingleton.elim _ Grassmannian.subsingleton_zero A (Grassmannian.defaultZero F V)]
      have hproj : (harmonicSubspace (F := F) (V := V) 0 0).starProjection f = f :=
        Submodule.starProjection_eq_self_iff.mpr hconst
      rw [hproj, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
      have hnorm : normAdjOp (F := F) (V := V) 0 f = 0 := by
        rw [normAdjOp_apply, grassmannGraphDegree_zero, Nat.cast_zero, inv_zero, zero_smul]
      rw [hnorm, sub_zero, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
      have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq1
      have hd_pos : (0 : ℝ) <
          (grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k : ℝ) := by
        exact_mod_cast grassmannGraphDegree_pos hq1 hk1 hkn
      obtain ⟨g, hg_mem, hg_sum, hg_norm⟩ := exists_harmonic_decomp f
      have hf0 : (harmonicSubspace (F := F) (V := V) k 0).starProjection f = g 0 :=
        starProjection_harmonic_zero_eq hg_mem hg_sum
      have hsub_norm :
          ‖f - (harmonicSubspace (F := F) (V := V) k 0).starProjection f‖ ^ 2 =
            ∑ i ∈ Finset.range k, ‖g (i + 1)‖ ^ 2 := by
        rw [hf0]
        have hfg : f - g 0 = ∑ i ∈ Finset.range k, g (i + 1) := by
          rw [hg_sum, Finset.sum_range_succ']
          abel
        rw [hfg, ← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : i + 1 ≤ k := by rw [Finset.mem_range] at hi; omega
        rw [inner_sum, Finset.sum_eq_single i]
        · exact real_inner_self_eq_norm_sq (g (i + 1))
        · intro j hj hji
          have hj1 : j + 1 ≤ k := by rw [Finset.mem_range] at hj; omega
          exact harmonicSubspace_orthogonal hi1 hj1 (by omega) (hg_mem _ hi1) (hg_mem _ hj1)
        · intro hmem; exact absurd hi hmem
      have hTf : normAdjOp k f = ∑ i ∈ Finset.range (k + 1),
          ((grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k : ℝ)⁻¹ *
            adjEigenvalue (Fintype.card F) (Module.finrank F V) k i) • g i := by
        conv_lhs => rw [hg_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact normAdjOp_eq_smul_of_mem_harmonicSubspace hik (hg_mem i hik)
      have hinner_Tf : @inner ℝ (Space F V k) _ f (normAdjOp k f) =
          ∑ i ∈ Finset.range (k + 1),
            ((grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k : ℝ)⁻¹ *
              adjEigenvalue (Fintype.card F) (Module.finrank F V) k i) * ‖g i‖ ^ 2 := by
        rw [hTf]
        conv_lhs => rw [hg_sum]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq]
        · intro j hj hji
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [inner_smul_right,
            harmonicSubspace_orthogonal hik hjk hji.symm (hg_mem i hik) (hg_mem j hjk), mul_zero]
        · intro hmem; exact absurd hi hmem
      have h0_val :
          (grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k : ℝ)⁻¹ *
            adjEigenvalue (Fintype.card F) (Module.finrank F V) k 0 = 1 := by
        rw [adjEigenvalue_zero, inv_mul_cancel₀ hd_pos.ne']
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hg_norm, hinner_Tf,
        Finset.sum_range_succ', Finset.sum_range_succ', h0_val, one_mul, hsub_norm,
        Finset.mul_sum]
      have hsub_sum :
          (∑ i ∈ Finset.range k, ‖g (i + 1)‖ ^ 2 + ‖g 0‖ ^ 2) -
            (∑ i ∈ Finset.range k,
              ((grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k : ℝ)⁻¹ *
                adjEigenvalue (Fintype.card F) (Module.finrank F V) k (i + 1)) * ‖g (i + 1)‖ ^ 2 +
              ‖g 0‖ ^ 2) =
          ∑ i ∈ Finset.range k,
            (1 - (grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k : ℝ)⁻¹ *
              adjEigenvalue (Fintype.card F) (Module.finrank F V) k (i + 1)) * ‖g (i + 1)‖ ^ 2 := by
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      rw [hsub_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hbound := adjEigenvalue_mul_le_degree (q := Fintype.card F)
        (n := Module.finrank F V) (k := k) (i := i + 1) hq1 (Nat.succ_pos i)
      have hdiv :
          (grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k : ℝ)⁻¹ *
            adjEigenvalue (Fintype.card F) (Module.finrank F V) k (i + 1) ≤
          (Fintype.card F : ℝ)⁻¹ := by
        rw [inv_mul_eq_div, div_le_iff₀ hd_pos]
        have hm := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hq_pos.le)
        rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul] at hm
        linarith
      linarith
  · have hdeg0 : grassmannGraphDegree (Fintype.card F) (Module.finrank F V) k = 0 :=
      grassmannGraphDegree_of_le (not_lt.mp hkn)
    have hnorm0 : normAdjOp (F := F) (V := V) k f = 0 := by
      rw [normAdjOp_apply, hdeg0, Nat.cast_zero, inv_zero, zero_smul]
    have hconst : f ∈ harmonicSubspace (F := F) (V := V) k 0 := by
      rw [harmonicSubspace_zero, mem_inclSubspace_zero_iff]
      rcases eq_or_lt_of_le (not_lt.mp hkn) with heq | hlt
      · refine ⟨f (Grassmannian.ofFinrankEq heq), fun A ↦ ?_⟩
        have hsub : Subsingleton (Grassmannian F k V) :=
          Grassmannian.subsingleton_of_finrank_le (by omega)
        rw [@Subsingleton.elim _ hsub A (Grassmannian.ofFinrankEq heq)]
      · refine ⟨0, fun A ↦ ?_⟩
        exact absurd (A.finrank_submodule.symm.trans_le (Submodule.finrank_le A.submodule))
          (not_le.mpr hlt)
    have hproj : (harmonicSubspace (F := F) (V := V) k 0).starProjection f = f :=
      Submodule.starProjection_eq_self_iff.mpr hconst
    rw [hproj, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, hnorm0, sub_zero,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _

/-- **Grassmann Poincaré Inequality**: since $|F| \ge 2$ for every finite division ring $F$,
$\frac{1}{2} \|f - P_{=0} f\|^2 \le \langle f, (I - T_{\mathsf{Gr}}) f \rangle$. -/
theorem poincare_normAdjOp (k : ℕ) (f : Space F V k) :
    (1 / 2 : ℝ) *
        ‖f - (harmonicSubspace (F := F) (V := V) k 0).starProjection f‖ ^ 2 ≤
      @inner ℝ (Space F V k) _ f (f - normAdjOp k f) := by
  have h2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hinv : (Fintype.card F : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (Fintype.card F : ℝ)⁻¹ := by linarith
  exact (mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)).trans (poincare_normAdjOp_sharp k f)

end Poincare

/-! ### 4. Concrete evaluation and sharpness witnesses -/

section Witnesses

/-- Concrete evaluation of the Grassmann adjacency degree and eigenvalues on $2$-planes in
$\mathbb{F}_2^4$: degree $18$, $\mu_0 = 18$, $\mu_1 = 3$, and $\mu_2 = -3$. -/
theorem adjEigenvalue_two_four_two_eval :
    Nontrivial (Fin 4 → ZMod 2) ∧
      grassmannGraphDegree 2 4 2 = 18 ∧
      adjEigenvalue 2 4 2 0 = 18 ∧
      adjEigenvalue 2 4 2 1 = 3 ∧
      adjEigenvalue 2 4 2 2 = -3 := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · simp [grassmannGraphDegree_def, qBinom_one_right, Finset.sum_range_succ]
  · rw [adjEigenvalue_zero]
    simp [grassmannGraphDegree_def, qBinom_one_right, Finset.sum_range_succ]
  · simp [adjEigenvalue_def, qBinom_one_right, Finset.sum_range_succ]; norm_num
  · simp [adjEigenvalue_def, qBinom_one_right, Finset.sum_range_succ]; norm_num

/-- Concrete `[Nontrivial]` eigenspace and Poincaré witness on $2$-planes in $\mathbb{F}_2^4$:
there exists a nonzero $v \in V_{2, 1}$ satisfying $T_{\mathsf{Gr}} v = \frac{1}{6} v$ and
$\langle v, (I - T_{\mathsf{Gr}}) v \rangle = \frac{5}{6} \|v\|^2 > \frac{1}{2} \|v\|^2$. -/
theorem exists_adj_eigen_witness_zmod_two_fin_four :
    Nontrivial (Fin 4 → ZMod 2) ∧
      ∃ v : Space (ZMod 2) (Fin 4 → ZMod 2) 2,
        v ≠ 0 ∧
        v ∈ harmonicSubspace (F := ZMod 2) (V := Fin 4 → ZMod 2) 2 1 ∧
        normAdjOp 2 v = (1 / 6 : ℝ) • v ∧
        @inner ℝ (Space (ZMod 2) (Fin 4 → ZMod 2) 2) _ v (v - normAdjOp 2 v) =
          (5 / 6 : ℝ) * ‖v‖ ^ 2 := by
  classical
  have hfin4 : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := Module.finrank_fin_fun (ZMod 2)
  have hcard1 : Fintype.card (Grassmannian (ZMod 2) 1 (Fin 4 → ZMod 2)) = 15 := by
    rw [card_grassmannian, ZMod.card 2, hfin4, qBinom_one_right, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  obtain ⟨L₀⟩ := Fintype.card_pos_iff.mp (hcard1.symm ▸ by norm_num :
    0 < Fintype.card (Grassmannian (ZMod 2) 1 (Fin 4 → ZMod 2)))
  obtain ⟨L₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (hcard1.symm ▸ by norm_num :
    1 < Fintype.card (Grassmannian (ZMod 2) 1 (Fin 4 → ZMod 2))) L₀
  let y : Space (ZMod 2) (Fin 4 → ZMod 2) 1 :=
    WithLp.toLp 2 fun L ↦ if L = L₀ then (1 : ℝ) else if L = L₁ then -1 else 0
  have hy_ker : y ∈ LinearMap.ker (inclOp (F := ZMod 2) (V := Fin 4 → ZMod 2) 0 1) := by
    rw [LinearMap.mem_ker]
    ext P
    rw [inclOp_apply_filter, PiLp.zero_apply]
    have hall : ∀ L : Grassmannian (ZMod 2) 1 (Fin 4 → ZMod 2), P.submodule ≤ L.submodule := fun L ↦
      (Submodule.finrank_eq_zero.mp P.finrank_submodule) ▸ bot_le
    rw [Finset.filter_true_of_mem fun L _ ↦ hall L]
    have hsum : ∑ L : Grassmannian (ZMod 2) 1 (Fin 4 → ZMod 2), y L = 0 := by
      have hpt (L : Grassmannian (ZMod 2) 1 (Fin 4 → ZMod 2)) :
          y L = (if L = L₀ then (1 : ℝ) else 0) - (if L = L₁ then 1 else 0) := by
        change (if L = L₀ then (1 : ℝ) else if L = L₁ then -1 else 0) = _
        split_ifs with h0 h1
        · exact absurd (h0.symm.trans h1) hne.symm
        · ring
        · ring
        · ring
      simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        sub_self]
    exact hsum
  let v := inclOpAdj (F := ZMod 2) (V := Fin 4 → ZMod 2) 1 2 y
  have hv_mem : v ∈ harmonicSubspace (F := ZMod 2) (V := Fin 4 → ZMod 2) 2 1 := by
    rw [harmonicSubspace_eq_map_ker le_rfl]
    exact ⟨y, hy_ker, rfl⟩
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hinj := inclOpAdj_one_injective (F := ZMod 2) (V := Fin 4 → ZMod 2) (k := 2)
      (by decide) (by rw [hfin4]; decide)
    have hy0 : y = 0 := hinj (hv0.trans (map_zero _).symm)
    have hL0 : y L₀ = 0 := by rw [hy0]; rfl
    have h1 : y L₀ = 1 := by simp [y]
    linarith
  refine ⟨inferInstance, v, hv_ne, hv_mem, ?_, ?_⟩
  · rw [normAdjOp_eq_smul_of_mem_harmonicSubspace (by decide) hv_mem, ZMod.card 2, hfin4]
    have ⟨_, hd, _, h1, _⟩ := adjEigenvalue_two_four_two_eval
    rw [hd, h1]
    norm_num
  · have hT : normAdjOp 2 v = (1 / 6 : ℝ) • v := by
      rw [normAdjOp_eq_smul_of_mem_harmonicSubspace (by decide) hv_mem, ZMod.card 2, hfin4]
      have ⟨_, hd, _, h1, _⟩ := adjEigenvalue_two_four_two_eval
      rw [hd, h1]
      norm_num
    rw [hT, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring

end Witnesses

end GrassmannScheme
