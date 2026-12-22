module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Perron's Asymptotic Rate Theorem for Perturbed Linear Difference Equations

This module formalizes Pituk's asymptotic root-rate theorem for asymptotically autonomous
perturbed linear difference equations
$$V_{n+1} = (A + B(n)) V_n \qquad (n \in \mathbb{N})$$
on finite-dimensional complex and real coordinate spaces, where $\|B(n)\| \to 0$ as $n \to \infty$
(M. Pituk, *More on Poincaré's and Perron's theorems for difference equations*,
*J. Difference Equ. Appl.* 8 (2002), 201–216, Theorem 2.1): either $V_n = 0$ for all sufficiently
large $n$, or there exists an eigenvalue $\lambda \in \mathbb{C}$ of $A$ such that
$$
  \lim_{n \to \infty} \|V_n\|^{1/n} = \|\lambda\|.
$$

## Proof overview

1. **Empty index set**: when `IsEmpty ι`, the ambient space `ι → ℂ` is trivial, so `V n = 0` for
   all `n`.
2. **Upper triangularization and diagonal rescaling**: when `Nonempty ι` (`k = Fintype.card ι`),
   algebraic closure of `ℂ` yields a basis in which `Matrix.mulVecLin A` has an upper triangular
   matrix `T` whose diagonal entries `T i i` are eigenvalues of `Matrix.mulVecLin A`. Rescaling
   the $i$-th basis vector by $\varepsilon^i$ ($0 < \varepsilon \le 1$) preserves the diagonal
   entries while making every off-diagonal entry satisfy $\|U_{i j}\| \le \delta / k$.
3. **Threshold dichotomy**: for any $R > 0$ outside $\{\|\lambda\| : \lambda \in \sigma(A)\}$,
   splitting coordinates into $I_+ = \{i : \|\lambda_i\| > R\}$ and
   $I_- = \{i : \|\lambda_i\| < R\}$ separates unstable exponential growth from stable decay:
   either $\|W_n\|_+ \le \|W_n\|_-$ for all large $n$ (forcing $\limsup_{n \to \infty}
   \|V_n\|^{1/n} < R$, and $V_n = 0$ eventually when $I_- = \emptyset$), or
   $\|W_{N_0}\|_+ > \|W_{N_0}\|_-$ at some large $N_0$ (propagating inductively and forcing
   $\liminf_{n \to \infty} \|V_n\|^{1/n} > R$).
4. **Convergence and eigenvalue identification**: finiteness of the spectrum prevents any $R > 0$
   from lying strictly between $\liminf_{n \to \infty} \|V_n\|^{1/n}$ and
   $\limsup_{n \to \infty} \|V_n\|^{1/n}$, establishing existence of the limit $\rho \ge 0$; if
   $\rho > 0$ then $\rho = \|\lambda\|$ for an eigenvalue $\lambda$ of $A$, while if $\rho = 0$
   and $0$ is not an eigenvalue of $A$, applying the dichotomy below $\min_i \|\lambda_i\|$ forces
   $V_n = 0$ for all sufficiently large $n$.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Dynamics.perron_asymptotic_rate_of_tendsto_zero`: Pituk's asymptotic root-rate theorem for
  complex perturbed linear difference equations `V (n + 1) = (A + B n) *ᵥ V n`.
- `Dynamics.perron_asymptotic_rate_real_of_tendsto_zero`: real-matrix specialization stated in
  terms of eigenvalues of the complexified matrix `A.map Complex.ofReal`.
- `Dynamics.perron_asymptotic_rate_or_ratio_of_tendsto_zero`: disjunction form combining the
  ultimate vanishing case, the $n$-th root limit, and the consecutive norm ratio limit.
- `Dynamics.perron_asymptotic_rate_diag_witness`: concrete non-vacuity witness on `Fin 2 → ℂ`
  with $A = \mathrm{diag}(2, 1/2)$, $B(n) = \mathrm{diag}(1/(n+1), 0)$, and $V_0 = (1, 1)$.

## References

* Mai Nam Phong, *Global behavior of positive solutions of a third order difference equations
  system*, arXiv:2108.05534 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

section Helpers

private theorem exists_basis_toMatrix_isUpperTriangular
    {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : Module.End K V) {k : ℕ} (hk : Module.finrank K V = k) :
    ∃ b : Module.Basis (Fin k) K V, (LinearMap.toMatrix b b f).IsUpperTriangular := by
  induction k generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp hk
    refine ⟨Module.Basis.empty V, ?_⟩
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hk]; exact Nat.zero_lt_succ m)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hμ)
    have hfv₀ : f v₀ = μ • v₀ := Module.End.mem_eigenspace_iff.mp hv₀_mem
    let S : Submodule K V := Submodule.span K {v₀}
    have hfinS : Module.finrank K S = 1 := finrank_span_singleton hv₀_ne
    have hinvS : ∀ x ∈ S, f x ∈ S := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hfv₀, smul_smul]
      exact Submodule.smul_mem S _ (Submodule.subset_span rfl)
    let fQ : Module.End K (V ⧸ S) :=
      Submodule.mapQ S S f fun x hx ↦ hinvS x hx
    have hfinQ : Module.finrank K (V ⧸ S) = m := by
      have hadd := Submodule.finrank_quotient_add_finrank S
      linarith
    obtain ⟨bQ, hbQ⟩ := ih fQ hfinQ
    let w : Fin m → V := fun j ↦ (Submodule.mkQ_surjective S (bQ j)).choose
    have hw : ∀ j : Fin m, S.mkQ (w j) = bQ j :=
      fun j ↦ (Submodule.mkQ_surjective S (bQ j)).choose_spec
    let u : Fin (m + 1) → V := Fin.cons v₀ w
    have hu : LinearIndependent K u := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_succ] at hc
      have hQ0 : S.mkQ (c 0 • u 0 + ∑ j : Fin m, c j.succ • u j.succ) = 0 := by
        rw [hc, map_zero]
      have hv₀S : S.mkQ v₀ = 0 :=
        (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span rfl)
      simp only [u, Fin.cons_zero, Fin.cons_succ, map_add, map_smul, hv₀S, smul_zero,
        zero_add, map_sum, hw] at hQ0
      have hc_succ : ∀ j : Fin m, c j.succ = 0 :=
        Fintype.linearIndependent_iff.mp bQ.linearIndependent (fun j ↦ c j.succ) hQ0
      have hc0 : c 0 = 0 := by
        simp only [u, Fin.cons_zero, Fin.cons_succ, hc_succ, zero_smul,
          Finset.sum_const_zero, add_zero, smul_eq_zero] at hc
        exact hc.resolve_right hv₀_ne
      intro i
      exact Fin.cases hc0 hc_succ i
    let b : Module.Basis (Fin (m + 1)) K V :=
      Module.Basis.mk hu (hu.span_eq_top_of_card_eq_finrank (by simp [hk])).ge
    have hb : ∀ i : Fin (m + 1), b i = u i := fun i ↦ Module.Basis.mk_apply hu _ i
    refine ⟨b, ?_⟩
    intro i j hji
    rw [LinearMap.toMatrix_apply]
    refine Fin.cases ?_ ?_ j hji
    · intro h0i
      have hb0 : b 0 = v₀ := hb 0
      have h0i_ne : (0 : Fin (m + 1)) ≠ i := Fin.ne_of_lt h0i
      rw [hb0, hfv₀, ← hb0, map_smul, Module.Basis.repr_self, smul_apply,
        Finsupp.single_eq_of_ne h0i_ne.symm, smul_zero]
    · intro j' hj'i
      have hi_ne : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hj'i)
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi_ne
      have hji' : j' < i' := Nat.succ_lt_succ_iff.mp hj'i
      let MQ := LinearMap.toMatrix bQ bQ fQ
      have hQ_eq : S.mkQ (f (w j') - ∑ l : Fin m, MQ l j' • w l) = 0 := by
        rw [map_sub]
        change fQ (S.mkQ (w j')) - S.mkQ (∑ l : Fin m, MQ l j' • w l) = 0
        rw [hw j', map_sum]
        simp only [map_smul, hw]
        have hrepr := bQ.sum_repr (fQ (bQ j'))
        simp only [← LinearMap.toMatrix_apply] at hrepr
        rw [hrepr, sub_self]
      have hmemS : f (w j') - ∑ l : Fin m, MQ l j' • w l ∈ S :=
        (Submodule.Quotient.mk_eq_zero S).mp hQ_eq
      obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hmemS
      have hfw : f (b j'.succ) = c₀ • b 0 + ∑ l : Fin m, MQ l j' • b l.succ := by
        rw [hb j'.succ, hb 0]
        simp only [u, Fin.cons_zero, Fin.cons_succ, hb]
        exact eq_add_of_sub_eq hc₀.symm
      have hsum_apply : ∀ (s : Finset (Fin m)) (g : Fin m → Fin (m + 1) →₀ K),
          (∑ l ∈ s, g l) i'.succ = ∑ l ∈ s, g l i'.succ := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
      rw [hfw, map_add, map_sum, add_apply, hsum_apply]
      simp only [map_smul, Module.Basis.repr_self, smul_apply,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero i'), smul_zero, zero_add]
      have hsum : ∑ l : Fin m, MQ l j' • Finsupp.single l.succ (1 : K) i'.succ = MQ i' j' := by
        rw [Finset.sum_eq_single i']
        · simp
        · intro l _ hli
          have hlne : l.succ ≠ i'.succ := (Fin.succ_injective m).ne hli
          rw [Finsupp.single_eq_of_ne hlne.symm, smul_zero]
        · intro hi'mem
          exact absurd (Finset.mem_univ i') hi'mem
      rw [hsum]
      exact hbQ hji'

private theorem exists_scaled_basis_of_isUpperTriangular
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℂ)
    (b₀ : Module.Basis (Fin (Fintype.card ι)) ℂ (ι → ℂ))
    (hb₀ : (LinearMap.toMatrix b₀ b₀ (Matrix.mulVecLin A)).IsUpperTriangular)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : Module.Basis (Fin (Fintype.card ι)) ℂ (ι → ℂ),
      let U := LinearMap.toMatrix b b (Matrix.mulVecLin A)
      U.IsUpperTriangular ∧
        (∀ i, U i i = LinearMap.toMatrix b₀ b₀ (Matrix.mulVecLin A) i i) ∧
        (∀ i j, i ≠ j → ‖U i j‖ ≤ δ / (Fintype.card ι : ℝ)) := by
  let k := Fintype.card ι
  have hk_pos : 0 < k := Fintype.card_pos
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let T := LinearMap.toMatrix b₀ b₀ (Matrix.mulVecLin A)
  have hT_tri : T.IsUpperTriangular := hb₀
  let M : ℝ := 1 + ‖T‖
  have hM_pos : 0 < M := by positivity
  have hT_le_M : ∀ i j, ‖T i j‖ ≤ M := fun i j ↦
    le_add_of_nonneg_of_le zero_le_one (Matrix.norm_apply_le_norm T)
  let ε : ℝ := min 1 (δ / ((k : ℝ) * M))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ (mul_pos hk_real hM_pos))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_mul : ε * M ≤ δ / (k : ℝ) := by
    have h1 : ε ≤ δ / ((k : ℝ) * M) := min_le_right _ _
    calc ε * M ≤ (δ / ((k : ℝ) * M)) * M :=
          mul_le_mul_of_nonneg_right h1 hM_pos.le
      _ = δ / (k : ℝ) := by
          field_simp [hk_real.ne', hM_pos.ne']
  let u : Fin k → ℂˣ := fun i ↦
    Units.mk0 ((ε : ℂ) ^ (i : ℕ)) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε_pos.ne'))
  let b : Module.Basis (Fin k) ℂ (ι → ℂ) := b₀.unitsSMul u
  have hrepr_b : ∀ (x : ι → ℂ) (i : Fin k), b.repr x i = (u i : ℂ)⁻¹ * b₀.repr x i := by
    intro x i
    have hx := b.sum_repr x
    simp only [b, Module.Basis.unitsSMul_apply, Units.smul_def, smul_smul] at hx
    have hdiff : ∑ l : Fin k, (b.repr x l * (u l : ℂ) - b₀.repr x l) • b₀ l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [hx, b₀.sum_repr, sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp b₀.linearIndependent _ hdiff i
    rw [sub_eq_zero] at hcoeff
    rw [← hcoeff, mul_comm (b.repr x i), inv_mul_cancel_left₀ (u i).ne_zero]
  have hU_entry : ∀ i j : Fin k,
      LinearMap.toMatrix b b (Matrix.mulVecLin A) i j =
        (u i : ℂ)⁻¹ * ((u j : ℂ) * T i j) := by
    intro i j
    rw [LinearMap.toMatrix_apply, hrepr_b]
    dsimp [b, T]
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, LinearMap.toMatrix_apply]
    change (u i : ℂ)⁻¹ * (b₀.repr (A *ᵥ ((u j : ℂ) • b₀ j))) i =
      (u i : ℂ)⁻¹ * ((u j : ℂ) * (b₀.repr (A *ᵥ b₀ j)) i)
    rw [Matrix.mulVec_smul, map_smul, smul_apply, smul_eq_mul]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i j hji
    rw [hU_entry, hT_tri hji, mul_zero, mul_zero]
  · intro i
    rw [hU_entry, ← mul_assoc, inv_mul_cancel₀ (u i).ne_zero, one_mul]
  · intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hsub : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) :=
        (Nat.add_sub_of_le hlt.le).symm
      have hd_pos : 1 ≤ (j : ℕ) - (i : ℕ) := Nat.sub_pos_of_lt hlt
      have hratio : (u i : ℂ)⁻¹ * (u j : ℂ) = (ε : ℂ) ^ ((j : ℕ) - (i : ℕ)) := by
        simp only [u, Units.val_mk0]
        rw [hsub, pow_add, ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hε_pos.ne')), one_mul,
          Nat.add_sub_cancel_left]
      rw [hU_entry, ← mul_assoc, hratio, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hε_pos.le]
      have hpow_le : ε ^ ((j : ℕ) - (i : ℕ)) ≤ ε := by
        simpa using pow_le_pow_of_le_one hε_pos.le hε_le_one hd_pos
      calc ε ^ ((j : ℕ) - (i : ℕ)) * ‖T i j‖
          ≤ ε * M := mul_le_mul hpow_le (hT_le_M i j) (norm_nonneg _) hε_pos.le
        _ ≤ δ / (k : ℝ) := hε_mul
    · exact absurd rfl hij
    · rw [hU_entry, hT_tri hgt, mul_zero, mul_zero, norm_zero]
      positivity

private noncomputable def upperNorm {k : ℕ} (R : ℝ) (lam : Fin k → ℂ) (w : Fin k → ℂ) : ℝ :=
  ((Finset.univ.filter fun i : Fin k ↦ R < ‖lam i‖).sup fun i ↦ ‖w i‖₊ : NNReal)

private noncomputable def lowerNorm {k : ℕ} (R : ℝ) (lam : Fin k → ℂ) (w : Fin k → ℂ) : ℝ :=
  ((Finset.univ.filter fun i : Fin k ↦ ‖lam i‖ < R).sup fun i ↦ ‖w i‖₊ : NNReal)

private theorem upperNorm_nonneg {k : ℕ} (R : ℝ) (lam : Fin k → ℂ) (w : Fin k → ℂ) :
    0 ≤ upperNorm R lam w :=
  NNReal.coe_nonneg _

private theorem lowerNorm_nonneg {k : ℕ} (R : ℝ) (lam : Fin k → ℂ) (w : Fin k → ℂ) :
    0 ≤ lowerNorm R lam w :=
  NNReal.coe_nonneg _

private theorem norm_le_upperNorm_of_lt {k : ℕ} {R : ℝ} {lam : Fin k → ℂ} (w : Fin k → ℂ)
    {i : Fin k} (hi : R < ‖lam i‖) :
    ‖w i‖ ≤ upperNorm R lam w := by
  exact_mod_cast Finset.le_sup (f := fun j : Fin k ↦ ‖w j‖₊)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private theorem norm_le_lowerNorm_of_lt {k : ℕ} {R : ℝ} {lam : Fin k → ℂ} (w : Fin k → ℂ)
    {i : Fin k} (hi : ‖lam i‖ < R) :
    ‖w i‖ ≤ lowerNorm R lam w := by
  exact_mod_cast Finset.le_sup (f := fun j : Fin k ↦ ‖w j‖₊)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private theorem upperNorm_le_norm {k : ℕ} (R : ℝ) (lam : Fin k → ℂ) (w : Fin k → ℂ) :
    upperNorm R lam w ≤ ‖w‖ := by
  have hle : ((Finset.univ.filter fun i : Fin k ↦ R < ‖lam i‖).sup fun i ↦ ‖w i‖₊) ≤ ‖w‖₊ :=
    Finset.sup_le fun i _ ↦ by exact_mod_cast norm_le_pi_norm w i
  exact_mod_cast hle

private theorem lowerNorm_le_norm {k : ℕ} (R : ℝ) (lam : Fin k → ℂ) (w : Fin k → ℂ) :
    lowerNorm R lam w ≤ ‖w‖ := by
  have hle : ((Finset.univ.filter fun i : Fin k ↦ ‖lam i‖ < R).sup fun i ↦ ‖w i‖₊) ≤ ‖w‖₊ :=
    Finset.sup_le fun i _ ↦ by exact_mod_cast norm_le_pi_norm w i
  exact_mod_cast hle

private theorem norm_eq_max_upperNorm_lowerNorm {k : ℕ} {R : ℝ} {lam : Fin k → ℂ}
    (hne : ∀ i : Fin k, ‖lam i‖ ≠ R) (w : Fin k → ℂ) :
    ‖w‖ = max (upperNorm R lam w) (lowerNorm R lam w) := by
  refine le_antisymm ?_ (max_le (upperNorm_le_norm R lam w) (lowerNorm_le_norm R lam w))
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (upperNorm_nonneg R lam w))]
  intro i
  rcases lt_or_gt_of_ne (hne i) with hlt | hgt
  · exact (norm_le_lowerNorm_of_lt w hlt).trans (le_max_right _ _)
  · exact (norm_le_upperNorm_of_lt w hgt).trans (le_max_left _ _)

private theorem exists_norm_eq_upperNorm_of_pos {k : ℕ} {R : ℝ} {lam : Fin k → ℂ}
    {w : Fin k → ℂ} (hpos : 0 < upperNorm R lam w) :
    ∃ i : Fin k, R < ‖lam i‖ ∧ ‖w i‖ = upperNorm R lam w := by
  let S := Finset.univ.filter fun i : Fin k ↦ R < ‖lam i‖
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h0 : upperNorm R lam w = 0 := by simp [upperNorm, S, hS]
    linarith
  obtain ⟨i, hiS, himax⟩ := Finset.exists_max_image S (fun j ↦ ‖w j‖) hSne
  refine ⟨i, (Finset.mem_filter.mp hiS).2, le_antisymm (norm_le_upperNorm_of_lt w
    (Finset.mem_filter.mp hiS).2) ?_⟩
  have hle : (S.sup fun j ↦ ‖w j‖₊ : NNReal) ≤ ‖w i‖₊ :=
    Finset.sup_le fun j hj ↦ by exact_mod_cast himax j hj
  exact_mod_cast hle

private theorem upperNorm_le_of_forall {k : ℕ} {R : ℝ} {lam : Fin k → ℂ} {w : Fin k → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i : Fin k, R < ‖lam i‖ → ‖w i‖ ≤ C) :
    upperNorm R lam w ≤ C := by
  let CNN : NNReal := ⟨C, hC⟩
  have hle : ((Finset.univ.filter fun i : Fin k ↦ R < ‖lam i‖).sup fun i ↦ ‖w i‖₊) ≤ CNN :=
    Finset.sup_le fun i hi ↦ by exact_mod_cast h i (Finset.mem_filter.mp hi).2
  exact_mod_cast hle

private theorem lowerNorm_le_of_forall {k : ℕ} {R : ℝ} {lam : Fin k → ℂ} {w : Fin k → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i : Fin k, ‖lam i‖ < R → ‖w i‖ ≤ C) :
    lowerNorm R lam w ≤ C := by
  let CNN : NNReal := ⟨C, hC⟩
  have hle : ((Finset.univ.filter fun i : Fin k ↦ ‖lam i‖ < R).sup fun i ↦ ‖w i‖₊) ≤ CNN :=
    Finset.sup_le fun i hi ↦ by exact_mod_cast h i (Finset.mem_filter.mp hi).2
  exact_mod_cast hle

private theorem tendsto_const_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp (Real.log c * ((1 : ℝ) / (n : ℝ)))) atTop
      (𝓝 (Real.exp (Real.log c * 0))) :=
    (Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
  rw [mul_zero, Real.exp_zero] at h1
  exact h1.congr fun n ↦ (Real.rpow_def_of_pos hc _).symm

private theorem eventually_rpow_one_div_le_of_le_mul_pow
    {u : ℕ → ℝ} {c q r₁ : ℝ} {N : ℕ}
    (hu_nn : ∀ n, 0 ≤ u n) (hc_nn : 0 ≤ c) (hq_pos : 0 < q) (hqr : q < r₁)
    (hbound : ∀ n ≥ N, u n ≤ c * q ^ (n - N)) :
    ∀ᶠ n in atTop, u n ^ ((1 : ℝ) / (n : ℝ)) ≤ r₁ := by
  rcases eq_or_lt_of_le hc_nn with rfl | hc_pos
  · filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hu0 : u n = 0 := le_antisymm (by simpa using hbound n hnN) (hu_nn n)
    have hexp : (1 : ℝ) / (n : ℝ) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [hu0, Real.zero_rpow hexp]
    linarith
  · let C : ℝ := c * (q⁻¹) ^ N
    have hC_pos : 0 < C := mul_pos hc_pos (pow_pos (inv_pos.mpr hq_pos) N)
    have hlim : Tendsto (fun n : ℕ ↦ C ^ ((1 : ℝ) / (n : ℝ)) * q) atTop (𝓝 (1 * q)) :=
      (tendsto_const_rpow_one_div hC_pos).mul tendsto_const_nhds
    rw [one_mul] at hlim
    filter_upwards [eventually_ge_atTop (max N 1), hlim.eventually (Iic_mem_nhds hqr)] with n hn hle
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hun_le : u n ≤ C * q ^ n := by
      calc u n ≤ c * q ^ (n - N) := hbound n hnN
        _ = (c * (q⁻¹) ^ N) * (q ^ N * q ^ (n - N)) := by
          rw [mul_assoc, ← mul_assoc ((q⁻¹) ^ N), ← mul_pow, inv_mul_cancel₀ hq_pos.ne',
            one_pow, one_mul]
        _ = C * q ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hnN]
    have hrpow : (C * q ^ n) ^ ((1 : ℝ) / (n : ℝ)) = C ^ ((1 : ℝ) / (n : ℝ)) * q := by
      rw [Real.mul_rpow hC_pos.le (pow_nonneg hq_pos.le n), ← Real.rpow_natCast q n,
        ← Real.rpow_mul hq_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    exact (Real.rpow_le_rpow (hu_nn n) hun_le (by positivity)).trans (hrpow ▸ hle)

private theorem eventually_ge_rpow_one_div_of_mul_pow_le
    {u : ℕ → ℝ} {c q r₂ : ℝ} {N : ℕ}
    (hc_pos : 0 < c) (hq_pos : 0 < q) (hrq : r₂ < q)
    (hbound : ∀ m : ℕ, c * q ^ m ≤ u (N + m)) :
    ∀ᶠ n in atTop, r₂ ≤ u n ^ ((1 : ℝ) / (n : ℝ)) := by
  let C : ℝ := c * (q⁻¹) ^ N
  have hC_pos : 0 < C := mul_pos hc_pos (pow_pos (inv_pos.mpr hq_pos) N)
  have hlim : Tendsto (fun n : ℕ ↦ C ^ ((1 : ℝ) / (n : ℝ)) * q) atTop (𝓝 (1 * q)) :=
    (tendsto_const_rpow_one_div hC_pos).mul tendsto_const_nhds
  rw [one_mul] at hlim
  filter_upwards [eventually_ge_atTop (max N 1), hlim.eventually (Ici_mem_nhds hrq)] with n hn hge
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hun_ge : C * q ^ n ≤ u n := by
    have h1 := hbound (n - N)
    rw [Nat.add_sub_of_le hnN] at h1
    calc C * q ^ n = (c * (q⁻¹) ^ N) * (q ^ N * q ^ (n - N)) := by
          rw [← pow_add, Nat.add_sub_of_le hnN]
      _ = c * q ^ (n - N) := by
          rw [mul_assoc, ← mul_assoc ((q⁻¹) ^ N), ← mul_pow, inv_mul_cancel₀ hq_pos.ne',
            one_pow, one_mul]
      _ ≤ u n := h1
  have hrpow : (C * q ^ n) ^ ((1 : ℝ) / (n : ℝ)) = C ^ ((1 : ℝ) / (n : ℝ)) * q := by
    rw [Real.mul_rpow hC_pos.le (pow_nonneg hq_pos.le n), ← Real.rpow_natCast q n,
      ← Real.rpow_mul hq_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  exact hge.trans (hrpow ▸ Real.rpow_le_rpow (mul_nonneg hC_pos.le (pow_nonneg hq_pos.le n))
    hun_ge (by positivity))

private theorem pituk_threshold_dichotomy
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (B : ℕ → Matrix ι ι ℂ) (V : ℕ → ι → ℂ)
    (hB : Tendsto (fun n ↦ ‖B n‖) atTop (𝓝 0))
    (hV : ∀ n : ℕ, V (n + 1) = (A + B n) *ᵥ V n)
    {R : ℝ} (hR_pos : 0 < R)
    (b₀ : Module.Basis (Fin (Fintype.card ι)) ℂ (ι → ℂ))
    (hb₀ : (LinearMap.toMatrix b₀ b₀ (Matrix.mulVecLin A)).IsUpperTriangular)
    (hR_ne : ∀ i : Fin (Fintype.card ι),
      ‖LinearMap.toMatrix b₀ b₀ (Matrix.mulVecLin A) i i‖ ≠ R) :
    ((∃ r₁ < R, ∀ᶠ n in atTop, ‖V n‖ ^ ((1 : ℝ) / (n : ℝ)) ≤ r₁) ∧
      ((∀ i : Fin (Fintype.card ι),
          R < ‖LinearMap.toMatrix b₀ b₀ (Matrix.mulVecLin A) i i‖) →
        ∀ᶠ n in atTop, V n = 0)) ∨
      (∃ r₂ > R, ∀ᶠ n in atTop, r₂ ≤ ‖V n‖ ^ ((1 : ℝ) / (n : ℝ))) := by
  classical
  let k := Fintype.card ι
  have hk_pos : 0 < k := Fintype.card_pos
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let T := LinearMap.toMatrix b₀ b₀ (Matrix.mulVecLin A)
  let lam : Fin k → ℂ := fun i ↦ T i i
  let gaps : Finset ℝ := Finset.univ.image fun i : Fin k ↦ |‖lam i‖ - R|
  have hgaps_ne : gaps.Nonempty := Finset.univ_nonempty.image _
  let gmin : ℝ := gaps.min' hgaps_ne
  have hgmin_pos : 0 < gmin := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact abs_pos.mpr (sub_ne_zero.mpr (hR_ne i))
  let η : ℝ := (1 / 2 : ℝ) * min R gmin
  have hη_pos : 0 < η := mul_pos (by norm_num) (lt_min hR_pos hgmin_pos)
  have hη_le_half_R : η ≤ R / 2 := by
    have hmin : min R gmin ≤ R := min_le_left _ _
    dsimp [η]
    linarith
  have hη_gap : ∀ i : Fin k, 2 * η ≤ |‖lam i‖ - R| := by
    intro i
    have h1 : gmin ≤ |‖lam i‖ - R| :=
      Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have h2 : min R gmin ≤ gmin := min_le_right _ _
    dsimp [η]
    linarith
  let qPlus : ℝ := R + η
  let qMinus : ℝ := R - η
  have hqMinus_pos : 0 < qMinus := by dsimp [qMinus]; linarith
  have hqMinus_lt_R : qMinus < R := by dsimp [qMinus]; linarith
  have hR_lt_qPlus : R < qPlus := by dsimp [qPlus]; linarith
  have hqMinus_lt_qPlus : qMinus < qPlus := hqMinus_lt_R.trans hR_lt_qPlus
  have hlam_plus : ∀ i : Fin k, R < ‖lam i‖ → qPlus ≤ ‖lam i‖ - η := by
    intro i hi
    have hg := hη_gap i
    rw [abs_of_pos (sub_pos.mpr hi)] at hg
    dsimp [qPlus]
    linarith
  have hlam_minus : ∀ i : Fin k, ‖lam i‖ < R → ‖lam i‖ + η ≤ qMinus := by
    intro i hi
    have hg := hη_gap i
    rw [abs_of_neg (sub_neg.mpr hi)] at hg
    dsimp [qMinus]
    linarith
  let δ : ℝ := η / 2
  have hδ_pos : 0 < δ := half_pos hη_pos
  obtain ⟨b, _, hb_diag, hb_off⟩ := exists_scaled_basis_of_isUpperTriangular A b₀ hb₀ hδ_pos
  let U := LinearMap.toMatrix b b (Matrix.mulVecLin A)
  let B' : ℕ → Matrix (Fin k) (Fin k) ℂ :=
    fun n ↦ LinearMap.toMatrix b b (Matrix.mulVecLin (B n))
  let W : ℕ → Fin k → ℂ := fun n ↦ (b.repr (V n) : Fin k → ℂ)
  let C_hi : ℝ := 1 + ∑ j : ι, ‖(b.repr (Pi.single j 1) : Fin k → ℂ)‖
  have hC_hi_pos : 0 < C_hi := by positivity
  have hW_le_V : ∀ x : ι → ℂ, ‖(b.repr x : Fin k → ℂ)‖ ≤ C_hi * ‖x‖ := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_hi_pos.le (norm_nonneg x))]
    intro i
    have hx_sum : x = ∑ j : ι, x j • Pi.single j 1 := by
      ext l
      simp [Pi.single_apply]
    have hrepr_sum : b.repr x i = ∑ j : ι, x j * b.repr (Pi.single j 1) i := by
      conv_lhs => rw [hx_sum]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hrepr_sum]
    calc ‖∑ j : ι, x j * b.repr (Pi.single j 1) i‖
        ≤ ∑ j : ι, ‖x j * b.repr (Pi.single j 1) i‖ := norm_sum_le _ _
      _ ≤ (∑ j : ι, ‖(b.repr (Pi.single j 1) : Fin k → ℂ)‖) * ‖x‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, mul_comm ‖(b.repr (Pi.single j 1) : Fin k → ℂ)‖]
        exact mul_le_mul (norm_le_pi_norm x j)
          (norm_le_pi_norm (b.repr (Pi.single j 1) : Fin k → ℂ) i)
          (norm_nonneg _) (norm_nonneg _)
      _ ≤ C_hi * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le zero_le_one le_rfl) (norm_nonneg x)
  let C_lo : ℝ := 1 + ∑ i : Fin k, ‖b i‖
  have hC_lo_pos : 0 < C_lo := by positivity
  have hV_le_W : ∀ x : ι → ℂ, ‖x‖ ≤ C_lo * ‖(b.repr x : Fin k → ℂ)‖ := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_lo_pos.le (norm_nonneg _))]
    intro l
    have hx_sum : x = ∑ i : Fin k, b.repr x i • b i := (b.sum_repr x).symm
    have hxl : x l = ∑ i : Fin k, b.repr x i * b i l := by
      conv_lhs => rw [hx_sum]
      simp [Finset.sum_apply, smul_eq_mul]
    rw [hxl]
    calc ‖∑ i : Fin k, b.repr x i * b i l‖
        ≤ ∑ i : Fin k, ‖b.repr x i * b i l‖ := norm_sum_le _ _
      _ ≤ (∑ i : Fin k, ‖b i‖) * ‖(b.repr x : Fin k → ℂ)‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, mul_comm ‖b i‖]
        exact mul_le_mul (norm_le_pi_norm (b.repr x : Fin k → ℂ) i) (norm_le_pi_norm (b i) l)
          (norm_nonneg _) (norm_nonneg _)
      _ ≤ C_lo * ‖(b.repr x : Fin k → ℂ)‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le zero_le_one le_rfl) (norm_nonneg _)
  let C_mat : ℝ := 1 + ∑ j : Fin k, C_hi * ((k : ℝ) * ‖b j‖)
  have hC_mat_pos : 0 < C_mat := by positivity
  have hB'_bound : ∀ n : ℕ, ‖B' n‖ ≤ C_mat * ‖B n‖ := by
    intro n
    rw [Matrix.norm_le_iff (mul_nonneg hC_mat_pos.le (norm_nonneg _))]
    intro i j
    dsimp [B']
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply]
    have hmv : ‖B n *ᵥ b j‖ ≤ (k : ℝ) * ‖b j‖ * ‖B n‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro l
      simp only [Matrix.mulVec, dotProduct]
      calc ‖∑ m : ι, B n l m * b j m‖
          ≤ ∑ m : ι, ‖B n l m * b j m‖ := norm_sum_le _ _
        _ ≤ ∑ _m : ι, ‖B n‖ * ‖b j‖ := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (Matrix.norm_apply_le_norm (B n)) (norm_le_pi_norm (b j) m)
            (norm_nonneg _) (norm_nonneg _)
        _ = (k : ℝ) * ‖b j‖ * ‖B n‖ := by
          simp [k]
          ring
    calc ‖b.repr (B n *ᵥ b j) i‖
        ≤ ‖(b.repr (B n *ᵥ b j) : Fin k → ℂ)‖ :=
          norm_le_pi_norm (b.repr (B n *ᵥ b j) : Fin k → ℂ) i
      _ ≤ C_hi * ‖B n *ᵥ b j‖ := hW_le_V _
      _ ≤ C_hi * ((k : ℝ) * ‖b j‖ * ‖B n‖) :=
        mul_le_mul_of_nonneg_left hmv hC_hi_pos.le
      _ = (C_hi * ((k : ℝ) * ‖b j‖)) * ‖B n‖ := by ring
      _ ≤ C_mat * ‖B n‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hle : C_hi * ((k : ℝ) * ‖b j‖) ≤ ∑ l : Fin k, C_hi * ((k : ℝ) * ‖b l‖) :=
          Finset.single_le_sum (f := fun l : Fin k ↦ C_hi * ((k : ℝ) * ‖b l‖))
            (fun l _ ↦ by positivity) (Finset.mem_univ j)
        linarith
  have hB'_tendsto : Tendsto (fun n ↦ ‖B' n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hB'_bound ?_
    simpa using tendsto_const_nhds.mul hB
  have hW_rec : ∀ n : ℕ, W (n + 1) = (U + B' n) *ᵥ W n := by
    intro n
    ext i
    dsimp [W]
    rw [hV n]
    have hV_sum : V n = ∑ j : Fin k, b.repr (V n) j • b j := (b.sum_repr (V n)).symm
    have hsum_eval : ∀ (s : Finset (Fin k)) (g : Fin k → Fin k →₀ ℂ),
        (∑ j ∈ s, g j) i = ∑ j ∈ s, g j i := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
    have hrepr_step : b.repr ((A + B n) *ᵥ V n) i =
        ∑ j : Fin k, b.repr (V n) j * (b.repr (A *ᵥ b j) i + b.repr (B n *ᵥ b j) i) := by
      conv_lhs => rw [hV_sum]
      rw [Matrix.mulVec_sum, map_sum, hsum_eval]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.add_mulVec, map_smul, map_add, smul_apply,
        add_apply, smul_eq_mul, mul_comm]
    rw [hrepr_step, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.add_apply, U, B', LinearMap.toMatrix_apply, Matrix.mulVecLin_apply]
    ring
  have hδk_pos : 0 < δ / (k : ℝ) := div_pos hδ_pos hk_real
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hB'_tendsto.eventually (Iic_mem_nhds hδk_pos))
  have hU_diag : ∀ i : Fin k, U i i = lam i := hb_diag
  have hstep_err : ∀ n ≥ N₁, ∀ i : Fin k, ‖W (n + 1) i - lam i * W n i‖ ≤ η * ‖W n‖ := by
    intro n hn i
    have hrec_i : W (n + 1) i =
        lam i * W n i + (∑ j ∈ Finset.univ.erase i, U i j * W n j) +
          ∑ j : Fin k, B' n i j * W n j := by
      rw [hW_rec n, Matrix.mulVec, dotProduct]
      simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hU_diag i, add_assoc]
    have hsub : W (n + 1) i - lam i * W n i =
        (∑ j ∈ Finset.univ.erase i, U i j * W n j) + ∑ j : Fin k, B' n i j * W n j := by
      rw [hrec_i]
      ring
    rw [hsub]
    have h_off : ‖∑ j ∈ Finset.univ.erase i, U i j * W n j‖ ≤ δ * ‖W n‖ := by
      calc ‖∑ j ∈ Finset.univ.erase i, U i j * W n j‖
          ≤ ∑ j ∈ Finset.univ.erase i, ‖U i j * W n j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, (δ / (k : ℝ)) * ‖W n‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (hb_off i j (Finset.ne_of_mem_erase hj).symm)
            (norm_le_pi_norm (W n) j) (norm_nonneg _) hδk_pos.le
        _ = ((Finset.univ.erase i).card : ℝ) * ((δ / (k : ℝ)) * ‖W n‖) := by simp
        _ ≤ (k : ℝ) * ((δ / (k : ℝ)) * ‖W n‖) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hδk_pos.le (norm_nonneg _))
          exact Nat.cast_le.mpr (Finset.card_erase_le.trans (by simp [k]))
        _ = δ * ‖W n‖ := by field_simp [hk_real.ne']
    have h_pert : ‖∑ j : Fin k, B' n i j * W n j‖ ≤ δ * ‖W n‖ := by
      calc ‖∑ j : Fin k, B' n i j * W n j‖
          ≤ ∑ j : Fin k, ‖B' n i j * W n j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin k, (δ / (k : ℝ)) * ‖W n‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul ((Matrix.norm_apply_le_norm (B' n)).trans (hN₁ n hn))
            (norm_le_pi_norm (W n) j) (norm_nonneg _) hδk_pos.le
        _ = (k : ℝ) * ((δ / (k : ℝ)) * ‖W n‖) := by simp [k]
        _ = δ * ‖W n‖ := by field_simp [hk_real.ne']
    calc ‖(∑ j ∈ Finset.univ.erase i, U i j * W n j) + ∑ j : Fin k, B' n i j * W n j‖
        ≤ ‖∑ j ∈ Finset.univ.erase i, U i j * W n j‖ + ‖∑ j : Fin k, B' n i j * W n j‖ :=
          norm_add_le _ _
      _ ≤ δ * ‖W n‖ + δ * ‖W n‖ := add_le_add h_off h_pert
      _ = η * ‖W n‖ := by dsimp [δ]; ring
  have h_lower_step : ∀ n ≥ N₁, lowerNorm R lam (W (n + 1)) ≤ qMinus * ‖W n‖ := by
    intro n hn
    refine lowerNorm_le_of_forall (mul_nonneg hqMinus_pos.le (norm_nonneg _)) fun i hi ↦ ?_
    have herr := hstep_err n hn i
    have htri : ‖W (n + 1) i‖ ≤ ‖lam i * W n i‖ + ‖W (n + 1) i - lam i * W n i‖ := by
      simpa using norm_add_le (lam i * W n i) (W (n + 1) i - lam i * W n i)
    calc ‖W (n + 1) i‖
        ≤ ‖lam i‖ * ‖W n i‖ + η * ‖W n‖ := by rw [norm_mul] at htri; linarith
      _ ≤ ‖lam i‖ * ‖W n‖ + η * ‖W n‖ := by gcongr; exact norm_le_pi_norm (W n) i
      _ = (‖lam i‖ + η) * ‖W n‖ := by ring
      _ ≤ qMinus * ‖W n‖ := mul_le_mul_of_nonneg_right (hlam_minus i hi) (norm_nonneg _)
  have h_upper_step : ∀ n ≥ N₁, lowerNorm R lam (W n) < upperNorm R lam (W n) →
      qPlus * upperNorm R lam (W n) ≤ upperNorm R lam (W (n + 1)) := by
    intro n hn hgt
    have hup_pos : 0 < upperNorm R lam (W n) :=
      lt_of_le_of_lt (lowerNorm_nonneg R lam (W n)) hgt
    have hWn_eq : ‖W n‖ = upperNorm R lam (W n) := by
      rw [norm_eq_max_upperNorm_lowerNorm hR_ne]
      exact max_eq_left hgt.le
    obtain ⟨i₀, hi₀_gt, hi₀_eq⟩ := exists_norm_eq_upperNorm_of_pos hup_pos
    have herr := hstep_err n hn i₀
    have hrev : ‖lam i₀ * W n i₀‖ - ‖W (n + 1) i₀ - lam i₀ * W n i₀‖ ≤ ‖W (n + 1) i₀‖ := by
      have h1 := norm_add_le (W (n + 1) i₀) (lam i₀ * W n i₀ - W (n + 1) i₀)
      rw [add_sub_cancel, norm_sub_rev] at h1
      linarith
    calc qPlus * upperNorm R lam (W n)
        ≤ (‖lam i₀‖ - η) * upperNorm R lam (W n) :=
          mul_le_mul_of_nonneg_right (hlam_plus i₀ hi₀_gt) hup_pos.le
      _ = ‖lam i₀ * W n i₀‖ - η * ‖W n‖ := by rw [norm_mul, hi₀_eq, hWn_eq]; ring
      _ ≤ ‖W (n + 1) i₀‖ := by linarith
      _ ≤ upperNorm R lam (W (n + 1)) := norm_le_upperNorm_of_lt (W (n + 1)) hi₀_gt
  by_cases hdom : ∀ n ≥ N₁, upperNorm R lam (W n) ≤ lowerNorm R lam (W n)
  · have hWn_eq_low : ∀ n ≥ N₁, ‖W n‖ = lowerNorm R lam (W n) := by
      intro n hn
      rw [norm_eq_max_upperNorm_lowerNorm hR_ne]
      exact max_eq_right (hdom n hn)
    have hlow_decay : ∀ m : ℕ, lowerNorm R lam (W (N₁ + m)) ≤
        qMinus ^ m * lowerNorm R lam (W N₁) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := h_lower_step (N₁ + m) (Nat.le_add_right N₁ m)
        rw [hWn_eq_low (N₁ + m) (Nat.le_add_right N₁ m)] at hstep
        calc lowerNorm R lam (W (N₁ + (m + 1)))
            ≤ qMinus * lowerNorm R lam (W (N₁ + m)) := hstep
          _ ≤ qMinus * (qMinus ^ m * lowerNorm R lam (W N₁)) :=
            mul_le_mul_of_nonneg_left ih hqMinus_pos.le
          _ = qMinus ^ (m + 1) * lowerNorm R lam (W N₁) := by rw [pow_succ', mul_assoc]
    have hV_decay : ∀ n ≥ N₁,
        ‖V n‖ ≤ (C_lo * lowerNorm R lam (W N₁)) * qMinus ^ (n - N₁) := by
      intro n hn
      have h1 := hlow_decay (n - N₁)
      rw [Nat.add_sub_of_le hn] at h1
      calc ‖V n‖ ≤ C_lo * ‖W n‖ := hV_le_W (V n)
        _ = C_lo * lowerNorm R lam (W n) := by rw [hWn_eq_low n hn]
        _ ≤ C_lo * (qMinus ^ (n - N₁) * lowerNorm R lam (W N₁)) :=
          mul_le_mul_of_nonneg_left h1 hC_lo_pos.le
        _ = (C_lo * lowerNorm R lam (W N₁)) * qMinus ^ (n - N₁) := by ring
    refine Or.inl ⟨⟨(qMinus + R) / 2, by linarith, ?_⟩, ?_⟩
    · exact eventually_rpow_one_div_le_of_le_mul_pow (fun _ ↦ norm_nonneg _)
        (mul_nonneg hC_lo_pos.le (lowerNorm_nonneg R lam (W N₁)))
        hqMinus_pos (by linarith) hV_decay
    · intro hall_gt
      filter_upwards [eventually_ge_atTop N₁] with n hn
      have hlow0 : lowerNorm R lam (W n) = 0 := by
        refine le_antisymm ?_ (lowerNorm_nonneg R lam (W n))
        refine lowerNorm_le_of_forall le_rfl fun i hi ↦ ?_
        exact absurd (hall_gt i) (not_lt.mpr hi.le)
      have hV0 : ‖V n‖ ≤ 0 := by
        calc ‖V n‖ ≤ C_lo * ‖W n‖ := hV_le_W (V n)
          _ = C_lo * lowerNorm R lam (W n) := by rw [hWn_eq_low n hn]
          _ = 0 := by rw [hlow0, mul_zero]
      exact norm_le_zero_iff.mp hV0
  · push Not at hdom
    obtain ⟨N₀, hN₀_ge, hN₀_gt⟩ := hdom
    have hprop : ∀ m : ℕ,
        lowerNorm R lam (W (N₀ + m)) < upperNorm R lam (W (N₀ + m)) ∧
          qPlus ^ m * upperNorm R lam (W N₀) ≤ upperNorm R lam (W (N₀ + m)) := by
      intro m
      induction m with
      | zero => simpa using hN₀_gt
      | succ m ih =>
        obtain ⟨ih_gt, ih_pow⟩ := ih
        have hn_ge : N₁ ≤ N₀ + m := hN₀_ge.trans (Nat.le_add_right N₀ m)
        have hup_pos : 0 < upperNorm R lam (W (N₀ + m)) :=
          lt_of_le_of_lt (lowerNorm_nonneg _ _ _) ih_gt
        have hWn_eq : ‖W (N₀ + m)‖ = upperNorm R lam (W (N₀ + m)) := by
          rw [norm_eq_max_upperNorm_lowerNorm hR_ne]
          exact max_eq_left ih_gt.le
        have hlow_next : lowerNorm R lam (W (N₀ + (m + 1))) ≤
            qMinus * upperNorm R lam (W (N₀ + m)) := by
          simpa [Nat.add_assoc, hWn_eq] using h_lower_step (N₀ + m) hn_ge
        have hup_next : qPlus * upperNorm R lam (W (N₀ + m)) ≤
            upperNorm R lam (W (N₀ + (m + 1))) := by
          simpa [Nat.add_assoc] using h_upper_step (N₀ + m) hn_ge ih_gt
        have hlt_next : lowerNorm R lam (W (N₀ + (m + 1))) <
            upperNorm R lam (W (N₀ + (m + 1))) := by
          calc lowerNorm R lam (W (N₀ + (m + 1)))
              ≤ qMinus * upperNorm R lam (W (N₀ + m)) := hlow_next
            _ < qPlus * upperNorm R lam (W (N₀ + m)) :=
              mul_lt_mul_of_pos_right hqMinus_lt_qPlus hup_pos
            _ ≤ upperNorm R lam (W (N₀ + (m + 1))) := hup_next
        refine ⟨hlt_next, ?_⟩
        calc qPlus ^ (m + 1) * upperNorm R lam (W N₀)
            = qPlus * (qPlus ^ m * upperNorm R lam (W N₀)) := by rw [pow_succ', mul_assoc]
          _ ≤ qPlus * upperNorm R lam (W (N₀ + m)) :=
              mul_le_mul_of_nonneg_left ih_pow (hqMinus_pos.trans hqMinus_lt_qPlus).le
          _ ≤ upperNorm R lam (W (N₀ + (m + 1))) := hup_next
    have hupN₀_pos : 0 < upperNorm R lam (W N₀) :=
      lt_of_le_of_lt (lowerNorm_nonneg _ _ _) hN₀_gt
    let c₀ : ℝ := C_hi⁻¹ * upperNorm R lam (W N₀)
    have hc₀_pos : 0 < c₀ := mul_pos (inv_pos.mpr hC_hi_pos) hupN₀_pos
    have hV_grow : ∀ m : ℕ, c₀ * qPlus ^ m ≤ ‖V (N₀ + m)‖ := by
      intro m
      have h1 : qPlus ^ m * upperNorm R lam (W N₀) ≤ ‖W (N₀ + m)‖ :=
        (hprop m).2.trans (upperNorm_le_norm R lam (W (N₀ + m)))
      calc c₀ * qPlus ^ m
          = C_hi⁻¹ * (qPlus ^ m * upperNorm R lam (W N₀)) := by dsimp [c₀]; ring
        _ ≤ C_hi⁻¹ * ‖W (N₀ + m)‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC_hi_pos.le)
        _ ≤ C_hi⁻¹ * (C_hi * ‖V (N₀ + m)‖) :=
          mul_le_mul_of_nonneg_left (hW_le_V (V (N₀ + m))) (inv_nonneg.mpr hC_hi_pos.le)
        _ = ‖V (N₀ + m)‖ := by rw [← mul_assoc, inv_mul_cancel₀ hC_hi_pos.ne', one_mul]
    exact Or.inr ⟨(R + qPlus) / 2, by linarith,
      eventually_ge_rpow_one_div_of_mul_pow_le hc₀_pos
        (hqMinus_pos.trans hqMinus_lt_qPlus) (by linarith) hV_grow⟩

end Helpers

/-- **Pituk's Perron asymptotic rate theorem** (M. Pituk, *J. Difference Equ. Appl.* 8 (2002),
201–216, Theorem 2.1): for a perturbed linear difference equation
`V (n + 1) = (A + B n) *ᵥ V n` on `ι → ℂ` with `‖B n‖ → 0` as `n → ∞`, either `V n = 0` for all
sufficiently large `n`, or there exists an eigenvalue `lam : ℂ` of `Matrix.mulVecLin A` such that
`‖V n‖ ^ ((1 : ℝ) / (n : ℝ)) → ‖lam‖` as `n → ∞`. -/
theorem perron_asymptotic_rate_of_tendsto_zero
    {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (B : ℕ → Matrix ι ι ℂ) (V : ℕ → ι → ℂ)
    (hB : Tendsto (fun n ↦ ‖B n‖) atTop (𝓝 0))
    (hV : ∀ n : ℕ, V (n + 1) = (A + B n) *ᵥ V n) :
    (∀ᶠ n in atTop, V n = 0) ∨
      ∃ lam : ℂ, Module.End.HasEigenvalue (Matrix.mulVecLin A) lam ∧
        Tendsto (fun n : ℕ ↦ ‖V n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 ‖lam‖) := by
  by_cases hemp : IsEmpty ι
  · left
    exact Filter.Eventually.of_forall fun n ↦ Subsingleton.elim _ _
  · have hne : Nonempty ι := not_isEmpty_iff.mp hemp
    let k := Fintype.card ι
    have hk_pos : 0 < k := Fintype.card_pos
    obtain ⟨b₀, hb₀⟩ :=
      exists_basis_toMatrix_isUpperTriangular (Matrix.mulVecLin A) (Module.finrank_pi ℂ)
    let T := LinearMap.toMatrix b₀ b₀ (Matrix.mulVecLin A)
    have hcp : (Matrix.mulVecLin A).charpoly = T.charpoly :=
      (LinearMap.charpoly_toMatrix (b := b₀) (Matrix.mulVecLin A)).symm
    have heigT : ∀ i : Fin k, Module.End.HasEigenvalue (Matrix.mulVecLin A) (T i i) := by
      intro i
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hcp,
        Matrix.charpoly_of_isUpperTriangular T hb₀, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    let a : ℕ → ℝ := fun n ↦ ‖V n‖ ^ ((1 : ℝ) / (n : ℝ))
    have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ Real.rpow_nonneg (norm_nonneg _) _
    have ha_bdd_above : ∃ Bmax : ℝ, ∀ n : ℕ, a n ≤ Bmax := by
      obtain ⟨MB, hMB⟩ := hB.bddAbove_range
      let M0 : ℝ := 1 + ‖A‖ + max 0 MB
      have hM0_pos : 0 < M0 := by positivity
      have hstep : ∀ n : ℕ, ‖V (n + 1)‖ ≤ ((k : ℝ) * M0) * ‖V n‖ := by
        intro n
        rw [hV n, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        simp only [Matrix.mulVec, dotProduct, Matrix.add_apply]
        calc ‖∑ j : ι, (A i j + B n i j) * V n j‖
            ≤ ∑ j : ι, ‖(A i j + B n i j) * V n j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : ι, M0 * ‖V n‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            have hentry : ‖A i j + B n i j‖ ≤ M0 := by
              have hBn : ‖B n‖ ≤ max 0 MB := (hMB ⟨n, rfl⟩).trans (le_max_right 0 MB)
              calc ‖A i j + B n i j‖ ≤ ‖A i j‖ + ‖B n i j‖ := norm_add_le _ _
                _ ≤ ‖A‖ + ‖B n‖ :=
                  add_le_add (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm (B n))
                _ ≤ M0 := by dsimp [M0]; linarith
            exact mul_le_mul hentry (norm_le_pi_norm (V n) j) (norm_nonneg _) hM0_pos.le
          _ = ((k : ℝ) * M0) * ‖V n‖ := by simp [k]; ring
      let K : ℝ := 1 + (k : ℝ) * M0 + ‖V 0‖
      have hK_ge_one : 1 ≤ K := by
        have hkM0 : 0 ≤ (k : ℝ) * M0 := mul_nonneg (Nat.cast_nonneg k) hM0_pos.le
        have hv0 : 0 ≤ ‖V 0‖ := norm_nonneg _
        dsimp [K]
        linarith
      have hV_pow : ∀ n : ℕ, ‖V n‖ ≤ K ^ (n + 1) := by
        intro n
        induction n with
        | zero =>
          have hkM0 : 0 ≤ (k : ℝ) * M0 := mul_nonneg (Nat.cast_nonneg k) hM0_pos.le
          simp only [zero_add, pow_one, K]
          linarith
        | succ n ih =>
          calc ‖V (n + 1)‖ ≤ ((k : ℝ) * M0) * ‖V n‖ := hstep n
            _ ≤ K * K ^ (n + 1) := by
              refine mul_le_mul ?_ ih (norm_nonneg _) (zero_le_one.trans hK_ge_one)
              dsimp [K]
              linarith [norm_nonneg (V 0)]
            _ = K ^ (n + 2) := (pow_succ' K (n + 1)).symm
      refine ⟨max (a 0) (K ^ 2), fun n ↦ ?_⟩
      rcases n with _ | m
      · exact le_max_left _ _
      · have hn1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
        have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn1
        have hpow_le : K ^ (m + 2) ≤ (K ^ 2) ^ (m + 1) := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hK_ge_one (by omega)
        have har : a (m + 1) ≤ K ^ 2 := by
          dsimp [a]
          have h1 : ‖V (m + 1)‖ ≤ (K ^ 2) ^ (m + 1) := (hV_pow (m + 1)).trans hpow_le
          calc ‖V (m + 1)‖ ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
              ≤ ((K ^ 2) ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
                Real.rpow_le_rpow (norm_nonneg _) h1 (by positivity)
            _ = K ^ 2 := by
              rw [← Real.rpow_natCast (K ^ 2) (m + 1), ← Real.rpow_mul (by positivity),
                mul_one_div_cancel hn_pos.ne', Real.rpow_one]
        exact har.trans (le_max_right _ _)
    obtain ⟨Bmax, hBmax⟩ := ha_bdd_above
    have hbdd_le : IsBoundedUnder (· ≤ ·) atTop a :=
      ⟨Bmax, eventually_atTop.mpr ⟨0, fun n _ ↦ hBmax n⟩⟩
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop a :=
      ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ ha_nn n⟩⟩
    let Linf : ℝ := liminf a atTop
    let Lsup : ℝ := limsup a atTop
    have hLinf_nn : 0 ≤ Linf :=
      le_liminf_of_le (hf := hbdd_le.isCoboundedUnder_ge)
        (eventually_atTop.mpr ⟨0, fun n _ ↦ ha_nn n⟩)
    have hLinf_le_Lsup : Linf ≤ Lsup := liminf_le_limsup hbdd_le hbdd_ge
    have hLsup_le_Linf : Lsup ≤ Linf := by
      by_contra hnot
      push Not at hnot
      let Λ : Set ℝ := Set.range fun i : Fin k ↦ ‖T i i‖
      have hdiff_ne : (Set.Ioo Linf Lsup \ Λ).Nonempty :=
        ((Set.Ioo_infinite hnot).sdiff (Set.finite_range _)).nonempty
      obtain ⟨R, ⟨hR_gt, hR_lt⟩, hR_not_mem⟩ := hdiff_ne
      have hR_pos : 0 < R := lt_of_le_of_lt hLinf_nn hR_gt
      have hR_ne : ∀ i : Fin k, ‖T i i‖ ≠ R := fun i hi ↦ hR_not_mem ⟨i, hi⟩
      rcases pituk_threshold_dichotomy A B V hB hV hR_pos b₀ hb₀ hR_ne with
        ⟨⟨r₁, hr₁, hev₁⟩, _⟩ | ⟨r₂, hr₂, hev₂⟩
      · have hsup_le : Lsup ≤ r₁ := limsup_le_of_le (hf := hbdd_ge.isCoboundedUnder_le) hev₁
        linarith
      · have hinf_ge : r₂ ≤ Linf := le_liminf_of_le (hf := hbdd_le.isCoboundedUnder_ge) hev₂
        linarith
    have ha_tendsto : Tendsto a atTop (𝓝 Lsup) :=
      tendsto_of_le_liminf_of_limsup_le (le_antisymm hLinf_le_Lsup hLsup_le_Linf).ge le_rfl
        hbdd_le hbdd_ge
    by_cases hspec : ∃ i : Fin k, ‖T i i‖ = Lsup
    · obtain ⟨i, hi⟩ := hspec
      right
      exact ⟨T i i, heigT i, hi ▸ ha_tendsto⟩
    · push Not at hspec
      have hLsup_zero : Lsup = 0 := by
        refine le_antisymm ?_ (hLinf_nn.trans hLinf_le_Lsup)
        by_contra hpos
        push Not at hpos
        rcases pituk_threshold_dichotomy A B V hB hV hpos b₀ hb₀ hspec with
          ⟨⟨r₁, hr₁, hev₁⟩, _⟩ | ⟨r₂, hr₂, hev₂⟩
        · have hle : Lsup ≤ r₁ := le_of_tendsto ha_tendsto hev₁
          linarith
        · have hge : r₂ ≤ Lsup := ge_of_tendsto ha_tendsto hev₂
          linarith
      have hT_pos : ∀ i : Fin k, 0 < ‖T i i‖ := fun i ↦
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hLsup_zero ▸ hspec i))
      let norms : Finset ℝ := Finset.univ.image fun i : Fin k ↦ ‖T i i‖
      let m₀ : ℝ := norms.min' (Finset.univ_nonempty.image _)
      have hm₀_pos : 0 < m₀ := by
        rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact hT_pos i
      let R₀ : ℝ := m₀ / 2
      have hR₀_pos : 0 < R₀ := half_pos hm₀_pos
      have hR₀_lt : ∀ i : Fin k, R₀ < ‖T i i‖ := by
        intro i
        have hle : m₀ ≤ ‖T i i‖ :=
          Finset.min'_le norms _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        dsimp [R₀]
        linarith
      have hR₀_ne : ∀ i : Fin k, ‖T i i‖ ≠ R₀ := fun i ↦ (hR₀_lt i).ne'
      rcases pituk_threshold_dichotomy A B V hB hV hR₀_pos b₀ hb₀ hR₀_ne with
        ⟨_, hvan⟩ | ⟨r₂, hr₂, hev₂⟩
      · left
        exact hvan hR₀_lt
      · exfalso
        have hge : r₂ ≤ Lsup := ge_of_tendsto ha_tendsto hev₂
        linarith

/-- Real-matrix specialization of `Dynamics.perron_asymptotic_rate_of_tendsto_zero`: for a real
perturbed linear difference equation `V (n + 1) = (A + B n) *ᵥ V n` with `‖B n‖ → 0`, either
`V n = 0` for all sufficiently large `n`, or there exists a complex eigenvalue `lam` of the
complexified matrix `A.map Complex.ofReal` such that `‖V n‖ ^ ((1 : ℝ) / (n : ℝ)) → ‖lam‖`. -/
theorem perron_asymptotic_rate_real_of_tendsto_zero
    {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (B : ℕ → Matrix ι ι ℝ) (V : ℕ → ι → ℝ)
    (hB : Tendsto (fun n ↦ ‖B n‖) atTop (𝓝 0))
    (hV : ∀ n : ℕ, V (n + 1) = (A + B n) *ᵥ V n) :
    (∀ᶠ n in atTop, V n = 0) ∨
      ∃ lam : ℂ, Module.End.HasEigenvalue (Matrix.mulVecLin (A.map Complex.ofReal)) lam ∧
        Tendsto (fun n : ℕ ↦ ‖V n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 ‖lam‖) := by
  let Aℂ : Matrix ι ι ℂ := A.map Complex.ofReal
  let Bℂ : ℕ → Matrix ι ι ℂ := fun n ↦ (B n).map Complex.ofReal
  let Vℂ : ℕ → ι → ℂ := fun n i ↦ Complex.ofReal (V n i)
  have hBℂ : Tendsto (fun n ↦ ‖Bℂ n‖) atTop (𝓝 0) := by
    have hnorm : ∀ n, ‖Bℂ n‖ = ‖B n‖ := fun n ↦
      Matrix.norm_map_eq (B n) Complex.ofReal Complex.norm_real
    simp only [hnorm]
    exact hB
  have hVℂ : ∀ n : ℕ, Vℂ (n + 1) = (Aℂ + Bℂ n) *ᵥ Vℂ n := by
    intro n
    ext i
    simp only [Vℂ, hV n, Matrix.mulVec, dotProduct, Matrix.add_apply, Aℂ, Bℂ, Matrix.map_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add]
  have hV_norm : ∀ n : ℕ, ‖Vℂ n‖ = ‖V n‖ := by
    intro n
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      dsimp [Vℂ]
      rw [Complex.norm_real]
      exact norm_le_pi_norm (V n) i
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      have h1 := norm_le_pi_norm (Vℂ n) i
      dsimp [Vℂ] at h1
      rwa [Complex.norm_real] at h1
  rcases perron_asymptotic_rate_of_tendsto_zero Aℂ Bℂ Vℂ hBℂ hVℂ with hvan | ⟨lam, heig, hlim⟩
  · left
    filter_upwards [hvan] with n hn
    ext i
    exact Complex.ofReal_injective (congrFun hn i)
  · right
    refine ⟨lam, heig, ?_⟩
    simpa only [hV_norm] using hlim

/-- Disjunction corollary matching Pituk's statement (M. Pituk, *J. Difference Equ. Appl.* 8
(2002), 201–216, Theorem 2.1): either `V n = 0` eventually, or `‖V n‖ ^ (1 / n) → ‖lam‖`, or
`‖V (n + 1)‖ / ‖V n‖ → ‖lam‖` for an eigenvalue `lam` of `Matrix.mulVecLin A`. -/
theorem perron_asymptotic_rate_or_ratio_of_tendsto_zero
    {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (B : ℕ → Matrix ι ι ℂ) (V : ℕ → ι → ℂ)
    (hB : Tendsto (fun n ↦ ‖B n‖) atTop (𝓝 0))
    (hV : ∀ n : ℕ, V (n + 1) = (A + B n) *ᵥ V n) :
    (∀ᶠ n in atTop, V n = 0) ∨
      (∃ lam : ℂ, Module.End.HasEigenvalue (Matrix.mulVecLin A) lam ∧
        Tendsto (fun n : ℕ ↦ ‖V n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 ‖lam‖)) ∨
      (∃ lam : ℂ, Module.End.HasEigenvalue (Matrix.mulVecLin A) lam ∧
        Tendsto (fun n : ℕ ↦ ‖V (n + 1)‖ / ‖V n‖) atTop (𝓝 ‖lam‖)) :=
  (perron_asymptotic_rate_of_tendsto_zero A B V hB hV).imp_right Or.inl

/-- Concrete non-vacuity witness on `Fin 2 → ℂ`: for `A = Matrix.diagonal ![(2 : ℂ), (1 / 2 : ℂ)]`,
`B n = Matrix.diagonal ![(1 / ((n : ℂ) + 1)), 0]`, and `V` starting at `V 0 = ![1, 1]` with
`V (n + 1) = (A + B n) *ᵥ V n`, we have `‖B n‖ → 0` and
`Tendsto (fun n : ℕ ↦ ‖V n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 2)`. -/
theorem perron_asymptotic_rate_diag_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), (1 / 2 : ℂ)]
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun n ↦ Matrix.diagonal ![(1 / ((n : ℂ) + 1)), 0]
    let V : ℕ → Fin 2 → ℂ := Nat.rec ![1, 1] fun n prev ↦ (A + B n) *ᵥ prev
    Tendsto (fun n : ℕ ↦ ‖B n‖) atTop (𝓝 0) ∧
      (∀ n : ℕ, V (n + 1) = (A + B n) *ᵥ V n) ∧
      Tendsto (fun n : ℕ ↦ ‖V n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 2) := by
  intro A B V
  have hcast : ∀ n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) = (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
    intro n
    push_cast
    rfl
  have hB : Tendsto (fun n ↦ ‖B n‖) atTop (𝓝 0) := by
    have hnorm : ∀ n : ℕ, ‖B n‖ = (1 : ℝ) / ((n : ℝ) + 1) := by
      intro n
      dsimp [B]
      rw [Matrix.norm_diagonal]
      have h0norm : ‖(1 : ℂ) / ((n : ℂ) + 1)‖ = (1 : ℝ) / ((n : ℝ) + 1) := by
        rw [hcast n, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        fin_cases i
        · change ‖(1 : ℂ) / ((n : ℂ) + 1)‖ ≤ (1 : ℝ) / ((n : ℝ) + 1)
          exact h0norm.le
        · change ‖(0 : ℂ)‖ ≤ (1 : ℝ) / ((n : ℝ) + 1)
          rw [norm_zero]
          positivity
      · have h0 := norm_le_pi_norm (![(1 / ((n : ℂ) + 1)), (0 : ℂ)]) 0
        change ‖(1 : ℂ) / ((n : ℂ) + 1)‖ ≤ _ at h0
        rwa [h0norm] at h0
    simp only [hnorm]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hV : ∀ n : ℕ, V (n + 1) = (A + B n) *ᵥ V n := fun _ ↦ rfl
  have hV0_ge : ∀ n : ℕ, (2 : ℝ) ^ n ≤ ‖V n 0‖ := by
    intro n
    induction n with
    | zero => simp [V]
    | succ n ih =>
      have hstep : V (n + 1) 0 = ((2 : ℂ) + 1 / ((n : ℂ) + 1)) * V n 0 := by
        simp [V, A, B, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      have hcoeff : (2 : ℝ) ≤ ‖(2 : ℂ) + 1 / ((n : ℂ) + 1)‖ := by
        have hre : ((2 : ℂ) + 1 / ((n : ℂ) + 1)).re = 2 + (1 : ℝ) / ((n : ℝ) + 1) := by
          rw [hcast n]
          norm_cast
        have hpos : (0 : ℝ) < 2 + (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        calc (2 : ℝ) ≤ 2 + (1 : ℝ) / ((n : ℝ) + 1) := by linarith
          _ ≤ |((2 : ℂ) + 1 / ((n : ℂ) + 1)).re| := by rw [hre, abs_of_pos hpos]
          _ ≤ ‖(2 : ℂ) + 1 / ((n : ℂ) + 1)‖ := Complex.abs_re_le_norm _
      rw [hstep, norm_mul, pow_succ']
      exact mul_le_mul hcoeff ih (pow_nonneg (by norm_num) n) (by norm_num)
  have hV_ne : ∀ n : ℕ, V n ≠ 0 := by
    intro n h0
    have hge := hV0_ge n
    rw [h0, Pi.zero_apply, norm_zero] at hge
    linarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
  have hnot_van : ¬ ∀ᶠ n in atTop, V n = 0 := by
    intro hvan
    obtain ⟨N, hN⟩ := eventually_atTop.mp hvan
    exact hV_ne N (hN N le_rfl)
  refine ⟨hB, hV, ?_⟩
  rcases perron_asymptotic_rate_of_tendsto_zero A B V hB hV with hvan | ⟨lam, heig, hlim⟩
  · exact absurd hvan hnot_van
  · have hA_eq : Matrix.mulVecLin A = (Matrix.diagonal ![(2 : ℂ), (1 / 2 : ℂ)]).mulVecLin :=
      rfl
    rw [hA_eq, hasEigenvalue_mulVecLin_diagonal_iff] at heig
    rcases heig with ⟨i, rfl⟩
    fin_cases i
    · simpa using hlim
    · exfalso
      change Tendsto (fun n : ℕ ↦ ‖V n‖ ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 ‖(1 / 2 : ℂ)‖) at hlim
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf] at hlim
      have hge2 : ∀ᶠ n in atTop, (2 : ℝ) ≤ ‖V n‖ ^ ((1 : ℝ) / (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hVn_ge : (2 : ℝ) ^ n ≤ ‖V n‖ :=
          (hV0_ge n).trans (norm_le_pi_norm (V n) 0)
        calc (2 : ℝ) = ((2 : ℝ) ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
              rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
                mul_one_div_cancel hn_pos.ne', Real.rpow_one]
          _ ≤ ‖V n‖ ^ ((1 : ℝ) / (n : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hVn_ge (by positivity)
      have hle : (2 : ℝ) ≤ (1 / 2 : ℝ) := ge_of_tendsto hlim hge2
      linarith

end Dynamics
