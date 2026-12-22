module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.NonlinearProgramming.ParametricQuadratic.Basic
public import TauCeti.Topology.PL.Map

import TauCeti.Geometry.Convex.Cone.Relations

/-!
# Multiparametric Quadratic Programming: Critical Regions and Piecewise-Affine Solutions

Explicit critical-region theory for strictly convex finite-dimensional multiparametric quadratic
programs (mpQP) indexed by decision coordinates `ιz`, parameter coordinates `ιx`, and inequality
constraints `ιq`, without imposing linear independence constraint qualification (LICQ) or
primal/dual nondegeneracy:
$$\min_{z \in \mathbb{R}^{\iota_z}} \; \tfrac{1}{2} z^\top P z + (F x + c)^\top z
  + \tfrac{1}{2} x^\top Y x \qquad \text{subject to} \qquad G z \le W + S x.$$

1. **Conic Carathéodory reduction**:
   `PaperLib.Optimization.exists_linearIndependent_sub_nonneg_sum_eq`
   reduces any finite nonnegative linear combination `∑ i, lam i • v i = w` in a real vector space
   to a nonnegative combination supported on a linearly independent subset `A ⊆ {i | 0 < lam i}`.
2. **Active-set Schur complement, affine maps, and critical regions**: row/vector restriction
   (`PaperLib.Optimization.activeRows`, `PaperLib.Optimization.activeVec`), linear independence
   predicate (`PaperLib.Optimization.IsLinearIndepActiveSet`), positive definite Schur matrix
   (`PaperLib.Optimization.activeSchur`, `posDef_activeSchur`), explicit affine multiplier and
   primal maps (`PaperLib.Optimization.activeMultiplier`, `PaperLib.Optimization.activePrimal`,
   bundled as `PaperLib.Optimization.activeMultiplierAffineMap` and
   `PaperLib.Optimization.activePrimalAffineMap`), and polyhedral critical regions
   (`PaperLib.Optimization.criticalRegion`, `isConvexPolyhedron_criticalRegion`) with explicit
   half-space matrix presentation (`PaperLib.Optimization.criticalRegionMatrix`,
   `PaperLib.Optimization.criticalRegionRhs`, `criticalRegion_eq_halfspacePolyhedron`).
3. **Bemporad–Morari–Dua–Pistikopoulos (2002) / Bemporad (2015) explicit mpQP theorem**: KKT
   optimality on every linearly independent critical region
   (`activePrimal_eq_of_mem_criticalRegion`, `mpqpOptSol_eq_activePrimal_of_mem_criticalRegion`),
   unconditional finite polyhedral cover without LICQ
   (`exists_mem_criticalRegion_of_mem_mpqpFeasibleParams`,
   `mpqpFeasibleParams_eq_iUnion_criticalRegion`), continuity and piecewise affinity of `mpqpOptSol`
   (`isPiecewiseAffineOn_mpqpOptSol`, `continuousOn_mpqpOptSol`), and continuity and piecewise
   quadraticity of `mpqpVal` (`isPiecewiseQuadraticOn_mpqpVal`, `continuousOn_mpqpVal`).
4. **Concrete benchmark checks**: internal witnesses for 1D box-constrained projection
   $\min_{0 \le z \le 1} \tfrac{1}{2} z^2 - x z$ (explicit optimizer and all three critical regions
   `∅`, `{0}`, `{1}`) and a degenerate duplicated-constraint non-LICQ example
   $\min_{z \le 0,\, z \le 0} \tfrac{1}{2} z^2 - x z$ confirming piecewise affinity without LICQ.

## Main declarations

- `PaperLib.Optimization.exists_linearIndependent_sub_nonneg_sum_eq`: conic Carathéodory support
  reduction.
- `PaperLib.Optimization.activeRows`, `activeRows_def`, `activeRows_apply`,
  `PaperLib.Optimization.activeVec`, `activeVec_def`, `activeVec_apply`,
  `PaperLib.Optimization.IsLinearIndepActiveSet`, `isLinearIndepActiveSet_def`,
  `isLinearIndepActiveSet_iff`, `PaperLib.Optimization.activeSchur`, `activeSchur_def`,
  `activeSchur_apply`, `PaperLib.Optimization.posDef_activeSchur`.
- `PaperLib.Optimization.activeMultiplier`, `activeMultiplier_def`,
  `PaperLib.Optimization.activePrimal`, `activePrimal_def`,
  `PaperLib.Optimization.activeMultiplierMatrix`, `activeMultiplierMatrix_def`,
  `PaperLib.Optimization.activeMultiplierOffset`, `activeMultiplierOffset_def`,
  `PaperLib.Optimization.activePrimalMatrix`, `activePrimalMatrix_def`,
  `PaperLib.Optimization.activePrimalOffset`, `activePrimalOffset_def`,
  `PaperLib.Optimization.activeMultiplierAffineMap`, `activeMultiplierAffineMap_apply`,
  `PaperLib.Optimization.activePrimalAffineMap`, `activePrimalAffineMap_apply`.
- `PaperLib.Optimization.criticalRegion`, `criticalRegion_def`, `mem_criticalRegion_iff`,
  `PaperLib.Optimization.criticalRegionMatrix`, `criticalRegionMatrix_def`,
  `criticalRegionMatrix_apply_inl`, `criticalRegionMatrix_apply_inr`,
  `PaperLib.Optimization.criticalRegionRhs`, `criticalRegionRhs_def`,
  `criticalRegionRhs_apply_inl`, `criticalRegionRhs_apply_inr`,
  `PaperLib.Optimization.criticalRegion_eq_halfspacePolyhedron`,
  `PaperLib.Optimization.isConvexPolyhedron_criticalRegion`.
- `PaperLib.Optimization.activePrimal_eq_of_mem_criticalRegion`,
  `PaperLib.Optimization.mpqpOptSol_eq_activePrimal_of_mem_criticalRegion`,
  `PaperLib.Optimization.criticalRegion_subset_mpqpFeasibleParams`,
  `PaperLib.Optimization.exists_mem_criticalRegion_of_mem_mpqpFeasibleParams`,
  `PaperLib.Optimization.mpqpFeasibleParams_eq_iUnion_criticalRegion`,
  `PaperLib.Optimization.isPiecewiseAffineOn_mpqpOptSol`,
  `PaperLib.Optimization.continuousOn_mpqpOptSol`,
  `PaperLib.Optimization.isPiecewiseQuadraticOn_mpqpVal`,
  `PaperLib.Optimization.continuousOn_mpqpVal`.

## References

- A. Bemporad, M. Morari, V. Dua, E. N. Pistikopoulos, *The explicit linear quadratic regulator for
  constrained systems*, Automatica **38** (2002), no. 1, 3–20,
  DOI `10.1016/S0005-1098(01)00174-1`.
- P. Tøndel, T. A. Johansen, A. Bemporad, *An algorithm for multi-parametric quadratic programming
  and explicit MPC solutions*, Automatica **39** (2003), no. 3, 489–497,
  DOI `10.1016/S0005-1098(02)00250-9`.
- F. Borrelli, A. Bemporad, M. Morari, *Predictive Control for Linear and Hybrid Systems*,
  Cambridge University Press, 2017, DOI `10.1017/9781139061759`.
* Marsalis Gibson, Yiling You, Alexandre Bayen, *Parallel Network Flow Allocation in Repeated
  Routing Games via LQR Optimal Control*, arXiv:2112.14888 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Matrix Set
open scoped Topology BigOperators

namespace PaperLib.Optimization

open _root_.Optimization

/-! ### Conic Carathéodory Reduction -/

section ConicCaratheodory

/-- **Conic Carathéodory reduction**: any nonnegative linear combination `∑ i, lam i • v i = w` of
a finite family `v : ιq → E` in a real vector space `E` can be rewritten as a nonnegative linear
combination `∑ i ∈ A, μ i • v i = w` supported on a linearly independent subset
`A ⊆ {i | 0 < lam i}`. -/
theorem exists_linearIndependent_sub_nonneg_sum_eq {ιq E : Type*} [Fintype ιq]
    [AddCommGroup E] [Module ℝ E] {v : ιq → E} {lam : ιq → ℝ} {w : E}
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i • v i = w) :
    ∃ (A : Finset ιq) (μ : ιq → ℝ),
      LinearIndependent ℝ (fun i : A ↦ v i.val) ∧
      (∀ i, 0 ≤ μ i) ∧
      (∀ i, i ∉ A → μ i = 0) ∧
      (∀ i ∈ A, 0 < lam i) ∧
      ∑ i ∈ A, μ i • v i = w := by
  classical
  generalize hn : (Finset.univ.filter fun i : ιq ↦ 0 < lam i).card = n
  induction n using Nat.strong_induction_on generalizing lam with
  | ind n ih =>
    let S : Finset ιq := Finset.univ.filter fun i : ιq ↦ 0 < lam i
    have hS_iff : ∀ i, i ∈ S ↔ 0 < lam i := fun i ↦ by simp [S]
    have hlam_zero : ∀ i, i ∉ S → lam i = 0 := fun i hi ↦
      le_antisymm (not_lt.mp fun hlt ↦ hi ((hS_iff i).mpr hlt)) (hlam i)
    by_cases hli : LinearIndependent ℝ (fun i : S ↦ v i.val)
    · refine ⟨S, lam, hli, hlam, hlam_zero, fun i hi ↦ (hS_iff i).mp hi, ?_⟩
      rw [← hsum]
      exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by rw [hlam_zero i hi, zero_smul]
    · rw [Fintype.not_linearIndependent_iff] at hli
      obtain ⟨α, hαsum, i₀, hi₀⟩ := hli
      have hα_pos : ∃ β : S → ℝ, ∑ i : S, β i • v i.val = 0 ∧ ∃ i : S, 0 < β i := by
        rcases lt_or_gt_of_ne hi₀ with hlt | hgt
        · exact ⟨-α, by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hαsum, neg_zero],
            i₀, neg_pos.mpr hlt⟩
        · exact ⟨α, hαsum, i₀, hgt⟩
      obtain ⟨β, hβsum, i₁, hi₁⟩ := hα_pos
      let k : ιq → ℝ := fun i ↦ if hi : i ∈ S then β ⟨i, hi⟩ else 0
      have hk_supp : ∀ i, lam i = 0 → k i = 0 := fun i hli0 ↦ by
        have hiS : i ∉ S := fun hi ↦ hli0.symm.not_lt ((hS_iff i).mp hi)
        simp [k, hiS]
      have hk_sum : ∑ i, k i • v i = 0 := by
        have h1 : ∑ i : ιq, k i • v i = ∑ i ∈ S, k i • v i :=
          (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [k, hi]).symm
        rw [h1, ← Finset.sum_coe_sort S fun i ↦ k i • v i]
        simpa [k] using hβsum
      obtain ⟨t, _ht, hlam', hss⟩ := TauCeti.exists_pos_sub_smul_nonneg_support_ssubset
        (c := lam) (k :=
            k) hlam (Set.toFinite _) hk_supp ⟨i₁.val, by simpa [k, i₁.property] using hi₁⟩
      let lam' : ιq → ℝ := lam - t • k
      have hlam'_sum : ∑ i, lam' i • v i = w := by
        have h1 : ∑ i, lam' i • v i = (∑ i, lam i • v i) - t • ∑ i, k i • v i := by
          simp only [lam', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul,
            Finset.sum_sub_distrib, mul_smul, Finset.smul_sum]
        rw [h1, hsum, hk_sum, smul_zero, sub_zero]
      have hS'_ssub : (Finset.univ.filter fun i : ιq ↦ 0 < lam' i) ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi ↦ ?_, fun heq ↦ hss.2 fun i hi ↦ ?_⟩
        · have hi_pos : 0 < lam' i := (Finset.mem_filter.mp hi).2
          have hi_ne : lam i ≠ 0 := hss.1 hi_pos.ne'
          exact (hS_iff i).mpr ((hlam i).lt_of_ne' hi_ne)
        · have hiS : i ∈ S := (hS_iff i).mpr ((hlam i).lt_of_ne' hi)
          rw [← heq] at hiS
          exact (Finset.mem_filter.mp hiS).2.ne'
      obtain ⟨A, μ, hAli, hμ_nn, hμ_out, hA_pos', hA_sum⟩ :=
        ih _ (hn ▸ Finset.card_lt_card hS'_ssub) hlam' hlam'_sum rfl
      refine ⟨A, μ, hAli, hμ_nn, hμ_out, fun i hiA ↦ ?_, hA_sum⟩
      have hiS' : i ∈ Finset.univ.filter (fun j : ιq ↦ 0 < lam' j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hA_pos' i hiA⟩
      exact (hS_iff i).mp (hS'_ssub.subset hiS')

end ConicCaratheodory

/-! ### Active-Set Submatrices, Schur Complement, Affine Maps, and Critical Regions -/

section CriticalRegionDefs

variable {ιz ιx ιq : Type*}

/-- Submatrix of `G : Matrix ιq ιz ℝ` obtained by restricting to the rows indexed by `A`. -/
def activeRows (G : Matrix ιq ιz ℝ) (A : Finset ιq) : Matrix A ιz ℝ :=
  G.submatrix Subtype.val id

/-- Definitional unfolding of `PaperLib.Optimization.activeRows`. -/
lemma activeRows_def (G : Matrix ιq ιz ℝ) (A : Finset ιq) :
    activeRows G A = G.submatrix Subtype.val id := by rfl

@[simp, grind =]
lemma activeRows_apply (G : Matrix ιq ιz ℝ) (A : Finset ιq) (i : A) (j : ιz) :
    activeRows G A i j = G i.val j := by rfl

/-- Subvector of `v : ιq → ℝ` obtained by restricting to the coordinates indexed by `A : Finset ιq`.
-/
def activeVec (v : ιq → ℝ) (A : Finset ιq) : A → ℝ :=
  fun i ↦ v i.val

/-- Definitional unfolding of `PaperLib.Optimization.activeVec`. -/
lemma activeVec_def (v : ιq → ℝ) (A : Finset ιq) :
    activeVec v A = fun i ↦ v i.val := by rfl

@[simp, grind =]
lemma activeVec_apply (v : ιq → ℝ) (A : Finset ιq) (i : A) :
    activeVec v A i = v i.val := by rfl

/-- Linear independence of the constraint rows of `G` indexed by `A : Finset ιq` in `ιz → ℝ`. -/
def IsLinearIndepActiveSet (G : Matrix ιq ιz ℝ) (A : Finset ιq) : Prop :=
  LinearIndependent ℝ (fun i : A ↦ G i.val)

/-- Definitional unfolding of `PaperLib.Optimization.IsLinearIndepActiveSet`. -/
lemma isLinearIndepActiveSet_def (G : Matrix ιq ιz ℝ) (A : Finset ιq) :
    IsLinearIndepActiveSet G A = LinearIndependent ℝ (fun i : A ↦ G i.val) := by rfl

@[simp, grind =]
lemma isLinearIndepActiveSet_iff {G : Matrix ιq ιz ℝ} {A : Finset ιq} :
    IsLinearIndepActiveSet G A ↔ LinearIndependent ℝ (fun i : A ↦ G i.val) := by exact Iff.rfl

private lemma activeRows_mulVec_apply [Fintype ιz] (G : Matrix ιq ιz ℝ) (A : Finset ιq)
    (z : ιz → ℝ) (i : A) :
    (activeRows G A *ᵥ z) i = (G *ᵥ z) i.val := rfl

private lemma transpose_activeRows_mulVec_eq_sum (G : Matrix ιq ιz ℝ) (A : Finset ιq)
    (u : A → ℝ) :
    (activeRows G A)ᵀ *ᵥ u = ∑ i : A, u i • G i.val := by
  ext j
  simp only [mulVec, dotProduct, transpose_apply, activeRows_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma transpose_mulVec_eq_sum [Fintype ιq] (G : Matrix ιq ιz ℝ) (lam : ιq → ℝ) :
    Gᵀ *ᵥ lam = ∑ i : ιq, lam i • G i := by
  ext j
  simp only [mulVec, dotProduct, transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma vecMul_activeRows_injective_of_isLinearIndepActiveSet {G : Matrix ιq ιz ℝ}
    {A : Finset ιq} (hA : IsLinearIndepActiveSet G A) :
    Function.Injective (activeRows G A).vecMul := by
  intro u v huv
  have hdiff : (activeRows G A)ᵀ *ᵥ (u - v) = 0 := by
    change u ᵥ* activeRows G A = v ᵥ* activeRows G A at huv
    rw [mulVec_transpose, sub_vecMul, huv, sub_self]
  rw [transpose_activeRows_mulVec_eq_sum] at hdiff
  have hzero := (Fintype.linearIndependent_iff.mp hA) (u - v) hdiff
  exact funext fun i ↦ sub_eq_zero.mp (hzero i)

/-- Dual active Schur-complement matrix $H_A = G_A P^{-1} G_A^\top \in \mathbb{R}^{A \times A}$. -/
noncomputable def activeSchur [Fintype ιz] [DecidableEq ιz]
    (P : Matrix ιz ιz ℝ) (G : Matrix ιq ιz ℝ) (A : Finset ιq) : Matrix A A ℝ :=
  activeRows G A * P⁻¹ * (activeRows G A)ᵀ

/-- Definitional unfolding of `PaperLib.Optimization.activeSchur`. -/
lemma activeSchur_def [Fintype ιz] [DecidableEq ιz]
    (P : Matrix ιz ιz ℝ) (G : Matrix ιq ιz ℝ) (A : Finset ιq) :
    activeSchur P G A = activeRows G A * P⁻¹ * (activeRows G A)ᵀ := by rfl

@[simp, grind =]
lemma activeSchur_apply [Fintype ιz] [DecidableEq ιz]
    (P : Matrix ιz ιz ℝ) (G : Matrix ιq ιz ℝ) (A : Finset ιq) (i j : A) :
    activeSchur P G A i j = (activeRows G A * P⁻¹ * (activeRows G A)ᵀ) i j := by rfl

/-- When `P` is positive definite and the active rows `G_A` are linearly independent, the active
Schur matrix `activeSchur P G A = G_A P⁻¹ G_Aᵀ` is positive definite (hence symmetric and
invertible). -/
theorem posDef_activeSchur [Fintype ιz] [DecidableEq ιz] {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    {G : Matrix ιq ιz ℝ} {A : Finset ιq} (hA : IsLinearIndepActiveSet G A) :
    (activeSchur P G A).PosDef := by
  rw [activeSchur_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hP.inv.mul_mul_conjTranspose_same (B := activeRows G A)
      (vecMul_activeRows_injective_of_isLinearIndepActiveSet hA)

section AffineFormulas

variable [Fintype ιz] [DecidableEq ιz] [Fintype ιx] [DecidableEq ιq]

/-- Explicit affine multiplier map
$\lambda_A(x) = -H_A^{-1}\bigl((S_A + G_A P^{-1} F) x + (W_A + G_A P^{-1} c)\bigr)$
on the active subset `A`. -/
noncomputable def activeMultiplier (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq)
    (x : ιx → ℝ) : A → ℝ :=
  -((activeSchur P G A)⁻¹ *ᵥ
    ((activeRows S A + activeRows G A * P⁻¹ * F) *ᵥ x +
      (activeVec W A + activeRows G A *ᵥ (P⁻¹ *ᵥ c))))

/-- Definitional unfolding of `PaperLib.Optimization.activeMultiplier`. -/
lemma activeMultiplier_def (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) (x : ιx → ℝ) :
    activeMultiplier P F c G W S A x =
      -((activeSchur P G A)⁻¹ *ᵥ
        ((activeRows S A + activeRows G A * P⁻¹ * F) *ᵥ x +
          (activeVec W A + activeRows G A *ᵥ (P⁻¹ *ᵥ c)))) := by rfl

/-- Explicit affine primal solution map
$z_A(x) = -P^{-1}\bigl(F x + c + G_A^\top \lambda_A(x)\bigr)$
associated with the active subset `A`. -/
noncomputable def activePrimal (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq)
    (x : ιx → ℝ) : ιz → ℝ :=
  -(P⁻¹ *ᵥ (F *ᵥ x + c + (activeRows G A)ᵀ *ᵥ activeMultiplier P F c G W S A x))

/-- Definitional unfolding of `PaperLib.Optimization.activePrimal`. -/
lemma activePrimal_def (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) (x : ιx → ℝ) :
    activePrimal P F c G W S A x =
      -(P⁻¹ *ᵥ (F *ᵥ x + c + (activeRows G A)ᵀ *ᵥ activeMultiplier P F c G W S A x)) := by rfl

/-- Linear gain matrix $\Lambda_A = -H_A^{-1}(S_A + G_A P^{-1} F)$ of
`PaperLib.Optimization.activeMultiplier`. -/
noncomputable def activeMultiplierMatrix (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ)
    (G : Matrix ιq ιz ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) : Matrix A ιx ℝ :=
  -((activeSchur P G A)⁻¹ * (activeRows S A + activeRows G A * P⁻¹ * F))

omit [Fintype ιx] in
/-- Definitional unfolding of `PaperLib.Optimization.activeMultiplierMatrix`. -/
lemma activeMultiplierMatrix_def (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ)
    (G : Matrix ιq ιz ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) :
    activeMultiplierMatrix P F G S A =
      -((activeSchur P G A)⁻¹ * (activeRows S A + activeRows G A * P⁻¹ * F)) := by rfl

/-- Constant offset vector $\gamma_A = -H_A^{-1}(W_A + G_A P^{-1} c)$ of
`PaperLib.Optimization.activeMultiplier`. -/
noncomputable def activeMultiplierOffset (P : Matrix ιz ιz ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (A : Finset ιq) : A → ℝ :=
  -((activeSchur P G A)⁻¹ *ᵥ (activeVec W A + activeRows G A *ᵥ (P⁻¹ *ᵥ c)))

/-- Definitional unfolding of `PaperLib.Optimization.activeMultiplierOffset`. -/
lemma activeMultiplierOffset_def (P : Matrix ιz ιz ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (A : Finset ιq) :
    activeMultiplierOffset P c G W A =
      -((activeSchur P G A)⁻¹ *ᵥ (activeVec W A + activeRows G A *ᵥ (P⁻¹ *ᵥ c))) := by rfl

/-- Linear gain matrix $K_A = -P^{-1}(F + G_A^\top \Lambda_A)$ of
`PaperLib.Optimization.activePrimal`. -/
noncomputable def activePrimalMatrix (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ)
    (G : Matrix ιq ιz ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) : Matrix ιz ιx ℝ :=
  -(P⁻¹ * (F + (activeRows G A)ᵀ * activeMultiplierMatrix P F G S A))

omit [Fintype ιx] in
/-- Definitional unfolding of `PaperLib.Optimization.activePrimalMatrix`. -/
lemma activePrimalMatrix_def (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ)
    (G : Matrix ιq ιz ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) :
    activePrimalMatrix P F G S A =
      -(P⁻¹ * (F + (activeRows G A)ᵀ * activeMultiplierMatrix P F G S A)) := by rfl

/-- Constant offset vector $k_A = -P^{-1}(c + G_A^\top \gamma_A)$ of
`PaperLib.Optimization.activePrimal`. -/
noncomputable def activePrimalOffset (P : Matrix ιz ιz ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (A : Finset ιq) : ιz → ℝ :=
  -(P⁻¹ *ᵥ (c + (activeRows G A)ᵀ *ᵥ activeMultiplierOffset P c G W A))

/-- Definitional unfolding of `PaperLib.Optimization.activePrimalOffset`. -/
lemma activePrimalOffset_def (P : Matrix ιz ιz ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (A : Finset ιq) :
    activePrimalOffset P c G W A =
      -(P⁻¹ *ᵥ (c + (activeRows G A)ᵀ *ᵥ activeMultiplierOffset P c G W A)) := by rfl

private lemma activeMultiplier_eq_affine (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) (x : ιx → ℝ) :
    activeMultiplier P F c G W S A x =
      activeMultiplierMatrix P F G S A *ᵥ x + activeMultiplierOffset P c G W A := by
  rw [activeMultiplier_def, activeMultiplierMatrix_def, activeMultiplierOffset_def, mulVec_add,
    neg_add, neg_mulVec, mulVec_mulVec]

private lemma activePrimal_eq_affine (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) (x : ιx → ℝ) :
    activePrimal P F c G W S A x =
      activePrimalMatrix P F G S A *ᵥ x + activePrimalOffset P c G W A := by
  rw [activePrimal_def, activeMultiplier_eq_affine, activePrimalMatrix_def, activePrimalOffset_def]
  have harg :
      F *ᵥ x + c + (activeRows G A)ᵀ *ᵥ
          (activeMultiplierMatrix P F G S A *ᵥ x + activeMultiplierOffset P c G W A) =
      (F + (activeRows G A)ᵀ * activeMultiplierMatrix P F G S A) *ᵥ x +
        (c + (activeRows G A)ᵀ *ᵥ activeMultiplierOffset P c G W A) := by
    rw [mulVec_add, mulVec_mulVec, add_mulVec]; abel
  rw [harg, mulVec_add, neg_add, neg_mulVec, mulVec_mulVec]

/-- Bundled continuous affine map realizing `PaperLib.Optimization.activeMultiplier`. -/
noncomputable def activeMultiplierAffineMap (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) :
    (ιx → ℝ) →ᴬ[ℝ] (A → ℝ) :=
  (ContinuousLinearMap.pi fun i ↦
    ∑ j : ιx, activeMultiplierMatrix P F G S A i j •
      ContinuousLinearMap.proj j).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (ιx → ℝ) (activeMultiplierOffset P c G W A)

@[simp, grind =]
lemma activeMultiplierAffineMap_apply (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) (x : ιx → ℝ) :
    activeMultiplierAffineMap P F c G W S A x = activeMultiplier P F c G W S A x := by
  rw [activeMultiplier_eq_affine]
  ext i
  simp [activeMultiplierAffineMap, mulVec, dotProduct]

/-- Bundled continuous affine map realizing `PaperLib.Optimization.activePrimal`. -/
noncomputable def activePrimalAffineMap (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) :
    (ιx → ℝ) →ᴬ[ℝ] (ιz → ℝ) :=
  (ContinuousLinearMap.pi fun i ↦
    ∑ j : ιx, activePrimalMatrix P F G S A i j •
      ContinuousLinearMap.proj j).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (ιx → ℝ) (activePrimalOffset P c G W A)

@[simp, grind =]
lemma activePrimalAffineMap_apply (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) (x : ιx → ℝ) :
    activePrimalAffineMap P F c G W S A x = activePrimal P F c G W S A x := by
  rw [activePrimal_eq_affine]
  ext i
  simp [activePrimalAffineMap, mulVec, dotProduct]

/-- Critical region $\mathcal{R}_A$ associated with active constraint subset `A`: the set of
parameters `x` for which `activePrimal ... A x` is primal feasible and
`activeMultiplier ... A x` is coordinatewise nonnegative. -/
def criticalRegion (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) : Set (ιx → ℝ) :=
  {x | IsMPQPFeasible G W S x (activePrimal P F c G W S A x) ∧
    ∀ i : A, 0 ≤ activeMultiplier P F c G W S A x i}

/-- Definitional unfolding of `PaperLib.Optimization.criticalRegion`. -/
lemma criticalRegion_def (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) :
    criticalRegion P F c G W S A =
      {x | IsMPQPFeasible G W S x (activePrimal P F c G W S A x) ∧
        ∀ i : A, 0 ≤ activeMultiplier P F c G W S A x i} := by rfl

@[grind =]
lemma mem_criticalRegion_iff {P : Matrix ιz ιz ℝ} {F : Matrix ιz ιx ℝ} {c : ιz → ℝ}
    {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ} {A : Finset ιq} {x : ιx → ℝ} :
    x ∈ criticalRegion P F c G W S A ↔
      IsMPQPFeasible G W S x (activePrimal P F c G W S A x) ∧
        ∀ i : A, 0 ≤ activeMultiplier P F c G W S A x i := by exact Iff.rfl

/-- Explicit half-space constraint matrix $\mathcal{H}_A \in \mathbb{R}^{(\iota_q \oplus A) \times
\iota_x}$ defining `PaperLib.Optimization.criticalRegion P F c G W S A` as
`{x | H_A *ᵥ x ≤ K_A}`. -/
noncomputable def criticalRegionMatrix (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ)
    (G : Matrix ιq ιz ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) : Matrix (ιq ⊕ A) ιx ℝ :=
  Matrix.of fun k j ↦
    match k with
    | Sum.inl i => (G * activePrimalMatrix P F G S A - S) i j
    | Sum.inr i => (-(activeMultiplierMatrix P F G S A)) i j

omit [Fintype ιx] in
/-- Definitional unfolding of `PaperLib.Optimization.criticalRegionMatrix`. -/
lemma criticalRegionMatrix_def (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ)
    (G : Matrix ιq ιz ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) :
    criticalRegionMatrix P F G S A =
      Matrix.of fun k j ↦
        match k with
        | Sum.inl i => (G * activePrimalMatrix P F G S A - S) i j
        | Sum.inr i => (-(activeMultiplierMatrix P F G S A)) i j := by rfl

omit [Fintype ιx] in
@[simp, grind =]
lemma criticalRegionMatrix_apply_inl (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ)
    (G : Matrix ιq ιz ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) (i : ιq) (j : ιx) :
    criticalRegionMatrix P F G S A (Sum.inl i) j =
      (G * activePrimalMatrix P F G S A - S) i j := by rfl

omit [Fintype ιx] in
@[simp, grind =]
lemma criticalRegionMatrix_apply_inr (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ)
    (G : Matrix ιq ιz ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) (i : A) (j : ιx) :
    criticalRegionMatrix P F G S A (Sum.inr i) j =
      (-(activeMultiplierMatrix P F G S A)) i j := by rfl

/-- Explicit half-space right-hand-side vector $\mathcal{K}_A \in \mathbb{R}^{\iota_q \oplus A}$
defining `PaperLib.Optimization.criticalRegion P F c G W S A` as `{x | H_A *ᵥ x ≤ K_A}`. -/
noncomputable def criticalRegionRhs (P : Matrix ιz ιz ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (A : Finset ιq) : ιq ⊕ A → ℝ :=
  Sum.elim (W - G *ᵥ activePrimalOffset P c G W A) (activeMultiplierOffset P c G W A)

/-- Definitional unfolding of `PaperLib.Optimization.criticalRegionRhs`. -/
lemma criticalRegionRhs_def (P : Matrix ιz ιz ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (A : Finset ιq) :
    criticalRegionRhs P c G W A =
      Sum.elim (W - G *ᵥ activePrimalOffset P c G W A)
        (activeMultiplierOffset P c G W A) := by rfl

@[simp, grind =]
lemma criticalRegionRhs_apply_inl (P : Matrix ιz ιz ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (A : Finset ιq) (i : ιq) :
    criticalRegionRhs P c G W A (Sum.inl i) =
      (W - G *ᵥ activePrimalOffset P c G W A) i := by rfl

@[simp, grind =]
lemma criticalRegionRhs_apply_inr (P : Matrix ιz ιz ℝ) (c : ιz → ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (A : Finset ιq) (i : A) :
    criticalRegionRhs P c G W A (Sum.inr i) = activeMultiplierOffset P c G W A i := by rfl

/-- Exact matrix half-space presentation
$\mathcal{R}_A = \{x \mid \mathcal{H}_A x \le \mathcal{K}_A\}$ of every critical region. -/
theorem criticalRegion_eq_halfspacePolyhedron (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ)
    (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) :
    criticalRegion P F c G W S A =
      (criticalRegionMatrix P F G S A).halfspacePolyhedron (criticalRegionRhs P c G W A) := by
  ext x
  rw [mem_criticalRegion_iff, isMPQPFeasible_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
    Sum.forall]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_)
  · have hmul : (criticalRegionMatrix P F G S A *ᵥ x) (Sum.inl i) =
        ((G * activePrimalMatrix P F G S A - S) *ᵥ x) i := by
      simp [mulVec, dotProduct]
    rw [hmul, criticalRegionRhs_apply_inl, activePrimal_eq_affine, mulVec_add, mulVec_mulVec,
      sub_mulVec]
    simp only [Pi.add_apply, Pi.sub_apply]
    constructor <;> intro h <;> linarith
  · have hmul : (criticalRegionMatrix P F G S A *ᵥ x) (Sum.inr i) =
        (-(activeMultiplierMatrix P F G S A) *ᵥ x) i := by
      simp [mulVec, dotProduct]
    rw [hmul, criticalRegionRhs_apply_inr, activeMultiplier_eq_affine, neg_mulVec]
    simp only [Pi.add_apply, Pi.neg_apply]
    constructor <;> intro h <;> linarith

/-- Every critical region `PaperLib.Optimization.criticalRegion P F c G W S A` is a convex
polyhedron (`TauCeti.IsConvexPolyhedron`) whenever `ιq` is finite. -/
theorem isConvexPolyhedron_criticalRegion [Finite ιq] (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ)
    (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) :
    TauCeti.IsConvexPolyhedron (criticalRegion P F c G W S A) := by
  rw [criticalRegion_eq_halfspacePolyhedron]
  let H := criticalRegionMatrix P F G S A
  let K := criticalRegionRhs P c G W A
  let g : ιq ⊕ A → ((ιx → ℝ) →ᴬ[ℝ] ℝ) := fun k ↦
    (∑ j : ιx, H k j • ContinuousLinearMap.proj j).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (ιx → ℝ) (K k)
  have hset : H.halfspacePolyhedron K = {x : ιx → ℝ | ∀ k : ιq ⊕ A, g k x ≤ 0} := by
    ext x
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Set.mem_ofPred_eq]
    refine forall_congr' fun k ↦ ?_
    have hgk : g k x = (H *ᵥ x) k - K k := by
      simp [g, mulVec, dotProduct]
    rw [hgk, sub_nonpos]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

end AffineFormulas

end CriticalRegionDefs

/-! ### KKT Optimality, Finite Polyhedral Cover, and Bemporad's Main Theorem -/

section MainTheorem

private lemma isSymm_of_posDef_crit {ιz : Type*} {P : Matrix ιz ιz ℝ} (hP : P.PosDef) :
    P.IsSymm := by
  ext i j
  simpa [Matrix.conjTranspose] using congr_fun (congr_fun hP.isHermitian.eq i) j

section CriticalRegionOpt

variable {ιz ιx ιq : Type*} [Fintype ιz] [DecidableEq ιz] [Fintype ιx] [DecidableEq ιq]

private lemma activeRows_mulVec_activePrimal {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) {G : Matrix ιq ιz ℝ} (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    {A : Finset ιq} (hA : IsLinearIndepActiveSet G A) (x : ιx → ℝ) :
    activeRows G A *ᵥ activePrimal P F c G W S A x =
      activeVec W A + activeRows S A *ᵥ x := by
  have hH : (activeSchur P G A).PosDef := posDef_activeSchur hP hA
  have hHdet : IsUnit (activeSchur P G A).det :=
    (activeSchur P G A).isUnit_iff_isUnit_det.mp hH.isUnit
  have hschur_mul :
      (activeRows G A * P⁻¹) *ᵥ ((activeRows G A)ᵀ *ᵥ activeMultiplier P F c G W S A x) =
      activeSchur P G A *ᵥ activeMultiplier P F c G W S A x := by
    rw [mulVec_mulVec, ← activeSchur_def]
  have hc_term : (activeRows G A * P⁻¹) *ᵥ c = activeRows G A *ᵥ (P⁻¹ *ᵥ c) :=
    (mulVec_mulVec c (activeRows G A) P⁻¹).symm
  rw [activePrimal_def, mulVec_neg, mulVec_mulVec, mulVec_add, mulVec_add, mulVec_mulVec,
    hschur_mul, activeMultiplier_def, mulVec_neg, mulVec_mulVec,
    Matrix.mul_nonsing_inv (activeSchur P G A) hHdet, one_mulVec, add_mulVec, hc_term]
  abel

/-- Every critical region is contained in the feasible parameter set `mpqpFeasibleParams G W S`. -/
theorem criticalRegion_subset_mpqpFeasibleParams (P : Matrix ιz ιz ℝ) (F : Matrix ιz ιx ℝ)
    (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) (A : Finset ιq) :
    criticalRegion P F c G W S A ⊆ mpqpFeasibleParams G W S :=
  fun _ hx ↦ mem_mpqpFeasibleParams_iff.mpr ⟨activePrimal P F c G W S A _, hx.1⟩

/-- For every linearly independent active subset `A` and every parameter `x` in
`criticalRegion P F c G W S A`, `activePrimal P F c G W S A x` is the global mpQP optimizer at `x`
(verified directly from the KKT conditions via `isQPPrimalOpt_of_isQPKKT`). -/
theorem activePrimal_eq_of_mem_criticalRegion [Finite ιq] {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    {F : Matrix ιz ιx ℝ} {c : ιz → ℝ} {Y : Matrix ιx ιx ℝ}
    {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    {A : Finset ιq} (hA : IsLinearIndepActiveSet G A) {x : ιx → ℝ}
    (hx : x ∈ criticalRegion P F c G W S A) :
    IsMPQPOpt P F c Y G W S x (activePrimal P F c G W S A x) := by
  let _ := Fintype.ofFinite ιq
  rw [isMPQPOpt_iff_isQPPrimalOpt]
  let zA := activePrimal P F c G W S A x
  let lamA := activeMultiplier P F c G W S A x
  let lamHat : ιq → ℝ := fun i ↦ if hi : i ∈ A then lamA ⟨i, hi⟩ else 0
  have hG_lam : Gᵀ *ᵥ lamHat = (activeRows G A)ᵀ *ᵥ lamA := by
    rw [transpose_mulVec_eq_sum, transpose_activeRows_mulVec_eq_sum]
    have hsub : ∑ i : ιq, lamHat i • G i = ∑ i ∈ A, lamHat i • G i :=
      (Finset.sum_subset (Finset.subset_univ A) fun i _ hi ↦ by simp [lamHat, hi]).symm
    rw [hsub, ← Finset.sum_coe_sort A fun i ↦ lamHat i • G i]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [lamHat, i.property]
  have hPdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
  have hstat : (F *ᵥ x + c) + P *ᵥ zA + Gᵀ *ᵥ lamHat = 0 := by
    rw [hG_lam]
    change (F *ᵥ x + c) + P *ᵥ (-(P⁻¹ *ᵥ (F *ᵥ x + c + (activeRows G A)ᵀ *ᵥ lamA))) +
      (activeRows G A)ᵀ *ᵥ lamA = 0
    rw [mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv P hPdet, one_mulVec]
    abel
  have hact := activeRows_mulVec_activePrimal hP F c W S hA x
  have hkkt : IsQPKKT P (F *ᵥ x + c) G (W + S *ᵥ x) zA lamHat := by
    refine ⟨(isMPQPFeasible_def G W S x zA).mp hx.1, fun i ↦ ?_, fun i ↦ ?_, hstat⟩
    · dsimp only [lamHat]
      split_ifs with hi
      · exact hx.2 ⟨i, hi⟩
      · exact le_rfl
    · dsimp only [lamHat]
      split_ifs with hi
      · have heq := congr_fun hact ⟨i, hi⟩
        have h1 : (G *ᵥ zA) i = W i + (S *ᵥ x) i := by
          simpa [activeRows_mulVec_apply, activeVec_apply] using heq
        change lamA ⟨i, hi⟩ * ((G *ᵥ zA) i - (W i + (S *ᵥ x) i)) = 0
        rw [h1, sub_self, mul_zero]
      · exact zero_mul _
  exact isQPPrimalOpt_of_isQPKKT hP.posSemidef hkkt

/-- On every linearly independent active critical region `criticalRegion P F c G W S A`, the
canonical optimizer `mpqpOptSol P F c G W S x` equals `activePrimal P F c G W S A x`. -/
theorem mpqpOptSol_eq_activePrimal_of_mem_criticalRegion [Finite ιq]
    {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    {F : Matrix ιz ιx ℝ} {c : ιz → ℝ} {G : Matrix ιq ιz ℝ} {W : ιq → ℝ} {S : Matrix ιq ιx ℝ}
    {A : Finset ιq} (hA : IsLinearIndepActiveSet G A) {x : ιx → ℝ}
    (hx : x ∈ criticalRegion P F c G W S A) :
    mpqpOptSol P F c G W S x = activePrimal P F c G W S A x :=
  mpqpOptSol_eq_of_isMPQPOpt hP (Y := 0) (activePrimal_eq_of_mem_criticalRegion hP hA hx)

/-- **Unconditional critical-region coverage (without LICQ or nondegeneracy)**: every feasible
parameter `x ∈ mpqpFeasibleParams G W S` belongs to `criticalRegion P F c G W S A` for some
linearly independent active subset `A : Finset ιq`. -/
theorem exists_mem_criticalRegion_of_mem_mpqpFeasibleParams [Finite ιq]
    {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ)
    {x : ιx → ℝ} (hx : x ∈ mpqpFeasibleParams G W S) :
    ∃ A : Finset ιq, IsLinearIndepActiveSet G A ∧ x ∈ criticalRegion P F c G W S A := by
  let _ := Fintype.ofFinite ιq
  let z := mpqpOptSol P F c G W S x
  have hzopt : IsQPPrimalOpt P (F *ᵥ x + c) G (W + S *ᵥ x) z :=
    isQPPrimalOpt_mpqpOptSol hP F c G W S hx
  obtain ⟨lam, hkkt⟩ := exists_isQPKKT_of_isQPPrimalOpt (isSymm_of_posDef_crit hP) hzopt
  have hsum : ∑ i : ιq, lam i • G i = Gᵀ *ᵥ lam := (transpose_mulVec_eq_sum G lam).symm
  obtain ⟨A, μ, hAli, hμ_nn, _hμ_out, hA_lam_pos, hμ_sum⟩ :=
    exists_linearIndependent_sub_nonneg_sum_eq hkkt.lam_nonneg hsum
  have hGA_μ : (activeRows G A)ᵀ *ᵥ activeVec μ A = Gᵀ *ᵥ lam := by
    rw [transpose_activeRows_mulVec_eq_sum]
    have hcoe : (∑ i : A, activeVec μ A i • G i.val) = ∑ i ∈ A, μ i • G i :=
      Finset.sum_coe_sort A fun i ↦ μ i • G i
    rw [hcoe, hμ_sum]
  have hPdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
  have hz_eq : z = -(P⁻¹ *ᵥ (F *ᵥ x + c + (activeRows G A)ᵀ *ᵥ activeVec μ A)) := by
    have hstat : P *ᵥ z = -(F *ᵥ x + c + (activeRows G A)ᵀ *ᵥ activeVec μ A) := by
      rw [hGA_μ]
      exact eq_neg_of_add_eq_zero_right (by rw [add_right_comm]; exact hkkt.stationarity)
    have hmul := congrArg (P⁻¹ *ᵥ ·) hstat
    rwa [mulVec_mulVec, Matrix.nonsing_inv_mul P hPdet, one_mulVec, mulVec_neg] at hmul
  have hGA_z : activeRows G A *ᵥ z = activeVec W A + activeRows S A *ᵥ x := by
    ext i
    have hcomp := hkkt.comp_slack i.val
    have hpos : 0 < lam i.val := hA_lam_pos i.val i.property
    have hzero : (G *ᵥ z) i.val - (W + S *ᵥ x) i.val = 0 :=
      (mul_eq_zero.mp hcomp).resolve_left hpos.ne'
    have h1 : (G *ᵥ z) i.val = W i.val + (S *ᵥ x) i.val := sub_eq_zero.mp hzero
    simpa [activeRows_mulVec_apply, activeVec_apply] using h1
  have hH : (activeSchur P G A).PosDef := posDef_activeSchur hP hAli
  have hHdet : IsUnit (activeSchur P G A).det :=
    (activeSchur P G A).isUnit_iff_isUnit_det.mp hH.isUnit
  have hμA_eq : activeVec μ A = activeMultiplier P F c G W S A x := by
    have hlin : activeSchur P G A *ᵥ activeVec μ A =
        -((activeRows S A + activeRows G A * P⁻¹ * F) *ᵥ x +
          (activeVec W A + activeRows G A *ᵥ (P⁻¹ *ᵥ c))) := by
      have h1 : -(activeRows G A *ᵥ (P⁻¹ *ᵥ (F *ᵥ x + c + (activeRows G A)ᵀ *ᵥ activeVec μ A))) =
          activeVec W A + activeRows S A *ᵥ x := by
        rw [← mulVec_neg, ← hz_eq]; exact hGA_z
      have hschur_term :
          activeRows G A *ᵥ (P⁻¹ *ᵥ ((activeRows G A)ᵀ *ᵥ activeVec μ A)) =
          activeSchur P G A *ᵥ activeVec μ A := by
        rw [mulVec_mulVec, mulVec_mulVec, ← activeSchur_def]
      have hF_term :
          activeRows G A *ᵥ (P⁻¹ *ᵥ (F *ᵥ x)) = (activeRows G A * P⁻¹ * F) *ᵥ x := by
        rw [mulVec_mulVec, mulVec_mulVec]
      rw [mulVec_add, mulVec_add, mulVec_add, mulVec_add, hschur_term, hF_term] at h1
      rw [add_mulVec]
      ext i
      have h1i := congr_fun h1 i
      simp only [Pi.neg_apply, Pi.add_apply] at h1i ⊢
      linarith
    have hmul := congrArg ((activeSchur P G A)⁻¹ *ᵥ ·) hlin
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul (activeSchur P G A) hHdet, one_mulVec,
      mulVec_neg] at hmul
    exact hmul
  have hz_active : activePrimal P F c G W S A x = z := by
    rw [activePrimal_def, ← hμA_eq, ← hz_eq]
  refine ⟨A, hAli, mem_criticalRegion_iff.mpr ⟨?_, fun i ↦ ?_⟩⟩
  · rw [hz_active, isMPQPFeasible_def]; exact hkkt.feasible
  · rw [← hμA_eq]; exact hμ_nn i.val

/-- **Bemporad–Morari–Dua–Pistikopoulos finite polyhedral cover**: under `P.PosDef` (without LICQ
or nondegeneracy), the feasible parameter set `mpqpFeasibleParams G W S` is the exact finite union
of the critical regions indexed by linearly independent active subsets `A : Finset ιq`. -/
theorem mpqpFeasibleParams_eq_iUnion_criticalRegion [Finite ιq]
    {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    mpqpFeasibleParams G W S =
      ⋃ A : {A : Finset ιq // IsLinearIndepActiveSet G A}, criticalRegion P F c G W S A.val := by
  ext x
  rw [Set.mem_iUnion]
  refine ⟨fun hx ↦ ?_, fun ⟨A, hA⟩ ↦ criticalRegion_subset_mpqpFeasibleParams P F c G W S A.val hA⟩
  obtain ⟨A, hAli, hmem⟩ := exists_mem_criticalRegion_of_mem_mpqpFeasibleParams hP F c G W S hx
  exact ⟨⟨A, hAli⟩, hmem⟩

end CriticalRegionOpt

section BemporadMain

variable {ιz ιx ιq : Type*} [Fintype ιz] [Fintype ιx]

private lemma transpose_mulVec_dotProduct_crit {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]

private lemma mpqpObj_affine_eq_quadFormFun {P : Matrix ιz ιz ℝ} (hP : P.IsSymm)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (Y : Matrix ιx ιx ℝ)
    (M : Matrix ιz ιx ℝ) (d : ιz → ℝ) (x : ιx → ℝ) :
    mpqpObj P F c Y x (M *ᵥ x + d) =
      quadFormFun (Mᵀ * P * M + Mᵀ * F + Fᵀ * M + Y)
        (Mᵀ *ᵥ (P *ᵥ d) + Mᵀ *ᵥ c + Fᵀ *ᵥ d)
        ((1 / 2 : ℝ) * (d ⬝ᵥ (P *ᵥ d)) + c ⬝ᵥ d) x := by
  have h1 : (M *ᵥ x) ⬝ᵥ (P *ᵥ (M *ᵥ x)) = x ⬝ᵥ ((Mᵀ * P * M) *ᵥ x) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_comm (M *ᵥ x),
      ← transpose_mulVec_dotProduct_crit, dotProduct_comm]
  have h2 : d ⬝ᵥ (P *ᵥ (M *ᵥ x)) = (Mᵀ *ᵥ (P *ᵥ d)) ⬝ᵥ x := by
    have hsym : d ⬝ᵥ (P *ᵥ (M *ᵥ x)) = (P *ᵥ d) ⬝ᵥ (M *ᵥ x) := by
      rw [← hP.eq, transpose_mulVec_dotProduct_crit, hP.eq]
    rw [hsym, ← transpose_mulVec_dotProduct_crit]
  have h3 : (M *ᵥ x) ⬝ᵥ (P *ᵥ d) = (Mᵀ *ᵥ (P *ᵥ d)) ⬝ᵥ x := by
    rw [dotProduct_comm, ← transpose_mulVec_dotProduct_crit]
  have h4 : (F *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ ((Fᵀ * M) *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_comm x, transpose_mulVec_dotProduct_crit, dotProduct_comm]
  have h5 : x ⬝ᵥ ((Mᵀ * F) *ᵥ x) = x ⬝ᵥ ((Fᵀ * M) *ᵥ x) := by
    calc x ⬝ᵥ ((Mᵀ * F) *ᵥ x)
        = (Mᵀ *ᵥ (F *ᵥ x)) ⬝ᵥ x := by rw [← mulVec_mulVec, dotProduct_comm]
      _ = (F *ᵥ x) ⬝ᵥ (M *ᵥ x) := transpose_mulVec_dotProduct_crit M (F *ᵥ x) x
      _ = x ⬝ᵥ ((Fᵀ * M) *ᵥ x) := h4
  have h6 : (F *ᵥ x) ⬝ᵥ d = (Fᵀ *ᵥ d) ⬝ᵥ x := by
    rw [dotProduct_comm, ← transpose_mulVec_dotProduct_crit]
  have h7 : c ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ c) ⬝ᵥ x := by
    rw [← transpose_mulVec_dotProduct_crit]
  rw [mpqpObj_def, quadFormFun_apply]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    add_dotProduct (F *ᵥ x) c, dotProduct_add (F *ᵥ x), dotProduct_add c]
  rw [add_mulVec, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add,
    add_dotProduct, add_dotProduct]
  rw [h1, h2, h3, h4, h5, h6, h7]
  ring

/-- **Bemporad's explicit mpQP theorem (piecewise affinity of the optimizer)**: under `P.PosDef`
(without LICQ or nondegeneracy), `mpqpOptSol P F c G W S` is piecewise affine on
`mpqpFeasibleParams G W S`. -/
theorem isPiecewiseAffineOn_mpqpOptSol [Finite ιq] {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    TauCeti.IsPiecewiseAffineOn (mpqpOptSol P F c G W S) (mpqpFeasibleParams G W S) := by
  classical
  let _ := Fintype.ofFinite ιq
  refine TauCeti.isPiecewiseAffineOn_of_finite
    (ι := {A : Finset ιq // IsLinearIndepActiveSet G A})
    (C := fun A ↦ criticalRegion P F c G W S A.val)
    (A := fun A ↦ activePrimalAffineMap P F c G W S A.val)
    (fun A ↦ isConvexPolyhedron_criticalRegion P F c G W S A.val)
    (by rw [mpqpFeasibleParams_eq_iUnion_criticalRegion hP F c G W S])
    (fun A x hx ↦ ?_)
  rw [activePrimalAffineMap_apply]
  exact mpqpOptSol_eq_activePrimal_of_mem_criticalRegion hP A.property hx.2

/-- **Continuity of the mpQP optimizer**: under `P.PosDef` (without LICQ or nondegeneracy),
`mpqpOptSol P F c G W S` is continuous on `mpqpFeasibleParams G W S`. -/
theorem continuousOn_mpqpOptSol [Finite ιq] {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    ContinuousOn (mpqpOptSol P F c G W S) (mpqpFeasibleParams G W S) :=
  (isPiecewiseAffineOn_mpqpOptSol hP F c G W S).continuousOn

/-- **Bemporad's explicit mpQP theorem (piecewise quadraticity of the value function)**: under
`P.PosDef` (without LICQ or nondegeneracy), `mpqpVal P F c Y G W S` is piecewise quadratic on
`mpqpFeasibleParams G W S`. -/
theorem isPiecewiseQuadraticOn_mpqpVal [Finite ιq] {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (Y : Matrix ιx ιx ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    IsPiecewiseQuadraticOn (mpqpVal P F c Y G W S) (mpqpFeasibleParams G W S) := by
  classical
  let _ := Fintype.ofFinite ιq
  let M (A : Finset ιq) := activePrimalMatrix P F G S A
  let d (A : Finset ιq) := activePrimalOffset P c G W A
  refine isPiecewiseQuadraticOn_of_finite
    (α := {A : Finset ιq // IsLinearIndepActiveSet G A})
    (C := fun A ↦ criticalRegion P F c G W S A.val)
    (H := fun A ↦ (M A.val)ᵀ * P * M A.val + (M A.val)ᵀ * F + Fᵀ * M A.val + Y)
    (q := fun A ↦ (M A.val)ᵀ *ᵥ (P *ᵥ d A.val) + (M A.val)ᵀ *ᵥ c + Fᵀ *ᵥ d A.val)
    (d := fun A ↦ (1 / 2 : ℝ) * (d A.val ⬝ᵥ (P *ᵥ d A.val)) + c ⬝ᵥ d A.val)
    (fun A ↦ isConvexPolyhedron_criticalRegion P F c G W S A.val)
    (by rw [mpqpFeasibleParams_eq_iUnion_criticalRegion hP F c G W S])
    (fun A x hx ↦ ?_)
  rw [mpqpVal_def, mpqpOptSol_eq_activePrimal_of_mem_criticalRegion hP A.property hx.2,
    activePrimal_eq_affine]
  exact mpqpObj_affine_eq_quadFormFun (isSymm_of_posDef_crit hP) F c Y (M A.val) (d A.val) x

/-- **Continuity of the mpQP value function**: under `P.PosDef` (without LICQ or nondegeneracy),
`mpqpVal P F c Y G W S` is continuous on `mpqpFeasibleParams G W S`. -/
theorem continuousOn_mpqpVal [Finite ιq] {P : Matrix ιz ιz ℝ} (hP : P.PosDef)
    (F : Matrix ιz ιx ℝ) (c : ιz → ℝ) (Y : Matrix ιx ιx ℝ)
    (G : Matrix ιq ιz ℝ) (W : ιq → ℝ) (S : Matrix ιq ιx ℝ) :
    ContinuousOn (mpqpVal P F c Y G W S) (mpqpFeasibleParams G W S) :=
  (isPiecewiseQuadraticOn_mpqpVal hP F c Y G W S).continuousOn

end BemporadMain

end MainTheorem

/-! ### Concrete Benchmark Witnesses -/

section Witnesses

private lemma posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  have hquad : star x ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) = (x 0) ^ 2 := by
    simp [dotProduct, sq]
  rw [hquad]
  exact sq_pos_of_ne_zero hx0

private lemma inv_eq_one_of_eq_one {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ)
    (hM : M = 1) : M⁻¹ = 1 := by
  rw [hM, ← Matrix.one_mul (1 : Matrix α α ℝ)⁻¹, Matrix.mul_nonsing_inv 1 (by simp)]

private lemma isMPQPFeasible_box1D_iff (x u : Fin 1 → ℝ) :
    IsMPQPFeasible (Matrix.of fun i (_ : Fin 1) ↦ if i = (0 : Fin 2) then (-1 : ℝ) else 1)
      (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) (0 : Matrix (Fin 2) (Fin 1) ℝ) x u ↔
      0 ≤ u 0 ∧ u 0 ≤ 1 := by
  rw [isMPQPFeasible_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.zero_apply,
      zero_mul, add_zero, ↓reduceIte, neg_mul, one_mul] at h0
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.zero_apply,
      zero_mul, add_zero, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, one_mul] at h1
    exact ⟨by linarith, h1⟩
  · rintro ⟨hu0, hu1⟩ i
    fin_cases i
    · simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Fin.zero_eta,
        Matrix.zero_apply, zero_mul, add_zero, ↓reduceIte, neg_mul, one_mul]
      linarith
    · simp only [mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Fin.mk_one,
        Matrix.zero_apply, zero_mul, add_zero, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, one_mul]
      exact hu1

private lemma box1D_quad_ineq (x0 z0 w0 : ℝ) (hvi : 0 ≤ (z0 - x0) * (w0 - z0)) :
    (1 / 2 : ℝ) * z0 ^ 2 - x0 * z0 ≤ (1 / 2 : ℝ) * w0 ^ 2 - x0 * w0 := by
  nlinarith [sq_nonneg (w0 - z0)]

/-- **1D box-constrained projection witness**: for $\min_{0 \le z \le 1} \frac{1}{2} z^2 - x z$
modeled on `Fin 1 → ℝ` with `G = [-1; 1]`, `W = [0; 1]`, `S = 0`, the unique optimal solution is
the interval projection `mpqpOptSol ... x = fun _ ↦ min (max (x 0) 0) 1`. -/
private theorem mpqpOptSol_box1D_witness :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Matrix (Fin 1) (Fin 1) ℝ := -1
    let c : Fin 1 → ℝ := 0
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 1
    let W : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 1
    let S : Matrix (Fin 2) (Fin 1) ℝ := 0
    ∀ x : Fin 1 → ℝ,
      mpqpOptSol P F c G W S x = fun _ ↦ min (max (x 0) 0) 1 := by
  intro P F c G W S x
  let zStar : Fin 1 → ℝ := fun _ ↦ min (max (x 0) 0) 1
  have hz_opt : IsMPQPOpt P F c (0 : Matrix (Fin 1) (Fin 1) ℝ) G W S x zStar := by
    refine isMPQPOpt_iff.mpr ⟨(isMPQPFeasible_box1D_iff x zStar).mpr
        ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩,
      fun w hw ↦ ?_⟩
    obtain ⟨hw0, hw1⟩ := (isMPQPFeasible_box1D_iff x w).mp hw
    have hobj_z : mpqpObj P F c 0 x zStar = (1 / 2 : ℝ) * (zStar 0) ^ 2 - x 0 * zStar 0 := by
      simp [mpqpObj_def, P, F, c, dotProduct, mulVec]; ring
    have hobj_w : mpqpObj P F c 0 x w = (1 / 2 : ℝ) * (w 0) ^ 2 - x 0 * w 0 := by
      simp [mpqpObj_def, P, F, c, dotProduct, mulVec]; ring
    rw [hobj_z, hobj_w]
    refine box1D_quad_ineq (x 0) (zStar 0) (w 0) ?_
    dsimp only [zStar]
    rcases le_total (x 0) 0 with hx0 | hx0
    · rw [max_eq_right hx0, min_eq_left zero_le_one]; nlinarith
    · rcases le_total (x 0) 1 with hx1 | hx1
      · rw [max_eq_left hx0, min_eq_left hx1]; ring_nf; exact le_rfl
      · rw [max_eq_left hx0, min_eq_right hx1]; nlinarith
  exact mpqpOptSol_eq_of_isMPQPOpt posDef_one_fin1 hz_opt

/-- **1D box-constrained critical-region witness**: for $\min_{0 \le z \le 1} \frac{1}{2} z^2 - x z$
on `Fin 1 → ℝ`, the three critical regions for `∅`, `{0}`, and `{1}` are
`{x | 0 ≤ x 0 ∧ x 0 ≤ 1}`, `{x | x 0 ≤ 0}`, and `{x | 1 ≤ x 0}`. -/
private theorem criticalRegions_box1D_witness :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Matrix (Fin 1) (Fin 1) ℝ := -1
    let c : Fin 1 → ℝ := 0
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 1
    let W : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 1
    let S : Matrix (Fin 2) (Fin 1) ℝ := 0
    criticalRegion P F c G W S ∅ = {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} ∧
    criticalRegion P F c G W S {0} = {x : Fin 1 → ℝ | x 0 ≤ 0} ∧
    criticalRegion P F c G W S {1} = {x : Fin 1 → ℝ | 1 ≤ x 0} := by
  intro P F c G W S
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [mem_criticalRegion_iff]
    have hprimal : activePrimal P F c G W S ∅ x = x := by
      ext j; fin_cases j; simp [activePrimal_def, P, F, c, mulVec, dotProduct]
    rw [hprimal, isMPQPFeasible_box1D_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ (Finset.notMem_empty i.val i.property).elim⟩⟩
  · ext x
    rw [mem_criticalRegion_iff]
    have hschur : activeSchur P G {0} = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩; rw [Finset.mem_singleton] at hi hj; subst hi; subst hj
      simp [P, G, Matrix.mul_apply]
    have hlam : ∀ i : ({0} : Finset (Fin 2)), activeMultiplier P F c G W S {0} x i = -x 0 := by
      rintro ⟨i, hi⟩; rw [Finset.mem_singleton] at hi; subst hi
      rw [activeMultiplier_def, inv_eq_one_of_eq_one _ hschur, one_mulVec]
      simp [P, F, c, G, W, S, mulVec, dotProduct]
    have hprimal : activePrimal P F c G W S {0} x = 0 := by
      ext j; fin_cases j
      have hGt : ((activeRows G {0})ᵀ *ᵥ activeMultiplier P F c G W S {0} x) 0 = x 0 := by
        rw [transpose_activeRows_mulVec_eq_sum]; simp [hlam, G]
      have hpr0 : activePrimal P F c G W S {0} x 0 =
          -(((F *ᵥ x) 0 + c 0) +
            ((activeRows G {0})ᵀ *ᵥ activeMultiplier P F c G W S {0} x) 0) := by
        rw [activePrimal_def, inv_eq_one_of_eq_one P rfl, one_mulVec]; rfl
      change activePrimal P F c G W S {0} x 0 = 0
      rw [hpr0, hGt]; simp [F, c, neg_mulVec]
    rw [hprimal, isMPQPFeasible_box1D_iff]
    refine ⟨fun h ↦ ?_, fun hx ↦ ⟨⟨le_rfl, zero_le_one⟩, fun i ↦ ?_⟩⟩
    · have h0 := h.2 ⟨0, Finset.mem_singleton_self 0⟩
      rw [hlam] at h0; change x 0 ≤ 0; linarith
    · rw [hlam]; change x 0 ≤ 0 at hx; linarith
  · ext x
    rw [mem_criticalRegion_iff]
    have hschur : activeSchur P G {1} = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩; rw [Finset.mem_singleton] at hi hj; subst hi; subst hj
      simp [P, G, Matrix.mul_apply]
    have hlam : ∀ i : ({1} : Finset (Fin 2)), activeMultiplier P F c G W S {1} x i = x 0 - 1 := by
      rintro ⟨i, hi⟩; rw [Finset.mem_singleton] at hi; subst hi
      rw [activeMultiplier_def, inv_eq_one_of_eq_one _ hschur, one_mulVec]
      simp [P, F, c, G, W, S, mulVec, dotProduct]; ring
    have hprimal : activePrimal P F c G W S {1} x = fun _ ↦ 1 := by
      ext j; fin_cases j
      have hGt : ((activeRows G {1})ᵀ *ᵥ activeMultiplier P F c G W S {1} x) 0 = x 0 - 1 := by
        rw [transpose_activeRows_mulVec_eq_sum]; simp [hlam, G]
      have hpr0 : activePrimal P F c G W S {1} x 0 =
          -(((F *ᵥ x) 0 + c 0) +
            ((activeRows G {1})ᵀ *ᵥ activeMultiplier P F c G W S {1} x) 0) := by
        rw [activePrimal_def, inv_eq_one_of_eq_one P rfl, one_mulVec]; rfl
      change activePrimal P F c G W S {1} x 0 = 1
      rw [hpr0, hGt]; simp [F, c, neg_mulVec]
    rw [hprimal, isMPQPFeasible_box1D_iff]
    refine ⟨fun h ↦ ?_, fun hx ↦ ⟨⟨zero_le_one, le_rfl⟩, fun i ↦ ?_⟩⟩
    · have h1 := h.2 ⟨1, Finset.mem_singleton_self 1⟩
      rw [hlam] at h1; change 1 ≤ x 0; linarith
    · rw [hlam]; change 1 ≤ x 0 at hx; linarith

/-- **Degenerate duplicated-constraint non-LICQ witness**: for
$\min_{z \le 0,\, z \le 0} \frac{1}{2} z^2 - x z$ on `Fin 1 → ℝ`, the full active set `{0, 1}` is
linearly dependent (violating LICQ whenever `x 0 ≥ 0`), yet `mpqpOptSol` is still piecewise affine
on `mpqpFeasibleParams = Set.univ` and equals `fun _ ↦ min (x 0) 0`. -/
private theorem mpqpOptSol_nonLICQ_duplicate_witness :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F : Matrix (Fin 1) (Fin 1) ℝ := -1
    let c : Fin 1 → ℝ := 0
    let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let W : Fin 2 → ℝ := 0
    let S : Matrix (Fin 2) (Fin 1) ℝ := 0
    ¬ IsLinearIndepActiveSet G Finset.univ ∧
    mpqpFeasibleParams G W S = Set.univ ∧
    TauCeti.IsPiecewiseAffineOn (mpqpOptSol P F c G W S) (mpqpFeasibleParams G W S) ∧
    ∀ x : Fin 1 → ℝ, mpqpOptSol P F c G W S x = fun _ ↦ min (x 0) 0 := by
  intro P F c G W S
  have hnotLI : ¬ IsLinearIndepActiveSet G Finset.univ := by
    rw [isLinearIndepActiveSet_iff, Fintype.not_linearIndependent_iff]
    refine ⟨fun i ↦ if i.val = 0 then (1 : ℝ) else -1, ?_, ⟨0, Finset.mem_univ 0⟩, by norm_num⟩
    ext j; fin_cases j; simp [Fin.sum_univ_two, G]
  have hfeas : mpqpFeasibleParams G W S = Set.univ := by
    ext x; simp only [mem_mpqpFeasibleParams_iff, isMPQPFeasible_iff, Set.mem_univ, iff_true]
    exact ⟨0, fun i ↦ by simp [G, W, S]⟩
  have hpa : TauCeti.IsPiecewiseAffineOn (mpqpOptSol P F c G W S) (mpqpFeasibleParams G W S) :=
    isPiecewiseAffineOn_mpqpOptSol posDef_one_fin1 F c G W S
  refine ⟨hnotLI, hfeas, hpa, fun x ↦ ?_⟩
  let zStar : Fin 1 → ℝ := fun _ ↦ min (x 0) 0
  have hz_opt : IsMPQPOpt P F c (0 : Matrix (Fin 1) (Fin 1) ℝ) G W S x zStar := by
    refine isMPQPOpt_iff.mpr ⟨isMPQPFeasible_iff.mpr fun i ↦ ?_, fun w hw ↦ ?_⟩
    · simp only [G, W, S, zStar, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.zero_apply, zero_mul, Pi.zero_apply, add_zero, one_mul]
      exact min_le_right _ _
    · have hw0 : w 0 ≤ 0 := by
        have h := isMPQPFeasible_iff.mp hw 0
        simp only [G, W, S, mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.zero_apply, zero_mul, Pi.zero_apply, add_zero, one_mul] at h
        exact h
      have hobj_z : mpqpObj P F c 0 x zStar = (1 / 2 : ℝ) * (zStar 0) ^ 2 - x 0 * zStar 0 := by
        simp [mpqpObj_def, P, F, c, dotProduct, mulVec]; ring
      have hobj_w : mpqpObj P F c 0 x w = (1 / 2 : ℝ) * (w 0) ^ 2 - x 0 * w 0 := by
        simp [mpqpObj_def, P, F, c, dotProduct, mulVec]; ring
      rw [hobj_z, hobj_w]
      refine box1D_quad_ineq (x 0) (zStar 0) (w 0) ?_
      dsimp only [zStar]
      rcases le_total (x 0) 0 with hx0 | hx0
      · rw [min_eq_left hx0]; ring_nf; exact le_rfl
      · rw [min_eq_right hx0]; nlinarith
  exact mpqpOptSol_eq_of_isMPQPOpt posDef_one_fin1 hz_opt

end Witnesses

end PaperLib.Optimization
