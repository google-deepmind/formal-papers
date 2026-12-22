module

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Hestenes–Stiefel Preconditioned Conjugate Gradient Recurrence and Variational Equivalence

Three-term Hestenes–Stiefel Preconditioned Conjugate Gradient (PCG) and unpreconditioned CG
recurrences for $C(y) = g^{\mathsf{T}} y + \tfrac{1}{2} y^{\mathsf{T}} H y$, active-curvature
bi-orthogonality, Petrov–Galerkin Krylov equivalence, strict descent from $y_0 = 0$, and
finite/low-rank termination.

## Main declarations

- `Matrix.PCGState`, `Matrix.PCGState.alpha`, `Matrix.PCGState.cgAlpha`, `Matrix.pcgBeta`,
  `Matrix.cgBeta`, `Matrix.pcgInit`, `Matrix.cgInit`, `Matrix.pcgStep`, `Matrix.cgStep`,
  `Matrix.pcgRun`, `Matrix.cgRun`, `Matrix.pcgRun_one`, `Matrix.pcgRun_r_eq`, `Matrix.cgRun_r_eq`,
  `Matrix.pcgRun_stationary_of_r_eq_zero`, `Matrix.cgRun_stationary_of_r_eq_zero`.
- `Matrix.pcgRun_orthog_of_pos_curv`, `Matrix.cgRun_orthog_of_pos_curv`, `Matrix.pcgRun_orthog`,
  `Matrix.pcgRun_pos_of_r_ne_zero`, `Matrix.pcgRun_alpha_eq_neg_dotProduct_div`,
  `Matrix.qpObj_pcgRun_succ_lt_lineSearch`, `Matrix.existsUnique_isMinOn_qpObj_pcgRun_lineSearch`.
- `Matrix.span_pcgRun_p_eq_krylovSubspace`, `Matrix.span_cgRun_p_eq_krylovSubspace`,
  `Matrix.toLp_pcgRun_y_eq_pcgIterate`, `Matrix.toLp_cgRun_y_eq_cgIterate`,
  `Matrix.existsUnique_isMinOn_affineSpan_pcgRun`, `Matrix.qpObj_pcgRun_succ_eq`,
  `Matrix.qpObj_pcgRun_succ_lt_of_r_ne_zero`, `Matrix.antitone_qpObj_pcgRun`,
  `Matrix.pcgRun_dotProduct_grad_eq_neg_quad`, `Matrix.cgRun_dotProduct_grad_eq_neg_quad`,
  `Matrix.qpObj_pcgRun_zero_init_lt_zero`, `Matrix.pcgRun_dotProduct_grad_lt_neg_half_quad`,
  `Matrix.pcgRun_neg_half_quad_lt_zero`, `Matrix.pcgRun_dotProduct_grad_lt_zero`.
- `Matrix.pcgRun_eq_neg_inv_mulVec_of_card_le`, `Matrix.cgRun_eq_neg_inv_mulVec_of_card_le`,
  `Matrix.pcgRun_add_eq_of_rank_add_one_le`, `Matrix.pcgRun_add_diagInit_eq_of_rank_le`,
  `Matrix.exists_cgRun_strict_descent_fin_two`,
  `Matrix.exists_pcgRun_lowRank_sharpness_fin_three`.

## References

* Dimitri P. Bertsekas, *Centralized and Distributed Newton Methods for Network Optimization and
  Extensions*, arXiv:1507.00702 (2015) (source licensed under CC0 1.0).
-/

public section

namespace Matrix

open scoped Matrix InnerProductSpace MatrixOrder

/-- State triple $(y, r, p) \in (\mathbb{R}^I)^3$ of the Hestenes–Stiefel CG recurrence. -/
@[ext] structure PCGState (I : Type*) where
  /-- Current primal iterate $y_k \in \mathbb{R}^I$. -/ y : I → ℝ
  /-- Current gradient residual $r_k \in \mathbb{R}^I$. -/ r : I → ℝ
  /-- Current conjugate search direction $p_k \in \mathbb{R}^I$. -/ p : I → ℝ

section RecurrenceDefs
variable {I : Type*} [Fintype I]
/-- Preconditioned step size $\alpha = (r^{\mathsf{T}} S r) / (p^{\mathsf{T}} H p)$. -/
noncomputable def PCGState.alpha (H S : Matrix I I ℝ) (st : PCGState I) : ℝ :=
  (st.r ⬝ᵥ (S *ᵥ st.r)) / (st.p ⬝ᵥ (H *ᵥ st.p))

theorem PCGState.alpha_def (H S : Matrix I I ℝ) (st : PCGState I) :
    st.alpha H S = (st.r ⬝ᵥ (S *ᵥ st.r)) / (st.p ⬝ᵥ (H *ᵥ st.p)) := by rfl

/-- Unpreconditioned CG step size $(r^{\mathsf{T}} r) / (p^{\mathsf{T}} H p)$. -/
noncomputable def PCGState.cgAlpha (H : Matrix I I ℝ) (st : PCGState I) : ℝ :=
  (st.r ⬝ᵥ st.r) / (st.p ⬝ᵥ (H *ᵥ st.p))

theorem PCGState.cgAlpha_def (H : Matrix I I ℝ) (st : PCGState I) :
    st.cgAlpha H = (st.r ⬝ᵥ st.r) / (st.p ⬝ᵥ (H *ᵥ st.p)) := by rfl

/-- Preconditioned conjugation scalar $((r')^{\mathsf{T}} S r') / (r^{\mathsf{T}} S r)$. -/
noncomputable def pcgBeta (S : Matrix I I ℝ) (r rNext : I → ℝ) : ℝ :=
  (rNext ⬝ᵥ (S *ᵥ rNext)) / (r ⬝ᵥ (S *ᵥ r))

theorem pcgBeta_def (S : Matrix I I ℝ) (r rNext : I → ℝ) :
    pcgBeta S r rNext = (rNext ⬝ᵥ (S *ᵥ rNext)) / (r ⬝ᵥ (S *ᵥ r)) := by rfl

/-- Unpreconditioned conjugation scalar $((r')^{\mathsf{T}} r') / (r^{\mathsf{T}} r)$. -/
noncomputable def cgBeta (r rNext : I → ℝ) : ℝ := (rNext ⬝ᵥ rNext) / (r ⬝ᵥ r)

theorem cgBeta_def (r rNext : I → ℝ) : cgBeta r rNext = (rNext ⬝ᵥ rNext) / (r ⬝ᵥ r) := by rfl

/-- Initial state $(y_0, r_0, -S r_0)$ with $r_0 = g + H y_0$ for preconditioned CG. -/
noncomputable def pcgInit (H S : Matrix I I ℝ) (g y₀ : I → ℝ) : PCGState I :=
  let r₀ := g + H *ᵥ y₀; ⟨y₀, r₀, -(S *ᵥ r₀)⟩

/-- Initial state $(y_0, r_0, -r_0)$ with $r_0 = g + H y_0$ for unpreconditioned CG. -/
noncomputable def cgInit (H : Matrix I I ℝ) (g y₀ : I → ℝ) : PCGState I :=
  let r₀ := g + H *ᵥ y₀; ⟨y₀, r₀, -r₀⟩

/-- Single step $(y, r, p) \mapsto (y', r', -S r' + \beta_S(r, r') p)$ of preconditioned CG. -/
noncomputable def pcgStep (H S : Matrix I I ℝ) (g : I → ℝ) (st : PCGState I) : PCGState I :=
  let α := st.alpha H S; let y' := st.y + α • st.p; let r' := g + H *ᵥ y'
  ⟨y', r', -(S *ᵥ r') + pcgBeta S st.r r' • st.p⟩

/-- Single step $(y, r, p) \mapsto (y', r', -r' + \beta(r, r') p)$ of unpreconditioned CG. -/
noncomputable def cgStep (H : Matrix I I ℝ) (g : I → ℝ) (st : PCGState I) : PCGState I :=
  let α := st.cgAlpha H; let y' := st.y + α • st.p; let r' := g + H *ᵥ y'
  ⟨y', r', -r' + cgBeta st.r r' • st.p⟩

/-- Iterated Hestenes–Stiefel preconditioned Conjugate Gradient state sequence. -/
noncomputable def pcgRun (H S : Matrix I I ℝ) (g y₀ : I → ℝ) : ℕ → PCGState I
  | 0 => H.pcgInit S g y₀
  | k + 1 => H.pcgStep S g (H.pcgRun S g y₀ k)

/-- Iterated Hestenes–Stiefel unpreconditioned Conjugate Gradient state sequence. -/
noncomputable def cgRun (H : Matrix I I ℝ) (g y₀ : I → ℝ) : ℕ → PCGState I
  | 0 => H.cgInit g y₀
  | k + 1 => H.cgStep g (H.cgRun g y₀ k)

section BasicSimp
variable (H S : Matrix I I ℝ) (g y₀ : I → ℝ)
theorem pcgInit_def : H.pcgInit S g y₀ = ⟨y₀, g + H *ᵥ y₀, -(S *ᵥ (g + H *ᵥ y₀))⟩ := by rfl

@[simp, grind =] theorem pcgInit_r : (H.pcgInit S g y₀).r = g + H *ᵥ y₀ := by rfl

@[simp, grind =] theorem pcgInit_p : (H.pcgInit S g y₀).p = -(S *ᵥ (g + H *ᵥ y₀)) := by rfl

@[simp, grind =] theorem pcgInit_zero_right : H.pcgInit S g 0 = ⟨0, g, -(S *ᵥ g)⟩ := by
  simp [pcgInit_def]

theorem cgInit_def : H.cgInit g y₀ = ⟨y₀, g + H *ᵥ y₀, -(g + H *ᵥ y₀)⟩ := by rfl

@[simp, grind =] theorem cgInit_zero_right : H.cgInit g 0 = ⟨0, g, -g⟩ := by simp [cgInit_def]

theorem pcgStep_def (st : PCGState I) : H.pcgStep S g st =
    (let α := st.alpha H S; let y' := st.y + α • st.p; let r' := g + H *ᵥ y'
      ⟨y', r', -(S *ᵥ r') + pcgBeta S st.r r' • st.p⟩) := by rfl

theorem cgStep_def (st : PCGState I) : H.cgStep g st =
    (let α := st.cgAlpha H; let y' := st.y + α • st.p; let r' := g + H *ᵥ y'
      ⟨y', r', -r' + cgBeta st.r r' • st.p⟩) := by rfl

@[simp, grind =] theorem pcgRun_zero : H.pcgRun S g y₀ 0 = H.pcgInit S g y₀ := by rfl

@[simp, grind =] theorem pcgRun_succ (k : ℕ) :
    H.pcgRun S g y₀ (k + 1) = H.pcgStep S g (H.pcgRun S g y₀ k) := by rfl

@[simp, grind =] theorem cgRun_zero : H.cgRun g y₀ 0 = H.cgInit g y₀ := by rfl

@[simp, grind =] theorem cgRun_succ (k : ℕ) :
    H.cgRun g y₀ (k + 1) = H.cgStep g (H.cgRun g y₀ k) := by rfl
end BasicSimp

section OneBridges
variable [DecidableEq I] (H : Matrix I I ℝ) (g y₀ : I → ℝ)
@[simp, grind =] theorem PCGState.alpha_one (st : PCGState I) : st.alpha H 1 = st.cgAlpha H := by
  simp [PCGState.alpha_def, PCGState.cgAlpha_def]

@[simp, grind =] theorem pcgBeta_one (r rNext : I → ℝ) :
    pcgBeta (1 : Matrix I I ℝ) r rNext = cgBeta r rNext := by simp [pcgBeta_def, cgBeta_def]

@[simp, grind =] theorem pcgInit_one : H.pcgInit 1 g y₀ = H.cgInit g y₀ := by
  ext <;> simp [pcgInit_def, cgInit_def]

@[simp, grind =] theorem pcgStep_one (st : PCGState I) : H.pcgStep 1 g st = H.cgStep g st := by
  ext <;> simp [pcgStep_def, cgStep_def]

/-- Preconditioned CG with identity preconditioner `S = 1` agrees at every step with `cgRun`. -/
@[simp, grind =] theorem pcgRun_one (k : ℕ) : H.pcgRun 1 g y₀ k = H.cgRun g y₀ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pcgRun_succ, ih, pcgStep_one, cgRun_succ]
end OneBridges

section Invariants
variable (H S : Matrix I I ℝ) (g y₀ : I → ℝ)
/-- Primal iterate update $y_{k+1} = y_k + \alpha_k p_k$ for `Matrix.pcgRun`. -/
theorem pcgRun_y_succ (k : ℕ) : (H.pcgRun S g y₀ (k + 1)).y =
    (H.pcgRun S g y₀ k).y + (H.pcgRun S g y₀ k).alpha H S • (H.pcgRun S g y₀ k).p := by rfl

/-- Primal iterate update $y_{k+1} = y_k + \alpha_k^{\mathrm{CG}} p_k$ for `Matrix.cgRun`. -/
theorem cgRun_y_succ (k : ℕ) : (H.cgRun g y₀ (k + 1)).y =
    (H.cgRun g y₀ k).y + (H.cgRun g y₀ k).cgAlpha H • (H.cgRun g y₀ k).p := by rfl

/-- Exact residual invariant $r_k = g + H y_k$ for `Matrix.pcgRun`. -/
theorem pcgRun_r_eq (k : ℕ) : (H.pcgRun S g y₀ k).r = g + H *ᵥ (H.pcgRun S g y₀ k).y := by
  cases k <;> rfl

/-- Exact residual invariant $r_k = g + H y_k$ for `Matrix.cgRun`. -/
theorem cgRun_r_eq (k : ℕ) : (H.cgRun g y₀ k).r = g + H *ᵥ (H.cgRun g y₀ k).y := by
  cases k <;> rfl

/-- Incremental residual recurrence $r_{k+1} = r_k + \alpha_k H p_k$ for `Matrix.pcgRun`. -/
theorem pcgRun_r_succ (k : ℕ) : (H.pcgRun S g y₀ (k + 1)).r =
    (H.pcgRun S g y₀ k).r + (H.pcgRun S g y₀ k).alpha H S • (H *ᵥ (H.pcgRun S g y₀ k).p) := by
  rw [pcgRun_r_eq, pcgRun_y_succ, mulVec_add, mulVec_smul, ← add_assoc, ← pcgRun_r_eq]

/-- Incremental residual recurrence $r_{k+1} = r_k + \alpha_k^{\mathrm{CG}} H p_k$ for `cgRun`. -/
theorem cgRun_r_succ (k : ℕ) : (H.cgRun g y₀ (k + 1)).r =
    (H.cgRun g y₀ k).r + (H.cgRun g y₀ k).cgAlpha H • (H *ᵥ (H.cgRun g y₀ k).p) := by
  rw [cgRun_r_eq, cgRun_y_succ, mulVec_add, mulVec_smul, ← add_assoc, ← cgRun_r_eq]

/-- Search-direction recurrence $p_{k+1} = -S r_{k+1} + \beta_S(r_k, r_{k+1}) p_k$ for `pcgRun`. -/
theorem pcgRun_p_succ (k : ℕ) : (H.pcgRun S g y₀ (k + 1)).p = -(S *ᵥ (H.pcgRun S g y₀ (k + 1)).r) +
    pcgBeta S (H.pcgRun S g y₀ k).r (H.pcgRun S g y₀ (k + 1)).r • (H.pcgRun S g y₀ k).p := by rfl

/-- Search-direction recurrence $p_{k+1} = -r_{k+1} + \beta(r_k, r_{k+1}) p_k$ for `cgRun`. -/
theorem cgRun_p_succ (k : ℕ) : (H.cgRun g y₀ (k + 1)).p = -(H.cgRun g y₀ (k + 1)).r +
    cgBeta (H.cgRun g y₀ k).r (H.cgRun g y₀ (k + 1)).r • (H.cgRun g y₀ k).p := by rfl

/-- Displacement $y_k - y_0 \in \mathrm{span}\{p_0, \dots, p_{k-1}\}$ for `Matrix.pcgRun`. -/
theorem pcgRun_y_sub_mem_span (k : ℕ) : (H.pcgRun S g y₀ k).y - y₀ ∈
    Submodule.span ℝ ((fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k) := by
  induction k with
  | zero => simp [pcgInit_def]
  | succ k ih =>
    have hmono := Submodule.span_mono (R := ℝ) (Set.image_mono
      (f := fun j ↦ (H.pcgRun S g y₀ j).p) (Set.Iio_subset_Iio (Nat.le_succ k)))
    rw [pcgRun_y_succ, add_sub_right_comm]
    exact Submodule.add_mem _ (hmono ih)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩))
end Invariants

/-- Vanishing of the residual $r_k = 0$ forces $p_k = 0$ in `Matrix.pcgRun`. -/
theorem pcgRun_p_eq_zero_of_r_eq_zero {H S : Matrix I I ℝ} {g y₀ : I → ℝ} {k : ℕ}
    (hr : (H.pcgRun S g y₀ k).r = 0) : (H.pcgRun S g y₀ k).p = 0 := by
  cases k with
  | zero => change -(S *ᵥ (H.pcgRun S g y₀ 0).r) = 0; rw [hr, mulVec_zero, neg_zero]
  | succ k => rw [pcgRun_p_succ, hr, pcgBeta_def, mulVec_zero, neg_zero, zero_dotProduct,
      zero_div, zero_smul, add_zero]

/-- Post-convergence stationarity of `Matrix.pcgRun` for all $m \ge k$ once $r_k = 0$. -/
theorem pcgRun_stationary_of_r_eq_zero {H S : Matrix I I ℝ} {g y₀ : I → ℝ} {k m : ℕ}
    (hr : (H.pcgRun S g y₀ k).r = 0) (hkm : k ≤ m) :
    (H.pcgRun S g y₀ m).y = (H.pcgRun S g y₀ k).y ∧
      (H.pcgRun S g y₀ m).r = 0 ∧ (H.pcgRun S g y₀ m).p = 0 := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨rfl, hr, pcgRun_p_eq_zero_of_r_eq_zero hr⟩
  | succ m _ ih =>
    rcases ih with ⟨hy, hrm, _⟩
    have hα : (H.pcgRun S g y₀ m).alpha H S = 0 := by
      rw [PCGState.alpha_def, hrm, mulVec_zero, zero_dotProduct, zero_div]
    have hy' : (H.pcgRun S g y₀ (m + 1)).y = (H.pcgRun S g y₀ k).y := by
      rw [pcgRun_y_succ, hα, zero_smul, add_zero, hy]
    have hr' : (H.pcgRun S g y₀ (m + 1)).r = 0 := by rw [pcgRun_r_eq, hy', ← pcgRun_r_eq, hr]
    exact ⟨hy', hr', pcgRun_p_eq_zero_of_r_eq_zero hr'⟩

/-- Post-convergence stationarity of `Matrix.cgRun` for all $m \ge k$ once $r_k = 0$. -/
theorem cgRun_stationary_of_r_eq_zero {H : Matrix I I ℝ} {g y₀ : I → ℝ} {k m : ℕ}
    (hr : (H.cgRun g y₀ k).r = 0) (hkm : k ≤ m) :
    (H.cgRun g y₀ m).y = (H.cgRun g y₀ k).y ∧
      (H.cgRun g y₀ m).r = 0 ∧ (H.cgRun g y₀ m).p = 0 := by
  classical
  have hr1 : (H.pcgRun 1 g y₀ k).r = 0 := by simpa only [pcgRun_one] using hr
  simpa only [pcgRun_one] using pcgRun_stationary_of_r_eq_zero hr1 hkm
end RecurrenceDefs

private lemma isSymm_of_posDef {I : Type*} {M : Matrix I I ℝ} (hM : M.PosDef) : M.IsSymm := by
  ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hM.isHermitian.eq i) j

section OrthogonalityAndPosDef
variable {I : Type*} [Fintype I] {H S : Matrix I I ℝ}
private lemma dotProduct_mulVec_symm {M : Matrix I I ℝ} (hM : M.IsSymm) (u v : I → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma dotProduct_mulVec_pos_of_posDef {M : Matrix I I ℝ} (hM : M.PosDef) {v : I → ℝ}
    (hv : v ≠ 0) : 0 < v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hv

private lemma dotProduct_eq_zero_of_mem_span {r w : I → ℝ} {s : Set (I → ℝ)}
    (hw : w ∈ Submodule.span ℝ s) (hs : ∀ v ∈ s, r ⬝ᵥ v = 0) : r ⬝ᵥ w = 0 := by
  let f : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ r ⬝ᵥ v, map_add' := dotProduct_add r,
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  exact (Submodule.span_le (p := LinearMap.ker f)).mpr hs hw

/-- **General active-curvature inductive orthogonality for `Matrix.pcgRun`** ($H^{\mathsf{T}} = H$,
$S \succ 0$, $\forall j < k,\, p_j^{\mathsf{T}} H p_j > 0$). -/
theorem pcgRun_orthog_of_pos_curv (hH : H.IsSymm) (hS : S.PosDef) (g y₀ : I → ℝ) {k : ℕ}
    (hcurv : ∀ j < k, 0 < (H.pcgRun S g y₀ j).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ j).p)) :
    (∀ i j, i < j → j ≤ k → (H.pcgRun S g y₀ i).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ j).r) = 0) ∧
    (∀ i j, i < j → j ≤ k → (H.pcgRun S g y₀ i).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ j).p) = 0) ∧
    (∀ j < k, (H.pcgRun S g y₀ k).r ⬝ᵥ (H.pcgRun S g y₀ j).p = 0) ∧
    (H.pcgRun S g y₀ k).r ⬝ᵥ (H.pcgRun S g y₀ k).p =
      -((H.pcgRun S g y₀ k).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ k).r)) := by
  have hS_symm : S.IsSymm := isSymm_of_posDef hS
  induction k with
  | zero =>
    exact ⟨fun _ _ hij hj0 ↦ by omega, fun _ _ hij hj0 ↦ by omega, fun _ hj0 ↦ by omega,
      by simp [pcgInit_def]⟩
  | succ k ih =>
    rcases ih (fun j hj ↦ hcurv j (Nat.lt_succ_of_lt hj)) with ⟨hrS, hpH, hrp, halign⟩
    have hpos_all : ∀ j ≤ k, 0 < (H.pcgRun S g y₀ j).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ j).r) ∧
        0 < (H.pcgRun S g y₀ j).alpha H S := fun j hj ↦ by
      have hpj_curv := hcurv j (Nat.lt_succ_of_le hj)
      have hrSj := dotProduct_mulVec_pos_of_posDef hS fun hr0 ↦ lt_irrefl (0 : ℝ) <| by
        rw [pcgRun_p_eq_zero_of_r_eq_zero hr0, zero_dotProduct] at hpj_curv; exact hpj_curv
      exact ⟨hrSj, div_pos hrSj hpj_curv⟩
    have hrp_succ : ∀ j < k + 1, (H.pcgRun S g y₀ (k + 1)).r ⬝ᵥ (H.pcgRun S g y₀ j).p = 0 := by
      intro j hj
      rw [pcgRun_r_succ, add_dotProduct, smul_dotProduct, smul_eq_mul,
        dotProduct_comm (H *ᵥ (H.pcgRun S g y₀ k).p) (H.pcgRun S g y₀ j).p]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | heq
      · rw [hrp j hjk, hpH j k hjk le_rfl, mul_zero, add_zero]
      · subst j; have hpk_curv := hcurv k (Nat.lt_succ_self k)
        rw [halign, PCGState.alpha_def, div_mul_cancel₀ _ hpk_curv.ne', neg_add_cancel]
    have hrS_succ : ∀ i j, i < j → j ≤ k + 1 →
        (H.pcgRun S g y₀ i).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ j).r) = 0 := by
      intro i j hij hjle
      rcases lt_or_eq_of_le hjle with hjk | heq
      · exact hrS i j hij (Nat.le_of_lt_succ hjk)
      · subst j; rw [dotProduct_mulVec_symm hS_symm]
        cases i with
        | zero =>
          have h0 : S *ᵥ (H.pcgRun S g y₀ 0).r = -(H.pcgRun S g y₀ 0).p := by simp [pcgInit_def]
          rw [h0, dotProduct_neg, hrp_succ 0 (Nat.succ_pos k), neg_zero]
        | succ m =>
          have hSm : S *ᵥ (H.pcgRun S g y₀ (m + 1)).r = -(H.pcgRun S g y₀ (m + 1)).p +
              pcgBeta S (H.pcgRun S g y₀ m).r (H.pcgRun S g y₀ (m + 1)).r •
                (H.pcgRun S g y₀ m).p := by rw [pcgRun_p_succ]; abel
          rw [hSm, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul,
            hrp_succ (m + 1) hij, hrp_succ m (Nat.lt_trans (Nat.lt_succ_self m) hij),
            neg_zero, mul_zero, add_zero]
    have halign_succ : (H.pcgRun S g y₀ (k + 1)).r ⬝ᵥ (H.pcgRun S g y₀ (k + 1)).p =
        -((H.pcgRun S g y₀ (k + 1)).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ (k + 1)).r)) := by
      rw [pcgRun_p_succ, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul,
        hrp_succ k (Nat.lt_succ_self k), mul_zero, add_zero]
    have hpH_succ : ∀ i j, i < j → j ≤ k + 1 →
        (H.pcgRun S g y₀ i).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ j).p) = 0 := by
      intro i j hij hjle
      rcases lt_or_eq_of_le hjle with hjk | heq
      · exact hpH i j hij (Nat.le_of_lt_succ hjk)
      · subst j
        have hi_le : i ≤ k := Nat.le_of_lt_succ hij
        have ⟨hrSi, hαi⟩ := hpos_all i hi_le
        have hHpi : H *ᵥ (H.pcgRun S g y₀ i).p = ((H.pcgRun S g y₀ i).alpha H S)⁻¹ •
            ((H.pcgRun S g y₀ (i + 1)).r - (H.pcgRun S g y₀ i).r) := by
          rw [pcgRun_r_succ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hαi.ne', one_smul]
        rw [dotProduct_mulVec_symm hH, pcgRun_p_succ, add_dotProduct, smul_dotProduct, smul_eq_mul,
          dotProduct_mulVec_symm hH (H.pcgRun S g y₀ k).p _, neg_dotProduct,
          dotProduct_comm (S *ᵥ _) _, hHpi, smul_dotProduct, sub_dotProduct, smul_eq_mul]
        rcases lt_or_eq_of_le hi_le with hik | rfl
        · rw [hrS_succ (i + 1) (k + 1) (Nat.succ_lt_succ hik) le_rfl,
            hrS_succ i (k + 1) hij le_rfl, hpH i k hik le_rfl]; ring
        · have hpk_curv := hcurv i (Nat.lt_succ_self i)
          rw [hrS_succ i (i + 1) (Nat.lt_succ_self i) le_rfl, sub_zero,
            dotProduct_mulVec_symm hS_symm (H.pcgRun S g y₀ (i + 1)).r _, PCGState.alpha_def,
            pcgBeta_def, inv_div]
          field_simp [hrSi.ne', hpk_curv.ne']; ring
    exact ⟨hrS_succ, hpH_succ, hrp_succ, halign_succ⟩

/-- Unpreconditioned CG specialization of `Matrix.pcgRun_orthog_of_pos_curv` (no `[DecidableEq I]`).
-/
theorem cgRun_orthog_of_pos_curv (hH : H.IsSymm) (g y₀ : I → ℝ) {k : ℕ}
    (hcurv : ∀ j < k, 0 < (H.cgRun g y₀ j).p ⬝ᵥ (H *ᵥ (H.cgRun g y₀ j).p)) :
    (∀ i j, i < j → j ≤ k → (H.cgRun g y₀ i).r ⬝ᵥ (H.cgRun g y₀ j).r = 0) ∧
    (∀ i j, i < j → j ≤ k → (H.cgRun g y₀ i).p ⬝ᵥ (H *ᵥ (H.cgRun g y₀ j).p) = 0) ∧
    (∀ j < k, (H.cgRun g y₀ k).r ⬝ᵥ (H.cgRun g y₀ j).p = 0) ∧
    (H.cgRun g y₀ k).r ⬝ᵥ (H.cgRun g y₀ k).p = -((H.cgRun g y₀ k).r ⬝ᵥ (H.cgRun g y₀ k).r) := by
  classical
  simpa only [pcgRun_one, one_mulVec] using pcgRun_orthog_of_pos_curv hH Matrix.PosDef.one g y₀
    (k := k) (by simpa only [pcgRun_one] using hcurv)

/-- Active-curvature identity $g^{\mathsf{T}} y_k = -y_k^{\mathsf{T}} H y_k$ for `pcgRun` at
$y_0 = 0$. -/
theorem pcgRun_dotProduct_grad_eq_neg_quad_of_pos_curv (hH : H.IsSymm) (hS : S.PosDef) (g : I → ℝ)
    {k : ℕ} (hcurv : ∀ j < k, 0 < (H.pcgRun S g 0 j).p ⬝ᵥ (H *ᵥ (H.pcgRun S g 0 j).p)) :
    g ⬝ᵥ (H.pcgRun S g 0 k).y = -((H.pcgRun S g 0 k).y ⬝ᵥ (H *ᵥ (H.pcgRun S g 0 k).y)) := by
  have hy_mem : (H.pcgRun S g 0 k).y ∈
      Submodule.span ℝ ((fun j ↦ (H.pcgRun S g 0 j).p) '' Set.Iio k) := by
    simpa using pcgRun_y_sub_mem_span H S g 0 k
  have hry := dotProduct_eq_zero_of_mem_span hy_mem (by
    rintro _ ⟨j, hj, rfl⟩; exact (pcgRun_orthog_of_pos_curv hH hS g 0 hcurv).2.2.1 j hj)
  rw [pcgRun_r_eq, add_dotProduct, dotProduct_comm (H *ᵥ _) _] at hry; linarith

/-- Active-curvature identity $g^{\mathsf{T}} y_k = -y_k^{\mathsf{T}} H y_k$ for `cgRun` at
$y_0 = 0$. -/
theorem cgRun_dotProduct_grad_eq_neg_quad_of_pos_curv (hH : H.IsSymm) (g : I → ℝ) {k : ℕ}
    (hcurv : ∀ j < k, 0 < (H.cgRun g 0 j).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 j).p)) :
    g ⬝ᵥ (H.cgRun g 0 k).y = -((H.cgRun g 0 k).y ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).y)) := by
  classical
  simpa only [pcgRun_one] using pcgRun_dotProduct_grad_eq_neg_quad_of_pos_curv hH
    Matrix.PosDef.one g (by simpa only [pcgRun_one] using hcurv)

/-- **Active-step positivity for `Matrix.pcgRun`** ($H \succ 0$, $S \succ 0$, $r_k \ne 0$). -/
theorem pcgRun_pos_of_r_ne_zero (hH : H.PosDef) (hS : S.PosDef) {g y₀ : I → ℝ} {k : ℕ}
    (hr : (H.pcgRun S g y₀ k).r ≠ 0) :
    (H.pcgRun S g y₀ k).p ≠ 0 ∧ 0 < (H.pcgRun S g y₀ k).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ k).r) ∧
      0 < (H.pcgRun S g y₀ k).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ k).p) ∧
      0 < (H.pcgRun S g y₀ k).alpha H S := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hcurv : ∀ j < k, 0 < (H.pcgRun S g y₀ j).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ j).p) := fun j hj ↦
      (ih j hj fun hr0 ↦ hr (pcgRun_stationary_of_r_eq_zero hr0 hj.le).2.1).2.2.1
    have halign := (pcgRun_orthog_of_pos_curv (isSymm_of_posDef hH) hS g y₀ hcurv).2.2.2
    have hrS := dotProduct_mulVec_pos_of_posDef hS hr
    have hpk : (H.pcgRun S g y₀ k).p ≠ 0 := fun hp0 ↦ by
      rw [hp0, dotProduct_zero] at halign; linarith
    have hpH := dotProduct_mulVec_pos_of_posDef hH hpk
    exact ⟨hpk, hrS, hpH, div_pos hrS hpH⟩

/-- **Unconditional bi-orthogonality, $H$-conjugacy, and alignment for `Matrix.pcgRun`**. -/
theorem pcgRun_orthog (hH : H.PosDef) (hS : S.PosDef) (g y₀ : I → ℝ) (k : ℕ) :
    (∀ i j, i < j → j ≤ k → (H.pcgRun S g y₀ i).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ j).r) = 0) ∧
    (∀ i j, i < j → j ≤ k → (H.pcgRun S g y₀ i).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ j).p) = 0) ∧
    (∀ j < k, (H.pcgRun S g y₀ k).r ⬝ᵥ (H.pcgRun S g y₀ j).p = 0) ∧
    (H.pcgRun S g y₀ k).r ⬝ᵥ (H.pcgRun S g y₀ k).p =
      -((H.pcgRun S g y₀ k).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ k).r)) := by
  classical
  by_cases hall : ∀ j < k, (H.pcgRun S g y₀ j).r ≠ 0
  · exact pcgRun_orthog_of_pos_curv (isSymm_of_posDef hH) hS g y₀
      fun j hj ↦ (pcgRun_pos_of_r_ne_zero hH hS (hall j hj)).2.2.1
  · push Not at hall; let k₀ := Nat.find hall
    have hk₀_lt : k₀ < k := (Nat.find_spec hall).1
    have hrk₀ : (H.pcgRun S g y₀ k₀).r = 0 := (Nat.find_spec hall).2
    have hcurv₀ : ∀ j < k₀, 0 < (H.pcgRun S g y₀ j).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ j).p) :=
      fun j hj ↦ (pcgRun_pos_of_r_ne_zero hH hS fun h0 ↦
        Nat.find_min hall hj ⟨Nat.lt_trans hj hk₀_lt, h0⟩).2.2.1
    rcases pcgRun_orthog_of_pos_curv (isSymm_of_posDef hH) hS g y₀ hcurv₀ with ⟨hrS₀, hpH₀, _, _⟩
    have hstat_k := pcgRun_stationary_of_r_eq_zero hrk₀ hk₀_lt.le
    refine ⟨fun i j hij _ ↦ ?_, fun i j hij _ ↦ ?_, fun j _ ↦ ?_, ?_⟩
    · by_cases hjk₀ : j ≤ k₀
      · exact hrS₀ i j hij hjk₀
      · rw [(pcgRun_stationary_of_r_eq_zero hrk₀ (Nat.le_of_not_ge hjk₀)).2.1, mulVec_zero,
          dotProduct_zero]
    · by_cases hjk₀ : j ≤ k₀
      · exact hpH₀ i j hij hjk₀
      · rw [(pcgRun_stationary_of_r_eq_zero hrk₀ (Nat.le_of_not_ge hjk₀)).2.2, mulVec_zero,
          dotProduct_zero]
    · rw [hstat_k.2.1, zero_dotProduct]
    · rw [hstat_k.2.1, zero_dotProduct, zero_dotProduct, neg_zero]

private lemma pcgRun_p_dotProduct_mulVec_eq_zero (hH : H.PosDef) (hS : S.PosDef) (g y₀ : I → ℝ)
    {i j : ℕ} (hij : i ≠ j) : (H.pcgRun S g y₀ i).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ j).p) = 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (pcgRun_orthog hH hS g y₀ j).2.1 i j hlt le_rfl
  · exact absurd rfl hij
  · rw [dotProduct_mulVec_symm (isSymm_of_posDef hH)]
    exact (pcgRun_orthog hH hS g y₀ i).2.1 j i hgt le_rfl

/-- Equivalent step-size formula $\alpha_k = -(p_k^{\mathsf{T}} r_k) / (p_k^{\mathsf{T}} H p_k)$. -/
theorem pcgRun_alpha_eq_neg_dotProduct_div (hH : H.PosDef) (hS : S.PosDef) (g y₀ : I → ℝ) (k : ℕ) :
    (H.pcgRun S g y₀ k).alpha H S = -((H.pcgRun S g y₀ k).p ⬝ᵥ (H.pcgRun S g y₀ k).r) /
      ((H.pcgRun S g y₀ k).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ k).p)) := by
  rw [PCGState.alpha_def, dotProduct_comm (H.pcgRun S g y₀ k).p (H.pcgRun S g y₀ k).r,
    (pcgRun_orthog hH hS g y₀ k).2.2.2, neg_neg]

private lemma pcgRun_qpObj_lineSearch_sub (hH : H.PosDef) (hS : S.PosDef) {g y₀ : I → ℝ} {k : ℕ}
    (hr : (H.pcgRun S g y₀ k).r ≠ 0) (α : ℝ) :
    Optimization.qpObj H g ((H.pcgRun S g y₀ k).y + α • (H.pcgRun S g y₀ k).p) -
      Optimization.qpObj H g (H.pcgRun S g y₀ (k + 1)).y =
      (1 / 2 : ℝ) * ((H.pcgRun S g y₀ k).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ k).p)) *
        (α - (H.pcgRun S g y₀ k).alpha H S) ^ 2 := by
  have hsymm := isSymm_of_posDef hH; have hpH := (pcgRun_pos_of_r_ne_zero hH hS hr).2.2.1
  rw [pcgRun_y_succ, Optimization.qpObj_add hsymm, Optimization.qpObj_add hsymm, ← pcgRun_r_eq,
    dotProduct_smul, dotProduct_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_smul,
    smul_dotProduct, dotProduct_smul, (pcgRun_orthog hH hS g y₀ k).2.2.2]
  simp only [smul_eq_mul]; rw [PCGState.alpha_def]; field_simp [hpH.ne']; ring

/-- Strict 1D line-search optimality: $\alpha \ne \alpha_k$ gives
$C(y_{k+1}) < C(y_k + \alpha p_k)$. -/
theorem qpObj_pcgRun_succ_lt_lineSearch (hH : H.PosDef) (hS : S.PosDef) {g y₀ : I → ℝ} {k : ℕ}
    (hr : (H.pcgRun S g y₀ k).r ≠ 0) {α : ℝ} (hα : α ≠ (H.pcgRun S g y₀ k).alpha H S) :
    Optimization.qpObj H g (H.pcgRun S g y₀ (k + 1)).y <
      Optimization.qpObj H g ((H.pcgRun S g y₀ k).y + α • (H.pcgRun S g y₀ k).p) := by
  have hpH := (pcgRun_pos_of_r_ne_zero hH hS hr).2.2.1
  have hpos : 0 < (1 / 2 : ℝ) * ((H.pcgRun S g y₀ k).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ k).p)) *
      (α - (H.pcgRun S g y₀ k).alpha H S) ^ 2 :=
    mul_pos (mul_pos (by norm_num) hpH) (sq_pos_of_ne_zero (sub_ne_zero.mpr hα))
  linarith [pcgRun_qpObj_lineSearch_sub hH hS hr α]

/-- Unique global 1D line-search minimizer of $\alpha \mapsto C(y_k + \alpha p_k)$ at $\alpha_k$. -/
theorem existsUnique_isMinOn_qpObj_pcgRun_lineSearch (hH : H.PosDef) (hS : S.PosDef)
    {g y₀ : I → ℝ} {k : ℕ} (hr : (H.pcgRun S g y₀ k).r ≠ 0) :
    IsMinOn (fun α : ℝ ↦
        Optimization.qpObj H g ((H.pcgRun S g y₀ k).y + α • (H.pcgRun S g y₀ k).p))
      Set.univ ((H.pcgRun S g y₀ k).alpha H S) ∧
    ∀ α : ℝ, IsMinOn (fun t : ℝ ↦
        Optimization.qpObj H g ((H.pcgRun S g y₀ k).y + t • (H.pcgRun S g y₀ k).p))
      Set.univ α → α = (H.pcgRun S g y₀ k).alpha H S := by
  have hpH := (pcgRun_pos_of_r_ne_zero hH hS hr).2.2.1
  have hmin : IsMinOn (fun α : ℝ ↦
      Optimization.qpObj H g ((H.pcgRun S g y₀ k).y + α • (H.pcgRun S g y₀ k).p))
      Set.univ ((H.pcgRun S g y₀ k).alpha H S) := fun α _ ↦ by
    change Optimization.qpObj H g (H.pcgRun S g y₀ (k + 1)).y ≤ _
    have hnn : 0 ≤ (1 / 2 : ℝ) * ((H.pcgRun S g y₀ k).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ k).p)) *
        (α - (H.pcgRun S g y₀ k).alpha H S) ^ 2 := by positivity
    linarith [pcgRun_qpObj_lineSearch_sub hH hS hr α]
  refine ⟨hmin, fun α hαmin ↦ ?_⟩; by_contra hne
  have hle : Optimization.qpObj H g ((H.pcgRun S g y₀ k).y + α • (H.pcgRun S g y₀ k).p) ≤
      Optimization.qpObj H g (H.pcgRun S g y₀ (k + 1)).y :=
    hαmin (Set.mem_univ ((H.pcgRun S g y₀ k).alpha H S))
  linarith [qpObj_pcgRun_succ_lt_lineSearch hH hS hr hne]
end OrthogonalityAndPosDef

section VariationalAndDescent
private lemma apply_mem_krylovSubspace_succ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) (v : V) {u : V} {k : ℕ} (hu : u ∈ Module.End.krylovSubspace f v k) :
    f u ∈ Module.End.krylovSubspace f v (k + 1) := by
  have hle : Module.End.krylovSubspace f v k ≤
      (Module.End.krylovSubspace f v (k + 1)).comap f := by
    rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨m, hm, rfl⟩
    change f ((f ^ m) v) ∈ Module.End.krylovSubspace f v (k + 1)
    rw [← mul_apply_eq_comp, ← pow_succ']
    exact Module.End.pow_apply_mem_krylovSubspace f v (Nat.succ_lt_succ hm)
  exact hle hu

private lemma krylovSubspace_finrank_le_gen {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Module.End ℝ V) (v : V) (k : ℕ) :
    Module.finrank ℝ (Module.End.krylovSubspace f v k) ≤ k := by
  classical
  let s : Finset V := (Finset.range k).image (fun j : ℕ ↦ (f ^ j) v)
  have himg : ((fun j : ℕ ↦ (f ^ j) v) '' Set.Iio k) = (s : Set V) := by
    ext x; simp [s, Set.mem_Iio]
  rw [Module.End.krylovSubspace_def, himg]; refine (finrank_span_le_card (s : Set V)).trans ?_
  rw [Finset.toFinset_coe]; exact Finset.card_image_le.trans (Finset.card_range k).le

section NoDecidableEq
variable {I : Type*} [Fintype I] {H S : Matrix I I ℝ}
private lemma sr_and_p_mem_krylovSubspace (H S : Matrix I I ℝ) (g y₀ : I → ℝ) :
    ∀ j : ℕ, S *ᵥ (H.pcgRun S g y₀ j).r ∈
        Module.End.krylovSubspace (S * H).mulVecLin (S *ᵥ (H.pcgInit S g y₀).r) (j + 1) ∧
      (H.pcgRun S g y₀ j).p ∈
        Module.End.krylovSubspace (S * H).mulVecLin (S *ᵥ (H.pcgInit S g y₀).r) (j + 1)
  | 0 => by
    have h0 := Module.End.mem_krylovSubspace_self (f := (S * H).mulVecLin)
      (v := S *ᵥ (H.pcgInit S g y₀).r) (Nat.le_refl 1)
    exact ⟨h0, by rw [pcgRun_zero, pcgInit_p, ← pcgInit_r]; exact Submodule.neg_mem _ h0⟩
  | j + 1 => by
    rcases sr_and_p_mem_krylovSubspace H S g y₀ j with ⟨hsr, hp⟩
    have hmono := Module.End.krylovSubspace_mono (S * H).mulVecLin
      (S *ᵥ (H.pcgInit S g y₀).r) (Nat.le_succ (j + 1))
    have hSHp := apply_mem_krylovSubspace_succ (S * H).mulVecLin (S *ᵥ (H.pcgInit S g y₀).r) hp
    have hsr_next : S *ᵥ (H.pcgRun S g y₀ (j + 1)).r ∈
        Module.End.krylovSubspace (S * H).mulVecLin (S *ᵥ (H.pcgInit S g y₀).r) (j + 2) := by
      rw [pcgRun_r_succ, mulVec_add, mulVec_smul, mulVec_mulVec]
      exact Submodule.add_mem _ (hmono hsr) (Submodule.smul_mem _ _ hSHp)
    refine ⟨hsr_next, ?_⟩; rw [pcgRun_p_succ]
    exact Submodule.add_mem _ (Submodule.neg_mem _ hsr_next) (Submodule.smul_mem _ _ (hmono hp))

private lemma span_pcgRun_p_eq_krylovSubspace_of_r_ne_zero (hH : H.PosDef) (hS : S.PosDef)
    {g y₀ : I → ℝ} {k : ℕ} (hall : ∀ j < k, (H.pcgRun S g y₀ j).r ≠ 0) :
    Submodule.span ℝ ((fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k) =
      Module.End.krylovSubspace (S * H).mulVecLin (S *ᵥ (H.pcgInit S g y₀).r) k := by
  have hle : Submodule.span ℝ ((fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k) ≤
      Module.End.krylovSubspace (S * H).mulVecLin (S *ᵥ (H.pcgInit S g y₀).r) k := by
    rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
    exact Module.End.krylovSubspace_mono _ _ (Nat.succ_le_of_lt hj)
      (sr_and_p_mem_krylovSubspace H S g y₀ j).2
  let pFam : Fin k → (I → ℝ) := fun i ↦ (H.pcgRun S g y₀ i.val).p
  have hli : LinearIndependent ℝ pFam := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hdot := congrArg (fun v ↦ v ⬝ᵥ (H *ᵥ pFam i)) hc
    rw [sum_dotProduct, zero_dotProduct, Finset.sum_eq_single i
      (fun j _ hji ↦ by
        rw [smul_dotProduct, smul_eq_mul,
          pcgRun_p_dotProduct_mulVec_eq_zero hH hS g y₀ (Fin.val_ne_of_ne hji), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), smul_dotProduct, smul_eq_mul] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right
      (pcgRun_pos_of_r_ne_zero hH hS (hall i.val i.isLt)).2.2.1.ne'
  have hrange : Set.range pFam = (fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k := by
    ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_Iio, pFam]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, hx⟩⟩
  have hfin_eq : Module.finrank ℝ
      (Submodule.span ℝ ((fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k)) = k := by
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  exact Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle)
      ((krylovSubspace_finrank_le_gen _ _ k).trans hfin_eq.symm.le))

/-- **Krylov subspace span equality for `Matrix.pcgRun`**: when $H \succ 0$ and $S \succ 0$,
$\mathrm{span}\{p_0, \dots, p_{k-1}\} = \mathcal{K}_k(S H, S r_0)$ for every $k \in \mathbb{N}$. -/
theorem span_pcgRun_p_eq_krylovSubspace (hH : H.PosDef) (hS : S.PosDef) (g y₀ : I → ℝ) (k : ℕ) :
    Submodule.span ℝ ((fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k) =
      Module.End.krylovSubspace (S * H).mulVecLin (S *ᵥ (H.pcgInit S g y₀).r) k := by
  classical
  by_cases hall : ∀ j < k, (H.pcgRun S g y₀ j).r ≠ 0
  · exact span_pcgRun_p_eq_krylovSubspace_of_r_ne_zero hH hS hall
  · push Not at hall; let k₀ := Nat.find hall
    have hk₀_lt : k₀ < k := (Nat.find_spec hall).1
    have hrk₀ : (H.pcgRun S g y₀ k₀).r = 0 := (Nat.find_spec hall).2
    have hall₀ : ∀ j < k₀, (H.pcgRun S g y₀ j).r ≠ 0 := fun j hj h0 ↦
      Nat.find_min hall hj ⟨Nat.lt_trans hj hk₀_lt, h0⟩
    have hspan_eq_k₀ : Submodule.span ℝ ((fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k) =
        Submodule.span ℝ ((fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k₀) := by
      refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hk₀_lt.le)))
      rw [Submodule.span_le]; rintro _ ⟨j, _, rfl⟩
      by_cases hjk₀ : j < k₀
      · exact Submodule.subset_span ⟨j, hjk₀, rfl⟩
      · dsimp only; rw [(pcgRun_stationary_of_r_eq_zero hrk₀ (Nat.le_of_not_lt hjk₀)).2.2]
        exact Submodule.zero_mem _
    rcases eq_or_ne k₀ 0 with hk₀0 | hk₀_pos
    · have hr0 : (H.pcgInit S g y₀).r = 0 := by simpa [hk₀0] using hrk₀
      rw [hspan_eq_k₀, hk₀0, hr0, mulVec_zero, Module.End.krylovSubspace_zero_right]; simp
    · have hk₀1 : 1 ≤ k₀ := Nat.pos_of_ne_zero hk₀_pos
      have hspan₀ := span_pcgRun_p_eq_krylovSubspace_of_r_ne_zero hH hS hall₀
      have hinv : (Module.End.krylovSubspace (S * H).mulVecLin
          (S *ᵥ (H.pcgInit S g y₀).r) k₀).map (S * H).mulVecLin ≤
          Module.End.krylovSubspace (S * H).mulVecLin (S *ᵥ (H.pcgInit S g y₀).r) k₀ := by
        rw [← hspan₀, Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        have hαj := (pcgRun_pos_of_r_ne_zero hH hS (hall₀ j hj)).2.2.2
        have hSHp : (S * H).mulVecLin (H.pcgRun S g y₀ j).p = ((H.pcgRun S g y₀ j).alpha H S)⁻¹ •
            (S *ᵥ (H.pcgRun S g y₀ (j + 1)).r - S *ᵥ (H.pcgRun S g y₀ j).r) := by
          rw [mulVecLin_apply, ← mulVec_mulVec, pcgRun_r_succ, mulVec_add, mulVec_smul,
            add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hαj.ne', one_smul]
        rw [hspan₀, hSHp]
        have hsr_j := Module.End.krylovSubspace_mono _ _ (Nat.succ_le_of_lt hj)
          (sr_and_p_mem_krylovSubspace H S g y₀ j).1
        have hsr_j1 : S *ᵥ (H.pcgRun S g y₀ (j + 1)).r ∈
            Module.End.krylovSubspace (S * H).mulVecLin (S *ᵥ (H.pcgInit S g y₀).r) k₀ := by
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hlt | heq
          · exact Module.End.krylovSubspace_mono _ _ (Nat.succ_le_of_lt hlt)
              (sr_and_p_mem_krylovSubspace H S g y₀ (j + 1)).1
          · rw [show j + 1 = k₀ from heq, hrk₀, mulVec_zero]; exact Submodule.zero_mem _
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hsr_j1 hsr_j)
      rw [hspan_eq_k₀, hspan₀, Module.End.krylovSubspace_eq_of_succ_eq
        ((Module.End.krylovSubspace_succ_eq_self_iff hk₀1).mpr hinv) hk₀_lt.le]

/-- **Krylov subspace span equality for `Matrix.cgRun`** ($H \succ 0$). -/
theorem span_cgRun_p_eq_krylovSubspace (hH : H.PosDef) (g y₀ : I → ℝ) (k : ℕ) :
    Submodule.span ℝ ((fun j ↦ (H.cgRun g y₀ j).p) '' Set.Iio k) =
      Module.End.krylovSubspace H.mulVecLin (H.cgInit g y₀).r k := by
  classical
  simpa only [pcgRun_one, Matrix.one_mul, one_mulVec, pcgInit_one] using
    span_pcgRun_p_eq_krylovSubspace hH Matrix.PosDef.one g y₀ k

private lemma qpObj_sub_pcgRun_eq (hH : H.PosDef) (hS : S.PosDef) {g y₀ y : I → ℝ} {k : ℕ}
    (hy : y - y₀ ∈ Submodule.span ℝ ((fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k)) :
    Optimization.qpObj H g y - Optimization.qpObj H g (H.pcgRun S g y₀ k).y =
      (1 / 2 : ℝ) * ((y - (H.pcgRun S g y₀ k).y) ⬝ᵥ (H *ᵥ (y - (H.pcgRun S g y₀ k).y))) := by
  have hdiff : y - (H.pcgRun S g y₀ k).y ∈
      Submodule.span ℝ ((fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k) := by
    rw [show y - (H.pcgRun S g y₀ k).y = (y - y₀) - ((H.pcgRun S g y₀ k).y - y₀) by abel]
    exact Submodule.sub_mem _ hy (pcgRun_y_sub_mem_span H S g y₀ k)
  have horth := dotProduct_eq_zero_of_mem_span hdiff
    (by rintro _ ⟨j, hj, rfl⟩; exact (pcgRun_orthog hH hS g y₀ k).2.2.1 j hj)
  rw [Optimization.qpObj_sub_eq (isSymm_of_posDef hH), ← pcgRun_r_eq, horth, zero_add]

/-- **Expanding-subspace unique quadratic optimality of `Matrix.pcgRun`**. -/
theorem existsUnique_isMinOn_affineSpan_pcgRun (hH : H.PosDef) (hS : S.PosDef) (g y₀ : I → ℝ)
    (k : ℕ) :
    let W := {y : I → ℝ | y - y₀ ∈ Submodule.span ℝ ((fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k)}
    (H.pcgRun S g y₀ k).y ∈ W ∧ IsMinOn (Optimization.qpObj H g) W (H.pcgRun S g y₀ k).y ∧
      ∀ y ∈ W, IsMinOn (Optimization.qpObj H g) W y → y = (H.pcgRun S g y₀ k).y := by
  intro W; have hmem : (H.pcgRun S g y₀ k).y ∈ W := pcgRun_y_sub_mem_span H S g y₀ k
  have hmin : IsMinOn (Optimization.qpObj H g) W (H.pcgRun S g y₀ k).y := fun y hy ↦ by
    change Optimization.qpObj H g (H.pcgRun S g y₀ k).y ≤ Optimization.qpObj H g y
    have hnn : 0 ≤ (y - (H.pcgRun S g y₀ k).y) ⬝ᵥ (H *ᵥ (y - (H.pcgRun S g y₀ k).y)) := by
      simpa using hH.posSemidef.dotProduct_mulVec_nonneg (y - (H.pcgRun S g y₀ k).y)
    linarith [qpObj_sub_pcgRun_eq hH hS hy]
  refine ⟨hmem, hmin, fun y hy hy_min ↦ ?_⟩; by_contra hne
  have hpos := dotProduct_mulVec_pos_of_posDef hH (sub_ne_zero.mpr hne)
  have hle : Optimization.qpObj H g y ≤ Optimization.qpObj H g (H.pcgRun S g y₀ k).y := hy_min hmem
  linarith [qpObj_sub_pcgRun_eq hH hS hy]

/-- Exact one-step quadratic decrease formula for `Matrix.pcgRun` when $r_k \ne 0$. -/
theorem qpObj_pcgRun_succ_eq (hH : H.PosDef) (hS : S.PosDef) {g y₀ : I → ℝ} {k : ℕ}
    (hr : (H.pcgRun S g y₀ k).r ≠ 0) :
    Optimization.qpObj H g (H.pcgRun S g y₀ (k + 1)).y =
      Optimization.qpObj H g (H.pcgRun S g y₀ k).y -
        (1 / 2 : ℝ) * ((H.pcgRun S g y₀ k).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ k).r)) ^ 2 /
          ((H.pcgRun S g y₀ k).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ k).p)) := by
  have hsub := pcgRun_qpObj_lineSearch_sub hH hS hr 0
  rw [zero_smul, add_zero, zero_sub, neg_sq, PCGState.alpha_def, div_pow] at hsub
  have hpH := (pcgRun_pos_of_r_ne_zero hH hS hr).2.2.1
  have hsimp : (1 / 2 : ℝ) * ((H.pcgRun S g y₀ k).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ k).p)) *
      (((H.pcgRun S g y₀ k).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ k).r)) ^ 2 /
        ((H.pcgRun S g y₀ k).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ k).p)) ^ 2) =
      (1 / 2 : ℝ) * ((H.pcgRun S g y₀ k).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ k).r)) ^ 2 /
        ((H.pcgRun S g y₀ k).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ k).p)) := by field_simp [hpH.ne']
  linarith

/-- Strict one-step quadratic cost reduction $C(y_{k+1}) < C(y_k)$ for `pcgRun` when $r_k \ne 0$. -/
theorem qpObj_pcgRun_succ_lt_of_r_ne_zero (hH : H.PosDef) (hS : S.PosDef) {g y₀ : I → ℝ} {k : ℕ}
    (hr : (H.pcgRun S g y₀ k).r ≠ 0) :
    Optimization.qpObj H g (H.pcgRun S g y₀ (k + 1)).y <
      Optimization.qpObj H g (H.pcgRun S g y₀ k).y := by
  rcases pcgRun_pos_of_r_ne_zero hH hS hr with ⟨_, hrS, hpH, _⟩
  rw [qpObj_pcgRun_succ_eq hH hS hr]
  have hpos : 0 < (1 / 2 : ℝ) * ((H.pcgRun S g y₀ k).r ⬝ᵥ (S *ᵥ (H.pcgRun S g y₀ k).r)) ^ 2 /
      ((H.pcgRun S g y₀ k).p ⬝ᵥ (H *ᵥ (H.pcgRun S g y₀ k).p)) := by positivity
  linarith

/-- Monotone non-increase of `Optimization.qpObj H g` along `Matrix.pcgRun`. -/
theorem antitone_qpObj_pcgRun (hH : H.PosDef) (hS : S.PosDef) (g y₀ : I → ℝ) :
    Antitone (fun k : ℕ ↦ Optimization.qpObj H g (H.pcgRun S g y₀ k).y) :=
  antitone_nat_of_succ_le fun k ↦ by
    by_cases hr : (H.pcgRun S g y₀ k).r = 0
    · rw [(pcgRun_stationary_of_r_eq_zero hr (Nat.le_succ k)).1]
    · exact (qpObj_pcgRun_succ_lt_of_r_ne_zero hH hS hr).le

/-- **Zero-initial-point identity $g^{\mathsf{T}} y_k = -y_k^{\mathsf{T}} H y_k$ for `pcgRun`**. -/
theorem pcgRun_dotProduct_grad_eq_neg_quad (hH : H.PosDef) (hS : S.PosDef) (g : I → ℝ) (k : ℕ) :
    g ⬝ᵥ (H.pcgRun S g 0 k).y = -((H.pcgRun S g 0 k).y ⬝ᵥ (H *ᵥ (H.pcgRun S g 0 k).y)) := by
  have hy_mem : (H.pcgRun S g 0 k).y ∈
      Submodule.span ℝ ((fun j ↦ (H.pcgRun S g 0 j).p) '' Set.Iio k) := by
    simpa using pcgRun_y_sub_mem_span H S g 0 k
  have hry := dotProduct_eq_zero_of_mem_span hy_mem
    (by rintro _ ⟨j, hj, rfl⟩; exact (pcgRun_orthog hH hS g 0 k).2.2.1 j hj)
  rw [pcgRun_r_eq, add_dotProduct, dotProduct_comm (H *ᵥ _) _] at hry; linarith

/-- **Zero-initial-point identity $g^{\mathsf{T}} y_k = -y_k^{\mathsf{T}} H y_k$ for `cgRun`**. -/
theorem cgRun_dotProduct_grad_eq_neg_quad (hH : H.PosDef) (g : I → ℝ) (k : ℕ) :
    g ⬝ᵥ (H.cgRun g 0 k).y = -((H.cgRun g 0 k).y ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).y)) := by
  classical
  simpa only [pcgRun_one] using pcgRun_dotProduct_grad_eq_neg_quad hH Matrix.PosDef.one g k

private lemma qpObj_pcgRun_zero_init_eq (hH : H.PosDef) (hS : S.PosDef) (g : I → ℝ) (k : ℕ) :
    Optimization.qpObj H g (H.pcgRun S g 0 k).y =
      -(1 / 2 : ℝ) * ((H.pcgRun S g 0 k).y ⬝ᵥ (H *ᵥ (H.pcgRun S g 0 k).y)) := by
  rw [Optimization.qpObj_def, pcgRun_dotProduct_grad_eq_neg_quad hH hS g k]; ring

/-- Strict negative objective $C(y_k) < 0$ for `pcgRun` from $y_0 = 0$ ($g \ne 0$, $0 < k$). -/
theorem qpObj_pcgRun_zero_init_lt_zero (hH : H.PosDef) (hS : S.PosDef) {g : I → ℝ} (hg : g ≠ 0)
    {k : ℕ} (hk : 0 < k) : Optimization.qpObj H g (H.pcgRun S g 0 k).y < 0 := by
  have hr0 : (H.pcgRun S g 0 0).r ≠ 0 := by simpa using hg
  have h1 : Optimization.qpObj H g (H.pcgRun S g 0 1).y < 0 := by
    simpa using qpObj_pcgRun_succ_lt_of_r_ne_zero hH hS hr0
  exact (antitone_qpObj_pcgRun hH hS g 0 (Nat.succ_le_of_lt hk)).trans_lt h1

/-- Strict negative objective $C(y_k) < 0$ for `cgRun` from $y_0 = 0$ ($g \ne 0$, $0 < k$). -/
theorem qpObj_cgRun_zero_init_lt_zero (hH : H.PosDef) {g : I → ℝ} (hg : g ≠ 0) {k : ℕ}
    (hk : 0 < k) : Optimization.qpObj H g (H.cgRun g 0 k).y < 0 := by
  classical simpa only [pcgRun_one] using qpObj_pcgRun_zero_init_lt_zero hH Matrix.PosDef.one hg hk

/-- Strict half-curvature bound $-\tfrac{1}{2} y_k^{\mathsf{T}} H y_k < 0$ for `pcgRun`. -/
theorem pcgRun_neg_half_quad_lt_zero (hH : H.PosDef) (hS : S.PosDef) {g : I → ℝ} (hg : g ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    -(1 / 2 : ℝ) * ((H.pcgRun S g 0 k).y ⬝ᵥ (H *ᵥ (H.pcgRun S g 0 k).y)) < 0 := by
  rw [← qpObj_pcgRun_zero_init_eq hH hS g k]; exact qpObj_pcgRun_zero_init_lt_zero hH hS hg hk

/-- Strict half-curvature bound $-\tfrac{1}{2} y_k^{\mathsf{T}} H y_k < 0$ for `cgRun`. -/
theorem cgRun_neg_half_quad_lt_zero (hH : H.PosDef) {g : I → ℝ} (hg : g ≠ 0) {k : ℕ}
    (hk : 0 < k) : -(1 / 2 : ℝ) * ((H.cgRun g 0 k).y ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).y)) < 0 := by
  classical simpa only [pcgRun_one] using pcgRun_neg_half_quad_lt_zero hH Matrix.PosDef.one hg hk

/-- Strict directional descent $g^{\mathsf{T}} y_k < -\tfrac{1}{2} y_k^{\mathsf{T}} H y_k$
(`pcgRun`). -/
theorem pcgRun_dotProduct_grad_lt_neg_half_quad (hH : H.PosDef) (hS : S.PosDef) {g : I → ℝ}
    (hg : g ≠ 0) {k : ℕ} (hk : 0 < k) :
    g ⬝ᵥ (H.pcgRun S g 0 k).y <
      -(1 / 2 : ℝ) * ((H.pcgRun S g 0 k).y ⬝ᵥ (H *ᵥ (H.pcgRun S g 0 k).y)) := by
  have hnh := pcgRun_neg_half_quad_lt_zero hH hS hg hk
  rw [pcgRun_dotProduct_grad_eq_neg_quad hH hS g k]; linarith

/-- Strict directional descent $g^{\mathsf{T}} y_k < -\tfrac{1}{2} y_k^{\mathsf{T}} H y_k$
(`cgRun`). -/
theorem cgRun_dotProduct_grad_lt_neg_half_quad (hH : H.PosDef) {g : I → ℝ} (hg : g ≠ 0) {k : ℕ}
    (hk : 0 < k) :
    g ⬝ᵥ (H.cgRun g 0 k).y < -(1 / 2 : ℝ) * ((H.cgRun g 0 k).y ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).y)) := by
  classical
  simpa only [pcgRun_one] using pcgRun_dotProduct_grad_lt_neg_half_quad hH Matrix.PosDef.one hg hk

/-- Strict negative directional derivative $g^{\mathsf{T}} y_k < 0$ for `pcgRun` ($y_0 = 0$). -/
theorem pcgRun_dotProduct_grad_lt_zero (hH : H.PosDef) (hS : S.PosDef) {g : I → ℝ} (hg : g ≠ 0)
    {k : ℕ} (hk : 0 < k) : g ⬝ᵥ (H.pcgRun S g 0 k).y < 0 :=
  (pcgRun_dotProduct_grad_lt_neg_half_quad hH hS hg hk).trans
    (pcgRun_neg_half_quad_lt_zero hH hS hg hk)

/-- Strict negative directional derivative $g^{\mathsf{T}} y_k < 0$ for `cgRun` ($y_0 = 0$). -/
theorem cgRun_dotProduct_grad_lt_zero (hH : H.PosDef) {g : I → ℝ} (hg : g ≠ 0) {k : ℕ}
    (hk : 0 < k) : g ⬝ᵥ (H.cgRun g 0 k).y < 0 :=
  (cgRun_dotProduct_grad_lt_neg_half_quad hH hg hk).trans (cgRun_neg_half_quad_lt_zero hH hg hk)
end NoDecidableEq

section WithDecidableEq
variable {I : Type*} [Fintype I] [DecidableEq I] {H S : Matrix I I ℝ}
private lemma isUnit_sqrt_posDef {M : Matrix I I ℝ} (hM : M.PosDef) : IsUnit (CFC.sqrt M) := by
  have hdet : (CFC.sqrt M).det ≠ 0 := by
    rw [hM.posSemidef.det_sqrt, RCLike.sqrt_of_nonneg hM.posSemidef.det_nonneg]
    exact (Real.sqrt_pos.mpr hM.det_pos).ne'
  exact (CFC.sqrt M).isUnit_iff_isUnit_det.mpr hdet.isUnit

private lemma toEuclideanLin_mul_apply_real (M N : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma toEuclideanLin_inv_cancel {M : Matrix I I ℝ} (hM : IsUnit M)
    (v : EuclideanSpace ℝ I) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧ M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨by rw [← toEuclideanLin_mul_apply_real, nonsing_inv_mul M hdet]; simp [toEuclideanLin],
    by rw [← toEuclideanLin_mul_apply_real, mul_nonsing_inv M hdet]; simp [toEuclideanLin]⟩

/-- **Petrov–Galerkin variational identification for `Matrix.pcgRun`**. -/
theorem toLp_pcgRun_y_eq_pcgIterate (hH : H.PosDef) (hS : S.PosDef) (g y₀ : I → ℝ) (k : ℕ) :
    WithLp.toLp 2 (H.pcgRun S g y₀ k).y =
      H.pcgIterate S (WithLp.toLp 2 (-g)) (WithLp.toLp 2 y₀) k := by
  let M := CFC.sqrt S; have hM_unit : IsUnit M := isUnit_sqrt_posDef hS
  have hM_herm : M.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hM_sq : M * M = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  let Hhat := H.pcgPrecondMatrix S; have hHhat : Hhat.PosDef := posDef_pcgPrecondMatrix hH hS
  let bhat : EuclideanSpace ℝ I := M.toEuclideanLin (WithLp.toLp 2 (-g))
  let y0hat : EuclideanSpace ℝ I := M⁻¹.toEuclideanLin (WithLp.toLp 2 y₀)
  let r0hat : EuclideanSpace ℝ I := bhat - Hhat.toEuclideanLin y0hat
  let yhat : EuclideanSpace ℝ I := M⁻¹.toEuclideanLin (WithLp.toLp 2 (H.pcgRun S g y₀ k).y)
  have hHM : ∀ v : I → ℝ, Hhat.toEuclideanLin (M⁻¹.toEuclideanLin (WithLp.toLp 2 v)) =
      M.toEuclideanLin (WithLp.toLp 2 (H *ᵥ v)) := fun v ↦ by
    dsimp only [Hhat]; rw [pcgPrecondMatrix_def, Matrix.mul_assoc, toEuclideanLin_mul_apply_real,
      toEuclideanLin_mul_apply_real, (toEuclideanLin_inv_cancel hM_unit _).2]; rfl
  have hr0hat : r0hat = -(M.toEuclideanLin (WithLp.toLp 2 (H.pcgInit S g y₀).r)) := by
    dsimp only [r0hat, bhat, y0hat]; rw [hHM y₀]
    apply WithLp.ofLp_injective 2; ext i; simp [toEuclideanLin, pcgInit_def, mulVec_add]; ring
  have hpow : ∀ j : ℕ, (M.toEuclideanLin ((Hhat.toEuclideanLin ^ j) r0hat)).ofLp =
      -(((S * H).mulVecLin ^ j) (S *ᵥ (H.pcgInit S g y₀).r)) := fun j ↦ by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.id_apply,
        LinearMap.id_apply, hr0hat, map_neg, ← toEuclideanLin_mul_apply_real, hM_sq]; rfl
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      have hstep : M.toEuclideanLin (Hhat.toEuclideanLin ((Hhat.toEuclideanLin ^ j) r0hat)) =
          (S * H).toEuclideanLin (M.toEuclideanLin ((Hhat.toEuclideanLin ^ j) r0hat)) := by
        dsimp only [Hhat]; rw [pcgPrecondMatrix_def, ← toEuclideanLin_mul_apply_real,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM_sq, toEuclideanLin_mul_apply_real]
      rw [hstep]; change (S * H) *ᵥ (M.toEuclideanLin ((Hhat.toEuclideanLin ^ j) r0hat)).ofLp = _
      rw [ih, mulVec_neg]; rfl
  let L₁ : (I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ I :=
    M⁻¹.toEuclideanLin.comp (EuclideanSpace.equiv I ℝ).symm.toLinearMap
  have hL₁_le : Module.End.krylovSubspace (S * H).mulVecLin (S *ᵥ (H.pcgInit S g y₀).r) k ≤
      (Module.End.krylovSubspace Hhat.toEuclideanLin r0hat k).comap L₁ := by
    rw [Module.End.krylovSubspace_def, Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
    have hj_eq : WithLp.toLp 2 (((S * H).mulVecLin ^ j) (S *ᵥ (H.pcgInit S g y₀).r)) =
        -(M.toEuclideanLin ((Hhat.toEuclideanLin ^ j) r0hat)) := by
      apply WithLp.ofLp_injective 2; simpa using (neg_eq_iff_eq_neg.mpr (hpow j)).symm
    change M⁻¹.toEuclideanLin (WithLp.toLp 2 (((S * H).mulVecLin ^ j) _)) ∈
      Module.End.krylovSubspace Hhat.toEuclideanLin r0hat k
    rw [hj_eq, map_neg, (toEuclideanLin_inv_cancel hM_unit _).1]
    exact Submodule.neg_mem _ (Module.End.pow_apply_mem_krylovSubspace _ _ hj)
  have hy_sub_mem : yhat - y0hat ∈ Module.End.krylovSubspace Hhat.toEuclideanLin r0hat k := by
    have hdiff : yhat - y0hat = L₁ ((H.pcgRun S g y₀ k).y - y₀) := by
      dsimp only [yhat, y0hat, L₁]; rw [← map_sub]; rfl
    rw [hdiff]
    exact hL₁_le ((span_pcgRun_p_eq_krylovSubspace hH hS g y₀ k) ▸ pcgRun_y_sub_mem_span H S g y₀ k)
  let L₂ : EuclideanSpace ℝ I →ₗ[ℝ] (I → ℝ) :=
    (EuclideanSpace.equiv I ℝ).toLinearMap.comp M.toEuclideanLin
  have hL₂_le : Module.End.krylovSubspace Hhat.toEuclideanLin r0hat k ≤
      (Submodule.span ℝ ((fun j ↦ (H.pcgRun S g y₀ j).p) '' Set.Iio k)).comap L₂ := by
    rw [span_pcgRun_p_eq_krylovSubspace hH hS g y₀ k, Module.End.krylovSubspace_def,
      Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩; dsimp only
    change (M.toEuclideanLin ((Hhat.toEuclideanLin ^ j) r0hat)).ofLp ∈
      Module.End.krylovSubspace (S * H).mulVecLin (S *ᵥ (H.pcgInit S g y₀).r) k
    rw [hpow j]; exact Submodule.neg_mem _ (Module.End.pow_apply_mem_krylovSubspace _ _ hj)
  have horth_hat : ∀ what ∈ Module.End.krylovSubspace Hhat.toEuclideanLin r0hat k,
      ⟪bhat - Hhat.toEuclideanLin yhat, what⟫_ℝ = 0 := fun what hwhat ↦ by
    have hr_res : bhat - Hhat.toEuclideanLin yhat =
        -(M.toEuclideanLin (WithLp.toLp 2 (H.pcgRun S g y₀ k).r)) := by
      dsimp only [bhat, yhat]; rw [hHM (H.pcgRun S g y₀ k).y, pcgRun_r_eq]
      apply WithLp.ofLp_injective 2; ext i; simp [toEuclideanLin]; ring
    rw [hr_res, inner_neg_left, ← hM_herm.eq, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm]
    have hrw0 := dotProduct_eq_zero_of_mem_span (hL₂_le hwhat)
      (by rintro _ ⟨j, hj, rfl⟩; exact (pcgRun_orthog hH hS g y₀ k).2.2.1 j hj)
    change -((H.pcgRun S g y₀ k).r ⬝ᵥ L₂ what) = 0; rw [hrw0, neg_zero]
  have hyhat_eq : yhat = Hhat.cgIterate bhat y0hat k :=
    ((existsUnique_cgIterate_orthog hHhat bhat y0hat k).2 yhat hy_sub_mem).2.mp horth_hat
  rw [pcgIterate_def, ← hyhat_eq]; exact ((toEuclideanLin_inv_cancel hM_unit _).2).symm

/-- **Petrov–Galerkin variational identification for `Matrix.cgRun`** ($H \succ 0$). -/
theorem toLp_cgRun_y_eq_cgIterate (hH : H.PosDef) (g y₀ : I → ℝ) (k : ℕ) :
    WithLp.toLp 2 (H.cgRun g y₀ k).y = H.cgIterate (WithLp.toLp 2 (-g)) (WithLp.toLp 2 y₀) k := by
  simpa only [pcgRun_one, pcgIterate_one] using
    toLp_pcgRun_y_eq_pcgIterate hH Matrix.PosDef.one g y₀ k
end WithDecidableEq
end VariationalAndDescent

section Termination
variable {I : Type*} [Fintype I] [DecidableEq I]
private lemma posDef_inv_real {R : Matrix I I ℝ} (hR : R.PosDef) : R⁻¹.PosDef := by
  have hdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR.isUnit
  have hfac : R⁻¹ = R⁻¹ * R * (R⁻¹)ᴴ := by
    rw [hR.isHermitian.inv.eq, Matrix.mul_assoc, mul_nonsing_inv R hdet, Matrix.mul_one]
  rw [hfac]
  exact hR.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff_isUnit.mpr
    (R⁻¹.isUnit_iff_isUnit_det.mpr (by rw [det_nonsing_inv]; exact hdet.ringInverse)))

private lemma pcgIterate_neg_eq_neg_inv_mulVec_of_cgIterate_eq {H S : Matrix I I ℝ}
    (hH : H.PosDef) (hS : S.PosDef) (g y₀ : I → ℝ) {k : ℕ}
    (hcg : (H.pcgPrecondMatrix S).cgIterate
      ((CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 (-g)))
      ((CFC.sqrt S)⁻¹.toEuclideanLin (WithLp.toLp 2 y₀)) k =
      (H.pcgPrecondMatrix S)⁻¹.toEuclideanLin
        ((CFC.sqrt S).toEuclideanLin (WithLp.toLp 2 (-g)))) :
    (H.pcgRun S g y₀ k).y = -(H⁻¹ *ᵥ g) ∧ (H.pcgRun S g y₀ k).r = 0 := by
  let M := CFC.sqrt S; have hM_unit : IsUnit M := isUnit_sqrt_posDef hS
  have hMdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM_unit
  have hHdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  have hinv : (H.pcgPrecondMatrix S)⁻¹ = M⁻¹ * H⁻¹ * M⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [pcgPrecondMatrix_def,
      show M * H * M * (M⁻¹ * H⁻¹ * M⁻¹) = M * (H * ((M * M⁻¹) * H⁻¹)) * M⁻¹ by
        simp only [Matrix.mul_assoc],
      mul_nonsing_inv M hMdet, Matrix.one_mul, mul_nonsing_inv H hHdet, Matrix.mul_one,
      mul_nonsing_inv M hMdet]
  have hy_lp := toLp_pcgRun_y_eq_pcgIterate hH hS g y₀ k
  rw [pcgIterate_def, hcg, hinv, toEuclideanLin_mul_apply_real, toEuclideanLin_mul_apply_real,
    (toEuclideanLin_inv_cancel hM_unit _).1, (toEuclideanLin_inv_cancel hM_unit _).2] at hy_lp
  have hy : (H.pcgRun S g y₀ k).y = -(H⁻¹ *ᵥ g) := by
    simpa [toEuclideanLin, mulVec_neg] using congrArg WithLp.ofLp hy_lp
  exact ⟨hy, by rw [pcgRun_r_eq, hy, mulVec_neg, mulVec_mulVec, mul_nonsing_inv H hHdet,
    one_mulVec, add_neg_cancel]⟩

/-- **Natural finite termination of `Matrix.pcgRun`** in at most $|I|$ steps ($|I| \le k$). -/
theorem pcgRun_eq_neg_inv_mulVec_of_card_le {H S : Matrix I I ℝ} (hH : H.PosDef) (hS : S.PosDef)
    (g y₀ : I → ℝ) {k : ℕ} (hk : Fintype.card I ≤ k) :
    (H.pcgRun S g y₀ k).y = -(H⁻¹ *ᵥ g) ∧ (H.pcgRun S g y₀ k).r = 0 :=
  pcgIterate_neg_eq_neg_inv_mulVec_of_cgIterate_eq hH hS g y₀
    (cgIterate_eq_of_card_le (posDef_pcgPrecondMatrix hH hS) _ _ hk)

/-- **Natural finite termination of `Matrix.cgRun`** in at most $|I|$ steps ($|I| \le k$). -/
theorem cgRun_eq_neg_inv_mulVec_of_card_le {H : Matrix I I ℝ} (hH : H.PosDef) (g y₀ : I → ℝ)
    {k : ℕ} (hk : Fintype.card I ≤ k) :
    (H.cgRun g y₀ k).y = -(H⁻¹ *ᵥ g) ∧ (H.cgRun g y₀ k).r = 0 := by
  simpa only [pcgRun_one] using pcgRun_eq_neg_inv_mulVec_of_card_le hH Matrix.PosDef.one g y₀ hk

private lemma finrank_range_sub_one_toEuclideanLin_le_rank {R : Matrix I I ℝ} (hR : R.PosDef)
    (U : Matrix I I ℝ) :
    Module.finrank ℝ (LinearMap.range ((R + U).pcgPrecondMatrix R⁻¹ - 1).toEuclideanLin) ≤
      U.rank := by
  let M := CFC.sqrt R⁻¹; have hRinv : R⁻¹.PosDef := posDef_inv_real hR
  have hMdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (isUnit_sqrt_posDef hRinv)
  have hRdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR.isUnit
  have hMMR : M * (M * R) = 1 := by
    rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self R⁻¹ hRinv.posSemidef.nonneg,
      nonsing_inv_mul R hRdet]
  have hMR : M * R = M⁻¹ := by
    calc M * R = (M⁻¹ * M) * (M * R) := by rw [nonsing_inv_mul M hMdet, Matrix.one_mul]
      _ = M⁻¹ * (M * (M * R)) := by simp only [Matrix.mul_assoc]
      _ = M⁻¹ := by rw [hMMR, Matrix.mul_one]
  have hsub : (R + U).pcgPrecondMatrix R⁻¹ - 1 = M * U * M := by
    rw [pcgPrecondMatrix_def, Matrix.mul_add, Matrix.add_mul, hMR, nonsing_inv_mul M hMdet,
      add_sub_cancel_left]
  let A := (R + U).pcgPrecondMatrix R⁻¹ - 1
  have hmap : LinearMap.range A.toEuclideanLin =
      (LinearMap.range A.mulVecLin).map (EuclideanSpace.equiv I ℝ).symm.toLinearMap := by
    ext x; simp only [LinearMap.mem_range, Submodule.mem_map]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨A *ᵥ y.ofLp, ⟨y.ofLp, rfl⟩, hy⟩,
      fun ⟨_, ⟨v, rfl⟩, hx⟩ ↦ ⟨WithLp.toLp 2 v, hx⟩⟩
  rw [hmap, LinearEquiv.finrank_map_eq, Matrix.finrank_range_mulVecLin,
    show A = M * U * M from hsub]
  exact (Matrix.rank_mul_le_left (M * U) M).trans (Matrix.rank_mul_le_right M U)

private lemma mem_invtSubmodule_of_range_sub_one_le {A : Matrix I I ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ I)} (hV : LinearMap.range (A - 1).toEuclideanLin ≤ V) :
    V ∈ Module.End.invtSubmodule (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) := by
  rw [Module.End.mem_invtSubmodule]; intro x hx
  have hdiff : A.toEuclideanLin x - x ∈ V := hV ⟨x, by
    apply WithLp.ofLp_injective 2; simp [toEuclideanLin]⟩
  exact Submodule.mem_comap.mpr (by simpa only [add_sub_cancel] using Submodule.add_mem V hx hdiff)

/-- **Identity-plus-low-rank PCG termination** in $\mathrm{rank}(U) + 1$ steps from any $y_0$. -/
theorem pcgRun_add_eq_of_rank_add_one_le {R U : Matrix I I ℝ} (hR : R.PosDef)
    (hRU : (R + U).PosDef) (g y₀ : I → ℝ) {k : ℕ} (hk : U.rank + 1 ≤ k) :
    ((R + U).pcgRun R⁻¹ g y₀ k).y = -((R + U)⁻¹ *ᵥ g) ∧
      ((R + U).pcgRun R⁻¹ g y₀ k).r = 0 := by
  have hRinv : R⁻¹.PosDef := posDef_inv_real hR
  let M := CFC.sqrt R⁻¹; let Hhat := (R + U).pcgPrecondMatrix R⁻¹
  let bhat : EuclideanSpace ℝ I := M.toEuclideanLin (WithLp.toLp 2 (-g))
  let y0hat : EuclideanSpace ℝ I := M⁻¹.toEuclideanLin (WithLp.toLp 2 y₀)
  let r0hat : EuclideanSpace ℝ I := bhat - Hhat.toEuclideanLin y0hat
  let WE : Submodule ℝ (EuclideanSpace ℝ I) := LinearMap.range (Hhat - 1).toEuclideanLin
  have hK_le : Module.End.krylovSubmodule Hhat.toEuclideanLin r0hat ≤ (ℝ ∙ r0hat) ⊔ WE :=
    (Module.End.krylovSubmodule_le_iff_mem (mem_invtSubmodule_of_range_sub_one_le le_sup_right)).mpr
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self r0hat))
  have hfin_K := Submodule.finrank_mono hK_le
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ r0hat) WE
  have hfin_span : Module.finrank ℝ (ℝ ∙ r0hat) ≤ 1 := by
    simpa using finrank_span_le_card ({r0hat} : Set (EuclideanSpace ℝ I))
  have hrank : Module.finrank ℝ WE ≤ U.rank := finrank_range_sub_one_toEuclideanLin_le_rank hR U
  exact pcgIterate_neg_eq_neg_inv_mulVec_of_cgIterate_eq hRU hRinv g y₀
    (cgIterate_eq_of_finrank_le (posDef_pcgPrecondMatrix hRU hRinv) bhat y0hat
      (show Module.finrank ℝ (Module.End.krylovSubmodule Hhat.toEuclideanLin r0hat) ≤ k by omega))

/-- **One-step-faster identity-plus-low-rank PCG termination** in $\mathrm{rank}(U)$ steps from
$y_0 = -R^{-1} g$. -/
theorem pcgRun_add_diagInit_eq_of_rank_le {R U : Matrix I I ℝ} (hR : R.PosDef)
    (hRU : (R + U).PosDef) (g : I → ℝ) {k : ℕ} (hk : U.rank ≤ k) :
    ((R + U).pcgRun R⁻¹ g (-(R⁻¹ *ᵥ g)) k).y = -((R + U)⁻¹ *ᵥ g) ∧
      ((R + U).pcgRun R⁻¹ g (-(R⁻¹ *ᵥ g)) k).r = 0 := by
  have hRinv : R⁻¹.PosDef := posDef_inv_real hR; let M := CFC.sqrt R⁻¹
  have hM_unit : IsUnit M := isUnit_sqrt_posDef hRinv
  let Hhat := (R + U).pcgPrecondMatrix R⁻¹
  let bhat : EuclideanSpace ℝ I := M.toEuclideanLin (WithLp.toLp 2 (-g))
  let y0hat : EuclideanSpace ℝ I := M⁻¹.toEuclideanLin (WithLp.toLp 2 (-(R⁻¹ *ᵥ g)))
  have hy0_eq : y0hat = bhat := by
    have hRinv_g : WithLp.toLp 2 (-(R⁻¹ *ᵥ g)) =
        M.toEuclideanLin (M.toEuclideanLin (WithLp.toLp 2 (-g))) := by
      rw [← toEuclideanLin_mul_apply_real, CFC.sqrt_mul_sqrt_self R⁻¹ hRinv.posSemidef.nonneg]
      apply WithLp.ofLp_injective 2; simp [toEuclideanLin]
    dsimp only [y0hat, bhat]; rw [hRinv_g, (toEuclideanLin_inv_cancel hM_unit _).1]
  have hr0_mem : bhat - Hhat.toEuclideanLin y0hat ∈ LinearMap.range (Hhat - 1).toEuclideanLin :=
    ⟨-bhat, by rw [hy0_eq]; apply WithLp.ofLp_injective 2; simp [toEuclideanLin]; abel⟩
  have hK_le : Module.End.krylovSubmodule Hhat.toEuclideanLin (bhat - Hhat.toEuclideanLin y0hat) ≤
      LinearMap.range (Hhat - 1).toEuclideanLin := (Module.End.krylovSubmodule_le_iff_mem
    (mem_invtSubmodule_of_range_sub_one_le le_rfl)).mpr hr0_mem
  have hfin := (Submodule.finrank_mono hK_le).trans <|
    (finrank_range_sub_one_toEuclideanLin_le_rank hR U).trans hk
  exact pcgIterate_neg_eq_neg_inv_mulVec_of_cgIterate_eq hRU hRinv g (-(R⁻¹ *ᵥ g))
    (cgIterate_eq_of_finrank_le (posDef_pcgPrecondMatrix hRU hRinv) bhat y0hat hfin)
end Termination

section Witnesses
/-- Concrete coupled $2 \times 2$ CG strict-descent and step-$2$ termination witness on `Fin 2`. -/
theorem exists_cgRun_strict_descent_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ), H.PosDef ∧ H ≠ diagonal (fun i ↦ H i i) ∧
      (H.cgRun g 0 1).y = ![-1 / 2, 0] ∧ (H.cgRun g 0 1).y ≠ -(H⁻¹ *ᵥ g) ∧
      Optimization.qpObj H g (H.cgRun g 0 1).y = -1 / 4 ∧ g ⬝ᵥ (H.cgRun g 0 1).y = -1 / 2 ∧
      (H.cgRun g 0 2).y = ![-2 / 3, 1 / 3] ∧ (H.cgRun g 0 2).y = -(H⁻¹ *ᵥ g) ∧
      (H.cgRun g 0 2).r = 0 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]; let g : Fin 2 → ℝ := ![1, 0]
  have hH : H.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [H], fun x hx ↦ by
      have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hnot; push Not at hnot; exact hx (by ext i; fin_cases i <;> simp [hnot])
      have hquad : star x ⬝ᵥ (H *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
        simp only [H, star_trivial, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hquad]; rcases hx_ne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]⟩
  have hHinv_g : -(H⁻¹ *ᵥ g) = ![-2 / 3, 1 / 3] := by
    have hHinv : H⁻¹ = Matrix.of ![![(2 / 3 : ℝ), -1 / 3], ![-1 / 3, 2 / 3]] :=
      Matrix.inv_eq_right_inv <| by ext i j; fin_cases i <;> fin_cases j <;>
        simp [H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    ext i; fin_cases i <;> simp [hHinv, g] <;> norm_num
  have hy1 : (H.cgRun g 0 1).y = ![-1 / 2, 0] := by
    ext i; fin_cases i <;> simp [cgRun_succ, cgRun_zero, cgStep_def, cgInit_def,
      PCGState.cgAlpha_def, H, g, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have hterm2 := cgRun_eq_neg_inv_mulVec_of_card_le hH g 0 (k := 2) (by simp)
  exact ⟨H, g, hH, fun h ↦ by have h01 := congr_fun (congr_fun h 0) 1; simp [H] at h01, hy1,
    by rw [hy1, hHinv_g]; intro h; have h0 := congr_fun h 0; norm_num at h0,
    by rw [hy1, Optimization.qpObj_def]; simp [H, g, Matrix.mulVec, dotProduct]; norm_num,
    by rw [hy1]; simp [g, dotProduct, Fin.sum_univ_two], hterm2.1.trans hHinv_g, hterm2.1, hterm2.2⟩

/-- **Concrete `Fin 3` low-rank PCG termination sharpness witness**: for $R = \mathrm{diag}(1,2,3)$,
rank-$1$ PSD $U = \mathrm{diag}(1,0,0)$, and $g = (2,1,1)^{\mathsf{T}}$, PCG from $y_0 = 0$ takes
$\mathrm{rank}(U) + 1 = 2$ steps, whereas from $y_0 = -R^{-1} g$ it terminates in $1$ step. -/
theorem exists_pcgRun_lowRank_sharpness_fin_three :
    let R : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, 3]; let g : Fin 3 → ℝ := ![2, 1, 1]
    ∃ U : Matrix (Fin 3) (Fin 3) ℝ, R.PosDef ∧ U.PosSemidef ∧ (R + U).PosDef ∧ U.rank = 1 ∧
      ((R + U).pcgRun R⁻¹ g 0 1).y ≠ -((R + U)⁻¹ *ᵥ g) ∧
      ((R + U).pcgRun R⁻¹ g 0 2).y = -((R + U)⁻¹ *ᵥ g) ∧ ((R + U).pcgRun R⁻¹ g 0 2).r = 0 ∧
      -(R⁻¹ *ᵥ g) ≠ -((R + U)⁻¹ *ᵥ g) ∧
      ((R + U).pcgRun R⁻¹ g (-(R⁻¹ *ᵥ g)) 1).y = -((R + U)⁻¹ *ᵥ g) ∧
      ((R + U).pcgRun R⁻¹ g (-(R⁻¹ *ᵥ g)) 1).r = 0 := by
  intro R g; let U : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 0, 0]
  have hR : R.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hU : U.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hRU_eq : R + U = diagonal ![2, 2, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, U]; norm_num
  have hRU : (R + U).PosDef :=
    hRU_eq ▸ Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hU_rank : U.rank = 1 := by
    have hrange : LinearMap.range U.mulVecLin = ℝ ∙ (![1, 0, 0] : Fin 3 → ℝ) := by
      ext v; simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨w 0, by rw [← hw]; ext i; fin_cases i <;> simp [U, mulVec_diagonal]⟩,
        fun ⟨c, hc⟩ ↦ ⟨![c, 0, 0], by rw [← hc]; ext i; fin_cases i <;> simp [U, mulVec_diagonal]⟩⟩
    rw [← Matrix.finrank_range_mulVecLin, hrange]
    exact finrank_span_singleton (fun h ↦ by have h0 := congr_fun h 0; norm_num at h0)
  have hRinv : R⁻¹ = diagonal ![1, 1 / 2, 1 / 3] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three]
  have hRUinv : (R + U)⁻¹ = diagonal ![1 / 2, 1 / 2, 1 / 3] := Matrix.inv_eq_right_inv <| by
    rw [hRU_eq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hystar_0 : (-((R + U)⁻¹ *ᵥ g)) 0 = -1 := by rw [hRUinv]; simp [g, mulVec_diagonal]
  have hterm2 := pcgRun_add_eq_of_rank_add_one_le hR hRU g 0 (k := 2) (by omega)
  have hterm1 := pcgRun_add_diagInit_eq_of_rank_le hR hRU g (k := 1) (by omega)
  refine ⟨U, hR, hU, hRU, hU_rank, fun h ↦ ?_, hterm2.1, hterm2.2, fun h ↦ ?_, hterm1.1, hterm1.2⟩
  · have h0 := congr_fun h 0; rw [hystar_0] at h0
    simp only [pcgRun_succ, pcgRun_zero, pcgStep_def, pcgInit_zero_right, PCGState.alpha_def,
      hRU_eq, hRinv, g, mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.zero_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul, diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0; norm_num at h0
  · have h0 := congr_fun h 0; rw [hystar_0, hRinv] at h0
    simp [g, mulVec, dotProduct, Fin.sum_univ_three] at h0
end Witnesses

end Matrix

