module

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nonholonomic Constraints: Linear, Exact, and Integrating-Factor Systems

Under standard Lean axioms, coordinate theory for linear and affine kinematic constraints,
skew-symmetric nonholonomicity matrices, exact constraints, and integrating-factor reductions on
$\mathbb{R}^n$ (`Fin n → ℝ`).

## Main declarations

- **Linear kinematic constraints**: `PaperLib.Dynamics.linearConstraint`,
  `PaperLib.Dynamics.velPartial_linearConstraint`, `PaperLib.Dynamics.posPartial_linearConstraint`,
  `PaperLib.Dynamics.lagrangianDeriv_linearConstraint`,
  `PaperLib.Dynamics.transpositionalRule_linearConstraint`.
- **Linear homogeneous constraints & skew-symmetric nonholonomicity matrix**:
  `PaperLib.Dynamics.linearHomogConstraint`,
  `PaperLib.Dynamics.velPartial_linearHomogConstraint`,
  `PaperLib.Dynamics.nonholonomicitySkewMatrix`,
  `PaperLib.Dynamics.transpose_nonholonomicitySkewMatrix`,
  `PaperLib.Dynamics.lagrangianDeriv_linearHomogConstraint_eq`,
  `PaperLib.Dynamics.sum_lagrangianDeriv_linearHomogConstraint_eq_dotProduct_mulVec`,
  `PaperLib.Dynamics.sum_lagrangianDeriv_linearHomogConstraint_eq_zero_of_smul`,
  `PaperLib.Dynamics.dotProduct_nonholonomicitySkewMatrix_fin_two_eq_zero`,
  `PaperLib.Dynamics.sum_lagrangianDeriv_linearHomogConstraint_fin_two_eq_zero`,
  `PaperLib.Dynamics.exists_linearHomogConstraint_fin_three_sum_lagrangianDeriv_ne_zero`.
- **Exact constraints**: `PaperLib.Dynamics.exactConstraint`,
  `PaperLib.Dynamics.lagrangianDeriv_exactConstraint_eq_zero`,
  `PaperLib.Dynamics.transpositionalRule_exactConstraint`, `PaperLib.Dynamics.stateTimeVar`,
  `PaperLib.Dynamics.stateTimeVar_eq_cetaevVar_exactConstraint`,
  `PaperLib.Dynamics.deriv_stateTimeVar_sub_totalVar_exactConstraint_eq`,
  `PaperLib.Dynamics.forall_deriv_stateTimeVar_eq_iff_satisfiesCommutation`.
- **Integrating factors**: `PaperLib.Dynamics.IsIntegratingFactor`,
  `PaperLib.Dynamics.isIntegratingFactor_linear_coeffs`,
  `PaperLib.Dynamics.isIntegratingFactor_closure_pos`,
  `PaperLib.Dynamics.isIntegratingFactor_closure_time`,
  `PaperLib.Dynamics.mul_lagrangianDeriv_of_isIntegratingFactor`,
  `PaperLib.Dynamics.mul_lagrangianDeriv_of_isIntegratingFactor_of_eq_zero`, and
  `PaperLib.Dynamics.sum_lagrangianDeriv_eq_zero_of_isIntegratingFactor`.

## References

* Federico Talamucci, *Transpositional rule for constrained systems*, arXiv:2601.00032 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open scoped Matrix Topology

section Helpers

variable {n : ℕ}

private lemma deriv_mul_fun {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv (fun s ↦ f s * g s) t = deriv f t * g t + f t * deriv g t :=
  (hf.hasDerivAt.mul hg.hasDerivAt).deriv

private lemma deriv_pi_apply {f : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (i : Fin n) :
    deriv (fun s ↦ f s i) t = deriv f t i :=
  ((hasFDerivAt_apply (𝕜 := ℝ) i (f t)).comp_hasDerivAt t hf.hasDerivAt).deriv

private lemma partialDeriv_linear_add_const (c : Fin n → ℝ) (d : ℝ) (i : Fin n)
    (v : Fin n → ℝ) :
    partialDeriv i (fun v' : Fin n → ℝ ↦ (∑ j : Fin n, c j * v' j) + d) v = c i := by
  have hterm : ∀ j : Fin n, DifferentiableAt ℝ (fun v' : Fin n → ℝ ↦ c j * v' j) v :=
    fun j ↦ (differentiableAt_pi.mp differentiableAt_id j).const_mul (c j)
  have hsum : DifferentiableAt ℝ (fun v' : Fin n → ℝ ↦ ∑ j : Fin n, c j * v' j) v :=
    DifferentiableAt.fun_sum fun j _ ↦ hterm j
  rw [partialDeriv_add i hsum (differentiableAt_const d), partialDeriv_const, add_zero,
    partialDeriv_finset_sum Finset.univ i (fun j _ ↦ hterm j),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by
      rw [partialDeriv_const_mul, partialDeriv_coord_of_ne hji.symm, mul_zero],
    partialDeriv_const_mul, partialDeriv_coord_self, mul_one]

private lemma contDiffAt_pos_slice {F : (Fin n → ℝ) → ℝ → ℝ} {q : Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (q, t)) :
    ContDiffAt ℝ 2 (fun q' ↦ F q' t) q :=
  hF.comp q (contDiff_id.prodMk contDiff_const).contDiffAt

private lemma differentiableAt_pos_slice2 {F : (Fin n → ℝ) → ℝ → ℝ} {q : Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (q, t)) :
    DifferentiableAt ℝ (fun q' ↦ F q' t) q :=
  (contDiffAt_pos_slice hF).differentiableAt (by norm_num)

private lemma differentiableAt_time_slice2 {F : (Fin n → ℝ) → ℝ → ℝ} {q : Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (q, t)) :
    DifferentiableAt ℝ (fun s ↦ F q s) t :=
  (hF.comp t (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by norm_num)

private lemma differentiableAt_posPartial_curve
    {f : (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) (i : Fin n) :
    DifferentiableAt ℝ (fun s ↦ partialDeriv i (fun q' ↦ f q' s) (q s)) t := by
  let g : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ f p.1 p.2
  have hgev : ∀ᶠ p in 𝓝 (q t, t), DifferentiableAt ℝ g p :=
    (hf.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hpos_ev : (fun p : (Fin n → ℝ) × ℝ ↦ partialDeriv i (fun q' ↦ f q' p.2) p.1) =ᶠ[𝓝 (q t, t)]
      fun p ↦ fderiv ℝ g p (Pi.single i 1, 0) := hgev.mono fun ⟨q', s'⟩ hp ↦ by
    dsimp only; rw [partialDeriv_apply]
    simpa [Function.comp_def] using congrArg (fun L ↦ L (Pi.single i 1))
      (HasFDerivAt.comp (f := fun x : Fin n → ℝ ↦ (x, s')) q' hp.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) q' s')).fderiv
  have hcurve_ev : (fun s ↦ partialDeriv i (fun q' ↦ f q' s) (q s)) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ g (q s, s) (Pi.single i 1, 0) :=
    (hq.continuousAt.prodMk continuousAt_id).tendsto.eventually hpos_ev
  have hfd : DifferentiableAt ℝ (fun s ↦ fderiv ℝ g (q s, s) (Pi.single i 1, 0)) t :=
    DifferentiableAt.comp (f := fun s : ℝ ↦ (q s, s)) t
      (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const _))
      (hq.prodMk differentiableAt_id)
  exact hfd.congr_of_eventuallyEq hcurve_ev

end Helpers

/-! ### Linear kinematic constraints -/

section LinearConstraints

variable {κ n : ℕ}

/-- Affine/linear kinematic constraint family
$g_\nu(q, v, t) = \sum_{j=1}^n a_{\nu, j}(q, t)\,v_j + b_\nu(q, t)$. -/
noncomputable def linearConstraint
    (a : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ)
    (b : Fin κ → (Fin n → ℝ) → ℝ → ℝ) :
    Fin κ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ :=
  fun ν q v t ↦ ∑ j : Fin n, a ν j q t * v j + b ν q t

theorem linearConstraint_def
    (a : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ)
    (b : Fin κ → (Fin n → ℝ) → ℝ → ℝ) :
    linearConstraint a b = fun ν q v t ↦ ∑ j : Fin n, a ν j q t * v j + b ν q t := by rfl

@[simp, grind =] theorem linearConstraint_apply
    (a : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ)
    (b : Fin κ → (Fin n → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (q v : Fin n → ℝ) (t : ℝ) :
    linearConstraint a b ν q v t = ∑ j : Fin n, a ν j q t * v j + b ν q t := by rfl

/-- Velocity partial derivative of `linearConstraint`:
$\partial_{v_i} g_\nu(q, v, t) = a_{\nu, i}(q, t)$. -/
theorem velPartial_linearConstraint
    (a : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ)
    (b : Fin κ → (Fin n → ℝ) → ℝ → ℝ)
    (ν : Fin κ) (i : Fin n) (q v : Fin n → ℝ) (t : ℝ) :
    velPartial i (linearConstraint a b ν) q v t = a ν i q t := by
  rw [velPartial_apply]
  exact partialDeriv_linear_add_const (fun j ↦ a ν j q t) (b ν q t) i v

/-- Configuration partial derivative of `linearConstraint`. -/
theorem posPartial_linearConstraint
    {a : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ}
    {b : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    (ν : Fin κ) (i : Fin n) {q v : Fin n → ℝ} {t : ℝ}
    (ha : ∀ j : Fin n, DifferentiableAt ℝ (fun q' ↦ a ν j q' t) q)
    (hb : DifferentiableAt ℝ (fun q' ↦ b ν q' t) q) :
    posPartial i (linearConstraint a b ν) q v t =
      ∑ j : Fin n, partialDeriv i (fun q' ↦ a ν j q' t) q * v j +
        partialDeriv i (fun q' ↦ b ν q' t) q := by
  rw [posPartial_apply]
  simp only [linearConstraint_apply]
  have hterm : ∀ j : Fin n, DifferentiableAt ℝ (fun q' ↦ a ν j q' t * v j) q :=
    fun j ↦ (ha j).mul_const (v j)
  rw [partialDeriv_add i (DifferentiableAt.fun_sum fun j _ ↦ hterm j) hb,
    partialDeriv_finset_sum Finset.univ i fun j _ ↦ hterm j]
  refine congrArg (· + partialDeriv i (fun q' ↦ b ν q' t) q) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [partialDeriv_mul i (ha j) (differentiableAt_const (v j)), partialDeriv_const, mul_zero,
    add_zero]

/-- Lagrangian derivative of `linearConstraint`. -/
theorem lagrangianDeriv_linearConstraint
    {a : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ}
    {b : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    (ν : Fin κ) (i : Fin n) {q : ℝ → Fin n → ℝ} {t : ℝ}
    (ha : ∀ j : Fin n, DifferentiableAt ℝ (fun q' ↦ a ν j q' t) (q t))
    (hb : DifferentiableAt ℝ (fun q' ↦ b ν q' t) (q t)) :
    lagrangianDeriv i (linearConstraint a b ν) q t =
      deriv (fun s ↦ a ν i (q s) s) t -
        (∑ j : Fin n, partialDeriv i (fun q' ↦ a ν j q' t) (q t) * deriv q t j +
          partialDeriv i (fun q' ↦ b ν q' t) (q t)) := by
  rw [lagrangianDeriv_apply]
  have hvel : (fun s ↦ velPartial i (linearConstraint a b ν) (q s) (deriv q s) s) =
      fun s ↦ a ν i (q s) s :=
    funext fun s ↦ velPartial_linearConstraint a b ν i (q s) (deriv q s) s
  rw [hvel, posPartial_linearConstraint ν i ha hb]

/-- Fundamental transpositional rule specialized to `linearConstraint`. -/
theorem transpositionalRule_linearConstraint
    {a : Fin κ → Fin n → (Fin n → ℝ) → ℝ → ℝ}
    {b : Fin κ → (Fin n → ℝ) → ℝ → ℝ}
    (ν : Fin κ) {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (ha : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ a ν i (q s) s) t)
    (hdq : DifferentiableAt ℝ dq t) :
    totalVar (linearConstraint a b ν) q dq ddq t -
        deriv (fun s ↦ cetaevVar (linearConstraint a b ν) q dq s) t =
      ∑ i : Fin n, a ν i (q t) t * (ddq t i - deriv (fun s ↦ dq s i) t) -
        ∑ i : Fin n, lagrangianDeriv i (linearConstraint a b ν) q t * dq t i := by
  have hv : ∀ i : Fin n,
      DifferentiableAt ℝ (fun s ↦ velPartial i (linearConstraint a b ν) (q s) (deriv q s) s) t :=
    fun i ↦ by simpa only [velPartial_linearConstraint] using ha i
  simpa only [velPartial_linearConstraint] using
    transpositionalRule_of_differentiableAt hv (differentiableAt_pi.mp hdq)

end LinearConstraints

/-! ### Linear homogeneous constraints and skew-symmetric nonholonomicity matrix -/

section LinearHomogConstraints

variable {n : ℕ}

/-- Linear homogeneous (Pfaffian) kinematic constraint
$g(q, v, t) = \sum_{j=1}^n a_j(q)\,v_j$. -/
noncomputable def linearHomogConstraint (a : Fin n → (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ :=
  fun q v _ ↦ ∑ j : Fin n, a j q * v j

theorem linearHomogConstraint_def (a : Fin n → (Fin n → ℝ) → ℝ) :
    linearHomogConstraint a = fun q v _ ↦ ∑ j : Fin n, a j q * v j := by rfl

@[simp, grind =] theorem linearHomogConstraint_apply (a : Fin n → (Fin n → ℝ) → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) :
    linearHomogConstraint a q v t = ∑ j : Fin n, a j q * v j := by rfl

/-- Velocity partial derivative of `linearHomogConstraint`:
$\partial_{v_i} g(q, v, t) = a_i(q)$. -/
theorem velPartial_linearHomogConstraint (a : Fin n → (Fin n → ℝ) → ℝ)
    (i : Fin n) (q v : Fin n → ℝ) (t : ℝ) :
    velPartial i (linearHomogConstraint a) q v t = a i q := by
  rw [velPartial_apply]
  simpa only [linearHomogConstraint_apply, add_zero] using
    partialDeriv_linear_add_const (fun j ↦ a j q) 0 i v

/-- Skew-symmetric nonholonomicity matrix
$\mathbb{A}_{kj}(q) = \partial_{q_k} a_j(q) - \partial_{q_j} a_k(q)$. -/
noncomputable def nonholonomicitySkewMatrix (a : Fin n → (Fin n → ℝ) → ℝ)
    (q : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦ partialDeriv k (a j) q - partialDeriv j (a k) q

theorem nonholonomicitySkewMatrix_def (a : Fin n → (Fin n → ℝ) → ℝ) (q : Fin n → ℝ) :
    nonholonomicitySkewMatrix a q =
      Matrix.of fun k j ↦ partialDeriv k (a j) q - partialDeriv j (a k) q := by rfl

@[simp, grind =] theorem nonholonomicitySkewMatrix_apply (a : Fin n → (Fin n → ℝ) → ℝ)
    (q : Fin n → ℝ) (k j : Fin n) :
    nonholonomicitySkewMatrix a q k j = partialDeriv k (a j) q - partialDeriv j (a k) q := by rfl

/-- Skew-symmetry of `nonholonomicitySkewMatrix`: $\mathbb{A}(q)^T = -\mathbb{A}(q)$. -/
theorem transpose_nonholonomicitySkewMatrix (a : Fin n → (Fin n → ℝ) → ℝ) (q : Fin n → ℝ) :
    (nonholonomicitySkewMatrix a q).transpose = -nonholonomicitySkewMatrix a q := by
  ext k j; simp [neg_sub]

/-- Exterior-derivative formula for `lagrangianDeriv` of a linear homogeneous constraint:
$\mathcal{D}_j g = \sum_{k=1}^n (\partial_{q_k} a_j - \partial_{q_j} a_k) \dot{q}_k$. -/
theorem lagrangianDeriv_linearHomogConstraint_eq
    {a : Fin n → (Fin n → ℝ) → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (ha : ∀ k : Fin n, DifferentiableAt ℝ (a k) (q t))
    (hq : DifferentiableAt ℝ q t) (j : Fin n) :
    lagrangianDeriv j (linearHomogConstraint a) q t =
      ∑ k : Fin n, (partialDeriv k (a j) (q t) - partialDeriv j (a k) (q t)) * deriv q t k := by
  have hfun : linearHomogConstraint a =
      linearConstraint (fun (_ : Fin 1) k q' _ ↦ a k q') (fun _ _ _ ↦ 0) 0 := by
    ext q' v' s
    rw [linearHomogConstraint_apply, linearConstraint_apply, add_zero]
  have hlin := lagrangianDeriv_linearConstraint
    (a := fun (_ : Fin 1) k q' _ ↦ a k q') (b := fun _ _ _ ↦ 0) 0 j
    (fun k ↦ ha k) (differentiableAt_const 0)
  have hcomp : deriv (fun s ↦ a j (q s)) t =
      ∑ k : Fin n, partialDeriv k (a j) (q t) * deriv q t k := by
    have hd : deriv (fun s ↦ a j (q s)) t = fderiv ℝ (a j) (q t) (deriv q t) := by
      simpa [Function.comp_def] using
        ((ha j).hasFDerivAt.comp t hq.hasDerivAt.hasFDerivAt).hasDerivAt.deriv
    rw [hd, fderiv_apply_eq_dotProduct_grad]
    rfl
  rw [hfun, hlin, hcomp, partialDeriv_const, add_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Matrix pairing identity:
$\sum_j (\mathcal{D}_j g)\,\delta q_j = \dot{q} \cdot (\mathbb{A}(q)\,\delta q)$. -/
theorem sum_lagrangianDeriv_linearHomogConstraint_eq_dotProduct_mulVec
    {a : Fin n → (Fin n → ℝ) → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (ha : ∀ k : Fin n, DifferentiableAt ℝ (a k) (q t))
    (hq : DifferentiableAt ℝ q t) (dq : Fin n → ℝ) :
    ∑ j : Fin n, lagrangianDeriv j (linearHomogConstraint a) q t * dq j =
      dotProduct (deriv q t) ((nonholonomicitySkewMatrix a (q t)).mulVec dq) := by
  simp_rw [lagrangianDeriv_linearHomogConstraint_eq ha hq, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, nonholonomicitySkewMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Collinearity annihilation: $\sum_j (\mathcal{D}_j g)\,\delta q_j = 0$ whenever
$\delta q = c\,\dot{q}$ or $\dot{q} = c\,\delta q$. -/
theorem sum_lagrangianDeriv_linearHomogConstraint_eq_zero_of_smul
    {a : Fin n → (Fin n → ℝ) → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (ha : ∀ k : Fin n, DifferentiableAt ℝ (a k) (q t))
    (hq : DifferentiableAt ℝ q t) {dq : Fin n → ℝ}
    (hsmul : (∃ c : ℝ, dq = c • deriv q t) ∨ (∃ c : ℝ, deriv q t = c • dq)) :
    ∑ j : Fin n, lagrangianDeriv j (linearHomogConstraint a) q t * dq j = 0 := by
  rw [sum_lagrangianDeriv_linearHomogConstraint_eq_dotProduct_mulVec ha hq dq]
  rcases hsmul with ⟨c, rfl⟩ | ⟨c, hc⟩
  · rw [Matrix.mulVec_smul, dotProduct_smul,
      dotProduct_mulVec_self_of_transpose_eq_neg (transpose_nonholonomicitySkewMatrix a (q t)),
      smul_zero]
  · rw [hc, smul_dotProduct,
      dotProduct_mulVec_self_of_transpose_eq_neg (transpose_nonholonomicitySkewMatrix a (q t)),
      smul_zero]

/-- Algebraic $n = 2$ skew-matrix vanishing: when $n = 2$, $(a_0(q), a_1(q)) \neq (0, 0)$,
$g(q, v, 0) = 0$, and $\delta^{(c)} g = 0$, the skew pairing $v \cdot (\mathbb{A}(q)\,\delta q)$
vanishes unconditionally. -/
theorem dotProduct_nonholonomicitySkewMatrix_fin_two_eq_zero
    (a : Fin 2 → (Fin 2 → ℝ) → ℝ) (q v dq : Fin 2 → ℝ)
    (ha : a 0 q ≠ 0 ∨ a 1 q ≠ 0)
    (hv : linearHomogConstraint a q v 0 = 0)
    (hdq : cetaevVar (linearHomogConstraint a) (fun _ ↦ q) (fun _ ↦ dq) 0 = 0) :
    dotProduct v ((nonholonomicitySkewMatrix a q).mulVec dq) = 0 := by
  rw [linearHomogConstraint_apply, Fin.sum_univ_two] at hv
  rw [cetaevVar_apply, Fin.sum_univ_two, velPartial_linearHomogConstraint,
    velPartial_linearHomogConstraint] at hdq
  have hdet : v 0 * dq 1 - v 1 * dq 0 = 0 := by
    rcases ha with h0 | h1
    · apply mul_left_cancel₀ h0
      rw [mul_zero]
      linear_combination dq 1 * hv - v 1 * hdq
    · apply mul_left_cancel₀ h1
      rw [mul_zero]
      linear_combination -dq 0 * hv + v 0 * hdq
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, nonholonomicitySkewMatrix_apply,
    sub_self, zero_mul, zero_add, add_zero]
  linear_combination (partialDeriv 0 (a 1) q - partialDeriv 1 (a 0) q) * hdet

/-- Trajectory $n = 2$ vanishing: in dimension $2$, every regular linear homogeneous constraint is
integrable, so $\sum_{j=0}^1 (\mathcal{D}_j g)\,\delta q_j = 0$ along any solution of $g = 0$ and
$\delta^{(c)} g = 0$. -/
theorem sum_lagrangianDeriv_linearHomogConstraint_fin_two_eq_zero
    {a : Fin 2 → (Fin 2 → ℝ) → ℝ} {q : ℝ → Fin 2 → ℝ} {t : ℝ}
    (ha_diff : ∀ k : Fin 2, DifferentiableAt ℝ (a k) (q t))
    (hq : DifferentiableAt ℝ q t)
    (ha0 : a 0 (q t) ≠ 0 ∨ a 1 (q t) ≠ 0)
    (hg : linearHomogConstraint a (q t) (deriv q t) t = 0)
    {dq : Fin 2 → ℝ}
    (hdq : cetaevVar (linearHomogConstraint a) q (fun _ ↦ dq) t = 0) :
    ∑ j : Fin 2, lagrangianDeriv j (linearHomogConstraint a) q t * dq j = 0 := by
  rw [sum_lagrangianDeriv_linearHomogConstraint_eq_dotProduct_mulVec ha_diff hq dq]
  refine dotProduct_nonholonomicitySkewMatrix_fin_two_eq_zero a (q t) (deriv q t) dq ha0 ?_ ?_
  · simpa only [linearHomogConstraint_apply] using hg
  · simpa only [cetaevVar_apply, velPartial_linearHomogConstraint] using hdq

/-- Non-integrability witness in dimension $3$: for $a(q) = (-q_1, 0, 1)$, both the constraint
$g = 0$ and the Četaev condition $\delta^{(c)} g = 0$ hold, yet
$\sum_{j=0}^2 (\mathcal{D}_j g)\,\delta q_j \neq 0$. -/
theorem exists_linearHomogConstraint_fin_three_sum_lagrangianDeriv_ne_zero :
    ∃ (a : Fin 3 → (Fin 3 → ℝ) → ℝ) (q : ℝ → Fin 3 → ℝ) (dq : Fin 3 → ℝ) (t : ℝ),
      (∀ k : Fin 3, ContDiff ℝ 2 (a k)) ∧
      linearHomogConstraint a (q t) (deriv q t) t = 0 ∧
      cetaevVar (linearHomogConstraint a) q (fun _ ↦ dq) t = 0 ∧
      ∑ j : Fin 3, lagrangianDeriv j (linearHomogConstraint a) q t * dq j ≠ 0 := by
  let a : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k x ↦ if k = 0 then -x 1 else if k = 1 then 0 else 1
  let q : ℝ → Fin 3 → ℝ := fun s ↦ ![0, s, 0]
  let dq : Fin 3 → ℝ := ![1, 0, 0]
  have ha_cd : ∀ k : Fin 3, ContDiff ℝ 2 (a k) := fun k ↦ by
    fin_cases k
    · exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).neg
    · exact contDiff_const
    · exact contDiff_const
  have hq_all : ∀ s : ℝ, DifferentiableAt ℝ q s := fun s ↦
    differentiableAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact differentiableAt_const _
      · exact differentiableAt_id
      · exact differentiableAt_const _
  have hderiv : deriv q 0 = ![0, 1, 0] := by
    ext i; rw [← deriv_pi_apply (hq_all 0) i]
    fin_cases i <;> simp [q]
  have hg0 : linearHomogConstraint a (q 0) (deriv q 0) 0 = 0 := by
    rw [linearHomogConstraint_apply, Fin.sum_univ_three, hderiv]
    norm_num [a, q]
  have hcet : cetaevVar (linearHomogConstraint a) q (fun _ ↦ dq) 0 = 0 := by
    rw [cetaevVar_apply, Fin.sum_univ_three]
    simp only [velPartial_linearHomogConstraint]
    norm_num [a, q, dq]
  have hsum : ∑ j : Fin 3, lagrangianDeriv j (linearHomogConstraint a) q 0 * dq j ≠ 0 := by
    rw [Fin.sum_univ_three]
    have hdq1 : dq 1 = 0 := rfl
    have hdq2 : dq 2 = 0 := rfl
    have hld0 : lagrangianDeriv 0 (linearHomogConstraint a) q 0 = -1 := by
      rw [lagrangianDeriv_linearHomogConstraint_eq
        (fun k ↦ (ha_cd k).differentiable (by norm_num) (q 0)) (hq_all 0) 0,
        Fin.sum_univ_three, hderiv]
      have ha0_fun : a 0 = fun x : Fin 3 → ℝ ↦ -x 1 := rfl
      have ha1_fun : a 1 = fun _ : Fin 3 → ℝ ↦ 0 := rfl
      have hp10 : partialDeriv 1 (a 0) (q 0) = -1 := by
        rw [ha0_fun, partialDeriv_neg, partialDeriv_coord_self]
      have hp01 : partialDeriv 0 (a 1) (q 0) = 0 := by
        rw [ha1_fun, partialDeriv_const]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, mul_one, zero_add, add_zero, hp10, hp01, sub_zero]
    rw [hdq1, hdq2, hld0]
    norm_num [dq]
  exact ⟨a, q, dq, 0, ha_cd, hg0, hcet, hsum⟩

end LinearHomogConstraints

/-! ### Exact constraints -/

section ExactConstraints

variable {n : ℕ}

/-- Exact (holonomic velocity-level) constraint $\dot{f}(q, v, t)$ associated with $f(q, t)$. -/
noncomputable def exactConstraint (f : (Fin n → ℝ) → ℝ → ℝ) :
    (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ :=
  totalTimeJet f

theorem exactConstraint_def (f : (Fin n → ℝ) → ℝ → ℝ) :
    exactConstraint f = totalTimeJet f := by rfl

@[simp, grind =] theorem exactConstraint_apply (f : (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) :
    exactConstraint f q v t = totalTimeJet f q v t := by rfl

/-- Lagrangian derivative of an exact constraint vanishes identically:
$\mathcal{D}_i \dot{f}(q)(t) = 0$. -/
theorem lagrangianDeriv_exactConstraint_eq_zero (i : Fin n)
    {f : (Fin n → ℝ) → ℝ → ℝ} {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) :
    lagrangianDeriv i (exactConstraint f) q t = 0 :=
  lagrangianDeriv_totalTimeJet_eq_zero i hf hq

/-- Fundamental transpositional rule specialized to an exact constraint `exactConstraint f`. -/
theorem transpositionalRule_exactConstraint
    {f : (Fin n → ℝ) → ℝ → ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ dq t) :
    totalVar (exactConstraint f) q dq ddq t -
        deriv (fun s ↦ cetaevVar (exactConstraint f) q dq s) t =
      ∑ i : Fin n, partialDeriv i (fun q' ↦ f q' t) (q t) *
        (ddq t i - deriv (fun s ↦ dq s i) t) := by
  have hv : ∀ i : Fin n,
      DifferentiableAt ℝ (fun s ↦ velPartial i (exactConstraint f) (q s) (deriv q s) s) t :=
    fun i ↦ by
      rw [exactConstraint_def]
      simp only [velPartial_totalTimeJet]
      exact differentiableAt_posPartial_curve hf hq i
  have htr := transpositionalRule_of_differentiableAt (ddq := ddq) hv (differentiableAt_pi.mp hdq)
  rw [exactConstraint_def] at htr ⊢
  simp only [velPartial_totalTimeJet, lagrangianDeriv_totalTimeJet_eq_zero _ hf hq, zero_mul,
    Finset.sum_const_zero, sub_zero] at htr
  exact htr

/-- Isochronous virtual variation $\delta^{(v)} f = \sum_{j=1}^n \partial_{q_j} f(q, t)\,\delta q_j$
of a state–time function $f(q, t)$. -/
noncomputable def stateTimeVar (f : (Fin n → ℝ) → ℝ → ℝ) (q dq : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin n, partialDeriv j (fun q' ↦ f q' t) (q t) * dq t j

theorem stateTimeVar_def (f : (Fin n → ℝ) → ℝ → ℝ) (q dq : ℝ → Fin n → ℝ) :
    stateTimeVar f q dq =
      fun t ↦ ∑ j : Fin n, partialDeriv j (fun q' ↦ f q' t) (q t) * dq t j := by rfl

@[simp, grind =] theorem stateTimeVar_apply (f : (Fin n → ℝ) → ℝ → ℝ)
    (q dq : ℝ → Fin n → ℝ) (t : ℝ) :
    stateTimeVar f q dq t =
      ∑ j : Fin n, partialDeriv j (fun q' ↦ f q' t) (q t) * dq t j := by rfl

/-- Identification $\delta^{(v)} f = \delta^{(c)} \dot{f}$. -/
theorem stateTimeVar_eq_cetaevVar_exactConstraint
    (f : (Fin n → ℝ) → ℝ → ℝ) (q dq : ℝ → Fin n → ℝ) (t : ℝ) :
    stateTimeVar f q dq t = cetaevVar (exactConstraint f) q dq t := by
  rw [exactConstraint_def]
  simp only [stateTimeVar_apply, cetaevVar_apply, velPartial_totalTimeJet]

/-- Transpositional defect identity for a state–time function:
$\frac{d}{dt}(\delta^{(v)} f) - \delta^{(v)} \dot{f} =
-\sum_{j=1}^n \frac{\partial f}{\partial q_j} (\delta \dot{q}_j - \frac{d}{dt}\delta q_j)$. -/
theorem deriv_stateTimeVar_sub_totalVar_exactConstraint_eq
    {f : (Fin n → ℝ) → ℝ → ℝ} {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ dq t) :
    deriv (fun s ↦ stateTimeVar f q dq s) t - totalVar (exactConstraint f) q dq ddq t =
      -∑ j : Fin n, partialDeriv j (fun q' ↦ f q' t) (q t) *
        (ddq t j - deriv (fun s ↦ dq s j) t) := by
  have hfun : (fun s ↦ stateTimeVar f q dq s) = fun s ↦ cetaevVar (exactConstraint f) q dq s :=
    funext fun s ↦ stateTimeVar_eq_cetaevVar_exactConstraint f q dq s
  rw [hfun, ← neg_sub (totalVar (exactConstraint f) q dq ddq t),
    transpositionalRule_exactConstraint hf hq hdq]

/-- Universal commutation criterion: $\frac{d}{dt}(\delta^{(v)} f) = \delta^{(v)} \dot{f}$ holds
for all $C^2$ functions $f(q, t)$ if and only if Lagrange commutation
$\delta \dot{q}_i = \frac{d}{dt}\delta q_i$ holds at `t`. -/
theorem forall_deriv_stateTimeVar_eq_iff_satisfiesCommutation
    {q dq ddq : ℝ → Fin n → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ dq t) :
    (∀ f : (Fin n → ℝ) → ℝ → ℝ,
      ContDiff ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) →
      deriv (fun s ↦ stateTimeVar f q dq s) t = totalVar (exactConstraint f) q dq ddq t) ↔
    SatisfiesCommutation dq ddq t := by
  rw [satisfiesCommutation_iff]
  constructor
  · intro hforall i
    let f : (Fin n → ℝ) → ℝ → ℝ := fun q' _ ↦ q' i
    have hf : ContDiff ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) :=
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp contDiff_fst
    have hdiff := deriv_stateTimeVar_sub_totalVar_exactConstraint_eq (ddq := ddq)
      (hf.contDiffAt (x := (q t, t))) hq hdq
    rw [hforall f hf, sub_self] at hdiff
    have hsum : ∑ j : Fin n, partialDeriv j (fun q' ↦ f q' t) (q t) *
        (ddq t j - deriv (fun s ↦ dq s j) t) = ddq t i - deriv (fun s ↦ dq s i) t := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by
        rw [show (fun q' ↦ f q' t) = fun q' : Fin n → ℝ ↦ q' i from rfl,
          partialDeriv_coord_of_ne hji, zero_mul]]
      rw [show (fun q' ↦ f q' t) = fun q' : Fin n → ℝ ↦ q' i from rfl,
        partialDeriv_coord_self, one_mul]
    rw [hsum] at hdiff
    linarith
  · intro hcomm f hf
    have hdiff := deriv_stateTimeVar_sub_totalVar_exactConstraint_eq (ddq := ddq)
      (hf.contDiffAt (x := (q t, t))) hq hdq
    have hzero : ∑ j : Fin n, partialDeriv j (fun q' ↦ f q' t) (q t) *
        (ddq t j - deriv (fun s ↦ dq s j) t) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hcomm j, sub_self, mul_zero]
    rw [hzero, neg_zero] at hdiff
    exact sub_eq_zero.mp hdiff

end ExactConstraints

/-! ### Integrating factors -/

section IntegratingFactors

variable {n : ℕ}

/-- Integrating factor relation $\phi(q, t)\,g(q, v, t) = \dot{f}(q, v, t)$. -/
def IsIntegratingFactor (φ f : (Fin n → ℝ) → ℝ → ℝ)
    (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) : Prop :=
  ∀ q v t, φ q t * g q v t = totalTimeJet f q v t

theorem isIntegratingFactor_def (φ f : (Fin n → ℝ) → ℝ → ℝ)
    (g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) :
    IsIntegratingFactor φ f g ↔ ∀ q v t, φ q t * g q v t = totalTimeJet f q v t := by rfl

@[grind =] theorem isIntegratingFactor_iff
    {φ f : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} :
    IsIntegratingFactor φ f g ↔ ∀ q v t, φ q t * g q v t = totalTimeJet f q v t := by rfl

/-- Coefficient identification for an affine Pfaffian constraint admitting an integrating factor:
$\phi\,a_i = \partial_{q_i} f$ and $\phi\,b = \partial_t f$. -/
theorem isIntegratingFactor_linear_coeffs
    {φ f : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {a : Fin n → (Fin n → ℝ) → ℝ → ℝ} {b : (Fin n → ℝ) → ℝ → ℝ}
    (hif : IsIntegratingFactor φ f g)
    {q : Fin n → ℝ} {t : ℝ}
    (hg : ∀ v : Fin n → ℝ, g q v t = ∑ j : Fin n, a j q t * v j + b q t)
    (i : Fin n) :
    φ q t * a i q t = partialDeriv i (fun q' ↦ f q' t) q ∧
      φ q t * b q t = deriv (fun s ↦ f q s) t := by
  have hb : φ q t * b q t = deriv (fun s ↦ f q s) t := by
    have h0 := hif q 0 t
    rw [hg 0, totalTimeJet_apply] at h0
    simpa only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] using h0
  have ha : φ q t * a i q t = partialDeriv i (fun q' ↦ f q' t) q := by
    have hi := hif q (Pi.single i 1) t
    rw [hg (Pi.single i 1), totalTimeJet_apply] at hi
    have hsum1 : ∑ j : Fin n, a j q t * (Pi.single i (1 : ℝ) : Fin n → ℝ) j = a i q t := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by
        rw [Pi.single_eq_of_ne hji, mul_zero]]
      rw [Pi.single_eq_same, mul_one]
    have hsum2 : ∑ j : Fin n, partialDeriv j (fun q' ↦ f q' t) q *
        (Pi.single i (1 : ℝ) : Fin n → ℝ) j = partialDeriv i (fun q' ↦ f q' t) q := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by
        rw [Pi.single_eq_of_ne hji, mul_zero]]
      rw [Pi.single_eq_same, mul_one]
    rw [hsum1, hsum2, mul_add, hb] at hi
    exact add_right_cancel hi
  exact ⟨ha, hb⟩

/-- Spatial Frobenius-type closure identity for an integrating factor:
$\phi\,(\partial_{q_j} a_i - \partial_{q_i} a_j) =
a_j\,\partial_{q_i} \phi - a_i\,\partial_{q_j} \phi$. -/
theorem isIntegratingFactor_closure_pos
    {φ f : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {a : Fin n → (Fin n → ℝ) → ℝ → ℝ} {b : (Fin n → ℝ) → ℝ → ℝ}
    {q : Fin n → ℝ} {t : ℝ} (i j : Fin n)
    (hif : IsIntegratingFactor φ f g)
    (hg : ∀ q' v s, g q' v s = ∑ k : Fin n, a k q' s * v k + b q' s)
    (hφ : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ φ p.1 p.2) (q, t))
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q, t))
    (ha : ∀ k : Fin n, ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ a k p.1 p.2) (q, t)) :
    φ q t * (partialDeriv j (fun q' ↦ a i q' t) q - partialDeriv i (fun q' ↦ a j q' t) q) =
      a j q t * partialDeriv i (fun q' ↦ φ q' t) q -
        a i q t * partialDeriv j (fun q' ↦ φ q' t) q := by
  have hij : partialDeriv j (fun q' ↦ partialDeriv i (fun x ↦ f x t) q') q =
      partialDeriv j (fun q' ↦ φ q' t) q * a i q t +
        φ q t * partialDeriv j (fun q' ↦ a i q' t) q := by
    have hfun : (fun q' ↦ partialDeriv i (fun x ↦ f x t) q') = fun q' ↦ φ q' t * a i q' t :=
      funext fun q' ↦ (isIntegratingFactor_linear_coeffs hif (hg q' · t) i).1.symm
    rw [hfun,
      partialDeriv_mul j (differentiableAt_pos_slice2 hφ) (differentiableAt_pos_slice2 (ha i))]
  have hji : partialDeriv i (fun q' ↦ partialDeriv j (fun x ↦ f x t) q') q =
      partialDeriv i (fun q' ↦ φ q' t) q * a j q t +
        φ q t * partialDeriv i (fun q' ↦ a j q' t) q := by
    have hfun : (fun q' ↦ partialDeriv j (fun x ↦ f x t) q') = fun q' ↦ φ q' t * a j q' t :=
      funext fun q' ↦ (isIntegratingFactor_linear_coeffs hif (hg q' · t) j).1.symm
    rw [hfun,
      partialDeriv_mul i (differentiableAt_pos_slice2 hφ) (differentiableAt_pos_slice2 (ha j))]
  have hcomm := partialDeriv_comm (contDiffAt_pos_slice hf) j i
  linarith

/-- Mixed space–time Frobenius-type closure identity for an integrating factor:
$\phi\,(\partial_t a_i - \partial_{q_i} b) = b\,\partial_{q_i} \phi - a_i\,\partial_t \phi$. -/
theorem isIntegratingFactor_closure_time
    {φ f : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {a : Fin n → (Fin n → ℝ) → ℝ → ℝ} {b : (Fin n → ℝ) → ℝ → ℝ}
    {q : Fin n → ℝ} {t : ℝ} (i : Fin n)
    (hif : IsIntegratingFactor φ f g)
    (hg : ∀ q' v s, g q' v s = ∑ k : Fin n, a k q' s * v k + b q' s)
    (hφ : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ φ p.1 p.2) (q, t))
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q, t))
    (ha : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ a i p.1 p.2) (q, t))
    (hb : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ b p.1 p.2) (q, t)) :
    φ q t * (deriv (fun s ↦ a i q s) t - partialDeriv i (fun q' ↦ b q' t) q) =
      b q t * partialDeriv i (fun q' ↦ φ q' t) q -
        a i q t * deriv (fun s ↦ φ q s) t := by
  have ht : deriv (fun s ↦ partialDeriv i (fun x ↦ f x s) q) t =
      deriv (fun s ↦ φ q s) t * a i q t + φ q t * deriv (fun s ↦ a i q s) t := by
    have hfun : (fun s ↦ partialDeriv i (fun x ↦ f x s) q) = fun s ↦ φ q s * a i q s :=
      funext fun s ↦ (isIntegratingFactor_linear_coeffs hif (hg q · s) i).1.symm
    rw [hfun, deriv_mul_fun (differentiableAt_time_slice2 hφ) (differentiableAt_time_slice2 ha)]
  have hq' : partialDeriv i (fun q' ↦ deriv (fun s ↦ f q' s) t) q =
      partialDeriv i (fun q' ↦ φ q' t) q * b q t +
        φ q t * partialDeriv i (fun q' ↦ b q' t) q := by
    have hfun : (fun q' ↦ deriv (fun s ↦ f q' s) t) = fun q' ↦ φ q' t * b q' t :=
      funext fun q' ↦ (isIntegratingFactor_linear_coeffs hif (hg q' · t) i).2.symm
    rw [hfun, partialDeriv_mul i (differentiableAt_pos_slice2 hφ) (differentiableAt_pos_slice2 hb)]
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ := fun q' _ s ↦ f q' s
  have hF : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2)
      (q, (0 : Fin n → ℝ), t) :=
    hf.comp (q, (0 : Fin n → ℝ), t)
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hcomm : partialDeriv i (fun q' ↦ deriv (fun s ↦ f q' s) t) q =
      deriv (fun s ↦ partialDeriv i (fun x ↦ f x s) q) t := by
    simpa only [posPartial_apply, timePartial_apply] using posPartial_timePartial_comm hF i
  linarith

/-- General Lagrangian derivative identity for an integrating factor:
$\phi\,\mathcal{D}_j g = g\,\partial_{q_j} \phi - \dot{\phi}\,\partial_{v_j} g$. -/
theorem mul_lagrangianDeriv_of_isIntegratingFactor (j : Fin n)
    {φ f : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hif : IsIntegratingFactor φ f g)
    (hφ_q : DifferentiableAt ℝ (fun q' ↦ φ q' t) (q t))
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ (q s) s) t)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q t, t))
    (hg : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t) :
    φ (q t) t * lagrangianDeriv j g q t =
      g (q t) (deriv q t) t * partialDeriv j (fun q' ↦ φ q' t) (q t) -
        deriv (fun s ↦ φ (q s) s) t * velPartial j g (q t) (deriv q t) t := by
  have hprod : (fun q' v' s ↦ φ q' s * g q' v' s) = totalTimeJet f :=
    funext fun q' ↦ funext fun v' ↦ funext fun s ↦ hif q' v' s
  have hmul := lagrangianDeriv_stateTime_mul j hφ_q hφ_t hg hq hdq
  rw [hprod, lagrangianDeriv_totalTimeJet_eq_zero j hf hq] at hmul
  linarith

/-- On the constraint locus $g(q(t), \dot{q}(t), t) = 0$,
$\phi\,\mathcal{D}_j g = -\dot{\phi}\,\partial_{v_j} g$. -/
theorem mul_lagrangianDeriv_of_isIntegratingFactor_of_eq_zero (j : Fin n)
    {φ f : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q : ℝ → Fin n → ℝ} {t : ℝ}
    (hif : IsIntegratingFactor φ f g)
    (hφ_q : DifferentiableAt ℝ (fun q' ↦ φ q' t) (q t))
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ (q s) s) t)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q t, t))
    (hg : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hg0 : g (q t) (deriv q t) t = 0) :
    φ (q t) t * lagrangianDeriv j g q t =
      -deriv (fun s ↦ φ (q s) s) t * velPartial j g (q t) (deriv q t) t := by
  rw [mul_lagrangianDeriv_of_isIntegratingFactor j hif hφ_q hφ_t hf hg hq hdq, hg0, zero_mul,
    zero_sub, neg_mul]

/-- Integrating-factor annihilator theorem: if $\phi(q, t)\,g(q, v, t) = \dot{f}(q, v, t)$ with
$\phi(q(t), t) \neq 0$, then along any state satisfying $g = 0$ and the Četaev condition
$\delta^{(c)} g = 0$, we have $\sum_{j=1}^n (\mathcal{D}_j g)\,\delta q_j = 0$. -/
theorem sum_lagrangianDeriv_eq_zero_of_isIntegratingFactor
    {φ f : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q dq : ℝ → Fin n → ℝ} {t : ℝ}
    (hif : IsIntegratingFactor φ f g)
    (hφ_q : DifferentiableAt ℝ (fun q' ↦ φ q' t) (q t))
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ (q s) s) t)
    (hf : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2) (q t, t))
    (hg : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ g p.1 p.2.1 p.2.2)
      (q t, deriv q t, t))
    (hq : DifferentiableAt ℝ q t) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hg0 : g (q t) (deriv q t) t = 0)
    (hcet : cetaevVar g q dq t = 0) (hφ0 : φ (q t) t ≠ 0) :
    ∑ j : Fin n, lagrangianDeriv j g q t * dq t j = 0 := by
  have hmul : φ (q t) t * ∑ j : Fin n, lagrangianDeriv j g q t * dq t j = 0 := by
    rw [Finset.mul_sum]
    have hterm : ∀ j : Fin n,
        φ (q t) t * (lagrangianDeriv j g q t * dq t j) =
          -deriv (fun s ↦ φ (q s) s) t * (velPartial j g (q t) (deriv q t) t * dq t j) := by
      intro j
      rw [← mul_assoc,
        mul_lagrangianDeriv_of_isIntegratingFactor_of_eq_zero j hif hφ_q hφ_t hf hg hq hdq hg0,
        mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum, ← cetaevVar_apply, hcet, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hφ0

end IntegratingFactors

end PaperLib.Dynamics
