module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Affine Lie Superalgebra $\widehat{A}(1,1)$: Cartan Subalgebra, Root System, and Admissible Weights

Formalizes the $4$-dimensional Cartan subalgebra $\mathfrak{h}$ (identified with $\mathfrak{h}^*$)
of $\widehat{A}(1,1) = \widehat{(\mathfrak{sl}(2\mid 2)/\mathbb{C}I)}$, its matrix realization in
diagonal supertrace-zero $4\times 4$ matrices modulo $\mathbb{C}I$, the invariant non-degenerate
symmetric bilinear form, simple roots, Cartan coordinates and QHR specialization, affine Weyl
reflections, Kac translations, the spectral-flow twist $w_0 = r_{\alpha_2} t_{\frac{1}{2}\alpha_2}$,
integrable and principal admissible weights of types `I`--`IV`, conformal weights, $J_0$-charges,
central charge, and the integrability/vanishing criterion at $\alpha_0$.

## Main declarations

- `Cartan`, `Cartan.equivFin4`, `Cartan.finrank_eq_four`, `Cartan.finitePart`, `bilinearForm`,
  `bilinearForm_symm`, `bilinearForm_nondegenerate`, `Lambda0`, `theta`, `alpha2`, `delta`,
  `alpha0`, `alpha1`, `alpha3`, `rho`, `alpha2Coroot`, `xQHR`, `simpleRoot`,
  `alpha1_add_alpha2_add_alpha3`, `sum_simpleRoot`, `gramMatrix_simpleRoot`,
  `bilinearForm_rho_simpleRoot`, `bilinearForm_rho_rho`, `bilinearForm_Lambda0_simpleRoot`,
  `bilinearForm_Lambda0_Lambda0`.
- `supertrace`, `sl22Diag`, `sl22ScalarLine`, `sl22CartanMap`, `sl22CartanEquiv`,
  `finrank_sl22Cartan`, `sl22BilinForm`, `sl22DiagDiff`, `sl22Root1`, `sl22Root2`, `sl22Root3`,
  `sl22RootTheta`, `sl22Root1_eq_sl22Root3`, `sl22Root1_eq_half_sub`.
- `finiteCoord`, `coord`, `qhrCoord`, `qhrCoord_eq_coord`, `bilinearForm_finiteCoord_self`,
  `bilinearForm_finiteCoord`, `rTheta`, `rAlpha2`, `kacTransMap`, `kacTrans`, `dotAction`, `w0`.
- `integrableWeight`, `IsIntegrableAt`, `isIntegrable_integrableWeight_iff`,
  `isIntegrableAt_alpha0_iff`, `kacTrans_smul_alpha2Coroot_integrableWeight_add_rho`.
- `AdmissibleType`, `baseSimpleRoots`, `principalAdmissibleWeight`, `principalAdmissibleWeight_eq`,
  `centralCharge`, `jCharge`, `jChargeTw`, `conformalWeight`, `conformalWeightTw`,
  `centralCharge_principalAdmissibleWeight`, `jCharge_principalAdmissibleWeight`,
  `jChargeTw_principalAdmissibleWeight`, `conformalWeight_principalAdmissibleWeight`,
  `conformalWeightTw_principalAdmissibleWeight`, `bilinearForm_alpha0_qhrCoord`,
  `bilinearForm_alpha0_w0_qhrCoord`, `bilinearForm_principalAdmissibleWeight_add_rho_alpha0`,
  `exists_pos_nat_eq_bilinearForm_principalAdmissibleWeight_add_rho_alpha0_iff`.

## References

* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.Algebra.Lie.AffineA11

/-! ### 1. The 4-dimensional Cartan subalgebra, bilinear form, and simple roots -/

/-- The $4$-dimensional complex Cartan subalgebra $\mathfrak{h}$ (identified with $\mathfrak{h}^*$)
of $\widehat{A}(1,1)$ in the basis $(\Lambda_0, \theta, \alpha_2, \delta)$. -/
@[ext]
structure Cartan where
  /-- Coordinate along the fundamental weight $\Lambda_0$. -/
  lam0 : ℂ
  /-- Coordinate along the highest finite root $\theta = \alpha_1 + \alpha_2 + \alpha_3$. -/
  theta : ℂ
  /-- Coordinate along the even finite simple root $\alpha_2$. -/
  alpha2 : ℂ
  /-- Coordinate along the primitive imaginary root $\delta$. -/
  delta : ℂ

namespace Cartan

/-- Inhabited instance on `Cartan`. -/
instance instInhabited : Inhabited Cartan := ⟨⟨0, 0, 0, 0⟩⟩

/-- Additive commutative group structure on `Cartan`. -/
instance instAddCommGroup : AddCommGroup Cartan where
  zero := ⟨0, 0, 0, 0⟩
  add u v := ⟨u.lam0 + v.lam0, u.theta + v.theta, u.alpha2 + v.alpha2, u.delta + v.delta⟩
  neg u := ⟨-u.lam0, -u.theta, -u.alpha2, -u.delta⟩
  sub u v := ⟨u.lam0 - v.lam0, u.theta - v.theta, u.alpha2 - v.alpha2, u.delta - v.delta⟩
  nsmul n u := ⟨n • u.lam0, n • u.theta, n • u.alpha2, n • u.delta⟩
  zsmul z u := ⟨z • u.lam0, z • u.theta, z • u.alpha2, z • u.delta⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul_zero _ := by ext <;> exact zero_nsmul _
  nsmul_succ _ _ := by ext <;> exact succ_nsmul _ _
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Complex vector space structure on `Cartan`. -/
instance instModule : Module ℂ Cartan where
  smul r u := ⟨r * u.lam0, r * u.theta, r * u.alpha2, r * u.delta⟩
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

@[simp, grind =] theorem zero_lam0 : (0 : Cartan).lam0 = 0 := rfl

@[simp, grind =] theorem zero_theta : (0 : Cartan).theta = 0 := rfl

@[simp, grind =] theorem zero_alpha2 : (0 : Cartan).alpha2 = 0 := rfl

@[simp, grind =] theorem zero_delta : (0 : Cartan).delta = 0 := rfl

@[simp, grind =] theorem add_lam0 (u v : Cartan) : (u + v).lam0 = u.lam0 + v.lam0 := rfl

@[simp, grind =] theorem add_theta (u v : Cartan) : (u + v).theta = u.theta + v.theta := rfl

@[simp, grind =] theorem add_alpha2 (u v : Cartan) : (u + v).alpha2 = u.alpha2 + v.alpha2 := rfl

@[simp, grind =] theorem add_delta (u v : Cartan) : (u + v).delta = u.delta + v.delta := rfl

@[simp, grind =] theorem neg_lam0 (u : Cartan) : (-u).lam0 = -u.lam0 := rfl

@[simp, grind =] theorem neg_theta (u : Cartan) : (-u).theta = -u.theta := rfl

@[simp, grind =] theorem neg_alpha2 (u : Cartan) : (-u).alpha2 = -u.alpha2 := rfl

@[simp, grind =] theorem neg_delta (u : Cartan) : (-u).delta = -u.delta := rfl

@[simp, grind =] theorem sub_lam0 (u v : Cartan) : (u - v).lam0 = u.lam0 - v.lam0 := rfl

@[simp, grind =] theorem sub_theta (u v : Cartan) : (u - v).theta = u.theta - v.theta := rfl

@[simp, grind =] theorem sub_alpha2 (u v : Cartan) : (u - v).alpha2 = u.alpha2 - v.alpha2 := rfl

@[simp, grind =] theorem sub_delta (u v : Cartan) : (u - v).delta = u.delta - v.delta := rfl

@[simp, grind =] theorem smul_lam0 (r : ℂ) (u : Cartan) : (r • u).lam0 = r * u.lam0 := rfl

@[simp, grind =] theorem smul_theta (r : ℂ) (u : Cartan) : (r • u).theta = r * u.theta := rfl

@[simp, grind =] theorem smul_alpha2 (r : ℂ) (u : Cartan) : (r • u).alpha2 = r * u.alpha2 := rfl

@[simp, grind =] theorem smul_delta (r : ℂ) (u : Cartan) : (r • u).delta = r * u.delta := rfl

/-- Explicit `ℂ`-linear equivalence `Cartan ≃ₗ[ℂ] (Fin 4 → ℂ)`. -/
@[expose] def equivFin4 : Cartan ≃ₗ[ℂ] (Fin 4 → ℂ) where
  toFun u := ![u.lam0, u.theta, u.alpha2, u.delta]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem equivFin4_apply (u : Cartan) :
    equivFin4 u = ![u.lam0, u.theta, u.alpha2, u.delta] := rfl

@[simp, grind =] theorem equivFin4_symm_apply (f : Fin 4 → ℂ) :
    equivFin4.symm f = ⟨f 0, f 1, f 2, f 3⟩ := rfl

/-- `Cartan` is finite-dimensional over `ℂ`. -/
@[expose] instance instFiniteDimensional : FiniteDimensional ℂ Cartan :=
  Module.Finite.equiv equivFin4.symm

/-- The complex dimension of `Cartan` is `4`. -/
theorem finrank_eq_four : Module.finrank ℂ Cartan = 4 :=
  equivFin4.finrank_eq.trans (Module.finrank_fin_fun ℂ)

/-- The finite-part projection `λ ↦ ⟨0, λ.theta, λ.alpha2, 0⟩` onto $\overline{\mathfrak{h}}$. -/
@[expose] def finitePart (u : Cartan) : Cartan := ⟨0, u.theta, u.alpha2, 0⟩

theorem finitePart_def (u : Cartan) : finitePart u = ⟨0, u.theta, u.alpha2, 0⟩ := rfl

@[simp, grind =] theorem finitePart_lam0 (u : Cartan) : u.finitePart.lam0 = 0 := rfl

@[simp, grind =] theorem finitePart_theta (u : Cartan) : u.finitePart.theta = u.theta := rfl

@[simp, grind =] theorem finitePart_alpha2 (u : Cartan) : u.finitePart.alpha2 = u.alpha2 := rfl

@[simp, grind =] theorem finitePart_delta (u : Cartan) : u.finitePart.delta = 0 := rfl

end Cartan

/-- The invariant symmetric non-degenerate bilinear form on `Cartan`:
`(u | v) = u.lam0 * v.delta + u.delta * v.lam0 + 2 * u.theta * v.theta - 2 * u.alpha2 * v.alpha2`.
-/
@[expose] def bilinearForm : LinearMap.BilinForm ℂ Cartan :=
  LinearMap.mk₂ ℂ
    (fun u v ↦ u.lam0 * v.delta + u.delta * v.lam0 + 2 * u.theta * v.theta -
      2 * u.alpha2 * v.alpha2)
    (fun _ _ _ ↦ by simp only [Cartan.add_lam0, Cartan.add_delta, Cartan.add_theta,
      Cartan.add_alpha2]; ring)
    (fun _ _ _ ↦ by simp only [Cartan.smul_lam0, Cartan.smul_delta, Cartan.smul_theta,
      Cartan.smul_alpha2, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Cartan.add_lam0, Cartan.add_delta, Cartan.add_theta,
      Cartan.add_alpha2]; ring)
    (fun _ _ _ ↦ by simp only [Cartan.smul_lam0, Cartan.smul_delta, Cartan.smul_theta,
      Cartan.smul_alpha2, smul_eq_mul]; ring)

@[simp, grind =] theorem bilinearForm_apply (u v : Cartan) :
    bilinearForm u v =
      u.lam0 * v.delta + u.delta * v.lam0 + 2 * u.theta * v.theta - 2 * u.alpha2 * v.alpha2 :=
  rfl

/-- Symmetry of `bilinearForm`. -/
theorem bilinearForm_symm (u v : Cartan) : bilinearForm u v = bilinearForm v u := by
  simp only [bilinearForm_apply]; ring

/-- Non-degeneracy of `bilinearForm`. -/
theorem bilinearForm_nondegenerate {u : Cartan} (h : ∀ v : Cartan, bilinearForm u v = 0) :
    u = 0 := by
  have h1 := h ⟨0, 0, 0, 1⟩; have h2 := h ⟨1, 0, 0, 0⟩
  have h3 := h ⟨0, 1, 0, 0⟩; have h4 := h ⟨0, 0, 1, 0⟩
  simp only [bilinearForm_apply, mul_one, mul_zero, add_zero, zero_add, sub_zero] at h1 h2 h3 h4
  ext
  · exact h1
  · exact mul_eq_zero.mp h3 |>.resolve_left two_ne_zero
  · exact mul_eq_zero.mp (neg_eq_zero.mp (by simpa using h4)) |>.resolve_left two_ne_zero
  · exact h2

/-- The fundamental weight $\Lambda_0$. -/
@[expose] def Lambda0 : Cartan := ⟨1, 0, 0, 0⟩

/-- The highest finite root $\theta = \alpha_1 + \alpha_2 + \alpha_3$. -/
@[expose] def theta : Cartan := ⟨0, 1, 0, 0⟩

/-- The even finite simple root $\alpha_2$. -/
@[expose] def alpha2 : Cartan := ⟨0, 0, 1, 0⟩

/-- The primitive imaginary root $\delta$. -/
@[expose] def delta : Cartan := ⟨0, 0, 0, 1⟩

/-- The affine simple root $\alpha_0 = \delta - \theta$. -/
@[expose] def alpha0 : Cartan := delta - theta

/-- The odd finite simple root $\alpha_1 = \frac{1}{2}(\theta - \alpha_2)$. -/
@[expose] noncomputable def alpha1 : Cartan := (1 / 2 : ℂ) • (theta - alpha2)

/-- The odd finite simple root $\alpha_3 = \alpha_1$ in $\mathfrak{sl}(2\mid 2)/\mathbb{C}I$. -/
@[expose] noncomputable def alpha3 : Cartan := alpha1

/-- The Weyl vector $\rho = -\frac{1}{2}(\alpha_1 + \alpha_3)$. -/
@[expose] noncomputable def rho : Cartan := -(1 / 2 : ℂ) • (alpha1 + alpha3)

/-- The coroot $\alpha_2^\vee = -\alpha_2$. -/
@[expose] def alpha2Coroot : Cartan := -alpha2

/-- The QHR grading element $x_{\mathrm{QHR}} = \frac{1}{2}\theta$. -/
@[expose] noncomputable def xQHR : Cartan := (1 / 2 : ℂ) • theta

/-- The simple root tuple $(\alpha_0, \alpha_1, \alpha_2, \alpha_3)$ of $\widehat{A}(1,1)$. -/
@[expose] noncomputable def simpleRoot : Fin 4 → Cartan := ![alpha0, alpha1, alpha2, alpha3]

@[simp, grind =] theorem Lambda0_lam0 : Lambda0.lam0 = 1 := rfl

@[simp, grind =] theorem Lambda0_theta : Lambda0.theta = 0 := rfl

@[simp, grind =] theorem Lambda0_alpha2 : Lambda0.alpha2 = 0 := rfl

@[simp, grind =] theorem Lambda0_delta : Lambda0.delta = 0 := rfl

@[simp, grind =] theorem theta_lam0 : theta.lam0 = 0 := rfl

@[simp, grind =] theorem theta_theta : theta.theta = 1 := rfl

@[simp, grind =] theorem theta_alpha2 : theta.alpha2 = 0 := rfl

@[simp, grind =] theorem theta_delta : theta.delta = 0 := rfl

@[simp, grind =] theorem alpha2_lam0 : alpha2.lam0 = 0 := rfl

@[simp, grind =] theorem alpha2_theta : alpha2.theta = 0 := rfl

@[simp, grind =] theorem alpha2_alpha2 : alpha2.alpha2 = 1 := rfl

@[simp, grind =] theorem alpha2_delta : alpha2.delta = 0 := rfl

@[simp, grind =] theorem delta_lam0 : delta.lam0 = 0 := rfl

@[simp, grind =] theorem delta_theta : delta.theta = 0 := rfl

@[simp, grind =] theorem delta_alpha2 : delta.alpha2 = 0 := rfl

@[simp, grind =] theorem delta_delta : delta.delta = 1 := rfl

@[simp, grind =] theorem alpha0_lam0 : alpha0.lam0 = 0 := by simp [alpha0]

@[simp, grind =] theorem alpha0_theta : alpha0.theta = -1 := by simp [alpha0]

@[simp, grind =] theorem alpha0_alpha2 : alpha0.alpha2 = 0 := by simp [alpha0]

@[simp, grind =] theorem alpha0_delta : alpha0.delta = 1 := by simp [alpha0]

@[simp, grind =] theorem alpha1_lam0 : alpha1.lam0 = 0 := by simp [alpha1]

@[simp, grind =] theorem alpha1_theta : alpha1.theta = 1 / 2 := by simp [alpha1]

@[simp, grind =] theorem alpha1_alpha2 : alpha1.alpha2 = -(1 / 2 : ℂ) := by simp [alpha1]

@[simp, grind =] theorem alpha1_delta : alpha1.delta = 0 := by simp [alpha1]

@[simp, grind =] theorem alpha3_eq_alpha1 : alpha3 = alpha1 := rfl

@[simp, grind =] theorem rho_lam0 : rho.lam0 = 0 := by simp [rho]

@[simp, grind =] theorem rho_theta : rho.theta = -(1 / 2 : ℂ) := by simp [rho]; norm_num

@[simp, grind =] theorem rho_alpha2 : rho.alpha2 = 1 / 2 := by simp [rho]; norm_num

@[simp, grind =] theorem rho_delta : rho.delta = 0 := by simp [rho]

@[simp, grind =] theorem alpha2Coroot_lam0 : alpha2Coroot.lam0 = 0 := by simp [alpha2Coroot]

@[simp, grind =] theorem alpha2Coroot_theta : alpha2Coroot.theta = 0 := by simp [alpha2Coroot]

@[simp, grind =] theorem alpha2Coroot_alpha2 : alpha2Coroot.alpha2 = -1 := by simp [alpha2Coroot]

@[simp, grind =] theorem alpha2Coroot_delta : alpha2Coroot.delta = 0 := by simp [alpha2Coroot]

@[simp, grind =] theorem xQHR_lam0 : xQHR.lam0 = 0 := by simp [xQHR]

@[simp, grind =] theorem xQHR_theta : xQHR.theta = 1 / 2 := by simp [xQHR]

@[simp, grind =] theorem xQHR_alpha2 : xQHR.alpha2 = 0 := by simp [xQHR]

@[simp, grind =] theorem xQHR_delta : xQHR.delta = 0 := by simp [xQHR]

@[simp, grind =] theorem simpleRoot_zero : simpleRoot 0 = alpha0 := rfl

@[simp, grind =] theorem simpleRoot_one : simpleRoot 1 = alpha1 := rfl

@[simp, grind =] theorem simpleRoot_two : simpleRoot 2 = alpha2 := rfl

@[simp, grind =] theorem simpleRoot_three : simpleRoot 3 = alpha3 := rfl

@[grind =] theorem bilinearForm_delta_left (u : Cartan) : bilinearForm delta u = u.lam0 := by
  simp

@[grind =] theorem bilinearForm_delta_right (u : Cartan) :
    bilinearForm u delta = u.lam0 := by simp

@[grind =] theorem bilinearForm_Lambda0_left (u : Cartan) :
    bilinearForm Lambda0 u = u.delta := by simp

@[grind =] theorem bilinearForm_Lambda0_right (u : Cartan) :
    bilinearForm u Lambda0 = u.delta := by simp

/-- The finite simple roots sum to the highest root: $\alpha_1 + \alpha_2 + \alpha_3 = \theta$. -/
theorem alpha1_add_alpha2_add_alpha3 : alpha1 + alpha2 + alpha3 = theta := by
  ext <;> simp <;> ring

/-- The affine simple roots sum to $\delta$: $\alpha_0 + \alpha_1 + \alpha_2 + \alpha_3 = \delta$.
-/
theorem sum_simpleRoot : alpha0 + alpha1 + alpha2 + alpha3 = delta := by
  ext <;> simp <;> ring

/-- The Gram matrix of `simpleRoot` is the symmetrized Cartan matrix of $\widehat{A}(1,1)$. -/
theorem gramMatrix_simpleRoot :
    Matrix.of (fun i j : Fin 4 ↦ bilinearForm (simpleRoot i) (simpleRoot j)) =
      Matrix.of ![![2, -1, 0, -1], ![-1, 0, 1, 0], ![0, 1, -2, 1], ![-1, 0, 1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The Weyl vector satisfies $(\rho \mid \alpha_i) = \frac{1}{2}(\alpha_i \mid \alpha_i)$ for
every simple root $\alpha_i$. -/
theorem bilinearForm_rho_simpleRoot (i : Fin 4) :
    bilinearForm rho (simpleRoot i) = (1 / 2 : ℂ) * bilinearForm (simpleRoot i) (simpleRoot i) := by
  fin_cases i <;> simp

/-- The Weyl vector is isotropic: $(\rho \mid \rho) = 0$. -/
theorem bilinearForm_rho_rho : bilinearForm rho rho = 0 := by simp

/-- The fundamental weight satisfies $(\Lambda_0 \mid \alpha_i) = \delta_{i,0}$. -/
theorem bilinearForm_Lambda0_simpleRoot (i : Fin 4) :
    bilinearForm Lambda0 (simpleRoot i) = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp

/-- The fundamental weight is isotropic: $(\Lambda_0 \mid \Lambda_0) = 0$. -/
theorem bilinearForm_Lambda0_Lambda0 : bilinearForm Lambda0 Lambda0 = 0 := by simp

/-! ### 2. Concrete Cartan realization inside $\mathfrak{sl}(2\mid 2) / \mathbb{C}I$ -/

/-- Supertrace $\mathrm{str}(A) = A_{00} + A_{11} - A_{22} - A_{33}$ on $4 \times 4$ complex
matrices with $(2,2)$-grading. -/
@[expose] def supertrace : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℂ] ℂ where
  toFun A := A 0 0 + A 1 1 - A 2 2 - A 3 3
  map_add' _ _ := by simp only [Matrix.add_apply]; ring
  map_smul' _ _ := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp, grind =] theorem supertrace_apply (A : Matrix (Fin 4) (Fin 4) ℂ) :
    supertrace A = A 0 0 + A 1 1 - A 2 2 - A 3 3 := rfl

/-- The diagonal supertrace-zero Cartan subalgebra of $\mathfrak{sl}(2\mid 2)$. -/
@[expose] def sl22Diag : Submodule ℂ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := {A | (∀ i j : Fin 4, i ≠ j → A i j = 0) ∧ supertrace A = 0}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, by simp⟩
  add_mem' hA hB := ⟨fun i j hij ↦ by simp [hA.1 i j hij, hB.1 i j hij],
    by rw [map_add, hA.2, hB.2, add_zero]⟩
  smul_mem' _ _ hA := ⟨fun i j hij ↦ by simp [hA.1 i j hij], by rw [map_smul, hA.2, smul_zero]⟩

theorem mem_sl22Diag_iff (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A ∈ sl22Diag ↔ (∀ i j : Fin 4, i ≠ j → A i j = 0) ∧ supertrace A = 0 := Iff.rfl

/-- The scalar center line $\mathbb{C} I \subseteq \mathfrak{sl}(2\mid 2)_{\mathrm{diag}}$. -/
@[expose] def sl22ScalarLine : Submodule ℂ sl22Diag :=
  Submodule.span ℂ {⟨(1 : Matrix (Fin 4) (Fin 4) ℂ),
    ⟨fun _ _ hij ↦ Matrix.one_apply_ne hij, by simp⟩⟩}

theorem mem_sl22ScalarLine_iff (A : sl22Diag) :
    A ∈ sl22ScalarLine ↔ ∃ c : ℂ, (A : Matrix (Fin 4) (Fin 4) ℂ) = c • 1 := by
  rw [sl22ScalarLine, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, congrArg Subtype.val hc.symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext hc.symm⟩⟩

/-- Canonical projection from `Cartan` to $\mathfrak{sl}(2\mid 2)_{\mathrm{diag}} / \mathbb{C}I$,
sending `u` to the class of $\mathrm{diag}(u.\theta, -u.\theta, -u.\alpha_2, u.\alpha_2)$. -/
@[expose] def sl22CartanMap : Cartan →ₗ[ℂ] (sl22Diag ⧸ sl22ScalarLine) where
  toFun u := Submodule.Quotient.mk ⟨Matrix.diagonal ![u.theta, -u.theta, -u.alpha2, u.alpha2],
    ⟨fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij, by
      simp only [supertrace_apply, Matrix.diagonal_apply_eq]
      change u.theta + -u.theta - -u.alpha2 - u.alpha2 = 0; ring⟩⟩
  map_add' u v := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add]; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp <;> ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  map_smul' r u := by
    change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_smul]; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp
    · simp [Matrix.diagonal_apply_ne _ hij]

theorem sl22CartanMap_apply (u : Cartan) :
    sl22CartanMap u = Submodule.Quotient.mk
      ⟨Matrix.diagonal ![u.theta, -u.theta, -u.alpha2, u.alpha2],
        ⟨fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij, by
          simp only [supertrace_apply, Matrix.diagonal_apply_eq]
          change u.theta + -u.theta - -u.alpha2 - u.alpha2 = 0; ring⟩⟩ := rfl

/-- Linear isomorphism `(Fin 2 → ℂ) ≃ₗ[ℂ] (sl22Diag ⧸ sl22ScalarLine)` showing that
$\overline{\mathfrak{h}} = \mathfrak{sl}(2\mid 2)_{\mathrm{diag}} / \mathbb{C}I$ is
$2$-dimensional. -/
@[expose] noncomputable def sl22CartanEquiv : (Fin 2 → ℂ) ≃ₗ[ℂ] (sl22Diag ⧸ sl22ScalarLine) :=
  LinearEquiv.ofBijective
    { toFun := fun v ↦ sl22CartanMap ⟨0, v 0, v 1, 0⟩
      map_add' := fun _ _ ↦ by rw [← map_add]; congr 1; ext <;> simp
      map_smul' := fun _ _ ↦ by rw [← map_smul]; congr 1; ext <;> simp }
    ⟨by
      rw [injective_iff_map_eq_zero]; intro v hv
      change sl22CartanMap ⟨0, v 0, v 1, 0⟩ = 0 at hv
      rw [sl22CartanMap_apply, Submodule.Quotient.mk_eq_zero, mem_sl22ScalarLine_iff] at hv
      obtain ⟨c, hc⟩ := hv
      have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 0 0) hc
      have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 1 1) hc
      have h2 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 2 2) hc
      have h3 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 3 3) hc
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] at h0 h1 h2 h3
      have h0' : v 0 = c := h0
      have h1' : -v 0 = c := h1
      have h2' : -v 1 = c := h2
      have h3' : v 1 = c := h3
      ext i; fin_cases i
      · change v 0 = 0; linear_combination (h0' - h1') / 2
      · change v 1 = 0; linear_combination (h3' - h2') / 2,
    fun q ↦ by
      obtain ⟨A, rfl⟩ := Submodule.Quotient.mk_surjective (p := sl22ScalarLine) q
      refine ⟨![(A.val 0 0 - A.val 1 1) / 2, (A.val 3 3 - A.val 2 2) / 2], ?_⟩
      change sl22CartanMap ⟨0, _, _, 0⟩ = Submodule.Quotient.mk A
      rw [sl22CartanMap_apply, eq_comm, Submodule.Quotient.eq, mem_sl22ScalarLine_iff]
      refine ⟨(A.val 0 0 + A.val 1 1) / 2, ?_⟩
      have hstr : A.val 0 0 + A.val 1 1 - A.val 2 2 - A.val 3 3 = 0 := A.property.2
      ext i j; by_cases hij : i = j
      · subst hij; fin_cases i
        · change A.val 0 0 - (A.val 0 0 - A.val 1 1) / 2 = (A.val 0 0 + A.val 1 1) / 2 * 1; ring
        · change A.val 1 1 - -((A.val 0 0 - A.val 1 1) / 2) = (A.val 0 0 + A.val 1 1) / 2 * 1; ring
        · change A.val 2 2 - -((A.val 3 3 - A.val 2 2) / 2) = (A.val 0 0 + A.val 1 1) / 2 * 1
          linear_combination -hstr / 2
        · change A.val 3 3 - (A.val 3 3 - A.val 2 2) / 2 = (A.val 0 0 + A.val 1 1) / 2 * 1
          linear_combination -hstr / 2
      · simp [A.property.1 i j hij, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]⟩

/-- The quotient Cartan subalgebra $\overline{\mathfrak{h}} = \mathfrak{sl}(2\mid 2)_{\mathrm{diag}}
/ \mathbb{C}I$ has complex dimension $2$. -/
theorem finrank_sl22Cartan : Module.finrank ℂ (sl22Diag ⧸ sl22ScalarLine) = 2 :=
  sl22CartanEquiv.symm.finrank_eq.trans (Module.finrank_fin_fun ℂ)

/-- The supertrace bilinear form induced on $\overline{\mathfrak{h}} =
\mathfrak{sl}(2\mid 2)_{\mathrm{diag}} / \mathbb{C}I$. -/
@[expose] def sl22BilinForm : LinearMap.BilinForm ℂ (sl22Diag ⧸ sl22ScalarLine) :=
  let diagBilin : LinearMap.BilinForm ℂ sl22Diag :=
    LinearMap.mk₂ ℂ (fun A B ↦ supertrace (A.val * B.val))
      (fun _ _ _ ↦ by simp only [Submodule.coe_add, add_mul, map_add])
      (fun _ _ _ ↦ by simp only [SetLike.val_smul, smul_mul_assoc, map_smul, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [Submodule.coe_add, mul_add, map_add])
      (fun _ _ _ ↦ by simp only [SetLike.val_smul, mul_smul_comm, map_smul, smul_eq_mul])
  Submodule.liftQ sl22ScalarLine
    (LinearMap.flip (Submodule.liftQ sl22ScalarLine (LinearMap.flip diagBilin) fun A hA ↦
      LinearMap.ext fun B ↦ by
        obtain ⟨c, hc⟩ := (mem_sl22ScalarLine_iff A).mp hA
        change diagBilin B A = 0
        change supertrace (B.val * A.val) = 0
        rw [hc, mul_smul_comm, mul_one, map_smul, B.property.2, smul_zero]))
    (fun B hB ↦ LinearMap.ext fun q ↦ Submodule.Quotient.induction_on sl22ScalarLine q fun A ↦ by
      obtain ⟨c, hc⟩ := (mem_sl22ScalarLine_iff B).mp hB
      simp only [LinearMap.flip_apply, LinearMap.zero_apply]
      change supertrace (B.val * A.val) = 0
      rw [hc, smul_mul_assoc, one_mul, map_smul, A.property.2, smul_zero])

theorem sl22BilinForm_mk (A B : sl22Diag) :
    sl22BilinForm (Submodule.Quotient.mk A) (Submodule.Quotient.mk B) =
      supertrace (A.val * B.val) := rfl

/-- The supertrace bilinear form on $\overline{\mathfrak{h}}$ pulls back along `sl22CartanMap`
to the finite part of `bilinearForm`. -/
theorem sl22BilinForm_sl22CartanMap (u v : Cartan) :
    sl22BilinForm (sl22CartanMap u) (sl22CartanMap v) =
      bilinearForm u.finitePart v.finitePart := by
  rw [sl22CartanMap_apply, sl22CartanMap_apply, sl22BilinForm_mk, Matrix.diagonal_mul_diagonal]
  simp only [supertrace_apply, Matrix.diagonal_apply_eq, bilinearForm_apply,
    Cartan.finitePart_lam0, Cartan.finitePart_delta, Cartan.finitePart_theta,
    Cartan.finitePart_alpha2]
  change u.theta * v.theta + -u.theta * -v.theta - -u.alpha2 * -v.alpha2 - u.alpha2 * v.alpha2 = _
  ring

/-- Difference of diagonal entries `(A ↦ A i i - A j j)` descended to
$\mathfrak{sl}(2\mid 2)_{\mathrm{diag}} / \mathbb{C}I$. -/
@[expose] def sl22DiagDiff (i j : Fin 4) : (sl22Diag ⧸ sl22ScalarLine) →ₗ[ℂ] ℂ :=
  Submodule.liftQ sl22ScalarLine
    { toFun := fun A ↦ A.val i i - A.val j j
      map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, Matrix.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    (fun A hA ↦ by
      obtain ⟨c, hc⟩ := (mem_sl22ScalarLine_iff A).mp hA
      change A.val i i - A.val j j = 0; simp [hc])

@[simp, grind =] theorem sl22DiagDiff_mk (i j : Fin 4) (A : sl22Diag) :
    sl22DiagDiff i j (Submodule.Quotient.mk A) = A.val i i - A.val j j := rfl

/-- The simple root functional $\alpha_1 = \varepsilon_1 - \delta_1$ on
$\mathfrak{sl}(2\mid 2)_{\mathrm{diag}} / \mathbb{C}I$. -/
@[expose] def sl22Root1 : (sl22Diag ⧸ sl22ScalarLine) →ₗ[ℂ] ℂ := sl22DiagDiff 0 2

/-- The simple root functional $\alpha_2 = \delta_1 - \delta_2$ on
$\mathfrak{sl}(2\mid 2)_{\mathrm{diag}} / \mathbb{C}I$. -/
@[expose] def sl22Root2 : (sl22Diag ⧸ sl22ScalarLine) →ₗ[ℂ] ℂ := sl22DiagDiff 2 3

/-- The simple root functional $\alpha_3 = \delta_2 - \varepsilon_2$ on
$\mathfrak{sl}(2\mid 2)_{\mathrm{diag}} / \mathbb{C}I$. -/
@[expose] def sl22Root3 : (sl22Diag ⧸ sl22ScalarLine) →ₗ[ℂ] ℂ := sl22DiagDiff 3 1

/-- The highest root functional $\theta = \varepsilon_1 - \varepsilon_2$ on
$\mathfrak{sl}(2\mid 2)_{\mathrm{diag}} / \mathbb{C}I$. -/
@[expose] def sl22RootTheta : (sl22Diag ⧸ sl22ScalarLine) →ₗ[ℂ] ℂ := sl22DiagDiff 0 1

/-- On $\mathfrak{sl}(2\mid 2)_{\mathrm{diag}} / \mathbb{C}I$, $\alpha_1 = \alpha_3$. -/
theorem sl22Root1_eq_sl22Root3 : sl22Root1 = sl22Root3 := by
  ext A
  have hstr : A.val 0 0 + A.val 1 1 - A.val 2 2 - A.val 3 3 = 0 := A.property.2
  simp only [sl22Root1, sl22Root3, LinearMap.comp_apply, Submodule.mkQ_apply, sl22DiagDiff_mk]
  linear_combination hstr

/-- On $\mathfrak{sl}(2\mid 2)_{\mathrm{diag}} / \mathbb{C}I$,
$\alpha_1 = \frac{1}{2}(\theta - \alpha_2)$. -/
theorem sl22Root1_eq_half_sub : sl22Root1 = (1 / 2 : ℂ) • (sl22RootTheta - sl22Root2) := by
  ext A
  have hstr : A.val 0 0 + A.val 1 1 - A.val 2 2 - A.val 3 3 = 0 := A.property.2
  simp only [sl22Root1, sl22RootTheta, sl22Root2, LinearMap.comp_apply, Submodule.mkQ_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, sl22DiagDiff_mk, smul_eq_mul]
  linear_combination hstr / 2

/-- Compatibility of `sl22Root1` with `sl22CartanMap` and `bilinearForm alpha1`. -/
theorem sl22Root1_sl22CartanMap (u : Cartan) :
    sl22Root1 (sl22CartanMap u) = bilinearForm alpha1 u := by
  rw [sl22Root1, sl22CartanMap_apply, sl22DiagDiff_mk]; change u.theta - -u.alpha2 = _; simp

/-- Compatibility of `sl22Root2` with `sl22CartanMap` and `bilinearForm alpha2`. -/
theorem sl22Root2_sl22CartanMap (u : Cartan) :
    sl22Root2 (sl22CartanMap u) = bilinearForm alpha2 u := by
  rw [sl22Root2, sl22CartanMap_apply, sl22DiagDiff_mk]; change -u.alpha2 - u.alpha2 = _; simp; ring

/-- Compatibility of `sl22Root3` with `sl22CartanMap` and `bilinearForm alpha3`. -/
theorem sl22Root3_sl22CartanMap (u : Cartan) :
    sl22Root3 (sl22CartanMap u) = bilinearForm alpha3 u := by
  rw [sl22Root3, sl22CartanMap_apply, sl22DiagDiff_mk]; change u.alpha2 - -u.theta = _; simp; ring

/-- Compatibility of `sl22RootTheta` with `sl22CartanMap` and `bilinearForm theta`. -/
theorem sl22RootTheta_sl22CartanMap (u : Cartan) :
    sl22RootTheta (sl22CartanMap u) = bilinearForm theta u := by
  rw [sl22RootTheta, sl22CartanMap_apply, sl22DiagDiff_mk]
  change u.theta - -u.theta = _; simp; ring

/-! ### 3. Coordinates on $\mathfrak{h}$ and QHR specialization -/

/-- Finite Cartan coordinates $(z_1, z_2) \mapsto \frac{z_2 - z_1}{2}(\alpha_1 + \alpha_3)
- z_1 \alpha_2$. -/
@[expose] noncomputable def finiteCoord (z₁ z₂ : ℂ) : Cartan :=
  ((z₂ - z₁) / 2) • (alpha1 + alpha3) - z₁ • alpha2

theorem finiteCoord_def (z₁ z₂ : ℂ) :
    finiteCoord z₁ z₂ = ((z₂ - z₁) / 2) • (alpha1 + alpha3) - z₁ • alpha2 := rfl

@[simp, grind =] theorem finiteCoord_lam0 (z₁ z₂ : ℂ) : (finiteCoord z₁ z₂).lam0 = 0 := by
  simp [finiteCoord]

@[simp, grind =] theorem finiteCoord_theta (z₁ z₂ : ℂ) :
    (finiteCoord z₁ z₂).theta = (z₂ - z₁) / 2 := by simp [finiteCoord]; ring

@[simp, grind =] theorem finiteCoord_alpha2 (z₁ z₂ : ℂ) :
    (finiteCoord z₁ z₂).alpha2 = -(z₁ + z₂) / 2 := by simp [finiteCoord]; ring

@[simp, grind =] theorem finiteCoord_delta (z₁ z₂ : ℂ) : (finiteCoord z₁ z₂).delta = 0 := by
  simp [finiteCoord]

/-- Full Cartan coordinates
$(\tau, z_1, z_2, t) = 2\pi i (-\tau \Lambda_0 + \mathrm{finiteCoord}(z_1, z_2) + t \delta)$. -/
@[expose] noncomputable def coord (τ z₁ z₂ t : ℂ) : Cartan :=
  (2 * (Real.pi : ℂ) * Complex.I) • (-τ • Lambda0 + finiteCoord z₁ z₂ + t • delta)

theorem coord_def (τ z₁ z₂ t : ℂ) :
    coord τ z₁ z₂ t =
      (2 * (Real.pi : ℂ) * Complex.I) • (-τ • Lambda0 + finiteCoord z₁ z₂ + t • delta) := rfl

@[simp, grind =] theorem coord_lam0 (τ z₁ z₂ t : ℂ) :
    (coord τ z₁ z₂ t).lam0 = 2 * (Real.pi : ℂ) * Complex.I * (-τ) := by simp [coord]

@[simp, grind =] theorem coord_theta (τ z₁ z₂ t : ℂ) :
    (coord τ z₁ z₂ t).theta = 2 * (Real.pi : ℂ) * Complex.I * ((z₂ - z₁) / 2) := by simp [coord]

@[simp, grind =] theorem coord_alpha2 (τ z₁ z₂ t : ℂ) :
    (coord τ z₁ z₂ t).alpha2 = 2 * (Real.pi : ℂ) * Complex.I * (-(z₁ + z₂) / 2) := by
  simp [coord]

@[simp, grind =] theorem coord_delta (τ z₁ z₂ t : ℂ) :
    (coord τ z₁ z₂ t).delta = 2 * (Real.pi : ℂ) * Complex.I * t := by simp [coord]

theorem bilinearForm_alpha1_coord (τ z₁ z₂ t : ℂ) :
    bilinearForm alpha1 (coord τ z₁ z₂ t) = -2 * (Real.pi : ℂ) * Complex.I * z₁ := by simp; ring

theorem bilinearForm_alpha3_coord (τ z₁ z₂ t : ℂ) :
    bilinearForm alpha3 (coord τ z₁ z₂ t) = -2 * (Real.pi : ℂ) * Complex.I * z₁ := by simp; ring

theorem bilinearForm_alpha1_add_alpha2_coord (τ z₁ z₂ t : ℂ) :
    bilinearForm (alpha1 + alpha2) (coord τ z₁ z₂ t) =
      2 * (Real.pi : ℂ) * Complex.I * z₂ := by simp; ring

theorem bilinearForm_alpha2_add_alpha3_coord (τ z₁ z₂ t : ℂ) :
    bilinearForm (alpha2 + alpha3) (coord τ z₁ z₂ t) =
      2 * (Real.pi : ℂ) * Complex.I * z₂ := by simp; ring

theorem bilinearForm_alpha2_coord (τ z₁ z₂ t : ℂ) :
    bilinearForm alpha2 (coord τ z₁ z₂ t) = 2 * (Real.pi : ℂ) * Complex.I * (z₁ + z₂) := by
  simp; ring

theorem bilinearForm_alpha1_add_two_alpha2_add_alpha3_coord (τ z₁ z₂ t : ℂ) :
    bilinearForm (alpha1 + (2 : ℂ) • alpha2 + alpha3) (coord τ z₁ z₂ t) =
      4 * (Real.pi : ℂ) * Complex.I * z₂ := by simp; ring

theorem bilinearForm_delta_coord (τ z₁ z₂ t : ℂ) :
    bilinearForm delta (coord τ z₁ z₂ t) = -2 * (Real.pi : ℂ) * Complex.I * τ := by simp

theorem bilinearForm_Lambda0_coord (τ z₁ z₂ t : ℂ) :
    bilinearForm Lambda0 (coord τ z₁ z₂ t) = 2 * (Real.pi : ℂ) * Complex.I * t := by simp

theorem exp_neg_alpha1_coord (τ z₁ z₂ t : ℂ) :
    Complex.exp (-bilinearForm alpha1 (coord τ z₁ z₂ t)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z₁) := by
  rw [bilinearForm_alpha1_coord]; congr 1; ring

theorem exp_neg_alpha3_coord (τ z₁ z₂ t : ℂ) :
    Complex.exp (-bilinearForm alpha3 (coord τ z₁ z₂ t)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z₁) := by
  rw [bilinearForm_alpha3_coord]; congr 1; ring

theorem exp_neg_alpha1_add_alpha2_coord (τ z₁ z₂ t : ℂ) :
    Complex.exp (-bilinearForm (alpha1 + alpha2) (coord τ z₁ z₂ t)) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z₂) := by
  rw [bilinearForm_alpha1_add_alpha2_coord]; congr 1; ring

theorem exp_neg_alpha2_add_alpha3_coord (τ z₁ z₂ t : ℂ) :
    Complex.exp (-bilinearForm (alpha2 + alpha3) (coord τ z₁ z₂ t)) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * z₂) := by
  rw [bilinearForm_alpha2_add_alpha3_coord]; congr 1; ring

theorem exp_neg_alpha2_coord (τ z₁ z₂ t : ℂ) :
    Complex.exp (-bilinearForm alpha2 (coord τ z₁ z₂ t)) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (z₁ + z₂)) := by
  rw [bilinearForm_alpha2_coord]; congr 1; ring

theorem exp_neg_alpha1_add_two_alpha2_add_alpha3_coord (τ z₁ z₂ t : ℂ) :
    Complex.exp (-bilinearForm (alpha1 + (2 : ℂ) • alpha2 + alpha3) (coord τ z₁ z₂ t)) =
      Complex.exp (-4 * (Real.pi : ℂ) * Complex.I * z₂) := by
  rw [bilinearForm_alpha1_add_two_alpha2_add_alpha3_coord]; congr 1; ring

/-- Self-pairing of finite Cartan coordinates: `(finiteCoord z₁ z₂ | finiteCoord z₁ z₂) = -2 z₁ z₂`.
-/
theorem bilinearForm_finiteCoord_self (z₁ z₂ : ℂ) :
    bilinearForm (finiteCoord z₁ z₂) (finiteCoord z₁ z₂) = -2 * z₁ * z₂ := by simp; ring

/-- Bilinear pairing of two finite Cartan coordinate elements. -/
theorem bilinearForm_finiteCoord (z₁ z₂ w₁ w₂ : ℂ) :
    bilinearForm (finiteCoord z₁ z₂) (finiteCoord w₁ w₂) = -(z₁ * w₂ + z₂ * w₁) := by simp; ring

/-- Quantum Hamiltonian reduction Cartan specialization:
$2\pi i(-\tau \Lambda_0 - \tau x_{\mathrm{QHR}} + z \alpha_2^\vee + \frac{\tau}{2}(x_{\mathrm{QHR}}
\mid x_{\mathrm{QHR}})\delta)$. -/
@[expose] noncomputable def qhrCoord (τ z : ℂ) : Cartan :=
  (2 * (Real.pi : ℂ) * Complex.I) •
    (-τ • Lambda0 - τ • xQHR + z • alpha2Coroot + (τ / 2 * bilinearForm xQHR xQHR) • delta)

theorem qhrCoord_def (τ z : ℂ) :
    qhrCoord τ z =
      (2 * (Real.pi : ℂ) * Complex.I) •
        (-τ • Lambda0 - τ • xQHR + z • alpha2Coroot +
          (τ / 2 * bilinearForm xQHR xQHR) • delta) := rfl

/-- The QHR specialization equals `coord τ (z + τ / 2) (z - τ / 2) (τ / 4)`. -/
theorem qhrCoord_eq_coord (τ z : ℂ) :
    qhrCoord τ z = coord τ (z + τ / 2) (z - τ / 2) (τ / 4) := by
  rw [qhrCoord_def, coord_def]; ext <;> simp <;> ring

/-! ### 4. Affine Weyl reflections, Kac translations, and spectral-flow twist $w_0$ -/

/-- The Weyl reflection $r_\theta$ negating the $\theta$-coordinate. -/
@[expose] def rTheta : Cartan ≃ₗ[ℂ] Cartan where
  toFun u := ⟨u.lam0, -u.theta, u.alpha2, u.delta⟩
  invFun u := ⟨u.lam0, -u.theta, u.alpha2, u.delta⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp

/-- The Weyl reflection $r_{\alpha_2}$ negating the $\alpha_2$-coordinate. -/
@[expose] def rAlpha2 : Cartan ≃ₗ[ℂ] Cartan where
  toFun u := ⟨u.lam0, u.theta, -u.alpha2, u.delta⟩
  invFun u := ⟨u.lam0, u.theta, -u.alpha2, u.delta⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem rTheta_apply (u : Cartan) :
    rTheta u = ⟨u.lam0, -u.theta, u.alpha2, u.delta⟩ := rfl

@[simp, grind =] theorem rAlpha2_apply (u : Cartan) :
    rAlpha2 u = ⟨u.lam0, u.theta, -u.alpha2, u.delta⟩ := rfl

@[simp, grind =] theorem rTheta_symm : rTheta.symm = rTheta := rfl

@[simp, grind =] theorem rAlpha2_symm : rAlpha2.symm = rAlpha2 := rfl

@[grind =] theorem rTheta_rTheta (u : Cartan) : rTheta (rTheta u) = u := by ext <;> simp

@[grind =] theorem rAlpha2_rAlpha2 (u : Cartan) : rAlpha2 (rAlpha2 u) = u := by ext <;> simp

/-- `rTheta` equals the standard reflection along `theta`. -/
theorem rTheta_eq_reflection (v : Cartan) :
    rTheta v = v - (2 * bilinearForm v theta / bilinearForm theta theta) • theta := by
  have hden : bilinearForm theta theta = 2 := by simp
  ext <;> simp [hden]; ring

/-- `rAlpha2` equals the standard reflection along `alpha2`. -/
theorem rAlpha2_eq_reflection (v : Cartan) :
    rAlpha2 v = v - (2 * bilinearForm v alpha2 / bilinearForm alpha2 alpha2) • alpha2 := by
  have hden : bilinearForm alpha2 alpha2 = -2 := by simp
  ext <;> simp [hden]; ring

/-- The reflections `rTheta` and `rAlpha2` commute. -/
theorem rTheta_rAlpha2_comm (v : Cartan) : rTheta (rAlpha2 v) = rAlpha2 (rTheta v) := by
  ext <;> simp

/-- `rTheta` preserves `bilinearForm`. -/
theorem rTheta_preserves_bilinearForm (u v : Cartan) :
    bilinearForm (rTheta u) (rTheta v) = bilinearForm u v := by simp

/-- `rAlpha2` preserves `bilinearForm`. -/
theorem rAlpha2_preserves_bilinearForm (u v : Cartan) :
    bilinearForm (rAlpha2 u) (rAlpha2 v) = bilinearForm u v := by simp

/-- The Kac translation linear map $t_\alpha(\lambda) = \lambda + (\lambda\mid\delta)\alpha
- \big(\frac{1}{2}(\alpha\mid\alpha)(\lambda\mid\delta) + (\lambda\mid\alpha)\big)\delta$. -/
@[expose] noncomputable def kacTransMap (α : Cartan) : Cartan →ₗ[ℂ] Cartan where
  toFun v :=
    v + (bilinearForm v delta) • α -
      ((bilinearForm α α / 2) * bilinearForm v delta + bilinearForm v α) • delta
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

@[simp, grind =] theorem kacTransMap_apply (α v : Cartan) :
    kacTransMap α v = v + (bilinearForm v delta) • α -
      ((bilinearForm α α / 2) * bilinearForm v delta + bilinearForm v α) • delta := rfl

private lemma kacTransMap_comp_of_lam0 {α β : Cartan} (hα : α.lam0 = 0) (hβ : β.lam0 = 0) :
    (kacTransMap β).comp (kacTransMap α) = kacTransMap (α + β) := by
  ext v <;> simp [hα, hβ] <;> ring

/-- Bundled Kac translation automorphism $t_\alpha$ for $\alpha \in \mathfrak{h}$ with
$(\alpha \mid \delta) = \alpha.\mathrm{lam0} = 0$. -/
@[expose] noncomputable def kacTrans (α : Cartan) (hα : α.lam0 = 0) : Cartan ≃ₗ[ℂ] Cartan where
  toLinearMap := kacTransMap α
  invFun := kacTransMap (-α)
  left_inv v := by ext <;> simp [hα]; ring
  right_inv v := by ext <;> simp [hα]; ring

@[simp, grind =] theorem kacTrans_apply (α : Cartan) (hα : α.lam0 = 0) (v : Cartan) :
    kacTrans α hα v = kacTransMap α v := rfl

@[simp, grind =] theorem kacTrans_symm (α : Cartan) (hα : α.lam0 = 0) :
    (kacTrans α hα).symm = kacTrans (-α) (by simp [hα]) := LinearEquiv.ext fun _ ↦ rfl

/-- Kac translations preserve `bilinearForm`. -/
theorem kacTrans_preserves_bilinearForm {α : Cartan} (hα : α.lam0 = 0) (u v : Cartan) :
    bilinearForm (kacTrans α hα u) (kacTrans α hα v) = bilinearForm u v := by simp [hα]; ring

/-- Composition law for Kac translations: $t_\beta \circ t_\alpha = t_{\alpha + \beta}$. -/
theorem kacTrans_add {α β : Cartan} (hα : α.lam0 = 0) (hβ : β.lam0 = 0) (v : Cartan) :
    kacTrans β hβ (kacTrans α hα v) = kacTrans (α + β) (by simp [hα, hβ]) v :=
  LinearMap.congr_fun (kacTransMap_comp_of_lam0 hα hβ) v

/-- The Kac translation by `0` is the identity. -/
@[grind =] theorem kacTrans_zero (v : Cartan) : kacTrans 0 rfl v = v := by simp

theorem kacTrans_smul_alpha2Coroot_Lambda0 (j : ℂ) :
    kacTrans (j • alpha2Coroot) (by simp) Lambda0 = Lambda0 - j • alpha2 + (j ^ 2) • delta := by
  ext <;> simp; ring

theorem kacTrans_smul_alpha2Coroot_alpha1 (j : ℂ) :
    kacTrans (j • alpha2Coroot) (by simp) alpha1 = alpha1 + j • delta := by ext <;> simp

theorem kacTrans_smul_alpha2Coroot_alpha3 (j : ℂ) :
    kacTrans (j • alpha2Coroot) (by simp) alpha3 = alpha3 + j • delta := by ext <;> simp

theorem kacTrans_smul_alpha2Coroot_alpha2 (j : ℂ) :
    kacTrans (j • alpha2Coroot) (by simp) alpha2 = alpha2 - (2 * j) • delta := by
  ext <;> simp; ring

/-- The $\rho$-shifted dot action `w . λ = w (λ + ρ) - ρ`. -/
@[expose] noncomputable def dotAction (w : Cartan ≃ₗ[ℂ] Cartan) (u : Cartan) : Cartan :=
  w (u + rho) - rho

theorem dotAction_def (w : Cartan ≃ₗ[ℂ] Cartan) (u : Cartan) :
    dotAction w u = w (u + rho) - rho := rfl

/-- The spectral-flow twist $w_0 = r_{\alpha_2} t_{\frac{1}{2}\alpha_2}$. -/
@[expose] noncomputable def w0 : Cartan ≃ₗ[ℂ] Cartan :=
  (kacTrans ((1 / 2 : ℂ) • alpha2) (by simp)).trans rAlpha2

theorem w0_def :
    w0 = (kacTrans ((1 / 2 : ℂ) • alpha2) (by simp)).trans rAlpha2 := rfl

/-- The spectral-flow twist `w0` preserves `bilinearForm`. -/
theorem w0_preserves_bilinearForm (u v : Cartan) :
    bilinearForm (w0 u) (w0 v) = bilinearForm u v := by
  rw [w0_def, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    rAlpha2_preserves_bilinearForm, kacTrans_preserves_bilinearForm]

theorem w0_alpha0 : w0 alpha0 = alpha0 := by
  rw [w0_def, LinearEquiv.trans_apply]; ext <;> simp

theorem w0_alpha1 : w0 alpha1 = alpha1 + alpha2 - (1 / 2 : ℂ) • delta := by
  rw [w0_def, LinearEquiv.trans_apply]; ext <;> simp; norm_num

theorem w0_alpha2 : w0 alpha2 = -alpha2 + delta := by
  rw [w0_def, LinearEquiv.trans_apply]; ext <;> simp

theorem w0_alpha3 : w0 alpha3 = alpha2 + alpha3 - (1 / 2 : ℂ) • delta := by
  rw [w0_def, LinearEquiv.trans_apply]; ext <;> simp; norm_num

theorem w0_Lambda0 : w0 Lambda0 = Lambda0 - (1 / 2 : ℂ) • alpha2 + (1 / 4 : ℂ) • delta := by
  rw [w0_def, LinearEquiv.trans_apply]; ext <;> simp; norm_num

theorem w0_delta : w0 delta = delta := by
  rw [w0_def, LinearEquiv.trans_apply]; ext <;> simp

theorem w0_coord (τ z₁ z₂ t : ℂ) :
    w0 (coord τ z₁ z₂ t) = coord τ (-z₂ - τ / 2) (-z₁ - τ / 2) (t - (z₁ + z₂) / 2 - τ / 4) := by
  rw [w0_def, LinearEquiv.trans_apply]; ext <;> simp <;> ring

theorem w0_symm_alpha0 : w0.symm alpha0 = alpha0 := w0.symm_apply_eq.mpr w0_alpha0.symm

/-! ### 5. Integrable weights and atypicality -/

/-- The family of integrable/atypical base weights
$\Lambda^{[K(m), m_2]} = -m \Lambda_0 - \frac{m_2}{2}(\alpha_1 + \alpha_3)$. -/
@[expose] noncomputable def integrableWeight (m m₂ : ℂ) : Cartan :=
  -m • Lambda0 - (m₂ / 2) • (alpha1 + alpha3)

theorem integrableWeight_def (m m₂ : ℂ) :
    integrableWeight m m₂ = -m • Lambda0 - (m₂ / 2) • (alpha1 + alpha3) := rfl

@[simp, grind =] theorem integrableWeight_lam0 (m m₂ : ℂ) :
    (integrableWeight m m₂).lam0 = -m := by simp [integrableWeight]

@[simp, grind =] theorem integrableWeight_theta (m m₂ : ℂ) :
    (integrableWeight m m₂).theta = -(m₂ / 2) := by simp [integrableWeight]; ring

@[simp, grind =] theorem integrableWeight_alpha2 (m m₂ : ℂ) :
    (integrableWeight m m₂).alpha2 = m₂ / 2 := by simp [integrableWeight]; ring

@[simp, grind =] theorem integrableWeight_delta (m m₂ : ℂ) :
    (integrableWeight m m₂).delta = 0 := by simp [integrableWeight]

/-- Integrability of a weight `u` with respect to a non-isotropic root `α`:
`(α | α) ≠ 0` and `2 * (u | α) / (α | α) ∈ ℕ`. -/
@[expose] def IsIntegrableAt (u α : Cartan) : Prop :=
  bilinearForm α α ≠ 0 ∧ ∃ n : ℕ, (n : ℂ) = 2 * bilinearForm u α / bilinearForm α α

theorem isIntegrableAt_def (u α : Cartan) :
    IsIntegrableAt u α =
      (bilinearForm α α ≠ 0 ∧ ∃ n : ℕ, (n : ℂ) = 2 * bilinearForm u α / bilinearForm α α) := rfl

theorem isIntegrableAt_iff {u α : Cartan} :
    IsIntegrableAt u α ↔
      bilinearForm α α ≠ 0 ∧ ∃ n : ℕ, (n : ℂ) = 2 * bilinearForm u α / bilinearForm α α :=
  Iff.rfl

/-- Atypicality of `integrableWeight m m₂` with respect to `alpha1`. -/
theorem bilinearForm_integrableWeight_add_rho_alpha1 (m m₂ : ℂ) :
    bilinearForm (integrableWeight m m₂ + rho) alpha1 = 0 := by simp

/-- Atypicality of `integrableWeight m m₂` with respect to `alpha3`. -/
theorem bilinearForm_integrableWeight_add_rho_alpha3 (m m₂ : ℂ) :
    bilinearForm (integrableWeight m m₂ + rho) alpha3 = 0 := by simp

/-- `integrableWeight m m₂` is integrable with respect to `alpha2` and `delta - alpha2` iff `m`
and `m₂` are non-negative integers satisfying `m₂ ≤ m`. -/
theorem isIntegrable_integrableWeight_iff (m m₂ : ℂ) :
    IsIntegrableAt (integrableWeight m m₂) alpha2 ∧
        IsIntegrableAt (integrableWeight m m₂) (delta - alpha2) ↔
      ∃ m' m₂' : ℕ, (m' : ℂ) = m ∧ (m₂' : ℂ) = m₂ ∧ m₂' ≤ m' := by
  have hden1 : bilinearForm alpha2 alpha2 ≠ 0 := by simp
  have hden2 : bilinearForm (delta - alpha2) (delta - alpha2) ≠ 0 := by simp
  have h1 : 2 * bilinearForm (integrableWeight m m₂) alpha2 / bilinearForm alpha2 alpha2 = m₂ := by
    simp; ring
  have h2 : 2 * bilinearForm (integrableWeight m m₂) (delta - alpha2) /
      bilinearForm (delta - alpha2) (delta - alpha2) = m - m₂ := by simp; ring
  rw [isIntegrableAt_iff, isIntegrableAt_iff, h1, h2]
  constructor
  · rintro ⟨⟨_, n₁, hn₁⟩, ⟨_, n₂, hn₂⟩⟩
    exact ⟨n₁ + n₂, n₁, by push_cast; linear_combination hn₁ + hn₂, hn₁, Nat.le_add_right n₁ n₂⟩
  · rintro ⟨m', m₂', rfl, rfl, hle⟩
    exact ⟨⟨hden1, m₂', rfl⟩, ⟨hden2, m' - m₂', by rw [Nat.cast_sub hle]⟩⟩

/-- Integrability of `u` at `alpha0` is equivalent to `(u + ρ | α₀)` being a positive integer. -/
theorem isIntegrableAt_alpha0_iff (u : Cartan) :
    IsIntegrableAt u alpha0 ↔ ∃ n : ℕ, 0 < n ∧ (n : ℂ) = bilinearForm (u + rho) alpha0 := by
  have hden : bilinearForm alpha0 alpha0 = 2 := by simp
  have hden_ne : bilinearForm alpha0 alpha0 ≠ 0 := by rw [hden]; norm_num
  have hlhs : 2 * bilinearForm u alpha0 / bilinearForm alpha0 alpha0 = bilinearForm u alpha0 := by
    rw [hden]; ring
  have hrhs : bilinearForm (u + rho) alpha0 = bilinearForm u alpha0 + 1 := by simp
  rw [isIntegrableAt_iff, hlhs, hrhs]
  constructor
  · rintro ⟨_, n, hn⟩; exact ⟨n + 1, Nat.succ_pos n, by push_cast; rw [hn]⟩
  · rintro ⟨n, hnpos, hn⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
    exact ⟨hden_ne, k, by push_cast at hn; linear_combination hn⟩

/-- Explicit formula for $t_{j\alpha_2^\vee}(\Lambda^{[K(m), m_2]} + \rho)$. -/
theorem kacTrans_smul_alpha2Coroot_integrableWeight_add_rho (m m₂ j : ℂ) :
    kacTrans (j • alpha2Coroot) (by simp) (integrableWeight m m₂ + rho) =
      -m • Lambda0 + (m * j) • alpha2 - ((m₂ + 1) / 2) • (alpha1 + alpha3) -
        (m * j ^ 2 + (m₂ + 1) * j) • delta := by
  ext <;> simp <;> ring

/-! ### 6. Principal admissible types `I, II, III, IV` and principal admissible weights -/

/-- The four families `I, II, III, IV` of principal admissible simple subsets of $\widehat{A}(1,1)$.
-/
inductive AdmissibleType
  | I | II | III | IV
  deriving DecidableEq

/-- The base simple root subset $\Pi^{(M), \mathrm{(I)}}_{0,0} = \{(M-1)\delta + \alpha_0,
\alpha_1, \alpha_2, \alpha_3\}$. -/
@[expose] noncomputable def baseSimpleRoots (M : ℕ) : Fin 4 → Cartan :=
  ![((M : ℂ) - 1) • delta + alpha0, alpha1, alpha2, alpha3]

namespace AdmissibleType

/-- The admissible parameter range for `(M, k₁, k₂)` in each type `I`--`IV`. -/
@[expose] def paramRange (t : AdmissibleType) (M : ℕ) (k₁ k₂ : ℤ) : Prop :=
  match t with
  | I => 0 ≤ k₁ ∧ 0 ≤ k₂ ∧ 2 * k₁ + k₂ ≤ (M : ℤ) - 1
  | II => 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ 2 * k₁ + k₂ ≤ (M : ℤ)
  | III => 0 ≤ k₁ ∧ 1 ≤ k₂ ∧ 2 * k₁ + k₂ ≤ (M : ℤ) - 1
  | IV => 1 ≤ k₁ ∧ 0 ≤ k₂ ∧ 2 * k₁ + k₂ ≤ (M : ℤ)

theorem paramRange_def (t : AdmissibleType) (M : ℕ) (k₁ k₂ : ℤ) :
    t.paramRange M k₁ k₂ =
      match t with
      | I => 0 ≤ k₁ ∧ 0 ≤ k₂ ∧ 2 * k₁ + k₂ ≤ (M : ℤ) - 1
      | II => 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ 2 * k₁ + k₂ ≤ (M : ℤ)
      | III => 0 ≤ k₁ ∧ 1 ≤ k₂ ∧ 2 * k₁ + k₂ ≤ (M : ℤ) - 1
      | IV => 1 ≤ k₁ ∧ 0 ≤ k₂ ∧ 2 * k₁ + k₂ ≤ (M : ℤ) := rfl

/-- The finite Weyl group element $\overline{y}$ attached to each admissible type. -/
@[expose] def weylElem (t : AdmissibleType) : Cartan ≃ₗ[ℂ] Cartan :=
  match t with
  | I => LinearEquiv.refl ℂ Cartan
  | II => rAlpha2.trans rTheta
  | III => rAlpha2
  | IV => rTheta

theorem weylElem_def (t : AdmissibleType) :
    t.weylElem =
      match t with
      | I => LinearEquiv.refl ℂ Cartan
      | II => rAlpha2.trans rTheta
      | III => rAlpha2
      | IV => rTheta := rfl

/-- Each `t.weylElem` preserves `bilinearForm`. -/
theorem weylElem_preserves_bilinearForm (t : AdmissibleType) (u v : Cartan) :
    bilinearForm (t.weylElem u) (t.weylElem v) = bilinearForm u v := by
  cases t <;> simp [weylElem]

/-- The translation vector $\beta$ attached to each admissible type. -/
@[expose] noncomputable def shiftVec (t : AdmissibleType) (k₁ k₂ : ℂ) : Cartan :=
  match t with
  | I => -((2 * k₁ + k₂) / 2) • (alpha1 + alpha3) - k₁ • alpha2
  | II => ((2 * k₁ + k₂) / 2) • (alpha1 + alpha3) + k₁ • alpha2
  | III => -((2 * k₁ + k₂) / 2) • (alpha1 + alpha3) - (k₁ + k₂) • alpha2
  | IV => ((2 * k₁ + k₂) / 2) • (alpha1 + alpha3) + (k₁ + k₂) • alpha2

theorem shiftVec_def (t : AdmissibleType) (k₁ k₂ : ℂ) :
    t.shiftVec k₁ k₂ =
      match t with
      | I => -((2 * k₁ + k₂) / 2) • (alpha1 + alpha3) - k₁ • alpha2
      | II => ((2 * k₁ + k₂) / 2) • (alpha1 + alpha3) + k₁ • alpha2
      | III => -((2 * k₁ + k₂) / 2) • (alpha1 + alpha3) - (k₁ + k₂) • alpha2
      | IV => ((2 * k₁ + k₂) / 2) • (alpha1 + alpha3) + (k₁ + k₂) • alpha2 := rfl

/-- Every `t.shiftVec k₁ k₂` lies in the finite Cartan subalgebra (`lam0 = 0`). -/
@[simp, grind =] theorem shiftVec_lam0 (t : AdmissibleType) (k₁ k₂ : ℂ) :
    (t.shiftVec k₁ k₂).lam0 = 0 := by cases t <;> simp [shiftVec]

/-- The affine Weyl transformation $t_\beta \overline{y}$ for a principal admissible type. -/
@[expose] noncomputable def admissibleTransform (t : AdmissibleType) (k₁ k₂ : ℂ) :
    Cartan ≃ₗ[ℂ] Cartan :=
  t.weylElem.trans (kacTrans (t.shiftVec k₁ k₂) (t.shiftVec_lam0 k₁ k₂))

/-- Each `t.admissibleTransform k₁ k₂` preserves `bilinearForm`. -/
theorem admissibleTransform_preserves_bilinearForm (t : AdmissibleType) (k₁ k₂ : ℂ)
    (u v : Cartan) :
    bilinearForm (t.admissibleTransform k₁ k₂ u) (t.admissibleTransform k₁ k₂ v) =
      bilinearForm u v := by
  rw [admissibleTransform, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    kacTrans_preserves_bilinearForm, weylElem_preserves_bilinearForm]

/-- The explicit principal admissible simple root tuple $\Pi^{(M), (\heartsuit)}_{k_1, k_2}$ for
each type `I`--`IV`. -/
@[expose] noncomputable def simpleRoots (t : AdmissibleType) (M : ℕ) (k₁ k₂ : ℤ) :
    Fin 4 → Cartan :=
  match t with
  | I =>
      let k₀ : ℤ := (M : ℤ) - 1 - 2 * k₁ - k₂
      ![(k₀ : ℂ) • delta + alpha0, (k₁ : ℂ) • delta + alpha1,
        (k₂ : ℂ) • delta + alpha2, (k₁ : ℂ) • delta + alpha3]
  | II =>
      let k₀ : ℤ := (M : ℤ) + 1 - 2 * k₁ - k₂
      ![(k₀ : ℂ) • delta - alpha0, (k₁ : ℂ) • delta - alpha1,
        (k₂ : ℂ) • delta - alpha2, (k₁ : ℂ) • delta - alpha3]
  | III =>
      let k₀ : ℤ := (M : ℤ) - 1 - 2 * k₁ - k₂
      ![(k₀ : ℂ) • delta + alpha0, (k₁ : ℂ) • delta + alpha1 + alpha2,
        (k₂ : ℂ) • delta - alpha2, (k₁ : ℂ) • delta + alpha2 + alpha3]
  | IV =>
      let k₀ : ℤ := (M : ℤ) + 1 - 2 * k₁ - k₂
      ![(k₀ : ℂ) • delta - alpha0, (k₁ : ℂ) • delta - (alpha1 + alpha2),
        (k₂ : ℂ) • delta + alpha2, (k₁ : ℂ) • delta - (alpha2 + alpha3)]

/-- Each principal admissible simple subset equals the image of `baseSimpleRoots M` under
$t_\beta \overline{y}$. -/
theorem admissibleTransform_baseSimpleRoots (t : AdmissibleType) (M : ℕ) (k₁ k₂ : ℤ)
    (i : Fin 4) :
    t.admissibleTransform k₁ k₂ (baseSimpleRoots M i) = t.simpleRoots M k₁ k₂ i := by
  cases t <;> fin_cases i <;> ext <;>
    simp [admissibleTransform, weylElem, shiftVec, baseSimpleRoots, simpleRoots] <;> ring

/-- Action of $\overline{y}^{-1}$ on finite Cartan coordinates `finiteCoord z₁ z₂`. -/
theorem weylElem_symm_finiteCoord (t : AdmissibleType) (z₁ z₂ : ℂ) :
    t.weylElem.symm (finiteCoord z₁ z₂) =
      match t with
      | I => finiteCoord z₁ z₂
      | II => finiteCoord (-z₁) (-z₂)
      | III => finiteCoord (-z₂) (-z₁)
      | IV => finiteCoord z₂ z₁ := by cases t <;> ext <;> simp [weylElem] <;> ring

/-- Action of $\overline{y}^{-1}$ on shifted finite Cartan coordinates
`finiteCoord z₁ z₂ + τ • t.shiftVec k₁ k₂`. -/
theorem weylElem_symm_finiteCoord_add_smul_shiftVec (t : AdmissibleType) (k₁ k₂ τ z₁ z₂ : ℂ) :
    t.weylElem.symm (finiteCoord z₁ z₂ + τ • t.shiftVec k₁ k₂) =
      match t with
      | I => finiteCoord (z₁ + k₁ * τ) (z₂ - (k₁ + k₂) * τ)
      | II => finiteCoord (-z₁ + k₁ * τ) (-z₂ - (k₁ + k₂) * τ)
      | III => finiteCoord (-z₂ + k₁ * τ) (-z₁ - (k₁ + k₂) * τ)
      | IV => finiteCoord (z₂ + k₁ * τ) (z₁ - (k₁ + k₂) * τ) := by
  cases t <;> ext <;> simp [weylElem, shiftVec] <;> ring

/-- The modular-transformed Cartan coordinate element
$\big(M\tau, \overline{y}^{-1}(z + \tau\beta), \frac{1}{M}(t + (z\mid\beta) +
\frac{\tau|\beta|^2}{2})\big)$. -/
@[expose] noncomputable def admissibleCoord (t : AdmissibleType) (M k₁ k₂ τ z₁ z₂ t' : ℂ) :
    Cartan :=
  (2 * (Real.pi : ℂ) * Complex.I) •
    (-(M * τ) • Lambda0 + t.weylElem.symm (finiteCoord z₁ z₂ + τ • t.shiftVec k₁ k₂) +
      ((t' + bilinearForm (finiteCoord z₁ z₂) (t.shiftVec k₁ k₂) +
        τ / 2 * bilinearForm (t.shiftVec k₁ k₂) (t.shiftVec k₁ k₂)) / M) • delta)

/-- Explicit coordinate formula for `admissibleCoord` across all four admissible types `I`--`IV`. -/
theorem admissibleCoord_eq (t : AdmissibleType) (M k₁ k₂ τ z₁ z₂ t' : ℂ) :
    t.admissibleCoord M k₁ k₂ τ z₁ z₂ t' =
      match t with
      | I => coord (M * τ) (z₁ + k₁ * τ) (z₂ - (k₁ + k₂) * τ)
          ((t' + (k₁ + k₂) * z₁ - k₁ * z₂ + k₁ * (k₁ + k₂) * τ) / M)
      | II => coord (M * τ) (-z₁ + k₁ * τ) (-z₂ - (k₁ + k₂) * τ)
          ((t' - (k₁ + k₂) * z₁ + k₁ * z₂ + k₁ * (k₁ + k₂) * τ) / M)
      | III => coord (M * τ) (-z₂ + k₁ * τ) (-z₁ - (k₁ + k₂) * τ)
          ((t' + k₁ * z₁ - (k₁ + k₂) * z₂ + k₁ * (k₁ + k₂) * τ) / M)
      | IV => coord (M * τ) (z₂ + k₁ * τ) (z₁ - (k₁ + k₂) * τ)
          ((t' - k₁ * z₁ + (k₁ + k₂) * z₂ + k₁ * (k₁ + k₂) * τ) / M) := by
  cases t <;> rw [admissibleCoord, weylElem_symm_finiteCoord_add_smul_shiftVec] <;>
    ext <;> simp [coord_def, shiftVec] <;> ring

/-- Pairing identity connecting `admissibleTransform` on `coord` with `admissibleCoord` for
weights with vanishing `delta`-component. -/
theorem bilinearForm_admissibleTransform_coord (t : AdmissibleType) {M : ℂ} (hM : M ≠ 0)
    (k₁ k₂ τ z₁ z₂ t' : ℂ) {u : Cartan} (hu : u.delta = 0) :
    bilinearForm (t.admissibleTransform k₁ k₂ (u - ((M - 1) * (u.lam0 / M)) • Lambda0))
        (coord τ z₁ z₂ t') =
      bilinearForm u (t.admissibleCoord M k₁ k₂ τ z₁ z₂ t') := by
  cases t <;>
    simp [admissibleTransform, weylElem, shiftVec, admissibleCoord, coord_def, hu] <;>
    field_simp [hM] <;> ring

theorem bilinearForm_weylElem_alpha1_add_alpha3_alpha2 (t : AdmissibleType) :
    bilinearForm (t.weylElem (alpha1 + alpha3)) alpha2 =
      if t = I ∨ t = IV then 2 else -2 := by cases t <;> simp [weylElem] <;> norm_num

theorem bilinearForm_admissibleTransform_alpha1_add_alpha3_alpha2 (t : AdmissibleType)
    (k₁ k₂ : ℂ) :
    bilinearForm (t.admissibleTransform k₁ k₂ (alpha1 + alpha3)) alpha2 =
      if t = I ∨ t = IV then 2 else -2 := by
  cases t <;> simp [admissibleTransform, weylElem, shiftVec] <;> norm_num

theorem bilinearForm_shiftVec_alpha2 (t : AdmissibleType) (k₁ k₂ : ℂ) :
    bilinearForm (t.shiftVec k₁ k₂) alpha2 = if t = I ∨ t = IV then -k₂ else k₂ := by
  cases t <;> simp [shiftVec] <;> ring

theorem bilinearForm_weylElem_alpha1_add_alpha3_theta (t : AdmissibleType) :
    bilinearForm (t.weylElem (alpha1 + alpha3)) theta =
      if t = I ∨ t = III then 2 else -2 := by cases t <;> simp [weylElem] <;> norm_num

theorem bilinearForm_admissibleTransform_alpha1_add_alpha3_theta (t : AdmissibleType)
    (k₁ k₂ : ℂ) :
    bilinearForm (t.admissibleTransform k₁ k₂ (alpha1 + alpha3)) theta =
      if t = I ∨ t = III then 2 else -2 := by
  cases t <;> simp [admissibleTransform, weylElem, shiftVec] <;> norm_num

theorem bilinearForm_shiftVec_theta (t : AdmissibleType) (k₁ k₂ : ℂ) :
    bilinearForm (t.shiftVec k₁ k₂) theta =
      if t = I ∨ t = III then -(2 * k₁ + k₂) else 2 * k₁ + k₂ := by
  cases t <;> simp [shiftVec] <;> ring

end AdmissibleType

/-- The principal admissible weight $\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2}$ of level
$-m/M$. -/
@[expose] noncomputable def principalAdmissibleWeight (t : AdmissibleType)
    (M m m₂ k₁ k₂ : ℂ) : Cartan :=
  dotAction (t.admissibleTransform k₁ k₂) (integrableWeight m m₂ - (M - 1) • ((-m / M) • Lambda0))

theorem principalAdmissibleWeight_def (t : AdmissibleType) (M m m₂ k₁ k₂ : ℂ) :
    principalAdmissibleWeight t M m m₂ k₁ k₂ =
      dotAction (t.admissibleTransform k₁ k₂)
        (integrableWeight m m₂ - (M - 1) • ((-m / M) • Lambda0)) := rfl

/-- Explicit expansion of `principalAdmissibleWeight t M m m₂ k₁ k₂` when `M ≠ 0`. -/
theorem principalAdmissibleWeight_eq (t : AdmissibleType) {M : ℂ} (hM : M ≠ 0) (m m₂ k₁ k₂ : ℂ) :
    principalAdmissibleWeight t M m m₂ k₁ k₂ =
      -(m / M) • Lambda0 - (m / M) • t.shiftVec k₁ k₂ -
        ((m₂ + 1) / 2) • t.weylElem (alpha1 + alpha3) - rho +
        (m * k₁ * (k₁ + k₂) / M - k₁ * (m₂ + 1)) • delta := by
  cases t <;> ext <;>
    simp [principalAdmissibleWeight, dotAction, AdmissibleType.admissibleTransform,
      AdmissibleType.weylElem, AdmissibleType.shiftVec] <;>
    field_simp [hM] <;> ring

/-! ### 7. Conformal weights, $J_0$-charges, central charge, and vanishing criterion -/

/-- The central charge $c_{H(\lambda)} = -6((\lambda \mid \delta) + 1)$ of the quantum
Hamiltonian reduction module. -/
@[expose] def centralCharge (u : Cartan) : ℂ := -6 * (bilinearForm u delta + 1)

/-- The non-twisted $J_0$-charge $s_\lambda = -(\lambda \mid \alpha_2)$. -/
@[expose] def jCharge (u : Cartan) : ℂ := -bilinearForm u alpha2

/-- The twisted $J_0$-charge $s_\lambda^{\mathrm{tw}} = -(w_0(\lambda) \mid \alpha_2) - 1$. -/
@[expose] noncomputable def jChargeTw (u : Cartan) : ℂ := -bilinearForm (w0 u) alpha2 - 1

/-- The non-twisted conformal weight $h_\lambda = \frac{(\bar{\lambda} \mid \bar{\lambda} + 2\rho)}
{2(\lambda \mid \delta)} - (\bar{\lambda} \mid x_{\mathrm{QHR}})$. -/
@[expose] noncomputable def conformalWeight (u : Cartan) : ℂ :=
  bilinearForm u.finitePart (u.finitePart + (2 : ℂ) • rho) / (2 * bilinearForm u delta) -
    bilinearForm u.finitePart xQHR

/-- The twisted conformal weight
$h_\lambda^{\mathrm{tw}} = h_\lambda - \frac{1}{2} s_\lambda + \frac{c_{H(\lambda)}}{24}$. -/
@[expose] noncomputable def conformalWeightTw (u : Cartan) : ℂ :=
  conformalWeight u - (1 / 2 : ℂ) * jCharge u + centralCharge u / 24

theorem centralCharge_def (u : Cartan) : centralCharge u = -6 * (bilinearForm u delta + 1) := rfl

theorem jCharge_def (u : Cartan) : jCharge u = -bilinearForm u alpha2 := rfl

theorem jChargeTw_def (u : Cartan) : jChargeTw u = -bilinearForm (w0 u) alpha2 - 1 := rfl

theorem conformalWeight_def (u : Cartan) :
    conformalWeight u =
      bilinearForm u.finitePart (u.finitePart + (2 : ℂ) • rho) / (2 * bilinearForm u delta) -
        bilinearForm u.finitePart xQHR := rfl

theorem conformalWeightTw_def (u : Cartan) :
    conformalWeightTw u = conformalWeight u - (1 / 2 : ℂ) * jCharge u + centralCharge u / 24 :=
  rfl

/-- Explicit formula for the non-twisted $J_0$-charge of a principal admissible weight. -/
theorem jCharge_principalAdmissibleWeight (t : AdmissibleType) {M : ℂ} (hM : M ≠ 0)
    (m m₂ k₁ k₂ : ℂ) :
    jCharge (principalAdmissibleWeight t M m m₂ k₁ k₂) =
      if t = .I ∨ t = .IV then -(m * k₂ / M) + m₂ else m * k₂ / M - m₂ - 2 := by
  rw [jCharge_def, principalAdmissibleWeight_eq t hM]
  cases t <;> simp [AdmissibleType.weylElem, AdmissibleType.shiftVec] <;> ring

/-- Explicit formula for the twisted $J_0$-charge of a principal admissible weight. -/
theorem jChargeTw_principalAdmissibleWeight (t : AdmissibleType) {M : ℂ} (hM : M ≠ 0)
    (m m₂ k₁ k₂ : ℂ) :
    jChargeTw (principalAdmissibleWeight t M m m₂ k₁ k₂) =
      if t = .I ∨ t = .IV then m * (k₂ + 1) / M - m₂ - 1 else -(m * (k₂ - 1) / M) + m₂ + 1 := by
  have hinv : w0.symm alpha2 = delta - alpha2 := by
    apply w0.symm_apply_eq.mpr; rw [map_sub, w0_delta, w0_alpha2]; ext <;> simp
  have hw : bilinearForm (w0 (principalAdmissibleWeight t M m m₂ k₁ k₂)) alpha2 =
      -m / M - bilinearForm (principalAdmissibleWeight t M m m₂ k₁ k₂) alpha2 := by
    calc bilinearForm (w0 (principalAdmissibleWeight t M m m₂ k₁ k₂)) alpha2
        = bilinearForm (w0 (principalAdmissibleWeight t M m m₂ k₁ k₂)) (w0 (w0.symm alpha2)) := by
          rw [w0.apply_symm_apply]
      _ = bilinearForm (principalAdmissibleWeight t M m m₂ k₁ k₂) (delta - alpha2) := by
          rw [w0_preserves_bilinearForm, hinv]
      _ = -m / M - bilinearForm (principalAdmissibleWeight t M m m₂ k₁ k₂) alpha2 := by
          rw [map_sub, principalAdmissibleWeight_eq t hM]
          cases t <;> simp [AdmissibleType.weylElem, AdmissibleType.shiftVec] <;> ring
  have hval : bilinearForm (principalAdmissibleWeight t M m m₂ k₁ k₂) alpha2 =
      -(if t = .I ∨ t = .IV then -(m * k₂ / M) + m₂ else m * k₂ / M - m₂ - 2) := by
    have hs := jCharge_principalAdmissibleWeight t hM m m₂ k₁ k₂
    rw [jCharge_def] at hs; rw [← hs, neg_neg]
  rw [jChargeTw_def, hw, hval]; cases t <;> simp <;> ring

/-- Explicit formula for the non-twisted conformal weight of a principal admissible weight. -/
theorem conformalWeight_principalAdmissibleWeight (t : AdmissibleType) {M m : ℂ} (hM : M ≠ 0)
    (hm : m ≠ 0) (m₂ k₁ k₂ : ℂ) :
    conformalWeight (principalAdmissibleWeight t M m m₂ k₁ k₂) =
      if t = .I ∨ t = .III then
        -(m / M) * (k₁ + 1 / 2) * (k₁ + k₂ + 1 / 2) + (m₂ + 1) * (k₁ + 1 / 2) -
          (-(m / M) + 2) / 4
      else
        -(m / M) * (k₁ - 1 / 2) * (k₁ + k₂ - 1 / 2) + (m₂ + 1) * (k₁ - 1 / 2) -
          (-(m / M) + 2) / 4 := by
  have hnum : bilinearForm (principalAdmissibleWeight t M m m₂ k₁ k₂).finitePart
      ((principalAdmissibleWeight t M m m₂ k₁ k₂).finitePart + (2 : ℂ) • rho) =
      2 * (m / M) ^ 2 * k₁ * (k₁ + k₂) - 2 * (m / M) * (m₂ + 1) * k₁ := by
    rw [principalAdmissibleWeight_eq t hM]
    cases t <;> simp [AdmissibleType.weylElem, AdmissibleType.shiftVec] <;> ring
  have hden : (principalAdmissibleWeight t M m m₂ k₁ k₂).lam0 = -(m / M) := by
    rw [principalAdmissibleWeight_eq t hM]
    cases t <;> simp [AdmissibleType.weylElem, AdmissibleType.shiftVec]
  rw [conformalWeight_def, hnum, bilinearForm_delta_right, hden, principalAdmissibleWeight_eq t hM]
  cases t <;> simp [AdmissibleType.weylElem, AdmissibleType.shiftVec] <;>
    field_simp [hM, hm] <;> ring

/-- Explicit formula for the central charge of a principal admissible weight. -/
theorem centralCharge_principalAdmissibleWeight (t : AdmissibleType) {M : ℂ} (hM : M ≠ 0)
    (m m₂ k₁ k₂ : ℂ) :
    centralCharge (principalAdmissibleWeight t M m m₂ k₁ k₂) = 6 * (m / M - 1) := by
  rw [centralCharge_def, principalAdmissibleWeight_eq t hM]
  cases t <;> simp [AdmissibleType.weylElem, AdmissibleType.shiftVec] <;> ring

/-- Explicit formula for the twisted conformal weight of a principal admissible weight. -/
theorem conformalWeightTw_principalAdmissibleWeight (t : AdmissibleType) {M m : ℂ} (hM : M ≠ 0)
    (hm : m ≠ 0) (m₂ k₁ k₂ : ℂ) :
    conformalWeightTw (principalAdmissibleWeight t M m m₂ k₁ k₂) =
      match t with
      | .I => -(m / M) * k₁ * (k₁ + k₂ + 1) + (m₂ + 1) * k₁ - (-(m / M) + 1) / 4
      | .II => -(m / M) * k₁ * (k₁ + k₂ - 1) + (m₂ + 1) * k₁ - (-(m / M) + 1) / 4
      | .III => -(m / M) * (k₁ + 1) * (k₁ + k₂) + (m₂ + 1) * (k₁ + 1) - (-(m / M) + 1) / 4
      | .IV => -(m / M) * (k₁ - 1) * (k₁ + k₂) + (m₂ + 1) * (k₁ - 1) - (-(m / M) + 1) / 4 := by
  rw [conformalWeightTw_def, conformalWeight_principalAdmissibleWeight t hM hm,
    jCharge_principalAdmissibleWeight t hM, centralCharge_principalAdmissibleWeight t hM]
  cases t <;> simp <;> ring

/-- The QHR specialization is orthogonal to $\alpha_0 = \delta - \theta$. -/
theorem bilinearForm_alpha0_qhrCoord (τ z : ℂ) : bilinearForm alpha0 (qhrCoord τ z) = 0 := by
  rw [qhrCoord_def]; simp; ring

/-- The $w_0$-twisted QHR specialization is orthogonal to $\alpha_0 = \delta - \theta$. -/
theorem bilinearForm_alpha0_w0_qhrCoord (τ z : ℂ) :
    bilinearForm alpha0 (w0 (qhrCoord τ z)) = 0 := by
  calc bilinearForm alpha0 (w0 (qhrCoord τ z))
      = bilinearForm (w0 (w0.symm alpha0)) (w0 (qhrCoord τ z)) := by rw [w0.apply_symm_apply]
    _ = bilinearForm (w0.symm alpha0) (qhrCoord τ z) := w0_preserves_bilinearForm _ _
    _ = 0 := by rw [w0_symm_alpha0, bilinearForm_alpha0_qhrCoord]

/-- Explicit value of $(\Lambda^{(M)[K(m), m_2](\heartsuit)}_{k_1, k_2} + \rho \mid \alpha_0)$. -/
theorem bilinearForm_principalAdmissibleWeight_add_rho_alpha0 (t : AdmissibleType) {M : ℂ}
    (hM : M ≠ 0) (m m₂ k₁ k₂ : ℂ) :
    bilinearForm (principalAdmissibleWeight t M m m₂ k₁ k₂ + rho) alpha0 =
      if t = .I ∨ t = .III then -(m * (2 * k₁ + k₂ + 1)) / M + m₂ + 1
      else m * (2 * k₁ + k₂ - 1) / M - m₂ - 1 := by
  rw [principalAdmissibleWeight_eq t hM]
  cases t <;> simp [AdmissibleType.weylElem, AdmissibleType.shiftVec] <;>
    field_simp [hM] <;> ring

/-- Exact integrability/vanishing criterion at $\alpha_0$ for principal admissible weights. -/
theorem exists_pos_nat_eq_bilinearForm_principalAdmissibleWeight_add_rho_alpha0_iff
    (t : AdmissibleType) {M m m₂ : ℕ} {k₁ k₂ : ℤ} (hM : 0 < M) (hm : 0 < m)
    (hcop : Nat.Coprime M m) (hm₂ : m₂ ≤ m) (hrange : t.paramRange M k₁ k₂) :
    (∃ n : ℕ, 0 < n ∧
        (n : ℂ) = bilinearForm (principalAdmissibleWeight t M m m₂ k₁ k₂ + rho) alpha0) ↔
      (t = .I ∨ t = .III) ∧ 2 * k₁ + k₂ + 1 = M ∧ m₂ = m := by
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [bilinearForm_principalAdmissibleWeight_add_rho_alpha0 t hMc,
    AdmissibleType.paramRange_def] at *
  constructor
  · rintro ⟨n, hnpos, hneq⟩
    by_cases ht : t = .I ∨ t = .III
    · simp only [ht, reduceIte] at hneq
      have hz : (n : ℤ) * M = -(m : ℤ) * (2 * k₁ + k₂ + 1) + (m₂ + 1 : ℤ) * M := by
        exact_mod_cast (show (n : ℂ) * M = -(m : ℂ) * (2 * k₁ + k₂ + 1) + (m₂ + 1) * M by
          rw [hneq]; field_simp [hMc]; ring)
      have hy_nonneg : 0 ≤ 2 * k₁ + k₂ + 1 := by rcases ht with rfl | rfl <;> omega
      lift (2 * k₁ + k₂ + 1) to ℕ using hy_nonneg with y hy
      have hy_pos : 0 < y := by rcases ht with rfl | rfl <;> omega
      have hy_le : y ≤ M := by rcases ht with rfl | rfl <;> omega
      have hdvd_Z : (M : ℤ) ∣ (m : ℤ) * (y : ℤ) := ⟨(m₂ : ℤ) + 1 - n, by linear_combination hz⟩
      have hdvd : M ∣ y := hcop.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp hdvd_Z)
      have hy_eq : y = M := le_antisymm hy_le (Nat.le_of_dvd hy_pos hdvd)
      rw [hy_eq] at hz
      have hm_eq : (m : ℤ) = (m₂ : ℤ) + 1 - n :=
        mul_right_cancel₀ (by omega : (M : ℤ) ≠ 0) (by linear_combination hz)
      exact ⟨ht, by exact_mod_cast hy_eq, by omega⟩
    · simp only [ht, reduceIte] at hneq
      have hz : (n : ℤ) * M = (m : ℤ) * (2 * k₁ + k₂ - 1) - (m₂ + 1 : ℤ) * M := by
        exact_mod_cast (show (n : ℂ) * M = (m : ℂ) * (2 * k₁ + k₂ - 1) - (m₂ + 1) * M by
          rw [hneq]; field_simp [hMc]; ring)
      have hbounds : 0 ≤ 2 * k₁ + k₂ - 1 ∧ 2 * k₁ + k₂ - 1 < (M : ℤ) := by
        cases t with
        | I => exact absurd (Or.inl rfl) ht
        | III => exact absurd (Or.inr rfl) ht
        | II => exact ⟨by omega, by omega⟩
        | IV => exact ⟨by omega, by omega⟩
      lift (2 * k₁ + k₂ - 1) to ℕ using hbounds.1 with y hy
      have hy_pos : 0 < y := by
        cases t with
        | I => exact absurd (Or.inl rfl) ht
        | III => exact absurd (Or.inr rfl) ht
        | II => omega
        | IV => omega
      have hdvd_Z : (M : ℤ) ∣ (m : ℤ) * (y : ℤ) := ⟨(n : ℤ) + m₂ + 1, by linear_combination -hz⟩
      have hdvd : M ∣ y := hcop.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp hdvd_Z)
      have hle_M : M ≤ y := Nat.le_of_dvd hy_pos hdvd
      omega
  · rintro ⟨ht, hsum, rfl⟩
    simp only [ht, reduceIte]
    refine ⟨1, Nat.one_pos, ?_⟩
    have hsumC : 2 * (k₁ : ℂ) + k₂ + 1 = M := by exact_mod_cast hsum
    rw [hsumC]; field_simp [hMc]; ring

end PaperLib.Algebra.Lie.AffineA11
