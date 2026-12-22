module

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Polyharmonic Splines, Multivariate Euclidean Polynomials, and Conditional Positive Definiteness

This module develops multivariate polynomial spaces on `EuclideanSpace ℝ (Fin d)` and the
unconditional conditional positive definiteness theory for polyharmonic spline radial basis kernels:

1. **Multivariate Euclidean polynomials (`RadialBasis`)**: monomials $x^\alpha$ indexed by
   `MvPolynomial.PrincipalLattice d deg`, the polynomial subspace `euclideanPolySubspace d deg`,
   linear independence, canonical basis and dimension $\binom{d + \mathrm{deg}}{\mathrm{deg}}$,
   smoothness, affine invariance, and bivariate squared-distance annihilation.
2. **Polyharmonic spline profiles and kernels (`RadialBasis`)**: $\phi_\ell(r) = r^\ell$ ($\ell$
   odd) or $r^\ell \log r$ ($\ell$ even), radial kernel $\Phi_\ell(x, y) = \phi_\ell(\|x - y\|)$,
   sign-normalized kernel $(-1)^{\lfloor \ell/2 \rfloor + 1} \Phi_\ell(x, y)$, symmetry, diagonal
   vanishing, global continuity ($\ell \ge 1$), and off-diagonal $C^\infty$ smoothness.
3. **Gaussian strict positive definiteness and the Micchelli--Duchon theorem (`RadialBasis`)**:
   unconditional strict positive definiteness of $\exp(-t\|x - y\|^2)$ ($t > 0$) via the
   multivariate Gaussian Fourier transform, iterated integration-by-parts Laplace representations,
   unconditional strict CPD of `signedPolyharmonicKernel ℓ` with respect to
   `euclideanPolySubspace d deg` for $\ell \ge 1$ and $\lfloor \ell / 2 \rfloor \le \mathrm{deg}$,
   and a sharpness witness at $\ell = 2, \mathrm{deg} = 0$.

## Main declarations

* `RadialBasis.euclideanMonomial`, `RadialBasis.euclideanPolySubspace`,
  `RadialBasis.euclideanMonomial_mem_euclideanPolySubspace`,
  `RadialBasis.const_mem_euclideanPolySubspace`, `RadialBasis.monotone_euclideanPolySubspace`,
  `RadialBasis.mul_mem_euclideanPolySubspace`, `RadialBasis.linearIndependent_euclideanMonomial`,
  `RadialBasis.euclideanPolyBasis`, `RadialBasis.finrank_euclideanPolySubspace`,
  `RadialBasis.contDiff_euclideanMonomial`, `RadialBasis.contDiff_of_mem_euclideanPolySubspace`,
  `RadialBasis.continuous_of_mem_euclideanPolySubspace`,
  `RadialBasis.comp_linearMap_add_mem_euclideanPolySubspace`,
  `RadialBasis.sum_sq_norm_sub_pow_eq_zero`.
* `RadialBasis.polyharmonicProfile`, `RadialBasis.polyharmonicKernel`,
  `RadialBasis.signedPolyharmonicKernel`, `RadialBasis.continuous_polyharmonicProfile`,
  `RadialBasis.continuous_polyharmonicKernel`, `RadialBasis.contDiffAt_polyharmonicKernel`,
  `RadialBasis.continuous_signedPolyharmonicKernel`,
  `RadialBasis.contDiffAt_signedPolyharmonicKernel`.
* `RadialBasis.gaussianKernel`, `RadialBasis.isStrictlyCPD_bot_gaussianKernel`,
  `RadialBasis.isStrictlyCPD_signedPolyharmonicKernel`,
  `RadialBasis.not_isStrictlyCPD_signedPolyharmonicKernel_two_zero`.

## References

* Yeachan Kim, Seongyeon Kim, Ihyeok Seo, Bonggun Shin, *Phase-shifted Adversarial Training*,
  arXiv:2301.04785 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter Function
open scoped InnerProductSpace Topology

namespace RadialBasis

/-! ### 1. Multivariate Euclidean Monomials and Polynomial Subspace -/

/-- The multivariate Euclidean monomial $x^\alpha = \prod_{j=0}^{d-1} x_j^{\alpha_j}$ on
`EuclideanSpace ℝ (Fin d)`. -/
def euclideanMonomial (d : ℕ) (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, (x j) ^ (α j)

/-- Definitional formula for `RadialBasis.euclideanMonomial`. -/
theorem euclideanMonomial_def (d : ℕ) (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanMonomial d α x = ∏ j : Fin d, (x j) ^ (α j) := rfl

/-- The zero multi-index yields the constant monomial $1$. -/
@[simp, grind =]
theorem euclideanMonomial_zero_index (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanMonomial d 0 x = 1 := by simp [euclideanMonomial_def]

/-- Product law for Euclidean monomials: $x^{\alpha + \beta} = x^\alpha x^\beta$. -/
theorem euclideanMonomial_add_index (d : ℕ) (α β : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanMonomial d (α + β) x = euclideanMonomial d α x * euclideanMonomial d β x := by
  simp [euclideanMonomial_def, pow_add, Finset.prod_mul_distrib]

/-- The single-coordinate multi-index `Pi.single j 1` yields the $j$-th coordinate projection. -/
@[simp, grind =]
theorem euclideanMonomial_single_one (d : ℕ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanMonomial d (Pi.single j 1) x = x j := by
  classical simp [euclideanMonomial_def, Pi.single_apply]

/-- The real vector space $\Pi_{\mathrm{deg}}(\mathbb{R}^d)$ of multivariate polynomial functions
of total degree at most `deg` on `EuclideanSpace ℝ (Fin d)`, spanned by monomials indexed by
`MvPolynomial.PrincipalLattice d deg`. -/
def euclideanPolySubspace (d deg : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ (Set.range fun α : MvPolynomial.PrincipalLattice d deg ↦ euclideanMonomial d
      α.val)

/-- Definitional formula for `RadialBasis.euclideanPolySubspace`. -/
theorem euclideanPolySubspace_def (d deg : ℕ) :
    euclideanPolySubspace d deg =
      Submodule.span ℝ
        (Set.range fun α : MvPolynomial.PrincipalLattice d deg ↦ euclideanMonomial d α.val) := rfl

/-- Every monomial of total degree at most `deg` belongs to `euclideanPolySubspace d deg`. -/
theorem euclideanMonomial_mem_euclideanPolySubspace {d deg : ℕ} {α : Fin d → ℕ}
    (hα : ∑ j : Fin d, α j ≤ deg) :
    euclideanMonomial d α ∈ euclideanPolySubspace d deg :=
  Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩

/-- Every constant function belongs to `euclideanPolySubspace d deg`. -/
theorem const_mem_euclideanPolySubspace (d deg : ℕ) (c : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) ∈ euclideanPolySubspace d deg := by
  have h1 : (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) ∈ euclideanPolySubspace d deg := by
    rw [show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = euclideanMonomial d 0 from
      funext fun x ↦ (euclideanMonomial_zero_index d x).symm]
    exact euclideanMonomial_mem_euclideanPolySubspace (by simp)
  simpa [Pi.smul_def, smul_eq_mul] using (euclideanPolySubspace d deg).smul_mem c h1

/-- Monotonicity of `euclideanPolySubspace d` in the degree bound. -/
theorem monotone_euclideanPolySubspace (d : ℕ) : Monotone (euclideanPolySubspace d) := by
  intro deg₁ deg₂ hle
  refine Submodule.span_mono ?_
  rintro _ ⟨α, rfl⟩
  exact ⟨⟨α.val, α.property.trans hle⟩, rfl⟩

/-- Pointwise multiplication sends `euclideanPolySubspace d deg₁ × euclideanPolySubspace d deg₂`
into `euclideanPolySubspace d (deg₁ + deg₂)`. -/
theorem mul_mem_euclideanPolySubspace {d deg₁ deg₂ : ℕ}
    {p q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ euclideanPolySubspace d deg₁) (hq : q ∈ euclideanPolySubspace d deg₂) :
    p * q ∈ euclideanPolySubspace d (deg₁ + deg₂) := by
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    induction hq using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨β, rfl⟩ := hv
      rw [show euclideanMonomial d α.val * euclideanMonomial d β.val =
          euclideanMonomial d (α.val + β.val) from
        funext fun x ↦ (euclideanMonomial_add_index d α.val β.val x).symm]
      exact euclideanMonomial_mem_euclideanPolySubspace
        (by simpa [Pi.add_apply, Finset.sum_add_distrib] using Nat.add_le_add α.property β.property)
    | zero => simp
    | add v₁ v₂ _ _ hv₁ hv₂ =>
      simpa [mul_add] using (euclideanPolySubspace d (deg₁ + deg₂)).add_mem hv₁ hv₂
    | smul c v _ hv =>
      rw [show euclideanMonomial d α.val * (c • v) = c • (euclideanMonomial d α.val * v) by
        ext x; simp [mul_left_comm]]
      exact (euclideanPolySubspace d (deg₁ + deg₂)).smul_mem c hv
  | zero => simp
  | add u₁ u₂ _ _ hu₁ hu₂ =>
    simpa [add_mul] using (euclideanPolySubspace d (deg₁ + deg₂)).add_mem hu₁ hu₂
  | smul c u _ hu =>
    rw [show (c • u) * q = c • (u * q) by ext x; simp [mul_assoc]]
    exact (euclideanPolySubspace d (deg₁ + deg₂)).smul_mem c hu

private lemma pow_mem_euclideanPolySubspace {d deg : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ euclideanPolySubspace d deg) (k : ℕ) :
    p ^ k ∈ euclideanPolySubspace d (k * deg) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact const_mem_euclideanPolySubspace d 0 1
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_euclideanPolySubspace ih hp

private lemma finset_prod_mem_euclideanPolySubspace {d : ℕ} {ι : Type*} (s : Finset ι)
    {deg : ι → ℕ} {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i ∈ s, f i ∈ euclideanPolySubspace d (deg i)) :
    ∏ i ∈ s, f i ∈ euclideanPolySubspace d (∑ i ∈ s, deg i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact const_mem_euclideanPolySubspace d 0 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_euclideanPolySubspace (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The Euclidean monomials indexed by `MvPolynomial.PrincipalLattice d deg` are linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_euclideanMonomial (d deg : ℕ) :
    LinearIndependent ℝ
      (fun α : MvPolynomial.PrincipalLattice d deg ↦ euclideanMonomial d α.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc α₀
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ α : MvPolynomial.PrincipalLattice d deg,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α.val) (c α)
  have hP0 : P = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    let x : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm y
    have heval : MvPolynomial.eval y P =
        (∑ α : MvPolynomial.PrincipalLattice d deg, c α • euclideanMonomial d α.val) x := by
      simp only [P, map_sum, MvPolynomial.eval_monomial, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, euclideanMonomial_def]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [x]
    rw [heval, hc, Pi.zero_apply, map_zero]
  have hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm α₀.val) = 0 := by rw [hP0]; simp
  rw [MvPolynomial.coeff_sum] at hcoeff
  simpa [MvPolynomial.coeff_monomial, Subtype.coe_inj] using hcoeff

/-- Canonical monomial basis of `euclideanPolySubspace d deg` indexed by
`MvPolynomial.PrincipalLattice d deg`. -/
noncomputable def euclideanPolyBasis (d deg : ℕ) :
    Module.Basis (MvPolynomial.PrincipalLattice d deg) ℝ (euclideanPolySubspace d deg) :=
  Module.Basis.span (linearIndependent_euclideanMonomial d deg)

/-- Definitional formula for `RadialBasis.euclideanPolyBasis`. -/
theorem euclideanPolyBasis_def (d deg : ℕ) :
    euclideanPolyBasis d deg = Module.Basis.span (linearIndependent_euclideanMonomial d deg) := rfl

/-- Evaluation of `euclideanPolyBasis d deg` as a function on `EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
theorem coe_euclideanPolyBasis (d deg : ℕ) (α : MvPolynomial.PrincipalLattice d deg) :
    (euclideanPolyBasis d deg α : EuclideanSpace ℝ (Fin d) → ℝ) = euclideanMonomial d α.val :=
  congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_euclideanMonomial d deg) α)

/-- Exact vector-space dimension of $\Pi_{\mathrm{deg}}(\mathbb{R}^d)$:
$\dim_{\mathbb{R}} \Pi_{\mathrm{deg}}(\mathbb{R}^d) = \binom{d + \mathrm{deg}}{\mathrm{deg}}$. -/
theorem finrank_euclideanPolySubspace (d deg : ℕ) :
    Module.finrank ℝ (euclideanPolySubspace d deg) = (d + deg).choose deg := by
  rw [Module.finrank_eq_card_basis (euclideanPolyBasis d deg), MvPolynomial.card_principalLattice]

/-- Every Euclidean monomial is $C^n$ smooth for every regularity order `n`. -/
theorem contDiff_euclideanMonomial (d : ℕ) (α : Fin d → ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (euclideanMonomial d α) :=
  contDiff_prod fun j _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff (n := n)).pow (α j)

/-- Every function in `euclideanPolySubspace d deg` is $C^n$ smooth for every `n`. -/
theorem contDiff_of_mem_euclideanPolySubspace {d deg : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ euclideanPolySubspace d deg) (n : WithTop ℕ∞) :
    ContDiff ℝ n p := by
  induction hp using Submodule.span_induction with
  | mem u hu => obtain ⟨α, rfl⟩ := hu; exact contDiff_euclideanMonomial d α.val n
  | zero => exact contDiff_const
  | add u v _ _ hu hv => exact hu.add hv
  | smul c u _ hu => exact contDiff_const.smul hu

/-- Every function in `euclideanPolySubspace d deg` is continuous. -/
theorem continuous_of_mem_euclideanPolySubspace {d deg : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ euclideanPolySubspace d deg) :
    Continuous p :=
  (contDiff_of_mem_euclideanPolySubspace hp 0).continuous

/-- **Affine invariance of `euclideanPolySubspace d deg`**: precomposition with any affine map
$x \mapsto A x + b$ preserves $\Pi_{\mathrm{deg}}(\mathbb{R}^d)$. -/
theorem comp_linearMap_add_mem_euclideanPolySubspace {d deg : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg)
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ p (A x + b)) ∈ euclideanPolySubspace d deg := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hcoord : ∀ j : Fin d, (fun x ↦ (A x + b) j) ∈ euclideanPolySubspace d 1 := by
    intro j
    have hexpand : (fun x : EuclideanSpace ℝ (Fin d) ↦ (A x + b) j) =
        (∑ k : Fin d, (A (e k) j) • (fun x : EuclideanSpace ℝ (Fin d) ↦ x k)) +
        (fun _ ↦ b j) := by
      ext x
      have hx : x = ∑ k : Fin d, x k • e k := by simpa [e] using (e.sum_repr x).symm
      conv_lhs => rw [hx, map_sum]
      simp only [PiLp.add_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      change EuclideanSpace.proj (𝕜 := ℝ) j (∑ k : Fin d, A (x k • e k)) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, map_smul, smul_eq_mul]; exact mul_comm _ _
    rw [hexpand]
    refine (euclideanPolySubspace d 1).add_mem ?_ (const_mem_euclideanPolySubspace d 1 (b j))
    refine (euclideanPolySubspace d 1).sum_mem fun k _ ↦
      (euclideanPolySubspace d 1).smul_mem _ ?_
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) = euclideanMonomial d (Pi.single k 1) from
      funext fun x ↦ (euclideanMonomial_single_one d k x).symm]
    exact euclideanMonomial_mem_euclideanPolySubspace (by classical simp [Pi.single_apply])
  induction hp using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨α, rfl⟩ := hu
    rw [show (fun x ↦ euclideanMonomial d α.val (A x + b)) =
        ∏ j : Fin d, (fun x ↦ (A x + b) j) ^ (α.val j) by
      ext x; simp [euclideanMonomial_def, Finset.prod_apply]]
    exact monotone_euclideanPolySubspace d α.property <|
      finset_prod_mem_euclideanPolySubspace Finset.univ fun j _ ↦ by
        simpa [mul_one] using pow_mem_euclideanPolySubspace (hcoord j) (α.val j)
  | zero => exact (euclideanPolySubspace d deg).zero_mem
  | add u v _ _ hu hv => exact (euclideanPolySubspace d deg).add_mem hu hv
  | smul c u _ hu => exact (euclideanPolySubspace d deg).smul_mem c hu

private def bivariatePolySubspace (d m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ
    {F | ∃ k₁ k₂ : ℕ, k₁ + k₂ ≤ m ∧
      ∃ p ∈ euclideanPolySubspace d k₁, ∃ q ∈ euclideanPolySubspace d k₂,
        F = fun u v ↦ p u * q v}

private lemma mul_mem_bivariatePolySubspace {d m₁ m₂ : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : F ∈ bivariatePolySubspace d m₁) (hG : G ∈ bivariatePolySubspace d m₂) :
    F * G ∈ bivariatePolySubspace d (m₁ + m₂) := by
  induction hF using Submodule.span_induction with
  | mem F₁ hF₁ =>
    obtain ⟨k₁, k₂, hk, p₁, hp₁, q₁, hq₁, rfl⟩ := hF₁
    induction hG using Submodule.span_induction with
    | mem G₁ hG₁ =>
      obtain ⟨l₁, l₂, hl, p₂, hp₂, q₂, hq₂, rfl⟩ := hG₁
      refine Submodule.subset_span ⟨k₁ + l₁, k₂ + l₂, by omega,
        p₁ * p₂, mul_mem_euclideanPolySubspace hp₁ hp₂,
        q₁ * q₂, mul_mem_euclideanPolySubspace hq₁ hq₂, by ext u v; simp [Pi.mul_apply]; ring⟩
    | zero => simp
    | add G₁ G₂ _ _ h₁ h₂ =>
      simpa [mul_add] using (bivariatePolySubspace d (m₁ + m₂)).add_mem h₁ h₂
    | smul c G₁ _ h₁ =>
      rw [show (fun u v ↦ p₁ u * q₁ v) * (c • G₁) = c • ((fun u v ↦ p₁ u * q₁ v) * G₁) by
        ext u v; simp [mul_left_comm]]
      exact (bivariatePolySubspace d (m₁ + m₂)).smul_mem c h₁
  | zero => simp
  | add F₁ F₂ _ _ h₁ h₂ =>
    simpa [add_mul] using (bivariatePolySubspace d (m₁ + m₂)).add_mem h₁ h₂
  | smul c F₁ _ h₁ =>
    rw [show (c • F₁) * G = c • (F₁ * G) by ext u v; simp [mul_assoc]]
    exact (bivariatePolySubspace d (m₁ + m₂)).smul_mem c h₁

private lemma sq_norm_sub_mem_bivariatePolySubspace (d : ℕ) :
    (fun u v : EuclideanSpace ℝ (Fin d) ↦ ‖u - v‖ ^ 2) ∈ bivariatePolySubspace d 2 := by
  have hexpand : (fun u v : EuclideanSpace ℝ (Fin d) ↦ ‖u - v‖ ^ 2) =
      ∑ i : Fin d,
        ((fun u v ↦ (u i) ^ 2 * (1 : ℝ)) +
         (-2 : ℝ) • (fun u v ↦ (u i) * (v i)) +
         (fun u v ↦ (1 : ℝ) * (v i) ^ 2)) := by
    ext u v
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs, PiLp.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand]
  refine (bivariatePolySubspace d 2).sum_mem fun i _ ↦ ?_
  let xi : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ u i
  let xi2 : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ (u i) ^ 2
  let c1 : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
  have hxi : xi ∈ euclideanPolySubspace d 1 := by
    rw [show xi = euclideanMonomial d (Pi.single i 1) from
      funext fun u ↦ (euclideanMonomial_single_one d i u).symm]
    exact euclideanMonomial_mem_euclideanPolySubspace (by classical simp [Pi.single_apply])
  have hxi2 : xi2 ∈ euclideanPolySubspace d 2 := by
    rw [show xi2 = xi * xi by ext u; simp [xi2, xi, sq]]
    simpa only [Nat.reduceAdd] using mul_mem_euclideanPolySubspace hxi hxi
  have h1 : c1 ∈ euclideanPolySubspace d 0 := const_mem_euclideanPolySubspace d 0 1
  refine (bivariatePolySubspace d 2).add_mem
    ((bivariatePolySubspace d 2).add_mem ?_ ((bivariatePolySubspace d 2).smul_mem (-2) ?_)) ?_
  · exact Submodule.subset_span ⟨2, 0, le_rfl, xi2, hxi2, c1, h1, rfl⟩
  · exact Submodule.subset_span ⟨1, 1, le_rfl, xi, hxi, xi, hxi, rfl⟩
  · exact Submodule.subset_span ⟨0, 2, le_rfl, c1, h1, xi2, hxi2, rfl⟩

private lemma sq_norm_sub_pow_mem_bivariatePolySubspace (d j : ℕ) :
    (fun u v : EuclideanSpace ℝ (Fin d) ↦ (‖u - v‖ ^ 2) ^ j) ∈ bivariatePolySubspace d (2 * j) := by
  induction j with
  | zero =>
    let c1 : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1
    exact Submodule.subset_span ⟨0, 0, le_rfl, c1, const_mem_euclideanPolySubspace d 0 1,
      c1, const_mem_euclideanPolySubspace d 0 1, by ext u v; simp [c1]⟩
  | succ j ih =>
    rw [show (fun u v : EuclideanSpace ℝ (Fin d) ↦ (‖u - v‖ ^ 2) ^ (j + 1)) =
        (fun u v ↦ (‖u - v‖ ^ 2) ^ j) * (fun u v ↦ ‖u - v‖ ^ 2) by ext u v; simp [pow_succ],
      Nat.mul_succ]
    exact mul_mem_bivariatePolySubspace ih (sq_norm_sub_mem_bivariatePolySubspace d)

/-- **Bivariate squared-distance annihilation**: if a weight vector $c$ annihilates
$\Pi_{\mathrm{deg}}(\mathbb{R}^d)$ at nodes $x_a$, then
$\sum_{a, b} c_a c_b \|x_a - x_b\|^{2j} = 0$ for every $j \le \mathrm{deg}$. -/
theorem sum_sq_norm_sub_pow_eq_zero {d deg : ℕ} {ι : Type*} [Fintype ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} {c : ι → ℝ}
    (hann : ∀ p ∈ euclideanPolySubspace d deg, ∑ a, c a * p (x a) = 0)
    {j : ℕ} (hj : j ≤ deg) :
    ∑ a, ∑ b, c a * c b * (‖x a - x b‖ ^ 2) ^ j = 0 := by
  suffices hgen : ∀ F ∈ bivariatePolySubspace d (2 * j),
      ∑ a, ∑ b, c a * c b * F (x a) (x b) = 0 from
    hgen _ (sq_norm_sub_pow_mem_bivariatePolySubspace d j)
  intro F hF
  induction hF using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨k₁, k₂, hk, p, hp, q, hq, rfl⟩ := hG
    have hfact : ∑ a, ∑ b, c a * c b * (p (x a) * q (x b)) =
        (∑ a, c a * p (x a)) * (∑ b, c b * q (x b)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hfact]
    rcases le_or_gt k₁ deg with hk₁ | hk₁
    · rw [hann p (monotone_euclideanPolySubspace d hk₁ hp), zero_mul]
    · rw [hann q (monotone_euclideanPolySubspace d (by omega : k₂ ≤ deg) hq), mul_zero]
  | zero => simp
  | add G₁ G₂ _ _ h₁ h₂ =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h₁, h₂, add_zero]
  | smul r G _ hG =>
    have hpull : ∑ a, ∑ b, c a * c b * ((r • G) (x a) (x b)) =
        r * ∑ a, ∑ b, c a * c b * G (x a) (x b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hpull, hG, mul_zero]

/-! ### 2. Polyharmonic Spline Profiles and Kernels -/

/-- The polyharmonic spline radial profile: $\phi_\ell(r) = r^\ell$ when $\ell$ is odd and
$\phi_\ell(r) = r^\ell \log r$ when $\ell$ is even. -/
noncomputable def polyharmonicProfile (ℓ : ℕ) (r : ℝ) : ℝ :=
  if Odd ℓ then r ^ ℓ else r ^ ℓ * Real.log r

/-- Definitional formula for `RadialBasis.polyharmonicProfile`. -/
theorem polyharmonicProfile_def (ℓ : ℕ) (r : ℝ) :
    polyharmonicProfile ℓ r = if Odd ℓ then r ^ ℓ else r ^ ℓ * Real.log r := rfl

/-- Evaluation of `polyharmonicProfile` at an odd order $\ell$: $\phi_\ell(r) = r^\ell$. -/
@[simp, grind =]
theorem polyharmonicProfile_of_odd {ℓ : ℕ} (hℓ : Odd ℓ) (r : ℝ) :
    polyharmonicProfile ℓ r = r ^ ℓ := by simp [polyharmonicProfile_def, hℓ]

/-- Evaluation of `polyharmonicProfile` at an even order $\ell$: $\phi_\ell(r) = r^\ell \log r$. -/
@[simp, grind =]
theorem polyharmonicProfile_of_even {ℓ : ℕ} (hℓ : Even ℓ) (r : ℝ) :
    polyharmonicProfile ℓ r = r ^ ℓ * Real.log r := by
  simp [polyharmonicProfile_def, Nat.not_odd_iff_even.mpr hℓ]

/-- For every positive order $\ell \ge 1$, the polyharmonic profile vanishes at $r = 0$. -/
@[simp, grind =]
theorem polyharmonicProfile_zero_right {ℓ : ℕ} (hℓ : 0 < ℓ) :
    polyharmonicProfile ℓ 0 = 0 := by simp [polyharmonicProfile_def, zero_pow hℓ.ne']

/-- Global continuity of `polyharmonicProfile ℓ` on $\mathbb{R}$ for every order $\ell \ge 1$. -/
theorem continuous_polyharmonicProfile {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Continuous (polyharmonicProfile ℓ) := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · rw [show polyharmonicProfile ℓ = fun r : ℝ ↦ r ^ (ℓ - 1) * (r * Real.log r) by
      ext r; rw [polyharmonicProfile_of_even hev, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hℓ]]
    exact (continuous_pow (ℓ - 1)).mul Real.continuous_mul_log
  · rw [show polyharmonicProfile ℓ = fun r : ℝ ↦ r ^ ℓ from
      funext (polyharmonicProfile_of_odd hodd)]
    exact continuous_pow ℓ

/-- Smoothness of `polyharmonicProfile ℓ` at every nonzero radius $r \ne 0$. -/
theorem contDiffAt_polyharmonicProfile (ℓ : ℕ) (n : WithTop ℕ∞) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ n (polyharmonicProfile ℓ) r := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · rw [show polyharmonicProfile ℓ = fun t : ℝ ↦ t ^ ℓ * Real.log t from
      funext (polyharmonicProfile_of_even hev)]
    exact (contDiffAt_id.pow ℓ).mul (contDiffAt_id.log hr)
  · rw [show polyharmonicProfile ℓ = fun t : ℝ ↦ t ^ ℓ from
      funext (polyharmonicProfile_of_odd hodd)]
    exact contDiffAt_id.pow ℓ

section PolyharmonicKernel

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The unnormalized polyharmonic spline radial kernel $\Phi_\ell(x, y) = \phi_\ell(\|x - y\|)$
on a seminormed additive commutative group. -/
noncomputable def polyharmonicKernel (ℓ : ℕ) (x y : E) : ℝ :=
  polyharmonicProfile ℓ ‖x - y‖

/-- Definitional formula for `RadialBasis.polyharmonicKernel`. -/
theorem polyharmonicKernel_def (ℓ : ℕ) (x y : E) :
    polyharmonicKernel ℓ x y = polyharmonicProfile ℓ ‖x - y‖ := rfl

/-- Symmetry of `polyharmonicKernel`. -/
theorem polyharmonicKernel_symm (ℓ : ℕ) (x y : E) :
    polyharmonicKernel ℓ x y = polyharmonicKernel ℓ y x := by
  rw [polyharmonicKernel_def, polyharmonicKernel_def, norm_sub_rev]

/-- Diagonal vanishing of `polyharmonicKernel` for every order $\ell \ge 1$. -/
@[simp, grind =]
theorem polyharmonicKernel_self {ℓ : ℕ} (hℓ : 0 < ℓ) (x : E) :
    polyharmonicKernel ℓ x x = 0 := by simp [polyharmonicKernel_def, hℓ]

/-- Joint continuity of `polyharmonicKernel ℓ` on $E \times E$ for every order $\ell \ge 1$. -/
theorem continuous_polyharmonicKernel {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Continuous (Function.uncurry (polyharmonicKernel ℓ (E := E))) :=
  (continuous_polyharmonicProfile hℓ).comp (continuous_fst.sub continuous_snd).norm

/-- The sign-normalized polyharmonic spline kernel
$\widetilde{\Phi}_\ell(x, y) = (-1)^{\lfloor \ell/2 \rfloor + 1} \phi_\ell(\|x - y\|)$
that is strictly conditionally positive definite with respect to
$\Pi_{\mathrm{deg}}(\mathbb{R}^d)$ for $\lfloor \ell/2 \rfloor \le \mathrm{deg}$. -/
noncomputable def signedPolyharmonicKernel (ℓ : ℕ) (x y : E) : ℝ :=
  (-1 : ℝ) ^ (ℓ / 2 + 1) * polyharmonicKernel ℓ x y

/-- Definitional formula for `RadialBasis.signedPolyharmonicKernel`. -/
theorem signedPolyharmonicKernel_def (ℓ : ℕ) (x y : E) :
    signedPolyharmonicKernel ℓ x y = (-1 : ℝ) ^ (ℓ / 2 + 1) * polyharmonicKernel ℓ x y := rfl

/-- Symmetry of `signedPolyharmonicKernel`. -/
theorem signedPolyharmonicKernel_symm (ℓ : ℕ) (x y : E) :
    signedPolyharmonicKernel ℓ x y = signedPolyharmonicKernel ℓ y x := by
  rw [signedPolyharmonicKernel_def, signedPolyharmonicKernel_def, polyharmonicKernel_symm]

/-- Diagonal vanishing of `signedPolyharmonicKernel` for every order $\ell \ge 1$. -/
@[simp, grind =]
theorem signedPolyharmonicKernel_self {ℓ : ℕ} (hℓ : 0 < ℓ) (x : E) :
    signedPolyharmonicKernel ℓ x x = 0 := by simp [signedPolyharmonicKernel_def, hℓ]

/-- Joint continuity of `signedPolyharmonicKernel ℓ` on $E \times E$ for $\ell \ge 1$. -/
theorem continuous_signedPolyharmonicKernel {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Continuous (Function.uncurry (signedPolyharmonicKernel ℓ (E := E))) :=
  continuous_const.mul (continuous_polyharmonicKernel hℓ)

end PolyharmonicKernel

section PolyharmonicSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Off-diagonal $C^n$ regularity of `z ↦ polyharmonicKernel ℓ z y` at every $x \ne y$ in a real
inner product space. -/
theorem contDiffAt_polyharmonicKernel (ℓ : ℕ) (n : WithTop ℕ∞) {x y : E} (hxy : x ≠ y) :
    ContDiffAt ℝ n (fun z ↦ polyharmonicKernel ℓ z y) x := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  exact (contDiffAt_polyharmonicProfile ℓ n (norm_ne_zero_iff.mpr hsub)).comp x
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ hsub)

/-- Off-diagonal $C^n$ regularity of `z ↦ signedPolyharmonicKernel ℓ z y` at every $x \ne y$ in a
real inner product space. -/
theorem contDiffAt_signedPolyharmonicKernel (ℓ : ℕ) (n : WithTop ℕ∞) {x y : E} (hxy : x ≠ y) :
    ContDiffAt ℝ n (fun z ↦ signedPolyharmonicKernel ℓ z y) x :=
  contDiffAt_const.mul (contDiffAt_polyharmonicKernel ℓ n hxy)

end PolyharmonicSmooth

/-! ### 3. Gaussian Kernel and Strict Positive Definiteness -/

/-- The Gaussian radial kernel $K_t(x, y) = \exp(-t \|x - y\|^2)$ on a seminormed additive
commutative group. -/
noncomputable def gaussianKernel (t : ℝ) {E : Type*} [SeminormedAddCommGroup E] (x y : E) : ℝ :=
  Real.exp (-t * ‖x - y‖ ^ 2)

/-- Definitional formula for `RadialBasis.gaussianKernel`. -/
theorem gaussianKernel_def (t : ℝ) {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    gaussianKernel t x y = Real.exp (-t * ‖x - y‖ ^ 2) := rfl

/-- Symmetry of `gaussianKernel`. -/
theorem gaussianKernel_symm (t : ℝ) {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    gaussianKernel t x y = gaussianKernel t y x := by
  rw [gaussianKernel_def, gaussianKernel_def, norm_sub_rev]

/-- Diagonal value of `gaussianKernel`: $K_t(x, x) = 1$. -/
@[simp, grind =]
theorem gaussianKernel_self (t : ℝ) {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    gaussianKernel t x x = 1 := by simp [gaussianKernel_def]

private lemma exists_separating_vector {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Finite ι] {x : ι → V} (hx : Function.Injective x) :
    ∃ u : V, Function.Injective (fun a : ι ↦ ⟪x a, u⟫_ℝ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ S : Finset (ι × ι), (∀ p ∈ S, p.1 ≠ p.2) →
      ∃ u : V, ∀ p ∈ S, ⟪x p.1 - x p.2, u⟫_ℝ ≠ 0 by
    obtain ⟨u, hu⟩ := h (Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2)
      fun p hp ↦ (Finset.mem_filter.mp hp).2
    refine ⟨u, fun a b hab ↦ ?_⟩
    dsimp only at hab
    by_contra hne
    exact hu (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      (by rw [inner_sub_left, hab, sub_self])
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; exact ⟨0, by simp⟩
  | insert q S _ ih =>
    intro hne
    obtain ⟨u, hu⟩ := ih fun p hp ↦ hne p (Finset.mem_insert_of_mem hp)
    let v : V := x q.1 - x q.2
    have hv : ⟪x q.1 - x q.2, v⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (sub_ne_zero.mpr fun heq ↦ hne q (Finset.mem_insert_self q S) (hx heq)))
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
      ((insert q S).image fun p ↦ -⟪x p.1 - x p.2, u⟫_ℝ / ⟪x p.1 - x p.2, v⟫_ℝ)
    refine ⟨u + s • v, fun p hp hzero ↦ ?_⟩
    rw [inner_add_right, real_inner_smul_right] at hzero
    by_cases hpv : ⟪x p.1 - x p.2, v⟫_ℝ = 0
    · rw [hpv, mul_zero, add_zero] at hzero
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact hv hpv
      · exact hu p hpS hzero
    · exact hs ((show s = -⟪x p.1 - x p.2, u⟫_ℝ / ⟪x p.1 - x p.2, v⟫_ℝ by
        field_simp [hpv]; linarith) ▸ Finset.mem_image_of_mem _ hp)

private lemma eq_zero_of_sum_cexp_eq_zero {ι : Type*} [Fintype ι] {z : ι → ℂ}
    (hz : Function.Injective z) {w : ι → ℂ}
    (hsum : ∀ s : ℝ, ∑ a : ι, w a * Complex.exp (z a * (s : ℂ)) = 0) :
    ∀ a : ι, w a = 0 := by
  classical
  have hpow : ∀ k : ℕ, ∀ s : ℝ, ∑ a : ι, (w a * z a ^ k) * Complex.exp (z a * (s : ℂ)) = 0 := by
    intro k
    induction k with
    | zero => simpa using hsum
    | succ k ih =>
      intro s
      have hderiv : HasDerivAt
          (fun t : ℝ ↦ ∑ a : ι, (w a * z a ^ k) * Complex.exp (z a * (t : ℂ)))
          (∑ a : ι, (w a * z a ^ (k + 1)) * Complex.exp (z a * (s : ℂ))) s :=
        HasDerivAt.fun_sum fun a _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ z a * (t : ℂ)) (z a) s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (z a)
          convert h1.cexp.const_mul (w a * z a ^ k) using 1; rw [pow_succ]; ring
      have hzero_d : HasDerivAt
          (fun t : ℝ ↦ ∑ a : ι, (w a * z a ^ k) * Complex.exp (z a * (t : ℂ))) 0 s := by
        rw [show (fun t : ℝ ↦ ∑ a : ι, (w a * z a ^ k) * Complex.exp (z a * (t : ℂ))) = 0 from
          funext ih]
        exact hasDerivAt_const s (0 : ℂ)
      exact hderiv.unique hzero_d
  have hmom : ∀ k : ℕ, ∑ a : ι, w a * z a ^ k = 0 := fun k ↦ by simpa using hpow k 0
  have hpoly : ∀ P : Polynomial ℂ, ∑ a : ι, w a * P.eval (z a) = 0 := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
    | monomial k c =>
      have hpull : ∑ a : ι, w a * (c * z a ^ k) = c * ∑ a : ι, w a * z a ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      simp only [Polynomial.eval_monomial, hpull, hmom k, mul_zero]
  intro a₀
  let P : Polynomial ℂ := ∏ a ∈ Finset.univ.erase a₀, (Polynomial.X - Polynomial.C (z a))
  have hPeval : ∑ a : ι, w a * P.eval (z a) = w a₀ * P.eval (z a₀) := by
    refine Finset.sum_eq_single a₀ (fun a _ ha ↦ ?_) (fun h ↦ (h (Finset.mem_univ a₀)).elim)
    have hzero : P.eval (z a) = 0 := by
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩) (sub_self _)
    rw [hzero, mul_zero]
  have hPne : P.eval (z a₀) ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun a ha ↦ sub_ne_zero.mpr fun heq ↦
      (Finset.mem_erase.mp ha).1 (hz heq).symm
  exact (mul_eq_zero.mp (hPeval ▸ hpoly P)).resolve_right hPne

private lemma gaussian_quadraticForm_pos_euclidean {d N : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    {c : Fin (N + 1) → ℝ} (hc : c ≠ 0) :
    0 < ∑ a, ∑ b, c a * c b * gaussianKernel t (x a) (x b) := by
  let β : ℝ := (4 * t)⁻¹
  have hβc : 0 < ((β : ℂ)).re := by simpa [β] using show 0 < β by positivity
  let C : ℝ := (Real.pi / β) ^ ((d : ℝ) / 2)
  have hC : 0 < C := by positivity
  have hpair : ∀ a b : Fin (N + 1),
      ((C * gaussianKernel t (x a) (x b) : ℝ) : ℂ) =
        ∫ v : EuclideanSpace ℝ (Fin d),
          Complex.exp (-(β : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, v⟫_ℝ : ℂ)) := by
    intro a b
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (ι := Fin d) hβc Complex.I (x a - x b)
    rw [Fintype.card_fin] at h; rw [h]
    have hpow : ((Real.pi : ℂ) / (β : ℂ)) ^ ((d : ℂ) / 2) = (C : ℂ) := by
      rw [show ((Real.pi : ℂ) / (β : ℂ)) = ((Real.pi / β : ℝ) : ℂ) by push_cast; rfl,
        show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity)]
    have h4β : (4 : ℂ) * (β : ℂ) = (t : ℂ)⁻¹ := by
      dsimp [β]; push_cast; field_simp [ht.ne']
    have harg : Complex.I ^ 2 * (‖x a - x b‖ : ℂ) ^ 2 / (4 * (β : ℂ)) =
        ((-t * ‖x a - x b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.I_sq, h4β, div_inv_eq_mul]; push_cast; ring
    rw [hpow, harg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, gaussianKernel_def]
  have hterm_int : ∀ a b : Fin (N + 1),
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        (c a : ℂ) * (c b : ℂ) *
          Complex.exp (-(β : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, v⟫_ℝ : ℂ))) :=
    fun a b ↦
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
        hβc Complex.I (x a - x b)).const_mul _
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    Real.exp (-β * ‖v‖ ^ 2) *
      ‖∑ a : Fin (N + 1), (c a : ℂ) * Complex.exp (Complex.I * ⟪x a, v⟫_ℝ)‖ ^ 2
  have hpoint : ∀ v : EuclideanSpace ℝ (Fin d),
      (∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
        (c a : ℂ) * (c b : ℂ) *
          Complex.exp (-(β : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, v⟫_ℝ : ℂ))) =
        (g v : ℂ) := by
    intro v
    let S : ℂ := ∑ a : Fin (N + 1), (c a : ℂ) * Complex.exp (Complex.I * ⟪x a, v⟫_ℝ)
    have hconj : starRingEnd ℂ S =
        ∑ b : Fin (N + 1), (c b : ℂ) * Complex.exp (-(Complex.I * ⟪x b, v⟫_ℝ)) := by
      simp only [S, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      exact Finset.sum_congr rfl fun b _ ↦ by congr 2; ring
    have hexp : ∀ a b : Fin (N + 1),
        Complex.exp (-(β : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, v⟫_ℝ : ℂ)) =
          ((Real.exp (-β * ‖v‖ ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ⟪x a, v⟫_ℝ) *
            Complex.exp (-(Complex.I * ⟪x b, v⟫_ℝ)) := fun a b ↦ by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; rw [inner_sub_left]; push_cast; ring
    calc
      ∑ a, ∑ b, (c a : ℂ) * (c b : ℂ) *
          Complex.exp (-(β : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, v⟫_ℝ : ℂ))
        = ((Real.exp (-β * ‖v‖ ^ 2) : ℝ) : ℂ) * (S * starRingEnd ℂ S) := by
          rw [hconj, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by rw [hexp a b]; ring
      _ = (g v : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [g, S]
  have hg_int : Integrable g := by
    have hsum_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (g v : ℂ)) :=
      (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_int a b).congr
        (.of_forall hpoint)
    simpa [Complex.ofReal_re] using hsum_int.re
  have hident : C * (∑ a, ∑ b, c a * c b * gaussianKernel t (x a) (x b)) =
      ∫ v : EuclideanSpace ℝ (Fin d), g v := by
    apply Complex.ofReal_injective
    have hlhs : ((C * ∑ a, ∑ b, c a * c b * gaussianKernel t (x a) (x b) : ℝ) : ℂ) =
        ∑ a : Fin (N + 1), ∑ b : Fin (N + 1),
          (c a : ℂ) * (c b : ℂ) * ((C * gaussianKernel t (x a) (x b) : ℝ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hlhs]
    calc
      ∑ a, ∑ b, (c a : ℂ) * (c b : ℂ) * ((C * gaussianKernel t (x a) (x b) : ℝ) : ℂ)
        = ∑ a, ∑ b, ∫ v : EuclideanSpace ℝ (Fin d),
            (c a : ℂ) * (c b : ℂ) *
              Complex.exp (-(β : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, v⟫_ℝ : ℂ)) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            rw [hpair a b, integral_const_mul]
      _ = ∫ v : EuclideanSpace ℝ (Fin d),
            ∑ a, ∑ b, (c a : ℂ) * (c b : ℂ) *
              Complex.exp (-(β : ℂ) * (‖v‖ : ℂ) ^ 2 + Complex.I * (⟪x a - x b, v⟫_ℝ : ℂ)) := by
          symm
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hterm_int a b]
          exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hterm_int a b
      _ = ∫ v : EuclideanSpace ℝ (Fin d), (g v : ℂ) := integral_congr_ae (.of_forall hpoint)
      _ = ((∫ v : EuclideanSpace ℝ (Fin d), g v : ℝ) : ℂ) := integral_ofReal
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hg_exists_ne : ∃ v₀ : EuclideanSpace ℝ (Fin d), g v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨u, hu⟩ := exists_separating_vector hx
    have hsum0 : ∀ s : ℝ,
        ∑ a : Fin (N + 1), (c a : ℂ) * Complex.exp ((Complex.I * (⟪x a, u⟫_ℝ : ℂ)) * (s : ℂ)) =
          0 := by
      intro s
      have hnorm0 :
          ‖∑ a : Fin (N + 1), (c a : ℂ) * Complex.exp (Complex.I * ⟪x a, s • u⟫_ℝ)‖ ^ 2 = 0 :=
        (mul_eq_zero.mp (hall (s • u))).resolve_left (Real.exp_pos _).ne'
      convert norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0) using 1
      exact Finset.sum_congr rfl fun a _ ↦ by rw [real_inner_smul_right]; push_cast; ring_nf
    have hz_inj : Function.Injective (fun a : Fin (N + 1) ↦ Complex.I * (⟪x a, u⟫_ℝ : ℂ)) :=
      fun a b hab ↦ hu (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hab))
    exact hc (funext fun a ↦ Complex.ofReal_injective (eq_zero_of_sum_cexp_eq_zero hz_inj hsum0 a))
  obtain ⟨v₀, hv₀⟩ := hg_exists_ne
  exact pos_of_mul_pos_right
    (hident ▸ MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int
      (fun v ↦ by positivity) hv₀) hC.le

/-- **Strict positive definiteness of the Gaussian kernel**: for every $t > 0$ and every
finite-dimensional real inner product space $V$, `gaussianKernel t` is unconditionally strictly
positive definite (strictly CPD with respect to $\bot$). -/
theorem isStrictlyCPD_bot_gaussianKernel {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {t : ℝ} (ht : 0 < t) :
    Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (V → ℝ)) (gaussianKernel t (E := V)) := by
  rw [Matrix.isStrictlyCPD_iff]
  refine ⟨gaussianKernel_symm t, fun N x hx c hc _ ↦ ?_⟩
  let e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    (stdOrthonormalBasis ℝ V).repr
  have hsum : (∑ a, ∑ b, c a * c b * gaussianKernel t (x a) (x b)) =
      ∑ a, ∑ b, c a * c b * gaussianKernel t (e (x a)) (e (x b)) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp [gaussianKernel_def, ← map_sub, e.norm_map]
  rw [hsum]
  exact gaussian_quadraticForm_pos_euclidean ht (e.injective.comp hx) hc

/-! ### 4. Laplace Integral Identities and the Micchelli--Duchon Theorem -/

private noncomputable def expTaylorRem (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-x) - ∑ j ∈ Finset.range m, (-x) ^ j / (j.factorial : ℝ)

private lemma expTaylorRem_zero (x : ℝ) : expTaylorRem 0 x = Real.exp (-x) := by
  simp [expTaylorRem]

private lemma expTaylorRem_at_zero {m : ℕ} (hm : 0 < m) : expTaylorRem m 0 = 0 := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m => simp [expTaylorRem, Finset.sum_range_succ']

private lemma rpow_mul_pow_eq {t a : ℝ} {n : ℕ} (ht : 0 < t) :
    t ^ a * t ^ n = t ^ (a + (n : ℝ)) := by
  rw [← Real.rpow_natCast t n, ← Real.rpow_add ht]

private lemma hasDerivAt_neg_inv_mul_rpow {a t : ℝ} (ha : a ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ -(a⁻¹) * s ^ (-a)) (t ^ (-a - 1)) t := by
  convert (Real.hasDerivAt_rpow_const (p := -a) (Or.inl ht.ne')).const_mul (-(a⁻¹)) using 1
  field_simp [ha]

private lemma hasDerivAt_pow_div_factorial {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (k : ℕ) :
    HasDerivAt (fun s : ℝ ↦ (f s) ^ (k + 1) / ((k + 1).factorial : ℝ))
      (f' * ((f x) ^ k / (k.factorial : ℝ))) x := by
  convert (hf.pow (k + 1)).div_const ((k + 1).factorial : ℝ) using 1
  rw [Nat.factorial_succ]; push_cast
  have h1 : ((k + 1 : ℝ)) ≠ 0 := by positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [h1, h2]

private lemma hasDerivAt_expTaylorRem (m : ℕ) (x : ℝ) :
    HasDerivAt (expTaylorRem (m + 1)) (-expTaylorRem m x) x := by
  change HasDerivAt
    (fun y : ℝ ↦ Real.exp (-y) - ∑ j ∈ Finset.range (m + 1), (-y) ^ j / (j.factorial : ℝ)) _ x
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hsum : HasDerivAt
      (fun y : ℝ ↦ ∑ j ∈ Finset.range (m + 1), (-y) ^ j / (j.factorial : ℝ))
      (-∑ j ∈ Finset.range m, (-x) ^ j / (j.factorial : ℝ)) x := by
    simp_rw [Finset.sum_range_succ']
    have htail : HasDerivAt
        (fun y : ℝ ↦ ∑ k ∈ Finset.range m, (-y) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-∑ k ∈ Finset.range m, (-x) ^ k / (k.factorial : ℝ)) x := by
      simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum (u := Finset.range m)
        (A := fun k (y : ℝ) ↦ (-y) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (A' := fun k ↦ -((-x) ^ k / (k.factorial : ℝ))) fun k _ ↦ by
          simpa using hasDerivAt_pow_div_factorial (hasDerivAt_neg x) k
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_zero] using
      htail.fun_add (hasDerivAt_const x (1 : ℝ))
  convert hexp.sub hsum using 1
  unfold expTaylorRem; ring

private lemma hasDerivAt_expTaylorRem_mul (m : ℕ) (u t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ expTaylorRem (m + 1) (s * u)) (-u * expTaylorRem m (t * u)) t := by
  simpa [Function.comp_def, mul_comm, neg_mul] using
    (hasDerivAt_expTaylorRem m (t * u)).comp t ((hasDerivAt_id t).mul_const u)

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ y : ℝ, HasDerivAt f (f' y) y) (hf' : ∀ y : ℝ, 0 ≤ y → 0 ≤ f' y) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by rw [(hderiv y).deriv]; exact hf' y (interior_subset hy))
  simpa [hf0] using hmono Set.self_mem_Ici hx hx

private lemma expTaylorRem_bounds (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1 : ℝ) ^ m * expTaylorRem m x ∧
      (-1 : ℝ) ^ m * expTaylorRem m x ≤ x ^ m / (m.factorial : ℝ) := by
  induction m generalizing x with
  | zero =>
    simp only [pow_zero, one_mul, expTaylorRem_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  | succ m ih =>
    let g : ℝ → ℝ := fun y ↦ (-1 : ℝ) ^ (m + 1) * expTaylorRem (m + 1) y
    have hg0 : g 0 = 0 := by simp [g, expTaylorRem_at_zero (Nat.succ_pos m)]
    have hg_deriv : ∀ y : ℝ, HasDerivAt g ((-1 : ℝ) ^ m * expTaylorRem m y) y := fun y ↦ by
      convert (hasDerivAt_expTaylorRem m y).const_mul ((-1 : ℝ) ^ (m + 1)) using 1
      rw [pow_succ]; ring
    refine ⟨nonneg_of_deriv_nonneg hg0 hg_deriv (fun y hy ↦ (ih hy).1) hx, sub_nonneg.mp ?_⟩
    exact nonneg_of_deriv_nonneg (f := fun y ↦ y ^ (m + 1) / ((m + 1).factorial : ℝ) - g y)
      (by simp [hg0])
      (fun y ↦ ((hasDerivAt_pow_div_factorial (hasDerivAt_id y) m).congr_deriv
        (by simp)).sub (hg_deriv y))
      (fun y hy ↦ sub_nonneg.mpr (ih hy).2) hx

private lemma abs_expTaylorRem_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |expTaylorRem m x| ≤ x ^ m / (m.factorial : ℝ) := by
  have hb := expTaylorRem_bounds m hx
  rw [← show |(-1 : ℝ) ^ m * expTaylorRem m x| = |expTaylorRem m x| by simp, abs_of_nonneg hb.1]
  exact hb.2

private lemma abs_expTaylorRem_le_of_one_le (m : ℕ) {u t : ℝ} (hu : 0 ≤ u) (ht : 1 ≤ t) :
    |expTaylorRem (m + 1) (t * u)| ≤
      (1 + ∑ j ∈ Finset.range (m + 1), u ^ j / (j.factorial : ℝ)) * t ^ m := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  unfold expTaylorRem
  have h1 : |Real.exp (-(t * u))| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith
  have h2 : |∑ j ∈ Finset.range (m + 1), (-(t * u)) ^ j / (j.factorial : ℝ)| ≤
      (∑ j ∈ Finset.range (m + 1), u ^ j / (j.factorial : ℝ)) * t ^ m := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [abs_div, abs_pow, abs_neg, abs_mul, abs_of_pos htpos, abs_of_nonneg hu,
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)), mul_pow,
      show t ^ j * u ^ j / (j.factorial : ℝ) = (u ^ j / (j.factorial : ℝ)) * t ^ j by ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (by positivity)
  have htm : (1 : ℝ) ≤ t ^ m := one_le_pow₀ ht
  exact (abs_sub _ _).trans (by linarith)

private lemma abs_evenBracket_le (m : ℕ) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    |expTaylorRem m (t * u) - (-t * u) ^ m / (m.factorial : ℝ) * Real.exp (-t)| ≤
      (u ^ (m + 1) / ((m + 1).factorial : ℝ) + u ^ m / (m.factorial : ℝ)) * t ^ (m + 1) := by
  have hdecomp : expTaylorRem m (t * u) - (-t * u) ^ m / (m.factorial : ℝ) * Real.exp (-t) =
      expTaylorRem (m + 1) (t * u) + (-t * u) ^ m / (m.factorial : ℝ) * (1 - Real.exp (-t)) := by
    unfold expTaylorRem; rw [Finset.sum_range_succ, show -(t * u) = -t * u by ring]; ring
  rw [hdecomp]
  have h1 : |expTaylorRem (m + 1) (t * u)| ≤
      (u ^ (m + 1) / ((m + 1).factorial : ℝ)) * t ^ (m + 1) := by
    have hb := abs_expTaylorRem_le (m + 1) (mul_nonneg ht hu)
    rw [mul_pow] at hb; exact hb.trans_eq (by ring)
  have h1e : |1 - Real.exp (-t)| ≤ t := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
    linarith [Real.add_one_le_exp (-t)]
  have h2 : |(-t * u) ^ m / (m.factorial : ℝ) * (1 - Real.exp (-t))| ≤
      (u ^ m / (m.factorial : ℝ)) * t ^ (m + 1) := by
    rw [abs_mul, abs_div, abs_pow, abs_mul, abs_neg, abs_of_nonneg ht, abs_of_nonneg hu,
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)), mul_pow]
    exact (mul_le_mul_of_nonneg_left h1e (by positivity)).trans_eq (by rw [pow_succ]; ring)
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_evenTail_le (m : ℕ) {u t : ℝ} (hu : 0 ≤ u) (ht : 1 ≤ t) :
    |expTaylorRem (m + 1) (t * u) -
        (-t * u) ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (-t)| ≤
      (1 + ∑ j ∈ Finset.range (m + 1), u ^ j / (j.factorial : ℝ)) * t ^ m +
        (u ^ (m + 1) / ((m + 1).factorial : ℝ)) * t ^ (m + 1) * Real.exp (-t) := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  refine (abs_sub _ _).trans (add_le_add (abs_expTaylorRem_le_of_one_le m hu ht) ?_)
  rw [abs_mul, abs_div, abs_pow, abs_mul, abs_neg, abs_of_pos htpos, abs_of_nonneg hu,
    abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), abs_of_pos (Real.exp_pos _), mul_pow]
  exact le_of_eq (by ring)

private lemma integrableOn_exp_neg_Ioi (c : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi c) := by
  simpa using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr zero_lt_one) c

private lemma integral_Ioi_zero_eq_zero_of_hasDerivAt {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hf' : IntegrableOn f' (Set.Ioi 0))
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hftop : Tendsto f atTop (𝓝 0)) :
    ∫ x in Set.Ioi (0 : ℝ), f' x = 0 := by
  let g : ℝ → ℝ := fun x ↦ if x = 0 then 0 else f x
  have hg_cont : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show g 0 = 0 by simp [g]]
    refine hf0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx; simp [g, (Set.mem_Ioi.mp hx).ne']
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (f' x) x := fun x hx ↦
    (hderiv x hx).congr_of_eventuallyEq <| by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; simp [g, (Set.mem_Ioi.mp hy).ne']
  have hg_top : Tendsto g atTop (𝓝 0) := hftop.congr' <| by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx; simp [g, (Set.mem_Ioi.mp hx).ne']
  simpa [g] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hf' hg_top

private lemma integrableOn_odd_integrand (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (hmu : 0 < m ∨ 0 < u) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(m : ℝ) - 1 / 2) * expTaylorRem m (t * u)) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (-(m : ℝ) - 1 / 2) * expTaylorRem m (t * u))
      (volume.restrict (Set.Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun t ht ↦
      ((Real.continuousAt_rpow_const t _ (Or.inl (Set.mem_Ioi.mp ht).ne')).mul
        (by unfold expTaylorRem; fun_prop)).continuousWithinAt) measurableSet_Ioi
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hIoo : IntegrableOn (fun t : ℝ ↦ (u ^ m / (m.factorial : ℝ)) * t ^ (-1 / 2 : ℝ))
        (Set.Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)).const_mul _
    refine hIoo.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htpos : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htpos _)]
    refine (mul_le_mul_of_nonneg_left (abs_expTaylorRem_le m (mul_nonneg htpos.le hu))
      (by positivity)).trans_eq ?_
    rw [mul_pow, show t ^ (-(m : ℝ) - 1 / 2) * (t ^ m * u ^ m / (m.factorial : ℝ)) =
      (u ^ m / (m.factorial : ℝ)) * (t ^ (-(m : ℝ) - 1 / 2) * t ^ m) by ring,
      rpow_mul_pow_eq htpos, show -(m : ℝ) - 1 / 2 + (m : ℝ) = -1 / 2 by ring]
  · rcases m with _ | m
    · have hu_pos : 0 < u := hmu.resolve_left (Nat.lt_irrefl 0)
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu_pos) 0).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)).mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht1) _)]
      simp only [Nat.cast_zero, neg_zero, zero_sub, expTaylorRem_zero, abs_of_pos (Real.exp_pos _)]
      have hrpow : t ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [show -(t * u) = -u * t by ring]; nlinarith [Real.exp_pos (-u * t)]
    · let C : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), u ^ j / (j.factorial : ℝ)
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) zero_lt_one).const_mul
        C).mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
      have htpos : 0 < t := zero_lt_one.trans_le ht1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htpos _)]
      refine (mul_le_mul_of_nonneg_left (abs_expTaylorRem_le_of_one_le m hu ht1)
        (by positivity)).trans_eq ?_
      rw [show t ^ (-((m + 1 : ℕ) : ℝ) - 1 / 2) * (C * t ^ m) =
        C * (t ^ (-((m + 1 : ℕ) : ℝ) - 1 / 2) * t ^ m) by ring, rpow_mul_pow_eq htpos,
        show -((m + 1 : ℕ) : ℝ) - 1 / 2 + (m : ℝ) = -3 / 2 by push_cast; ring]

private noncomputable def oddIntegralConst : ℕ → ℝ
  | 0 => Real.sqrt Real.pi
  | m + 1 => oddIntegralConst m / ((m : ℝ) + 1 / 2)

private lemma oddIntegralConst_pos (m : ℕ) : 0 < oddIntegralConst m := by
  induction m with
  | zero => exact Real.sqrt_pos.mpr Real.pi_pos
  | succ m ih => exact div_pos ih (by positivity)

private lemma integral_odd_integrand (m : ℕ) {u : ℝ} (hu : 0 < u) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-(m : ℝ) - 1 / 2) * expTaylorRem m (t * u) =
      oddIntegralConst m * (-1 : ℝ) ^ m * u ^ ((m : ℝ) - 1 / 2) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_sub, expTaylorRem_zero, oddIntegralConst, pow_zero,
      mul_one]
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -(1 / 2 : ℝ)) (b := u)
      zero_lt_one (by norm_num) hu
    have hcongr : (∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-(t * u))) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-u * t ^ (1 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Real.rpow_one]; congr 2; ring
    rw [hcongr, h, show (-(1 / 2 : ℝ) + 1) / 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      show -(-(1 / 2 : ℝ) + 1) / 1 = -(1 / 2 : ℝ) by norm_num]
    ring
  | succ m ih =>
    let a : ℝ := (m : ℝ) + 1 / 2
    have ha : 0 < a := by positivity
    let f : ℝ → ℝ := fun t ↦ -(a⁻¹) * t ^ (-a) * expTaylorRem (m + 1) (t * u)
    let f' : ℝ → ℝ := fun t ↦
      t ^ (-((m + 1 : ℕ) : ℝ) - 1 / 2) * expTaylorRem (m + 1) (t * u) +
        (u / a) * (t ^ (-(m : ℝ) - 1 / 2) * expTaylorRem m (t * u))
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t := fun t ht ↦ by
      convert (hasDerivAt_neg_inv_mul_rpow ha.ne' (Set.mem_Ioi.mp ht)).mul
        (hasDerivAt_expTaylorRem_mul m u t) using 1
      dsimp only [f']
      rw [show -a - 1 = -((m + 1 : ℕ) : ℝ) - 1 / 2 by dsimp [a]; push_cast; ring,
        show -a = -(m : ℝ) - 1 / 2 by dsimp [a]; ring]
      ring
    have hint1 := integrableOn_odd_integrand (m + 1) hu.le (Or.inl (Nat.succ_pos m))
    have hint2 := integrableOn_odd_integrand m hu.le (Or.inr hu)
    have hf0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦
        (a⁻¹ * u ^ (m + 1) / ((m + 1).factorial : ℝ)) * t ^ (1 / 2 : ℝ)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have htpos : 0 < t := Set.mem_Ioi.mp ht
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr ha),
          abs_of_pos (Real.rpow_pos_of_pos htpos _)]
        refine (mul_le_mul_of_nonneg_left (abs_expTaylorRem_le (m + 1) (mul_nonneg htpos.le hu.le))
          (by positivity)).trans_eq ?_
        rw [mul_pow, show a⁻¹ * t ^ (-a) * (t ^ (m + 1) * u ^ (m + 1) / ((m + 1).factorial : ℝ)) =
          (a⁻¹ * u ^ (m + 1) / ((m + 1).factorial : ℝ)) * (t ^ (-a) * t ^ (m + 1)) by ring,
          rpow_mul_pow_eq htpos,
          show -a + ((m + 1 : ℕ) : ℝ) = 1 / 2 by dsimp [a]; push_cast; ring]
      · simpa using (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).const_mul _
    have hftop : Tendsto f atTop (𝓝 0) := by
      let C : ℝ := a⁻¹ * (1 + ∑ j ∈ Finset.range (m + 1), u ^ j / (j.factorial : ℝ))
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ C * t ^ (-(1 / 2 : ℝ))) ?_ ?_
      · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with t ht
        have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
        have htpos : 0 < t := zero_lt_one.trans_le ht1
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr ha),
          abs_of_pos (Real.rpow_pos_of_pos htpos _)]
        refine (mul_le_mul_of_nonneg_left (abs_expTaylorRem_le_of_one_le m hu.le ht1)
          (by positivity)).trans_eq ?_
        rw [show a⁻¹ * t ^ (-a) *
            ((1 + ∑ j ∈ Finset.range (m + 1), u ^ j / (j.factorial : ℝ)) * t ^ m) =
            C * (t ^ (-a) * t ^ m) by dsimp [C]; ring,
          rpow_mul_pow_eq htpos, show -a + (m : ℝ) = -(1 / 2 : ℝ) by dsimp [a]; ring]
      · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    have h0 := integral_Ioi_zero_eq_zero_of_hasDerivAt hderiv (hint1.add (hint2.const_mul (u / a)))
      hf0 hftop
    dsimp only [f'] at h0
    rw [integral_add hint1 (hint2.const_mul (u / a)), integral_const_mul, ih] at h0
    have hval : ∫ t in Set.Ioi (0 : ℝ),
        t ^ (-((m + 1 : ℕ) : ℝ) - 1 / 2) * expTaylorRem (m + 1) (t * u) =
        -(u / a) * (oddIntegralConst m * (-1 : ℝ) ^ m * u ^ ((m : ℝ) - 1 / 2)) := by linarith
    have hupow : u * u ^ ((m : ℝ) - 1 / 2) = u ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu]; congr 1; push_cast; ring
    rw [hval, ← hupow]; dsimp only [oddIntegralConst, a]; rw [pow_succ]; ring

private noncomputable def evenIntegrand (m : ℕ) (u t : ℝ) : ℝ :=
  t ^ (-(m : ℝ) - 1) * (expTaylorRem m (t * u) - (-t * u) ^ m / (m.factorial : ℝ) * Real.exp (-t))

private lemma integrableOn_even_integrand (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (hmu : 0 < m ∨ 0 < u) :
    IntegrableOn (evenIntegrand m u) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (evenIntegrand m u) (volume.restrict (Set.Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun t ht ↦
      ((Real.continuousAt_rpow_const t _ (Or.inl (Set.mem_Ioi.mp ht).ne')).mul
        (by unfold expTaylorRem; fun_prop)).continuousWithinAt) measurableSet_Ioi
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨?_, ?_⟩
  · let C₀ : ℝ := u ^ (m + 1) / ((m + 1).factorial : ℝ) + u ^ m / (m.factorial : ℝ)
    refine (integrableOn_const (C := C₀) (hs := measure_Ioc_lt_top.ne)).mono'
      (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htpos : 0 < t := ht.1
    rw [Real.norm_eq_abs, evenIntegrand, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htpos _)]
    refine (mul_le_mul_of_nonneg_left (abs_evenBracket_le m hu htpos.le)
      (by positivity)).trans_eq ?_
    rw [show t ^ (-(m : ℝ) - 1) * (C₀ * t ^ (m + 1)) = C₀ * (t ^ (-(m : ℝ) - 1) * t ^ (m + 1)) by
      ring, rpow_mul_pow_eq htpos,
      show -(m : ℝ) - 1 + ((m + 1 : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero, mul_one]
  · rcases m with _ | k
    · have hu_pos : 0 < u := hmu.resolve_left (Nat.lt_irrefl 0)
      refine (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu_pos) 0).mono_set
          (Set.Ioi_subset_Ioi zero_le_one)).add (integrableOn_exp_neg_Ioi 1)).mono'
        (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
      rw [Real.norm_eq_abs, evenIntegrand, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht1) _)]
      simp only [Nat.cast_zero, neg_zero, zero_sub, Real.rpow_neg_one, expTaylorRem_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      have habs : |Real.exp (-(t * u)) - Real.exp (-t)| ≤ Real.exp (-u * t) + Real.exp (-t) :=
        (abs_sub _ _).trans_eq (by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
            show -(t * u) = -u * t by ring])
      exact (mul_le_mul (inv_le_one_of_one_le₀ ht1) habs (abs_nonneg _) zero_le_one).trans
        (one_mul _).le
    · let C₁ : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), u ^ j / (j.factorial : ℝ)
      let C₂ : ℝ := u ^ (k + 1) / ((k + 1).factorial : ℝ)
      refine (((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
          C₁).add ((integrableOn_exp_neg_Ioi 1).const_mul C₂)).mono'
        (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
      have htpos : 0 < t := zero_lt_one.trans_le ht1
      rw [Real.norm_eq_abs, evenIntegrand, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htpos _)]
      have hpow2 : t ^ (-((k + 1 : ℕ) : ℝ) - 1) * t ^ (k + 1) ≤ 1 := by
        rw [rpow_mul_pow_eq htpos, show -((k + 1 : ℕ) : ℝ) - 1 + ((k + 1 : ℕ) : ℝ) = -1 by ring]
        simpa using Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (-1 : ℝ) ≤ 0)
      refine (mul_le_mul_of_nonneg_left (abs_evenTail_le k hu ht1) (by positivity)).trans ?_
      rw [show t ^ (-((k + 1 : ℕ) : ℝ) - 1) * (C₁ * t ^ k + C₂ * t ^ (k + 1) * Real.exp (-t)) =
        C₁ * (t ^ (-((k + 1 : ℕ) : ℝ) - 1) * t ^ k) +
          (C₂ * Real.exp (-t)) * (t ^ (-((k + 1 : ℕ) : ℝ) - 1) * t ^ (k + 1)) by ring,
        rpow_mul_pow_eq htpos, show -((k + 1 : ℕ) : ℝ) - 1 + (k : ℝ) = -2 by push_cast; ring]
      dsimp only [Pi.add_apply]
      nlinarith [mul_nonneg (by positivity : 0 ≤ C₂) (Real.exp_pos (-t)).le]

private lemma integral_even_integrand_zero {u : ℝ} (hu : 0 < u) :
    ∫ t in Set.Ioi (0 : ℝ), evenIntegrand 0 u t = -Real.log u := by
  have heq : ∀ t ∈ Set.Ioi (0 : ℝ),
      evenIntegrand 0 u t = t⁻¹ • (Real.exp (-(u * t)) - Real.exp (-(1 * t))) := fun t _ ↦ by
    simp [evenIntegrand, expTaylorRem_zero, Real.rpow_neg_one, smul_eq_mul, mul_comm]
  have hint := (integrableOn_even_integrand 0 hu.le (Or.inr hu)).congr_fun heq measurableSet_Ioi
  have hcont : Continuous fun s : ℝ ↦ Real.exp (-s) := by fun_prop
  have hL : Tendsto (fun s : ℝ ↦ Real.exp (-s)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    Frullani.integral_Ioi_eq (hcont.locallyIntegrable.locallyIntegrableOn (Set.Ioi 0))
      hu zero_lt_one hL (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) hint]
  simp [Real.log_inv]

private lemma integral_even_integrand_step (m : ℕ) {u : ℝ} (hu : 0 < u) :
    ∫ t in Set.Ioi (0 : ℝ), evenIntegrand (m + 1) u t =
      -(u / ((m + 1 : ℕ) : ℝ)) * (∫ t in Set.Ioi (0 : ℝ), evenIntegrand m u t) +
        (-u) ^ (m + 1) / (((m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)) := by
  let a : ℝ := ((m + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  let c₃ : ℝ := (-u) ^ (m + 1) / (a * ((m + 1).factorial : ℝ))
  let B : ℝ → ℝ := fun t ↦
    expTaylorRem (m + 1) (t * u) - (-t * u) ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (-t)
  let g : ℝ → ℝ := fun t ↦ -(a⁻¹) * t ^ (-a) * B t
  let g' : ℝ → ℝ := fun t ↦
    evenIntegrand (m + 1) u t + (u / a) * evenIntegrand m u t - c₃ * Real.exp (-t)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have htpos : 0 < t := Set.mem_Ioi.mp ht
    have hdB : HasDerivAt B
        (-u * (expTaylorRem m (t * u) - (-t * u) ^ m / (m.factorial : ℝ) * Real.exp (-t)) +
          (-t * u) ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (-t)) t := by
      have h2 := hasDerivAt_pow_div_factorial
        (by simpa using (hasDerivAt_neg t).mul_const u : HasDerivAt (fun s : ℝ ↦ -s * u) (-u) t) m
      have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      convert (hasDerivAt_expTaylorRem_mul m u t).sub (h2.mul h3) using 1; ring
    convert (hasDerivAt_neg_inv_mul_rpow ha.ne' htpos).mul hdB using 1
    dsimp only [g', evenIntegrand, B, c₃]
    have hpow_cancel : t ^ (-a) * (-t * u) ^ (m + 1) = (-u) ^ (m + 1) := by
      rw [show (-t * u) ^ (m + 1) = t ^ (m + 1) * (-u) ^ (m + 1) by rw [← mul_pow]; congr 1; ring,
        ← mul_assoc, rpow_mul_pow_eq htpos, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [mul_add, show -(a⁻¹) * t ^ (-a) *
        (-u * (expTaylorRem m (t * u) - (-t * u) ^ m / (m.factorial : ℝ) * Real.exp (-t))) =
        (u / a) * (t ^ (-(m : ℝ) - 1) *
          (expTaylorRem m (t * u) - (-t * u) ^ m / (m.factorial : ℝ) * Real.exp (-t))) by
        rw [show -a = -(m : ℝ) - 1 by dsimp [a]; push_cast; ring]; ring,
      show -(a⁻¹) * t ^ (-a) * ((-t * u) ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (-t)) =
        -((-u) ^ (m + 1) / (a * ((m + 1).factorial : ℝ))) * Real.exp (-t) by
        rw [← hpow_cancel]; ring]
    ring
  have hint1 := integrableOn_even_integrand (m + 1) hu.le (Or.inl (Nat.succ_pos m))
  have hint2 := (integrableOn_even_integrand m hu.le (Or.inr hu)).const_mul (u / a)
  have hint3 := (integrableOn_exp_neg_Ioi 0).const_mul c₃
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    let C₀ : ℝ :=
      a⁻¹ * (u ^ (m + 2) / ((m + 2).factorial : ℝ) + u ^ (m + 1) / ((m + 1).factorial : ℝ))
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ C₀ * t) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htpos : 0 < t := Set.mem_Ioi.mp ht
      dsimp only [g, B]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr ha),
        abs_of_pos (Real.rpow_pos_of_pos htpos _)]
      refine (mul_le_mul_of_nonneg_left (abs_evenBracket_le (m + 1) hu.le htpos.le)
        (by positivity)).trans_eq ?_
      rw [show a⁻¹ * t ^ (-a) *
          ((u ^ (m + 2) / ((m + 2).factorial : ℝ) + u ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            t ^ (m + 2)) = C₀ * (t ^ (-a) * t ^ (m + 2)) by dsimp [C₀]; ring,
        rpow_mul_pow_eq htpos,
        show -a + ((m + 2 : ℕ) : ℝ) = 1 by dsimp [a]; push_cast; ring, Real.rpow_one]
    · simpa using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul C₀
  have hgtop : Tendsto g atTop (𝓝 0) := by
    let C₁ : ℝ := a⁻¹ * (1 + ∑ j ∈ Finset.range (m + 1), u ^ j / (j.factorial : ℝ))
    let C₂ : ℝ := a⁻¹ * (u ^ (m + 1) / ((m + 1).factorial : ℝ))
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ C₁ * t⁻¹ + C₂ * Real.exp (-t)) ?_ ?_
    · filter_upwards [Ioi_mem_atTop (1 : ℝ)] with t ht
      have ht1 : 1 ≤ t := (Set.mem_Ioi.mp ht).le
      have htpos : 0 < t := zero_lt_one.trans_le ht1
      dsimp only [g, B]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr ha),
        abs_of_pos (Real.rpow_pos_of_pos htpos _)]
      refine (mul_le_mul_of_nonneg_left (abs_evenTail_le m hu.le ht1) (by positivity)).trans_eq ?_
      rw [show a⁻¹ * t ^ (-a) *
          ((1 + ∑ j ∈ Finset.range (m + 1), u ^ j / (j.factorial : ℝ)) * t ^ m +
            (u ^ (m + 1) / ((m + 1).factorial : ℝ)) * t ^ (m + 1) * Real.exp (-t)) =
          C₁ * (t ^ (-a) * t ^ m) + C₂ * (t ^ (-a) * t ^ (m + 1)) * Real.exp (-t) by
          dsimp [C₁, C₂]; ring,
        rpow_mul_pow_eq htpos, rpow_mul_pow_eq htpos,
        show -a + (m : ℝ) = -1 by dsimp [a]; push_cast; ring, Real.rpow_neg_one,
        show -a + ((m + 1 : ℕ) : ℝ) = 0 by dsimp [a]; ring, Real.rpow_zero, mul_one]
    · simpa using (tendsto_inv_atTop_zero.const_mul C₁).add
        ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C₂)
  have h12 : IntegrableOn (fun t : ℝ ↦ evenIntegrand (m + 1) u t + (u / a) * evenIntegrand m u t)
      (Set.Ioi 0) := hint1.add hint2
  have h0 := integral_Ioi_zero_eq_zero_of_hasDerivAt hderiv (h12.sub hint3) hg0 hgtop
  dsimp only [g'] at h0
  rw [integral_sub h12 hint3, integral_add hint1 hint2, integral_const_mul,
    integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at h0
  dsimp only [c₃] at h0; linarith

private lemma integral_even_integrand {m : ℕ} (hm : 0 < m) :
    ∃ A : ℝ, ∀ u : ℝ, 0 ≤ u →
      ∫ t in Set.Ioi (0 : ℝ), evenIntegrand m u t =
        (-1 : ℝ) ^ (m + 1) / (m.factorial : ℝ) * (u ^ m * Real.log u) + A * u ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  induction k with
  | zero =>
    refine ⟨-1, fun u hu ↦ ?_⟩
    rcases hu.eq_or_lt with rfl | hpos
    · have hz : evenIntegrand 1 0 = 0 := by
        ext t; simp [evenIntegrand, expTaylorRem_at_zero zero_lt_one]
      simp [hz]
    · rw [integral_even_integrand_step 0 hpos, integral_even_integrand_zero hpos]; norm_num
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih (Nat.succ_pos k)
    refine ⟨-(A / ((k + 2 : ℕ) : ℝ)) +
        (-1 : ℝ) ^ (k + 2) / (((k + 2 : ℕ) : ℝ) * ((k + 2).factorial : ℝ)), fun u hu ↦ ?_⟩
    rcases hu.eq_or_lt with rfl | hpos
    · have hz : evenIntegrand (k + 2) 0 = 0 := by
        ext t; simp [evenIntegrand, expTaylorRem_at_zero (Nat.succ_pos _)]
      simp [hz]
    · rw [integral_even_integrand_step (k + 1) hpos, hA u hu]
      have hfac : (((k + 2).factorial : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ (k + 1)]; push_cast; ring
      have hne1 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [show (-u) ^ (k + 2) = (-1 : ℝ) ^ (k + 2) * u ^ (k + 2) by rw [← mul_pow]; congr 1; ring,
        show (-1 : ℝ) ^ (k + 3) = -((-1 : ℝ) ^ (k + 2)) by rw [pow_succ]; ring,
        hfac, show u ^ (k + 2) = u * u ^ (k + 1) by rw [pow_succ]; ring]
      field_simp [hne1, hne2]
      ring

private lemma setIntegral_Ioi_pos_of_continuous_pos {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t) :
    0 < ∫ t in Set.Ioi (0 : ℝ), f t := by
  have h1 : 0 < ∫ t in Set.Icc (1 : ℝ) 2, f t := by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2))
      (hf_cont.mono fun t ht ↦ zero_lt_one.trans_le ht.1)
    have hmpos : 0 < f t₀ := hf_pos t₀ (zero_lt_one.trans_le ht₀.1)
    have hle : ∫ _ in Set.Icc (1 : ℝ) 2, f t₀ ≤ ∫ t in Set.Icc (1 : ℝ) 2, f t :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        (hf_int.mono_set fun t ht ↦ zero_lt_one.trans_le ht.1) measurableSet_Icc
        fun t ht ↦ hmin ht
    have hconst : ∫ _ in Set.Icc (1 : ℝ) 2, f t₀ = f t₀ := by simp; ring
    linarith
  exact h1.trans_le <| setIntegral_mono_set hf_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hf_pos t ht).le)
    (Eventually.of_forall fun t ht ↦ zero_lt_one.trans_le ht.1)

private lemma sum_weighted_integral_pos {d N : ℕ} {α : ℝ} (hα : 0 < α) {p : ℝ}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x)
    {c : Fin (N + 1) → ℝ} (hc : c ≠ 0) {K : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ} {Q : ℝ}
    (hK_int : ∀ a b, IntegrableOn (K a b) (Set.Ioi 0))
    (hQ : α * Q = ∑ a, ∑ b, c a * c b * ∫ t in Set.Ioi (0 : ℝ), K a b t)
    (hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∑ a, ∑ b, c a * c b * K a b t) =
        t ^ p * (∑ a, ∑ b, c a * c b * Real.exp (-t * ‖x a - x b‖ ^ 2))) :
    0 < Q := by
  have hsum_int : ∀ a b, IntegrableOn (fun t : ℝ ↦ c a * c b * K a b t) (Set.Ioi 0) :=
    fun a b ↦ (hK_int a b).const_mul _
  have htot_int : IntegrableOn (fun t : ℝ ↦ ∑ a, ∑ b, c a * c b * K a b t) (Set.Ioi 0) :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hsum_int a b
  have hlhs : α * Q = ∫ t in Set.Ioi (0 : ℝ),
      t ^ p * (∑ a, ∑ b, c a * c b * Real.exp (-t * ‖x a - x b‖ ^ 2)) := by
    rw [hQ]
    calc
      (∑ a, ∑ b, c a * c b * ∫ t in Set.Ioi (0 : ℝ), K a b t)
        = ∫ t in Set.Ioi (0 : ℝ), ∑ a, ∑ b, c a * c b * K a b t := by
          simp_rw [← integral_const_mul]; symm
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hsum_int a b]
          exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hsum_int a b
      _ = ∫ t in Set.Ioi (0 : ℝ),
            t ^ p * (∑ a, ∑ b, c a * c b * Real.exp (-t * ‖x a - x b‖ ^ 2)) :=
          setIntegral_congr_fun measurableSet_Ioi hpoint
  have hf_int := htot_int.congr_fun hpoint measurableSet_Ioi
  have hf_cont : ContinuousOn
      (fun t : ℝ ↦ t ^ p * (∑ a, ∑ b, c a * c b * Real.exp (-t * ‖x a - x b‖ ^ 2)))
      (Set.Ioi 0) := fun t ht ↦
    ((Real.continuousAt_rpow_const t _ (Or.inl (Set.mem_Ioi.mp ht).ne')).mul
      (by fun_prop : Continuous fun s : ℝ ↦
        ∑ a, ∑ b, c a * c b * Real.exp (-s * ‖x a - x b‖ ^ 2)).continuousAt).continuousWithinAt
  have hf_pos : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 < t ^ p * (∑ a, ∑ b, c a * c b * Real.exp (-t * ‖x a - x b‖ ^ 2)) := fun t ht ↦
    mul_pos (Real.rpow_pos_of_pos (Set.mem_Ioi.mp ht) _)
      (gaussian_quadraticForm_pos_euclidean ht hx hc)
  exact pos_of_mul_pos_right (hlhs ▸ setIntegral_Ioi_pos_of_continuous_pos hf_int hf_cont hf_pos)
    hα.le

private lemma sum_expTaylorRem_eq_sum_exp {d deg m N : ℕ}
    {x : Fin (N + 1) → EuclideanSpace ℝ (Fin d)} {c : Fin (N + 1) → ℝ}
    (hann : ∀ p ∈ euclideanPolySubspace d deg, ∑ a, c a * p (x a) = 0)
    (hm : ∀ j ∈ Finset.range m, j ≤ deg) (t : ℝ) :
    (∑ a, ∑ b, c a * c b * expTaylorRem m (t * ‖x a - x b‖ ^ 2)) =
      ∑ a, ∑ b, c a * c b * Real.exp (-t * ‖x a - x b‖ ^ 2) := by
  have hexp : ∀ a b : Fin (N + 1),
      c a * c b * expTaylorRem m (t * ‖x a - x b‖ ^ 2) =
        c a * c b * Real.exp (-t * ‖x a - x b‖ ^ 2) -
          ∑ j ∈ Finset.range m,
            ((-t) ^ j / (j.factorial : ℝ)) * (c a * c b * (‖x a - x b‖ ^ 2) ^ j) := fun a b ↦ by
    dsimp only [expTaylorRem]
    rw [show -(t * ‖x a - x b‖ ^ 2) = -t * ‖x a - x b‖ ^ 2 by ring, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
  simp_rw [hexp, Finset.sum_sub_distrib]
  have hkill :
      ∑ a, ∑ b, ∑ j ∈ Finset.range m,
          ((-t) ^ j / (j.factorial : ℝ)) * (c a * c b * (‖x a - x b‖ ^ 2) ^ j) = 0 := by
    have hswap : ∀ a : Fin (N + 1),
        ∑ b, ∑ j ∈ Finset.range m,
            ((-t) ^ j / (j.factorial : ℝ)) * (c a * c b * (‖x a - x b‖ ^ 2) ^ j) =
          ∑ j ∈ Finset.range m, ∑ b,
            ((-t) ^ j / (j.factorial : ℝ)) * (c a * c b * (‖x a - x b‖ ^ 2) ^ j) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hpull :
        (∑ a, ∑ b, ((-t) ^ j / (j.factorial : ℝ)) * (c a * c b * (‖x a - x b‖ ^ 2) ^ j)) =
          ((-t) ^ j / (j.factorial : ℝ)) * ∑ a, ∑ b, c a * c b * (‖x a - x b‖ ^ 2) ^ j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum ..).symm
    rw [hpull, sum_sq_norm_sub_pow_eq_zero hann (hm j hj), mul_zero]
  rw [hkill, sub_zero]

private lemma sum_mul_factor {ι : Type*} [Fintype ι] (c : ι → ℝ) (α : ℝ) (f : ι → ι → ℝ) :
    (∑ a, ∑ b, c a * c b * (α * f a b)) = α * ∑ a, ∑ b, c a * c b * f a b := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Micchelli--Duchon Conditional Positive Definiteness Theorem**: for every dimension $d$,
every polyharmonic order $\ell \ge 1$, and every polynomial degree
$\mathrm{deg} \ge \lfloor \ell / 2 \rfloor$, the sign-normalized polyharmonic spline kernel
`signedPolyharmonicKernel ℓ` on `EuclideanSpace ℝ (Fin d)` is unconditionally strictly
conditionally positive definite with respect to `euclideanPolySubspace d deg`. -/
theorem isStrictlyCPD_signedPolyharmonicKernel {d ℓ deg : ℕ} (hℓ : 0 < ℓ) (hdeg : ℓ / 2 ≤ deg) :
    Matrix.IsStrictlyCPD (euclideanPolySubspace d deg)
      (signedPolyharmonicKernel ℓ (E := EuclideanSpace ℝ (Fin d))) := by
  rw [Matrix.isStrictlyCPD_iff]
  refine ⟨signedPolyharmonicKernel_symm ℓ, fun N x hx c hc hann ↦ ?_⟩
  rcases Nat.even_or_odd ℓ with hev | hodd
  · rcases hev with ⟨m, rfl⟩
    have hm_pos : 0 < m := by omega
    have hdiv : (m + m) / 2 = m := by omega
    obtain ⟨A, hA⟩ := integral_even_integrand hm_pos
    have hker : ∀ a b : Fin (N + 1),
        ∫ t in Set.Ioi (0 : ℝ), evenIntegrand m (‖x a - x b‖ ^ 2) t =
          (2 / (m.factorial : ℝ)) * signedPolyharmonicKernel (m + m) (x a) (x b) +
            A * (‖x a - x b‖ ^ 2) ^ m := by
      intro a b
      rw [hA (‖x a - x b‖ ^ 2) (sq_nonneg _), signedPolyharmonicKernel_def, polyharmonicKernel_def,
        polyharmonicProfile_of_even ⟨m, rfl⟩, hdiv, show m + m = 2 * m by omega]
      congr 1
      by_cases hr : ‖x a - x b‖ = 0
      · simp [hr, zero_pow hm_pos.ne', zero_pow (Nat.mul_ne_zero (by norm_num : 2 ≠ 0) hm_pos.ne')]
      · rw [← pow_mul, mul_comm 2 m, Real.log_pow]; push_cast; ring
    refine sum_weighted_integral_pos (α := 2 / (m.factorial : ℝ)) (by positivity)
      (p := -(m : ℝ) - 1) hx hc
      (K := fun a b t ↦ evenIntegrand m (‖x a - x b‖ ^ 2) t)
      (fun a b ↦ integrableOn_even_integrand m (sq_nonneg _) (Or.inl hm_pos)) ?_ ?_
    · simp_rw [hker, mul_add, Finset.sum_add_distrib, sum_mul_factor]
      rw [sum_sq_norm_sub_pow_eq_zero hann (hdiv ▸ hdeg), mul_zero, add_zero]
    · intro t _
      simp only [evenIntegrand]
      rw [sum_mul_factor]
      congr 1
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [sum_expTaylorRem_eq_sum_exp hann (fun j hj ↦
        (Nat.le_of_lt (Finset.mem_range.mp hj)).trans (hdiv ▸ hdeg))]
      have htail :
          ∑ a, ∑ b, c a * c b * ((-t * ‖x a - x b‖ ^ 2) ^ m / (m.factorial : ℝ) * Real.exp (-t)) =
            0 := by
        have hrew : ∀ a b : Fin (N + 1),
            (-t * ‖x a - x b‖ ^ 2) ^ m / (m.factorial : ℝ) * Real.exp (-t) =
              ((-t) ^ m / (m.factorial : ℝ) * Real.exp (-t)) * (‖x a - x b‖ ^ 2) ^ m :=
          fun a b ↦ by rw [mul_pow]; ring
        simp_rw [hrew, sum_mul_factor]
        rw [sum_sq_norm_sub_pow_eq_zero hann (hdiv ▸ hdeg), mul_zero]
      rw [htail, sub_zero]
  · rcases hodd with ⟨k, rfl⟩
    let m : ℕ := k + 1
    have hm_pos : 0 < m := Nat.succ_pos k
    have hdiv : (2 * k + 1) / 2 = k := by omega
    have hker : ∀ a b : Fin (N + 1),
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(m : ℝ) - 1 / 2) * expTaylorRem m (t * ‖x a - x b‖ ^ 2) =
          oddIntegralConst m * signedPolyharmonicKernel (2 * k + 1) (x a) (x b) := by
      intro a b
      rw [signedPolyharmonicKernel_def, polyharmonicKernel_def,
        polyharmonicProfile_of_odd (odd_two_mul_add_one k), hdiv]
      by_cases hr : ‖x a - x b‖ = 0
      · simp [hr, expTaylorRem_at_zero hm_pos, zero_pow hℓ.ne']
      · have hrpos : 0 < ‖x a - x b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
        rw [integral_odd_integrand m (sq_pos_of_pos hrpos)]
        have hpow : (‖x a - x b‖ ^ 2) ^ ((m : ℝ) - 1 / 2) = ‖x a - x b‖ ^ (2 * k + 1) := by
          rw [← Real.rpow_natCast ‖x a - x b‖ 2, ← Real.rpow_mul hrpos.le,
            ← Real.rpow_natCast ‖x a - x b‖ (2 * k + 1)]
          congr 1; dsimp [m]; push_cast; ring
        rw [hpow]; dsimp [m]; ring
    refine sum_weighted_integral_pos (oddIntegralConst_pos m) (p := -(m : ℝ) - 1 / 2) hx hc
      (K := fun a b t ↦ t ^ (-(m : ℝ) - 1 / 2) * expTaylorRem m (t * ‖x a - x b‖ ^ 2))
      (fun a b ↦ integrableOn_odd_integrand m (sq_nonneg _) (Or.inl hm_pos))
      (by simp_rw [hker, sum_mul_factor]) fun t _ ↦ by
        rw [sum_mul_factor]
        congr 1
        exact sum_expTaylorRem_eq_sum_exp hann (fun j hj ↦ by
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega) t

/-- **Sharpness witness**: at polyharmonic order $\ell = 2$ (the thin-plate spline kernel
$r^2 \log r$) on the nontrivial space `EuclideanSpace ℝ (Fin 1)`, conditioning only on constant
functions (`deg = 0 < ℓ / 2`) fails strict conditional positive definiteness, witnessed by the two
nodes $0, e_0$ and weight vector $(1, -1)$. -/
theorem not_isStrictlyCPD_signedPolyharmonicKernel_two_zero :
    ¬ Matrix.IsStrictlyCPD (euclideanPolySubspace 1 0)
        (signedPolyharmonicKernel 2 (E := EuclideanSpace ℝ (Fin 1))) := by
  intro h
  let x : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun i ↦ if i = 0 then 0 else EuclideanSpace.single 0 (1 : ℝ)
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hx : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij; simp [x] at h0
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij; simp [x] at h0
    · rfl
  have hc : c ≠ 0 := fun h0 ↦ by have := congrFun h0 0; simp [c] at this
  have hann : ∀ p ∈ euclideanPolySubspace 1 0, ∑ j : Fin 2, c j * p (x j) = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨α, rfl⟩ := hu
      have hα0 : α.val = 0 := by
        ext j; have hle := α.apply_le j; simp only [Pi.zero_apply]; omega
      simp [hα0, Fin.sum_univ_two, c]
    | zero => simp
    | add u v _ _ hu hv => simp [mul_add, Finset.sum_add_distrib, hu, hv]
    | smul r u _ hu =>
      have hpull : ∑ j : Fin 2, c j * ((r • u) (x j)) = r * ∑ j : Fin 2, c j * u (x j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hpull, hu, mul_zero]
  have hpos := (Matrix.isStrictlyCPD_iff.mp h).2 1 x hx c hc hann
  have hnorm01 : ‖x 0 - x 1‖ = 1 := by simp [x, PiLp.norm_single]
  have hnorm10 : ‖x 1 - x 0‖ = 1 := by rw [norm_sub_rev, hnorm01]
  have hquad :
      ∑ j : Fin 2, ∑ k : Fin 2, c j * c k * signedPolyharmonicKernel 2 (x j) (x k) = 0 := by
    rw [Fin.sum_univ_two]
    simp [Fin.sum_univ_two, signedPolyharmonicKernel_def, polyharmonicKernel_def, hnorm01, hnorm10]
  linarith

end RadialBasis
