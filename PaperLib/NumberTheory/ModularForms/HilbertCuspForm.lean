module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.FractionalIdeal.Operations

import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform

/-!
# Hilbert Cusp Forms of Weight Two

Foundational theory of Hilbert cuspidal modular forms of parallel weight two over a totally real
number field $K$ at nonzero integral level $\mathfrak{n} \subseteq \mathcal{O}_K$:

1. **Product upper half-plane and weight-two slash action**: the open product domain
   `HilbertModular.upperHalfProd` inside $\mathbb{C}^{\mathrm{Hom}(K, \mathbb{R})}$ and the
   weight-two slash operator `HilbertModular.hilbertWeightTwoSlash` for totally positive determinant
   matrices in $\mathrm{GL}_2(K)$, satisfying the cocycle law and $\mathbb{C}$-linearity.
2. **Hilbert cusp forms of parallel weight two (`HilbertModular.WeightTwoCuspForm`)**:
   collections of holomorphic functions indexed by nonzero fractional ideal classes, invariant under
   the weight-two congruence slash action (with trivial central character on finite ideles), and
   vanishing at every cusp, equipped with $\mathbb{C}$-vector space structure and continuity.
3. **Normalized first Fourier coefficient (`HilbertModular.fourierCoeffOne`)**: $\mathbb{C}$-linear
   extraction of the $(1)$-Fourier coefficient $c((1), f)$ by evaluating `f.toFun` at the
   different-ideal component $\mathfrak{d}_K$ (whose trace-dual Fourier lattice is
   $\mathcal{O}_K$), integrating over a fundamental domain for $\mathcal{O}_K$, and scaling by
   $N(\mathfrak{d}_K)^{-1} = |\mathrm{disc}(K)|^{-1}$ (Shimura 1978, *Duke Math. J.* 45,
   Prop. 2.2).
4. **Hecke operators and eigenforms (`HilbertModular.HeckeCoset`,
   `HilbertModular.IsHeckeEigenformAt`)**: finite left-coset decompositions for the Hecke
   correspondence at primes $\mathfrak{q} \nmid \mathfrak{n}$ and the Hecke eigenform condition.
5. **Oldform submodule (`HilbertModular.degeneracyLift`, `HilbertModular.oldformSubmodule`)**:
   degeneracy maps raising level from $\mathfrak{m}$ to $\mathfrak{n}$ whenever
   $\mathfrak{d}\mathfrak{m} \mid \mathfrak{n}$, and the spanned oldform subspace.
6. **Base-case vanishing (`HilbertModular.subsingleton_weightTwoCuspForm_rat_top`)**: there are no
   nonzero weight-two Hilbert cusp forms over $\mathbb{Q}$ of full level $(1)$.

## Main declarations

- `HilbertModular.upperHalfProd`, `HilbertModular.isOpen_upperHalfProd`
- `HilbertModular.hilbertWeightTwoSlash`, `HilbertModular.hilbertWeightTwoSlash_one`,
  `HilbertModular.hilbertWeightTwoSlash_mul`
- `HilbertModular.WeightTwoCuspForm`, `HilbertModular.WeightTwoCuspForm.continuous`
- `HilbertModular.fourierCoeffOne`, `HilbertModular.fourierCoeffOne_zero`
- `HilbertModular.HeckeMatrix`, `HilbertModular.HeckeCoset`,
  `HilbertModular.finite_heckeCoset`, `HilbertModular.IsHeckeEigenformAt`
- `HilbertModular.degeneracyLift`, `HilbertModular.oldformSubmodule`
- `HilbertModular.subsingleton_weightTwoCuspForm_rat_top`

## References

* Narasimha Kumar, Satyabrat Sahoo, *On the solutions of $x^2= By^p+Cz^p$ and $2x^2= By^p+Cz^p$
  over totally real fields*, arXiv:2301.09263 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped NumberField nonZeroDivisors MatrixGroups

universe u

namespace HilbertModular

section UpperHalfAndSlash

/-- The open product of upper half-planes inside `ℂ ^ (K →+* ℝ)`. -/
def upperHalfProd (K : Type u) [Field K] : Set ((K →+* ℝ) → ℂ) :=
  {w | ∀ σ : K →+* ℝ, 0 < (w σ).im}

/-- Definitional formula for `HilbertModular.upperHalfProd`. -/
theorem upperHalfProd_def (K : Type u) [Field K] :
    upperHalfProd K = {w | ∀ σ : K →+* ℝ, 0 < (w σ).im} := by
  rw [upperHalfProd]

/-- Membership characterization for `HilbertModular.upperHalfProd`. -/
@[simp, grind =]
theorem mem_upperHalfProd_iff {K : Type u} [Field K] {w : (K →+* ℝ) → ℂ} :
    w ∈ upperHalfProd K ↔ ∀ σ : K →+* ℝ, 0 < (w σ).im := by
  rw [upperHalfProd_def]; rfl

/-- The product upper half-plane `HilbertModular.upperHalfProd K` is open for any number field
`K`. -/
theorem isOpen_upperHalfProd (K : Type u) [Field K] [NumberField K] :
    IsOpen (upperHalfProd K) := by
  have hpi : upperHalfProd K = Set.pi Set.univ fun _ : K →+* ℝ ↦ {z : ℂ | 0 < z.im} := by
    ext w; simp [upperHalfProd_def]
  rw [hpi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_lt continuous_const Complex.continuous_im

private lemma map_gl_det_pos {K : Type u} [Field K] (g : GL (Fin 2) K)
    (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val)) (σ : K →+* ℝ) :
    0 < (Matrix.GeneralLinearGroup.map σ g).det.val := by
  rw [Matrix.GeneralLinearGroup.map_det, Units.coe_map, RingHom.toMonoidHom_mk,
    Matrix.GeneralLinearGroup.val_det_apply]
  exact hg σ

/-- Parallel weight-two Hilbert modular slash action of a totally positive determinant matrix
`g ∈ GL_2(K)` on functions `(K →+* ℝ) → UpperHalfPlane → ℂ`. -/
noncomputable def hilbertWeightTwoSlash {K : Type u} [Field K] [NumberField K]
    (g : GL (Fin 2) K) (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val))
    (f : ((K →+* ℝ) → UpperHalfPlane) → ℂ) (z : (K →+* ℝ) → UpperHalfPlane) : ℂ :=
  (∏ σ : K →+* ℝ,
    ((σ (Matrix.det g.val) : ℂ) *
      (((σ (g.val 1 0) : ℂ) * (z σ : ℂ) + (σ (g.val 1 1) : ℂ))⁻¹) ^ 2)) *
    f (fun σ ↦ (⟨Matrix.GeneralLinearGroup.map σ g, map_gl_det_pos g hg σ⟩ :
      Matrix.GLPos (Fin 2) ℝ) • z σ)

/-- Evaluation formula for `HilbertModular.hilbertWeightTwoSlash`. -/
@[simp, grind =]
theorem hilbertWeightTwoSlash_apply {K : Type u} [Field K] [NumberField K]
    (g : GL (Fin 2) K) (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val))
    (f : ((K →+* ℝ) → UpperHalfPlane) → ℂ) (z : (K →+* ℝ) → UpperHalfPlane) :
    hilbertWeightTwoSlash g hg f z =
      (∏ σ : K →+* ℝ,
        ((σ (Matrix.det g.val) : ℂ) *
          (((σ (g.val 1 0) : ℂ) * (z σ : ℂ) + (σ (g.val 1 1) : ℂ))⁻¹) ^ 2)) *
        f (fun σ ↦ Matrix.GeneralLinearGroup.map σ g • z σ) := by
  rw [hilbertWeightTwoSlash]; rfl

/-- Definitional formula for `HilbertModular.hilbertWeightTwoSlash`. -/
theorem hilbertWeightTwoSlash_def {K : Type u} [Field K] [NumberField K]
    (g : GL (Fin 2) K) (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val))
    (f : ((K →+* ℝ) → UpperHalfPlane) → ℂ) :
    hilbertWeightTwoSlash g hg f = fun z ↦
      (∏ σ : K →+* ℝ,
        ((σ (Matrix.det g.val) : ℂ) *
          (((σ (g.val 1 0) : ℂ) * (z σ : ℂ) + (σ (g.val 1 1) : ℂ))⁻¹) ^ 2)) *
        f (fun σ ↦ Matrix.GeneralLinearGroup.map σ g • z σ) :=
  funext (hilbertWeightTwoSlash_apply g hg f)

/-- The identity matrix acts trivially under `HilbertModular.hilbertWeightTwoSlash`. -/
theorem hilbertWeightTwoSlash_one {K : Type u} [Field K] [NumberField K]
    (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det (1 : GL (Fin 2) K).val))
    (f : ((K →+* ℝ) → UpperHalfPlane) → ℂ) (z : (K →+* ℝ) → UpperHalfPlane) :
    hilbertWeightTwoSlash (1 : GL (Fin 2) K) hg f z = f z := by
  simp [hilbertWeightTwoSlash_apply]

/-- Cocycle identity for `HilbertModular.hilbertWeightTwoSlash`. -/
theorem hilbertWeightTwoSlash_mul {K : Type u} [Field K] [NumberField K]
    (g h : GL (Fin 2) K) (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val))
    (hh : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det h.val))
    (hgh : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det (g * h).val))
    (f : ((K →+* ℝ) → UpperHalfPlane) → ℂ) (z : (K →+* ℝ) → UpperHalfPlane) :
    hilbertWeightTwoSlash (g * h) hgh f z =
      hilbertWeightTwoSlash h hh (hilbertWeightTwoSlash g hg f) z := by
  simp only [hilbertWeightTwoSlash_apply]
  have hsmul : (fun σ : K →+* ℝ ↦ Matrix.GeneralLinearGroup.map σ (g * h) • z σ) =
      (fun σ : K →+* ℝ ↦
        Matrix.GeneralLinearGroup.map σ g • (Matrix.GeneralLinearGroup.map σ h • z σ)) := by
    ext1 σ; rw [map_mul, mul_smul]
  rw [hsmul]
  have hprod :
      (∏ σ : K →+* ℝ,
        ((σ (Matrix.det (g * h).val) : ℂ) *
          (((σ ((g * h).val 1 0) : ℂ) * (z σ : ℂ) + (σ ((g * h).val 1 1) : ℂ))⁻¹) ^ 2)) =
      (∏ σ : K →+* ℝ,
        ((σ (Matrix.det h.val) : ℂ) *
          (((σ (h.val 1 0) : ℂ) * (z σ : ℂ) + (σ (h.val 1 1) : ℂ))⁻¹) ^ 2)) *
      (∏ σ : K →+* ℝ,
        ((σ (Matrix.det g.val) : ℂ) *
          (((σ (g.val 1 0) : ℂ) * ((Matrix.GeneralLinearGroup.map σ h • z σ : UpperHalfPlane) : ℂ)
            + (σ (g.val 1 1) : ℂ))⁻¹) ^ 2)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    let gℝ : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map σ g
    let hℝ : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map σ h
    have hcoc := UpperHalfPlane.denom_cocycle_σ gℝ hℝ (z σ)
    have hσh : UpperHalfPlane.σ hℝ = ContinuousAlgEquiv.refl ℝ ℂ := by
      rw [UpperHalfPlane.σ, ite_eq_left_iff]
      intro hnot
      exact absurd (map_gl_det_pos h hh σ) hnot
    rw [hσh, ContinuousAlgEquiv.refl_apply, ← map_mul] at hcoc
    have h10 : ((gℝ * hℝ).val 1 0) = σ ((g * h).val 1 0) := by
      have hmul : gℝ * hℝ = Matrix.GeneralLinearGroup.map σ (g * h) := (map_mul _ g h).symm
      rw [hmul, Matrix.GeneralLinearGroup.map_apply]
    have h11 : ((gℝ * hℝ).val 1 1) = σ ((g * h).val 1 1) := by
      have hmul : gℝ * hℝ = Matrix.GeneralLinearGroup.map σ (g * h) := (map_mul _ g h).symm
      rw [hmul, Matrix.GeneralLinearGroup.map_apply]
    have hdenom :
        ((σ ((g * h).val 1 0) : ℂ) * (z σ : ℂ) + (σ ((g * h).val 1 1) : ℂ)) =
          ((σ (g.val 1 0) : ℂ) * ((hℝ • z σ : UpperHalfPlane) : ℂ) + (σ (g.val 1 1) : ℂ)) *
          ((σ (h.val 1 0) : ℂ) * (z σ : ℂ) + (σ (h.val 1 1) : ℂ)) := by
      rw [← h10, ← h11]
      simpa [UpperHalfPlane.denom, gℝ, hℝ, Matrix.GeneralLinearGroup.map_apply] using hcoc
    have hdet : σ (Matrix.det (g * h).val) = σ (Matrix.det g.val) * σ (Matrix.det h.val) := by
      rw [Units.val_mul, Matrix.det_mul, map_mul]
    rw [hdenom, hdet, Complex.ofReal_mul, mul_inv, mul_pow]
    ring
  rw [hprod, mul_assoc]

/-- The zero function is fixed by `HilbertModular.hilbertWeightTwoSlash`. -/
theorem hilbertWeightTwoSlash_zero {K : Type u} [Field K] [NumberField K]
    (g : GL (Fin 2) K) (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val))
    (z : (K →+* ℝ) → UpperHalfPlane) :
    hilbertWeightTwoSlash g hg (0 : ((K →+* ℝ) → UpperHalfPlane) → ℂ) z = 0 := by
  simp [hilbertWeightTwoSlash_apply]

/-- Additivity of `HilbertModular.hilbertWeightTwoSlash` in the function argument. -/
theorem hilbertWeightTwoSlash_add {K : Type u} [Field K] [NumberField K]
    (g : GL (Fin 2) K) (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val))
    (f₁ f₂ : ((K →+* ℝ) → UpperHalfPlane) → ℂ) (z : (K →+* ℝ) → UpperHalfPlane) :
    hilbertWeightTwoSlash g hg (f₁ + f₂) z =
      hilbertWeightTwoSlash g hg f₁ z + hilbertWeightTwoSlash g hg f₂ z := by
  simp only [hilbertWeightTwoSlash_apply, Pi.add_apply, mul_add]

/-- Negation under `HilbertModular.hilbertWeightTwoSlash`. -/
theorem hilbertWeightTwoSlash_neg {K : Type u} [Field K] [NumberField K]
    (g : GL (Fin 2) K) (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val))
    (f : ((K →+* ℝ) → UpperHalfPlane) → ℂ) (z : (K →+* ℝ) → UpperHalfPlane) :
    hilbertWeightTwoSlash g hg (-f) z = -hilbertWeightTwoSlash g hg f z := by
  simp only [hilbertWeightTwoSlash_apply, Pi.neg_apply, mul_neg]

/-- Subtraction under `HilbertModular.hilbertWeightTwoSlash`. -/
theorem hilbertWeightTwoSlash_sub {K : Type u} [Field K] [NumberField K]
    (g : GL (Fin 2) K) (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val))
    (f₁ f₂ : ((K →+* ℝ) → UpperHalfPlane) → ℂ) (z : (K →+* ℝ) → UpperHalfPlane) :
    hilbertWeightTwoSlash g hg (f₁ - f₂) z =
      hilbertWeightTwoSlash g hg f₁ z - hilbertWeightTwoSlash g hg f₂ z := by
  simp only [hilbertWeightTwoSlash_apply, Pi.sub_apply, mul_sub]

/-- Scalar equivariance of `HilbertModular.hilbertWeightTwoSlash`. -/
theorem hilbertWeightTwoSlash_smul {K : Type u} [Field K] [NumberField K]
    (g : GL (Fin 2) K) (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val))
    (c : ℂ) (f : ((K →+* ℝ) → UpperHalfPlane) → ℂ) (z : (K →+* ℝ) → UpperHalfPlane) :
    hilbertWeightTwoSlash g hg (c • f) z = c • hilbertWeightTwoSlash g hg f z := by
  simp only [hilbertWeightTwoSlash_apply, Pi.smul_apply, smul_eq_mul]; ring

end UpperHalfAndSlash

section WeightTwoCuspForm

/-- A Hilbert cuspidal modular form of parallel weight two over a totally real number field `K`
of level `n ⊆ 𝓞 K`, given as a family of holomorphic functions on `ℍ ^ (K →+* ℝ)` indexed by
nonzero fractional ideal classes, invariant under the weight-two slash action of congruence matrices
with trivial central character, and vanishing at all cusps. -/
structure WeightTwoCuspForm (K : Type u) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (n : Ideal (𝓞 K)) : Type u where
  /-- The component function on `(K →+* ℝ) → UpperHalfPlane` at fractional ideal class `𝔞`. -/
  toFun : {𝔞 : FractionalIdeal (𝓞 K)⁰ K // 𝔞 ≠ 0} → ((K →+* ℝ) → UpperHalfPlane) → ℂ
  /-- Each component is holomorphic on the product upper half-plane. -/
  holomorphic' : ∀ 𝔞, DifferentiableOn ℂ
    (fun w : (K →+* ℝ) → ℂ ↦ toFun 𝔞 (fun σ ↦ UpperHalfPlane.ofComplex (w σ)))
    (upperHalfProd K)
  /-- Weight-two congruence slash invariance with trivial central character on finite ideles. -/
  slash_invariant' :
    ∀ (𝔞 𝔞' 𝔠 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) (g : GL (Fin 2) K)
      (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val)),
      g.val 0 0 ∈ (𝔠.val)⁻¹ →
      g.val 0 1 ∈ (𝔠.val * 𝔞'.val)⁻¹ →
      g.val 1 0 ∈ (n : FractionalIdeal (𝓞 K)⁰ K) * (𝔠.val)⁻¹ * 𝔞.val →
      g.val 1 1 ∈ (𝔠.val)⁻¹ * 𝔞.val * (𝔞'.val)⁻¹ →
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (Matrix.det g.val) =
        (𝔠.val)⁻¹ * (𝔠.val)⁻¹ * 𝔞.val * (𝔞'.val)⁻¹ →
      ∀ z, toFun 𝔞' z = hilbertWeightTwoSlash g hg (toFun 𝔞) z
  /-- Cuspidal vanishing at all cusps of every component. -/
  cuspidal' :
    ∀ (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) (g : GL (Fin 2) K)
      (hg : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det g.val)),
      ∀ ε : ℝ, 0 < ε →
        ∃ A : ℝ, ∀ z : (K →+* ℝ) → UpperHalfPlane,
          (∀ σ : K →+* ℝ, A ≤ (z σ).im) → ‖hilbertWeightTwoSlash g hg (toFun 𝔞) z‖ ≤ ε

section AlgebraInstances

variable {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)}

/-- Extensionality for `HilbertModular.WeightTwoCuspForm`: two cusp forms agree if and only if
their component functions agree everywhere. -/
@[ext]
theorem WeightTwoCuspForm.ext {f g : WeightTwoCuspForm K n}
    (h : ∀ 𝔞 z, f.toFun 𝔞 z = g.toFun 𝔞 z) : f = g := by
  cases f; cases g; congr 1; funext 𝔞 z; exact h 𝔞 z

instance : Zero (WeightTwoCuspForm K n) where
  zero :=
    { toFun := 0
      holomorphic' := fun _ ↦ differentiableOn_const 0
      slash_invariant' := fun _ _ _ g hg _ _ _ _ _ z ↦ by
        change 0 = hilbertWeightTwoSlash g hg 0 z; rw [hilbertWeightTwoSlash_zero]
      cuspidal' := fun _ g hg ε hε ↦ ⟨0, fun z _ ↦ by
        change ‖hilbertWeightTwoSlash g hg 0 z‖ ≤ ε
        rw [hilbertWeightTwoSlash_zero, norm_zero]; exact hε.le⟩ }

/-- Evaluation of the zero cusp form. -/
@[simp]
theorem WeightTwoCuspForm.zero_toFun (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0})
    (z : (K →+* ℝ) → UpperHalfPlane) :
    (0 : WeightTwoCuspForm K n).toFun 𝔞 z = 0 := rfl

instance : Inhabited (WeightTwoCuspForm K n) := ⟨0⟩

instance : Add (WeightTwoCuspForm K n) where
  add f g :=
    { toFun := f.toFun + g.toFun
      holomorphic' := fun 𝔞 ↦ (f.holomorphic' 𝔞).add (g.holomorphic' 𝔞)
      slash_invariant' := fun 𝔞 𝔞' 𝔠 g₀ hg h00 h01 h10 h11 hdet z ↦ by
        change f.toFun 𝔞' z + g.toFun 𝔞' z =
          hilbertWeightTwoSlash g₀ hg (f.toFun 𝔞 + g.toFun 𝔞) z
        rw [hilbertWeightTwoSlash_add,
          f.slash_invariant' 𝔞 𝔞' 𝔠 g₀ hg h00 h01 h10 h11 hdet z,
          g.slash_invariant' 𝔞 𝔞' 𝔠 g₀ hg h00 h01 h10 h11 hdet z]
      cuspidal' := fun 𝔞 g₀ hg ε hε ↦ by
        obtain ⟨A₁, hA₁⟩ := f.cuspidal' 𝔞 g₀ hg (ε / 2) (half_pos hε)
        obtain ⟨A₂, hA₂⟩ := g.cuspidal' 𝔞 g₀ hg (ε / 2) (half_pos hε)
        refine ⟨max A₁ A₂, fun z hz ↦ ?_⟩
        change ‖hilbertWeightTwoSlash g₀ hg (f.toFun 𝔞 + g.toFun 𝔞) z‖ ≤ ε
        rw [hilbertWeightTwoSlash_add]
        exact (norm_add_le _ _).trans (by
          linarith [hA₁ z fun σ ↦ (le_max_left A₁ A₂).trans (hz σ),
            hA₂ z fun σ ↦ (le_max_right A₁ A₂).trans (hz σ)]) }

/-- Evaluation of a sum of cusp forms. -/
@[simp]
theorem WeightTwoCuspForm.add_toFun (f g : WeightTwoCuspForm K n)
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) (z : (K →+* ℝ) → UpperHalfPlane) :
    (f + g).toFun 𝔞 z = f.toFun 𝔞 z + g.toFun 𝔞 z := rfl

instance : Neg (WeightTwoCuspForm K n) where
  neg f :=
    { toFun := -f.toFun
      holomorphic' := fun 𝔞 ↦ (f.holomorphic' 𝔞).neg
      slash_invariant' := fun 𝔞 𝔞' 𝔠 g hg h00 h01 h10 h11 hdet z ↦ by
        change -f.toFun 𝔞' z = hilbertWeightTwoSlash g hg (-f.toFun 𝔞) z
        rw [hilbertWeightTwoSlash_neg, f.slash_invariant' 𝔞 𝔞' 𝔠 g hg h00 h01 h10 h11 hdet z]
      cuspidal' := fun 𝔞 g hg ε hε ↦ by
        obtain ⟨A, hA⟩ := f.cuspidal' 𝔞 g hg ε hε
        refine ⟨A, fun z hz ↦ ?_⟩
        change ‖hilbertWeightTwoSlash g hg (-f.toFun 𝔞) z‖ ≤ ε
        rw [hilbertWeightTwoSlash_neg, norm_neg]; exact hA z hz }

/-- Evaluation of the negation of a cusp form. -/
@[simp]
theorem WeightTwoCuspForm.neg_toFun (f : WeightTwoCuspForm K n)
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) (z : (K →+* ℝ) → UpperHalfPlane) :
    (-f).toFun 𝔞 z = -f.toFun 𝔞 z := rfl

instance : Sub (WeightTwoCuspForm K n) where
  sub f g :=
    { toFun := f.toFun - g.toFun
      holomorphic' := fun 𝔞 ↦ (f.holomorphic' 𝔞).sub (g.holomorphic' 𝔞)
      slash_invariant' := fun 𝔞 𝔞' 𝔠 g₀ hg h00 h01 h10 h11 hdet z ↦ by
        change f.toFun 𝔞' z - g.toFun 𝔞' z =
          hilbertWeightTwoSlash g₀ hg (f.toFun 𝔞 - g.toFun 𝔞) z
        rw [hilbertWeightTwoSlash_sub,
          f.slash_invariant' 𝔞 𝔞' 𝔠 g₀ hg h00 h01 h10 h11 hdet z,
          g.slash_invariant' 𝔞 𝔞' 𝔠 g₀ hg h00 h01 h10 h11 hdet z]
      cuspidal' := fun 𝔞 g₀ hg ε hε ↦ by
        obtain ⟨A₁, hA₁⟩ := f.cuspidal' 𝔞 g₀ hg (ε / 2) (half_pos hε)
        obtain ⟨A₂, hA₂⟩ := g.cuspidal' 𝔞 g₀ hg (ε / 2) (half_pos hε)
        refine ⟨max A₁ A₂, fun z hz ↦ ?_⟩
        change ‖hilbertWeightTwoSlash g₀ hg (f.toFun 𝔞 - g.toFun 𝔞) z‖ ≤ ε
        rw [hilbertWeightTwoSlash_sub]
        exact (norm_sub_le _ _).trans (by
          linarith [hA₁ z fun σ ↦ (le_max_left A₁ A₂).trans (hz σ),
            hA₂ z fun σ ↦ (le_max_right A₁ A₂).trans (hz σ)]) }

/-- Evaluation of a difference of cusp forms. -/
@[simp]
theorem WeightTwoCuspForm.sub_toFun (f g : WeightTwoCuspForm K n)
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) (z : (K →+* ℝ) → UpperHalfPlane) :
    (f - g).toFun 𝔞 z = f.toFun 𝔞 z - g.toFun 𝔞 z := rfl

instance : SMul ℂ (WeightTwoCuspForm K n) where
  smul c f :=
    { toFun := c • f.toFun
      holomorphic' := fun 𝔞 ↦ (f.holomorphic' 𝔞).const_smul c
      slash_invariant' := fun 𝔞 𝔞' 𝔠 g hg h00 h01 h10 h11 hdet z ↦ by
        change c • f.toFun 𝔞' z = hilbertWeightTwoSlash g hg (c • f.toFun 𝔞) z
        rw [hilbertWeightTwoSlash_smul, f.slash_invariant' 𝔞 𝔞' 𝔠 g hg h00 h01 h10 h11 hdet z]
      cuspidal' := fun 𝔞 g hg ε hε ↦ by
        by_cases hc : c = 0
        · refine ⟨0, fun z _ ↦ ?_⟩
          change ‖hilbertWeightTwoSlash g hg (c • f.toFun 𝔞) z‖ ≤ ε
          rw [hc, hilbertWeightTwoSlash_smul, zero_smul, norm_zero]; exact hε.le
        · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          obtain ⟨A, hA⟩ := f.cuspidal' 𝔞 g hg (ε / ‖c‖) (div_pos hε hcpos)
          refine ⟨A, fun z hz ↦ ?_⟩
          change ‖hilbertWeightTwoSlash g hg (c • f.toFun 𝔞) z‖ ≤ ε
          rw [hilbertWeightTwoSlash_smul, norm_smul]
          calc
            ‖c‖ * ‖hilbertWeightTwoSlash g hg (f.toFun 𝔞) z‖ ≤ ‖c‖ * (ε / ‖c‖) :=
              mul_le_mul_of_nonneg_left (hA z hz) hcpos.le
            _ = ε := mul_div_cancel₀ ε hcpos.ne' }

/-- Evaluation of a scalar multiple of a cusp form. -/
@[simp]
theorem WeightTwoCuspForm.smul_toFun (c : ℂ) (f : WeightTwoCuspForm K n)
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) (z : (K →+* ℝ) → UpperHalfPlane) :
    (c • f).toFun 𝔞 z = c * f.toFun 𝔞 z := rfl

noncomputable instance : AddCommGroup (WeightTwoCuspForm K n) where
  add_assoc _ _ _ := WeightTwoCuspForm.ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := WeightTwoCuspForm.ext fun _ _ ↦ zero_add _
  add_zero _ := WeightTwoCuspForm.ext fun _ _ ↦ add_zero _
  nsmul := nsmulRec
  neg_add_cancel _ := WeightTwoCuspForm.ext fun _ _ ↦ neg_add_cancel _
  add_comm _ _ := WeightTwoCuspForm.ext fun _ _ ↦ add_comm _ _
  zsmul := zsmulRec

noncomputable instance : Module ℂ (WeightTwoCuspForm K n) where
  one_smul _ := WeightTwoCuspForm.ext fun _ _ ↦ one_mul _
  mul_smul _ _ _ := WeightTwoCuspForm.ext fun _ _ ↦ mul_assoc _ _ _
  smul_zero _ := WeightTwoCuspForm.ext fun _ _ ↦ mul_zero _
  smul_add _ _ _ := WeightTwoCuspForm.ext fun _ _ ↦ mul_add _ _ _
  add_smul _ _ _ := WeightTwoCuspForm.ext fun _ _ ↦ add_mul _ _ _
  zero_smul _ := WeightTwoCuspForm.ext fun _ _ ↦ zero_mul _

/-- Every component of a `HilbertModular.WeightTwoCuspForm` is continuous on
`(K →+* ℝ) → UpperHalfPlane`. -/
theorem WeightTwoCuspForm.continuous (f : WeightTwoCuspForm K n)
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) :
    Continuous (f.toFun 𝔞) := by
  have hcont := (f.holomorphic' 𝔞).continuousOn
  have hcoe : Continuous (fun z : (K →+* ℝ) → UpperHalfPlane ↦ fun σ : K →+* ℝ ↦ (z σ : ℂ)) :=
    continuous_pi fun σ ↦ UpperHalfPlane.continuous_coe.comp (continuous_apply σ)
  have hmem : ∀ z : (K →+* ℝ) → UpperHalfPlane,
      (fun σ : K →+* ℝ ↦ (z σ : ℂ)) ∈ upperHalfProd K := fun z σ ↦ (z σ).im_pos
  refine (hcont.comp_continuous hcoe hmem).congr fun z ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1; ext1 σ; exact UpperHalfPlane.ofComplex_apply (z σ)

end AlgebraInstances

end WeightTwoCuspForm

section FourierCoeff

private lemma fourierUpperHalfPoint_im_pos {K : Type u} [Field K] [NumberField K]
    (x : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ) (σ : K →+* ℝ) :
    0 < ((∑ j, (x j : ℂ) *
      ((σ ((NumberField.RingOfIntegers.basis K j : 𝓞 K) : K) : ℝ) : ℂ)) + Complex.I).im := by
  have him : (∑ j : Module.Free.ChooseBasisIndex ℤ (𝓞 K),
      (x j : ℂ) * ((σ ((NumberField.RingOfIntegers.basis K j : 𝓞 K) : K) : ℝ) : ℂ)).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_im]
  rw [Complex.add_im, him, Complex.I_im, zero_add]
  exact zero_lt_one

private noncomputable def fourierUpperHalfPoint {K : Type u} [Field K] [NumberField K]
    (x : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ) : (K →+* ℝ) → UpperHalfPlane :=
  fun σ ↦ UpperHalfPlane.mk
    ((∑ j, (x j : ℂ) * ((σ ((NumberField.RingOfIntegers.basis K j : 𝓞 K) : K) : ℝ) : ℂ)) +
      Complex.I)
    (fourierUpperHalfPoint_im_pos x σ)

private lemma continuous_fourierUpperHalfPoint {K : Type u} [Field K] [NumberField K] :
    Continuous (fourierUpperHalfPoint (K := K)) := by
  refine continuous_pi fun σ ↦ Continuous.upperHalfPlaneMk ?_ _
  refine Continuous.add (continuous_finsetSum Finset.univ fun j _ ↦ ?_) continuous_const
  exact (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const

private noncomputable def fourierCoeffOneIntegrand {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (f : WeightTwoCuspForm K n)
    (x : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I *
      ∑ j, (x j : ℂ) * (Algebra.trace ℤ (𝓞 K) (NumberField.RingOfIntegers.basis K j) : ℂ)) *
    f.toFun ⟨(differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K),
      FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))⟩
      (fourierUpperHalfPoint x)

private lemma continuous_fourierCoeffOneIntegrand {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (f : WeightTwoCuspForm K n) :
    Continuous (fourierCoeffOneIntegrand f) := by
  refine Continuous.mul ?_ ((f.continuous ⟨(differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K),
      FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))⟩).comp
    continuous_fourierUpperHalfPoint)
  refine Complex.continuous_exp.comp (Continuous.mul continuous_const ?_)
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact (Complex.continuous_ofReal.comp (continuous_apply j)).mul continuous_const

private lemma integrableOn_fourierCoeffOneIntegrand {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (f : WeightTwoCuspForm K n) :
    MeasureTheory.IntegrableOn (fourierCoeffOneIntegrand f)
      (Set.pi Set.univ fun _ : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ↦ Set.Icc (0 : ℝ) 1) :=
  (continuous_fourierCoeffOneIntegrand f).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The normalized first Fourier coefficient $c((1), f)$ of a parallel weight-two Hilbert cusp
form, extracted by evaluating `f.toFun` at the different-ideal component $\mathfrak{d}_K$ (whose
trace-dual Fourier lattice is $\mathcal{O}_K$), integrating over a fundamental domain
$[0, 1]^{[K:\mathbb{Q}]}$ for $\mathcal{O}_K$ with respect to an integral basis, and scaling by
$N(\mathfrak{d}_K)^{-1} = |\mathrm{disc}(K)|^{-1}$ (Shimura 1978, *Duke Math. J.* 45,
Prop. 2.2). -/
noncomputable def fourierCoeffOne {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} :
    WeightTwoCuspForm K n →ₗ[ℂ] ℂ where
  toFun f :=
    ((NumberField.discr K).natAbs : ℂ)⁻¹ *
      (Real.exp (2 * Real.pi * (Module.finrank ℚ K : ℝ)) : ℂ) *
      ∫ x in Set.pi Set.univ fun _ : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ↦ Set.Icc (0 : ℝ) 1,
        fourierCoeffOneIntegrand f x
  map_add' f g := by
    have hadd : ∀ x, fourierCoeffOneIntegrand (f + g) x =
        fourierCoeffOneIntegrand f x + fourierCoeffOneIntegrand g x := fun x ↦ by
      simp [fourierCoeffOneIntegrand, mul_add]
    simp_rw [hadd]
    rw [MeasureTheory.integral_add
      (integrableOn_fourierCoeffOneIntegrand f) (integrableOn_fourierCoeffOneIntegrand g),
      mul_add]
  map_smul' c f := by
    have hsmul : ∀ x, fourierCoeffOneIntegrand (c • f) x =
        c • fourierCoeffOneIntegrand f x := fun x ↦ by
      simp only [fourierCoeffOneIntegrand, WeightTwoCuspForm.smul_toFun, smul_eq_mul]; ring
    simp_rw [hsmul]
    rw [MeasureTheory.integral_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]; ring

/-- Definitional formula for `HilbertModular.fourierCoeffOne`. -/
theorem fourierCoeffOne_def {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} :
    (fourierCoeffOne (K := K) (n := n) : WeightTwoCuspForm K n → ℂ) = fun f ↦
      ((NumberField.discr K).natAbs : ℂ)⁻¹ *
        (Real.exp (2 * Real.pi * (Module.finrank ℚ K : ℝ)) : ℂ) *
        ∫ x in Set.pi Set.univ fun _ : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ↦ Set.Icc (0 : ℝ) 1,
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ j, (x j : ℂ) *
              (Algebra.trace ℤ (𝓞 K) (NumberField.RingOfIntegers.basis K j) : ℂ)) *
            f.toFun ⟨(differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K),
              FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))⟩
              (fun σ ↦ UpperHalfPlane.ofComplex
                ((∑ j, (x j : ℂ) *
                  ((σ ((NumberField.RingOfIntegers.basis K j : 𝓞 K) : K) : ℝ) : ℂ)) +
                  Complex.I)) := by
  ext f
  change ((NumberField.discr K).natAbs : ℂ)⁻¹ *
      (Real.exp (2 * Real.pi * (Module.finrank ℚ K : ℝ)) : ℂ) *
      ∫ x in Set.pi Set.univ fun _ : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ↦ Set.Icc (0 : ℝ) 1,
        fourierCoeffOneIntegrand f x = _
  dsimp only [fourierCoeffOneIntegrand, fourierUpperHalfPoint]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  congr 2
  ext1 σ
  exact (UpperHalfPlane.ofComplex_apply_of_im_pos (fourierUpperHalfPoint_im_pos x σ)).symm

/-- Evaluation formula for `HilbertModular.fourierCoeffOne`. -/
theorem fourierCoeffOne_apply {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)} (f : WeightTwoCuspForm K n) :
    fourierCoeffOne f =
      ((NumberField.discr K).natAbs : ℂ)⁻¹ *
        (Real.exp (2 * Real.pi * (Module.finrank ℚ K : ℝ)) : ℂ) *
        ∫ x in Set.pi Set.univ fun _ : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ↦ Set.Icc (0 : ℝ) 1,
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ j, (x j : ℂ) *
              (Algebra.trace ℤ (𝓞 K) (NumberField.RingOfIntegers.basis K j) : ℂ)) *
            f.toFun ⟨(differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K),
              FractionalIdeal.coeIdeal_ne_zero.mpr (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))⟩
              (fun σ ↦ UpperHalfPlane.ofComplex
                ((∑ j, (x j : ℂ) *
                  ((σ ((NumberField.RingOfIntegers.basis K j : 𝓞 K) : K) : ℝ) : ℂ)) +
                  Complex.I)) := by
  exact congrFun (fourierCoeffOne_def (K := K) (n := n)) f

/-- The zero cusp form has first Fourier coefficient zero. -/
theorem fourierCoeffOne_zero {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (n : Ideal (𝓞 K)) :
    fourierCoeffOne (0 : WeightTwoCuspForm K n) = 0 :=
  map_zero _

end FourierCoeff

section HeckeOperators

private lemma mul_mem_frac_of_mem_one {K : Type u} [Field K] {I : FractionalIdeal (𝓞 K)⁰ K}
    {a x : K} (ha : a ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)) (hx : x ∈ I) : a * x ∈ I := by
  rcases (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp ha with ⟨a₀, rfl⟩
  exact I.coeToSubmodule.smul_mem a₀ hx

private lemma mul_mem_frac_of_mem_one_right {K : Type u} [Field K] {I : FractionalIdeal (𝓞 K)⁰ K}
    {x a : K} (hx : x ∈ I) (ha : a ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)) : x * a ∈ I := by
  rw [mul_comm]; exact mul_mem_frac_of_mem_one ha hx

private lemma coeIdeal_mul_inv_le_self {K : Type u} [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) {J : FractionalIdeal (𝓞 K)⁰ K} (hJ : J ≠ 0) :
    (I : FractionalIdeal (𝓞 K)⁰ K) * J * J⁻¹ ≤ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [mul_assoc, mul_inv_cancel₀ hJ, mul_one]; exact FractionalIdeal.coeIdeal_le_one

private lemma inv_det_mem_one {K : Type u} [Field K] [NumberField K] {g : GL (Fin 2) K}
    (hdet : FractionalIdeal.spanSingleton (𝓞 K)⁰ (Matrix.det g.val) = 1) :
    (Matrix.det g.val)⁻¹ ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
  have hsp : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((Matrix.det g.val)⁻¹) = 1 := by
    rw [map_inv₀, hdet, inv_one]
  rw [← hsp]; exact FractionalIdeal.mem_spanSingleton_self (𝓞 K)⁰ _

private lemma gl_inv_entries {K : Type u} [Field K] (g : GL (Fin 2) K) :
    let d := (Matrix.det g.val)⁻¹
    (g⁻¹).val 0 0 = d * g.val 1 1 ∧ (g⁻¹).val 0 1 = d * (-g.val 0 1) ∧
    (g⁻¹).val 1 0 = d * (-g.val 1 0) ∧ (g⁻¹).val 1 1 = d * g.val 0 0 := by
  have hinv : (g⁻¹).val = (g.val)⁻¹ := Matrix.GeneralLinearGroup.coe_inv g
  rw [hinv, Matrix.inv_def, Matrix.adjugate_fin_two]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

/-- A representative matrix in `GL_2(K)` for the Hecke operator `T_q` at height-one prime `q`
acting on level `n` and fractional ideal class `𝔞`. -/
@[ext]
structure HeckeMatrix (K : Type u) [Field K] [NumberField K] (n : Ideal (𝓞 K))
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0})
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Type u where
  /-- The underlying `GL_2(K)` matrix. -/
  toGL : GL (Fin 2) K
  /-- Total positivity of the determinant at all real embeddings. -/
  det_pos : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det toGL.val)
  /-- Integral top-left entry. -/
  entry00_mem : toGL.val 0 0 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)
  /-- Top-right entry in `(q * 𝔞)⁻¹`. -/
  entry01_mem : toGL.val 0 1 ∈ ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹
  /-- Bottom-left entry in `n * 𝔞`. -/
  entry10_mem : toGL.val 1 0 ∈ (n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val
  /-- Bottom-right entry in `q⁻¹`. -/
  entry11_mem : toGL.val 1 1 ∈ (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹
  /-- Unit determinant ideal. -/
  spanSingleton_det_eq : FractionalIdeal.spanSingleton (𝓞 K)⁰ (Matrix.det toGL.val) = 1

private def IsCongruenceGamma0 {K : Type u} [Field K] [NumberField K] (n : Ideal (𝓞 K))
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) (h : GL (Fin 2) K) : Prop :=
  h.val 0 0 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) ∧ h.val 0 1 ∈ (𝔞.val)⁻¹ ∧
  h.val 1 0 ∈ (n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val ∧
  h.val 1 1 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) ∧
  FractionalIdeal.spanSingleton (𝓞 K)⁰ (Matrix.det h.val) = 1

private lemma isCongruenceGamma0_one {K : Type u} [Field K] [NumberField K] (n : Ideal (𝓞 K))
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) : IsCongruenceGamma0 n 𝔞 1 :=
  ⟨FractionalIdeal.one_mem_one _, FractionalIdeal.zero_mem _, FractionalIdeal.zero_mem _,
    FractionalIdeal.one_mem_one _, by simp⟩

private lemma isCongruenceGamma0_mul {K : Type u} [Field K] [NumberField K] {n : Ideal (𝓞 K)}
    {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}} {g h : GL (Fin 2) K}
    (hg : IsCongruenceGamma0 n 𝔞 g) (hh : IsCongruenceGamma0 n 𝔞 h) :
    IsCongruenceGamma0 n 𝔞 (g * h) := by
  rcases hg with ⟨g00, g01, g10, g11, gdet⟩; rcases hh with ⟨h00, h01, h10, h11, hdet⟩
  have hna := coeIdeal_mul_inv_le_self n 𝔞.property
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule.add_mem
      (mul_mem_frac_of_mem_one g00 h00)
      (mul_comm (g.val 0 1) (h.val 1 0) ▸ hna (FractionalIdeal.mul_mem_mul h10 g01))
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (𝔞.val)⁻¹.coeToSubmodule.add_mem
      (mul_mem_frac_of_mem_one g00 h01) (mul_mem_frac_of_mem_one_right g01 h11)
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val).coeToSubmodule.add_mem
      (mul_mem_frac_of_mem_one_right g10 h00) (mul_mem_frac_of_mem_one g11 h10)
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule.add_mem
      (hna (FractionalIdeal.mul_mem_mul g10 h01)) (mul_mem_frac_of_mem_one g11 h11)
  · rw [Units.val_mul, Matrix.det_mul, map_mul, gdet, hdet, mul_one]

private lemma isCongruenceGamma0_inv {K : Type u} [Field K] [NumberField K] {n : Ideal (𝓞 K)}
    {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}} {g : GL (Fin 2) K}
    (hg : IsCongruenceGamma0 n 𝔞 g) : IsCongruenceGamma0 n 𝔞 g⁻¹ := by
  rcases hg with ⟨g00, g01, g10, g11, gdet⟩
  have hd := inv_det_mem_one gdet
  obtain ⟨e00, e01, e10, e11⟩ := gl_inv_entries g
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e00]; exact mul_mem_frac_of_mem_one hd g11
  · rw [e01]; exact mul_mem_frac_of_mem_one hd ((𝔞.val)⁻¹.coeToSubmodule.neg_mem g01)
  · rw [e10]; exact mul_mem_frac_of_mem_one hd
      (((n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val).coeToSubmodule.neg_mem g10)
  · rw [e11]; exact mul_mem_frac_of_mem_one hd g00
  · rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      map_inv₀, gdet, inv_one]

private def heckeSetoid (K : Type u) [Field K] [NumberField K] (n : Ideal (𝓞 K))
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0})
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Setoid (HeckeMatrix K n 𝔞 q) where
  r g₁ g₂ := IsCongruenceGamma0 n 𝔞 (g₁.toGL * g₂.toGL⁻¹)
  iseqv :=
    { refl := fun g ↦ by rw [mul_inv_cancel]; exact isCongruenceGamma0_one n 𝔞
      symm := fun {g₁ g₂} h ↦ by
        have hinv : g₂.toGL * g₁.toGL⁻¹ = (g₁.toGL * g₂.toGL⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
        rw [hinv]; exact isCongruenceGamma0_inv h
      trans := fun {g₁ g₂ g₃} h₁₂ h₂₃ ↦ by
        have hmul : g₁.toGL * g₃.toGL⁻¹ = (g₁.toGL * g₂.toGL⁻¹) * (g₂.toGL * g₃.toGL⁻¹) := by
          simp [mul_assoc]
        rw [hmul]; exact isCongruenceGamma0_mul h₁₂ h₂₃ }

/-- Left cosets of `Γ_0(n, 𝔞)` in the Hecke matrix set for `T_q`. -/
def HeckeCoset (K : Type u) [Field K] [NumberField K] (n : Ideal (𝓞 K))
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0})
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Type u :=
  Quotient (heckeSetoid K n 𝔞 q)

/-- Coset constructor for `HilbertModular.HeckeCoset`. -/
def HeckeCoset.mk {K : Type u} [Field K] [NumberField K] {n : Ideal (𝓞 K)}
    {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}}
    {q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (g : HeckeMatrix K n 𝔞 q) :
    HeckeCoset K n 𝔞 q :=
  Quotient.mk (heckeSetoid K n 𝔞 q) g

/-- Chosen representative matrix of a Hecke coset. -/
noncomputable def HeckeCoset.rep {K : Type u} [Field K] [NumberField K] {n : Ideal (𝓞 K)}
    {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}}
    {q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (c : HeckeCoset K n 𝔞 q) :
    HeckeMatrix K n 𝔞 q :=
  Quotient.out (c : Quotient (heckeSetoid K n 𝔞 q))

/-- Quotient round-trip for `HilbertModular.HeckeCoset.rep`. -/
@[simp]
theorem HeckeCoset.mk_rep {K : Type u} [Field K] [NumberField K] {n : Ideal (𝓞 K)}
    {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}}
    {q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (c : HeckeCoset K n 𝔞 q) :
    HeckeCoset.mk c.rep = c := by
  rw [HeckeCoset.mk, HeckeCoset.rep]
  exact Quotient.out_eq (c : Quotient (heckeSetoid K n 𝔞 q))

/-- Two Hecke matrices represent the same coset in `HilbertModular.HeckeCoset` if and only if
`g₁.toGL * g₂.toGL⁻¹` lies in `Γ₀(n, 𝔞)`. -/
theorem HeckeCoset.mk_eq_mk_iff {K : Type u} [Field K] [NumberField K] {n : Ideal (𝓞 K)}
    {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}}
    {q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (g₁ g₂ : HeckeMatrix K n 𝔞 q) :
    HeckeCoset.mk g₁ = HeckeCoset.mk g₂ ↔
      (g₁.toGL * g₂.toGL⁻¹).val 0 0 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) ∧
      (g₁.toGL * g₂.toGL⁻¹).val 0 1 ∈ (𝔞.val)⁻¹ ∧
      (g₁.toGL * g₂.toGL⁻¹).val 1 0 ∈ (n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val ∧
      (g₁.toGL * g₂.toGL⁻¹).val 1 1 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) ∧
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (Matrix.det (g₁.toGL * g₂.toGL⁻¹).val) = 1 :=
  Quotient.eq (r := heckeSetoid K n 𝔞 q)

private lemma hilbertWeightTwoSlash_eq_of_heckeRel {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)}
    {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}}
    {q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {g₁ g₂ : HeckeMatrix K n 𝔞 q}
    (hrel : heckeSetoid K n 𝔞 q g₁ g₂) (f : WeightTwoCuspForm K n)
    (z : (K →+* ℝ) → UpperHalfPlane) :
    hilbertWeightTwoSlash g₁.toGL g₁.det_pos (f.toFun 𝔞) z =
      hilbertWeightTwoSlash g₂.toGL g₂.det_pos (f.toFun 𝔞) z := by
  let γ : GL (Fin 2) K := g₁.toGL * g₂.toGL⁻¹
  have hγpos : ∀ σ : K →+* ℝ, 0 < σ (Matrix.det γ.val) := fun σ ↦ by
    have hd : Matrix.det γ.val = Matrix.det g₁.toGL.val * (Matrix.det g₂.toGL.val)⁻¹ := by simp [γ]
    rw [hd, map_mul, map_inv₀]; exact mul_pos (g₁.det_pos σ) (inv_pos.mpr (g₂.det_pos σ))
  have hγ : IsCongruenceGamma0 n 𝔞 γ := hrel
  rcases hγ with ⟨h00, h01, h10, h11, hdet⟩
  have h00' : γ.val 0 0 ∈ (⟨1, one_ne_zero⟩ : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}).val⁻¹ := by
    rw [inv_one]; exact h00
  have h01' : γ.val 0 1 ∈ ((⟨1, one_ne_zero⟩ : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}).val *
      𝔞.val)⁻¹ := by
    rw [one_mul]; exact h01
  have h10' : γ.val 1 0 ∈ (n : FractionalIdeal (𝓞 K)⁰ K) *
      (⟨1, one_ne_zero⟩ : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}).val⁻¹ * 𝔞.val := by
    rw [inv_one, mul_one]; exact h10
  have h11' : γ.val 1 1 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * 𝔞.val * (𝔞.val)⁻¹ := by
    rw [inv_one, one_mul, mul_inv_cancel₀ 𝔞.property]; exact h11
  have hdet' : FractionalIdeal.spanSingleton (𝓞 K)⁰ (Matrix.det γ.val) =
      (1 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * (1 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * 𝔞.val * (𝔞.val)⁻¹ := by
    rw [inv_one, one_mul, one_mul, mul_inv_cancel₀ 𝔞.property]; exact hdet
  have hinv : f.toFun 𝔞 = hilbertWeightTwoSlash γ hγpos (f.toFun 𝔞) := by
    ext1 w
    exact f.slash_invariant' 𝔞 𝔞 ⟨1, one_ne_zero⟩ γ hγpos h00' h01' h10' h11' hdet' w
  have hg1 : g₁.toGL = γ * g₂.toGL := by simp [γ]
  have hslash_eq :
      hilbertWeightTwoSlash g₁.toGL g₁.det_pos (f.toFun 𝔞) z =
        hilbertWeightTwoSlash (γ * g₂.toGL)
          (fun σ ↦ by simpa [hg1] using g₁.det_pos σ) (f.toFun 𝔞) z := by
    congr 1
  rw [hslash_eq, hilbertWeightTwoSlash_mul γ g₂.toGL hγpos g₂.det_pos, ← hinv]

/-- Independence of representative for the weight-two slash action on
`HilbertModular.HeckeCoset`. -/
theorem HeckeCoset.slash_rep_eq {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)}
    {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}}
    {q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (g : HeckeMatrix K n 𝔞 q)
    (f : WeightTwoCuspForm K n) (z : (K →+* ℝ) → UpperHalfPlane) :
    hilbertWeightTwoSlash (HeckeCoset.mk g).rep.toGL (HeckeCoset.mk g).rep.det_pos
        (f.toFun 𝔞) z =
      hilbertWeightTwoSlash g.toGL g.det_pos (f.toFun 𝔞) z := by
  have hrel : (heckeSetoid K n 𝔞 q) (HeckeCoset.mk g).rep g :=
    Quotient.exact
      (show Quotient.mk (heckeSetoid K n 𝔞 q) (HeckeCoset.mk g).rep =
        Quotient.mk (heckeSetoid K n 𝔞 q) g from HeckeCoset.mk_rep (HeckeCoset.mk g))
  exact hilbertWeightTwoSlash_eq_of_heckeRel hrel f z

private def fracPairSubmodule {K : Type u} [Field K]
    (I J : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) (K × K) where
  carrier := {v : K × K | v.1 ∈ I ∧ v.2 ∈ J}
  add_mem' {_ _} hu hv := ⟨I.coeToSubmodule.add_mem hu.1 hv.1, J.coeToSubmodule.add_mem hu.2 hv.2⟩
  zero_mem' := ⟨FractionalIdeal.zero_mem _, FractionalIdeal.zero_mem _⟩
  smul_mem' r {_} hv := ⟨I.coeToSubmodule.smul_mem r hv.1, J.coeToSubmodule.smul_mem r hv.2⟩

private lemma absNorm_smul_mem_heckeAmbBot {K : Type u} [Field K] [NumberField K]
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0})
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {x : K × K}
    (hx : x ∈ fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K)
      ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹) :
    (Ideal.absNorm q.asIdeal : ℤ) • x ∈
      fracPairSubmodule (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹ := by
  have hnorm_mem : ((Ideal.absNorm q.asIdeal : ℤ) : K) ∈
      (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
    have hcoe : ((Ideal.absNorm q.asIdeal : ℕ) : K) ∈
        (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) :=
      (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨_, Ideal.absNorm_mem q.asIdeal, by norm_cast⟩
    simpa using hcoe
  have hqmul : (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
      ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹ = (𝔞.val)⁻¹ := by
    rw [mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot), one_mul]
  refine ⟨?_, ?_⟩
  · rw [Prod.smul_fst, zsmul_eq_mul]
    exact mul_mem_frac_of_mem_one_right hnorm_mem hx.1
  · rw [Prod.smul_snd, zsmul_eq_mul, ← hqmul]
    exact FractionalIdeal.mul_mem_mul hnorm_mem hx.2

private lemma finite_heckeAmbTop_quot {K : Type u} [Field K] [NumberField K]
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0})
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite (fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K)
        ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹ ⧸
      (fracPairSubmodule (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹).comap
        (fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K)
          ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹).subtype) := by
  let ambTop := fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K)
    ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹
  let ambBot := fracPairSubmodule (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹
  let Q := ambTop ⧸ ambBot.comap ambTop.subtype
  let c : ℕ := Ideal.absNorm q.asIdeal
  have hc_ne : c ≠ 0 := (Ideal.absNorm_eq_zero_iff.not).mpr q.ne_bot
  have : NeZero c := ⟨hc_ne⟩
  let e : ambTop ≃ₗ[ℤ]
      ((1 : FractionalIdeal (𝓞 K)⁰ K) ×
        (((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹ : FractionalIdeal (𝓞 K)⁰ K)) :=
    { toFun := fun v ↦ (⟨v.val.1, v.property.1⟩, ⟨v.val.2, v.property.2⟩)
      invFun := fun p ↦ ⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin : Module.Finite ℤ ambTop := Module.Finite.equiv e.symm
  obtain ⟨S, hS⟩ := hfin.fg_top
  let φ : (S → ZMod c) → Q := fun a ↦ ∑ s : S, ((a s).val : ℤ) • Submodule.Quotient.mk s.val
  refine Finite.of_surjective φ fun y ↦ ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hm_span : m ∈ Submodule.span ℤ (S : Set ambTop) := by rw [hS]; trivial
  obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp hm_span
  refine ⟨fun s ↦ (g s.val : ZMod c), ?_⟩
  have hc_kill : ∀ u : ambTop, (c : ℤ) • (Submodule.Quotient.mk u : Q) = 0 := fun u ↦ by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact absNorm_smul_mem_heckeAmbBot 𝔞 q u.property
  have hterm : ∀ s : S, (((g s.val : ZMod c).val : ℤ) • (Submodule.Quotient.mk s.val : Q)) =
      (g s.val) • (Submodule.Quotient.mk s.val : Q) := fun s ↦ by
    have hmod : (((g s.val : ZMod c).val : ℤ)) ≡ g s.val [ZMOD c] := by
      rw [ZMod.val_intCast]; exact Int.mod_modEq (g s.val) c
    obtain ⟨k, hk⟩ := hmod.symm.dvd
    have heq : (((g s.val : ZMod c).val : ℤ)) = g s.val + (c : ℤ) * k := by linarith
    rw [heq, add_zsmul, mul_zsmul, zsmul_comm, hc_kill s.val, zsmul_zero, add_zero]
  simp only [φ]
  calc
    ∑ s : S, (((g s.val : ZMod c).val : ℤ) • (Submodule.Quotient.mk s.val : Q))
        = ∑ s : S, (g s.val) • (Submodule.Quotient.mk s.val : Q) :=
      Finset.sum_congr rfl fun s _ ↦ hterm s
    _ = ∑ s ∈ S, (g s) • (Submodule.Quotient.mk s : Q) :=
      Finset.sum_coe_sort S fun s ↦ g s • (Submodule.Quotient.mk s : Q)
    _ = ∑ s ∈ S, (ambBot.comap ambTop.subtype).mkQ (g s • s) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_zsmul]; rfl
    _ = (ambBot.comap ambTop.subtype).mkQ (∑ s ∈ S, g s • s) := by rw [← map_sum]
    _ = Submodule.Quotient.mk m := by rw [hg]; rfl

private lemma rowMul_cancel {K : Type u} [Field K] {A B : Matrix (Fin 2) (Fin 2) K}
    (h : A * B = 1) (v : K × K) :
    ((v.1 * A 0 0 + v.2 * A 1 0) * B 0 0 + (v.1 * A 0 1 + v.2 * A 1 1) * B 1 0,
     (v.1 * A 0 0 + v.2 * A 1 0) * B 0 1 + (v.1 * A 0 1 + v.2 * A 1 1) * B 1 1) = v := by
  have h' (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M i j) h
  have h00 := h' 0 0; have h01 := h' 0 1; have h10 := h' 1 0; have h11 := h' 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h00 h01 h10 h11
  ext
  · linear_combination v.1 * h00 + v.2 * h10
  · linear_combination v.1 * h01 + v.2 * h11

private noncomputable def rowMulLinearMap {K : Type u} [Field K] (g : GL (Fin 2) K) :
    (K × K) ≃ₗ[𝓞 K] (K × K) where
  toFun v := (v.1 * g.val 0 0 + v.2 * g.val 1 0, v.1 * g.val 0 1 + v.2 * g.val 1 1)
  invFun w := (w.1 * (g⁻¹).val 0 0 + w.2 * (g⁻¹).val 1 0, w.1 * (g⁻¹).val 0 1 + w.2 * (g⁻¹).val 1 1)
  map_add' u v := by ext <;> (simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' r v := by
    ext <;> (simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Algebra.smul_def]; ring)
  left_inv v := rowMul_cancel (by simp) v
  right_inv w := rowMul_cancel (by simp) w

private lemma rowMulLinearMap_comp {K : Type u} [Field K] (g₁ g₂ : GL (Fin 2) K) (v : K × K) :
    rowMulLinearMap (g₁ * g₂) v = rowMulLinearMap g₂ (rowMulLinearMap g₁ v) := by
  ext <;>
    simp only [rowMulLinearMap, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private noncomputable def heckeLattice {K : Type u} [Field K] [NumberField K]
    {n : Ideal (𝓞 K)} {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}}
    {q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (g : HeckeMatrix K n 𝔞 q) :
    Submodule (𝓞 K) (K × K) :=
  (fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹).map
    (rowMulLinearMap g.toGL).toLinearMap

private lemma heckeLattice_bounds {K : Type u} [Field K] [NumberField K]
    {n : Ideal (𝓞 K)} {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}}
    {q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (g : HeckeMatrix K n 𝔞 q) :
    fracPairSubmodule (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹ ≤ heckeLattice g ∧
      heckeLattice g ≤ fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K)
        ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹ := by
  have hna := coeIdeal_mul_inv_le_self n 𝔞.property
  have hqinv : (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹ * (𝔞.val)⁻¹ =
      ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹ := by rw [mul_inv]
  constructor
  · intro w hw
    refine Submodule.mem_map.mpr ⟨(rowMulLinearMap g.toGL).symm w, ?_,
      (rowMulLinearMap g.toGL).apply_symm_apply w⟩
    obtain ⟨e00, e01, e10, e11⟩ := gl_inv_entries g.toGL
    have hd := inv_det_mem_one g.spanSingleton_det_eq
    have hi00 : (g.toGL⁻¹).val 0 0 ∈ (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
      rw [e00]; exact mul_mem_frac_of_mem_one hd g.entry11_mem
    have hi01 : (g.toGL⁻¹).val 0 1 ∈ ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹ := by
      rw [e01]; exact mul_mem_frac_of_mem_one hd
        (((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹.coeToSubmodule.neg_mem g.entry01_mem)
    have hi10 : (g.toGL⁻¹).val 1 0 ∈ (n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val := by
      rw [e10]; exact mul_mem_frac_of_mem_one hd
        (((n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val).coeToSubmodule.neg_mem g.entry10_mem)
    have hi11 : (g.toGL⁻¹).val 1 1 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [e11]; exact mul_mem_frac_of_mem_one hd g.entry00_mem
    have hq_inv : (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹ = 1 :=
      mul_inv_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot)
    have hqa_mul : (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) *
        ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹ = (𝔞.val)⁻¹ := by
      rw [← hqinv, ← mul_assoc, hq_inv, one_mul]
    have hna_1 : (𝔞.val)⁻¹ * ((n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val) ≤ 1 := by
      rw [mul_comm]; exact hna
    refine ⟨?_, ?_⟩
    · change w.1 * (g.toGL⁻¹).val 0 0 + w.2 * (g.toGL⁻¹).val 1 0 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)
      refine (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule.add_mem ?_ ?_
      · rw [← hq_inv]; exact FractionalIdeal.mul_mem_mul hw.1 hi00
      · exact hna_1 (FractionalIdeal.mul_mem_mul hw.2 hi10)
    · change w.1 * (g.toGL⁻¹).val 0 1 + w.2 * (g.toGL⁻¹).val 1 1 ∈ (𝔞.val)⁻¹
      refine (𝔞.val)⁻¹.coeToSubmodule.add_mem ?_ ?_
      · rw [← hqa_mul]; exact FractionalIdeal.mul_mem_mul hw.1 hi01
      · exact mul_mem_frac_of_mem_one_right hw.2 hi11
  · intro w hw
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    refine ⟨?_, ?_⟩
    · change v.1 * g.toGL.val 0 0 + v.2 * g.toGL.val 1 0 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)
      refine (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule.add_mem ?_ ?_
      · exact mul_mem_frac_of_mem_one hv.1 g.entry00_mem
      · exact hna (mul_comm v.2 (g.toGL.val 1 0) ▸
          FractionalIdeal.mul_mem_mul g.entry10_mem hv.2)
    · change v.1 * g.toGL.val 0 1 + v.2 * g.toGL.val 1 1 ∈
        ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹
      refine (((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹).coeToSubmodule.add_mem ?_ ?_
      · exact mul_mem_frac_of_mem_one hv.1 g.entry01_mem
      · rw [mul_comm v.2, ← hqinv]; exact FractionalIdeal.mul_mem_mul g.entry11_mem hv.2

private lemma rowMul_heckeBaseModule_eq_of_gamma0 {K : Type u} [Field K] [NumberField K]
    {n : Ideal (𝓞 K)} {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}}
    {γ : GL (Fin 2) K} (hγ : IsCongruenceGamma0 n 𝔞 γ) :
    (fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹).map
        (rowMulLinearMap γ).toLinearMap =
      fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹ := by
  have hmem : ∀ {δ : GL (Fin 2) K}, IsCongruenceGamma0 n 𝔞 δ →
      ∀ v ∈ fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹,
        rowMulLinearMap δ v ∈ fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹ := by
    intro δ ⟨d00, d01, d10, d11, _⟩ v ⟨hv1, hv2⟩
    have hna := coeIdeal_mul_inv_le_self n 𝔞.property
    refine ⟨?_, ?_⟩
    · change v.1 * δ.val 0 0 + v.2 * δ.val 1 0 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K)
      exact (1 : FractionalIdeal (𝓞 K)⁰ K).coeToSubmodule.add_mem
        (mul_mem_frac_of_mem_one hv1 d00)
        (hna (mul_comm v.2 (δ.val 1 0) ▸ FractionalIdeal.mul_mem_mul d10 hv2))
    · change v.1 * δ.val 0 1 + v.2 * δ.val 1 1 ∈ (𝔞.val)⁻¹
      exact (𝔞.val)⁻¹.coeToSubmodule.add_mem
        (mul_mem_frac_of_mem_one hv1 d01) (mul_mem_frac_of_mem_one_right hv2 d11)
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩; exact hmem hγ v hv
  · intro v hv
    refine ⟨rowMulLinearMap γ⁻¹ v, hmem (isCongruenceGamma0_inv hγ) v hv, ?_⟩
    have h1 : rowMulLinearMap (1 : GL (Fin 2) K) v = v := by ext <;> simp [rowMulLinearMap]
    change rowMulLinearMap γ (rowMulLinearMap γ⁻¹ v) = v
    rw [← rowMulLinearMap_comp γ⁻¹ γ v, inv_mul_cancel, h1]

private lemma heckeLattice_eq_of_rel {K : Type u} [Field K] [NumberField K]
    {n : Ideal (𝓞 K)} {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}}
    {q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {g₁ g₂ : HeckeMatrix K n 𝔞 q}
    (hrel : heckeSetoid K n 𝔞 q g₁ g₂) : heckeLattice g₁ = heckeLattice g₂ := by
  have hg : g₁.toGL = (g₁.toGL * g₂.toGL⁻¹) * g₂.toGL := by simp
  rw [heckeLattice, hg]
  have hcomp : (rowMulLinearMap ((g₁.toGL * g₂.toGL⁻¹) * g₂.toGL)).toLinearMap =
      (rowMulLinearMap g₂.toGL).toLinearMap.comp
        (rowMulLinearMap (g₁.toGL * g₂.toGL⁻¹)).toLinearMap :=
    LinearMap.ext fun v ↦ rowMulLinearMap_comp _ _ v
  rw [hcomp, Submodule.map_comp, rowMul_heckeBaseModule_eq_of_gamma0 hrel]; rfl

private lemma heckeRel_of_heckeLattice_eq {K : Type u} [Field K] [NumberField K]
    {n : Ideal (𝓞 K)} {𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}}
    {q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hq : ¬ q.asIdeal ∣ n)
    {g₁ g₂ : HeckeMatrix K n 𝔞 q} (hlat : heckeLattice g₁ = heckeLattice g₂) :
    heckeSetoid K n 𝔞 q g₁ g₂ := by
  let h : GL (Fin 2) K := g₁.toGL * g₂.toGL⁻¹
  have hmap : (fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹).map
        (rowMulLinearMap h).toLinearMap =
      fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹ := by
    have h1 : g₁.toGL = h * g₂.toGL := by simp [h]
    have hcomp : (rowMulLinearMap g₁.toGL).toLinearMap =
        (rowMulLinearMap g₂.toGL).toLinearMap.comp (rowMulLinearMap h).toLinearMap :=
      LinearMap.ext fun v ↦ h1 ▸ rowMulLinearMap_comp h g₂.toGL v
    have himg : ((fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹).map
          (rowMulLinearMap h).toLinearMap).map (rowMulLinearMap g₂.toGL).toLinearMap =
        (fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹).map
          (rowMulLinearMap g₂.toGL).toLinearMap := by
      rw [← Submodule.map_comp, ← hcomp]; exact hlat
    exact Submodule.map_injective_of_injective (rowMulLinearMap g₂.toGL).injective himg
  have hv_mem : ∀ v ∈ fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹,
      rowMulLinearMap h v ∈ fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹ := by
    intro v hv; rw [← hmap]; exact Submodule.mem_map_of_mem hv
  have hrow0 := hv_mem (1, 0) ⟨FractionalIdeal.one_mem_one _, FractionalIdeal.zero_mem _⟩
  have h00 : h.val 0 0 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by simpa [rowMulLinearMap] using hrow0.1
  have h01 : h.val 0 1 ∈ (𝔞.val)⁻¹ := by simpa [rowMulLinearMap] using hrow0.2
  have h10_a : h.val 1 0 ∈ 𝔞.val := by
    rw [← inv_inv 𝔞.val]
    refine (FractionalIdeal.mem_inv_iff (inv_ne_zero 𝔞.property)).mpr fun y hy ↦ ?_
    have hy_mem := hv_mem (0, y) ⟨FractionalIdeal.zero_mem _, hy⟩
    simpa [rowMulLinearMap, mul_comm] using hy_mem.1
  have h11 : h.val 1 1 ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have hle1 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (h.val 1 1) * (𝔞.val)⁻¹ ≤ (𝔞.val)⁻¹ :=
      FractionalIdeal.mul_le.mpr fun r hr y hy ↦ by
        rcases (FractionalIdeal.mem_spanSingleton (𝓞 K)⁰).mp hr with ⟨c, rfl⟩
        have hy_mem := hv_mem (0, y) ⟨FractionalIdeal.zero_mem _, hy⟩
        have hcy : c • (y * h.val 1 1) ∈ (𝔞.val)⁻¹ :=
          ((𝔞.val)⁻¹).coeToSubmodule.smul_mem c (by simpa [rowMulLinearMap] using hy_mem.2)
        simpa [Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm] using hcy
    have hle2 := mul_le_mul_right hle1 𝔞.val
    rw [mul_left_comm, mul_inv_cancel₀ 𝔞.property, mul_one] at hle2
    exact FractionalIdeal.spanSingleton_le_iff_mem.mp hle2
  have h10_nq : h.val 1 0 ∈ (n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val *
      (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    obtain ⟨e00, _, e10, _⟩ := gl_inv_entries g₂.toGL
    have hd := inv_det_mem_one g₂.spanSingleton_det_eq
    have hi00 : (g₂.toGL⁻¹).val 0 0 ∈ (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
      rw [e00]; exact mul_mem_frac_of_mem_one hd g₂.entry11_mem
    have hi10 : (g₂.toGL⁻¹).val 1 0 ∈ (n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val := by
      rw [e10]; exact mul_mem_frac_of_mem_one hd
        (((n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val).coeToSubmodule.neg_mem g₂.entry10_mem)
    have hmul10 : h.val 1 0 =
        g₁.toGL.val 1 0 * (g₂.toGL⁻¹).val 0 0 + g₁.toGL.val 1 1 * (g₂.toGL⁻¹).val 1 0 := by
      change (g₁.toGL.val * (g₂.toGL⁻¹).val) 1 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul10]
    refine ((n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val *
        (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹).coeToSubmodule.add_mem ?_ ?_
    · exact FractionalIdeal.mul_mem_mul g₁.entry10_mem hi00
    · rw [mul_comm (g₁.toGL.val 1 1)]; exact FractionalIdeal.mul_mem_mul hi10 g₁.entry11_mem
  have h10 : h.val 1 0 ∈ (n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val := by
    have hnotle : ¬ (n ≤ q.asIdeal) := fun hle ↦ hq (Ideal.dvd_iff_le.mpr hle)
    have hcop : IsCoprime q.asIdeal n := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      exact hnotle (le_sup_right.trans (q.isMaximal.eq_of_le hne le_sup_left).symm.le)
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hcop
    obtain ⟨u, hu, v, hv, huv⟩ := hcop
    have hu' : (u : K) ∈ (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) :=
      (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨u, hu, rfl⟩
    have hv' : (v : K) ∈ (n : FractionalIdeal (𝓞 K)⁰ K) :=
      (FractionalIdeal.mem_coeIdeal (𝓞 K)⁰).mpr ⟨v, hv, rfl⟩
    have hxu : h.val 1 0 * (u : K) ∈ (n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val := by
      have hmul := FractionalIdeal.mul_mem_mul h10_nq hu'
      rwa [mul_assoc,
        inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot), mul_one] at hmul
    have hxv : h.val 1 0 * (v : K) ∈ (n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val := by
      rw [mul_comm (h.val 1 0) (v : K)]; exact FractionalIdeal.mul_mem_mul hv' h10_a
    have hsum : h.val 1 0 * (u : K) + h.val 1 0 * (v : K) = h.val 1 0 := by
      rw [← mul_add, ← map_add, huv, map_one, mul_one]
    rw [← hsum]; exact ((n : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val).coeToSubmodule.add_mem hxu hxv
  have hdet : FractionalIdeal.spanSingleton (𝓞 K)⁰ (Matrix.det h.val) = 1 := by
    have hd : Matrix.det h.val = Matrix.det g₁.toGL.val * (Matrix.det g₂.toGL.val)⁻¹ := by simp [h]
    rw [hd, map_mul, map_inv₀, g₁.spanSingleton_det_eq, g₂.spanSingleton_det_eq, inv_one, mul_one]
  exact ⟨h00, h01, h10, h11, hdet⟩

/-- Finiteness of the set of left `Γ_0(n, 𝔞)`-cosets for `T_q` when `q ∤ n`. -/
theorem finite_heckeCoset (K : Type u) [Field K] [NumberField K] (n : Ideal (𝓞 K))
    (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0})
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hq : ¬ q.asIdeal ∣ n) :
    Finite (HeckeCoset K n 𝔞 q) := by
  let ambTop := fracPairSubmodule (1 : FractionalIdeal (𝓞 K)⁰ K)
    ((q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val)⁻¹
  let ambBot := fracPairSubmodule (q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (𝔞.val)⁻¹
  let Q := ambTop ⧸ ambBot.comap ambTop.subtype
  have : Finite Q := finite_heckeAmbTop_quot 𝔞 q
  let Φ : Quotient (heckeSetoid K n 𝔞 q) → Set Q :=
    Quotient.lift
      (fun g : HeckeMatrix K n 𝔞 q ↦
        (((heckeLattice g).comap ambTop.subtype).map (ambBot.comap ambTop.subtype).mkQ : Set Q))
      (fun g₁ g₂ hrel ↦ by simp only [heckeLattice_eq_of_rel hrel])
  refine Finite.of_injective (fun c : HeckeCoset K n 𝔞 q ↦ Φ c) fun c₁ c₂ hΦ ↦ ?_
  induction (c₁ : Quotient (heckeSetoid K n 𝔞 q)) using Quotient.inductionOn with
  | h g₁ =>
    induction (c₂ : Quotient (heckeSetoid K n 𝔞 q)) using Quotient.inductionOn with
    | h g₂ =>
      apply Quotient.sound
      refine heckeRel_of_heckeLattice_eq hq ?_
      have hsub : ∀ {a b : HeckeMatrix K n 𝔞 q},
          ((((heckeLattice a).comap ambTop.subtype).map
            (ambBot.comap ambTop.subtype).mkQ : Set Q)) =
          ((((heckeLattice b).comap ambTop.subtype).map
            (ambBot.comap ambTop.subtype).mkQ : Set Q)) →
          heckeLattice a ≤ heckeLattice b := by
        intro a b heq x hx
        have htop_a := (heckeLattice_bounds a).2 hx
        have hbot_b := (heckeLattice_bounds b).1
        have hmem_a : Submodule.Quotient.mk ⟨x, htop_a⟩ ∈
            (((heckeLattice a).comap ambTop.subtype).map
              (ambBot.comap ambTop.subtype).mkQ : Set Q) := ⟨⟨x, htop_a⟩, hx, rfl⟩
        rw [heq] at hmem_a
        rcases hmem_a with ⟨y, hy_mem, hy_eq⟩
        have hdiff : (⟨x, htop_a⟩ - y : ambTop) ∈ ambBot.comap ambTop.subtype := by
          rw [Submodule.mkQ_apply] at hy_eq
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero, ← hy_eq]
        simpa [sub_add_cancel] using (heckeLattice b).add_mem (hbot_b hdiff) hy_mem
      exact le_antisymm (hsub hΦ) (hsub hΦ.symm)

/-- Action of the Hecke operator `T_q` on a weight-two Hilbert cusp form at fractional ideal
class `𝔞` and point `z` for `q ∤ n`. -/
noncomputable def heckeOpApply {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)}
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hq : ¬ q.asIdeal ∣ n)
    (f : WeightTwoCuspForm K n) (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0})
    (z : (K →+* ℝ) → UpperHalfPlane) : ℂ :=
  let _ : Fintype (HeckeCoset K n 𝔞 q) := @Fintype.ofFinite _ (finite_heckeCoset K n 𝔞 q hq)
  ∑ c : HeckeCoset K n 𝔞 q, hilbertWeightTwoSlash c.rep.toGL c.rep.det_pos (f.toFun 𝔞) z

/-- Expresses `HilbertModular.heckeOpApply` as a finite sum for any `Fintype` instance on
`HilbertModular.HeckeCoset K n 𝔞 q`. -/
theorem heckeOpApply_eq_sum {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)}
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hq : ¬ q.asIdeal ∣ n)
    (f : WeightTwoCuspForm K n) (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0})
    (z : (K →+* ℝ) → UpperHalfPlane) [Fintype (HeckeCoset K n 𝔞 q)] :
    heckeOpApply q hq f 𝔞 z =
      ∑ c : HeckeCoset K n 𝔞 q, hilbertWeightTwoSlash c.rep.toGL c.rep.det_pos (f.toFun 𝔞) z := by
  rw [heckeOpApply]
  convert rfl

/-- A weight-two Hilbert cusp form `f` of level `n` is a Hecke eigenform at `q` (`q ∤ n`) with
eigenvalue `lam : ℂ` if `T_q f = lam • f` across all ideal classes `𝔞`. -/
def IsHeckeEigenformAt {K : Type u} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {n : Ideal (𝓞 K)} (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hq : ¬ q.asIdeal ∣ n) (lam : ℂ) (f : WeightTwoCuspForm K n) : Prop :=
  ∀ (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) (z : (K →+* ℝ) → UpperHalfPlane),
    heckeOpApply q hq f 𝔞 z =
      lam * f.toFun ⟨(q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val,
        mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot) 𝔞.property⟩ z

/-- Definitional formula for `HilbertModular.IsHeckeEigenformAt`. -/
theorem isHeckeEigenformAt_def {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)}
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hq : ¬ q.asIdeal ∣ n) (lam : ℂ)
    (f : WeightTwoCuspForm K n) :
    IsHeckeEigenformAt q hq lam f ↔
      ∀ (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) (z : (K →+* ℝ) → UpperHalfPlane),
        heckeOpApply q hq f 𝔞 z =
          lam * f.toFun ⟨(q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val,
            mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot) 𝔞.property⟩ z := by
  rw [IsHeckeEigenformAt]

/-- Unfolding characterization of `HilbertModular.IsHeckeEigenformAt`. -/
@[simp, grind =]
theorem isHeckeEigenformAt_iff {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {n : Ideal (𝓞 K)}
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (hq : ¬ q.asIdeal ∣ n) (lam : ℂ)
    (f : WeightTwoCuspForm K n) :
    IsHeckeEigenformAt q hq lam f ↔
      ∀ (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0}) (z : (K →+* ℝ) → UpperHalfPlane),
        heckeOpApply q hq f 𝔞 z =
          lam * f.toFun ⟨(q.asIdeal : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val,
            mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr q.ne_bot) 𝔞.property⟩ z := by
  rw [isHeckeEigenformAt_def]

end HeckeOperators

section Oldforms

/-- Degeneracy lift of a weight-two Hilbert cusp form from level `m` to level `n` along a nonzero
divisor `d` with `d * m ∣ n`, shifting the fractional ideal component `𝔞 ↦ d * 𝔞`. -/
noncomputable def degeneracyLift {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {m d n : Ideal (𝓞 K)}
    (_hm : m ≠ ⊥) (hd : d ≠ ⊥) (hdvd : d * m ∣ n) :
    WeightTwoCuspForm K m →ₗ[ℂ] WeightTwoCuspForm K n where
  toFun g :=
    { toFun := fun 𝔞 z ↦ g.toFun ⟨(d : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val,
        mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hd) 𝔞.property⟩ z
      holomorphic' := fun 𝔞 ↦ g.holomorphic' ⟨(d : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val,
        mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hd) 𝔞.property⟩
      slash_invariant' := fun 𝔞 𝔞' 𝔠 γ hγ h00 h01 h10 h11 hdet z ↦ by
        let 𝔞d : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0} :=
          ⟨(d : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val,
            mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hd) 𝔞.property⟩
        let 𝔞'd : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0} :=
          ⟨(d : FractionalIdeal (𝓞 K)⁰ K) * 𝔞'.val,
            mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hd) 𝔞'.property⟩
        have hd_frac_ne : (d : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr hd
        have hd_le_one : (d : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := FractionalIdeal.coeIdeal_le_one
        have h01' : γ.val 0 1 ∈ (𝔠.val * 𝔞'd.val)⁻¹ := by
          have hle_a : (d : FractionalIdeal (𝓞 K)⁰ K) * 𝔞'.val ≤ 𝔞'.val :=
            (mul_le_mul_left hd_le_one 𝔞'.val).trans_eq (one_mul _)
          exact FractionalIdeal.inv_anti_mono (mul_ne_zero 𝔠.property 𝔞'd.property)
            (mul_le_mul_right hle_a 𝔠.val) h01
        have h10' : γ.val 1 0 ∈ (m : FractionalIdeal (𝓞 K)⁰ K) * (𝔠.val)⁻¹ * 𝔞d.val := by
          have hn_frac : (n : FractionalIdeal (𝓞 K)⁰ K) ≤
              (d : FractionalIdeal (𝓞 K)⁰ K) * (m : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [← FractionalIdeal.coeIdeal_mul]
            exact (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr (Ideal.dvd_iff_le.mp hdvd)
          have h1 : (n : FractionalIdeal (𝓞 K)⁰ K) * (𝔠.val)⁻¹ * 𝔞.val ≤
              ((d : FractionalIdeal (𝓞 K)⁰ K) * (m : FractionalIdeal (𝓞 K)⁰ K)) *
                (𝔠.val)⁻¹ * 𝔞.val := by gcongr
          have h2 : (n : FractionalIdeal (𝓞 K)⁰ K) * (𝔠.val)⁻¹ * 𝔞.val ≤
              (m : FractionalIdeal (𝓞 K)⁰ K) * (𝔠.val)⁻¹ * 𝔞d.val := by
            simpa [𝔞d, mul_assoc, mul_left_comm, mul_comm] using h1
          exact h2 h10
        have ha_eq : 𝔞d.val * (𝔞'd.val)⁻¹ = 𝔞.val * (𝔞'.val)⁻¹ := by
          simp only [𝔞d, 𝔞'd, mul_inv]
          rw [show (d : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val *
              (((d : FractionalIdeal (𝓞 K)⁰ K))⁻¹ * (𝔞'.val)⁻¹) =
              ((d : FractionalIdeal (𝓞 K)⁰ K) *
                ((d : FractionalIdeal (𝓞 K)⁰ K))⁻¹) * (𝔞.val * (𝔞'.val)⁻¹) by ring,
            mul_inv_cancel₀ hd_frac_ne, one_mul]
        have h11' : γ.val 1 1 ∈ (𝔠.val)⁻¹ * 𝔞d.val * (𝔞'd.val)⁻¹ := by
          rw [mul_assoc, ha_eq, ← mul_assoc]; exact h11
        have hdet' : FractionalIdeal.spanSingleton (𝓞 K)⁰ (Matrix.det γ.val) =
            (𝔠.val)⁻¹ * (𝔠.val)⁻¹ * 𝔞d.val * (𝔞'd.val)⁻¹ := by
          rw [mul_assoc ((𝔠.val)⁻¹ * (𝔠.val)⁻¹), ha_eq,
            ← mul_assoc ((𝔠.val)⁻¹ * (𝔠.val)⁻¹)]; exact hdet
        exact g.slash_invariant' 𝔞d 𝔞'd 𝔠 γ hγ h00 h01' h10' h11' hdet' z
      cuspidal' := fun 𝔞 γ hγ ε hε ↦ g.cuspidal' ⟨(d : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val,
        mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hd) 𝔞.property⟩ γ hγ ε hε }
  map_add' _ _ := WeightTwoCuspForm.ext fun _ _ ↦ rfl
  map_smul' _ _ := WeightTwoCuspForm.ext fun _ _ ↦ rfl

/-- Evaluation of `HilbertModular.degeneracyLift`. -/
@[simp]
theorem degeneracyLift_apply {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] {m d n : Ideal (𝓞 K)}
    (hm : m ≠ ⊥) (hd : d ≠ ⊥) (hdvd : d * m ∣ n)
    (g : WeightTwoCuspForm K m) (𝔞 : {I : FractionalIdeal (𝓞 K)⁰ K // I ≠ 0})
    (z : (K →+* ℝ) → UpperHalfPlane) :
    (degeneracyLift hm hd hdvd g).toFun 𝔞 z =
      g.toFun ⟨(d : FractionalIdeal (𝓞 K)⁰ K) * 𝔞.val,
        mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hd) 𝔞.property⟩ z := by
  rw [degeneracyLift]; rfl

/-- The submodule of oldforms in `HilbertModular.WeightTwoCuspForm K n`, spanned by the images
of `HilbertModular.degeneracyLift` from proper nonzero divisors `m ∣ n`. -/
noncomputable def oldformSubmodule (K : Type u) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (n : Ideal (𝓞 K)) :
    Submodule ℂ (WeightTwoCuspForm K n) :=
  ⨆ (m : {m : Ideal (𝓞 K) // m ≠ ⊥ ∧ m ∣ n ∧ m ≠ n})
    (d : {d : Ideal (𝓞 K) // d ≠ ⊥ ∧ d * m.val ∣ n}),
    LinearMap.range (degeneracyLift m.property.1 d.property.1 d.property.2)

/-- Definitional formula for `HilbertModular.oldformSubmodule`. -/
theorem oldformSubmodule_def (K : Type u) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (n : Ideal (𝓞 K)) :
    oldformSubmodule K n =
      ⨆ (m : {m : Ideal (𝓞 K) // m ≠ ⊥ ∧ m ∣ n ∧ m ≠ n})
        (d : {d : Ideal (𝓞 K) // d ≠ ⊥ ∧ d * m.val ∣ n}),
        LinearMap.range (degeneracyLift m.property.1 d.property.1 d.property.2) := by
          rw [oldformSubmodule]

/-- At full level `⊤`, the oldform submodule is trivial (`⊥`). -/
theorem oldformSubmodule_top (K : Type u) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] :
    oldformSubmodule K ⊤ = ⊥ := by
  rw [oldformSubmodule_def]
  refine iSup_eq_bot.mpr fun ⟨m, _, hdvd, hne⟩ ↦ ?_
  exfalso; exact hne (top_unique (Ideal.dvd_iff_le.mp hdvd))

end Oldforms

section RatTopVanishing

open ModularForm

private lemma rat_realEmbedding_unique (σ : ℚ →+* ℝ) : σ = Rat.castHom ℝ := by
  ext q; simp

private lemma rat_fractionalIdeal_exists_pos_generator
    (𝔞 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) (h𝔞 : 𝔞 ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q = 𝔞 := by
  let e := Rat.ringOfIntegersEquiv
  let J : Ideal ℤ := 𝔞.num.map e.toRingHom
  obtain ⟨k, hk⟩ := IsPrincipalIdealRing.principal J
  have hnum : 𝔞.num = Ideal.span {e.symm k} := by
    have hmap : 𝔞.num = J.map e.symm.toRingHom := by
      dsimp only [J]
      rw [Ideal.map_map]
      convert (Ideal.map_id 𝔞.num).symm
      ext x; simp
    rw [hmap, hk, Ideal.map_span, Set.image_singleton]; rfl
  let d : ℚ := ((𝔞.den : 𝓞 ℚ) : ℚ)
  have hd_ne : d ≠ 0 := by
    change algebraMap (𝓞 ℚ) ℚ (𝔞.den : 𝓞 ℚ) ≠ 0
    rw [NumberField.RingOfIntegers.coe_ne_zero_iff]
    exact nonZeroDivisors.coe_ne_zero 𝔞.den
  have hspan_den : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ d * 𝔞 =
      (𝔞.num : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
    FractionalIdeal.den_mul_self_eq_num' (𝓞 ℚ)⁰ ℚ 𝔞
  let q₀ : ℚ := ((e.symm k : 𝓞 ℚ) : ℚ) / d
  have hspan_num : (𝔞.num : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((e.symm k : 𝓞 ℚ) : ℚ) := by
    rw [hnum, FractionalIdeal.coeIdeal_span_singleton]
  have hspan_q0 : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₀ = 𝔞 := by
    have hmul : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ d *
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₀ =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ d * 𝔞 := by
      rw [← map_mul, mul_div_cancel₀ _ hd_ne, ← hspan_num, hspan_den]
    exact mul_left_cancel₀ ((FractionalIdeal.spanSingleton_eq_zero_iff).not.mpr hd_ne) hmul
  have hq0_ne : q₀ ≠ 0 := fun h0 ↦ h𝔞 (by rw [h0, map_zero] at hspan_q0; exact hspan_q0.symm)
  rcases lt_or_gt_of_ne hq0_ne with hlt | hgt
  · refine ⟨-q₀, neg_pos.mpr hlt, ?_⟩
    have hneg : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (-q₀) =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q₀ :=
      FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨-1, by simp⟩
    exact hneg.trans hspan_q0
  · exact ⟨q₀, hgt, hspan_q0⟩

private lemma ratTop_slash_invariant (f : WeightTwoCuspForm ℚ ⊤) (γ : SL(2, ℤ)) :
    (fun τ : UpperHalfPlane ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)) ∣[(2 : ℤ)]
      Matrix.SpecialLinearGroup.mapGL ℝ γ =
      fun τ : UpperHalfPlane ↦ f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ) := by
  let γℚ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ γ
  have hγℚ_det : Matrix.det γℚ.val = 1 := by
    rw [show γℚ = Matrix.SpecialLinearGroup.mapGL ℚ γ from rfl,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    change ((Int.castRingHom ℚ).mapMatrix γ.val).det = 1
    rw [← RingHom.map_det, γ.det_coe, map_one]
  have hγℚ_pos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det γℚ.val) := fun σ ↦ by
    rw [hγℚ_det, map_one]; exact zero_lt_one
  have hmem_int : ∀ z : ℤ, (z : ℚ) ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := fun z ↦
    (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mpr ⟨(z : 𝓞 ℚ), by simp⟩
  have h00 : γℚ.val 0 0 ∈ (⟨1, one_ne_zero⟩ : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}).val⁻¹ := by
    rw [inv_one]; simpa [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hmem_int (γ 0 0)
  have h01 : γℚ.val 0 1 ∈ ((1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 1)⁻¹ := by
    rw [mul_one, inv_one]
    simpa [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hmem_int (γ 0 1)
  have h10 : γℚ.val 1 0 ∈ ((⊤ : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) *
      (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 := by
    rw [FractionalIdeal.coeIdeal_top, inv_one, mul_one, mul_one]
    simpa [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hmem_int (γ 1 0)
  have h11 : γℚ.val 1 1 ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * 1⁻¹ := by
    rw [inv_one, mul_one, mul_one]
    simpa [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using hmem_int (γ 1 1)
  have hdet : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det γℚ.val) =
      (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * 1⁻¹ := by
    rw [hγℚ_det, map_one, inv_one, mul_one, mul_one, mul_one]
  ext τ
  have hinv := f.slash_invariant' ⟨1, one_ne_zero⟩ ⟨1, one_ne_zero⟩ ⟨1, one_ne_zero⟩
    γℚ hγℚ_pos h00 h01 h10 h11 hdet (fun _ ↦ τ)
  have hσ_eq : ∀ σ : ℚ →+* ℝ,
      Matrix.GeneralLinearGroup.map σ γℚ = Matrix.SpecialLinearGroup.mapGL ℝ γ := fun σ ↦ by
    rw [rat_realEmbedding_unique σ]; ext i j
    simp [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  have hprod_eq :
      (∏ σ : ℚ →+* ℝ,
        ((σ (Matrix.det γℚ.val) : ℂ) *
          (((σ (γℚ.val 1 0) : ℂ) * (τ : ℂ) + (σ (γℚ.val 1 1) : ℂ))⁻¹) ^ 2)) =
        ((UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ : ℂ)) ^ (-2 : ℤ) := by
    have : Unique (ℚ →+* ℝ) := ⟨⟨Rat.castHom ℝ⟩, rat_realEmbedding_unique⟩
    rw [Fintype.prod_unique, rat_realEmbedding_unique default]
    have h10' : (Rat.castHom ℝ) (γℚ.val 1 0) = (γ 1 0 : ℝ) := by
      simp [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    have h11' : (Rat.castHom ℝ) (γℚ.val 1 1) = (γ 1 1 : ℝ) := by
      simp [γℚ, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rw [hγℚ_det, map_one, Complex.ofReal_one, one_mul, h10', h11']
    simp [UpperHalfPlane.denom, zpow_neg, inv_pow,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  rw [ModularForm.slash_apply]
  have hσ_id : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ γ) =
      ContinuousAlgEquiv.refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left_iff]
    intro hnot
    exact absurd (by simp : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val) hnot
  rw [hσ_id, ContinuousAlgEquiv.refl_apply,
    show (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val = 1 by simp]
  simp only [abs_one, Complex.ofReal_one, one_zpow, mul_one]
  rw [mul_comm, hinv, hilbertWeightTwoSlash_apply, hprod_eq]
  congr 2; funext σ; congr 1; exact (hσ_eq σ).symm

private noncomputable def ratTopToCuspForm (f : WeightTwoCuspForm ℚ ⊤) :
    CuspForm 𝒮ℒ 2 where
  toFun τ := f.toFun ⟨1, one_ne_zero⟩ (fun _ ↦ τ)
  slash_action_eq' g hg := by
    rcases MonoidHom.mem_range.mp hg with ⟨γ, rfl⟩
    exact ratTop_slash_invariant f γ
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    let constMap : ℂ →L[ℂ] ((ℚ →+* ℝ) → ℂ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
    exact (f.holomorphic' ⟨1, one_ne_zero⟩).comp constMap.differentiable.differentiableOn
      (fun z hz σ ↦ by simpa [constMap] using Set.mem_ofPred_eq.mp hz)
  zero_at_cusps' := by
    intro c hc
    obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hc
    rw [OnePoint.isZeroAt_iff
      (rfl : Matrix.SpecialLinearGroup.mapGL ℝ γ • (OnePoint.infty : OnePoint ℝ) = _),
      ratTop_slash_invariant f γ, UpperHalfPlane.isZeroAtImInfty_iff]
    intro ε hε
    obtain ⟨A, hA⟩ := f.cuspidal' ⟨1, one_ne_zero⟩ 1 (fun _ ↦ by simp) ε hε
    refine ⟨A, fun z hz ↦ ?_⟩
    have h1 := hA (fun _ ↦ z) (fun _ ↦ hz)
    rwa [hilbertWeightTwoSlash_one] at h1

private lemma ratTop_eq_zero (f : WeightTwoCuspForm ℚ ⊤) : f = 0 := by
  have hcusp : ratTopToCuspForm f = 0 :=
    @Subsingleton.elim (CuspForm 𝒮ℒ 2)
      (TauCeti.subsingleton_cuspForm_levelOne (k := (2 : ℤ)) (Or.inr (by norm_num)))
      (ratTopToCuspForm f) 0
  have h1 : ∀ z : (ℚ →+* ℝ) → UpperHalfPlane, f.toFun ⟨1, one_ne_zero⟩ z = 0 := by
    intro z
    have hz : z = fun _ ↦ z (Rat.castHom ℝ) := by ext1 σ; rw [rat_realEmbedding_unique σ]
    rw [hz]
    exact congrArg (fun F : CuspForm 𝒮ℒ 2 ↦ F (z (Rat.castHom ℝ))) hcusp
  ext 𝔞 z
  obtain ⟨q, hq_pos, hq_span⟩ := rat_fractionalIdeal_exists_pos_generator 𝔞.val 𝔞.property
  have hq_ne : q ≠ 0 := hq_pos.ne'
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => q⁻¹
  let g : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero M (by
    rw [Matrix.det_fin_two]; simp [M, hq_ne])
  have hg_det : Matrix.det g.val = q⁻¹ := by
    rw [Matrix.det_fin_two]
    change (1 : ℚ) * q⁻¹ - 0 * 0 = q⁻¹; ring
  have hg_pos : ∀ σ : ℚ →+* ℝ, 0 < σ (Matrix.det g.val) := fun σ ↦ by
    rw [rat_realEmbedding_unique σ, hg_det, map_inv₀]
    simpa using inv_pos.mpr hq_pos
  have h00 : g.val 0 0 ∈ (⟨1, one_ne_zero⟩ : {I : FractionalIdeal (𝓞 ℚ)⁰ ℚ // I ≠ 0}).val⁻¹ := by
    change (1 : ℚ) ∈ _; rw [inv_one]; exact FractionalIdeal.one_mem_one _
  have h01 : g.val 0 1 ∈ ((1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) * 𝔞.val)⁻¹ :=
    FractionalIdeal.zero_mem _
  have h10 : g.val 1 0 ∈ ((⊤ : Ideal (𝓞 ℚ)) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) *
      (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 :=
    FractionalIdeal.zero_mem _
  have ha_inv : (𝔞.val)⁻¹ = FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ q⁻¹ := by rw [← hq_span, map_inv₀]
  have h11 : g.val 1 1 ∈ (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * (𝔞.val)⁻¹ := by
    change q⁻¹ ∈ _; rw [inv_one, one_mul, one_mul, ha_inv]
    exact FractionalIdeal.mem_spanSingleton_self (𝓞 ℚ)⁰ q⁻¹
  have hdet : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (Matrix.det g.val) =
      (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * (1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ)⁻¹ * 1 * (𝔞.val)⁻¹ := by
    rw [inv_one, one_mul, one_mul, one_mul, hg_det, ha_inv]
  have hinv := f.slash_invariant' ⟨1, one_ne_zero⟩ 𝔞 ⟨1, one_ne_zero⟩
    g hg_pos h00 h01 h10 h11 hdet z
  rw [hinv, hilbertWeightTwoSlash_apply, h1, mul_zero]; rfl

/-- Every weight-two Hilbert cusp form over `ℚ` of full level `⊤` vanishes identically. -/
theorem subsingleton_weightTwoCuspForm_rat_top :
    Subsingleton (WeightTwoCuspForm ℚ ⊤) :=
  ⟨fun f g ↦ by rw [ratTop_eq_zero f, ratTop_eq_zero g]⟩

end RatTopVanishing

end HilbertModular
