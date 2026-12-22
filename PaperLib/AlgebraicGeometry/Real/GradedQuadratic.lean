module

public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
public import TauCeti.RingTheory.MvPolynomial.Finrank

import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Graded Quotient Quadratic Forms, Jacobi's Determinant Derivative, and Corank-One Hyperplanes

For $S = R[X_i : i \in \sigma]$ over a commutative ring $R$ and an ideal $I \subseteq S$ with
graded pieces $I_m = S_m \cap I$ and quotients $R_m = S_m / I_m$, this module develops dual
annihilator equivalences $R_m^* \simeq_R I_m^\perp$, induced bilinear/quadratic forms and symmetric
matrices, Jacobi's strict Fréchet derivative formula for `Matrix.det` in the elementwise supremum
norm, and corank-one symmetric adjugates and tangent hyperplanes.

## Main declarations

* `MvPolynomial.idealHomogeneousSubmodule`, `MvPolynomial.GradedQuotient`,
  `MvPolynomial.mkGradedQuotient`, `MvPolynomial.homogeneousMul`, `MvPolynomial.gradedQuotientMul`,
  `MvPolynomial.dualGradedQuotientEquivAnnihilator`: graded pieces, quotients, multiplication, and
  dual annihilator equivalence $R_m^* \simeq_R I_m^\perp$.
* `MvPolynomial.inducedBilin`, `MvPolynomial.inducedQuad`, `MvPolynomial.associatedMatrix`,
  `MvPolynomial.bilinKer`, `MvPolynomial.quotientInducedBilin`, `MvPolynomial.quotientInducedQuad`,
  `MvPolynomial.quotientQuadKer`, `MvPolynomial.quotientAssociatedMatrix`,
  `MvPolynomial.gradedQuotientBilin`, `MvPolynomial.gradedQuotientQuad`,
  `MvPolynomial.corankOneLocus`: induced bilinear/quadratic forms, symmetric matrices, kernels, and
  corank-one locus $M(I)$.
* `MvPolynomial.homogeneousSubmoduleOneBasis_repr_apply`,
  `MvPolynomial.associatedMatrix_injective`, `MvPolynomial.quotientAssociatedMatrix_injective`,
  `MvPolynomial.finrank_quotientQuadKer_eq_finrank_ker_matrix`: coordinate representation over
  `TauCeti.homogeneousSubmoduleOneBasis`, matrix evaluation, injectivity, and kernel dimension
  equality.
* `Matrix.entryCLM`, `Matrix.jacobiDetCLM`, `Matrix.hasStrictFDerivAt_det_elementwise`,
  `Matrix.IsSymm.exists_units_adjugate_eq_smul_vecMulVec_self`,
  `Matrix.IsSymm.trace_adjugate_mul_eq_zero_iff`: Jacobi's strict Fréchet derivative and corank-one
  symmetric adjugate trace criterion.
* `MvPolynomial.corankOneTangentSubspace`, `MvPolynomial.finrank_corankOneTangentSubspace_add_one`,
  `MvPolynomial.finrank_corankOneTangentSubspace`, `MvPolynomial.linearMulEvalMap`,
  `MvPolynomial.image_corankOneTangentSubspace_linearMulEvalMap`,
  `MvPolynomial.exists_mem_corankOneLocus`, `MvPolynomial.exists_notMem_corankOneLocus`:
  corank-one tangent hyperplanes, kernel-row evaluation surjectivity, and nontrivial witnesses.
-/

@[expose] public section

open scoped Matrix

namespace MvPolynomial

section GradedQuotient
variable {σ R : Type*} [CommRing R]

/-- The degree-$m$ homogeneous piece $I_m = S_m \cap I$ of an ideal $I \subseteq R[X_i : i \in
\sigma]$, viewed as an $R$-submodule of `MvPolynomial.homogeneousSubmodule σ R m`. -/
noncomputable def idealHomogeneousSubmodule (I : Ideal (MvPolynomial σ R)) (m : ℕ) :
    Submodule R (homogeneousSubmodule σ R m) :=
  (I.restrictScalars R).comap (homogeneousSubmodule σ R m).subtype

theorem idealHomogeneousSubmodule_def (I : Ideal (MvPolynomial σ R)) (m : ℕ) :
    idealHomogeneousSubmodule I m =
      (I.restrictScalars R).comap (homogeneousSubmodule σ R m).subtype := rfl

@[simp, grind =] theorem mem_idealHomogeneousSubmodule_iff (I : Ideal (MvPolynomial σ R)) (m : ℕ)
    (f : homogeneousSubmodule σ R m) :
    f ∈ idealHomogeneousSubmodule I m ↔ (f : MvPolynomial σ R) ∈ I := Iff.rfl

/-- The degree-$m$ graded quotient $R_m = S_m / I_m$ modulo $I_m = S_m \cap I$. -/
abbrev GradedQuotient (I : Ideal (MvPolynomial σ R)) (m : ℕ) : Type _ :=
  homogeneousSubmodule σ R m ⧸ idealHomogeneousSubmodule I m

/-- The canonical $R$-linear quotient projection $\eta_m : S_m \to R_m = S_m / I_m$. -/
noncomputable def mkGradedQuotient (I : Ideal (MvPolynomial σ R)) (m : ℕ) :
    homogeneousSubmodule σ R m →ₗ[R] GradedQuotient I m := (idealHomogeneousSubmodule I m).mkQ

theorem mkGradedQuotient_def (I : Ideal (MvPolynomial σ R)) (m : ℕ) :
    mkGradedQuotient I m = (idealHomogeneousSubmodule I m).mkQ := rfl

theorem mkGradedQuotient_apply (I : Ideal (MvPolynomial σ R)) (m : ℕ)
    (f : homogeneousSubmodule σ R m) : mkGradedQuotient I m f = Submodule.Quotient.mk f := rfl

theorem mkGradedQuotient_surjective (I : Ideal (MvPolynomial σ R)) (m : ℕ) :
    Function.Surjective (mkGradedQuotient I m) :=
  Submodule.mkQ_surjective (idealHomogeneousSubmodule I m)

@[simp, grind =] theorem mkGradedQuotient_eq_zero_iff (I : Ideal (MvPolynomial σ R)) (m : ℕ)
    (f : homogeneousSubmodule σ R m) :
    mkGradedQuotient I m f = 0 ↔ (f : MvPolynomial σ R) ∈ I :=
  Submodule.Quotient.mk_eq_zero (idealHomogeneousSubmodule I m)

@[simp] theorem ker_mkGradedQuotient (I : Ideal (MvPolynomial σ R)) (m : ℕ) :
    LinearMap.ker (mkGradedQuotient I m) = idealHomogeneousSubmodule I m :=
  Submodule.ker_mkQ (idealHomogeneousSubmodule I m)

/-- For finite $\sigma$, every graded quotient piece $R_m = S_m / I_m$ is finitely generated. -/
instance instModuleFiniteGradedQuotient [Finite σ] (I : Ideal (MvPolynomial σ R)) (m : ℕ) :
    Module.Finite R (GradedQuotient I m) :=
  Module.Finite.of_surjective (mkGradedQuotient I m) (mkGradedQuotient_surjective I m)

/-- Canonical $R$-linear isomorphism $\eta_m^* : R_m^* \simeq_R I_m^\perp \subseteq S_m^*$ induced
by pullback along $\eta_m : S_m \to R_m$. -/
noncomputable def dualGradedQuotientEquivAnnihilator (I : Ideal (MvPolynomial σ R)) (m : ℕ) :
    Module.Dual R (GradedQuotient I m) ≃ₗ[R] (idealHomogeneousSubmodule I m).dualAnnihilator :=
  Submodule.dualQuotEquivDualAnnihilator (idealHomogeneousSubmodule I m)

theorem dualGradedQuotientEquivAnnihilator_def (I : Ideal (MvPolynomial σ R)) (m : ℕ) :
    dualGradedQuotientEquivAnnihilator I m =
      Submodule.dualQuotEquivDualAnnihilator (idealHomogeneousSubmodule I m) := rfl

@[simp, grind =]
theorem coe_dualGradedQuotientEquivAnnihilator_apply (I : Ideal (MvPolynomial σ R)) (m : ℕ)
    (ℓ : Module.Dual R (GradedQuotient I m)) (f : homogeneousSubmodule σ R m) :
    ((dualGradedQuotientEquivAnnihilator I m ℓ :
        Module.Dual R (homogeneousSubmodule σ R m)) f) = ℓ (mkGradedQuotient I m f) := rfl

@[simp, grind =]
theorem dualGradedQuotientEquivAnnihilator_symm_mk (I : Ideal (MvPolynomial σ R)) (m : ℕ)
    (ψ : (idealHomogeneousSubmodule I m).dualAnnihilator) (f : homogeneousSubmodule σ R m) :
    (dualGradedQuotientEquivAnnihilator I m).symm ψ (mkGradedQuotient I m f) = ψ.val f := rfl

/-- Homogeneous polynomial multiplication $S_a \times S_b \to S_{a+b}$ as an $R$-bilinear map. -/
noncomputable def homogeneousMul (a b : ℕ) :
    homogeneousSubmodule σ R a →ₗ[R]
      homogeneousSubmodule σ R b →ₗ[R] homogeneousSubmodule σ R (a + b) where
  toFun f :=
    { toFun g := ⟨f.val * g.val, f.property.mul g.property⟩
      map_add' g₁ g₂ := Subtype.ext (mul_add f.val g₁.val g₂.val)
      map_smul' r g := Subtype.ext (mul_smul_comm r f.val g.val) }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ Subtype.ext (add_mul f₁.val f₂.val g.val)
  map_smul' r f := LinearMap.ext fun g ↦ Subtype.ext (smul_mul_assoc r f.val g.val)

theorem homogeneousMul_def (a b : ℕ) (f : homogeneousSubmodule σ R a)
    (g : homogeneousSubmodule σ R b) : homogeneousMul a b f g =
        ⟨f.val * g.val, f.property.mul g.property⟩ := rfl

@[simp, grind =] theorem coe_homogeneousMul_apply (a b : ℕ) (f : homogeneousSubmodule σ R a)
    (g : homogeneousSubmodule σ R b) :
    (homogeneousMul a b f g : MvPolynomial σ R) = f.val * g.val := rfl

theorem homogeneousMul_one_one_comm (f g : homogeneousSubmodule σ R 1) :
    homogeneousMul 1 1 f g = homogeneousMul 1 1 g f := Subtype.ext (mul_comm f.val g.val)

/-- Graded quotient multiplication $R_a \times R_b \to R_{a+b}$ modulo $I$. -/
noncomputable def gradedQuotientMul (I : Ideal (MvPolynomial σ R)) (a b : ℕ) :
    GradedQuotient I a →ₗ[R] GradedQuotient I b →ₗ[R] GradedQuotient I (a + b) :=
  (idealHomogeneousSubmodule I a).liftQ
    { toFun := fun f ↦ (idealHomogeneousSubmodule I b).liftQ
        ((mkGradedQuotient I (a + b)).comp (homogeneousMul a b f))
        fun _ hg ↦ (mkGradedQuotient_eq_zero_iff I (a + b) _).mpr (I.mul_mem_left f.val hg)
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective I b q
        change mkGradedQuotient I (a + b) (homogeneousMul a b (f₁ + f₂) g) =
          mkGradedQuotient I (a + b) (homogeneousMul a b f₁ g) +
            mkGradedQuotient I (a + b) (homogeneousMul a b f₂ g)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r f ↦ LinearMap.ext fun q ↦ by
        obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective I b q
        change mkGradedQuotient I (a + b) (homogeneousMul a b (r • f) g) =
          r • mkGradedQuotient I (a + b) (homogeneousMul a b f g)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
    fun f hf ↦ LinearMap.ext fun q ↦ by
      obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective I b q
      change mkGradedQuotient I (a + b) (homogeneousMul a b f g) = 0
      rw [mkGradedQuotient_eq_zero_iff, coe_homogeneousMul_apply]
      exact I.mul_mem_right g.val hf

@[simp, grind =] theorem gradedQuotientMul_mk (I : Ideal (MvPolynomial σ R)) (a b : ℕ)
    (f : homogeneousSubmodule σ R a) (g : homogeneousSubmodule σ R b) :
    gradedQuotientMul I a b (mkGradedQuotient I a f) (mkGradedQuotient I b g) =
      mkGradedQuotient I (a + b) (homogeneousMul a b f g) := rfl

theorem gradedQuotientMul_one_one_comm (I : Ideal (MvPolynomial σ R))
    (p q : GradedQuotient I 1) :
    gradedQuotientMul I 1 1 p q = gradedQuotientMul I 1 1 q p := by
  obtain ⟨f, rfl⟩ := mkGradedQuotient_surjective I 1 p
  obtain ⟨g, rfl⟩ := mkGradedQuotient_surjective I 1 q
  rw [gradedQuotientMul_mk, gradedQuotientMul_mk, homogeneousMul_one_one_comm]

end GradedQuotient

section InducedForms
variable {σ R : Type*} [CommRing R]

/-- The degree-$2$ monomial $X_i X_j \in S_2$ in `MvPolynomial.homogeneousSubmodule σ R 2`. -/
noncomputable def homogeneousVarPair (i j : σ) : homogeneousSubmodule σ R 2 :=
  homogeneousMul 1 1 (TauCeti.homogeneousSubmoduleOneBasis (R := R) i)
    (TauCeti.homogeneousSubmoduleOneBasis j)

theorem homogeneousVarPair_def (i j : σ) :
    homogeneousVarPair (R := R) i j =
      homogeneousMul 1 1 (TauCeti.homogeneousSubmoduleOneBasis (R := R) i)
        (TauCeti.homogeneousSubmoduleOneBasis j) := rfl

@[simp, grind =] theorem coe_homogeneousVarPair (i j : σ) :
    (homogeneousVarPair (R := R) i j : MvPolynomial σ R) = X i * X j := by
  rw [homogeneousVarPair_def, coe_homogeneousMul_apply,
    TauCeti.homogeneousSubmoduleOneBasis_apply, TauCeti.homogeneousSubmoduleOneBasis_apply]

theorem homogeneousVarPair_comm (i j : σ) :
    homogeneousVarPair (R := R) i j = homogeneousVarPair (R := R) j i :=
  homogeneousMul_one_one_comm (TauCeti.homogeneousSubmoduleOneBasis i)
    (TauCeti.homogeneousSubmoduleOneBasis j)

/-- The symmetric $R$-bilinear form $B_\psi : S_1 \times S_1 \to R$ sending $(f, g)$ to $\psi(f g)$
for a linear functional $\psi \in S_2^*$. -/
noncomputable def inducedBilin (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) :
    LinearMap.BilinForm R (homogeneousSubmodule σ R 1) :=
  LinearMap.compr₂ (homogeneousMul 1 1) ψ

theorem inducedBilin_def (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) :
    inducedBilin ψ = LinearMap.compr₂ (homogeneousMul 1 1) ψ := rfl

@[simp, grind =] theorem inducedBilin_apply (ψ : Module.Dual R (homogeneousSubmodule σ R 2))
    (f g : homogeneousSubmodule σ R 1) :
    inducedBilin ψ f g = ψ (homogeneousMul 1 1 f g) := rfl

theorem isSymm_inducedBilin (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) :
    (inducedBilin ψ).IsSymm where
  eq f g := by rw [inducedBilin_apply, inducedBilin_apply, homogeneousMul_one_one_comm]

theorem inducedBilin_symm (ψ : Module.Dual R (homogeneousSubmodule σ R 2))
    (f g : homogeneousSubmodule σ R 1) :
    inducedBilin ψ f g = inducedBilin ψ g f := (isSymm_inducedBilin ψ).eq f g

/-- The quadratic form $\Phi_\psi : S_1 \to R$ sending $f \in S_1$ to $\psi(f^2)$ for
$\psi \in S_2^*$. -/
noncomputable def inducedQuad (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) :
    QuadraticForm R (homogeneousSubmodule σ R 1) := (inducedBilin ψ).toQuadraticMap

theorem inducedQuad_def (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) :
    inducedQuad ψ = (inducedBilin ψ).toQuadraticMap := rfl

@[simp, grind =] theorem inducedQuad_apply (ψ : Module.Dual R (homogeneousSubmodule σ R 2))
    (f : homogeneousSubmodule σ R 1) :
    inducedQuad ψ f = ψ (homogeneousMul 1 1 f f) := rfl

/-- The associated $\sigma \times \sigma$ symmetric matrix $M(\psi)$ with $(i, j)$-entry
$\psi(X_i X_j)$ for $\psi \in S_2^*$, packaged as an $R$-linear map. -/
noncomputable def associatedMatrix :
    Module.Dual R (homogeneousSubmodule σ R 2) →ₗ[R] Matrix σ σ R where
  toFun ψ := Matrix.of fun i j ↦ ψ (homogeneousVarPair i j)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem associatedMatrix_def (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) :
    associatedMatrix ψ = Matrix.of fun i j ↦ ψ (homogeneousVarPair i j) := rfl

@[simp, grind =] theorem associatedMatrix_apply (ψ : Module.Dual R (homogeneousSubmodule σ R 2))
    (i j : σ) : associatedMatrix ψ i j = ψ (homogeneousVarPair i j) := rfl

/-- For every $\psi \in S_2^*$, the associated matrix $M(\psi)$ is symmetric. -/
theorem isSymm_associatedMatrix (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) :
    (associatedMatrix ψ).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, associatedMatrix_apply, associatedMatrix_apply,
    homogeneousVarPair_comm]

/-- The bilinear kernel $\ker(B_\psi) = \{f \in S_1 \mid \forall g \in S_1,\, \psi(f g) = 0\}$ of
$\psi \in S_2^*$. -/
noncomputable def bilinKer (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) :
    Submodule R (homogeneousSubmodule σ R 1) := LinearMap.ker (inducedBilin ψ)

theorem bilinKer_def (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) :
    bilinKer ψ = LinearMap.ker (inducedBilin ψ) := rfl

@[simp, grind =] theorem mem_bilinKer_iff (ψ : Module.Dual R (homogeneousSubmodule σ R 2))
    (f : homogeneousSubmodule σ R 1) :
    f ∈ bilinKer ψ ↔ ∀ g : homogeneousSubmodule σ R 1, ψ (homogeneousMul 1 1 f g) = 0 := by
  rw [bilinKer_def, LinearMap.mem_ker, LinearMap.ext_iff]; rfl

/-- Pullback of $\ell \in R_m^*$ along $\eta_m : S_m \to R_m$ lands in $I_m^\perp$. -/
theorem comp_mkGradedQuotient_mem_dualAnnihilator (I : Ideal (MvPolynomial σ R)) (m : ℕ)
    (ℓ : Module.Dual R (GradedQuotient I m)) :
    ℓ.comp (mkGradedQuotient I m) ∈ (idealHomogeneousSubmodule I m).dualAnnihilator :=
  (dualGradedQuotientEquivAnnihilator I m ℓ).property

/-- The symmetric $R$-bilinear form $B_\ell : S_1 \times S_1 \to R$ sending $(f, g)$ to
$\ell([f g])$ for $\ell \in R_2^*$. -/
noncomputable def quotientInducedBilin {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    LinearMap.BilinForm R (homogeneousSubmodule σ R 1) :=
  inducedBilin (ℓ.comp (mkGradedQuotient I 2))

theorem quotientInducedBilin_def {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    quotientInducedBilin ℓ = inducedBilin (ℓ.comp (mkGradedQuotient I 2)) := rfl

@[simp, grind =] theorem quotientInducedBilin_apply {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) (f g : homogeneousSubmodule σ R 1) :
    quotientInducedBilin ℓ f g = ℓ (mkGradedQuotient I 2 (homogeneousMul 1 1 f g)) := rfl

theorem isSymm_quotientInducedBilin {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) : (quotientInducedBilin ℓ).IsSymm :=
  isSymm_inducedBilin (ℓ.comp (mkGradedQuotient I 2))

/-- The quadratic form $\varphi_\ell : S_1 \to R$ induced by $\ell \in R_2^*$, sending $f \in S_1$
to $\ell([f^2])$. -/
noncomputable def quotientInducedQuad {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    QuadraticForm R (homogeneousSubmodule σ R 1) :=
  inducedQuad (ℓ.comp (mkGradedQuotient I 2))

theorem quotientInducedQuad_def {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    quotientInducedQuad ℓ = inducedQuad (ℓ.comp (mkGradedQuotient I 2)) := rfl

@[simp, grind =] theorem quotientInducedQuad_apply {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) (f : homogeneousSubmodule σ R 1) :
    quotientInducedQuad ℓ f = ℓ (mkGradedQuotient I 2 (homogeneousMul 1 1 f f)) := rfl

@[simp] theorem quotientInducedQuad_neg {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    quotientInducedQuad (-ℓ) = -quotientInducedQuad ℓ := by ext; simp

/-- The bilinear kernel $\ker(\varphi_\ell) := \ker(B_\ell) \subseteq S_1$ of $\ell \in R_2^*$. -/
noncomputable def quotientQuadKer {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    Submodule R (homogeneousSubmodule σ R 1) := bilinKer (ℓ.comp (mkGradedQuotient I 2))

theorem quotientQuadKer_def {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    quotientQuadKer ℓ = bilinKer (ℓ.comp (mkGradedQuotient I 2)) := rfl

@[simp, grind =] theorem mem_quotientQuadKer_iff {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) (f : homogeneousSubmodule σ R 1) :
    f ∈ quotientQuadKer ℓ ↔
      ∀ g : homogeneousSubmodule σ R 1,
        ℓ (mkGradedQuotient I 2 (homogeneousMul 1 1 f g)) = 0 :=
  mem_bilinKer_iff (ℓ.comp (mkGradedQuotient I 2)) f

/-- The associated $\sigma \times \sigma$ symmetric matrix $M_I(\ell) := M(\ell \circ \eta_2)$ of
$\ell \in R_2^*$, packaged as an $R$-linear map. -/
noncomputable def quotientAssociatedMatrix (I : Ideal (MvPolynomial σ R)) :
    Module.Dual R (GradedQuotient I 2) →ₗ[R] Matrix σ σ R :=
  associatedMatrix.comp (mkGradedQuotient I 2).dualMap

theorem quotientAssociatedMatrix_def (I : Ideal (MvPolynomial σ R)) :
    quotientAssociatedMatrix I = associatedMatrix.comp (mkGradedQuotient I 2).dualMap := rfl

@[simp, grind =] theorem quotientAssociatedMatrix_apply (I : Ideal (MvPolynomial σ R))
    (ℓ : Module.Dual R (GradedQuotient I 2)) (i j : σ) :
    quotientAssociatedMatrix I ℓ i j = ℓ (mkGradedQuotient I 2 (homogeneousVarPair i j)) := rfl

theorem associatedMatrix_comp_mkGradedQuotient (I : Ideal (MvPolynomial σ R))
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    associatedMatrix (ℓ.comp (mkGradedQuotient I 2)) = quotientAssociatedMatrix I ℓ := rfl

/-- For every $\ell \in R_2^*$, the associated matrix $M_I(\ell)$ is symmetric. -/
theorem isSymm_quotientAssociatedMatrix (I : Ideal (MvPolynomial σ R))
    (ℓ : Module.Dual R (GradedQuotient I 2)) : (quotientAssociatedMatrix I ℓ).IsSymm :=
  isSymm_associatedMatrix (ℓ.comp (mkGradedQuotient I 2))

/-- The symmetric $R$-bilinear form $\bar{B}_\ell : R_1 \times R_1 \to R$ on `GradedQuotient I 1`
sending $([f], [g])$ to $\ell([f g])$. -/
noncomputable def gradedQuotientBilin {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) : LinearMap.BilinForm R (GradedQuotient I 1) :=
  LinearMap.compr₂ (gradedQuotientMul I 1 1) ℓ

theorem gradedQuotientBilin_def {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    gradedQuotientBilin ℓ = LinearMap.compr₂ (gradedQuotientMul I 1 1) ℓ := rfl

@[simp, grind =] theorem gradedQuotientBilin_apply {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) (p q : GradedQuotient I 1) :
    gradedQuotientBilin ℓ p q = ℓ (gradedQuotientMul I 1 1 p q) := rfl

theorem isSymm_gradedQuotientBilin {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) : (gradedQuotientBilin ℓ).IsSymm where
  eq p q := by
    rw [gradedQuotientBilin_apply, gradedQuotientBilin_apply, gradedQuotientMul_one_one_comm]

/-- The quotient quadratic form $\bar{\varphi}_\ell : R_1 \to R$ on `GradedQuotient I 1` induced by
$\ell \in R_2^*$, sending $[f] \in R_1$ to $\ell([f^2])$. -/
noncomputable def gradedQuotientQuad {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) : QuadraticForm R (GradedQuotient I 1) :=
  (gradedQuotientBilin ℓ).toQuadraticMap

theorem gradedQuotientQuad_def {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    gradedQuotientQuad ℓ = (gradedQuotientBilin ℓ).toQuadraticMap := rfl

@[simp, grind =] theorem gradedQuotientQuad_apply {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) (p : GradedQuotient I 1) :
    gradedQuotientQuad ℓ p = ℓ (gradedQuotientMul I 1 1 p p) := rfl

@[grind =] theorem gradedQuotientQuad_mk {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) (f : homogeneousSubmodule σ R 1) :
    gradedQuotientQuad ℓ (mkGradedQuotient I 1 f) = quotientInducedQuad ℓ f := by
  rw [gradedQuotientQuad_apply, gradedQuotientMul_mk, quotientInducedQuad_apply]

@[simp] theorem gradedQuotientQuad_comp_mkGradedQuotient {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    (gradedQuotientQuad ℓ).comp (mkGradedQuotient I 1) = quotientInducedQuad ℓ :=
  QuadraticMap.ext (gradedQuotientQuad_mk ℓ)

@[simp] theorem gradedQuotientQuad_neg {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    gradedQuotientQuad (-ℓ) = -gradedQuotientQuad ℓ := by ext; simp

end InducedForms

section CoordinateAndInjectivity

section ArbitraryIndex
variable {σ R : Type*} [CommRing R]

/-- Injectivity of $\psi \mapsto M(\psi)$ over any variable index set $\sigma$ and commutative ring
$R$: every functional in $S_2^*$ is uniquely determined by its values on $X_i X_j$. -/
theorem associatedMatrix_injective :
    Function.Injective (associatedMatrix (σ := σ) (R := R)) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ψ hψ; ext f
  rw [LinearMap.zero_apply, ← (TauCeti.homogeneousMonomialBasis 2).linearCombination_repr f,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  suffices ψ (TauCeti.homogeneousMonomialBasis 2 m) = 0 by rw [this, mul_zero]
  have hmdeg : ∑ x ∈ m.val.support, m.val x = 2 := by
    simpa [Finsupp.degree_apply, Finsupp.sum] using m.property
  obtain ⟨i, hi⟩ : m.val.support.Nonempty := by
    by_contra h; simp [Finset.not_nonempty_iff_eq_empty.mp h] at hmdeg
  have hipos : 1 ≤ m.val i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  let m' : σ →₀ ℕ := m.val - Finsupp.single i 1
  have hadd : m.val = m' + Finsupp.single i 1 := by
    ext k; simp only [m', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hk : k = i
    · subst hk; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hk]; omega
  have hm'_deg : m'.sum (fun _ n ↦ n) = 1 := by
    have hd1 : m.val.degree = m'.degree + (Finsupp.single i (1 : ℕ)).degree := by rw [hadd, map_add]
    have hs1 : (Finsupp.single i (1 : ℕ)).degree = 1 := by simp [Finsupp.degree_apply]
    have hm2 : m.val.degree = 2 := m.property
    simpa [Finsupp.degree_apply, Finsupp.sum] using (by omega : m'.degree = 1)
  obtain ⟨j, hm'_eq⟩ := (Finsupp.sum_eq_one_iff m').mp hm'_deg
  have hpair : TauCeti.homogeneousMonomialBasis (R := R) 2 m = homogeneousVarPair i j := by
    apply Subtype.ext
    rw [TauCeti.coe_homogeneousMonomialBasis, coe_homogeneousVarPair, hadd, hm'_eq, add_comm, X, X,
      monomial_mul_monomial, one_mul]
  rw [hpair, ← associatedMatrix_apply, LinearMap.mem_ker.mp hψ]; rfl

@[simp] theorem associatedMatrix_eq_iff (ψ₁ ψ₂ : Module.Dual R (homogeneousSubmodule σ R 2)) :
    associatedMatrix ψ₁ = associatedMatrix ψ₂ ↔ ψ₁ = ψ₂ := associatedMatrix_injective.eq_iff

/-- Injectivity of $\ell \mapsto M_I(\ell)$ over any variable index set $\sigma$ and commutative
ring $R$. -/
theorem quotientAssociatedMatrix_injective (I : Ideal (MvPolynomial σ R)) :
    Function.Injective (quotientAssociatedMatrix I) := fun ℓ₁ ℓ₂ h ↦
  LinearMap.ext fun q ↦ by
    obtain ⟨f, rfl⟩ := mkGradedQuotient_surjective I 2 q
    exact LinearMap.congr_fun (associatedMatrix_injective h) f

@[simp] theorem quotientAssociatedMatrix_eq_iff (I : Ideal (MvPolynomial σ R))
    (ℓ₁ ℓ₂ : Module.Dual R (GradedQuotient I 2)) :
    quotientAssociatedMatrix I ℓ₁ = quotientAssociatedMatrix I ℓ₂ ↔ ℓ₁ = ℓ₂ :=
  (quotientAssociatedMatrix_injective I).eq_iff

end ArbitraryIndex

section OneBasisCoeffs

/-- Coordinates of a degree-$1$ homogeneous polynomial in `TauCeti.homogeneousSubmoduleOneBasis`
equal its degree-$1$ variable coefficients. -/
@[simp, grind =]
theorem homogeneousSubmoduleOneBasis_repr_apply {σ R : Type*} [CommSemiring R]
    (f : homogeneousSubmodule σ R 1) (i : σ) :
    (TauCeti.homogeneousSubmoduleOneBasis (σ := σ) (R := R)).repr f i =
      f.val.coeff (Finsupp.single i 1) := by
  classical
  have h := congrArg (fun p : homogeneousSubmodule σ R 1 ↦ p.val.coeff (Finsupp.single i 1))
    (TauCeti.homogeneousSubmoduleOneBasis.linearCombination_repr f)
  have h' : (if (TauCeti.homogeneousSubmoduleOneBasis.repr f) i = 0 then 0
      else (TauCeti.homogeneousSubmoduleOneBasis.repr f) i) = f.val.coeff (Finsupp.single i 1) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, coeff_sum,
      TauCeti.homogeneousSubmoduleOneBasis_apply, coeff_X,
      Finsupp.single_left_inj one_ne_zero] using h
  split_ifs at h' with hi
  · exact hi.trans h'
  · exact h'

theorem coe_homogeneousSubmoduleOneBasis_equivFun_symm {σ R : Type*} [CommSemiring R] [Fintype σ]
    (v : σ → R) :
    ((TauCeti.homogeneousSubmoduleOneBasis (σ := σ) (R := R)).equivFun.symm v :
        MvPolynomial σ R) = ∑ i : σ, v i • X i := by
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Submodule.coe_smul, TauCeti.homogeneousSubmoduleOneBasis_apply]

end OneBasisCoeffs

section FintypeIndex
variable {σ R : Type*} [CommRing R] [Fintype σ]

/-- Matrix bilinear evaluation identity:
$B_\psi(\sum_i v_i X_i, \sum_j w_j X_j) = v^{\mathsf{T}} M(\psi) w$. -/
theorem inducedBilin_homogeneousSubmoduleOneBasis_equivFun_symm
    (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) (v w : σ → R) :
    inducedBilin ψ (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v)
      (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm w) =
      v ⬝ᵥ (associatedMatrix ψ *ᵥ w) := by
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, inducedBilin_apply]
  have hmul : homogeneousMul 1 1 (∑ i : σ, v i • TauCeti.homogeneousSubmoduleOneBasis (R := R) i)
      (∑ j : σ, w j • TauCeti.homogeneousSubmoduleOneBasis (R := R) j) =
      ∑ i : σ, ∑ j : σ, (v i * w j) • homogeneousVarPair i j := by
    rw [map_sum (homogeneousMul 1 1), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, LinearMap.smul_apply,
      map_sum (homogeneousMul 1 1 (TauCeti.homogeneousSubmoduleOneBasis (R := R) i)),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [LinearMap.map_smul, smul_smul, homogeneousVarPair_def]
  rw [hmul, map_sum ψ, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum ψ, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [LinearMap.map_smul, smul_eq_mul, ← associatedMatrix_apply]; ring

/-- Matrix quadratic evaluation identity for $\Phi_\psi$:
$\Phi_\psi(\sum_i v_i X_i) = v^{\mathsf{T}} M(\psi) v$. -/
theorem inducedQuad_homogeneousSubmoduleOneBasis_equivFun_symm
    (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) (v : σ → R) :
    inducedQuad ψ (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v) =
      v ⬝ᵥ (associatedMatrix ψ *ᵥ v) :=
  inducedBilin_homogeneousSubmoduleOneBasis_equivFun_symm ψ v v

/-- Matrix evaluation identity for $\varphi_\ell$:
$\varphi_\ell(\sum_i v_i X_i) = v^{\mathsf{T}} M_I(\ell) v$. -/
theorem quotientInducedQuad_homogeneousSubmoduleOneBasis_equivFun_symm
    {I : Ideal (MvPolynomial σ R)} (ℓ : Module.Dual R (GradedQuotient I 2)) (v : σ → R) :
    quotientInducedQuad ℓ (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v) =
      v ⬝ᵥ (quotientAssociatedMatrix I ℓ *ᵥ v) :=
  inducedQuad_homogeneousSubmoduleOneBasis_equivFun_symm (ℓ.comp (mkGradedQuotient I 2)) v

/-- Matrix evaluation identity in terms of `Matrix.toQuadraticForm'`:
$\varphi_\ell(\sum_i v_i X_i) = M_I(\ell).\mathrm{toQuadraticForm}'(v)$. -/
theorem quotientInducedQuad_homogeneousSubmoduleOneBasis_equivFun_symm_eq_toQuadraticForm'
    [DecidableEq σ] {I : Ideal (MvPolynomial σ R)} (ℓ : Module.Dual R (GradedQuotient I 2))
    (v : σ → R) :
    quotientInducedQuad ℓ (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v) =
      (quotientAssociatedMatrix I ℓ).toQuadraticForm' v := by
  rw [quotientInducedQuad_homogeneousSubmoduleOneBasis_equivFun_symm, Matrix.toQuadraticForm'_apply]

theorem homogeneousSubmoduleOneBasis_equivFun_symm_mem_bilinKer_iff
    (ψ : Module.Dual R (homogeneousSubmodule σ R 2)) (v : σ → R) :
    TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v ∈ bilinKer ψ ↔
      associatedMatrix ψ *ᵥ v = 0 := by
  classical
  rw [mem_bilinKer_iff]
  refine ⟨fun hv ↦ funext fun i ↦ ?_, fun hv g ↦ ?_⟩
  · have hi := hv (TauCeti.homogeneousSubmoduleOneBasis i)
    have hsingle : (TauCeti.homogeneousSubmoduleOneBasis (σ := σ) (R := R)).equivFun.symm
        (Pi.single i 1) = TauCeti.homogeneousSubmoduleOneBasis i := by
      simp [Module.Basis.equivFun_symm_apply, Pi.single_apply]
    rwa [← inducedBilin_apply, inducedBilin_symm, ← hsingle,
      inducedBilin_homogeneousSubmoduleOneBasis_equivFun_symm, single_dotProduct, one_mul] at hi
  · obtain ⟨w, rfl⟩ := TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm.surjective g
    rw [← inducedBilin_apply, inducedBilin_symm,
      inducedBilin_homogeneousSubmoduleOneBasis_equivFun_symm, hv, dotProduct_zero]

/-- Canonical $R$-linear equivalence $\ker(M_I(\ell)) \simeq_R \ker(\varphi_\ell)$ induced by
`TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm`. -/
noncomputable def kerQuotientMatrixEquivQuadKer
    {I : Ideal (MvPolynomial σ R)} (ℓ : Module.Dual R (GradedQuotient I 2)) :
    LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin ≃ₗ[R] quotientQuadKer ℓ :=
  TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm.ofSubmodules
    (quotientAssociatedMatrix I ℓ).mulVecLin.ker (quotientQuadKer ℓ) (by
      ext f; rw [Submodule.mem_map, quotientQuadKer_def, ← associatedMatrix_comp_mkGradedQuotient]
      refine ⟨fun ⟨v, hv, hvf⟩ ↦
        hvf ▸ (homogeneousSubmoduleOneBasis_equivFun_symm_mem_bilinKer_iff _ v).mpr hv, fun hf ↦
        ⟨TauCeti.homogeneousSubmoduleOneBasis.equivFun f, ?_,
          TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm_apply_apply f⟩⟩
      rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply,
        ← homogeneousSubmoduleOneBasis_equivFun_symm_mem_bilinKer_iff,
        TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm_apply_apply])

@[simp, grind =] theorem coe_kerQuotientMatrixEquivQuadKer_apply
    {I : Ideal (MvPolynomial σ R)} (ℓ : Module.Dual R (GradedQuotient I 2))
    (v : LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin) :
    (kerQuotientMatrixEquivQuadKer ℓ v : homogeneousSubmodule σ R 1) =
      TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v.val := rfl

@[simp, grind =] theorem coe_kerQuotientMatrixEquivQuadKer_symm_apply
    {I : Ideal (MvPolynomial σ R)} (ℓ : Module.Dual R (GradedQuotient I 2))
    (f : quotientQuadKer ℓ) :
    ((kerQuotientMatrixEquivQuadKer ℓ).symm f : σ → R) =
      TauCeti.homogeneousSubmoduleOneBasis.equivFun f.val := rfl

end FintypeIndex

section CorankLocus
variable {σ K : Type*} [Field K]

/-- The corank-one locus $M(I) := \{\ell \in R_2^* \mid \dim_K \ker(\varphi_\ell) = 1\}$ of an ideal
$I \subseteq K[X_i : i \in \sigma]$ over a field $K$. -/
def corankOneLocus (I : Ideal (MvPolynomial σ K)) :
    Set (Module.Dual K (GradedQuotient I 2)) := {ℓ | Module.finrank K (quotientQuadKer ℓ) = 1}

theorem corankOneLocus_def (I : Ideal (MvPolynomial σ K)) :
    corankOneLocus I = {ℓ | Module.finrank K (quotientQuadKer ℓ) = 1} := rfl

@[simp, grind =] theorem mem_corankOneLocus_iff (I : Ideal (MvPolynomial σ K))
    (ℓ : Module.Dual K (GradedQuotient I 2)) :
    ℓ ∈ corankOneLocus I ↔ Module.finrank K (quotientQuadKer ℓ) = 1 := Iff.rfl

/-- Over a field $K$ and finite $\sigma$, $\dim_K \ker(\varphi_\ell) = \dim_K \ker(M_I(\ell))$. -/
theorem finrank_quotientQuadKer_eq_finrank_ker_matrix [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (ℓ : Module.Dual K (GradedQuotient I 2)) :
    Module.finrank K (quotientQuadKer ℓ) =
      Module.finrank K (LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin) :=
  (kerQuotientMatrixEquivQuadKer ℓ).symm.finrank_eq

/-- Characterization of `corankOneLocus I` via the matrix kernel $\ker(M_I(\ell))$. -/
theorem mem_corankOneLocus_iff_finrank_ker_matrix [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (ℓ : Module.Dual K (GradedQuotient I 2)) :
    ℓ ∈ corankOneLocus I ↔
      Module.finrank K (LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin) = 1 := by
  rw [mem_corankOneLocus_iff, finrank_quotientQuadKer_eq_finrank_ker_matrix]

end CorankLocus
end CoordinateAndInjectivity
end MvPolynomial

namespace Matrix
section JacobiDerivative
open scoped Matrix.Norms.Elementwise

section EntryCLM
variable {𝕜 n : Type*} [NontriviallyNormedField 𝕜]

/-- Continuous $\mathbb{K}$-linear coordinate projection $M \mapsto M_{i, j}$ on
$\mathrm{Mat}_{n \times n}(\mathbb{K})$ equipped with the elementwise supremum norm. -/
noncomputable def entryCLM (i j : n) : Matrix n n 𝕜 →L[𝕜] 𝕜 :=
  (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : n ↦ 𝕜) j).comp
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : n ↦ (n → 𝕜)) i)

theorem entryCLM_def (i j : n) :
    entryCLM (𝕜 := 𝕜) i j =
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : n ↦ 𝕜) j).comp
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : n ↦ (n → 𝕜)) i) := rfl

@[simp, grind =] theorem entryCLM_apply (i j : n) (M : Matrix n n 𝕜) : entryCLM i j M = M i j := rfl
end EntryCLM

section JacobiCLM
variable {𝕜 n : Type*} [NontriviallyNormedField 𝕜] [Fintype n] [DecidableEq n]

/-- Jacobi's continuous $\mathbb{K}$-linear functional $H \mapsto \mathrm{tr}(\mathrm{adj}(A) H) =
\sum_{i, j} \mathrm{adj}(A)_{j, i} H_{i, j}$ representing the Fréchet derivative of `Matrix.det` at
$A \in \mathrm{Mat}_{n \times n}(\mathbb{K})$ under the elementwise supremum norm. -/
noncomputable def jacobiDetCLM (A : Matrix n n 𝕜) : Matrix n n 𝕜 →L[𝕜] 𝕜 :=
  ∑ i : n, ∑ j : n, A.adjugate j i • entryCLM i j

theorem jacobiDetCLM_def (A : Matrix n n 𝕜) :
    jacobiDetCLM A = ∑ i : n, ∑ j : n, A.adjugate j i • entryCLM i j := rfl

/-- Double-sum evaluation formula for `Matrix.jacobiDetCLM`. -/
theorem jacobiDetCLM_apply_eq_sum (A H : Matrix n n 𝕜) :
    jacobiDetCLM A H = ∑ i : n, ∑ j : n, A.adjugate j i * H i j := by
  simp [jacobiDetCLM_def, _root_.sum_apply, _root_.smul_apply]

/-- Trace evaluation formula for `Matrix.jacobiDetCLM`. -/
@[simp, grind =] theorem jacobiDetCLM_apply (A H : Matrix n n 𝕜) :
    jacobiDetCLM A H = (A.adjugate * H).trace := by
  rw [jacobiDetCLM_apply_eq_sum, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diag_apply, Matrix.mul_apply]

/-- **Jacobi's determinant derivative formula in the supremum norm.** Over any nontrivially normed
field $\mathbb{K}$ and finite index set $n$, equipping $\mathrm{Mat}_{n \times n}(\mathbb{K})$ with
the elementwise supremum norm (`Matrix.Norms.Elementwise`), `Matrix.det` is strictly Fréchet
differentiable at every matrix $A$ with derivative `jacobiDetCLM A`. -/
theorem hasStrictFDerivAt_det_elementwise (A : Matrix n n 𝕜) :
    HasStrictFDerivAt (Matrix.det : Matrix n n 𝕜 → 𝕜) (jacobiDetCLM A) A := by
  have hentry : ∀ i j : n,
      HasStrictFDerivAt (fun M : Matrix n n 𝕜 ↦ M i j) (entryCLM i j) A :=
    fun i j ↦ (entryCLM (𝕜 := 𝕜) i j).hasStrictFDerivAt
  have hterm : ∀ σ : Equiv.Perm n,
      HasStrictFDerivAt (fun M : Matrix n n 𝕜 ↦ Equiv.Perm.sign σ • ∏ j : n, M (σ j) j)
        (Equiv.Perm.sign σ • ∑ j : n, (∏ k ∈ Finset.univ.erase j, A (σ k) k) •
          entryCLM (σ j) j) A := fun σ ↦
    (HasStrictFDerivAt.finsetProd (g := fun (j : n) (M : Matrix n n 𝕜) ↦ M (σ j) j)
      fun j _ ↦ hentry (σ j) j).const_smul (Equiv.Perm.sign σ : ℤ)
  have hsum := HasStrictFDerivAt.sum (𝕜 := 𝕜) (E := Matrix n n 𝕜) (F := 𝕜)
    (u := (Finset.univ : Finset (Equiv.Perm n)))
    (A := fun (σ : Equiv.Perm n) (M : Matrix n n 𝕜) ↦ Equiv.Perm.sign σ • ∏ j : n, M (σ j) j)
    (A' := fun σ : Equiv.Perm n ↦ Equiv.Perm.sign σ •
      ∑ j : n, (∏ k ∈ Finset.univ.erase j, A (σ k) k) • entryCLM (σ j) j)
    (x := A) fun σ _ ↦ hterm σ
  have hdet_fn : (∑ σ : Equiv.Perm n, fun M : Matrix n n 𝕜 ↦
      Equiv.Perm.sign σ • ∏ j : n, M (σ j) j) = Matrix.det := by
    ext M; rw [Finset.sum_apply, Matrix.det_apply]
  rw [hdet_fn] at hsum
  refine hsum.congr_fderiv (DFunLike.ext _ _ fun H ↦ ?_)
  have hrhs : jacobiDetCLM A H = (A.adjugate * H).trace := jacobiDetCLM_apply A H
  have hlhs : (∑ σ : Equiv.Perm n,
      Equiv.Perm.sign σ • ∑ j : n, (∏ k ∈ Finset.univ.erase j, A (σ k) k) • entryCLM (σ j) j) H =
      ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ •
        ∑ j : n, (∏ k ∈ Finset.univ.erase j, A (σ k) k) * H (σ j) j := by
    simp [_root_.sum_apply, _root_.smul_apply]
  refine hlhs.trans (Eq.trans ?_ hrhs.symm)
  calc
    (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ •
      ∑ j : n, (∏ k ∈ Finset.univ.erase j, A (σ k) k) * H (σ j) j)
      = ∑ j : n, ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ •
          (H (σ j) j * ∏ k ∈ Finset.univ.erase j, A (σ k) k) := by
        rw [Finset.sum_congr rfl fun σ _ ↦ Finset.smul_sum, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
    _ = ∑ j : n, (A.updateCol j fun i ↦ H i j).det := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
        congr 1; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        exact congrArg₂ (· * ·) (by simp [Matrix.updateCol_self])
          (Finset.prod_congr rfl fun k hk ↦ by
            rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)])
    _ = (A.adjugate * H).trace := Matrix.sum_det_updateCol_eq_trace_adjugate_mul A H


end JacobiCLM
end JacobiDerivative

section CorankOneAdjugate
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Over a field $K$ and finite index set $n$, if $A \in \mathrm{Mat}_{n \times n}(K)$ is symmetric
with $\dim_K \ker(A) = 1$ and $v \in \ker(A) \setminus \{0\}$, then $\mathrm{adj}(A) =
c \, v v^{\mathsf{T}}$ for some unit $c \in K^\times$. -/
theorem IsSymm.exists_units_adjugate_eq_smul_vecMulVec_self {A : Matrix n n K}
    (hsymm : A.IsSymm) (hker : Module.finrank K (LinearMap.ker A.mulVecLin) = 1)
    {v : n → K} (hv_ker : v ∈ LinearMap.ker A.mulVecLin) (hv0 : v ≠ 0) :
    ∃ c : Kˣ, A.adjugate = (c : K) • vecMulVec v v := by
  have hbal := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, hker] at hbal
  obtain ⟨u, c₀, hu0, hc₀, hu_ker, hadj⟩ :=
    hsymm.exists_adjugate_eq_smul_vecMulVec_self hbal
  have hu_mem : u ∈ K ∙ v := by
    rw [← eq_span_singleton_of_mem_of_finrank_eq_one hker hv_ker hv0]; exact hu_ker
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu_mem
  have ht0 : t ≠ 0 := fun ht ↦ hu0 (by simp [ht])
  refine ⟨Units.mk0 (c₀ * (t * t)) (mul_ne_zero hc₀ (mul_ne_zero ht0 ht0)), ?_⟩
  rw [hadj]; ext i j
  simp only [Units.val_mk0, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Over a field $K$ and finite index set $n$, if $A \in \mathrm{Mat}_{n \times n}(K)$ is symmetric
with $\dim_K \ker(A) = 1$ and $v \in \ker(A) \setminus \{0\}$, then
$\mathrm{tr}(\mathrm{adj}(A) H) = 0 \iff v^{\mathsf{T}} H v = 0$ for every matrix
$H \in \mathrm{Mat}_{n \times n}(K)$. -/
theorem IsSymm.trace_adjugate_mul_eq_zero_iff {A : Matrix n n K}
    (hsymm : A.IsSymm) (hker : Module.finrank K (LinearMap.ker A.mulVecLin) = 1)
    {v : n → K} (hv_ker : v ∈ LinearMap.ker A.mulVecLin) (hv0 : v ≠ 0)
    (H : Matrix n n K) : (A.adjugate * H).trace = 0 ↔ v ⬝ᵥ (H *ᵥ v) = 0 := by
  obtain ⟨c, hadj⟩ := hsymm.exists_units_adjugate_eq_smul_vecMulVec_self hker hv_ker hv0
  have htr : (A.adjugate * H).trace = (c : K) * (v ⬝ᵥ (H *ᵥ v)) := by
    rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [htr, mul_eq_zero, or_iff_right c.ne_zero]

end CorankOneAdjugate
end Matrix

namespace MvPolynomial

section CorankOneTangentRing
variable {σ R : Type*} [CommRing R]

/-- The corank-one tangent subspace
$T_\ell M(I) := \{\lambda \in R_2^* \mid \forall g \in \ker(\varphi_\ell),\, \lambda([g^2]) = 0\}$
at $\ell \in R_2^*$. -/
noncomputable def corankOneTangentSubspace {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    Submodule R (Module.Dual R (GradedQuotient I 2)) where
  carrier := {μ | ∀ g ∈ quotientQuadKer ℓ, quotientInducedQuad μ g = 0}
  add_mem' {μ₁ μ₂} h₁ h₂ g hg := by
    have e₁ := h₁ g hg; have e₂ := h₂ g hg; simp_all
  zero_mem' _ _ := rfl
  smul_mem' c {μ} h g hg := by
    have e := h g hg; simp_all

theorem corankOneTangentSubspace_def {I : Ideal (MvPolynomial σ R)}
    (ℓ : Module.Dual R (GradedQuotient I 2)) :
    (corankOneTangentSubspace ℓ : Set (Module.Dual R (GradedQuotient I 2))) =
      {μ | ∀ g ∈ quotientQuadKer ℓ, quotientInducedQuad μ g = 0} := rfl

@[simp, grind =] theorem mem_corankOneTangentSubspace_iff {I : Ideal (MvPolynomial σ R)}
    (ℓ μ : Module.Dual R (GradedQuotient I 2)) :
    μ ∈ corankOneTangentSubspace ℓ ↔ ∀ g ∈ quotientQuadKer ℓ, quotientInducedQuad μ g = 0 := Iff.rfl

/-- The $R$-linear evaluation map $\Lambda_g : R_2^* \to (\sigma \to R)$ sending $\lambda \in R_2^*$
to $i \mapsto \lambda([g X_i])$ for $g \in S_1$. -/
noncomputable def linearMulEvalMap (I : Ideal (MvPolynomial σ R))
    (g : homogeneousSubmodule σ R 1) : Module.Dual R (GradedQuotient I 2) →ₗ[R] (σ → R) where
  toFun μ i :=
    μ (mkGradedQuotient I 2 (homogeneousMul 1 1 g (TauCeti.homogeneousSubmoduleOneBasis i)))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp, grind =] theorem linearMulEvalMap_apply (I : Ideal (MvPolynomial σ R))
    (g : homogeneousSubmodule σ R 1) (μ : Module.Dual R (GradedQuotient I 2)) (i : σ) :
    linearMulEvalMap I g μ i =
      μ (mkGradedQuotient I 2 (homogeneousMul 1 1 g (TauCeti.homogeneousSubmoduleOneBasis i))) :=
  rfl

theorem linearMulEvalMap_homogeneousSubmoduleOneBasis_equivFun_symm [Fintype σ]
    (I : Ideal (MvPolynomial σ R)) (v : σ → R) (μ : Module.Dual R (GradedQuotient I 2)) :
    linearMulEvalMap I (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v) μ =
      quotientAssociatedMatrix I μ *ᵥ v := by
  ext j
  rw [linearMulEvalMap_apply, Module.Basis.equivFun_symm_apply, Matrix.mulVec, dotProduct]
  have hmul : homogeneousMul 1 1 (∑ i : σ, v i • TauCeti.homogeneousSubmoduleOneBasis (R := R) i)
      (TauCeti.homogeneousSubmoduleOneBasis (R := R) j) =
      ∑ i : σ, v i • homogeneousVarPair (R := R) i j := by
    rw [map_sum (homogeneousMul 1 1), LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.map_smul, LinearMap.smul_apply, homogeneousVarPair_def]
  rw [hmul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, ← quotientAssociatedMatrix_apply,
      (isSymm_quotientAssociatedMatrix I μ).apply j i, mul_comm]

theorem dotProduct_linearMulEvalMap_homogeneousSubmoduleOneBasis_equivFun_symm [Fintype σ]
    (I : Ideal (MvPolynomial σ R)) (v : σ → R) (μ : Module.Dual R (GradedQuotient I 2)) :
    v ⬝ᵥ linearMulEvalMap I (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v) μ =
      quotientInducedQuad μ (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v) := by
  rw [linearMulEvalMap_homogeneousSubmoduleOneBasis_equivFun_symm,
    quotientInducedQuad_homogeneousSubmoduleOneBasis_equivFun_symm]

end CorankOneTangentRing

section CorankOneTangentField

private lemma mem_corankOneTangentSubspace_iff_of_span_eq {n K : Type*} [Field K]
    {I : Ideal (MvPolynomial n K)}
    {ℓ : Module.Dual K (GradedQuotient I 2)} {g₀ : homogeneousSubmodule n K 1}
    (hker : quotientQuadKer ℓ = K ∙ g₀) (μ : Module.Dual K (GradedQuotient I 2)) :
    μ ∈ corankOneTangentSubspace ℓ ↔
      μ (mkGradedQuotient I 2 (homogeneousMul 1 1 g₀ g₀)) = 0 := by
  rw [mem_corankOneTangentSubspace_iff, hker]
  refine ⟨fun h ↦ h g₀ (Submodule.mem_span_singleton_self g₀), fun h0 g hg ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hg
  rw [QuadraticMap.map_smul, quotientInducedQuad_apply, h0, smul_zero]

variable {n K : Type*} [Field K]

/-- **Tangent hyperplane dimension formula (additive form).** Over a field $K$ and finite variable
index set $n$, if $I \subseteq K[X_i : i \in n]$ contains no square $g^2$ of a nonzero linear form
$g \in S_1 \setminus \{0\}$, then $\dim_K T_\ell M(I) + 1 = \dim_K R_2$ for all $\ell \in M(I)$. -/
theorem finrank_corankOneTangentSubspace_add_one [Finite n] {I : Ideal (MvPolynomial n K)}
    (hno_sq : ∀ g : homogeneousSubmodule n K 1, g ≠ 0 → (g : MvPolynomial n K) ^ 2 ∉ I)
    {ℓ : Module.Dual K (GradedQuotient I 2)} (hℓ : ℓ ∈ corankOneLocus I) :
    Module.finrank K (corankOneTangentSubspace ℓ) + 1 =
      Module.finrank K (GradedQuotient I 2) := by
  rw [mem_corankOneLocus_iff] at hℓ
  obtain ⟨g₀, hg₀_mem, hg₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦
    zero_ne_one ((finrank_bot K (homogeneousSubmodule n K 1)).symm.trans (h ▸ hℓ))
  have hker_eq : quotientQuadKer ℓ = K ∙ g₀ :=
    eq_span_singleton_of_mem_of_finrank_eq_one hℓ hg₀_mem hg₀_ne
  let q₀ : GradedQuotient I 2 := mkGradedQuotient I 2 (homogeneousMul 1 1 g₀ g₀)
  have hq₀_ne : q₀ ≠ 0 := by
    rw [ne_eq, mkGradedQuotient_eq_zero_iff, coe_homogeneousMul_apply, ← sq]
    exact hno_sq g₀ hg₀_ne
  let τ : Module.Dual K (Module.Dual K (GradedQuotient I 2)) := Module.Dual.eval K _ q₀
  have hker_τ : corankOneTangentSubspace ℓ = LinearMap.ker τ :=
    Submodule.ext (mem_corankOneTangentSubspace_iff_of_span_eq hker_eq)
  have hsurj_τ : Function.Surjective τ := by
    have hinj_q₀ : LinearMap.ker (LinearMap.toSpanSingleton K (GradedQuotient I 2) q₀) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro c hc
      exact (smul_eq_zero.mp hc).resolve_right hq₀_ne
    obtain ⟨μ₀, hμ₀⟩ :=
      (LinearMap.toSpanSingleton K (GradedQuotient I 2) q₀).exists_leftInverse_of_injective hinj_q₀
    have hμ₀_one : μ₀ q₀ = 1 := by simpa using LinearMap.congr_fun hμ₀ 1
    exact fun c ↦ ⟨c • μ₀, by simp [τ, hμ₀_one]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker τ
  rwa [LinearMap.range_eq_top.mpr hsurj_τ, finrank_top, Module.finrank_self, ← hker_τ,
    Subspace.dual_finrank_eq, add_comm] at hrk

/-- **Tangent hyperplane dimension formula (subtractive form).** Under the hypotheses of
`finrank_corankOneTangentSubspace_add_one`, $\dim_K T_\ell M(I) = \dim_K R_2 - 1$. -/
theorem finrank_corankOneTangentSubspace [Finite n] {I : Ideal (MvPolynomial n K)}
    (hno_sq : ∀ g : homogeneousSubmodule n K 1, g ≠ 0 → (g : MvPolynomial n K) ^ 2 ∉ I)
    {ℓ : Module.Dual K (GradedQuotient I 2)} (hℓ : ℓ ∈ corankOneLocus I) :
    Module.finrank K (corankOneTangentSubspace ℓ) =
      Module.finrank K (GradedQuotient I 2) - 1 := by
  have h := finrank_corankOneTangentSubspace_add_one hno_sq hℓ; omega

/-- Surjectivity of $\Lambda_{g_0} : R_2^* \to (n \to K)$ when multiplication by $g_0 \in S_1$ has
trivial kernel modulo $I$ on $S_1$. -/
theorem surjective_linearMulEvalMap [Finite n] {I : Ideal (MvPolynomial n K)}
    {g₀ : homogeneousSubmodule n K 1}
    (hmul_inj : ∀ h : homogeneousSubmodule n K 1,
      (g₀ : MvPolynomial n K) * (h : MvPolynomial n K) ∈ I → h = 0) :
    Function.Surjective (linearMulEvalMap I g₀) := by
  classical
  cases nonempty_fintype n
  let e := (TauCeti.homogeneousSubmoduleOneBasis (σ := n) (R := K)).equivFun.symm
  let μ_g₀ : (n → K) →ₗ[K] GradedQuotient I 2 :=
    ((mkGradedQuotient I 2).comp (homogeneousMul 1 1 g₀)).comp e.toLinearMap
  have hker : LinearMap.ker μ_g₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    dsimp only [μ_g₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hu
    rw [mkGradedQuotient_eq_zero_iff, coe_homogeneousMul_apply] at hu
    exact e.injective (by simpa using hmul_inj (e u) hu)
  intro w
  let φ_w : Module.Dual K (n → K) :=
    { toFun u := w ⬝ᵥ u, map_add' u₁ u₂ := dotProduct_add w u₁ u₂,
      map_smul' c u := by simp [dotProduct_smul] }
  obtain ⟨π, hπ⟩ := μ_g₀.exists_leftInverse_of_injective hker
  refine ⟨φ_w.comp π, funext fun i ↦ ?_⟩
  have hsingle : e (Pi.single i 1) = TauCeti.homogeneousSubmoduleOneBasis i := by
    simp [e, Module.Basis.equivFun_symm_apply, Pi.single_apply]
  have hπi : π (mkGradedQuotient I 2
      (homogeneousMul 1 1 g₀ (TauCeti.homogeneousSubmoduleOneBasis i))) = Pi.single i 1 := by
    simpa [μ_g₀, hsingle] using LinearMap.congr_fun hπ (Pi.single i 1)
  rw [linearMulEvalMap_apply, LinearMap.comp_apply, hπi]; simp [φ_w]

theorem quotientQuadKer_eq_span_homogeneousSubmoduleOneBasis_equivFun_symm [Fintype n]
    {I : Ideal (MvPolynomial n K)} {ℓ : Module.Dual K (GradedQuotient I 2)}
    (hℓ : ℓ ∈ corankOneLocus I) {v : n → K}
    (hv_ker : v ∈ LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin) (hv0 : v ≠ 0) :
    quotientQuadKer ℓ = K ∙ TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v := by
  have hspan_v : LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin = K ∙ v :=
    eq_span_singleton_of_mem_of_finrank_eq_one
      ((mem_corankOneLocus_iff_finrank_ker_matrix I ℓ).mp hℓ) hv_ker hv0
  ext g; obtain ⟨u, rfl⟩ := TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm.surjective g
  rw [quotientQuadKer_def, homogeneousSubmoduleOneBasis_equivFun_symm_mem_bilinKer_iff,
    associatedMatrix_comp_mkGradedQuotient I ℓ, ← Matrix.mulVecLin_apply, ← LinearMap.mem_ker,
    hspan_v, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc, map_smul]⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm.injective
      (by rw [map_smul, hc])⟩⟩

/-- **Tangent hyperplane surjectivity onto $v^\perp$ (set-image form).** Suppose every product
$g h \in I$ with $g, h \in S_1$ and $g \ne 0$ forces $h = 0$. Then for every $\ell \in M(I)$, every
nonzero kernel vector $v \in \ker(M_I(\ell)) \setminus \{0\}$, and $g_0 = \sum_i v_i X_i$, the map
$\lambda \mapsto (\lambda([g_0 X_i]))_{i \in n}$ carries $T_\ell M(I)$ onto
$\{w : n \to K \mid v \cdot w = 0\}$. -/
theorem image_corankOneTangentSubspace_linearMulEvalMap [Fintype n]
    {I : Ideal (MvPolynomial n K)}
    (hmul_zero : ∀ g h : homogeneousSubmodule n K 1,
      g ≠ 0 → (g : MvPolynomial n K) * (h : MvPolynomial n K) ∈ I → h = 0)
    {ℓ : Module.Dual K (GradedQuotient I 2)} (hℓ : ℓ ∈ corankOneLocus I)
    {v : n → K} (hv_ker : v ∈ LinearMap.ker (quotientAssociatedMatrix I ℓ).mulVecLin)
    (hv0 : v ≠ 0) :
    linearMulEvalMap I (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v) ''
        (corankOneTangentSubspace ℓ : Set _) =
      {w : n → K | v ⬝ᵥ w = 0} := by
  have hg₀_ne : TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v ≠
      (0 : homogeneousSubmodule n K 1) :=
    fun h0 ↦ hv0 (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm.injective
      (h0.trans (map_zero _).symm))
  have hker := quotientQuadKer_eq_span_homogeneousSubmoduleOneBasis_equivFun_symm hℓ hv_ker hv0
  ext w; refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨μ, hμ, rfl⟩
    rw [Set.mem_ofPred_eq,
      dotProduct_linearMulEvalMap_homogeneousSubmoduleOneBasis_equivFun_symm]
    exact hμ (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v)
      (hker ▸ Submodule.mem_span_singleton_self _)
  · obtain ⟨μ, rfl⟩ := surjective_linearMulEvalMap
      (hmul_zero (TauCeti.homogeneousSubmoduleOneBasis.equivFun.symm v) · hg₀_ne) w
    refine ⟨μ, ?_, rfl⟩
    rwa [SetLike.mem_coe, mem_corankOneTangentSubspace_iff_of_span_eq hker,
      ← quotientInducedQuad_apply,
      ← dotProduct_linearMulEvalMap_homogeneousSubmoduleOneBasis_equivFun_symm]

end CorankOneTangentField

section Witnesses
variable (K : Type*) [Field K]

private noncomputable def finTwoFirstSqFunctional :
    Module.Dual K (GradedQuotient (⊥ : Ideal (MvPolynomial (Fin 2) K)) 2) :=
  (idealHomogeneousSubmodule (⊥ : Ideal (MvPolynomial (Fin 2) K)) 2).liftQ
    { toFun := fun f : homogeneousSubmodule (Fin 2) K 2 ↦ eval ![1, 0] f.val
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp }
    fun f hf ↦ by
      rw [mem_idealHomogeneousSubmodule_iff, Ideal.mem_bot] at hf; simp [hf]

/-- Positive non-vacuity witness on $K[X_0, X_1]$: the point evaluation $f \mapsto f(1, 0)$ on the
zero ideal $\bot$ belongs to `corankOneLocus`. -/
theorem exists_mem_corankOneLocus :
    ∃ ℓ : Module.Dual K (GradedQuotient (⊥ : Ideal (MvPolynomial (Fin 2) K)) 2),
      ℓ ∈ corankOneLocus (⊥ : Ideal (MvPolynomial (Fin 2) K)) := by
  refine ⟨finTwoFirstSqFunctional K, ?_⟩
  rw [mem_corankOneLocus_iff_finrank_ker_matrix]
  let E₀₀ : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hmat : quotientAssociatedMatrix (⊥ : Ideal (MvPolynomial (Fin 2) K))
      (finTwoFirstSqFunctional K) = E₀₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [E₀₀, finTwoFirstSqFunctional, quotientAssociatedMatrix_apply, mkGradedQuotient_def]
  rw [hmat]
  have hker : LinearMap.ker E₀₀.mulVecLin = K ∙ (![0, 1] : Fin 2 → K) := by
    ext v; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    refine ⟨fun hv ↦ ⟨v 1, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · have hv0 : v 0 = 0 := by simpa [E₀₀, Matrix.mulVec, dotProduct] using congr_fun hv 0
      ext k; fin_cases k <;> simp [hv0]
    · subst hc; ext k; fin_cases k <;> simp [E₀₀, Matrix.mulVec, dotProduct]
  rw [hker, finrank_span_singleton]
  exact fun h0 ↦ one_ne_zero (congr_fun h0 1)

/-- Negative non-tautology witness on $K[X_0, X_1]$: the zero functional on $K[X_0, X_1]_2$ does
not belong to `corankOneLocus` (its kernel has dimension $2$). -/
theorem exists_notMem_corankOneLocus :
    ∃ ℓ : Module.Dual K (GradedQuotient (⊥ : Ideal (MvPolynomial (Fin 2) K)) 2),
      ℓ ∉ corankOneLocus (⊥ : Ideal (MvPolynomial (Fin 2) K)) := by
  refine ⟨0, ?_⟩
  rw [mem_corankOneLocus_iff_finrank_ker_matrix, map_zero]
  have hker : LinearMap.ker (0 : Matrix (Fin 2) (Fin 2) K).mulVecLin = ⊤ := by ext; simp
  rw [hker, finrank_top, Module.finrank_pi, Fintype.card_fin]; decide

end Witnesses
end MvPolynomial
