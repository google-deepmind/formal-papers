module

public import PaperLib.RingTheory.DifferenceRing.Simple
public import PaperLib.Meta.Megatheorem
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Difference Picard–Vessiot Rings, Difference Galois Groups, and Existence over $C(x)$

This module develops the foundational definitions and structural API for difference Picard--Vessiot
theory over commutative difference rings, together with the classical existence criterion of
van der Put and Singer over $(C(x), x \mapsto x + 1)$:

- **Constant-preservation and fundamental matrices** (`RingHom.HasNoNewConstants`,
  `RingHom.IsDifferenceFundamentalMatrix`): predicates asserting that every $\sigma_R$-fixed
  element of $R$ comes from a $\sigma_F$-fixed constant of $F$, and that an invertible matrix
  $Z \in \mathrm{GL}_{\iota}(R)$ satisfies $\sigma_R(Z) = A Z$.
- **Difference Picard--Vessiot rings** (`RingHom.IsDifferencePicardVessiotRingFor`): a simple
  difference $F$-algebra $(R, \sigma_R)$ generated over $F$ by the entries of a fundamental matrix
  $Z$ and $\det(Z^{-1})$ with no new constants.
- **Difference Galois group and Galois representation** (`RingHom.DifferenceGal`,
  `RingHom.instGroupDifferenceGal`, `RingHom.differenceGalMatrix`,
  `RingHom.IsDifferencePicardVessiotRingFor.differenceGalHom`): the group
  $\mathrm{Aut}_{\sigma}(R/F)$ of $F$-algebra automorphisms of $R$ commuting with $\sigma_R$, and
  the injective group homomorphism $\tau \mapsto Z^{-1} \tau(Z)$ into $\mathrm{GL}_{\iota}(R)$
  whose values are fixed entrywise by $\sigma_R$.
- **Existence criterion of van der Put and Singer**
  (`RingHom.exists_differencePicardVessiotRingFor_of_no_proper_gauge`): over $K = C(x)$ with $C$
  algebraically closed of characteristic zero and $\sigma(f(x)) = f(x + 1)$, a matrix
  $A \in G(K)$ admits a Picard--Vessiot ring with Galois group $G(C)$ whenever no $K$-gauge
  transformation $\sigma(B) A B^{-1}$ ($B \in G(K)$) lands in a proper closed subgroup $H(K)$.
- **Base-case and sharpness witnesses under standard Lean axioms**
  (`RingHom.hasNoNewConstants_ratFunc_translationAut_one`,
  `RingHom.isDifferencePicardVessiotRingFor_ratFunc_one`,
  `RingHom.not_exists_surjective_gal_ratFunc_one_glOne`): elementary verification that $(K, \sigma)$
  itself is a Picard--Vessiot ring for $A = I_n$ with trivial Galois group and that $A = 1$ fails
  the no-proper-gauge criterion for $G = \mathrm{GL}_1$ and admits no Picard--Vessiot ring with
  surjective $\mathrm{GL}_1(C)$ Galois image.

## Main declarations

- `RingHom.HasNoNewConstants`, `RingHom.IsDifferenceFundamentalMatrix`,
  `RingHom.IsDifferencePicardVessiotRingFor`
- `RingHom.DifferenceGal`, `RingHom.instGroupDifferenceGal`, `RingHom.differenceGalMatrix`,
  `RingHom.map_differenceGalMatrix_eq_self`,
  `RingHom.IsDifferencePicardVessiotRingFor.differenceGalHom`,
  `RingHom.IsDifferencePicardVessiotRingFor.differenceGalHom_injective`
- `RingHom.exists_differencePicardVessiotRingFor_of_no_proper_gauge`
- `RingHom.hasNoNewConstants_ratFunc_translationAut_one`,
  `RingHom.isDifferencePicardVessiotRingFor_ratFunc_one`,
  `RingHom.not_exists_surjective_gal_ratFunc_one_glOne`

## References

* Ruyong Feng, *Inverse problem in difference Galois theory*, arXiv:2611.11397 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open CategoryTheory

namespace RingHom

section ConstantsAndMatrices

variable {F R : Type*}

/-- A difference algebra morphism $(F, \sigma_F) \to (R, \sigma_R)$ has *no new constants* if
every $\sigma_R$-fixed element of $R$ is the image of a $\sigma_F$-fixed element of $F$. -/
def HasNoNewConstants [CommSemiring F] [Semiring R] [Algebra F R]
    (σ_F : F →+* F) (σ_R : R →+* R) : Prop :=
  ∀ r : R, σ_R r = r → ∃ c : F, σ_F c = c ∧ algebraMap F R c = r

/-- Definitional equality for `RingHom.HasNoNewConstants`. -/
theorem hasNoNewConstants_def [CommSemiring F] [Semiring R] [Algebra F R]
    (σ_F : F →+* F) (σ_R : R →+* R) :
    HasNoNewConstants σ_F σ_R =
      ∀ r : R, σ_R r = r → ∃ c : F, σ_F c = c ∧ algebraMap F R c = r := by
  rfl

@[simp, grind =]
theorem hasNoNewConstants_iff [CommSemiring F] [Semiring R] [Algebra F R]
    {σ_F : F →+* F} {σ_R : R →+* R} :
    HasNoNewConstants σ_F σ_R ↔
      ∀ r : R, σ_R r = r → ∃ c : F, σ_F c = c ∧ algebraMap F R c = r := by
  exact Iff.rfl

section MatrixDef

variable {ι : Type*}

/-- An invertible matrix $Z \in \mathrm{GL}_{\iota}(R)$ is a *difference fundamental matrix* for
$A \in M_{\iota}(R)$ with respect to $\sigma_R : R \to R$ if $\sigma_R(Z) = A Z$. -/
def IsDifferenceFundamentalMatrix [Semiring R] [Fintype ι] [DecidableEq ι]
    (σ_R : R →+* R) (A : Matrix ι ι R) (Z : Matrix.GeneralLinearGroup ι R) : Prop :=
  (Z : Matrix ι ι R).map σ_R = A * (Z : Matrix ι ι R)

/-- Definitional equality for `RingHom.IsDifferenceFundamentalMatrix`. -/
theorem isDifferenceFundamentalMatrix_def [Semiring R] [Fintype ι] [DecidableEq ι]
    (σ_R : R →+* R) (A : Matrix ι ι R) (Z : Matrix.GeneralLinearGroup ι R) :
    σ_R.IsDifferenceFundamentalMatrix A Z =
      ((Z : Matrix ι ι R).map σ_R = A * (Z : Matrix ι ι R)) := by
  rfl

@[simp, grind =]
theorem isDifferenceFundamentalMatrix_iff [Semiring R] [Fintype ι] [DecidableEq ι]
    {σ_R : R →+* R} {A : Matrix ι ι R} {Z : Matrix.GeneralLinearGroup ι R} :
    σ_R.IsDifferenceFundamentalMatrix A Z ↔
      (Z : Matrix ι ι R).map σ_R = A * (Z : Matrix ι ι R) := by
  exact Iff.rfl

/-- A commutative difference $F$-algebra $(R, \sigma_R)$ with invertible matrix
$Z \in \mathrm{GL}_{\iota}(R)$ is a *difference Picard--Vessiot ring* for $\sigma(Y) = A Y$ over
$(F, \sigma_F)$ if $\sigma_R$ extends $\sigma_F$, $(R, \sigma_R)$ is a simple difference ring,
$Z$ is a fundamental matrix for $A$, $R$ is generated as an $F$-algebra by the entries of $Z$ and
$\det(Z^{-1})$, and $(R, \sigma_R)$ has no new constants over $(F, \sigma_F)$. -/
def IsDifferencePicardVessiotRingFor [CommRing F] [CommRing R] [Algebra F R]
    [Fintype ι] [DecidableEq ι]
    (σ_R : R →+* R) (σ_F : F →+* F) (A : Matrix ι ι F)
    (Z : Matrix.GeneralLinearGroup ι R) : Prop :=
  (∀ f : F, σ_R (algebraMap F R f) = algebraMap F R (σ_F f)) ∧
    σ_R.IsSimpleDifferenceRing ∧
    σ_R.IsDifferenceFundamentalMatrix (A.map (algebraMap F R)) Z ∧
    Algebra.adjoin F
      (Set.range (fun ij : ι × ι ↦ (Z : Matrix ι ι R) ij.1 ij.2) ∪
        {(↑Z⁻¹ : Matrix ι ι R).det}) = ⊤ ∧
    HasNoNewConstants σ_F σ_R

/-- Definitional equality for `RingHom.IsDifferencePicardVessiotRingFor`. -/
theorem isDifferencePicardVessiotRingFor_def [CommRing F] [CommRing R] [Algebra F R]
    [Fintype ι] [DecidableEq ι]
    (σ_R : R →+* R) (σ_F : F →+* F) (A : Matrix ι ι F)
    (Z : Matrix.GeneralLinearGroup ι R) :
    σ_R.IsDifferencePicardVessiotRingFor σ_F A Z =
      ((∀ f : F, σ_R (algebraMap F R f) = algebraMap F R (σ_F f)) ∧
        σ_R.IsSimpleDifferenceRing ∧
        σ_R.IsDifferenceFundamentalMatrix (A.map (algebraMap F R)) Z ∧
        Algebra.adjoin F
          (Set.range (fun ij : ι × ι ↦ (Z : Matrix ι ι R) ij.1 ij.2) ∪
            {(↑Z⁻¹ : Matrix ι ι R).det}) = ⊤ ∧
        HasNoNewConstants σ_F σ_R) := by
  rfl

@[simp, grind =]
theorem isDifferencePicardVessiotRingFor_iff [CommRing F] [CommRing R] [Algebra F R]
    [Fintype ι] [DecidableEq ι]
    {σ_R : R →+* R} {σ_F : F →+* F} {A : Matrix ι ι F}
    {Z : Matrix.GeneralLinearGroup ι R} :
    σ_R.IsDifferencePicardVessiotRingFor σ_F A Z ↔
      (∀ f : F, σ_R (algebraMap F R f) = algebraMap F R (σ_F f)) ∧
        σ_R.IsSimpleDifferenceRing ∧
        σ_R.IsDifferenceFundamentalMatrix (A.map (algebraMap F R)) Z ∧
        Algebra.adjoin F
          (Set.range (fun ij : ι × ι ↦ (Z : Matrix ι ι R) ij.1 ij.2) ∪
            {(↑Z⁻¹ : Matrix ι ι R).det}) = ⊤ ∧
        HasNoNewConstants σ_F σ_R := by
  exact Iff.rfl

section Projections

variable [CommRing F] [CommRing R] [Algebra F R] [Fintype ι] [DecidableEq ι]
  {σ_R : R →+* R} {σ_F : F →+* F} {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}

/-- In a difference Picard--Vessiot ring $(R, \sigma_R)$ over $(F, \sigma_F)$, $\sigma_R$ extends
$\sigma_F$. -/
theorem IsDifferencePicardVessiotRingFor.commutes
    (h : σ_R.IsDifferencePicardVessiotRingFor σ_F A Z) (f : F) :
    σ_R (algebraMap F R f) = algebraMap F R (σ_F f) :=
  (isDifferencePicardVessiotRingFor_iff.mp h).1 f

/-- Every difference Picard--Vessiot ring is a simple difference ring. -/
theorem IsDifferencePicardVessiotRingFor.isSimpleDifferenceRing
    (h : σ_R.IsDifferencePicardVessiotRingFor σ_F A Z) : σ_R.IsSimpleDifferenceRing :=
  (isDifferencePicardVessiotRingFor_iff.mp h).2.1

/-- The distinguished matrix $Z$ of a difference Picard--Vessiot ring is a fundamental matrix for
$A$. -/
theorem IsDifferencePicardVessiotRingFor.isDifferenceFundamentalMatrix
    (h : σ_R.IsDifferencePicardVessiotRingFor σ_F A Z) :
    σ_R.IsDifferenceFundamentalMatrix (A.map (algebraMap F R)) Z :=
  (isDifferencePicardVessiotRingFor_iff.mp h).2.2.1

/-- A difference Picard--Vessiot ring is generated over $F$ by the entries of $Z$ and
$\det(Z^{-1})$. -/
theorem IsDifferencePicardVessiotRingFor.adjoin_eq_top
    (h : σ_R.IsDifferencePicardVessiotRingFor σ_F A Z) :
    Algebra.adjoin F
      (Set.range (fun ij : ι × ι ↦ (Z : Matrix ι ι R) ij.1 ij.2) ∪
        {(↑Z⁻¹ : Matrix ι ι R).det}) = ⊤ :=
  (isDifferencePicardVessiotRingFor_iff.mp h).2.2.2.1

/-- A difference Picard--Vessiot ring has no new constants over the base difference ring. -/
theorem IsDifferencePicardVessiotRingFor.hasNoNewConstants
    (h : σ_R.IsDifferencePicardVessiotRingFor σ_F A Z) :
    HasNoNewConstants σ_F σ_R :=
  (isDifferencePicardVessiotRingFor_iff.mp h).2.2.2.2

end Projections

end MatrixDef

end ConstantsAndMatrices

section DifferenceGaloisGroup

variable {F R : Type*}

/-- An $F$-algebra isomorphism of $R$ commuting with $\sigma_R$ in the difference Galois group
$\mathrm{Aut}_{\sigma}(R/F)$. -/
@[ext]
structure DifferenceGal [CommRing F] [CommRing R] [Algebra F R]
    (σ_F : F →+* F) (σ_R : R →+* R) : Type _ where
  /-- The underlying $F$-algebra automorphism of $R$. -/
  toAlgEquiv : R ≃ₐ[F] R
  /-- Commutation with the difference endomorphism $\sigma_R$. -/
  commutes' : σ_R.comp (toAlgEquiv : R →+* R) = (toAlgEquiv : R →+* R).comp σ_R

/-- Definitional equality for `RingHom.DifferenceGal.commutes'`. -/
theorem DifferenceGal.commutes [CommRing F] [CommRing R] [Algebra F R]
    {σ_F : F →+* F} {σ_R : R →+* R} (τ : DifferenceGal σ_F σ_R) :
    σ_R.comp (τ.toAlgEquiv : R →+* R) = (τ.toAlgEquiv : R →+* R).comp σ_R :=
  τ.commutes'

@[simp]
theorem DifferenceGal.commutes_apply [CommRing F] [CommRing R] [Algebra F R]
    {σ_F : F →+* F} {σ_R : R →+* R} (τ : DifferenceGal σ_F σ_R) (r : R) :
    σ_R (τ.toAlgEquiv r) = τ.toAlgEquiv (σ_R r) :=
  RingHom.congr_fun τ.commutes r

section GalGroup

variable [CommRing F] [CommRing R] [Algebra F R] {σ_F : F →+* F} {σ_R : R →+* R}

instance instGroupDifferenceGal : Group (DifferenceGal σ_F σ_R) where
  one := ⟨1, by ext r; rfl⟩
  mul τ₁ τ₂ := ⟨τ₁.toAlgEquiv * τ₂.toAlgEquiv, by
    ext r
    change σ_R (τ₁.toAlgEquiv (τ₂.toAlgEquiv r)) = τ₁.toAlgEquiv (τ₂.toAlgEquiv (σ_R r))
    rw [τ₁.commutes_apply, τ₂.commutes_apply]⟩
  inv τ := ⟨τ.toAlgEquiv⁻¹, by
    ext r
    apply τ.toAlgEquiv.injective
    change τ.toAlgEquiv (σ_R (τ.toAlgEquiv.symm r)) = τ.toAlgEquiv (τ.toAlgEquiv.symm (σ_R r))
    rw [← τ.commutes_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]⟩
  mul_assoc a b c := by ext r; rfl
  one_mul a := by ext r; rfl
  mul_one a := by ext r; rfl
  inv_mul_cancel a := by
    ext r
    change a.toAlgEquiv.symm (a.toAlgEquiv r) = r
    exact a.toAlgEquiv.symm_apply_apply r

@[simp]
theorem differenceGal_one_toAlgEquiv :
    (1 : DifferenceGal σ_F σ_R).toAlgEquiv = 1 := by
  rfl

@[simp]
theorem differenceGal_mul_toAlgEquiv (τ₁ τ₂ : DifferenceGal σ_F σ_R) :
    (τ₁ * τ₂).toAlgEquiv = τ₁.toAlgEquiv * τ₂.toAlgEquiv := by
  rfl

@[simp]
theorem differenceGal_inv_toAlgEquiv (τ : DifferenceGal σ_F σ_R) :
    τ⁻¹.toAlgEquiv = τ.toAlgEquiv⁻¹ := by
  rfl

end GalGroup

section Cocycle

variable {ι : Type*} [CommRing F] [CommRing R] [Algebra F R] [Fintype ι] [DecidableEq ι]

/-- The cocycle matrix $Z^{-1} \tau(Z) \in \mathrm{GL}_{\iota}(R)$ attached to an $F$-algebra
automorphism $\tau$ of $R$ and a matrix $Z \in \mathrm{GL}_{\iota}(R)$. -/
def differenceGalMatrix (Z : Matrix.GeneralLinearGroup ι R) (τ : R ≃ₐ[F] R) :
    Matrix.GeneralLinearGroup ι R :=
  Z⁻¹ * Matrix.GeneralLinearGroup.map (τ : R →+* R) Z

/-- Definitional equality for `RingHom.differenceGalMatrix`. -/
theorem differenceGalMatrix_def (Z : Matrix.GeneralLinearGroup ι R) (τ : R ≃ₐ[F] R) :
    differenceGalMatrix Z τ = Z⁻¹ * Matrix.GeneralLinearGroup.map (τ : R →+* R) Z := by
  rfl

@[simp, grind =]
theorem coe_differenceGalMatrix (Z : Matrix.GeneralLinearGroup ι R) (τ : R ≃ₐ[F] R) :
    (differenceGalMatrix Z τ : Matrix ι ι R) =
      (↑Z⁻¹ : Matrix ι ι R) * (Z : Matrix ι ι R).map τ := by
  rfl

@[simp]
theorem differenceGalMatrix_one (Z : Matrix.GeneralLinearGroup ι R) :
    differenceGalMatrix Z (1 : R ≃ₐ[F] R) = 1 := by
  rw [differenceGalMatrix_def]
  have hmap : Matrix.GeneralLinearGroup.map ((1 : R ≃ₐ[F] R) : R →+* R) Z = Z := by
    ext i j
    simp
  rw [hmap, inv_mul_cancel]

private lemma coe_generalLinearGroup_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (g : Matrix.GeneralLinearGroup ι A) :
    (Matrix.GeneralLinearGroup.map f g : Matrix ι ι B) = (g : Matrix ι ι A).map f :=
  rfl

/-- For a fundamental matrix $Z$ of $\sigma(Y) = A Y$ over $F$ and
$\tau \in \mathrm{Aut}_\sigma(R/F)$, the cocycle matrix $Z^{-1} \tau(Z)$ is fixed entrywise by
$\sigma_R$. -/
theorem map_differenceGalMatrix_eq_self {σ_F : F →+* F} {σ_R : R →+* R}
    {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}
    (hZ : σ_R.IsDifferenceFundamentalMatrix (A.map (algebraMap F R)) Z)
    (τ : DifferenceGal σ_F σ_R) :
    Matrix.GeneralLinearGroup.map σ_R (differenceGalMatrix Z τ.toAlgEquiv) =
      differenceGalMatrix Z τ.toAlgEquiv := by
  have hA : (A.map (algebraMap F R)).map (τ.toAlgEquiv : R →+* R) = A.map (algebraMap F R) := by
    ext i j
    simp only [Matrix.map_apply, RingHom.coe_coe]
    exact τ.toAlgEquiv.commutes (A i j)
  have hZmat : (Z : Matrix ι ι R).map σ_R = A.map (algebraMap F R) * (Z : Matrix ι ι R) :=
    isDifferenceFundamentalMatrix_iff.mp hZ
  have hτZ : Matrix.GeneralLinearGroup.map σ_R
      (Matrix.GeneralLinearGroup.map (τ.toAlgEquiv : R →+* R) Z) =
      Matrix.GeneralLinearGroup.map σ_R Z * differenceGalMatrix Z τ.toAlgEquiv := by
    apply Units.ext
    rw [coe_generalLinearGroup_map, coe_generalLinearGroup_map, Matrix.GeneralLinearGroup.coe_mul,
      coe_generalLinearGroup_map, coe_differenceGalMatrix]
    have hcomm : ((Z : Matrix ι ι R).map (τ.toAlgEquiv : R →+* R)).map σ_R =
        ((Z : Matrix ι ι R).map σ_R).map (τ.toAlgEquiv : R →+* R) := by
      ext i j
      simp only [Matrix.map_apply, RingHom.coe_coe]
      exact τ.commutes_apply (Z i j)
    change ((Z : Matrix ι ι R).map (τ.toAlgEquiv : R →+* R)).map σ_R = _
    rw [hcomm, hZmat, Matrix.map_mul, hA, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Z : Matrix ι ι R), ← Matrix.GeneralLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
    rfl
  have hstep : Matrix.GeneralLinearGroup.map σ_R Z *
      Matrix.GeneralLinearGroup.map σ_R (differenceGalMatrix Z τ.toAlgEquiv) =
      Matrix.GeneralLinearGroup.map σ_R Z * differenceGalMatrix Z τ.toAlgEquiv := by
    rw [← map_mul, differenceGalMatrix_def, mul_inv_cancel_left]
    exact hτZ
  exact mul_left_cancel hstep

/-- Over a difference Picard--Vessiot ring, the cocycle matrix $Z^{-1} \tau(Z)$ is multiplicative
in $\tau \in \mathrm{Aut}_\sigma(R/F)$. -/
theorem IsDifferencePicardVessiotRingFor.differenceGalMatrix_mul
    {σ_F : F →+* F} {σ_R : R →+* R} {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}
    (hPV : σ_R.IsDifferencePicardVessiotRingFor σ_F A Z)
    (τ₁ τ₂ : DifferenceGal σ_F σ_R) :
    differenceGalMatrix Z (τ₁ * τ₂).toAlgEquiv =
      differenceGalMatrix Z τ₁.toAlgEquiv * differenceGalMatrix Z τ₂.toAlgEquiv := by
  have hfix : Matrix.GeneralLinearGroup.map σ_R (differenceGalMatrix Z τ₂.toAlgEquiv) =
      differenceGalMatrix Z τ₂.toAlgEquiv :=
    map_differenceGalMatrix_eq_self hPV.isDifferenceFundamentalMatrix τ₂
  have hτ₁_fix : Matrix.GeneralLinearGroup.map (τ₁.toAlgEquiv : R →+* R)
      (differenceGalMatrix Z τ₂.toAlgEquiv) = differenceGalMatrix Z τ₂.toAlgEquiv := by
    ext i j
    have hij : σ_R ((differenceGalMatrix Z τ₂.toAlgEquiv : Matrix ι ι R) i j) =
        (differenceGalMatrix Z τ₂.toAlgEquiv : Matrix ι ι R) i j := by
      simpa [Matrix.GeneralLinearGroup.map_apply] using
        congrArg (fun M : Matrix.GeneralLinearGroup ι R ↦ (M : Matrix ι ι R) i j) hfix
    obtain ⟨c, _, hc⟩ := hPV.hasNoNewConstants _ hij
    rw [Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe, ← hc, τ₁.toAlgEquiv.commutes]
  have hdecomp : Matrix.GeneralLinearGroup.map (τ₂.toAlgEquiv : R →+* R) Z =
      Z * differenceGalMatrix Z τ₂.toAlgEquiv := by
    rw [differenceGalMatrix_def, mul_inv_cancel_left]
  rw [differenceGalMatrix_def, differenceGal_mul_toAlgEquiv]
  have hcomp : Matrix.GeneralLinearGroup.map ((τ₁.toAlgEquiv * τ₂.toAlgEquiv : R ≃ₐ[F] R) :
      R →+* R) Z = Matrix.GeneralLinearGroup.map (τ₁.toAlgEquiv : R →+* R)
        (Matrix.GeneralLinearGroup.map (τ₂.toAlgEquiv : R →+* R) Z) := by
    ext i j
    simp [Matrix.GeneralLinearGroup.map_apply, AlgEquiv.mul_apply]
  rw [hcomp, hdecomp, map_mul, hτ₁_fix, ← mul_assoc, ← differenceGalMatrix_def]

/-- The group homomorphism $\mathrm{Aut}_\sigma(R/F) \to \mathrm{GL}_{\iota}(R)$ sending $\tau$
to the cocycle matrix $Z^{-1} \tau(Z)$. -/
def IsDifferencePicardVessiotRingFor.differenceGalHom
    {σ_F : F →+* F} {σ_R : R →+* R} {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}
    (hPV : σ_R.IsDifferencePicardVessiotRingFor σ_F A Z) :
    DifferenceGal σ_F σ_R →* Matrix.GeneralLinearGroup ι R where
  toFun τ := differenceGalMatrix Z τ.toAlgEquiv
  map_one' := by rw [differenceGal_one_toAlgEquiv, differenceGalMatrix_one]
  map_mul' := hPV.differenceGalMatrix_mul

@[simp]
theorem IsDifferencePicardVessiotRingFor.differenceGalHom_apply
    {σ_F : F →+* F} {σ_R : R →+* R} {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}
    (hPV : σ_R.IsDifferencePicardVessiotRingFor σ_F A Z) (τ : DifferenceGal σ_F σ_R) :
    hPV.differenceGalHom τ = differenceGalMatrix Z τ.toAlgEquiv := by
  rfl

/-- Because the entries of $Z$ and $\det(Z^{-1})$ generate $R$ over $F$, the cocycle
representation $\tau \mapsto Z^{-1} \tau(Z)$ on $\mathrm{Aut}_\sigma(R/F)$ is injective. -/
theorem IsDifferencePicardVessiotRingFor.differenceGalHom_injective
    {σ_F : F →+* F} {σ_R : R →+* R} {A : Matrix ι ι F} {Z : Matrix.GeneralLinearGroup ι R}
    (hPV : σ_R.IsDifferencePicardVessiotRingFor σ_F A Z) :
    Function.Injective hPV.differenceGalHom := by
  intro τ₁ τ₂ h
  simp only [IsDifferencePicardVessiotRingFor.differenceGalHom_apply,
    differenceGalMatrix_def] at h
  have hZ : Matrix.GeneralLinearGroup.map (τ₁.toAlgEquiv : R →+* R) Z =
      Matrix.GeneralLinearGroup.map (τ₂.toAlgEquiv : R →+* R) Z :=
    mul_left_cancel h
  have hinv : Matrix.GeneralLinearGroup.map (τ₁.toAlgEquiv : R →+* R) Z⁻¹ =
      Matrix.GeneralLinearGroup.map (τ₂.toAlgEquiv : R →+* R) Z⁻¹ := by
    rw [map_inv, map_inv, hZ]
  have hgen : ∀ x ∈
      (Set.range (fun ij : ι × ι ↦ (Z : Matrix ι ι R) ij.1 ij.2) ∪
        {(↑Z⁻¹ : Matrix ι ι R).det}),
      τ₁.toAlgEquiv x = τ₂.toAlgEquiv x := by
    rintro x (⟨⟨i, j⟩, rfl⟩ | hx)
    · have hij := congrArg (fun M : Matrix.GeneralLinearGroup ι R ↦ (M : Matrix ι ι R) i j) hZ
      simpa [Matrix.GeneralLinearGroup.map_apply] using hij
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      have hdet1 : τ₁.toAlgEquiv (↑Z⁻¹ : Matrix ι ι R).det =
          (Matrix.GeneralLinearGroup.map (τ₁.toAlgEquiv : R →+* R) Z⁻¹ : Matrix ι ι R).det := by
        rw [coe_generalLinearGroup_map]
        exact RingHom.map_det (τ₁.toAlgEquiv : R →+* R) (↑Z⁻¹ : Matrix ι ι R)
      have hdet2 : τ₂.toAlgEquiv (↑Z⁻¹ : Matrix ι ι R).det =
          (Matrix.GeneralLinearGroup.map (τ₂.toAlgEquiv : R →+* R) Z⁻¹ : Matrix ι ι R).det := by
        rw [coe_generalLinearGroup_map]
        exact RingHom.map_det (τ₂.toAlgEquiv : R →+* R) (↑Z⁻¹ : Matrix ι ι R)
      rw [hdet1, hdet2, hinv]
  have halg : τ₁.toAlgEquiv.toAlgHom = τ₂.toAlgEquiv.toAlgHom :=
    AlgHom.ext_of_adjoin_eq_top hPV.adjoin_eq_top hgen
  ext x
  exact AlgHom.congr_fun halg x

end Cocycle

end DifferenceGaloisGroup

section ExistenceCriterion

universe u

/-- **van der Put--Singer Picard--Vessiot Existence Criterion** (Proposition 1.21(3), p. 25):
over $K = C(x)$ with $C$ algebraically closed of characteristic zero and shift
$\sigma(f(x)) = f(x + 1)$, let $G \subseteq \mathrm{GL}_n$ be a linear algebraic group over $C$
cut out by a Hopf ideal $I$ and let $A \in G(K)$. If no $K$-gauge transformation
$\sigma(B) A B^{-1}$ with $B \in G(K)$ lies in $H(K)$ for any proper closed subgroup
$H \subsetneq G$ (corresponding to a Hopf ideal $I < J$), then $\sigma(Y) = A Y$ admits a
difference Picard--Vessiot ring $(R, \sigma_R, Z)$ over $(K, \sigma)$ with $Z \in G(R)$ and
difference Galois image $\tau \mapsto Z^{-1} \tau(Z)$ equal to $G(C) \subseteq \mathrm{GL}_n(R)$. -/
megatheorem exists_differencePicardVessiotRingFor_of_no_proper_gauge
    {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] (n : ℕ)
    (I : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n))
    (A : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
      (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)))
    (hno_gauge :
      ∀ (J : TauCeti.HopfIdeal C (TauCeti.GeneralLinear.coordinateHopfAlgebra C n)),
        I < J →
        ∀ B : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C (RatFunc C)),
          (TauCeti.GeneralLinear.pointsMulEquiv n).symm
            (Matrix.GeneralLinearGroup.map (TauCeti.RatFunc.translationAut (1 : C)).toRingHom
                (TauCeti.GeneralLinear.pointsMulEquiv n B.val) *
              TauCeti.GeneralLinear.pointsMulEquiv n A.val *
              (TauCeti.GeneralLinear.pointsMulEquiv n B.val)⁻¹) ∉
            TauCeti.CommHopfAlgCat.quotientPointsSubgroup
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) J
              (CommAlgCat.of C (RatFunc C))) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra (RatFunc C) R) (_ : Algebra C R)
      (_ : IsScalarTower C (RatFunc C) R) (σ_R : R →+* R)
      (Z : Matrix.GeneralLinearGroup (Fin n) R),
      σ_R.IsDifferencePicardVessiotRingFor (TauCeti.RatFunc.translationAut (1 : C)).toRingHom
          (TauCeti.GeneralLinear.pointsMulEquiv n A.val : Matrix (Fin n) (Fin n) (RatFunc C)) Z ∧
        (TauCeti.GeneralLinear.pointsMulEquiv n).symm Z ∈
          TauCeti.CommHopfAlgCat.quotientPointsSubgroup
            (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C R) ∧
        Set.range (fun τ : DifferenceGal (TauCeti.RatFunc.translationAut (1 : C)).toRingHom σ_R ↦
            differenceGalMatrix Z τ.toAlgEquiv) =
          Set.range (fun g : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C n) I (CommAlgCat.of C C) ↦
            Matrix.GeneralLinearGroup.map (algebraMap C R)
              (TauCeti.GeneralLinear.pointsMulEquiv n g.val))

end ExistenceCriterion

section Witnesses

private lemma translationAut_one_algebraMap {C : Type*} [Field C] (p : Polynomial C) :
    TauCeti.RatFunc.translationAut (1 : C) (algebraMap (Polynomial C) (RatFunc C) p) =
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.shiftEquiv C p) := by
  let φ₁ : Polynomial C →ₐ[C] RatFunc C :=
    (TauCeti.RatFunc.translationAut (1 : C)).toAlgHom.comp
      (IsScalarTower.toAlgHom C (Polynomial C) (RatFunc C))
  let φ₂ : Polynomial C →ₐ[C] RatFunc C :=
    (IsScalarTower.toAlgHom C (Polynomial C) (RatFunc C)).comp
      (Polynomial.aeval (Polynomial.X + 1 : Polynomial C))
  have hcomp : φ₁ = φ₂ := by
    apply Polynomial.algHom_ext
    simp [φ₁, φ₂, TauCeti.RatFunc.translationAut_X, Polynomial.aeval_X]
  simpa [φ₁, φ₂, Polynomial.shiftEquiv_def] using AlgHom.congr_fun hcomp p

private lemma shiftEquiv_eq_self_eq_C {C : Type*} [Field C] [CharZero C]
    {q : Polynomial C} (hq : Polynomial.shiftEquiv C q = q) :
    q = Polynomial.C (q.eval 0) := by
  have heval : ∀ k : ℕ, q.eval (k : C) = q.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← Polynomial.shiftEquiv_eval C q (k : C), hq, ih]
  have hinf : (Set.range (fun k : ℕ ↦ (k : C))).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hsub : q - Polynomial.C (q.eval 0) = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono ?_)
    rintro _ ⟨k, rfl⟩
    simp [Polynomial.IsRoot.def, heval k]
  exact sub_eq_zero.mp hsub

/-- Over a characteristic-zero field $C$, the rational function difference field
$(C(x), x \mapsto x + 1)$ has no new constants over $(C, \mathrm{id}_C)$: $C(x)^\sigma = C$. -/
theorem hasNoNewConstants_ratFunc_translationAut_one (C : Type*) [Field C] [CharZero C] :
    HasNoNewConstants (RingHom.id C) (TauCeti.RatFunc.translationAut (1 : C)).toRingHom := by
  intro r hr
  have hr' : TauCeti.RatFunc.translationAut (1 : C) r = r := hr
  have hdiv :
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.shiftEquiv C r.num) /
        algebraMap (Polynomial C) (RatFunc C) (Polynomial.shiftEquiv C r.denom) = r := by
    calc
      algebraMap (Polynomial C) (RatFunc C) (Polynomial.shiftEquiv C r.num) /
          algebraMap (Polynomial C) (RatFunc C) (Polynomial.shiftEquiv C r.denom)
        = TauCeti.RatFunc.translationAut (1 : C) (algebraMap (Polynomial C) (RatFunc C) r.num) /
            TauCeti.RatFunc.translationAut (1 : C)
              (algebraMap (Polynomial C) (RatFunc C) r.denom) := by
          rw [translationAut_one_algebraMap, translationAut_one_algebraMap]
      _ = TauCeti.RatFunc.translationAut (1 : C)
            (algebraMap (Polynomial C) (RatFunc C) r.num /
              algebraMap (Polynomial C) (RatFunc C) r.denom) := by
          rw [map_div₀]
      _ = TauCeti.RatFunc.translationAut (1 : C) r := by rw [RatFunc.num_div_denom]
      _ = r := hr'
  have hden_ne : Polynomial.shiftEquiv C r.denom ≠ 0 := by
    simpa using (Polynomial.shiftEquiv C).injective.ne r.denom_ne_zero
  have hcross : r.num * Polynomial.shiftEquiv C r.denom =
      Polynomial.shiftEquiv C r.num * r.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hden_ne).mpr hdiv.symm
  have hdvd : r.denom ∣ Polynomial.shiftEquiv C r.denom := by
    have hd : r.denom ∣ r.num * Polynomial.shiftEquiv C r.denom :=
      ⟨Polynomial.shiftEquiv C r.num, by rw [hcross, mul_comm]⟩
    exact (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_left hd
  obtain ⟨u, hu⟩ := hdvd
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hden_ne
    rw [hu, hu0, mul_zero]
  have hdeg_shift : (Polynomial.shiftEquiv C r.denom).natDegree = r.denom.natDegree := by
    rw [Polynomial.shiftEquiv_eq_taylor, Polynomial.natDegree_taylor]
  have hmonic_shift : (Polynomial.shiftEquiv C r.denom).Monic := by
    rw [Polynomial.shiftEquiv_eq_taylor, Polynomial.Monic, Polynomial.leadingCoeff,
      Polynomial.natDegree_taylor, Polynomial.coeff_taylor_natDegree]
    exact (RatFunc.monic_denom r).leadingCoeff
  have hdeg_u : u.natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul r.denom_ne_zero hu_ne
    rw [← hu, hdeg_shift] at hmul_deg
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg_u
  have hc_one : c = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [hmonic_shift.leadingCoeff, Polynomial.leadingCoeff_mul,
      (RatFunc.monic_denom r).leadingCoeff, one_mul, ← hc, Polynomial.leadingCoeff_C] at hlc
    exact hlc.symm
  have hden_eq : Polynomial.shiftEquiv C r.denom = r.denom := by
    rw [hu, ← hc, hc_one, map_one, mul_one]
  have hnum_eq : Polynomial.shiftEquiv C r.num = r.num := by
    have h1 : Polynomial.shiftEquiv C r.num * r.denom = r.num * r.denom := by
      simpa [hden_eq] using hcross.symm
    exact mul_right_cancel₀ r.denom_ne_zero h1
  have hnum_C := shiftEquiv_eq_self_eq_C hnum_eq
  have hden_C := shiftEquiv_eq_self_eq_C hden_eq
  have hr_eq : r = RatFunc.C (r.num.eval 0 / r.denom.eval 0) := by
    calc
      r = algebraMap (Polynomial C) (RatFunc C) r.num /
            algebraMap (Polynomial C) (RatFunc C) r.denom := (RatFunc.num_div_denom r).symm
      _ = algebraMap (Polynomial C) (RatFunc C) (Polynomial.C (r.num.eval 0)) /
            algebraMap (Polynomial C) (RatFunc C) (Polynomial.C (r.denom.eval 0)) := by
          conv_lhs => rw [hnum_C, hden_C]
      _ = RatFunc.C (r.num.eval 0 / r.denom.eval 0) := by
          rw [RatFunc.algebraMap_C, RatFunc.algebraMap_C, map_div₀]
  have hC : algebraMap C (RatFunc C) (r.num.eval 0 / r.denom.eval 0) = r := by
    rw [RatFunc.algebraMap_eq_C, ← hr_eq]
  exact ⟨r.num.eval 0 / r.denom.eval 0, rfl, hC⟩

/-- **Base-case witness (standard Lean axioms)**: over any field $C$,
$(K, \sigma) = (C(x), x \mapsto x + 1)$ is itself a difference Picard--Vessiot ring over
$(K, \sigma)$ for the identity matrix $1 \in M_n(K)$ with fundamental matrix $Z = 1$, and its
difference Galois group is trivial. -/
theorem isDifferencePicardVessiotRingFor_ratFunc_one (C : Type*) [Field C] (n : ℕ) :
    (TauCeti.RatFunc.translationAut (1 : C)).toRingHom.IsDifferencePicardVessiotRingFor
        (TauCeti.RatFunc.translationAut (1 : C)).toRingHom
        (1 : Matrix (Fin n) (Fin n) (RatFunc C)) 1 ∧
      Subsingleton (DifferenceGal
        (TauCeti.RatFunc.translationAut (1 : C)).toRingHom
        (TauCeti.RatFunc.translationAut (1 : C)).toRingHom) := by
  let σ : RatFunc C →+* RatFunc C := (TauCeti.RatFunc.translationAut (1 : C)).toRingHom
  refine ⟨⟨fun _ ↦ rfl, ⟨inferInstance, fun I _ ↦ Ideal.eq_bot_or_top I⟩, ?_, ?_, ?_⟩, ?_⟩
  · rw [isDifferenceFundamentalMatrix_iff]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.map_apply, hij]
  · rw [eq_top_iff]
    intro x _
    have hx : algebraMap (RatFunc C) (RatFunc C) x = x := rfl
    rw [← hx]
    exact Subalgebra.algebraMap_mem _ x
  · intro r hr
    exact ⟨r, hr, rfl⟩
  · refine ⟨fun τ₁ τ₂ ↦ ?_⟩
    ext x
    have h1 : τ₁.toAlgEquiv (algebraMap (RatFunc C) (RatFunc C) x) =
        algebraMap (RatFunc C) (RatFunc C) x := τ₁.toAlgEquiv.commutes x
    have h2 : τ₂.toAlgEquiv (algebraMap (RatFunc C) (RatFunc C) x) =
        algebraMap (RatFunc C) (RatFunc C) x := τ₂.toAlgEquiv.commutes x
    exact h1.trans h2.symm

/-- **Sharpness counterexample (standard Lean axioms)**: over any field $C$ of characteristic zero,
for $G = \mathrm{GL}_1$ ($I = \bot$) and $A = 1 \in \mathrm{GL}_1(C(x))$:
1. the no-proper-gauge hypothesis fails at the trivial subgroup $J = \ker(\varepsilon)$ and $B = 1$;
2. for every difference Picard--Vessiot ring $(R, \sigma_R, Z)$ of $\sigma(Y) = 1 \cdot Y$ over
   $(C(x), x \mapsto x + 1)$, the Galois image $Z^{-1} \tau(Z)$ is identically $1$, so the matrix
   $2 \cdot I_1 \in \mathrm{GL}_1(C)$ never lies in the image of $\tau \mapsto Z^{-1} \tau(Z)$. -/
theorem not_exists_surjective_gal_ratFunc_one_glOne (C : Type*) [Field C] [CharZero C] :
    (⊥ < TauCeti.HopfIdeal.augmentation C (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) ∧
      (TauCeti.GeneralLinear.pointsMulEquiv 1).symm
        (Matrix.GeneralLinearGroup.map (TauCeti.RatFunc.translationAut (1 : C)).toRingHom
            (TauCeti.GeneralLinear.pointsMulEquiv 1
              (1 : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
                (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) ⊥
                (CommAlgCat.of C (RatFunc C))).val) *
          TauCeti.GeneralLinear.pointsMulEquiv 1
            (1 : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) ⊥
              (CommAlgCat.of C (RatFunc C))).val *
          (TauCeti.GeneralLinear.pointsMulEquiv 1
            (1 : TauCeti.CommHopfAlgCat.quotientPointsSubgroup
              (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) ⊥
              (CommAlgCat.of C (RatFunc C))).val)⁻¹) ∈
        TauCeti.CommHopfAlgCat.quotientPointsSubgroup
          (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1)
          (TauCeti.HopfIdeal.augmentation C (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1))
          (CommAlgCat.of C (RatFunc C))) ∧
    ∀ (R : Type*) [CommRing R] [Algebra (RatFunc C) R] [Algebra C R]
      [IsScalarTower C (RatFunc C) R] (σ_R : R →+* R) (Z : Matrix.GeneralLinearGroup (Fin 1) R),
      σ_R.IsDifferencePicardVessiotRingFor (TauCeti.RatFunc.translationAut (1 : C)).toRingHom
        (1 : Matrix (Fin 1) (Fin 1) (RatFunc C)) Z →
      (∀ τ : DifferenceGal (TauCeti.RatFunc.translationAut (1 : C)).toRingHom σ_R,
        differenceGalMatrix Z τ.toAlgEquiv = 1) ∧
      Matrix.GeneralLinearGroup.map (algebraMap C R)
        (Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : C) two_ne_zero)) ∉
        Set.range (fun τ : DifferenceGal (TauCeti.RatFunc.translationAut (1 : C)).toRingHom σ_R ↦
          differenceGalMatrix Z τ.toAlgEquiv) := by
  refine ⟨⟨?_, ?_⟩, fun R _ _ _ _ σ_R Z hPV ↦ ?_⟩
  · refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    let x : TauCeti.GeneralLinear.coordinateHopfAlgebra C 1 :=
      TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv C 1
        (TauCeti.GeneralLinear.coordinateRingMap C 1 (MvPolynomial.X (0, 0))) - 1
    have hx_aug : x ∈ TauCeti.HopfIdeal.augmentation C
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1) := by
      rw [TauCeti.HopfIdeal.mem_augmentation]
      simp [x, TauCeti.GeneralLinear.coordinateHopfAlgebra_counit_X]
    have hx_bot : x ∈ (⊥ : TauCeti.HopfIdeal C
        (TauCeti.GeneralLinear.coordinateHopfAlgebra C 1)) := hbot ▸ hx_aug
    have hx0 : x = 0 := hx_bot
    let g₂ : Matrix.GeneralLinearGroup (Fin 1) C :=
      Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : C) two_ne_zero)
    have heval := congrArg
      (fun a ↦ (TauCeti.GeneralLinear.generalLinearToPoint (R := C) (A := C) 1 g₂).ofConv a) hx0
    simp only [x, map_sub, map_one, map_zero,
      TauCeti.GeneralLinear.generalLinearToPoint_apply] at heval
    have hg00 : (g₂ : Matrix (Fin 1) (Fin 1) C) 0 0 = 2 := by
      simp [g₂, Matrix.GeneralLinearGroup.coe_scalar]
    rw [hg00] at heval
    have h21 : (2 : C) = 1 := sub_eq_zero.mp heval
    have h10 : (1 : C) = 0 := by
      calc
        (1 : C) = 2 - 1 := by ring
        _ = 1 - 1 := by rw [h21]
        _ = 0 := sub_self 1
    exact one_ne_zero h10
  · rw [OneMemClass.coe_one, map_one, map_one, mul_one, inv_one, mul_one, map_one]
    exact Subgroup.one_mem _
  · have hno : ∀ τ : DifferenceGal (TauCeti.RatFunc.translationAut (1 : C)).toRingHom σ_R,
        differenceGalMatrix Z τ.toAlgEquiv = 1 := by
      intro τ
      have hfund : (Z : Matrix (Fin 1) (Fin 1) R).map σ_R = Z := by
        simpa [isDifferenceFundamentalMatrix_iff] using hPV.2.2.1
      have hσz : σ_R ((Z : Matrix (Fin 1) (Fin 1) R) 0 0) = (Z : Matrix (Fin 1) (Fin 1) R) 0 0 := by
        simpa using congrFun (congrFun hfund 0) 0
      obtain ⟨c, _, hc⟩ := hPV.2.2.2.2 ((Z : Matrix (Fin 1) (Fin 1) R) 0 0) hσz
      have hmap : Matrix.GeneralLinearGroup.map (τ.toAlgEquiv : R →+* R) Z = Z := by
        apply Matrix.GeneralLinearGroup.ext
        intro i j
        have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi hj
        rw [Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe, ← hc, τ.toAlgEquiv.commutes]
      rw [differenceGalMatrix_def, hmap, inv_mul_cancel]
    refine ⟨hno, ?_⟩
    rintro ⟨τ, hτ⟩
    dsimp only at hτ
    rw [hno τ] at hτ
    have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 1) R ↦
      (M : Matrix (Fin 1) (Fin 1) R) 0 0) hτ
    simp only [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq, Units.val_mk0,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply_eq] at h00
    have : Nontrivial R := hPV.2.1.nontrivial
    have h21 : algebraMap C R (2 - 1 : C) = 0 := by
      rw [map_sub, map_one, ← h00, sub_self]
    have h21_zero : (2 - 1 : C) = 0 := (algebraMap C R).injective (by simpa using h21)
    have h10 : (1 : C) = 0 := by
      calc
        (1 : C) = 2 - 1 := by ring
        _ = 0 := h21_zero
    exact one_ne_zero h10

end Witnesses

end RingHom
