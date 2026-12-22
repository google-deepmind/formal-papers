module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Immaculate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Duality Between `NSym` and `QSym` and the Dual Immaculate Basis

This module develops the graded dual quasisymmetric space `QSym R` over any semiring $R$, its
canonical bilinear pairing $\langle \cdot, \cdot \rangle : \mathrm{NSym}(R) \times \mathrm{QSym}(R)
\to R$ dualizing the complete homogeneous basis $\{H_\alpha\}$ and the monomial basis
$\{M_\alpha\}$, the general coordinate-extraction principle for dual families, and the explicit
construction of the dual immaculate basis $\{\mathfrak{S}^*_\alpha\}$ over every commutative ring
$R$ by inverting the lexicographically unitriangular immaculate transition matrix on each finite
weight block `NSym.compsOfWeight n`.

## Main declarations

- **Quasisymmetric dual space `QSym R` and monomial basis**:
  `NSym.QSym`, `NSym.monomialQSym`, `NSym.monomialQSym_def`, `NSym.monomialQSym_injective`,
  `NSym.monomialQSym_inj`, `NSym.monomialQSym_ne_zero`, `NSym.coeffM`, `NSym.coeffM_def`,
  `NSym.coeffM_monomialQSym`, `NSym.ext_coeffM`, `NSym.basisM`, `NSym.basisM_apply`,
  `NSym.basisM_repr_apply`, `NSym.eq_sum_coeffM_smul_monomialQSym`,
  `NSym.linearIndependent_monomialQSym`, `NSym.span_monomialQSym`.
- **Canonical pairing $\langle \cdot, \cdot \rangle : \mathrm{NSym}(R) \times \mathrm{QSym}(R)
  \to R$**:
  `NSym.nsymQSymPairing`, `NSym.nsymQSymPairing_def`, `NSym.nsymQSymPairing_HBasis_monomialQSym`,
  `NSym.nsymQSymPairing_apply_monomialQSym`, `NSym.nsymQSymPairing_HBasis_apply`,
  `NSym.ext_pairing_left`, `NSym.ext_pairing_right`.
- **Dual families and coordinate extraction**:
  `NSym.IsDualQSymFamily`, `NSym.isDualQSymFamily_iff`, `NSym.isDualQSymFamily_HBasis_monomialQSym`,
  `NSym.linearIndependent_left_of_isDualQSymFamily`,
  `NSym.linearIndependent_right_of_isDualQSymFamily`, `NSym.coeff_in_dualFamily_eq_pairing`,
  `NSym.coeff_in_dualFamily_eq_coeffH`.
- **Immaculate transition matrix, dual immaculate basis $\mathfrak{S}^*_\alpha$, and canonical
  monomial expansion**:
  `NSym.immaculateTransitionMatrix`, `NSym.immaculateTransitionMatrix_apply`,
  `NSym.isUpperTriangular_immaculateTransitionMatrix`, `NSym.det_immaculateTransitionMatrix`,
  `NSym.dualImmaculate`, `NSym.dualImmaculate_def`,
  `NSym.coeffM_dualImmaculate_eq_zero_of_weight_ne`,
  `NSym.nsymQSymPairing_immaculateComp_dualImmaculate`,
  `NSym.isDualQSymFamily_immaculateComp_dualImmaculate`,
  `NSym.monomialQSym_eq_sum_compsOfWeight_dualImmaculate`,
  `NSym.immaculateComp_eq_sum_compsOfWeight_HBasis`,
  `NSym.HBasis_eq_sum_compsOfWeight_immaculateComp`,
  `NSym.linearIndependent_immaculateComp`, `NSym.span_immaculateComp`, `NSym.basisImmaculate`,
  `NSym.linearIndependent_dualImmaculate`, `NSym.span_dualImmaculate`, `NSym.basisDualImmaculate`.
- **Concrete `[Nontrivial]` witnesses**:
  `NSym.immaculateComp_one_one`, `NSym.immaculateComp_two`, `NSym.monomialQSym_one_one_eq`,
  `NSym.monomialQSym_two_eq`, `NSym.dualImmaculate_one_one_eq`, `NSym.dualImmaculate_two_eq`,
  `NSym.dualImmaculate_two_ne_monomialQSym_two`,
  `NSym.not_isDualQSymFamily_immaculateComp_monomialQSym`.
-/

@[expose] public section

namespace NSym

open Finset

/-! ### Quasisymmetric Dual Space `QSym R` and Monomial Basis -/

/-- The graded dual space `QSym R` of quasisymmetric functions over a semiring `R`, realized as
the free `R`-module `(List ℕ+) →₀ R` with canonical monomial basis $\{M_\alpha\}$ indexed by
strong compositions $\alpha \in \mathrm{List}\,\mathbb{N}_+$. -/
abbrev QSym (R : Type*) [Semiring R] := (List ℕ+) →₀ R

section MonomialBasis

variable {R : Type*} [Semiring R]

/-- The monomial quasisymmetric basis element $M_\alpha \in \mathrm{QSym}(R)$ indexed by a strong
composition $\alpha \in \mathrm{List}\,\mathbb{N}_+$. -/
noncomputable def monomialQSym (α : List ℕ+) : QSym R := Finsupp.single α (1 : R)

/-- Definitional expansion of `NSym.monomialQSym`. -/
theorem monomialQSym_def (α : List ℕ+) :
    (monomialQSym α : QSym R) = Finsupp.single α (1 : R) := rfl

/-- Over a nontrivial semiring, the monomial basis indexing $\alpha \mapsto M_\alpha$ is
injective. -/
theorem monomialQSym_injective [Nontrivial R] : Function.Injective (monomialQSym (R := R)) :=
  fun _ _ h ↦ (Finsupp.single_left_inj (one_ne_zero (α := R))).mp h

@[simp] theorem monomialQSym_inj [Nontrivial R] {α β : List ℕ+} :
    (monomialQSym α : QSym R) = monomialQSym β ↔ α = β :=
  monomialQSym_injective.eq_iff

@[simp] theorem monomialQSym_ne_zero [Nontrivial R] (α : List ℕ+) :
    (monomialQSym α : QSym R) ≠ 0 := by
  rw [monomialQSym_def]; exact Finsupp.single_ne_zero.mpr one_ne_zero

/-- The $R$-linear functional extracting the coefficient of $M_\alpha$ in an element of `QSym R`. -/
noncomputable def coeffM (α : List ℕ+) : QSym R →ₗ[R] R := FunLike.evalLinearMap R (QSym R) α

/-- Definitional expansion of `NSym.coeffM`. -/
theorem coeffM_def (α : List ℕ+) (g : QSym R) : coeffM α g = g α := rfl

@[simp] theorem coeffM_monomialQSym (α β : List ℕ+) :
    coeffM α (monomialQSym β : QSym R) = if β = α then 1 else 0 := by
  rw [coeffM_def, monomialQSym_def, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Two elements of `QSym R` are equal if and only if all their `coeffM` coordinates coincide. -/
theorem ext_coeffM {g₁ g₂ : QSym R} (h : ∀ α : List ℕ+, coeffM α g₁ = coeffM α g₂) : g₁ = g₂ :=
  Finsupp.ext h

variable (R) in
/-- The free $R$-module basis $\{M_\alpha\}_{\alpha \in \mathrm{List}\,\mathbb{N}_+}$ of
`QSym R`. -/
noncomputable def basisM : Module.Basis (List ℕ+) R (QSym R) := Finsupp.basisSingleOne

@[simp] theorem basisM_apply (α : List ℕ+) : basisM R α = monomialQSym α := by
  rw [basisM, Finsupp.coe_basisSingleOne, monomialQSym_def]

@[simp] theorem basisM_repr_apply (g : QSym R) (α : List ℕ+) :
    (basisM R).repr g α = coeffM α g := rfl

/-- Every element of `QSym R` expands uniquely as a finite $R$-linear combination of `monomialQSym`
elements with coefficients given by `coeffM`. -/
theorem eq_sum_coeffM_smul_monomialQSym (g : QSym R) :
    g = ∑ α ∈ g.support, coeffM α g • monomialQSym α := by
  conv_lhs => rw [← Finsupp.sum_single g]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [coeffM_def, monomialQSym_def, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The monomial quasisymmetric basis elements $M_\alpha$ are $R$-linearly independent in
`QSym R`. -/
theorem linearIndependent_monomialQSym : LinearIndependent R (monomialQSym (R := R)) := by
  have hfun : (monomialQSym (R := R)) = ⇑(basisM R) := funext fun α ↦ (basisM_apply α).symm
  rw [hfun]; exact (basisM R).linearIndependent

/-- The monomial quasisymmetric basis elements $M_\alpha$ span `QSym R` as an $R$-module. -/
theorem span_monomialQSym : Submodule.span R (Set.range (monomialQSym (R := R))) = ⊤ := by
  have hfun : (monomialQSym (R := R)) = ⇑(basisM R) := funext fun α ↦ (basisM_apply α).symm
  rw [hfun]; exact (basisM R).span_eq

end MonomialBasis

/-! ### Canonical Pairing $\langle \cdot, \cdot \rangle : \mathrm{NSym}(R) \times \mathrm{QSym}(R)
\to R$ -/

section Pairing

variable {R : Type*} [CommSemiring R]

private lemma sum_finsupp_ite_eq {ι : Type*} [DecidableEq ι] (c : ι →₀ R) (i : ι) :
    (∑ j ∈ c.support, if j = i then c j else 0) = c i := by
  by_cases hmem : i ∈ c.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; exact ite_eq_right hne
    · exact fun h ↦ absurd hmem h
  · rw [Finsupp.notMem_support_iff] at hmem
    rw [hmem]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    split_ifs with hEq
    · subst hEq; exact absurd hj (by rwa [Finsupp.notMem_support_iff])
    · rfl

/-- The canonical $R$-bilinear pairing
$\langle \cdot, \cdot \rangle : \mathrm{NSym}(R) \times \mathrm{QSym}(R) \to R$ determined by
$\langle H_\alpha, M_\beta \rangle = \delta_{\alpha, \beta}$. -/
noncomputable def nsymQSymPairing : NSym R →ₗ[R] QSym R →ₗ[R] R :=
  (basisH R).constr R fun α ↦ coeffM (R := R) α

/-- Pairing $H_\alpha$ against any $g \in \mathrm{QSym}(R)$ extracts the $M_\alpha$-coordinate of
$g$. -/
@[simp] theorem nsymQSymPairing_HBasis_apply (α : List ℕ+) (g : QSym R) :
    nsymQSymPairing (HBasis α : NSym R) g = coeffM α g := by
  rw [← basisH_apply (R := R) α, nsymQSymPairing, Module.Basis.constr_basis]

/-- On basis elements, $\langle H_\alpha, M_\beta \rangle = \delta_{\alpha, \beta}$. -/
theorem nsymQSymPairing_HBasis_monomialQSym (α β : List ℕ+) :
    nsymQSymPairing (HBasis α : NSym R) (monomialQSym β : QSym R) =
      if α = β then 1 else 0 := by
  rw [nsymQSymPairing_HBasis_apply, coeffM_monomialQSym]
  exact if_congr eq_comm rfl rfl

/-- Pairing any $f \in \mathrm{NSym}(R)$ against $M_\alpha$ extracts the $H_\alpha$-coordinate of
$f$. -/
@[simp] theorem nsymQSymPairing_apply_monomialQSym (f : NSym R) (α : List ℕ+) :
    nsymQSymPairing f (monomialQSym α : QSym R) = coeffH α f := by
  conv_lhs => rw [eq_sum_coeffH_smul_HBasis f]
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, nsymQSymPairing_HBasis_monomialQSym,
    mul_ite, mul_one, mul_zero]
  simpa only [basisH_repr_apply] using sum_finsupp_ite_eq ((basisH R).repr f) α

/-- Definitional expansion of `NSym.nsymQSymPairing` as a finite sum over `QSym` support. -/
theorem nsymQSymPairing_def (f : NSym R) (g : QSym R) :
    nsymQSymPairing f g = ∑ α ∈ g.support, coeffH α f * coeffM α g := by
  conv_lhs => rw [eq_sum_coeffM_smul_monomialQSym g]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, smul_eq_mul, nsymQSymPairing_apply_monomialQSym, mul_comm]

/-- Left nondegeneracy of the `NSym`–`QSym` pairing: two elements of `NSym R` with the same pairing
against every $g \in \mathrm{QSym}(R)$ are equal. -/
theorem ext_pairing_left {f₁ f₂ : NSym R}
    (h : ∀ g : QSym R, nsymQSymPairing f₁ g = nsymQSymPairing f₂ g) : f₁ = f₂ :=
  ext_coeffH fun α ↦ by
    simpa only [nsymQSymPairing_apply_monomialQSym] using h (monomialQSym α)

/-- Right nondegeneracy of the `NSym`–`QSym` pairing: two elements of `QSym R` with the same
pairing against every $f \in \mathrm{NSym}(R)$ are equal. -/
theorem ext_pairing_right {g₁ g₂ : QSym R}
    (h : ∀ f : NSym R, nsymQSymPairing f g₁ = nsymQSymPairing f g₂) : g₁ = g₂ :=
  ext_coeffM fun α ↦ by
    simpa only [nsymQSymPairing_HBasis_apply] using h (HBasis α)

end Pairing

/-! ### Dual Families and the Coordinate Extraction Principle -/

section DualFamilies

variable {R : Type*} [CommSemiring R]

/-- Two strong-composition-indexed families $X : \mathrm{List}\,\mathbb{N}_+ \to \mathrm{NSym}(R)$
and $Y : \mathrm{List}\,\mathbb{N}_+ \to \mathrm{QSym}(R)$ are dual with respect to
`nsymQSymPairing` when $\langle X_\alpha, Y_\beta \rangle = \delta_{\alpha, \beta}$ for all
strong compositions $\alpha, \beta$. -/
def IsDualQSymFamily (X : List ℕ+ → NSym R) (Y : List ℕ+ → QSym R) : Prop :=
  ∀ α β : List ℕ+, nsymQSymPairing (X α) (Y β) = if α = β then 1 else 0

/-- Definitional characterization of `NSym.IsDualQSymFamily`. -/
@[simp] theorem isDualQSymFamily_iff {X : List ℕ+ → NSym R} {Y : List ℕ+ → QSym R} :
    IsDualQSymFamily X Y ↔
      ∀ α β : List ℕ+, nsymQSymPairing (X α) (Y β) = if α = β then 1 else 0 := Iff.rfl

/-- The complete homogeneous basis $\{H_\alpha\}$ and the monomial basis $\{M_\alpha\}$ form a
dual pair. -/
theorem isDualQSymFamily_HBasis_monomialQSym :
    IsDualQSymFamily (HBasis (R := R)) (monomialQSym (R := R)) :=
  fun α β ↦ nsymQSymPairing_HBasis_monomialQSym α β

/-- Any family $X$ in `NSym R` admitting a dual family $Y$ in `QSym R` is $R$-linearly
independent. -/
theorem linearIndependent_left_of_isDualQSymFamily {X : List ℕ+ → NSym R} {Y : List ℕ+ → QSym R}
    (hXY : IsDualQSymFamily X Y) : LinearIndependent R X := by
  intro c₁ c₂ hsum
  ext α
  have hp := congrArg (fun f : NSym R ↦ nsymQSymPairing f (Y α)) hsum
  have heval (c : List ℕ+ →₀ R) :
      nsymQSymPairing (Finsupp.linearCombination R X c) (Y α) = c α := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply]
    simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hXY _ α, mul_ite, mul_one, mul_zero]
    exact sum_finsupp_ite_eq c α
  rwa [heval c₁, heval c₂] at hp

/-- Any family $Y$ in `QSym R` admitting a dual family $X$ in `NSym R` is $R$-linearly
independent. -/
theorem linearIndependent_right_of_isDualQSymFamily {X : List ℕ+ → NSym R} {Y : List ℕ+ → QSym R}
    (hXY : IsDualQSymFamily X Y) : LinearIndependent R Y := by
  intro c₁ c₂ hsum
  ext β
  have hp := congrArg (fun g : QSym R ↦ nsymQSymPairing (X β) g) hsum
  have heval (c : List ℕ+ →₀ R) :
      nsymQSymPairing (X β) (Finsupp.linearCombination R Y c) = c β := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, hXY β _, mul_ite, mul_one, mul_zero, eq_comm (a := β)]
    exact sum_finsupp_ite_eq c β
  rwa [heval c₁, heval c₂] at hp

/-- **Duality coordinate extraction**: if $(X, Y)$ is a dual pair and $g = \sum_{\mu \in s} c_\mu
Y_\mu$, then $c_\mu = \langle X_\mu, g \rangle$ for every $\mu \in s$. -/
theorem coeff_in_dualFamily_eq_pairing {X : List ℕ+ → NSym R} {Y : List ℕ+ → QSym R}
    (hXY : IsDualQSymFamily X Y) {s : Finset (List ℕ+)} {c : List ℕ+ → R} {g : QSym R}
    (hg : g = ∑ μ ∈ s, c μ • Y μ) {μ : List ℕ+} (hμ : μ ∈ s) :
    c μ = nsymQSymPairing (X μ) g := by
  rw [hg, map_sum]
  simp_rw [map_smul, smul_eq_mul, hXY μ _, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single μ]
  · simp
  · intro ν _ hne; exact ite_eq_right (Ne.symm hne)
  · exact fun h ↦ absurd hμ h

/-- **Monomial-to-dual-family coordinate theorem**: if $(X, Y)$ is a dual pair and
$M_\alpha = \sum_{\mu \in s} c_\mu Y_\mu$, then $c_\mu = [H_\alpha](X_\mu)$ for every
$\mu \in s$. -/
theorem coeff_in_dualFamily_eq_coeffH {X : List ℕ+ → NSym R} {Y : List ℕ+ → QSym R}
    (hXY : IsDualQSymFamily X Y) {s : Finset (List ℕ+)} {c : List ℕ+ → R} {α : List ℕ+}
    (hM : (monomialQSym α : QSym R) = ∑ μ ∈ s, c μ • Y μ) {μ : List ℕ+} (hμ : μ ∈ s) :
    c μ = coeffH α (X μ) := by
  rw [coeff_in_dualFamily_eq_pairing hXY hM hμ, nsymQSymPairing_apply_monomialQSym]

end DualFamilies

/-! ### Transition Matrix and Construction of the Dual Immaculate Basis $\mathfrak{S}^*_\alpha$ -/

section DualImmaculateBasis

variable {R : Type*} [CommRing R]

variable (R) in
/-- The weight-$n$ immaculate-to-complete-homogeneous transition matrix
$A^{(n)}_{\mu, \alpha} = [H_\alpha](\mathfrak{S}_\mu)$ indexed by strong compositions of weight
$n$. -/
noncomputable def immaculateTransitionMatrix (n : ℕ) :
    Matrix {α : List ℕ+ // α ∈ compsOfWeight n} {α : List ℕ+ // α ∈ compsOfWeight n} R :=
  Matrix.of fun μ α ↦ coeffH α.val (immaculateComp (R := R) μ.val)

/-- Definitional entry formula for `NSym.immaculateTransitionMatrix`. -/
theorem immaculateTransitionMatrix_apply (n : ℕ)
    (μ α : {β : List ℕ+ // β ∈ compsOfWeight n}) :
    immaculateTransitionMatrix R n μ α = coeffH α.val (immaculateComp (R := R) μ.val) := rfl

/-- Under the lexicographic linear order on strong compositions of weight $n$, the transition
matrix `NSym.immaculateTransitionMatrix R n` is upper triangular. -/
theorem isUpperTriangular_immaculateTransitionMatrix (n : ℕ) :
    (immaculateTransitionMatrix R n).IsUpperTriangular := fun _ _ hlt ↦
  coeffH_immaculateComp_eq_zero_of_lt_lex (R := R) hlt

/-- The weight-$n$ immaculate transition matrix has determinant $1$ over every commutative ring
$R$. -/
@[simp] theorem det_immaculateTransitionMatrix (n : ℕ) :
    (immaculateTransitionMatrix R n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_immaculateTransitionMatrix (R := R) n)]
  exact Finset.prod_eq_one fun μ _ ↦ coeffH_immaculateComp_self (R := R) μ.val

private lemma isUnit_det_immaculateTransitionMatrix (n : ℕ) :
    IsUnit (immaculateTransitionMatrix R n).det := by
  rw [det_immaculateTransitionMatrix]; exact isUnit_one

private lemma immaculateTransitionMatrix_mul_inv (n : ℕ) :
    immaculateTransitionMatrix R n * (immaculateTransitionMatrix R n)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_immaculateTransitionMatrix (R := R) n)

private lemma inv_mul_immaculateTransitionMatrix (n : ℕ) :
    (immaculateTransitionMatrix R n)⁻¹ * immaculateTransitionMatrix R n = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_immaculateTransitionMatrix (R := R) n)

/-- Every immaculate function $\mathfrak{S}_\mu$ expands over the finite weight-$|\mu|$ block in
the complete homogeneous basis $\{H_\alpha\}$. -/
theorem immaculateComp_eq_sum_compsOfWeight_HBasis (μ : List ℕ+) :
    (immaculateComp μ : NSym R) =
      ∑ α ∈ compsOfWeight (compWeight μ), coeffH α (immaculateComp (R := R) μ) • HBasis α := by
  apply ext_coeffH; intro β
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, coeffH_HBasis, mul_ite, mul_one, mul_zero]
  by_cases hw : compWeight β = compWeight μ
  · rw [Finset.sum_eq_single β]
    · simp
    · intro α _ hne; exact ite_eq_right hne
    · exact fun h ↦ absurd (mem_compsOfWeight_iff.mpr hw) h
  · rw [coeffH_immaculateComp_eq_zero_of_weight_ne hw]
    symm
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    split_ifs with hEq
    · subst hEq; exact absurd (mem_compsOfWeight_iff.mp hα) hw
    · rfl

/-- The dual immaculate quasisymmetric function $\mathfrak{S}^*_\beta \in \mathrm{QSym}(R)$
indexed by a strong composition $\beta \in \mathrm{List}\,\mathbb{N}_+$, constructed explicitly via
the inverse of the weight-$|\beta|$ upper-unitriangular immaculate transition matrix. -/
noncomputable def dualImmaculate (β : List ℕ+) : QSym R :=
  let n := compWeight β
  ∑ α : {γ : List ℕ+ // γ ∈ compsOfWeight n},
    (immaculateTransitionMatrix R n)⁻¹ α ⟨β, mem_compsOfWeight_iff.mpr rfl⟩ •
      monomialQSym α.val

/-- Definitional expansion of `NSym.dualImmaculate` in the monomial basis on the weight-$|\beta|$
block. -/
theorem dualImmaculate_def (β : List ℕ+) :
    (dualImmaculate β : QSym R) =
      ∑ α : {γ : List ℕ+ // γ ∈ compsOfWeight (compWeight β)},
        (immaculateTransitionMatrix R (compWeight β))⁻¹ α ⟨β, mem_compsOfWeight_iff.mpr rfl⟩ •
          monomialQSym α.val := rfl

private lemma dualImmaculate_eq_of_weight {n : ℕ} (β : {γ : List ℕ+ // γ ∈ compsOfWeight n}) :
    (dualImmaculate β.val : QSym R) =
      ∑ α : {γ : List ℕ+ // γ ∈ compsOfWeight n},
        (immaculateTransitionMatrix R n)⁻¹ α β • monomialQSym α.val := by
  rcases β with ⟨β, hβ⟩
  have hw : compWeight β = n := mem_compsOfWeight_iff.mp hβ
  subst hw; rfl

/-- Weight-homogeneity of the dual immaculate functions: if $|\alpha| \neq |\beta|$, then the
coefficient of $M_\alpha$ in $\mathfrak{S}^*_\beta$ vanishes. -/
theorem coeffM_dualImmaculate_eq_zero_of_weight_ne {α β : List ℕ+}
    (hne : compWeight α ≠ compWeight β) :
    coeffM α (dualImmaculate β : QSym R) = 0 := by
  rw [dualImmaculate_def, map_sum]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  rw [map_smul, smul_eq_mul, coeffM_monomialQSym]
  split_ifs with hEq
  · exfalso; exact hne (hEq ▸ mem_compsOfWeight_iff.mp γ.property)
  · rw [mul_zero]

/-- **Duality between immaculate and dual immaculate bases**: for all strong compositions
$\alpha, \beta \in \mathrm{List}\,\mathbb{N}_+$,
$\langle \mathfrak{S}_\alpha, \mathfrak{S}^*_\beta \rangle = \delta_{\alpha, \beta}$. -/
@[simp] theorem nsymQSymPairing_immaculateComp_dualImmaculate (α β : List ℕ+) :
    nsymQSymPairing (immaculateComp α : NSym R) (dualImmaculate β : QSym R) =
      if α = β then 1 else 0 := by
  rw [dualImmaculate_def, map_sum]
  simp only [map_smul, smul_eq_mul, nsymQSymPairing_apply_monomialQSym]
  by_cases hw : compWeight α = compWeight β
  · let n := compWeight β
    let α' : {γ : List ℕ+ // γ ∈ compsOfWeight n} := ⟨α, mem_compsOfWeight_iff.mpr hw⟩
    let β' : {γ : List ℕ+ // γ ∈ compsOfWeight n} := ⟨β, mem_compsOfWeight_iff.mpr rfl⟩
    have hmul :
        ∑ γ : {γ : List ℕ+ // γ ∈ compsOfWeight n},
          (immaculateTransitionMatrix R n)⁻¹ γ β' * coeffH γ.val (immaculateComp (R := R) α) =
        (immaculateTransitionMatrix R n * (immaculateTransitionMatrix R n)⁻¹) α' β' := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun γ _ ↦ by rw [mul_comm, immaculateTransitionMatrix_apply]
    change ∑ γ : {γ : List ℕ+ // γ ∈ compsOfWeight n},
      (immaculateTransitionMatrix R n)⁻¹ γ β' * coeffH γ.val (immaculateComp (R := R) α) = _
    rw [hmul, immaculateTransitionMatrix_mul_inv (R := R) n, Matrix.one_apply]
    exact if_congr ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩ rfl rfl
  · rw [ite_eq_right (fun h ↦ hw (congrArg compWeight h))]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    have hγw : compWeight γ.val ≠ compWeight α := by
      rw [mem_compsOfWeight_iff.mp γ.property]; exact Ne.symm hw
    rw [coeffH_immaculateComp_eq_zero_of_weight_ne hγw, mul_zero]

/-- The immaculate basis $\{\mathfrak{S}_\alpha\}$ and the dual immaculate basis
$\{\mathfrak{S}^*_\beta\}$ form a dual pair for `NSym.nsymQSymPairing`. -/
theorem isDualQSymFamily_immaculateComp_dualImmaculate :
    IsDualQSymFamily (immaculateComp (R := R)) (dualImmaculate (R := R)) :=
  fun α β ↦ nsymQSymPairing_immaculateComp_dualImmaculate α β

/-- **Canonical monomial-to-dual-immaculate expansion**: for every strong composition
$\alpha \in \mathrm{List}\,\mathbb{N}_+$,
$$M_\alpha = \sum_{|\mu| = |\alpha|} [H_\alpha](\mathfrak{S}_\mu)\,\mathfrak{S}^*_\mu.$$ -/
theorem monomialQSym_eq_sum_compsOfWeight_dualImmaculate (α : List ℕ+) :
    (monomialQSym α : QSym R) =
      ∑ μ ∈ compsOfWeight (compWeight α),
        coeffH α (immaculateComp (R := R) μ) • dualImmaculate μ := by
  let n := compWeight α
  let α' : {γ : List ℕ+ // γ ∈ compsOfWeight n} := ⟨α, mem_compsOfWeight_iff.mpr rfl⟩
  rw [← Finset.sum_attach (compsOfWeight n)
    (fun μ ↦ coeffH α (immaculateComp (R := R) μ) • (dualImmaculate μ : QSym R))]
  have hRHS :
      ∑ μ : {γ : List ℕ+ // γ ∈ compsOfWeight n},
        coeffH α (immaculateComp (R := R) μ.val) • (dualImmaculate μ.val : QSym R) =
      ∑ β : {γ : List ℕ+ // γ ∈ compsOfWeight n},
        ((immaculateTransitionMatrix R n)⁻¹ * immaculateTransitionMatrix R n) β α' •
          (monomialQSym β.val : QSym R) := by
    simp_rw [dualImmaculate_eq_of_weight, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_smul, Matrix.mul_apply]
    congr 1
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [mul_comm, immaculateTransitionMatrix_apply]
  change (monomialQSym α : QSym R) =
    ∑ μ : {γ : List ℕ+ // γ ∈ compsOfWeight n},
      coeffH α (immaculateComp (R := R) μ.val) • (dualImmaculate μ.val : QSym R)
  rw [hRHS, inv_mul_immaculateTransitionMatrix (R := R) n]
  symm
  rw [Finset.sum_eq_single α']
  · simp [α']
  · intro β _ hne; rw [Matrix.one_apply_ne hne, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ α') h

/-- **Complete-homogeneous-to-immaculate expansion**: every complete homogeneous basis element
$H_\alpha$ expands as a finite linear combination of immaculate functions of weight $|\alpha|$. -/
theorem HBasis_eq_sum_compsOfWeight_immaculateComp (α : List ℕ+) :
    (HBasis α : NSym R) =
      ∑ μ : {γ : List ℕ+ // γ ∈ compsOfWeight (compWeight α)},
        (immaculateTransitionMatrix R (compWeight α))⁻¹ ⟨α, mem_compsOfWeight_iff.mpr rfl⟩ μ •
          immaculateComp μ.val := by
  let n := compWeight α
  let α' : {γ : List ℕ+ // γ ∈ compsOfWeight n} := ⟨α, mem_compsOfWeight_iff.mpr rfl⟩
  apply ext_coeffH; intro β
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, coeffH_HBasis]
  by_cases hw : compWeight β = n
  · let β' : {γ : List ℕ+ // γ ∈ compsOfWeight n} := ⟨β, mem_compsOfWeight_iff.mpr hw⟩
    have hmul :
        ∑ μ : {γ : List ℕ+ // γ ∈ compsOfWeight n},
          (immaculateTransitionMatrix R n)⁻¹ α' μ * coeffH β (immaculateComp (R := R) μ.val) =
        ((immaculateTransitionMatrix R n)⁻¹ * immaculateTransitionMatrix R n) α' β' := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun μ _ ↦ by rw [immaculateTransitionMatrix_apply]
    change (if α = β then 1 else 0) =
      ∑ μ : {γ : List ℕ+ // γ ∈ compsOfWeight n},
        (immaculateTransitionMatrix R n)⁻¹ α' μ * coeffH β (immaculateComp (R := R) μ.val)
    rw [hmul, inv_mul_immaculateTransitionMatrix (R := R) n, Matrix.one_apply]
    exact if_congr ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩ rfl rfl
  · rw [ite_eq_right (fun (h : α = β) ↦ hw (h ▸ rfl))]
    symm
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    have hμw : compWeight β ≠ compWeight μ.val := by
        rw [mem_compsOfWeight_iff.mp μ.property]; exact hw
    rw [coeffH_immaculateComp_eq_zero_of_weight_ne hμw, mul_zero]

/-- The immaculate functions $\{\mathfrak{S}_\alpha\}$ are $R$-linearly independent in
`NSym R`. -/
theorem linearIndependent_immaculateComp : LinearIndependent R (immaculateComp (R := R)) :=
  linearIndependent_left_of_isDualQSymFamily isDualQSymFamily_immaculateComp_dualImmaculate

/-- The immaculate functions $\{\mathfrak{S}_\alpha\}$ span `NSym R` as an $R$-module. -/
theorem span_immaculateComp :
    Submodule.span R (Set.range (immaculateComp (R := R))) = ⊤ := by
  rw [eq_top_iff, ← span_HBasis (R := R), Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  rw [SetLike.mem_coe, HBasis_eq_sum_compsOfWeight_immaculateComp]
  exact Submodule.sum_mem _ fun μ _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ.val, rfl⟩)

variable (R) in
/-- The immaculate $R$-module basis
$\{\mathfrak{S}_\alpha\}_{\alpha \in \mathrm{List}\,\mathbb{N}_+}$ of `NSym R`. -/
noncomputable def basisImmaculate : Module.Basis (List ℕ+) R (NSym R) :=
  Module.Basis.mk (linearIndependent_immaculateComp (R := R))
    (le_of_eq (span_immaculateComp (R := R)).symm)

@[simp] theorem basisImmaculate_apply (α : List ℕ+) :
    basisImmaculate R α = immaculateComp α := by
  rw [basisImmaculate, Module.Basis.coe_mk]

/-- The dual immaculate functions $\{\mathfrak{S}^*_\alpha\}$ are $R$-linearly independent in
`QSym R`. -/
theorem linearIndependent_dualImmaculate : LinearIndependent R (dualImmaculate (R := R)) :=
  linearIndependent_right_of_isDualQSymFamily isDualQSymFamily_immaculateComp_dualImmaculate

/-- The dual immaculate functions $\{\mathfrak{S}^*_\alpha\}$ span `QSym R` as an $R$-module. -/
theorem span_dualImmaculate :
    Submodule.span R (Set.range (dualImmaculate (R := R))) = ⊤ := by
  rw [eq_top_iff, ← span_monomialQSym (R := R), Submodule.span_le]
  rintro _ ⟨α, rfl⟩
  rw [SetLike.mem_coe, monomialQSym_eq_sum_compsOfWeight_dualImmaculate]
  exact Submodule.sum_mem _ fun μ _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)

variable (R) in
/-- The dual immaculate $R$-module basis
$\{\mathfrak{S}^*_\alpha\}_{\alpha \in \mathrm{List}\,\mathbb{N}_+}$ of `QSym R`. -/
noncomputable def basisDualImmaculate : Module.Basis (List ℕ+) R (QSym R) :=
  Module.Basis.mk (linearIndependent_dualImmaculate (R := R))
    (le_of_eq (span_dualImmaculate (R := R)).symm)

@[simp] theorem basisDualImmaculate_apply (α : List ℕ+) :
    basisDualImmaculate R α = dualImmaculate α := by
  rw [basisDualImmaculate, Module.Basis.coe_mk]

end DualImmaculateBasis

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

variable {R : Type*} [CommRing R]

private lemma compsOfWeight_two :
    compsOfWeight 2 = {[(1 : ℕ+), 1], [(2 : ℕ+)]} := by
  ext α
  rw [mem_compsOfWeight_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    cases α with
    | nil => simp at hw
    | cons a β =>
      rw [compWeight_cons] at hw
      cases β with
      | nil =>
        right
        congr 1
        rw [compWeight_nil, add_zero] at hw
        exact PNat.eq hw
      | cons b γ =>
        rw [compWeight_cons] at hw
        have ha : 1 ≤ (a : ℕ) := a.pos
        have hb : 1 ≤ (b : ℕ) := b.pos
        have hγ : γ = [] := compWeight_eq_zero_iff.mp (by omega)
        subst hγ
        left
        have ha1 : a = 1 := PNat.eq (show (a : ℕ) = 1 by omega)
        have hb1 : b = 1 := PNat.eq (show (b : ℕ) = 1 by omega)
        rw [ha1, hb1]
  · rintro (rfl | rfl) <;> simp

/-- Explicit expansion of $\mathfrak{S}_{(1, 1)}$ in the complete homogeneous basis:
$\mathfrak{S}_{(1, 1)} = H_{[1, 1]} - H_{[2]}$. -/
theorem immaculateComp_one_one :
    (immaculateComp [(1 : ℕ+), 1] : NSym R) = HBasis [(1 : ℕ+), 1] - HBasis [(2 : ℕ+)] := by
  rw [immaculateComp_eq_ncDet]
  change (immaculateMatrix (fun i : Fin 2 ↦ (([(1 : ℕ+), 1].get i : ℕ+) : ℤ)) :
    Matrix (Fin 2) (Fin 2) (NSym R)).ncDet = _
  rw [Matrix.ncDet_fin_two]
  simp only [immaculateMatrix_apply, Fin.val_zero, Fin.val_one]
  rw [show (([(1 : ℕ+), 1].get (0 : Fin 2) : ℕ+) : ℤ) - (0 : ℕ) + (0 : ℕ) = ((1 : ℕ+) : ℤ) from rfl,
    show (([(1 : ℕ+), 1].get (1 : Fin 2) : ℕ+) : ℤ) - (1 : ℕ) + (1 : ℕ) = ((1 : ℕ+) : ℤ) from rfl,
    show (([(1 : ℕ+), 1].get (0 : Fin 2) : ℕ+) : ℤ) - (0 : ℕ) + (1 : ℕ) = ((2 : ℕ+) : ℤ) from rfl,
    show (([(1 : ℕ+), 1].get (1 : Fin 2) : ℕ+) : ℤ) - (1 : ℕ) + (0 : ℕ) = 0 from rfl,
    HGen_pnat, HGen_pnat, HGen_zero, mul_one, HBasis_mul]
  rfl

/-- Explicit expansion of $\mathfrak{S}_{(2)}$ in the complete homogeneous basis:
$\mathfrak{S}_{(2)} = H_{[2]}$. -/
theorem immaculateComp_two :
    (immaculateComp [(2 : ℕ+)] : NSym R) = HBasis [(2 : ℕ+)] := by
  rw [immaculateComp_def, List.map_singleton, immaculateList_singleton, HGen_pnat]

/-- Explicit weight-$2$ dual immaculate expansion of $M_{[1, 1]}$:
$M_{[1, 1]} = \mathfrak{S}^*_{[1, 1]}$. -/
theorem monomialQSym_one_one_eq :
    (monomialQSym [(1 : ℕ+), 1] : QSym R) = dualImmaculate [(1 : ℕ+), 1] := by
  rw [monomialQSym_eq_sum_compsOfWeight_dualImmaculate]
  have hw : compWeight [(1 : ℕ+), 1] = 2 := by simp
  have hne : ([(1 : ℕ+), 1] : List ℕ+) ≠ [(2 : ℕ+)] := by decide
  rw [hw, compsOfWeight_two, Finset.sum_pair hne, immaculateComp_one_one, immaculateComp_two,
    map_sub, coeffH_HBasis, coeffH_HBasis]
  simp [hne.symm]

/-- Explicit weight-$2$ dual immaculate expansion of $M_{[2]}$:
$M_{[2]} = \mathfrak{S}^*_{[2]} - \mathfrak{S}^*_{[1, 1]}$. -/
theorem monomialQSym_two_eq :
    (monomialQSym [(2 : ℕ+)] : QSym R) =
      dualImmaculate [(2 : ℕ+)] - dualImmaculate [(1 : ℕ+), 1] := by
  rw [monomialQSym_eq_sum_compsOfWeight_dualImmaculate]
  have hw : compWeight [(2 : ℕ+)] = 2 := by simp
  have hne : ([(1 : ℕ+), 1] : List ℕ+) ≠ [(2 : ℕ+)] := by decide
  rw [hw, compsOfWeight_two, Finset.sum_pair hne, immaculateComp_one_one, immaculateComp_two,
    map_sub, coeffH_HBasis, coeffH_HBasis]
  simp [hne, sub_eq_add_neg, add_comm]

/-- Explicit monomial expansion of $\mathfrak{S}^*_{[1, 1]}$:
$\mathfrak{S}^*_{[1, 1]} = M_{[1, 1]}$. -/
theorem dualImmaculate_one_one_eq :
    (dualImmaculate [(1 : ℕ+), 1] : QSym R) = monomialQSym [(1 : ℕ+), 1] :=
  monomialQSym_one_one_eq.symm

/-- Explicit monomial expansion of $\mathfrak{S}^*_{[2]}$:
$\mathfrak{S}^*_{[2]} = M_{[2]} + M_{[1, 1]}$. -/
theorem dualImmaculate_two_eq :
    (dualImmaculate [(2 : ℕ+)] : QSym R) =
      monomialQSym [(2 : ℕ+)] + monomialQSym [(1 : ℕ+), 1] := by
  rw [monomialQSym_two_eq, monomialQSym_one_one_eq, sub_add_cancel]

/-- Non-triviality separation witness: over any nontrivial commutative ring $R$, the dual
immaculate basis differs from the monomial basis at weight $2$, as
$\mathfrak{S}^*_{[2]} \neq M_{[2]}$. -/
theorem dualImmaculate_two_ne_monomialQSym_two [Nontrivial R] :
    (dualImmaculate [(2 : ℕ+)] : QSym R) ≠ monomialQSym [(2 : ℕ+)] := by
  intro heq
  have hcoeff := congrArg (coeffM [(1 : ℕ+), 1]) heq
  rw [dualImmaculate_two_eq, map_add, coeffM_monomialQSym, coeffM_monomialQSym] at hcoeff
  have hne : ([(2 : ℕ+)] : List ℕ+) ≠ [(1 : ℕ+), 1] := by decide
  simp [hne] at hcoeff

/-- Negative duality witness: over any nontrivial commutative ring $R$, the immaculate basis
$\{\mathfrak{S}_\alpha\}$ is not dual to the monomial basis $\{M_\beta\}$. -/
theorem not_isDualQSymFamily_immaculateComp_monomialQSym [Nontrivial R] :
    ¬ IsDualQSymFamily (immaculateComp (R := R)) (monomialQSym (R := R)) := by
  intro hdual
  have hpair := hdual [(1 : ℕ+), 1] [(2 : ℕ+)]
  have hne : ([(1 : ℕ+), 1] : List ℕ+) ≠ [(2 : ℕ+)] := by decide
  rw [nsymQSymPairing_apply_monomialQSym, immaculateComp_one_one, map_sub, coeffH_HBasis,
    coeffH_HBasis, ite_eq_right hne, ite_eq_left rfl, zero_sub] at hpair
  exact neg_ne_zero.mpr (one_ne_zero (α := R)) hpair

end Witnesses

end NSym
