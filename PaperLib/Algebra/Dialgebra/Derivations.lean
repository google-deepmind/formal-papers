module

public import PaperLib.Algebra.Dialgebra.HomDialgebra
public import PaperLib.Algebra.Dialgebra.Diderivation
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Twisted Derivations, Triple Derivations, and Triple Systems of Hom-Dialgebras

This module develops $\alpha^k$-derivations, twisted inner adjoint maps, Hom-associative triple
systems, and associative, Jordan, and generalized triple $\alpha^k$-derivations of Hom-associative
dialgebras over commutative semirings and commutative rings, establishing graded commutator closure,
submodule chains, outer defect skew-symmetry, characterizations when $2 \in R^\times$, isomorphism
invariance, concrete `[Nontrivial R]` witnesses on `Prod.projDialgebra`, and canonical bridges
identifying untwisted derivations and adjoints with `DialgebraDerivation`,
`Dialgebra.derivationLieAlgebra`, and `Dialgebra.ad`.

## Main declarations

- `HomDialgebra.commute_homMap_pow`, `HomDialgebra.commute_homMap_pow_apply`: endomorphisms
  commuting with $\alpha$ commute with all iterates $\alpha^m$.
- `HomDialgebra.IsAlphaPowDerivation`, `HomDialgebra.derivationSubmodule`,
  `HomDialgebra.IsAlphaPowDerivation.commutator`, `HomDialgebra.derivationLieSubalgebra`:
  $\alpha^k$-derivations, graded commutators, and Lie subalgebra $\mathrm{Der}_{\alpha^0}(H)$.
- `HomDialgebra.twistedAdjoint`,
  `HomDialgebra.IsMultiplicative.isAlphaPowDerivation_twistedAdjoint`: $k$-twisted adjoint map
  $\mathrm{ad}_f^{(k)}(g) = \alpha^k(g) \dashv f - f \vdash \alpha^k(g)$ and inner
  $\alpha^{k+1}$-derivations for $\alpha(f) = f$.
- `IsHomAssocTripleSystem`, `HomDialgebra.leftTripleMul`, `HomDialgebra.rightTripleMul`,
  `HomDialgebra.leftMul_fivefold_homAssoc`, `HomDialgebra.rightMul_fivefold_homAssoc`:
  Hom-associative triple systems and five-fold Hom-associative identities.
- `HomDialgebra.leftTripleDefect`, `HomDialgebra.rightTripleDefect`,
  `HomDialgebra.IsAssocTripleDerivation`, `HomDialgebra.assocTripleDerivationSubmodule`,
  `HomDialgebra.IsJordanTripleDerivation`, `HomDialgebra.jordanTripleDerivationSubmodule`,
  `HomDialgebra.IsGenAssocTripleDerivation`, `HomDialgebra.IsGenJordanTripleDerivation`:
  triple $\alpha^k$-derivation defects and associative, Jordan, and generalized triple
  $\alpha^k$-derivations, including $2 \in R^\times$ symmetry characterizations.
- `HomDialgebraEquiv.derivationLinearEquiv`, `HomDialgebraEquiv.assocTripleDerivationLinearEquiv`,
  `HomDialgebraEquiv.jordanTripleDerivationLinearEquiv`,
  `HomDialgebraEquiv.finrank_derivationSubmodule_eq`: isomorphism transport and `finrank` equality.
- `Prod.projShearDerivation`, `Prod.isAlphaPowDerivation_projShearDerivation`,
  `Prod.not_isAlphaPowDerivation_id_projDialgebra`: `[Nontrivial R]` witnesses on $R \times R$.
- `HomDialgebra.derivationSubmodule_toHomDialgebra_eq`,
  `HomDialgebra.derivationLieSubalgebra_toHomDialgebra_eq`,
  `HomDialgebra.derivationSubmoduleEquivDialgebraDerivation`,
  `HomDialgebra.twistedAdjoint_toHomDialgebra_eq_ad`,
  `Dialgebra.derivationLieSubalgebraEquiv`: bridges identifying untwisted Hom-dialgebra
  derivations and adjoints with canonical `DialgebraDerivation`, `Dialgebra.derivationLieAlgebra`,
  and `Dialgebra.ad`.

## References

* Ahmed Zahari, *Classification, $\alpha^k$-Derivations and Centroids of $4$-dimensional Complex
  Hom-associative Dialgebras*, arXiv:2305.04041 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Commuting with iterates of $\alpha$ and $\alpha^k$-derivations -/

section AlphaPowDerivationSemiring
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
namespace HomDialgebra

/-- Any $R$-linear endomorphism $T$ commuting with `H.homMap` commutes with `H.homMap ^ m`. -/
theorem commute_homMap_pow {H : HomDialgebra R A} {T : A →ₗ[R] A}
    (hT : T.comp H.homMap = H.homMap.comp T) (m : ℕ) :
    T.comp (H.homMap ^ m) = (H.homMap ^ m).comp T :=
  (Module.End.commute_pow_left_of_commute hT.symm m).symm

/-- Pointwise form of `HomDialgebra.commute_homMap_pow`: $T(\alpha^m(x)) = \alpha^m(T(x))$. -/
theorem commute_homMap_pow_apply {H : HomDialgebra R A} {T : A →ₗ[R] A}
    (hT : T.comp H.homMap = H.homMap.comp T) (m : ℕ) (x : A) :
    T ((H.homMap ^ m) x) = (H.homMap ^ m) (T x) :=
  DFunLike.congr_fun (commute_homMap_pow hT m) x

/-- An $R$-linear map $D : A \to_R A$ is an $\alpha^k$-derivation of a Hom-associative dialgebra $H$
if $D \circ \alpha = \alpha \circ D$ and $D$ satisfies the $\alpha^k$-twisted Leibniz rules for
both `leftMul` ($\dashv$) and `rightMul` ($\vdash$). -/
@[expose] def IsAlphaPowDerivation (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A) : Prop :=
  (D.comp H.homMap = H.homMap.comp D) ∧
    (∀ x y : A, D (H.leftMul x y) =
      H.leftMul (D x) ((H.homMap ^ k) y) + H.leftMul ((H.homMap ^ k) x) (D y)) ∧
    ∀ x y : A, D (H.rightMul x y) =
      H.rightMul (D x) ((H.homMap ^ k) y) + H.rightMul ((H.homMap ^ k) x) (D y)

theorem isAlphaPowDerivation_def (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A) :
    H.IsAlphaPowDerivation k D = ((D.comp H.homMap = H.homMap.comp D) ∧
      (∀ x y : A, D (H.leftMul x y) =
        H.leftMul (D x) ((H.homMap ^ k) y) + H.leftMul ((H.homMap ^ k) x) (D y)) ∧
      ∀ x y : A, D (H.rightMul x y) =
        H.rightMul (D x) ((H.homMap ^ k) y) + H.rightMul ((H.homMap ^ k) x) (D y)) := rfl

@[simp, grind =] lemma isAlphaPowDerivation_iff {H : HomDialgebra R A} {k : ℕ} {D : A →ₗ[R] A} :
    H.IsAlphaPowDerivation k D ↔ (D.comp H.homMap = H.homMap.comp D) ∧
      (∀ x y : A, D (H.leftMul x y) =
        H.leftMul (D x) ((H.homMap ^ k) y) + H.leftMul ((H.homMap ^ k) x) (D y)) ∧
      ∀ x y : A, D (H.rightMul x y) =
        H.rightMul (D x) ((H.homMap ^ k) y) + H.rightMul ((H.homMap ^ k) x) (D y) := Iff.rfl

/-- Specialization of `IsAlphaPowDerivation` at $k = 0$ (untwisted Leibniz rules). -/
theorem isAlphaPowDerivation_zero_iff {H : HomDialgebra R A} {D : A →ₗ[R] A} :
    H.IsAlphaPowDerivation 0 D ↔ (D.comp H.homMap = H.homMap.comp D) ∧
      (∀ x y : A, D (H.leftMul x y) = H.leftMul (D x) y + H.leftMul x (D y)) ∧
      ∀ x y : A, D (H.rightMul x y) = H.rightMul (D x) y + H.rightMul x (D y) := by
  simp [IsAlphaPowDerivation]

/-- Specialization of `IsAlphaPowDerivation` at $k = 1$ ($\alpha$-derivations). -/
theorem isAlphaPowDerivation_one_iff {H : HomDialgebra R A} {D : A →ₗ[R] A} :
    H.IsAlphaPowDerivation 1 D ↔ (D.comp H.homMap = H.homMap.comp D) ∧
      (∀ x y : A, D (H.leftMul x y) = H.leftMul (D x) (H.homMap y) + H.leftMul (H.homMap x) (D y)) ∧
      ∀ x y : A, D (H.rightMul x y) =
        H.rightMul (D x) (H.homMap y) + H.rightMul (H.homMap x) (D y) := by
  simp [IsAlphaPowDerivation]

namespace IsAlphaPowDerivation
/-- Every $\alpha^k$-derivation commutes with the twisting map $\alpha$. -/
theorem comm_homMap {H : HomDialgebra R A} {k : ℕ} {D : A →ₗ[R] A}
    (hD : H.IsAlphaPowDerivation k D) : D.comp H.homMap = H.homMap.comp D := hD.1

/-- Pointwise commutation $D(\alpha(x)) = \alpha(D(x))$ for an $\alpha^k$-derivation $D$. -/
theorem comm_homMap_apply {H : HomDialgebra R A} {k : ℕ} {D : A →ₗ[R] A}
    (hD : H.IsAlphaPowDerivation k D) (x : A) : D (H.homMap x) = H.homMap (D x) :=
  DFunLike.congr_fun hD.1 x

/-- Every $\alpha^k$-derivation commutes pointwise with all iterates $\alpha^m$. -/
theorem comm_homMap_pow_apply {H : HomDialgebra R A} {k : ℕ} {D : A →ₗ[R] A}
    (hD : H.IsAlphaPowDerivation k D) (m : ℕ) (x : A) :
    D ((H.homMap ^ m) x) = (H.homMap ^ m) (D x) := commute_homMap_pow_apply hD.1 m x

/-- Left-product $\alpha^k$-Leibniz rule for an $\alpha^k$-derivation. -/
theorem map_leftMul {H : HomDialgebra R A} {k : ℕ} {D : A →ₗ[R] A}
    (hD : H.IsAlphaPowDerivation k D) (x y : A) :
    D (H.leftMul x y) = H.leftMul (D x) ((H.homMap ^ k) y) + H.leftMul ((H.homMap ^ k) x) (D y) :=
  hD.2.1 x y

/-- Right-product $\alpha^k$-Leibniz rule for an $\alpha^k$-derivation. -/
theorem map_rightMul {H : HomDialgebra R A} {k : ℕ} {D : A →ₗ[R] A}
    (hD : H.IsAlphaPowDerivation k D) (x y : A) :
    D (H.rightMul x y) =
      H.rightMul (D x) ((H.homMap ^ k) y) + H.rightMul ((H.homMap ^ k) x) (D y) := hD.2.2 x y

/-- Sum of two $\alpha^k$-derivations is an $\alpha^k$-derivation. -/
theorem add {H : HomDialgebra R A} {k : ℕ} {D₁ D₂ : A →ₗ[R] A}
    (h₁ : H.IsAlphaPowDerivation k D₁) (h₂ : H.IsAlphaPowDerivation k D₂) :
    H.IsAlphaPowDerivation k (D₁ + D₂) :=
  ⟨by rw [LinearMap.add_comp, LinearMap.comp_add, h₁.1, h₂.1],
    fun x y ↦ by simp only [LinearMap.add_apply, h₁.map_leftMul, h₂.map_leftMul, map_add]; abel,
    fun x y ↦ by simp only [LinearMap.add_apply, h₁.map_rightMul, h₂.map_rightMul, map_add]; abel⟩

/-- Scalar multiple of an $\alpha^k$-derivation is an $\alpha^k$-derivation. -/
theorem smul {H : HomDialgebra R A} {k : ℕ} {D : A →ₗ[R] A}
    (hD : H.IsAlphaPowDerivation k D) (r : R) : H.IsAlphaPowDerivation k (r • D) :=
  ⟨by rw [LinearMap.smul_comp, LinearMap.comp_smul, hD.1],
    fun x y ↦ by simp only [LinearMap.smul_apply, hD.map_leftMul, smul_add, map_smul],
    fun x y ↦ by simp only [LinearMap.smul_apply, hD.map_rightMul, smul_add, map_smul]⟩
end IsAlphaPowDerivation

/-- The zero endomorphism is an $\alpha^k$-derivation for every $k \in \mathbb{N}$. -/
theorem isAlphaPowDerivation_zero (H : HomDialgebra R A) (k : ℕ) :
    H.IsAlphaPowDerivation k (0 : A →ₗ[R] A) := ⟨by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- The $R$-submodule $\mathrm{Der}_{\alpha^k}(H) \subseteq \mathrm{End}_R(A)$ of all
$\alpha^k$-derivations of a Hom-associative dialgebra $H$. -/
@[expose] def derivationSubmodule (H : HomDialgebra R A) (k : ℕ) : Submodule R (A →ₗ[R] A) :=
  ⟨⟨⟨{D | H.IsAlphaPowDerivation k D}, fun h₁ h₂ ↦ h₁.add h₂⟩,
    H.isAlphaPowDerivation_zero k⟩, fun r _ hD ↦ hD.smul r⟩

@[simp, grind =] lemma mem_derivationSubmodule_iff {H : HomDialgebra R A} {k : ℕ}
    {D : A →ₗ[R] A} : D ∈ H.derivationSubmodule k ↔ H.IsAlphaPowDerivation k D := Iff.rfl

end HomDialgebra
end AlphaPowDerivationSemiring

/-! ### 2. Graded commutator closure and inner $\alpha^{k+1}$-derivations -/

section GradedCommutatorAndAdjoint
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
namespace HomDialgebra
namespace IsAlphaPowDerivation

/-- Negation of an $\alpha^k$-derivation is an $\alpha^k$-derivation. -/
theorem neg {H : HomDialgebra R A} {k : ℕ} {D : A →ₗ[R] A}
    (hD : H.IsAlphaPowDerivation k D) : H.IsAlphaPowDerivation k (-D) := by
  simpa using hD.smul (-1 : R)

/-- Difference of two $\alpha^k$-derivations is an $\alpha^k$-derivation. -/
theorem sub {H : HomDialgebra R A} {k : ℕ} {D₁ D₂ : A →ₗ[R] A}
    (h₁ : H.IsAlphaPowDerivation k D₁) (h₂ : H.IsAlphaPowDerivation k D₂) :
    H.IsAlphaPowDerivation k (D₁ - D₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg

private lemma commutator_map_mul {α D D' : A →ₗ[R] A} {k s : ℕ} (μ : A →ₗ[R] A →ₗ[R] A)
    (hDα : D.comp α = α.comp D) (hD'α : D'.comp α = α.comp D')
    (hDμ : ∀ x y : A, D (μ x y) = μ (D x) ((α ^ k) y) + μ ((α ^ k) x) (D y))
    (hD'μ : ∀ x y : A, D' (μ x y) = μ (D' x) ((α ^ s) y) + μ ((α ^ s) x) (D' y)) (x y : A) :
    (D.comp D' - D'.comp D) (μ x y) = μ ((D.comp D' - D'.comp D) x) ((α ^ (k + s)) y) +
      μ ((α ^ (k + s)) x) ((D.comp D' - D'.comp D) y) := by
  have hDs : ∀ u : A, D ((α ^ s) u) = (α ^ s) (D u) :=
    fun u ↦ DFunLike.congr_fun (Module.End.commute_pow_left_of_commute hDα.symm s).symm u
  have hD'k : ∀ u : A, D' ((α ^ k) u) = (α ^ k) (D' u) :=
    fun u ↦ DFunLike.congr_fun (Module.End.commute_pow_left_of_commute hD'α.symm k).symm u
  have hks : ∀ u : A, (α ^ k) ((α ^ s) u) = (α ^ (k + s)) u := fun u ↦ by
    rw [pow_add, mul_apply_eq_comp]
  have hsk : ∀ u : A, (α ^ s) ((α ^ k) u) = (α ^ (k + s)) u := fun u ↦ by
    rw [add_comm, pow_add, mul_apply_eq_comp]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hD'μ, hDμ, map_add, map_sub,
    LinearMap.sub_apply, hDs, hD'k, hks, hsk]; abel

/-- Graded commutator closure: if $D \in \mathrm{Der}_{\alpha^k}(H)$ and
$D' \in \mathrm{Der}_{\alpha^s}(H)$, then $[D, D'] = D \circ D' - D' \circ D$ belongs to
$\mathrm{Der}_{\alpha^{k+s}}(H)$. -/
theorem commutator {H : HomDialgebra R A} {k s : ℕ} {D D' : A →ₗ[R] A}
    (hD : H.IsAlphaPowDerivation k D) (hD' : H.IsAlphaPowDerivation s D') :
    H.IsAlphaPowDerivation (k + s) (D.comp D' - D'.comp D) := by
  refine ⟨?_, commutator_map_mul H.leftMul hD.1 hD'.1 hD.map_leftMul hD'.map_leftMul,
    commutator_map_mul H.rightMul hD.1 hD'.1 hD.map_rightMul hD'.map_rightMul⟩
  ext x; simp only [LinearMap.sub_apply, LinearMap.comp_apply, hD.comm_homMap_apply,
    hD'.comm_homMap_apply, map_sub]

/-- Untwisted derivations ($k = 0$) are closed under the endomorphism commutator bracket. -/
theorem commutator_zero {H : HomDialgebra R A} {D D' : A →ₗ[R] A}
    (hD : H.IsAlphaPowDerivation 0 D) (hD' : H.IsAlphaPowDerivation 0 D') :
    H.IsAlphaPowDerivation 0 (D.comp D' - D'.comp D) := hD.commutator hD'
end IsAlphaPowDerivation

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Untwisted derivations $\mathrm{Der}_{\alpha^0}(H)$ form a Lie $R$-subalgebra of
$\mathrm{End}_R(A)$ under the commutator bracket. -/
@[expose] def derivationLieSubalgebra (H : HomDialgebra R A) :
    LieSubalgebra R (Module.End R A) where
  toSubmodule := H.derivationSubmodule 0
  lie_mem' hD hD' := by
    rw [Ring.lie_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    exact hD.commutator_zero hD'

attribute [local instance 100] LieRing.ofAssociativeRing in
@[simp, grind =] lemma mem_derivationLieSubalgebra_iff {H : HomDialgebra R A}
    {D : Module.End R A} : D ∈ H.derivationLieSubalgebra ↔ H.IsAlphaPowDerivation 0 D := Iff.rfl

/-- The $k$-twisted adjoint $R$-linear map $\mathrm{ad}_f^{(k)}(g) = \alpha^k(g) \dashv f -
f \vdash \alpha^k(g)$ on a Hom-associative dialgebra $H$. -/
@[expose] def twistedAdjoint (H : HomDialgebra R A) (k : ℕ) (f : A) : A →ₗ[R] A :=
  H.leftMul.flip f ∘ₗ (H.homMap ^ k) - H.rightMul f ∘ₗ (H.homMap ^ k)

theorem twistedAdjoint_def (H : HomDialgebra R A) (k : ℕ) (f : A) :
    H.twistedAdjoint k f =
      H.leftMul.flip f ∘ₗ (H.homMap ^ k) - H.rightMul f ∘ₗ (H.homMap ^ k) := rfl

@[simp, grind =] theorem twistedAdjoint_apply (H : HomDialgebra R A) (k : ℕ) (f g : A) :
    H.twistedAdjoint k f g = H.leftMul ((H.homMap ^ k) g) f - H.rightMul f ((H.homMap ^ k) g) :=
  rfl

/-- In a multiplicative Hom-associative dialgebra $H$, for every $f \in A$ with $\alpha(f) = f$ and
every $k \in \mathbb{N}$, the $k$-twisted adjoint map $\mathrm{ad}_f^{(k)}$ is an inner
$\alpha^{k+1}$-derivation of $H$. -/
theorem IsMultiplicative.isAlphaPowDerivation_twistedAdjoint {H : HomDialgebra R A}
    (hH : H.IsMultiplicative) (k : ℕ) {f : A} (hf : H.homMap f = f) :
    H.IsAlphaPowDerivation (k + 1) (H.twistedAdjoint k f) := by
  have hpow : ∀ x : A, (H.homMap ^ (k + 1)) x = H.homMap ((H.homMap ^ k) x) := fun x ↦ by
    rw [Module.End.iterate_succ', LinearMap.comp_apply]
  have hcomm : ∀ x : A, (H.homMap ^ k) (H.homMap x) = H.homMap ((H.homMap ^ k) x) := fun x ↦ by
    rw [← LinearMap.comp_apply, ← Module.End.iterate_succ, Module.End.iterate_succ',
      LinearMap.comp_apply]
  refine ⟨?_, fun g h ↦ ?_, fun g h ↦ ?_⟩
  · ext g; simp only [LinearMap.comp_apply, twistedAdjoint_apply, map_sub, hH.1, hH.2, hf, hcomm]
  · simp only [twistedAdjoint_apply, hpow, hH.pow_leftMul, map_sub, LinearMap.sub_apply]
    set u := (H.homMap ^ k) g; set v := (H.homMap ^ k) h
    have h1 : H.leftMul (H.leftMul u v) f = H.leftMul (H.homMap u) (H.leftMul v f) := by
      rw [← hf, H.left_left_homAssoc u v f, hf]
    have h2 : H.rightMul f (H.leftMul u v) = H.leftMul (H.rightMul f u) (H.homMap v) := by
      rw [← hf, ← H.right_left_homAssoc f u v, hf]
    rw [h1, h2, H.left_right_homAssoc u f v]; abel
  · simp only [twistedAdjoint_apply, hpow, hH.pow_rightMul, map_sub, LinearMap.sub_apply]
    set u := (H.homMap ^ k) g; set v := (H.homMap ^ k) h
    have h1 : H.leftMul (H.rightMul u v) f = H.rightMul (H.homMap u) (H.leftMul v f) := by
      rw [← hf, H.right_left_homAssoc u v f, hf]
    have h2 : H.rightMul f (H.rightMul u v) = H.rightMul (H.rightMul f u) (H.homMap v) := by
      rw [← hf, ← H.right_right_homAssoc f u v, hf]
    rw [h1, h2, H.left_right_right_homAssoc u f v]; abel

end HomDialgebra
end GradedCommutatorAndAdjoint

/-! ### 3. Hom-associative triple systems from multiplicative Hom-dialgebras -/

section HomAssocTripleSystems
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- An $R$-trilinear operation $\mu : A \to_R A \to_R A \to_R A$ together with a twisting map
$\beta : A \to_R A$ forms a Hom-associative triple system if
$\mu(\mu(x, y, z), \beta(u), \beta(w)) = \mu(\beta(x), \mu(y, z, u), \beta(w)) =
\mu(\beta(x), \beta(y), \mu(z, u, w))$ for all $x, y, z, u, w \in A$. -/
@[expose] def IsHomAssocTripleSystem (μ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (β : A →ₗ[R] A) : Prop :=
  (∀ x y z u w : A, μ (μ x y z) (β u) (β w) = μ (β x) (μ y z u) (β w)) ∧
    ∀ x y z u w : A, μ (μ x y z) (β u) (β w) = μ (β x) (β y) (μ z u w)

theorem isHomAssocTripleSystem_def (μ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A) (β : A →ₗ[R] A) :
    IsHomAssocTripleSystem μ β =
      ((∀ x y z u w : A, μ (μ x y z) (β u) (β w) = μ (β x) (μ y z u) (β w)) ∧
        ∀ x y z u w : A, μ (μ x y z) (β u) (β w) = μ (β x) (β y) (μ z u w)) := rfl

@[simp, grind =] lemma isHomAssocTripleSystem_iff {μ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A}
    {β : A →ₗ[R] A} : IsHomAssocTripleSystem μ β ↔
      (∀ x y z u w : A, μ (μ x y z) (β u) (β w) = μ (β x) (μ y z u) (β w)) ∧
        ∀ x y z u w : A, μ (μ x y z) (β u) (β w) = μ (β x) (β y) (μ z u w) := Iff.rfl

private lemma isHomAssocTripleSystem_of_homAssoc
    {m : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A} {μ : A →ₗ[R] A →ₗ[R] A →ₗ[R] A}
    (hμ : ∀ x y z : A, μ x y z = m (m x y) (α z))
    (hm : ∀ x y z : A, m (m x y) (α z) = m (α x) (m y z))
    (hα : ∀ x y : A, α (m x y) = m (α x) (α y)) : IsHomAssocTripleSystem μ (α ^ 2) := by
  have hsq : ∀ x : A, (α ^ 2) x = α (α x) := fun x ↦ by rw [pow_two, mul_apply_eq_comp]
  refine ⟨fun x y z u w ↦ ?_, fun x y z u w ↦ ?_⟩
  · simp only [hμ, hsq]; rw [hm x y z, hm (α x) (m y z) (α u)]
  · simp only [hμ, hsq]
    rw [hm (m (m x y) (α z)) (α (α u)) (α (α w)), hm x y z, hα (α x) (m y z),
      ← hα (α u) (α w), hm (α (α x)) (α (m y z)) (m (α u) (α w)), ← hα u w, hα y z,
      hm (α y) (α z) (m u w), ← hm z u w, ← hm (α (α x)) (α (α y)) (m (m z u) (α w))]

namespace HomDialgebra

/-- Left Hom-triple product $(x, y, z) \mapsto (x \dashv y) \dashv \alpha(z)$ on $H$. -/
def leftTripleMul (H : HomDialgebra R A) : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ H.leftMul (H.leftMul x y) ∘ₗ H.homMap)
    (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul])
    (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul])

@[simp, grind =] theorem leftTripleMul_apply (H : HomDialgebra R A) (x y z : A) :
    H.leftTripleMul x y z = H.leftMul (H.leftMul x y) (H.homMap z) := by rfl

/-- Right Hom-triple product $(x, y, z) \mapsto (x \vdash y) \vdash \alpha(z)$ on $H$. -/
def rightTripleMul (H : HomDialgebra R A) : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ H.rightMul (H.rightMul x y) ∘ₗ H.homMap)
    (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul])
    (fun _ _ _ ↦ by ext; simp [map_add]) (fun _ _ _ ↦ by ext; simp [map_smul])

@[simp, grind =] theorem rightTripleMul_apply (H : HomDialgebra R A) (x y z : A) :
    H.rightTripleMul x y z = H.rightMul (H.rightMul x y) (H.homMap z) := by rfl

private lemma fivefold_homAssoc {m : A →ₗ[R] A →ₗ[R] A} {α : A →ₗ[R] A}
    (hm : ∀ x y z : A, m (m x y) (α z) = m (α x) (m y z)) (x y z u w : A) :
    m (m (m (m x y) (α z)) ((α ^ 2) u)) ((α ^ 3) w) =
      m (m (m (α x) (m y z)) ((α ^ 2) u)) ((α ^ 3) w) ∧
    m (m (m (α x) (m y z)) ((α ^ 2) u)) ((α ^ 3) w) =
      m ((α ^ 3) x) (m (m (α y) (m z u)) ((α ^ 2) w)) := by
  have hsq : ∀ a : A, (α ^ 2) a = α (α a) := fun a ↦ by rw [pow_two, mul_apply_eq_comp]
  have hcube : ∀ a : A, (α ^ 3) a = α ((α ^ 2) a) := fun a ↦ by
    rw [Module.End.iterate_succ', LinearMap.comp_apply]
  refine ⟨by rw [hm x y z], ?_⟩
  rw [hcube w, hcube x, hsq u, hsq x, hm (α x) (m y z) (α u), ← hm y z u, hm]

/-- Five-fold Hom-associative identity for `leftMul`:
$(((x \dashv y) \dashv \alpha z) \dashv \alpha^2 u) \dashv \alpha^3 w =
((\alpha x \dashv (y \dashv z)) \dashv \alpha^2 u) \dashv \alpha^3 w =
\alpha^3 x \dashv ((\alpha y \dashv (z \dashv u)) \dashv \alpha^2 w)$. -/
theorem leftMul_fivefold_homAssoc (H : HomDialgebra R A) (x y z u w : A) :
    H.leftMul (H.leftMul (H.leftMul (H.leftMul x y) (H.homMap z)) ((H.homMap ^ 2) u))
        ((H.homMap ^ 3) w) =
      H.leftMul (H.leftMul (H.leftMul (H.homMap x) (H.leftMul y z)) ((H.homMap ^ 2) u))
        ((H.homMap ^ 3) w) ∧
    H.leftMul (H.leftMul (H.leftMul (H.homMap x) (H.leftMul y z)) ((H.homMap ^ 2) u))
        ((H.homMap ^ 3) w) =
      H.leftMul ((H.homMap ^ 3) x)
        (H.leftMul (H.leftMul (H.homMap y) (H.leftMul z u)) ((H.homMap ^ 2) w)) :=
  fivefold_homAssoc H.left_left_homAssoc x y z u w

/-- Five-fold Hom-associative identity for `rightMul`:
$(((x \vdash y) \vdash \alpha z) \vdash \alpha^2 u) \vdash \alpha^3 w =
((\alpha x \vdash (y \vdash z)) \vdash \alpha^2 u) \vdash \alpha^3 w =
\alpha^3 x \vdash ((\alpha y \vdash (z \vdash u)) \vdash \alpha^2 w)$. -/
theorem rightMul_fivefold_homAssoc (H : HomDialgebra R A) (x y z u w : A) :
    H.rightMul (H.rightMul (H.rightMul (H.rightMul x y) (H.homMap z)) ((H.homMap ^ 2) u))
        ((H.homMap ^ 3) w) =
      H.rightMul (H.rightMul (H.rightMul (H.homMap x) (H.rightMul y z)) ((H.homMap ^ 2) u))
        ((H.homMap ^ 3) w) ∧
    H.rightMul (H.rightMul (H.rightMul (H.homMap x) (H.rightMul y z)) ((H.homMap ^ 2) u))
        ((H.homMap ^ 3) w) =
      H.rightMul ((H.homMap ^ 3) x)
        (H.rightMul (H.rightMul (H.homMap y) (H.rightMul z u)) ((H.homMap ^ 2) w)) :=
  fivefold_homAssoc H.right_right_homAssoc x y z u w

/-- In any multiplicative Hom-associative dialgebra $H$, `H.leftTripleMul` with twisting map
`H.homMap ^ 2` satisfies `IsHomAssocTripleSystem`. -/
theorem IsMultiplicative.isHomAssocTripleSystem_leftTripleMul {H : HomDialgebra R A}
    (hH : H.IsMultiplicative) : IsHomAssocTripleSystem H.leftTripleMul (H.homMap ^ 2) :=
  isHomAssocTripleSystem_of_homAssoc H.leftTripleMul_apply H.left_left_homAssoc hH.1

/-- In any multiplicative Hom-associative dialgebra $H$, `H.rightTripleMul` with twisting map
`H.homMap ^ 2` satisfies `IsHomAssocTripleSystem`. -/
theorem IsMultiplicative.isHomAssocTripleSystem_rightTripleMul {H : HomDialgebra R A}
    (hH : H.IsMultiplicative) : IsHomAssocTripleSystem H.rightTripleMul (H.homMap ^ 2) :=
  isHomAssocTripleSystem_of_homAssoc H.rightTripleMul_apply H.right_right_homAssoc hH.2

end HomDialgebra
end HomAssocTripleSystems

/-! ### 4. Associative, Jordan, and generalized triple $\alpha^k$-derivations -/

section TripleDerivations
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma sub3_eq_zero_iff {a b c d : A} : a - b - c - d = 0 ↔ a = b + c + d := by
  rw [sub_eq_zero, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  constructor <;> intro h <;> rw [h] <;> abel

namespace HomDialgebra

/-- Left triple $\alpha^k$-derivation defect $\Delta_\dashv^{(k)}(D; x, y, z) =
D((x \dashv y) \dashv z) - (D x \dashv \alpha^k y) \dashv \alpha^k z -
(\alpha^k x \dashv D y) \dashv \alpha^k z - (\alpha^k x \dashv \alpha^k y) \dashv D z$. -/
@[expose] def leftTripleDefect (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A) (x y z : A) : A :=
  D (H.leftMul (H.leftMul x y) z) -
    H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) -
    H.leftMul (H.leftMul ((H.homMap ^ k) x) (D y)) ((H.homMap ^ k) z) -
    H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (D z)

theorem leftTripleDefect_def (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A) (x y z : A) :
    H.leftTripleDefect k D x y z = D (H.leftMul (H.leftMul x y) z) -
      H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) -
      H.leftMul (H.leftMul ((H.homMap ^ k) x) (D y)) ((H.homMap ^ k) z) -
      H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (D z) := rfl

@[simp, grind =] lemma leftTripleDefect_eq_zero_iff {H : HomDialgebra R A} {k : ℕ}
    {D : A →ₗ[R] A} {x y z : A} :
    H.leftTripleDefect k D x y z = 0 ↔ D (H.leftMul (H.leftMul x y) z) =
      H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) +
        H.leftMul (H.leftMul ((H.homMap ^ k) x) (D y)) ((H.homMap ^ k) z) +
        H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (D z) := sub3_eq_zero_iff

/-- Right triple $\alpha^k$-derivation defect $\Delta_\vdash^{(k)}(D; x, y, z) =
D((x \vdash y) \vdash z) - (D x \vdash \alpha^k y) \vdash \alpha^k z -
(\alpha^k x \vdash D y) \vdash \alpha^k z - (\alpha^k x \vdash \alpha^k y) \vdash D z$. -/
@[expose] def rightTripleDefect (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A) (x y z : A) : A :=
  D (H.rightMul (H.rightMul x y) z) -
    H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) -
    H.rightMul (H.rightMul ((H.homMap ^ k) x) (D y)) ((H.homMap ^ k) z) -
    H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (D z)

theorem rightTripleDefect_def (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A) (x y z : A) :
    H.rightTripleDefect k D x y z = D (H.rightMul (H.rightMul x y) z) -
      H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) -
      H.rightMul (H.rightMul ((H.homMap ^ k) x) (D y)) ((H.homMap ^ k) z) -
      H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (D z) := rfl

@[simp, grind =] lemma rightTripleDefect_eq_zero_iff {H : HomDialgebra R A} {k : ℕ}
    {D : A →ₗ[R] A} {x y z : A} :
    H.rightTripleDefect k D x y z = 0 ↔ D (H.rightMul (H.rightMul x y) z) =
      H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) +
        H.rightMul (H.rightMul ((H.homMap ^ k) x) (D y)) ((H.homMap ^ k) z) +
        H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (D z) := sub3_eq_zero_iff

/-- Generalized left triple $\alpha^k$-derivation defect $\Delta_\dashv^{(k)}(D, \delta; x, y, z) =
D((x \dashv y) \dashv z) - (D x \dashv \alpha^k y) \dashv \alpha^k z -
(\alpha^k x \dashv \delta y) \dashv \alpha^k z - (\alpha^k x \dashv \alpha^k y) \dashv \delta z$. -/
@[expose] def genLeftTripleDefect (H : HomDialgebra R A) (k : ℕ) (D δ : A →ₗ[R] A)
    (x y z : A) : A :=
  D (H.leftMul (H.leftMul x y) z) -
    H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) -
    H.leftMul (H.leftMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) -
    H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z)

theorem genLeftTripleDefect_def (H : HomDialgebra R A) (k : ℕ) (D δ : A →ₗ[R] A) (x y z : A) :
    H.genLeftTripleDefect k D δ x y z = D (H.leftMul (H.leftMul x y) z) -
      H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) -
      H.leftMul (H.leftMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) -
      H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z) := rfl

@[simp, grind =] lemma genLeftTripleDefect_self (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A)
    (x y z : A) : H.genLeftTripleDefect k D D x y z = H.leftTripleDefect k D x y z := rfl

@[simp, grind =] lemma genLeftTripleDefect_eq_zero_iff {H : HomDialgebra R A} {k : ℕ}
    {D δ : A →ₗ[R] A} {x y z : A} :
    H.genLeftTripleDefect k D δ x y z = 0 ↔ D (H.leftMul (H.leftMul x y) z) =
      H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) +
        H.leftMul (H.leftMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) +
        H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z) := sub3_eq_zero_iff

/-- Generalized right triple $\alpha^k$-derivation defect $\Delta_\vdash^{(k)}(D, \delta; x, y, z) =
D((x \vdash y) \vdash z) - (D x \vdash \alpha^k y) \vdash \alpha^k z -
(\alpha^k x \vdash \delta y) \vdash \alpha^k z -
(\alpha^k x \vdash \alpha^k y) \vdash \delta z$. -/
@[expose] def genRightTripleDefect (H : HomDialgebra R A) (k : ℕ) (D δ : A →ₗ[R] A)
    (x y z : A) : A :=
  D (H.rightMul (H.rightMul x y) z) -
    H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) -
    H.rightMul (H.rightMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) -
    H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z)

theorem genRightTripleDefect_def (H : HomDialgebra R A) (k : ℕ) (D δ : A →ₗ[R] A) (x y z : A) :
    H.genRightTripleDefect k D δ x y z = D (H.rightMul (H.rightMul x y) z) -
      H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) -
      H.rightMul (H.rightMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) -
      H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z) := rfl

@[simp, grind =] lemma genRightTripleDefect_self (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A)
    (x y z : A) : H.genRightTripleDefect k D D x y z = H.rightTripleDefect k D x y z := rfl

@[simp, grind =] lemma genRightTripleDefect_eq_zero_iff {H : HomDialgebra R A} {k : ℕ}
    {D δ : A →ₗ[R] A} {x y z : A} :
    H.genRightTripleDefect k D δ x y z = 0 ↔ D (H.rightMul (H.rightMul x y) z) =
      H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) +
        H.rightMul (H.rightMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) +
        H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z) := sub3_eq_zero_iff

/-- An $R$-linear map $D \in \mathrm{End}_R(A)$ is an associative triple $\alpha^k$-derivation of
$H$ if $D \circ \alpha = \alpha \circ D$ and both `leftTripleDefect` and `rightTripleDefect` vanish
identically on $A^3$. -/
@[expose] def IsAssocTripleDerivation (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A) : Prop :=
  (D.comp H.homMap = H.homMap.comp D) ∧
    (∀ x y z : A, H.leftTripleDefect k D x y z = 0) ∧
    ∀ x y z : A, H.rightTripleDefect k D x y z = 0

theorem isAssocTripleDerivation_def (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A) :
    H.IsAssocTripleDerivation k D = ((D.comp H.homMap = H.homMap.comp D) ∧
      (∀ x y z : A, H.leftTripleDefect k D x y z = 0) ∧
      ∀ x y z : A, H.rightTripleDefect k D x y z = 0) := rfl

@[simp, grind =] lemma isAssocTripleDerivation_iff {H : HomDialgebra R A} {k : ℕ} {D : A →ₗ[R] A} :
    H.IsAssocTripleDerivation k D ↔ (D.comp H.homMap = H.homMap.comp D) ∧
      (∀ x y z : A, H.leftTripleDefect k D x y z = 0) ∧
      ∀ x y z : A, H.rightTripleDefect k D x y z = 0 := Iff.rfl

/-- An $R$-linear map $D \in \mathrm{End}_R(A)$ is a Jordan triple $\alpha^k$-derivation of $H$ if
$D \circ \alpha = \alpha \circ D$ and $\Delta_\dashv^{(k)}(D; x, y, x) = 0 =
\Delta_\vdash^{(k)}(D; x, y, x)$ for all $x, y \in A$. -/
@[expose] def IsJordanTripleDerivation (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A) : Prop :=
  (D.comp H.homMap = H.homMap.comp D) ∧
    (∀ x y : A, H.leftTripleDefect k D x y x = 0) ∧ ∀ x y : A, H.rightTripleDefect k D x y x = 0

theorem isJordanTripleDerivation_def (H : HomDialgebra R A) (k : ℕ) (D : A →ₗ[R] A) :
    H.IsJordanTripleDerivation k D = ((D.comp H.homMap = H.homMap.comp D) ∧
      (∀ x y : A, H.leftTripleDefect k D x y x = 0) ∧
      ∀ x y : A, H.rightTripleDefect k D x y x = 0) := rfl

@[simp, grind =] lemma isJordanTripleDerivation_iff {H : HomDialgebra R A} {k : ℕ}
    {D : A →ₗ[R] A} : H.IsJordanTripleDerivation k D ↔ (D.comp H.homMap = H.homMap.comp D) ∧
      (∀ x y : A, H.leftTripleDefect k D x y x = 0) ∧
      ∀ x y : A, H.rightTripleDefect k D x y x = 0 := Iff.rfl

private lemma genTripleDefect_zero (μ : A →ₗ[R] A →ₗ[R] A) (β : A →ₗ[R] A) (x y z : A) :
    (0 : A →ₗ[R] A) (μ (μ x y) z) - μ (μ ((0 : A →ₗ[R] A) x) (β y)) (β z) -
      μ (μ (β x) ((0 : A →ₗ[R] A) y)) (β z) - μ (μ (β x) (β y)) ((0 : A →ₗ[R] A) z) = 0 := by simp

private lemma tripleDefect_add {μ : A →ₗ[R] A →ₗ[R] A} {β D₁ D₂ : A →ₗ[R] A} {x y z : A}
    (h₁ : D₁ (μ (μ x y) z) - μ (μ (D₁ x) (β y)) (β z) -
      μ (μ (β x) (D₁ y)) (β z) - μ (μ (β x) (β y)) (D₁ z) = 0)
    (h₂ : D₂ (μ (μ x y) z) - μ (μ (D₂ x) (β y)) (β z) -
      μ (μ (β x) (D₂ y)) (β z) - μ (μ (β x) (β y)) (D₂ z) = 0) :
    (D₁ + D₂) (μ (μ x y) z) - μ (μ ((D₁ + D₂) x) (β y)) (β z) -
      μ (μ (β x) ((D₁ + D₂) y)) (β z) - μ (μ (β x) (β y)) ((D₁ + D₂) z) = 0 := by
  have key : (D₁ + D₂) (μ (μ x y) z) - μ (μ ((D₁ + D₂) x) (β y)) (β z) -
      μ (μ (β x) ((D₁ + D₂) y)) (β z) - μ (μ (β x) (β y)) ((D₁ + D₂) z) =
      (D₁ (μ (μ x y) z) - μ (μ (D₁ x) (β y)) (β z) -
        μ (μ (β x) (D₁ y)) (β z) - μ (μ (β x) (β y)) (D₁ z)) +
      (D₂ (μ (μ x y) z) - μ (μ (D₂ x) (β y)) (β z) -
        μ (μ (β x) (D₂ y)) (β z) - μ (μ (β x) (β y)) (D₂ z)) := by
    simp only [LinearMap.add_apply, map_add]; abel
  rw [key, h₁, h₂, add_zero]

private lemma tripleDefect_smul {μ : A →ₗ[R] A →ₗ[R] A} {β D : A →ₗ[R] A} (r : R) {x y z : A}
    (h : D (μ (μ x y) z) - μ (μ (D x) (β y)) (β z) -
      μ (μ (β x) (D y)) (β z) - μ (μ (β x) (β y)) (D z) = 0) :
    (r • D) (μ (μ x y) z) - μ (μ ((r • D) x) (β y)) (β z) -
      μ (μ (β x) ((r • D) y)) (β z) - μ (μ (β x) (β y)) ((r • D) z) = 0 := by
  have key : (r • D) (μ (μ x y) z) - μ (μ ((r • D) x) (β y)) (β z) -
      μ (μ (β x) ((r • D) y)) (β z) - μ (μ (β x) (β y)) ((r • D) z) =
      r • (D (μ (μ x y) z) - μ (μ (D x) (β y)) (β z) -
        μ (μ (β x) (D y)) (β z) - μ (μ (β x) (β y)) (D z)) := by
    simp only [LinearMap.smul_apply, map_smul, smul_sub]
  rw [key, h, smul_zero]

/-- The zero endomorphism is an associative triple $\alpha^k$-derivation of $H$. -/
theorem isAssocTripleDerivation_zero (H : HomDialgebra R A) (k : ℕ) :
    H.IsAssocTripleDerivation k (0 : A →ₗ[R] A) :=
  ⟨by simp, genTripleDefect_zero H.leftMul (H.homMap ^ k),
    genTripleDefect_zero H.rightMul (H.homMap ^ k)⟩

/-- Sum of two associative triple $\alpha^k$-derivations is an associative triple
$\alpha^k$-derivation. -/
theorem IsAssocTripleDerivation.add {H : HomDialgebra R A} {k : ℕ} {D₁ D₂ : A →ₗ[R] A}
    (h₁ : H.IsAssocTripleDerivation k D₁) (h₂ : H.IsAssocTripleDerivation k D₂) :
    H.IsAssocTripleDerivation k (D₁ + D₂) :=
  ⟨by rw [LinearMap.add_comp, LinearMap.comp_add, h₁.1, h₂.1],
    fun x y z ↦ tripleDefect_add (h₁.2.1 x y z) (h₂.2.1 x y z),
    fun x y z ↦ tripleDefect_add (h₁.2.2 x y z) (h₂.2.2 x y z)⟩

/-- Scalar multiple of an associative triple $\alpha^k$-derivation is an associative triple
$\alpha^k$-derivation. -/
theorem IsAssocTripleDerivation.smul {H : HomDialgebra R A} {k : ℕ} {D : A →ₗ[R] A}
    (hD : H.IsAssocTripleDerivation k D) (r : R) : H.IsAssocTripleDerivation k (r • D) :=
  ⟨by rw [LinearMap.smul_comp, LinearMap.comp_smul, hD.1],
    fun x y z ↦ tripleDefect_smul r (hD.2.1 x y z),
    fun x y z ↦ tripleDefect_smul r (hD.2.2 x y z)⟩

/-- The zero endomorphism is a Jordan triple $\alpha^k$-derivation of $H$. -/
theorem isJordanTripleDerivation_zero (H : HomDialgebra R A) (k : ℕ) :
    H.IsJordanTripleDerivation k (0 : A →ₗ[R] A) :=
  ⟨by simp, fun x y ↦ genTripleDefect_zero H.leftMul (H.homMap ^ k) x y x,
    fun x y ↦ genTripleDefect_zero H.rightMul (H.homMap ^ k) x y x⟩

/-- Sum of two Jordan triple $\alpha^k$-derivations is a Jordan triple $\alpha^k$-derivation. -/
theorem IsJordanTripleDerivation.add {H : HomDialgebra R A} {k : ℕ} {D₁ D₂ : A →ₗ[R] A}
    (h₁ : H.IsJordanTripleDerivation k D₁) (h₂ : H.IsJordanTripleDerivation k D₂) :
    H.IsJordanTripleDerivation k (D₁ + D₂) :=
  ⟨by rw [LinearMap.add_comp, LinearMap.comp_add, h₁.1, h₂.1],
    fun x y ↦ tripleDefect_add (h₁.2.1 x y) (h₂.2.1 x y),
    fun x y ↦ tripleDefect_add (h₁.2.2 x y) (h₂.2.2 x y)⟩

/-- Scalar multiple of a Jordan triple $\alpha^k$-derivation is a Jordan triple
$\alpha^k$-derivation. -/
theorem IsJordanTripleDerivation.smul {H : HomDialgebra R A} {k : ℕ} {D : A →ₗ[R] A}
    (hD : H.IsJordanTripleDerivation k D) (r : R) : H.IsJordanTripleDerivation k (r • D) :=
  ⟨by rw [LinearMap.smul_comp, LinearMap.comp_smul, hD.1],
    fun x y ↦ tripleDefect_smul r (hD.2.1 x y),
    fun x y ↦ tripleDefect_smul r (hD.2.2 x y)⟩

/-- The $R$-submodule $\mathrm{TDer}_{\alpha^k}(H) \subseteq \mathrm{End}_R(A)$ of associative
triple $\alpha^k$-derivations of $H$. -/
@[expose] def assocTripleDerivationSubmodule (H : HomDialgebra R A) (k : ℕ) :
    Submodule R (A →ₗ[R] A) :=
  ⟨⟨⟨{D | H.IsAssocTripleDerivation k D}, fun h₁ h₂ ↦ h₁.add h₂⟩,
    H.isAssocTripleDerivation_zero k⟩, fun r _ hD ↦ hD.smul r⟩

@[simp, grind =] lemma mem_assocTripleDerivationSubmodule_iff {H : HomDialgebra R A} {k : ℕ}
    {D : A →ₗ[R] A} :
    D ∈ H.assocTripleDerivationSubmodule k ↔ H.IsAssocTripleDerivation k D := Iff.rfl

/-- The $R$-submodule $\mathrm{JTDer}_{\alpha^k}(H) \subseteq \mathrm{End}_R(A)$ of Jordan triple
$\alpha^k$-derivations of $H$. -/
@[expose] def jordanTripleDerivationSubmodule (H : HomDialgebra R A) (k : ℕ) :
    Submodule R (A →ₗ[R] A) :=
  ⟨⟨⟨{D | H.IsJordanTripleDerivation k D}, fun h₁ h₂ ↦ h₁.add h₂⟩,
    H.isJordanTripleDerivation_zero k⟩, fun r _ hD ↦ hD.smul r⟩

@[simp, grind =] lemma mem_jordanTripleDerivationSubmodule_iff {H : HomDialgebra R A} {k : ℕ}
    {D : A →ₗ[R] A} :
    D ∈ H.jordanTripleDerivationSubmodule k ↔ H.IsJordanTripleDerivation k D := Iff.rfl

/-- Every associative triple $\alpha^k$-derivation is a Jordan triple $\alpha^k$-derivation. -/
theorem IsAssocTripleDerivation.isJordanTripleDerivation {H : HomDialgebra R A} {k : ℕ}
    {D : A →ₗ[R] A} (hD : H.IsAssocTripleDerivation k D) : H.IsJordanTripleDerivation k D :=
  ⟨hD.1, fun x y ↦ hD.2.1 x y x, fun x y ↦ hD.2.2 x y x⟩

/-- Submodule inclusion $\mathrm{TDer}_{\alpha^k}(H) \subseteq \mathrm{JTDer}_{\alpha^k}(H)$. -/
theorem assocTripleDerivationSubmodule_le_jordanTripleDerivationSubmodule
    (H : HomDialgebra R A) (k : ℕ) :
    H.assocTripleDerivationSubmodule k ≤ H.jordanTripleDerivationSubmodule k :=
  fun _ hD ↦ hD.isJordanTripleDerivation

/-- In a multiplicative Hom-associative dialgebra $H$, every $\alpha^k$-derivation is an
associative triple $\alpha^k$-derivation. -/
theorem IsMultiplicative.isAssocTripleDerivation_of_isAlphaPowDerivation {H : HomDialgebra R A}
    (hH : H.IsMultiplicative) {k : ℕ} {D : A →ₗ[R] A} (hD : H.IsAlphaPowDerivation k D) :
    H.IsAssocTripleDerivation k D := by
  refine ⟨hD.1, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [leftTripleDefect_eq_zero_iff, hD.map_leftMul, hD.map_leftMul, hH.pow_leftMul, map_add,
      LinearMap.add_apply]
  · rw [rightTripleDefect_eq_zero_iff, hD.map_rightMul, hD.map_rightMul, hH.pow_rightMul, map_add,
      LinearMap.add_apply]

/-- Submodule inclusion $\mathrm{Der}_{\alpha^k}(H) \subseteq \mathrm{TDer}_{\alpha^k}(H)$ for any
multiplicative Hom-associative dialgebra $H$. -/
theorem derivationSubmodule_le_assocTripleDerivationSubmodule {H : HomDialgebra R A}
    (hH : H.IsMultiplicative) (k : ℕ) :
    H.derivationSubmodule k ≤ H.assocTripleDerivationSubmodule k :=
  fun _ hD ↦ hH.isAssocTripleDerivation_of_isAlphaPowDerivation hD

private lemma genDefect_add_swap_eq_zero {μ : A →ₗ[R] A →ₗ[R] A} {β D δ : A →ₗ[R] A}
    (hdiag : ∀ u v : A, D (μ (μ u v) u) - μ (μ (D u) (β v)) (β u) -
      μ (μ (β u) (δ v)) (β u) - μ (μ (β u) (β v)) (δ u) = 0) (x y z : A) :
    (D (μ (μ x y) z) - μ (μ (D x) (β y)) (β z) - μ (μ (β x) (δ y)) (β z) -
      μ (μ (β x) (β y)) (δ z)) +
    (D (μ (μ z y) x) - μ (μ (D z) (β y)) (β x) - μ (μ (β z) (δ y)) (β x) -
      μ (μ (β z) (β y)) (δ x)) = 0 := by
  have hp : D (μ (μ (x + z) y) (x + z)) - μ (μ (D (x + z)) (β y)) (β (x + z)) -
      μ (μ (β (x + z)) (δ y)) (β (x + z)) - μ (μ (β (x + z)) (β y)) (δ (x + z)) =
    (D (μ (μ x y) x) - μ (μ (D x) (β y)) (β x) - μ (μ (β x) (δ y)) (β x) -
      μ (μ (β x) (β y)) (δ x)) +
    (D (μ (μ z y) z) - μ (μ (D z) (β y)) (β z) - μ (μ (β z) (δ y)) (β z) -
      μ (μ (β z) (β y)) (δ z)) +
    ((D (μ (μ x y) z) - μ (μ (D x) (β y)) (β z) - μ (μ (β x) (δ y)) (β z) -
      μ (μ (β x) (β y)) (δ z)) +
    (D (μ (μ z y) x) - μ (μ (D z) (β y)) (β x) - μ (μ (β z) (δ y)) (β x) -
      μ (μ (β z) (β y)) (δ x))) := by simp only [map_add, LinearMap.add_apply]; abel
  rw [hdiag (x + z) y, hdiag x y, hdiag z y, zero_add, zero_add] at hp; exact hp.symm

/-- Outer skew-symmetry $\Delta_\dashv^{(k)}(D; x, y, z) + \Delta_\dashv^{(k)}(D; z, y, x) = 0$
for any Jordan triple $\alpha^k$-derivation $D$. -/
theorem IsJordanTripleDerivation.leftTripleDefect_add_swap_eq_zero {H : HomDialgebra R A} {k : ℕ}
    {D : A →ₗ[R] A} (hD : H.IsJordanTripleDerivation k D) (x y z : A) :
    H.leftTripleDefect k D x y z + H.leftTripleDefect k D z y x = 0 :=
  genDefect_add_swap_eq_zero hD.2.1 x y z

/-- Outer skew-symmetry $\Delta_\vdash^{(k)}(D; x, y, z) + \Delta_\vdash^{(k)}(D; z, y, x) = 0$
for any Jordan triple $\alpha^k$-derivation $D$. -/
theorem IsJordanTripleDerivation.rightTripleDefect_add_swap_eq_zero {H : HomDialgebra R A} {k : ℕ}
    {D : A →ₗ[R] A} (hD : H.IsJordanTripleDerivation k D) (x y z : A) :
    H.rightTripleDefect k D x y z + H.rightTripleDefect k D z y x = 0 :=
  genDefect_add_swap_eq_zero hD.2.2 x y z

private lemma eq_zero_of_add_eq_zero_of_eq {u v : A} (h2 : IsUnit (2 : R))
    (hadd : u + v = 0) (hsym : u = v) : u = 0 := by
  rw [← hsym, ← two_smul R u] at hadd; exact h2.smul_eq_zero.mp hadd

/-- When $2 \in R^\times$, an endomorphism $D$ is an associative triple $\alpha^k$-derivation of
$H$ if and only if $D$ is a Jordan triple $\alpha^k$-derivation whose left and right triple defects
are symmetric in the outer arguments $(x, z)$. -/
theorem isAssocTripleDerivation_iff_isJordanTripleDerivation_and_symm {H : HomDialgebra R A}
    (h2 : IsUnit (2 : R)) (k : ℕ) (D : A →ₗ[R] A) :
    H.IsAssocTripleDerivation k D ↔ H.IsJordanTripleDerivation k D ∧
      (∀ x y z : A, H.leftTripleDefect k D x y z = H.leftTripleDefect k D z y x) ∧
      ∀ x y z : A, H.rightTripleDefect k D x y z = H.rightTripleDefect k D z y x :=
  ⟨fun hD ↦ ⟨hD.isJordanTripleDerivation, fun x y z ↦ by rw [hD.2.1, hD.2.1],
    fun x y z ↦ by rw [hD.2.2, hD.2.2]⟩, fun ⟨hJ, hL, hR⟩ ↦ ⟨hJ.1,
      fun x y z ↦ eq_zero_of_add_eq_zero_of_eq h2 (hJ.leftTripleDefect_add_swap_eq_zero x y z)
        (hL x y z),
      fun x y z ↦ eq_zero_of_add_eq_zero_of_eq h2 (hJ.rightTripleDefect_add_swap_eq_zero x y z)
        (hR x y z)⟩⟩

/-- An $R$-linear map $D \in \mathrm{End}_R(A)$ is a generalized associative triple
$\alpha^k$-derivation of $H$ associated with $\delta \in \mathrm{End}_R(A)$ if
$D \circ \alpha = \alpha \circ D$, $\delta$ is an associative triple $\alpha^k$-derivation of $H$,
and both `genLeftTripleDefect` and `genRightTripleDefect` vanish on $A^3$. -/
@[expose] def IsGenAssocTripleDerivation (H : HomDialgebra R A) (k : ℕ)
    (D δ : A →ₗ[R] A) : Prop :=
  (D.comp H.homMap = H.homMap.comp D) ∧ H.IsAssocTripleDerivation k δ ∧
    (∀ x y z : A, D (H.leftMul (H.leftMul x y) z) =
      H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) +
        H.leftMul (H.leftMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) +
        H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z)) ∧
    ∀ x y z : A, D (H.rightMul (H.rightMul x y) z) =
      H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) +
        H.rightMul (H.rightMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) +
        H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z)

theorem isGenAssocTripleDerivation_def (H : HomDialgebra R A) (k : ℕ) (D δ : A →ₗ[R] A) :
    H.IsGenAssocTripleDerivation k D δ =
      ((D.comp H.homMap = H.homMap.comp D) ∧ H.IsAssocTripleDerivation k δ ∧
        (∀ x y z : A, D (H.leftMul (H.leftMul x y) z) =
          H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) +
            H.leftMul (H.leftMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) +
            H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z)) ∧
        ∀ x y z : A, D (H.rightMul (H.rightMul x y) z) =
          H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) +
            H.rightMul (H.rightMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) +
            H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z)) := rfl

@[simp, grind =] lemma isGenAssocTripleDerivation_iff {H : HomDialgebra R A} {k : ℕ}
    {D δ : A →ₗ[R] A} : H.IsGenAssocTripleDerivation k D δ ↔
      (D.comp H.homMap = H.homMap.comp D) ∧ H.IsAssocTripleDerivation k δ ∧
        (∀ x y z : A, D (H.leftMul (H.leftMul x y) z) =
          H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) +
            H.leftMul (H.leftMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) +
            H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z)) ∧
        ∀ x y z : A, D (H.rightMul (H.rightMul x y) z) =
          H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) z) +
            H.rightMul (H.rightMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) z) +
            H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ z) := Iff.rfl

/-- An $R$-linear map $D \in \mathrm{End}_R(A)$ is a generalized Jordan triple
$\alpha^k$-derivation of $H$ associated with $\delta \in \mathrm{End}_R(A)$ if
$D \circ \alpha = \alpha \circ D$, $\delta$ is a Jordan triple $\alpha^k$-derivation of $H$, and
the generalized triple $\alpha^k$-derivation identities hold for $z = x$. -/
@[expose] def IsGenJordanTripleDerivation (H : HomDialgebra R A) (k : ℕ)
    (D δ : A →ₗ[R] A) : Prop :=
  (D.comp H.homMap = H.homMap.comp D) ∧ H.IsJordanTripleDerivation k δ ∧
    (∀ x y : A, D (H.leftMul (H.leftMul x y) x) =
      H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) x) +
        H.leftMul (H.leftMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) x) +
        H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ x)) ∧
    ∀ x y : A, D (H.rightMul (H.rightMul x y) x) =
      H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) x) +
        H.rightMul (H.rightMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) x) +
        H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ x)

theorem isGenJordanTripleDerivation_def (H : HomDialgebra R A) (k : ℕ) (D δ : A →ₗ[R] A) :
    H.IsGenJordanTripleDerivation k D δ =
      ((D.comp H.homMap = H.homMap.comp D) ∧ H.IsJordanTripleDerivation k δ ∧
        (∀ x y : A, D (H.leftMul (H.leftMul x y) x) =
          H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) x) +
            H.leftMul (H.leftMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) x) +
            H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ x)) ∧
        ∀ x y : A, D (H.rightMul (H.rightMul x y) x) =
          H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) x) +
            H.rightMul (H.rightMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) x) +
            H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ x)) := rfl

@[simp, grind =] lemma isGenJordanTripleDerivation_iff {H : HomDialgebra R A} {k : ℕ}
    {D δ : A →ₗ[R] A} : H.IsGenJordanTripleDerivation k D δ ↔
      (D.comp H.homMap = H.homMap.comp D) ∧ H.IsJordanTripleDerivation k δ ∧
        (∀ x y : A, D (H.leftMul (H.leftMul x y) x) =
          H.leftMul (H.leftMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) x) +
            H.leftMul (H.leftMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) x) +
            H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ x)) ∧
        ∀ x y : A, D (H.rightMul (H.rightMul x y) x) =
          H.rightMul (H.rightMul (D x) ((H.homMap ^ k) y)) ((H.homMap ^ k) x) +
            H.rightMul (H.rightMul ((H.homMap ^ k) x) (δ y)) ((H.homMap ^ k) x) +
            H.rightMul (H.rightMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) (δ x) := Iff.rfl

/-- Every generalized associative triple $\alpha^k$-derivation is a generalized Jordan triple
$\alpha^k$-derivation with the same companion $\delta$. -/
theorem IsGenAssocTripleDerivation.isGenJordanTripleDerivation {H : HomDialgebra R A} {k : ℕ}
    {D δ : A →ₗ[R] A} (h : H.IsGenAssocTripleDerivation k D δ) :
    H.IsGenJordanTripleDerivation k D δ :=
  ⟨h.1, h.2.1.isJordanTripleDerivation, fun x y ↦ h.2.2.1 x y x, fun x y ↦ h.2.2.2 x y x⟩

/-- Outer skew-symmetry of `genLeftTripleDefect` for any generalized Jordan triple
$\alpha^k$-derivation $(D, \delta)$. -/
theorem IsGenJordanTripleDerivation.genLeftTripleDefect_add_swap_eq_zero {H : HomDialgebra R A}
    {k : ℕ} {D δ : A →ₗ[R] A} (h : H.IsGenJordanTripleDerivation k D δ) (x y z : A) :
    H.genLeftTripleDefect k D δ x y z + H.genLeftTripleDefect k D δ z y x = 0 :=
  genDefect_add_swap_eq_zero (fun u v ↦ genLeftTripleDefect_eq_zero_iff.mpr (h.2.2.1 u v)) x y z

/-- Outer skew-symmetry of `genRightTripleDefect` for any generalized Jordan triple
$\alpha^k$-derivation $(D, \delta)$. -/
theorem IsGenJordanTripleDerivation.genRightTripleDefect_add_swap_eq_zero {H : HomDialgebra R A}
    {k : ℕ} {D δ : A →ₗ[R] A} (h : H.IsGenJordanTripleDerivation k D δ) (x y z : A) :
    H.genRightTripleDefect k D δ x y z + H.genRightTripleDefect k D δ z y x = 0 :=
  genDefect_add_swap_eq_zero (fun u v ↦ genRightTripleDefect_eq_zero_iff.mpr (h.2.2.2 u v)) x y z

/-- When $2 \in R^\times$, $(D, \delta)$ is a generalized associative triple $\alpha^k$-derivation
of $H$ if and only if $(D, \delta)$ is a generalized Jordan triple $\alpha^k$-derivation and the
outer defects of both $\delta$ and $(D, \delta)$ are symmetric in $(x, z)$. -/
theorem isGenAssocTripleDerivation_iff_isGenJordanTripleDerivation_and_symm {H : HomDialgebra R A}
    (h2 : IsUnit (2 : R)) (k : ℕ) (D δ : A →ₗ[R] A) :
    H.IsGenAssocTripleDerivation k D δ ↔ H.IsGenJordanTripleDerivation k D δ ∧
      (∀ x y z : A, H.leftTripleDefect k δ x y z = H.leftTripleDefect k δ z y x) ∧
      (∀ x y z : A, H.rightTripleDefect k δ x y z = H.rightTripleDefect k δ z y x) ∧
      (∀ x y z : A, H.genLeftTripleDefect k D δ x y z = H.genLeftTripleDefect k D δ z y x) ∧
      ∀ x y z : A, H.genRightTripleDefect k D δ x y z = H.genRightTripleDefect k D δ z y x :=
  ⟨fun h ↦ ⟨h.isGenJordanTripleDerivation,
    fun x y z ↦ by rw [h.2.1.2.1, h.2.1.2.1], fun x y z ↦ by rw [h.2.1.2.2, h.2.1.2.2],
    fun x y z ↦ by rw [genLeftTripleDefect_eq_zero_iff.mpr (h.2.2.1 x y z),
      genLeftTripleDefect_eq_zero_iff.mpr (h.2.2.1 z y x)],
    fun x y z ↦ by rw [genRightTripleDefect_eq_zero_iff.mpr (h.2.2.2 x y z),
      genRightTripleDefect_eq_zero_iff.mpr (h.2.2.2 z y x)]⟩, fun ⟨hJ, hδL, hδR, hDL, hDR⟩ ↦
    ⟨hJ.1, (isAssocTripleDerivation_iff_isJordanTripleDerivation_and_symm h2 k δ).mpr
      ⟨hJ.2.1, hδL, hδR⟩,
      fun x y z ↦ genLeftTripleDefect_eq_zero_iff.mp
        (eq_zero_of_add_eq_zero_of_eq h2 (hJ.genLeftTripleDefect_add_swap_eq_zero x y z)
          (hDL x y z)),
      fun x y z ↦ genRightTripleDefect_eq_zero_iff.mp
        (eq_zero_of_add_eq_zero_of_eq h2 (hJ.genRightTripleDefect_add_swap_eq_zero x y z)
          (hDR x y z))⟩⟩

end HomDialgebra
end TripleDerivations

/-! ### 5. Isomorphism invariance of derivation and triple-derivation submodules -/

section DerivationTransportSemiring
variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid B] [Module R B]
namespace HomDialgebraEquiv
variable {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B}

/-- Conjugation of an endomorphism $D \in \mathrm{End}_R(A)$ along a Hom-dialgebra isomorphism
$e : H_1 \simeq H_2$, sending $D \mapsto e \circ D \circ e^{-1}$. -/
@[expose] def conjEnd (e : HomDialgebraEquiv H₁ H₂) (D : A →ₗ[R] A) : B →ₗ[R] B :=
  e.toLinearEquiv.toLinearMap ∘ₗ D ∘ₗ e.symm.toLinearEquiv.toLinearMap

theorem conjEnd_def (e : HomDialgebraEquiv H₁ H₂) (D : A →ₗ[R] A) :
    e.conjEnd D = e.toLinearEquiv.toLinearMap ∘ₗ D ∘ₗ e.symm.toLinearEquiv.toLinearMap := rfl

@[simp, grind =] theorem conjEnd_apply (e : HomDialgebraEquiv H₁ H₂) (D : A →ₗ[R] A) (y : B) :
    e.conjEnd D y = e (D (e.symm y)) := rfl

@[simp, grind =] theorem symm_conjEnd_conjEnd (e : HomDialgebraEquiv H₁ H₂) (D : A →ₗ[R] A) :
    e.symm.conjEnd (e.conjEnd D) = D := by ext x; simp

@[simp, grind =] theorem conjEnd_symm_conjEnd (e : HomDialgebraEquiv H₁ H₂) (D : B →ₗ[R] B) :
    e.conjEnd (e.symm.conjEnd D) = D := by ext y; simp

private lemma conjEnd_comm_homMap (e : HomDialgebraEquiv H₁ H₂) {D : A →ₗ[R] A}
    (hD : D.comp H₁.homMap = H₁.homMap.comp D) :
    (e.conjEnd D).comp H₂.homMap = H₂.homMap.comp (e.conjEnd D) := by
  have hD' : ∀ x : A, D (H₁.homMap x) = H₁.homMap (D x) := DFunLike.congr_fun hD
  ext y; simp only [LinearMap.comp_apply, conjEnd_apply]
  rw [e.symm.map_homMap, hD', e.map_homMap]

/-- Conjugation along $e : H_1 \simeq H_2$ preserves `IsAlphaPowDerivation`. -/
theorem isAlphaPowDerivation_conjEnd (e : HomDialgebraEquiv H₁ H₂) {k : ℕ} {D : A →ₗ[R] A}
    (hD : H₁.IsAlphaPowDerivation k D) : H₂.IsAlphaPowDerivation k (e.conjEnd D) := by
  refine ⟨e.conjEnd_comm_homMap hD.1, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · simp only [conjEnd_apply]
    rw [e.symm.map_leftMul, hD.map_leftMul, map_add, e.map_leftMul, e.map_leftMul,
      e.map_homMap_pow, e.map_homMap_pow, e.apply_symm_apply, e.apply_symm_apply]
  · simp only [conjEnd_apply]
    rw [e.symm.map_rightMul, hD.map_rightMul, map_add, e.map_rightMul, e.map_rightMul,
      e.map_homMap_pow, e.map_homMap_pow, e.apply_symm_apply, e.apply_symm_apply]

/-- Canonical $R$-linear isomorphism $\mathrm{Der}_{\alpha_1^k}(H_1) \simeq_R
\mathrm{Der}_{\alpha_2^k}(H_2)$ induced by conjugation $D \mapsto e \circ D \circ e^{-1}$. -/
def derivationLinearEquiv (e : HomDialgebraEquiv H₁ H₂) (k : ℕ) :
    H₁.derivationSubmodule k ≃ₗ[R] H₂.derivationSubmodule k :=
  LinearEquiv.mk ⟨⟨fun D ↦ ⟨e.conjEnd D.val, e.isAlphaPowDerivation_conjEnd D.property⟩,
    fun _ _ ↦ by ext y; simp [conjEnd_apply]⟩, fun _ _ ↦ by ext y; simp [conjEnd_apply]⟩
    (fun D ↦ ⟨e.symm.conjEnd D.val, e.symm.isAlphaPowDerivation_conjEnd D.property⟩)
    (fun _ ↦ by ext x; simp) (fun _ ↦ by ext y; simp)

@[simp, grind =] theorem derivationLinearEquiv_apply (e : HomDialgebraEquiv H₁ H₂) (k : ℕ)
    (D : H₁.derivationSubmodule k) : (e.derivationLinearEquiv k D : B →ₗ[R] B) =
      e.toLinearEquiv.toLinearMap ∘ₗ D.val ∘ₗ e.symm.toLinearEquiv.toLinearMap := by rfl

@[simp, grind =] theorem derivationLinearEquiv_symm_apply (e : HomDialgebraEquiv H₁ H₂) (k : ℕ)
    (D : H₂.derivationSubmodule k) : ((e.derivationLinearEquiv k).symm D : A →ₗ[R] A) =
      e.symm.toLinearEquiv.toLinearMap ∘ₗ D.val ∘ₗ e.toLinearEquiv.toLinearMap := by rfl

/-- Isomorphic Hom-associative dialgebras have equal derivation-submodule `Module.finrank` at every
degree $k \in \mathbb{N}$. -/
theorem finrank_derivationSubmodule_eq (e : HomDialgebraEquiv H₁ H₂) (k : ℕ) :
    Module.finrank R (H₁.derivationSubmodule k) = Module.finrank R (H₂.derivationSubmodule k) :=
  (e.derivationLinearEquiv k).finrank_eq

end HomDialgebraEquiv
end DerivationTransportSemiring

section TripleDerivationTransportRing
variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
namespace HomDialgebraEquiv
variable {H₁ : HomDialgebra R A} {H₂ : HomDialgebra R B}

/-- Conjugation along $e : H_1 \simeq H_2$ intertwines `leftTripleDefect`. -/
theorem leftTripleDefect_conjEnd (e : HomDialgebraEquiv H₁ H₂) (k : ℕ) (D : A →ₗ[R] A)
    (u v w : B) : H₂.leftTripleDefect k (e.conjEnd D) u v w =
      e (H₁.leftTripleDefect k D (e.symm u) (e.symm v) (e.symm w)) := by
  simp only [HomDialgebra.leftTripleDefect_def, conjEnd_apply, map_sub, e.map_leftMul,
    e.symm.map_leftMul, e.map_homMap_pow, e.apply_symm_apply]

/-- Conjugation along $e : H_1 \simeq H_2$ intertwines `rightTripleDefect`. -/
theorem rightTripleDefect_conjEnd (e : HomDialgebraEquiv H₁ H₂) (k : ℕ) (D : A →ₗ[R] A)
    (u v w : B) : H₂.rightTripleDefect k (e.conjEnd D) u v w =
      e (H₁.rightTripleDefect k D (e.symm u) (e.symm v) (e.symm w)) := by
  simp only [HomDialgebra.rightTripleDefect_def, conjEnd_apply, map_sub, e.map_rightMul,
    e.symm.map_rightMul, e.map_homMap_pow, e.apply_symm_apply]

/-- Conjugation along $e : H_1 \simeq H_2$ preserves `IsAssocTripleDerivation`. -/
theorem isAssocTripleDerivation_conjEnd (e : HomDialgebraEquiv H₁ H₂) {k : ℕ} {D : A →ₗ[R] A}
    (hD : H₁.IsAssocTripleDerivation k D) : H₂.IsAssocTripleDerivation k (e.conjEnd D) :=
  ⟨e.conjEnd_comm_homMap hD.1,
    fun u v w ↦ by rw [e.leftTripleDefect_conjEnd, hD.2.1, map_zero],
    fun u v w ↦ by rw [e.rightTripleDefect_conjEnd, hD.2.2, map_zero]⟩

/-- Conjugation along $e : H_1 \simeq H_2$ preserves `IsJordanTripleDerivation`. -/
theorem isJordanTripleDerivation_conjEnd (e : HomDialgebraEquiv H₁ H₂) {k : ℕ} {D : A →ₗ[R] A}
    (hD : H₁.IsJordanTripleDerivation k D) : H₂.IsJordanTripleDerivation k (e.conjEnd D) :=
  ⟨e.conjEnd_comm_homMap hD.1,
    fun u v ↦ by rw [e.leftTripleDefect_conjEnd, hD.2.1, map_zero],
    fun u v ↦ by rw [e.rightTripleDefect_conjEnd, hD.2.2, map_zero]⟩

/-- Canonical $R$-linear isomorphism $\mathrm{TDer}_{\alpha_1^k}(H_1) \simeq_R
\mathrm{TDer}_{\alpha_2^k}(H_2)$ induced by conjugation $D \mapsto e \circ D \circ e^{-1}$. -/
def assocTripleDerivationLinearEquiv (e : HomDialgebraEquiv H₁ H₂) (k : ℕ) :
    H₁.assocTripleDerivationSubmodule k ≃ₗ[R] H₂.assocTripleDerivationSubmodule k :=
  LinearEquiv.mk ⟨⟨fun D ↦ ⟨e.conjEnd D.val, e.isAssocTripleDerivation_conjEnd D.property⟩,
    fun _ _ ↦ by ext y; simp [conjEnd_apply]⟩, fun _ _ ↦ by ext y; simp [conjEnd_apply]⟩
    (fun D ↦ ⟨e.symm.conjEnd D.val, e.symm.isAssocTripleDerivation_conjEnd D.property⟩)
    (fun _ ↦ by ext x; simp) (fun _ ↦ by ext y; simp)

@[simp, grind =] theorem assocTripleDerivationLinearEquiv_apply (e : HomDialgebraEquiv H₁ H₂)
    (k : ℕ) (D : H₁.assocTripleDerivationSubmodule k) :
    (e.assocTripleDerivationLinearEquiv k D : B →ₗ[R] B) =
      e.toLinearEquiv.toLinearMap ∘ₗ D.val ∘ₗ e.symm.toLinearEquiv.toLinearMap := by rfl

@[simp, grind =] theorem assocTripleDerivationLinearEquiv_symm_apply (e : HomDialgebraEquiv H₁ H₂)
    (k : ℕ) (D : H₂.assocTripleDerivationSubmodule k) :
    ((e.assocTripleDerivationLinearEquiv k).symm D : A →ₗ[R] A) =
      e.symm.toLinearEquiv.toLinearMap ∘ₗ D.val ∘ₗ e.toLinearEquiv.toLinearMap := by rfl

/-- Canonical $R$-linear isomorphism $\mathrm{JTDer}_{\alpha_1^k}(H_1) \simeq_R
\mathrm{JTDer}_{\alpha_2^k}(H_2)$ induced by conjugation $D \mapsto e \circ D \circ e^{-1}$. -/
def jordanTripleDerivationLinearEquiv (e : HomDialgebraEquiv H₁ H₂) (k : ℕ) :
    H₁.jordanTripleDerivationSubmodule k ≃ₗ[R] H₂.jordanTripleDerivationSubmodule k :=
  LinearEquiv.mk ⟨⟨fun D ↦ ⟨e.conjEnd D.val, e.isJordanTripleDerivation_conjEnd D.property⟩,
    fun _ _ ↦ by ext y; simp [conjEnd_apply]⟩, fun _ _ ↦ by ext y; simp [conjEnd_apply]⟩
    (fun D ↦ ⟨e.symm.conjEnd D.val, e.symm.isJordanTripleDerivation_conjEnd D.property⟩)
    (fun _ ↦ by ext x; simp) (fun _ ↦ by ext y; simp)

@[simp, grind =] theorem jordanTripleDerivationLinearEquiv_apply (e : HomDialgebraEquiv H₁ H₂)
    (k : ℕ) (D : H₁.jordanTripleDerivationSubmodule k) :
    (e.jordanTripleDerivationLinearEquiv k D : B →ₗ[R] B) =
      e.toLinearEquiv.toLinearMap ∘ₗ D.val ∘ₗ e.symm.toLinearEquiv.toLinearMap := by rfl

@[simp, grind =] theorem jordanTripleDerivationLinearEquiv_symm_apply (e : HomDialgebraEquiv H₁ H₂)
    (k : ℕ) (D : H₂.jordanTripleDerivationSubmodule k) :
    ((e.jordanTripleDerivationLinearEquiv k).symm D : A →ₗ[R] A) =
      e.symm.toLinearEquiv.toLinearMap ∘ₗ D.val ∘ₗ e.toLinearEquiv.toLinearMap := by rfl

end HomDialgebraEquiv
end TripleDerivationTransportRing

/-! ### 6. Concrete `[Nontrivial R]` witnesses on `Prod.projDialgebra` -/

namespace Prod
section ProjDerivationWitnesses
variable {R : Type*} [CommRing R]

/-- Shear $R$-linear endomorphism $(x_1, x_2) \mapsto (0, x_2 - x_1)$ on $R \times R$. -/
def projShearDerivation : (R × R) →ₗ[R] R × R :=
  LinearMap.prod 0 (LinearMap.snd R R R - LinearMap.fst R R R)

theorem projShearDerivation_def : (projShearDerivation : (R × R) →ₗ[R] R × R) =
    LinearMap.prod 0 (LinearMap.snd R R R - LinearMap.fst R R R) := by rfl

@[simp, grind =] theorem projShearDerivation_apply (x : R × R) :
    projShearDerivation x = (0, x.2 - x.1) := by rfl

/-- The shear map `(x₁, x₂) ↦ (0, x₂ - x₁)` is an $\alpha^k$-derivation of
`(Prod.projDialgebra : Dialgebra R (R × R)).toHomDialgebra` for every $k \in \mathbb{N}$. -/
theorem isAlphaPowDerivation_projShearDerivation (k : ℕ) :
    (Prod.projDialgebra : Dialgebra R (R × R)).toHomDialgebra.IsAlphaPowDerivation k
      projShearDerivation := by
  refine ⟨by ext <;> simp, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · ext
    · simp
    · simp only [Dialgebra.toHomDialgebra_leftMul, Dialgebra.toHomDialgebra_homMap,
        Module.End.id_pow, LinearMap.id_apply, projDialgebra_leftMul_apply,
        projShearDerivation_apply, Prod.snd_add]; rw [mul_zero, add_zero, sub_mul]
  · ext
    · simp
    · simp only [Dialgebra.toHomDialgebra_rightMul, Dialgebra.toHomDialgebra_homMap,
        Module.End.id_pow, LinearMap.id_apply, projDialgebra_rightMul_apply,
        projShearDerivation_apply, Prod.snd_add]; rw [zero_mul, zero_add, mul_sub]

/-- Over a nontrivial commutative ring $R$, `Prod.projShearDerivation` is nonzero. -/
theorem projShearDerivation_ne_zero [Nontrivial R] :
    (projShearDerivation : (R × R) →ₗ[R] R × R) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : (R × R) →ₗ[R] R × R ↦ (f (0, 1)).2) h
  simp only [projShearDerivation_apply, sub_zero, LinearMap.zero_apply, Prod.snd_zero] at h1
  exact one_ne_zero h1

/-- Over a nontrivial commutative ring $R$, the identity map `LinearMap.id` is not an
$\alpha^k$-derivation of `(Prod.projDialgebra : Dialgebra R (R × R)).toHomDialgebra`. -/
theorem not_isAlphaPowDerivation_id_projDialgebra [Nontrivial R] (k : ℕ) :
    ¬ (Prod.projDialgebra : Dialgebra R (R × R)).toHomDialgebra.IsAlphaPowDerivation k
      LinearMap.id := by
  intro h
  have h1 := congrArg Prod.fst (h.map_leftMul (1, 0) (1, 0))
  simp only [Dialgebra.toHomDialgebra_leftMul, Dialgebra.toHomDialgebra_homMap,
    Module.End.id_pow, LinearMap.id_apply, projDialgebra_leftMul_apply, Prod.fst_add,
    mul_one] at h1
  have h0 : (1 : R) = 0 := by simpa [sub_add_eq_sub_sub] using (sub_eq_zero.mpr h1).symm
  exact one_ne_zero h0

end ProjDerivationWitnesses
end Prod

/-! ### 7. Bridge to canonical `DialgebraDerivation`, `derivationLieAlgebra`, and `Dialgebra.ad` -/

section CanonicalDerivationBridge

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HomDialgebra
variable (R A : Type*) [CommRing R] [DiassociativeRing A] [DialgebraModule R A]

private theorem dashvMap_apply' {R' A' : Type*} [CommRing R'] [DialgebraRing A']
    [DialgebraModule R' A'] (x y : A') :
    DialgebraModule.dashvMap R' A' x y = DialgebraRing.dashv x y := rfl

private theorem vdashMap_apply' {R' A' : Type*} [CommRing R'] [DialgebraRing A']
    [DialgebraModule R' A'] (x y : A') :
    DialgebraModule.vdashMap R' A' x y = DialgebraRing.vdash x y := rfl

/-- On `DiassociativeRing.toHomDialgebra R A`, `IsAlphaPowDerivation k D` coincides with membership
in the canonical `Dialgebra.derivationLieAlgebra R A` for every `k : ℕ`. -/
theorem isAlphaPowDerivation_toHomDialgebra_iff_mem_derivationLieAlgebra (k : ℕ)
    (D : Module.End R A) :
    (DiassociativeRing.toHomDialgebra R A).IsAlphaPowDerivation k D ↔
      D ∈ Dialgebra.derivationLieAlgebra R A := by
  simp only [isAlphaPowDerivation_iff, DiassociativeRing.toHomDialgebra_leftMul,
    DiassociativeRing.toHomDialgebra_rightMul, DiassociativeRing.toHomDialgebra_homMap,
    Module.End.id_pow, LinearMap.id_apply, LinearMap.comp_id, LinearMap.id_comp, true_and,
    DialgebraModule.dashvMap, DialgebraModule.vdashMap, LinearMap.mk₂_apply,
    Dialgebra.mem_derivationLieAlgebra, and_comm]

/-- For every `k : ℕ`, `(DiassociativeRing.toHomDialgebra R A).derivationSubmodule k` equals the
underlying `R`-submodule of the canonical `Dialgebra.derivationLieAlgebra R A`. -/
theorem derivationSubmodule_toHomDialgebra_eq (k : ℕ) :
    (DiassociativeRing.toHomDialgebra R A).derivationSubmodule k =
      (Dialgebra.derivationLieAlgebra R A : Submodule R (Module.End R A)) := by
  ext D
  exact isAlphaPowDerivation_toHomDialgebra_iff_mem_derivationLieAlgebra R A k D

/-- `(DiassociativeRing.toHomDialgebra R A).derivationLieSubalgebra` equals the canonical
`Dialgebra.derivationLieAlgebra R A`. -/
theorem derivationLieSubalgebra_toHomDialgebra_eq :
    (DiassociativeRing.toHomDialgebra R A).derivationLieSubalgebra =
      Dialgebra.derivationLieAlgebra R A := by
  ext D
  exact isAlphaPowDerivation_toHomDialgebra_iff_mem_derivationLieAlgebra R A 0 D

/-- Canonical `R`-linear equivalence identifying
`(DiassociativeRing.toHomDialgebra R A).derivationSubmodule k` with `DialgebraDerivation R A`. -/
def derivationSubmoduleEquivDialgebraDerivation (k : ℕ) :
    (DiassociativeRing.toHomDialgebra R A).derivationSubmodule k ≃ₗ[R] DialgebraDerivation R A :=
  (LinearEquiv.ofEq _ _ (derivationSubmodule_toHomDialgebra_eq R A k)).trans
    DialgebraDerivation.equivDerivationLieAlgebra.symm

@[simp] theorem derivationSubmoduleEquivDialgebraDerivation_apply (k : ℕ)
    (D : (DiassociativeRing.toHomDialgebra R A).derivationSubmodule k) (x : A) :
    derivationSubmoduleEquivDialgebraDerivation R A k D x = D.val x := by rfl

@[simp] theorem derivationSubmoduleEquivDialgebraDerivation_symm_apply (k : ℕ)
    (D : DialgebraDerivation R A) (x : A) :
    ((derivationSubmoduleEquivDialgebraDerivation R A k).symm D : Module.End R A) x = D x := by rfl

/-- On `DiassociativeRing.toHomDialgebra R A`, `twistedAdjoint k a` coincides with the canonical
inner derivation `Dialgebra.ad R a` for every `k : ℕ`. -/
theorem twistedAdjoint_toHomDialgebra_eq_ad (k : ℕ) (a : A) :
    (DiassociativeRing.toHomDialgebra R A).twistedAdjoint k a =
      (Dialgebra.ad R a : Module.End R A) := by
  ext b
  simp only [twistedAdjoint_apply, DiassociativeRing.toHomDialgebra_leftMul,
    DiassociativeRing.toHomDialgebra_rightMul, DiassociativeRing.toHomDialgebra_homMap,
    Module.End.id_pow, LinearMap.id_apply, DialgebraModule.dashvMap,
    DialgebraModule.vdashMap, LinearMap.mk₂_apply, Dialgebra.ad_apply]
end HomDialgebra

namespace Dialgebra
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Lie algebra isomorphism identifying `D.toHomDialgebra.derivationLieSubalgebra` with the
canonical `Dialgebra.derivationLieAlgebra R D.Carrier` via `Dialgebra.Carrier.ofLinearEquiv D`. -/
def derivationLieSubalgebraEquiv (D : Dialgebra R A) :
    D.toHomDialgebra.derivationLieSubalgebra ≃ₗ⁅R⁆ Dialgebra.derivationLieAlgebra R D.Carrier :=
  LieEquiv.ofSubalgebras _ _ (Dialgebra.Carrier.ofLinearEquiv D).lieConj <| by
    have hsymm : ∀ x : D.Carrier, D.carrierHomDialgebraEquiv.symm x = Carrier.toInner x :=
      fun x ↦ D.carrierHomDialgebraEquiv.toLinearEquiv.injective <| by
        change D.carrierHomDialgebraEquiv (D.carrierHomDialgebraEquiv.symm x) =
          D.carrierHomDialgebraEquiv x.toInner
        rw [HomDialgebraEquiv.apply_symm_apply, carrierHomDialgebraEquiv_apply, Carrier.of_toInner]
    refine SetLike.ext fun d ↦ ?_
    obtain ⟨d', rfl⟩ := (Dialgebra.Carrier.ofLinearEquiv D).lieConj.surjective d
    have hconj : D.carrierHomDialgebraEquiv.conjEnd d' =
        (Dialgebra.Carrier.ofLinearEquiv D).lieConj d' := by
      ext x
      simp [HomDialgebraEquiv.conjEnd_apply, hsymm]
    have hconj' : D.carrierHomDialgebraEquiv.symm.conjEnd
        ((Dialgebra.Carrier.ofLinearEquiv D).lieConj d') = d' := by
      ext x
      simp [HomDialgebraEquiv.conjEnd_apply, hsymm]
    simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, EquivLike.apply_eq_iff_eq,
      exists_eq_right, HomDialgebra.mem_derivationLieSubalgebra_iff,
      ← HomDialgebra.isAlphaPowDerivation_toHomDialgebra_iff_mem_derivationLieAlgebra R D.Carrier 0]
    exact ⟨fun h ↦ hconj ▸ D.carrierHomDialgebraEquiv.isAlphaPowDerivation_conjEnd h,
      fun h ↦ hconj' ▸ D.carrierHomDialgebraEquiv.symm.isAlphaPowDerivation_conjEnd h⟩

@[simp] theorem derivationLieSubalgebraEquiv_apply (D : Dialgebra R A)
    (d : D.toHomDialgebra.derivationLieSubalgebra) (x : D.Carrier) :
    (D.derivationLieSubalgebraEquiv d : Module.End R D.Carrier) x =
      Carrier.of D ((d : Module.End R A) (Carrier.toInner x)) := by rfl

@[simp] theorem derivationLieSubalgebraEquiv_symm_apply (D : Dialgebra R A)
    (d : Dialgebra.derivationLieAlgebra R D.Carrier) (x : A) :
    (D.derivationLieSubalgebraEquiv.symm d : Module.End R A) x =
      Carrier.toInner ((d : Module.End R D.Carrier) (Carrier.of D x)) := by
  simp only [derivationLieSubalgebraEquiv, LieEquiv.ofSubalgebras_symm_apply,
    LinearEquiv.lieConj_symm, LinearEquiv.lieConj_apply, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_symm, Carrier.ofLinearEquiv_apply, Carrier.ofLinearEquiv_symm_apply]
end Dialgebra

end CanonicalDerivationBridge
