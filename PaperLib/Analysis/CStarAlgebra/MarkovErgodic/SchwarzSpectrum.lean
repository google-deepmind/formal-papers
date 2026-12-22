module

public import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.PureState

/-!
# Unital Schwarz Maps, Peripheral Multiplicative Rigidity, and Mean Ergodic Theory

This module develops unital Schwarz maps on complex $C^*$-algebras, subharmonic and harmonic
$*$-projections, the faithful $L^2(\varphi)$ Hilbert-space structure attached to a faithful state,
peripheral semisimplicity and multiplicative rigidity, mean ergodic convergence to the Cesàro
orthogonal projection, the spectral characterization of ergodicity in finite dimensions, and
concrete non-abelian witnesses on $M_2(\mathbb{C}) \cong \mathcal{B}(\mathbb{C}^2)$.

## Main declarations

- `LinearMap.IsSchwarzMap`, `LinearMap.IsSubharmonicProj`, `LinearMap.IsHarmonicProj`,
  `CompletelyPositiveMap.isSchwarzMap_toLinearMap`: unital Schwarz maps and $*$-projections.
- `CStarAlgebra.FaithfulStateL2`: faithful $L^2(\varphi)$ inner product $\varphi(x^* y)$.
- `LinearMap.IsSchwarzMap.state_star_map_mul_map_le`,
  `LinearMap.IsSchwarzMap.map_mul_left_of_apply_eq_smul`,
  `LinearMap.IsSchwarzMap.fixedPointStarSubalgebra`, `LinearMap.IsSubharmonicProj.isHarmonicProj`:
  $L^2(\varphi)$-contractivity, peripheral rigidity, and fixed-point $*$-subalgebra.
- `LinearMap.IsSchwarzMap.norm_le_one_of_mem_spectrum`,
  `LinearMap.IsSchwarzMap.ker_sub_smul_sq_eq`, `LinearMap.IsSchwarzMap.cesaroProjection`,
  `LinearMap.IsSchwarzMap.tendsto_cesaro_Icc`, `LinearMap.IsSchwarzMap.tendsto_cesaro_range`,
  `LinearMap.IsSchwarzMap.forall_tendsto_pow_iff_peripheral_spectrum_eq_one`:
  peripheral semisimplicity, mean ergodic convergence, and spectral ergodicity criterion.
- `CStarAlgebra.normalizedTraceFinTwo`, `CStarAlgebra.diagSignChannel`,
  `CStarAlgebra.strictDepolarizingChannel`: non-abelian witnesses on $\mathcal{B}(\mathbb{C}^2)$.

## References

* J. P. McCarthy, *The Ergodic Theorem for Random Walks on Finite Quantum Groups*,
  arXiv:2004.01234 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder CStarAlgebra InnerProductSpace InnerProduct

/-! ### Unital Schwarz maps and subharmonic / harmonic projections -/

namespace LinearMap

section SchwarzDefs

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]

/-- A $\mathbb{C}$-linear map $\Phi : A \to B$ between unital complex $C^*$-algebras is a
*unital Schwarz map* if $\Phi(1_A) = 1_B$, $0 \le a \implies 0 \le \Phi(a)$, and
$\Phi(x)^* \Phi(x) \le \Phi(x^* x)$ for all $x \in A$. -/
def IsSchwarzMap (Φ : A →ₗ[ℂ] B) : Prop :=
  Φ 1 = 1 ∧ (∀ a : A, 0 ≤ a → 0 ≤ Φ a) ∧ ∀ x : A, star (Φ x) * Φ x ≤ Φ (star x * x)

theorem isSchwarzMap_def {Φ : A →ₗ[ℂ] B} : Φ.IsSchwarzMap ↔
    Φ 1 = 1 ∧ (∀ a : A, 0 ≤ a → 0 ≤ Φ a) ∧ ∀ x : A, star (Φ x) * Φ x ≤ Φ (star x * x) := Iff.rfl

@[simp, grind =]
theorem isSchwarzMap_iff {Φ : A →ₗ[ℂ] B} : Φ.IsSchwarzMap ↔
    Φ 1 = 1 ∧ (∀ a : A, 0 ≤ a → 0 ≤ Φ a) ∧ ∀ x : A, star (Φ x) * Φ x ≤ Φ (star x * x) := Iff.rfl

namespace IsSchwarzMap

/-- A unital Schwarz map sends the identity $1_A$ to $1_B$. -/
theorem map_one {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) : Φ 1 = 1 := hΦ.1

/-- A unital Schwarz map preserves nonnegative elements. -/
theorem map_nonneg {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) {a : A} (ha : 0 ≤ a) : 0 ≤ Φ a :=
  hΦ.2.1 a ha

/-- A unital Schwarz map satisfies $\Phi(x)^* \Phi(x) \le \Phi(x^* x)$ for every $x \in A$. -/
theorem star_map_mul_map_le {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) (x : A) :
    star (Φ x) * Φ x ≤ Φ (star x * x) := hΦ.2.2 x

/-- The identity linear map on a unital $C^*$-algebra is a unital Schwarz map. -/
theorem id : (LinearMap.id : A →ₗ[ℂ] A).IsSchwarzMap := ⟨rfl, fun _ ha ↦ ha, fun _ ↦ le_rfl⟩

end IsSchwarzMap

end SchwarzDefs

section SchwarzOrdered

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

namespace IsSchwarzMap

/-- View a unital Schwarz map as a bundled `PositiveLinearMap`. -/
noncomputable def toPositiveLinearMap {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) : A →ₚ[ℂ] B :=
  PositiveLinearMap.mk₀ Φ fun _ ha ↦ hΦ.map_nonneg ha

theorem toPositiveLinearMap_def {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) :
    hΦ.toPositiveLinearMap = PositiveLinearMap.mk₀ Φ fun _ ha ↦ hΦ.map_nonneg ha := rfl

@[simp, grind =]
theorem toPositiveLinearMap_apply {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) (a : A) :
    hΦ.toPositiveLinearMap a = Φ a := rfl

/-- A unital Schwarz map is monotone with respect to the spectral order. -/
theorem mono {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) {a b : A} (hab : a ≤ b) : Φ a ≤ Φ b :=
  OrderHomClass.mono hΦ.toPositiveLinearMap hab

/-- Every unital Schwarz map is $*$-preserving: $\Phi(x^*) = \Phi(x)^*$. -/
theorem map_star {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) (x : A) : Φ (star x) = star (Φ x) :=
  StarHomClass.map_star hΦ.toPositiveLinearMap x

/-- Every unital Schwarz map is contractive: $\|\Phi(x)\| \le \|x\|$ for all $x \in A$. -/
theorem norm_map_le {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) (x : A) : ‖Φ x‖ ≤ ‖x‖ := by
  have h1_le : ‖(1 : B)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial B with _ | _ <;> [simp [Subsingleton.elim (1 : B) 0]; simp]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
    ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self]
  calc ‖star (Φ x) * Φ x‖
      ≤ ‖Φ (star x * x)‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg (hΦ.star_map_mul_map_le x)
        (star_mul_self_nonneg _)
    _ ≤ ‖Φ 1‖ * ‖star x * x‖ :=
        hΦ.toPositiveLinearMap.norm_apply_le_of_nonneg (star x * x) (star_mul_self_nonneg x)
    _ ≤ 1 * ‖star x * x‖ := by rw [hΦ.map_one]; gcongr
    _ = ‖star x * x‖ := one_mul _

/-- Package a unital Schwarz map as a continuous linear contraction `A →L[ℂ] B`. -/
noncomputable def toContinuousLinearMap {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) : A →L[ℂ] B :=
  Φ.mkContinuous 1 fun x ↦ by simpa using hΦ.norm_map_le x

theorem toContinuousLinearMap_def {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) :
    hΦ.toContinuousLinearMap = Φ.mkContinuous 1 fun x ↦ by simpa using hΦ.norm_map_le x := rfl

@[simp, grind =]
theorem toContinuousLinearMap_apply {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) (x : A) :
    hΦ.toContinuousLinearMap x = Φ x := rfl

/-- The operator norm of a unital Schwarz map is at most `1`. -/
theorem opNorm_toContinuousLinearMap_le_one {Φ : A →ₗ[ℂ] B} (hΦ : Φ.IsSchwarzMap) :
    ‖hΦ.toContinuousLinearMap‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le Φ zero_le_one fun x ↦ by simpa using hΦ.norm_map_le x

end IsSchwarzMap

end SchwarzOrdered

section SchwarzCompose

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

namespace IsSchwarzMap

/-- Composition of unital Schwarz maps is a unital Schwarz map. -/
theorem comp {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {Ψ : B →ₗ[ℂ] C} {Φ : A →ₗ[ℂ] B} (hΨ : Ψ.IsSchwarzMap) (hΦ : Φ.IsSchwarzMap) :
    (Ψ.comp Φ).IsSchwarzMap :=
  ⟨by simp [hΦ.map_one, hΨ.map_one], fun _ ha ↦ hΨ.map_nonneg (hΦ.map_nonneg ha),
    fun x ↦ (hΨ.star_map_mul_map_le (Φ x)).trans (hΨ.mono (hΦ.star_map_mul_map_le x))⟩

/-- Every power `Φ ^ k` of a unital Schwarz endomorphism is a unital Schwarz map. -/
theorem pow [StarOrderedRing A] {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap) (k : ℕ) :
    (Φ ^ k).IsSchwarzMap := by
  induction k with | zero => exact IsSchwarzMap.id | succ k ih => rw [pow_succ]; exact ih.comp hΦ

/-- Any real convex combination of unital Schwarz maps is a unital Schwarz map. -/
theorem convexCombo {Φ₁ Φ₂ : A →ₗ[ℂ] B} (h₁ : Φ₁.IsSchwarzMap) (h₂ : Φ₂.IsSchwarzMap)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((t : ℂ) • Φ₁ + ((1 - t : ℝ) : ℂ) • Φ₂).IsSchwarzMap := by
  have hs0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  refine ⟨?_, fun a ha ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, h₁.map_one, h₂.map_one, ← add_smul]
    norm_cast; simp
  · have hp₁ : 0 ≤ (t : ℂ) • Φ₁ a := by
      rw [Complex.coe_smul]; exact smul_nonneg ht0 (h₁.map_nonneg ha)
    have hp₂ : 0 ≤ ((1 - t : ℝ) : ℂ) • Φ₂ a := by
      rw [Complex.coe_smul]; exact smul_nonneg hs0 (h₂.map_nonneg ha)
    simpa using add_nonneg hp₁ hp₂
  · set a := Φ₁ x; set b := Φ₂ x; set u := (t : ℂ) • a + ((1 - t : ℝ) : ℂ) • b
    have hdiff : ((t : ℂ) • (star a * a) + ((1 - t : ℝ) : ℂ) • (star b * b)) - star u * u =
        ((t * (1 - t) : ℝ) : ℂ) • (star (a - b) * (a - b)) := by
      simp only [u, star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
        add_mul, mul_add, smul_mul_assoc, mul_smul_comm, star_sub, sub_mul, mul_sub]
      push_cast; module
    have hdiff_nonneg : 0 ≤ ((t * (1 - t) : ℝ) : ℂ) • (star (a - b) * (a - b)) := by
      rw [Complex.coe_smul]; exact smul_nonneg (mul_nonneg ht0 hs0) (star_mul_self_nonneg _)
    have hquad := sub_nonneg.mp (hdiff ▸ hdiff_nonneg)
    have h₁le : (t : ℂ) • (star a * a) ≤ (t : ℂ) • Φ₁ (star x * x) := by
      rw [Complex.coe_smul, Complex.coe_smul]
      exact smul_le_smul_of_nonneg_left (h₁.star_map_mul_map_le x) ht0
    have h₂le : ((1 - t : ℝ) : ℂ) • (star b * b) ≤ ((1 - t : ℝ) : ℂ) • Φ₂ (star x * x) := by
      rw [Complex.coe_smul, Complex.coe_smul]
      exact smul_le_smul_of_nonneg_left (h₂.star_map_mul_map_le x) hs0
    exact hquad.trans (by simpa using add_le_add h₁le h₂le)

/-- A rank-one map $x \mapsto \varphi(x) \cdot 1_B$ induced by a state $\varphi \in S(A)$ is a
unital Schwarz map. -/
theorem stateMulOne [StarOrderedRing A] {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) :
    (LinearMap.smulRight (WeakDual.toStrongDual φ : A →ₗ[ℂ] ℂ) (1 : B)).IsSchwarzMap := by
  let f : A →ₗ[ℂ] ℂ := (WeakDual.toStrongDual φ : A →ₗ[ℂ] ℂ)
  let ω : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ f fun _ ha ↦
    TauCeti.map_nonneg_of_mem_stateSpace hφ ha
  have hω_eq (y : A) : ω y = φ y := rfl
  refine ⟨by simp [TauCeti.map_one_of_mem_stateSpace hφ], fun a ha ↦ ?_, fun x ↦ ?_⟩
  · have hω := TauCeti.map_nonneg_of_mem_stateSpace hφ ha
    have hfa : f a = ((φ a).re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hω).2.symm
    change f a • (1 : B) ≥ 0
    rw [hfa, Complex.coe_smul]; exact smul_nonneg (Complex.nonneg_iff.mp hω).1 zero_le_one
  · have h1 : ‖ω 1‖ = 1 := by rw [hω_eq, TauCeti.map_one_of_mem_stateSpace hφ, norm_one]
    have hxx_nonneg : 0 ≤ ω (star x * x) := ω.map_nonneg (star_mul_self_nonneg x)
    have hxx_re : ω (star x * x) = ((ω (star x * x)).re : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp hxx_nonneg).2.symm
    have hxx_norm : ‖ω (star x * x)‖ = (ω (star x * x)).re := by
      conv_lhs => rw [hxx_re]
      rw [Complex.norm_real, Real.norm_of_nonneg (Complex.nonneg_iff.mp hxx_nonneg).1]
    have hle_re : ‖ω x‖ ^ 2 ≤ (ω (star x * x)).re := by
      simpa [h1, hxx_norm] using PositiveLinearMap.norm_map_star_mul_sq_le ω 1 x
    have hstar_sq : ω x * star (ω x) = ((‖ω x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [LinearMap.smulRight_apply, star_smul, star_one, smul_mul_assoc, mul_smul_comm,
      one_mul, smul_smul]
    change (f x * star (f x)) • (1 : B) ≤ f (star x * x) • (1 : B)
    rw [show f x = ω x from rfl, show f (star x * x) = ω (star x * x) from rfl,
      hstar_sq, hxx_re, Complex.coe_smul, Complex.coe_smul, ← sub_nonneg, ← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr hle_re) zero_le_one

end IsSchwarzMap

end SchwarzCompose

section SubharmonicHarmonic

variable {A : Type*} [CStarAlgebra A]

/-- A $*$-projection $p \in \mathcal{P}(A)$ is *$\Phi$-harmonic* (or $\Phi$-fixed) if
$\Phi(p) = p$. -/
def IsHarmonicProj (Φ : A →ₗ[ℂ] A) (p : A) : Prop := IsStarProjection p ∧ Φ p = p

theorem isHarmonicProj_def {Φ : A →ₗ[ℂ] A} {p : A} :
    Φ.IsHarmonicProj p ↔ IsStarProjection p ∧ Φ p = p := Iff.rfl

@[simp, grind =] theorem isHarmonicProj_iff {Φ : A →ₗ[ℂ] A} {p : A} :
    Φ.IsHarmonicProj p ↔ IsStarProjection p ∧ Φ p = p := Iff.rfl

variable [PartialOrder A]

/-- A $*$-projection $p \in \mathcal{P}(A)$ is *$\Phi$-subharmonic* if $p \le \Phi(p)$. -/
def IsSubharmonicProj (Φ : A →ₗ[ℂ] A) (p : A) : Prop := IsStarProjection p ∧ p ≤ Φ p

theorem isSubharmonicProj_def {Φ : A →ₗ[ℂ] A} {p : A} :
    Φ.IsSubharmonicProj p ↔ IsStarProjection p ∧ p ≤ Φ p := Iff.rfl

@[simp, grind =] theorem isSubharmonicProj_iff {Φ : A →ₗ[ℂ] A} {p : A} :
    Φ.IsSubharmonicProj p ↔ IsStarProjection p ∧ p ≤ Φ p := Iff.rfl

/-- Every $\Phi$-harmonic $*$-projection is $\Phi$-subharmonic. -/
theorem IsHarmonicProj.isSubharmonicProj {Φ : A →ₗ[ℂ] A} {p : A} (hp : Φ.IsHarmonicProj p) :
    Φ.IsSubharmonicProj p := ⟨hp.1, hp.2.ge⟩

end SubharmonicHarmonic
end LinearMap

namespace CompletelyPositiveMap

/-- Every unital completely positive map $\varphi : A \to_{\mathrm{CP}} B$ is a unital Schwarz map
on its underlying linear map, by the Kadison–Schwarz inequality. -/
theorem isSchwarzMap_toLinearMap {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : A →CP B) (h1 : φ 1 = 1) : (φ : A →ₗ[ℂ] B).IsSchwarzMap :=
  ⟨h1, fun _ ha ↦ map_nonneg φ ha, fun x ↦ φ.star_map_mul_map_le h1 x⟩

end CompletelyPositiveMap

/-! ### Faithful state $L^2(\varphi)$ Hilbert space -/

namespace CStarAlgebra

section FaithfulStateL2

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]

/-- Type synonym for a $C^*$-algebra `A` endowed with the faithful Hilbert-space inner product
$\langle x, y \rangle_\varphi \coloneqq \varphi(x^* y)$ induced by a faithful state $\varphi$. -/
@[nolint unusedArguments]
def FaithfulStateL2 (φ : WeakDual ℂ A) (_hφ : φ ∈ TauCeti.stateSpace A)
    (_hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) : Type _ := A

section Instances

variable (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A)
  (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)

/-- Inherited additive group structure on `FaithfulStateL2`. -/
instance : AddCommGroup (FaithfulStateL2 φ hφ hfaith) := inferInstanceAs (AddCommGroup A)

/-- Inherited $\mathbb{C}$-module structure on `FaithfulStateL2`. -/
instance : Module ℂ (FaithfulStateL2 φ hφ hfaith) := inferInstanceAs (Module ℂ A)

/-- Inherited finite-dimensionality on `FaithfulStateL2`. -/
instance [FiniteDimensional ℂ A] : FiniteDimensional ℂ (FaithfulStateL2 φ hφ hfaith) :=
  inferInstanceAs (FiniteDimensional ℂ A)

/-- Canonical linear equivalence from `A` to `FaithfulStateL2 φ hφ hfaith`. -/
def toFaithfulStateL2 : A ≃ₗ[ℂ] FaithfulStateL2 φ hφ hfaith := LinearEquiv.refl ℂ A

/-- Canonical linear equivalence from `FaithfulStateL2 φ hφ hfaith` to `A`. -/
def ofFaithfulStateL2 : FaithfulStateL2 φ hφ hfaith ≃ₗ[ℂ] A := LinearEquiv.refl ℂ A

@[simp] theorem toFaithfulStateL2_ofFaithfulStateL2 (x : FaithfulStateL2 φ hφ hfaith) :
    toFaithfulStateL2 φ hφ hfaith (ofFaithfulStateL2 φ hφ hfaith x) = x := rfl

@[simp] theorem ofFaithfulStateL2_toFaithfulStateL2 (x : A) :
    ofFaithfulStateL2 φ hφ hfaith (toFaithfulStateL2 φ hφ hfaith x) = x := rfl

end Instances

section CoreInstances

variable [StarOrderedRing A] (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A)
  (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)

private noncomputable def stateToPositiveLinearMap (φ : WeakDual ℂ A)
    (hφ : φ ∈ TauCeti.stateSpace A) : A →ₚ[ℂ] ℂ :=
  .mk₀ (WeakDual.toStrongDual φ : A →ₗ[ℂ] ℂ) fun _ ha ↦
    TauCeti.map_nonneg_of_mem_stateSpace hφ ha

private lemma map_star_of_mem_stateSpace (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A)
    (a : A) : φ (star a) = star (φ a) :=
  StarHomClass.map_star (stateToPositiveLinearMap φ hφ) a

private lemma eq_zero_of_nonneg_of_state_eq_zero (φ : WeakDual ℂ A)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) {a : A} (ha : 0 ≤ a) (hzero : φ a = 0) :
    a = 0 := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [hfaith b hzero, star_zero, zero_mul]

/-- The `InnerProductSpace.Core` structure on `FaithfulStateL2` given by
$\langle x, y \rangle_\varphi = \varphi(x^* y)$. -/
noncomputable instance instInnerProductSpaceCoreFaithfulStateL2 :
    InnerProductSpace.Core ℂ (FaithfulStateL2 φ hφ hfaith) where
  inner x y := φ (star (ofFaithfulStateL2 φ hφ hfaith x) * ofFaithfulStateL2 φ hφ hfaith y)
  conj_inner_symm x y := by
    change star (φ (star (ofFaithfulStateL2 φ hφ hfaith y) * ofFaithfulStateL2 φ hφ hfaith x)) =
      φ (star (ofFaithfulStateL2 φ hφ hfaith x) * ofFaithfulStateL2 φ hφ hfaith y)
    rw [← map_star_of_mem_stateSpace φ hφ, star_mul, star_star]
  re_inner_nonneg x :=
    (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg _))).1
  definite x hx := (ofFaithfulStateL2 φ hφ hfaith).injective (by simpa using hfaith _ hx)
  add_left x y z := by
    change φ (star (ofFaithfulStateL2 φ hφ hfaith (x + y)) * ofFaithfulStateL2 φ hφ hfaith z) =
      φ (star (ofFaithfulStateL2 φ hφ hfaith x) * ofFaithfulStateL2 φ hφ hfaith z) +
        φ (star (ofFaithfulStateL2 φ hφ hfaith y) * ofFaithfulStateL2 φ hφ hfaith z)
    rw [map_add, star_add, add_mul, map_add]
  smul_left x y r := by
    change φ (star (ofFaithfulStateL2 φ hφ hfaith (r • x)) * ofFaithfulStateL2 φ hφ hfaith y) =
      star r * φ (star (ofFaithfulStateL2 φ hφ hfaith x) * ofFaithfulStateL2 φ hφ hfaith y)
    rw [map_smul, star_smul, smul_mul_assoc, map_smul, smul_eq_mul]

/-- Normed additive group induced by `instInnerProductSpaceCoreFaithfulStateL2`. -/
noncomputable instance : NormedAddCommGroup (FaithfulStateL2 φ hφ hfaith) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

/-- $\mathbb{C}$-Hilbert inner product space structure on `FaithfulStateL2`. -/
noncomputable instance : InnerProductSpace ℂ (FaithfulStateL2 φ hφ hfaith) :=
  InnerProductSpace.ofCore _

/-- The inner product on `FaithfulStateL2` evaluates as $\langle x, y \rangle_\varphi =
\varphi(x^* y)$. -/
@[simp, grind =] theorem inner_faithfulStateL2_eq (x y : FaithfulStateL2 φ hφ hfaith) :
    ⟪x, y⟫_ℂ = φ (star (ofFaithfulStateL2 φ hφ hfaith x) * ofFaithfulStateL2 φ hφ hfaith y) := rfl

/-- The squared Hilbert norm on `FaithfulStateL2` equals $\mathrm{Re}\,\varphi(x^* x)$. -/
theorem norm_sq_faithfulStateL2_eq (x : FaithfulStateL2 φ hφ hfaith) :
    ‖x‖ ^ 2 = (φ (star (ofFaithfulStateL2 φ hφ hfaith x) *
      ofFaithfulStateL2 φ hφ hfaith x)).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_faithfulStateL2_eq]; rfl

end CoreInstances

end FaithfulStateL2

end CStarAlgebra

/-! ### $L^2(\varphi)$-contractivity, peripheral rigidity, and fixed-point subalgebra -/

namespace LinearMap

namespace IsSchwarzMap

section InfiniteDimensional

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {φ : WeakDual ℂ A}

/-- **$L^2(\varphi)$-contractivity in the complex order**: for a $\varphi$-preserving unital
Schwarz map $\Phi$, $\varphi(\Phi(x)^* \Phi(x)) \le \varphi(x^* x)$ for all $x \in A$. -/
theorem state_star_map_mul_map_le {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hinv : ∀ x : A, φ (Φ x) = φ x) (x : A) :
    φ (star (Φ x) * Φ x) ≤ φ (star x * x) := by
  have hpos := TauCeti.map_nonneg_of_mem_stateSpace hφ (sub_nonneg.mpr (hΦ.star_map_mul_map_le x))
  rwa [map_sub, hinv (star x * x), sub_nonneg] at hpos

/-- **$L^2(\varphi)$-contractivity**: for a $\varphi$-preserving unital Schwarz map $\Phi$,
$\mathrm{Re}\,\varphi(\Phi(x)^* \Phi(x)) \le \mathrm{Re}\,\varphi(x^* x)$ for all $x \in A$. -/
theorem re_state_star_map_mul_map_le {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hinv : ∀ x : A, φ (Φ x) = φ x) (x : A) :
    (φ (star (Φ x) * Φ x)).re ≤ (φ (star x * x)).re := by
  have hsub := (Complex.nonneg_iff.mp (sub_nonneg.mpr
    (hΦ.state_star_map_mul_map_le hφ hinv x))).1
  rwa [Complex.sub_re, sub_nonneg] at hsub

private lemma eq_of_le_of_state_eq (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    {a b : A} (hab : a ≤ b) (hφeq : φ b = φ a) : a = b :=
  (sub_eq_zero.mp (CStarAlgebra.eq_zero_of_nonneg_of_state_eq_zero φ hfaith (sub_nonneg.mpr hab)
    (by rw [map_sub, hφeq, sub_self]))).symm

/-- Every peripheral eigenvector $x \in \ker(\Phi - \mu \mathrm{id}_A)$ ($|\mu| = 1$)
satisfies $\Phi(x^* x) = x^* x$. -/
theorem map_star_mul_self_of_apply_eq_smul {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (hinv : ∀ x : A, φ (Φ x) = φ x)
    {μ : ℂ} (hμ : ‖μ‖ = 1) {x : A} (hx : Φ x = μ • x) :
    Φ (star x * x) = star x * x := by
  have hstar_mul : star μ * μ = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; simp
  have hle : star x * x ≤ Φ (star x * x) := by
    have hsch := hΦ.star_map_mul_map_le x
    rwa [hx, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hstar_mul, one_smul] at hsch
  exact (eq_of_le_of_state_eq hfaith hle (hinv (star x * x))).symm

/-- Every peripheral eigenvector $x \in \ker(\Phi - \mu \mathrm{id}_A)$ ($|\mu| = 1$)
satisfies $\Phi(x x^*) = x x^*$. -/
theorem map_mul_star_self_of_apply_eq_smul {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (hinv : ∀ x : A, φ (Φ x) = φ x)
    {μ : ℂ} (hμ : ‖μ‖ = 1) {x : A} (hx : Φ x = μ • x) :
    Φ (x * star x) = x * star x := by
  have hstar : Φ (star x) = star μ • star x := by rw [hΦ.map_star, hx, star_smul]
  simpa using hΦ.map_star_mul_self_of_apply_eq_smul hfaith hinv (by simpa using hμ) hstar

private lemma eq_zero_of_forall_stateSpace_eq_zero {w : A}
    (hw : ∀ ψ ∈ TauCeti.stateSpace A, ψ w = 0) : w = 0 := by
  have hw_star : ∀ ψ ∈ TauCeti.stateSpace A, ψ (star w) = 0 := fun ψ hψ ↦ by
    rw [CStarAlgebra.map_star_of_mem_stateSpace ψ hψ, hw ψ hψ, star_zero]
  have hr : (realPart w : A) = 0 := by
    have h0 : ∀ ψ ∈ TauCeti.stateSpace A, ψ (realPart w : A) = 0 := fun ψ hψ ↦ by
      simp [realPart_apply_coe, ← Complex.coe_smul, hw ψ hψ, hw_star ψ hψ]
    exact le_antisymm
      (neg_nonneg.mp (TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun ψ hψ ↦ by simp [h0 ψ hψ]))
      (TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun ψ hψ ↦ by simp [h0 ψ hψ])
  have hi : (imaginaryPart w : A) = 0 := by
    have h0 : ∀ ψ ∈ TauCeti.stateSpace A, ψ (imaginaryPart w : A) = 0 := fun ψ hψ ↦ by
      simp [imaginaryPart_apply_coe, ← Complex.coe_smul, hw ψ hψ, hw_star ψ hψ]
    exact le_antisymm
      (neg_nonneg.mp (TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun ψ hψ ↦ by simp [h0 ψ hψ]))
      (TauCeti.nonneg_iff_forall_stateSpace_nonneg.mpr fun ψ hψ ↦ by simp [h0 ψ hψ])
  rw [← realPart_add_I_smul_imaginaryPart w, hr, hi, smul_zero, add_zero]

/-- **Peripheral multiplicative rigidity (right factor)**: for any $x \in \ker(\Phi - \mu
\mathrm{id}_A)$ with $|\mu| = 1$ and any $y \in A$, $\Phi(y x) = \mu \Phi(y) x$. -/
theorem map_mul_left_of_apply_eq_smul {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (hinv : ∀ x : A, φ (Φ x) = φ x)
    {μ : ℂ} (hμ : ‖μ‖ = 1) {x : A} (hx : Φ x = μ • x) (y : A) :
    Φ (y * x) = μ • (Φ y * x) := by
  have hxx := hΦ.map_star_mul_self_of_apply_eq_smul hfaith hinv hμ hx
  have hstar_mul : star μ * μ = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; simp
  suffices hstar_form : ∀ u : A, Φ (star u * x) = μ • (star (Φ u) * x) by
    simpa [hΦ.map_star] using hstar_form (star y)
  intro u
  set c : A := Φ (star u * u) - star (Φ u) * Φ u
  set w : A := Φ (star u * x) - μ • (star (Φ u) * x)
  have hsw : star w = Φ (star x * u) - star μ • (star x * Φ u) := by
    simp only [w, star_sub, star_smul, star_mul, star_star]; rw [← hΦ.map_star, star_mul, star_star]
  have hquad (t : ℂ) : 0 ≤ c + t • w + star t • star w := by
    have hpos := sub_nonneg.mpr (hΦ.star_map_mul_map_le (u + t • x))
    have h1 : Φ (star (u + t • x) * (u + t • x)) = Φ (star u * u) + t • Φ (star u * x) +
        star t • Φ (star x * u) + (star t * t) • (star x * x) := by
      simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        map_add, map_smul, smul_add, smul_smul, hxx]
      rw [mul_comm t (star t)]; abel
    have h2 : star (Φ (u + t • x)) * Φ (u + t • x) = star (Φ u) * Φ u +
        t • (μ • (star (Φ u) * x)) + star t • (star μ • (star x * Φ u)) +
        (star t * t) • (star x * x) := by
      rw [map_add, map_smul, hx, smul_smul, star_add, star_smul, smul_smul, star_mul t μ]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      rw [show (t * μ) * (star μ * star t) = star t * t by
        calc (t * μ) * (star μ * star t) = (star t * t) * (star μ * μ) := by ring
          _ = star t * t := by rw [hstar_mul, mul_one]]
      rw [mul_comm (star μ) (star t)]; abel
    have hcomb : Φ (star (u + t • x) * (u + t • x)) -
        star (Φ (u + t • x)) * Φ (u + t • x) = c + t • w + star t • star w := by
      rw [h1, h2, hsw]; simp only [c, w, smul_sub]; abel
    rwa [hcomb] at hpos
  have hw0 : ∀ ψ ∈ TauCeti.stateSpace A, ψ w = 0 := by
    intro ψ hψ; by_contra hne
    have hnorm_pos : 0 < ‖ψ w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    set a := (ψ c).re; let r : ℝ := (|a| + 1) / ‖ψ w‖ ^ 2; let t : ℂ := -(r : ℂ) * star (ψ w)
    have hre := (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace hψ (hquad t))).1
    have hψsw : ψ (star w) = star (ψ w) := CStarAlgebra.map_star_of_mem_stateSpace ψ hψ w
    have hexpand : (ψ (c + t • w + star t • star w)).re = a + 2 * (t * ψ w).re := by
      simp only [map_add, map_smul, smul_eq_mul, hψsw, Complex.add_re]
      have hconj : (star t * star (ψ w)).re = (t * ψ w).re := by
        rw [← star_mul', Complex.star_def, Complex.conj_re]
      change a + (t * ψ w).re + (star t * star (ψ w)).re = a + 2 * (t * ψ w).re; linarith
    have htw : (t * ψ w).re = -(|a| + 1) := by
      have hmul : star (ψ w) * ψ w = ((‖ψ w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      dsimp [t, r]; rw [mul_assoc, ← Complex.star_def, hmul, neg_mul, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ hnorm_pos.ne']; simp
    rw [hexpand, htw] at hre
    have h1 := le_abs_self (ψ c).re; have h2 := abs_nonneg (ψ c).re
    change 0 ≤ (ψ c).re + 2 * -(|(ψ c).re| + 1) at hre
    revert hre h1 h2; generalize (ψ c).re = u; intros; linarith
  exact sub_eq_zero.mp (eq_zero_of_forall_stateSpace_eq_zero hw0)

/-- **Peripheral multiplicative rigidity (left factor)**: for any $x \in \ker(\Phi - \mu
\mathrm{id}_A)$ with $|\mu| = 1$ and any $y \in A$, $\Phi(x y) = \mu x \Phi(y)$. -/
theorem map_mul_right_of_apply_eq_smul {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (hinv : ∀ x : A, φ (Φ x) = φ x)
    {μ : ℂ} (hμ : ‖μ‖ = 1) {x : A} (hx : Φ x = μ • x) (y : A) :
    Φ (x * y) = μ • (x * Φ y) := by
  have hstar : Φ (star x) = star μ • star x := by rw [hΦ.map_star, hx, star_smul]
  have hleft := hΦ.map_mul_left_of_apply_eq_smul hfaith hinv (by simpa using hμ) hstar (star y)
  simpa [← hΦ.map_star, star_mul, star_smul] using congrArg star hleft

/-- The fixed-point space $\ker(\Phi - \mathrm{id}_A)$ of a $\varphi$-preserving unital
Schwarz map is a unital $*$-subalgebra of $A$. -/
def fixedPointStarSubalgebra {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    StarSubalgebra ℂ A where
  carrier := {x : A | Φ x = x}
  zero_mem' := map_zero Φ
  one_mem' := hΦ.map_one
  add_mem' {x y} hx hy := by change Φ (x + y) = x + y; rw [map_add, hx, hy]
  mul_mem' {x y} hx hy := by
    change Φ (x * y) = x * y
    have hx' : Φ x = (1 : ℂ) • x := by simpa using hx
    have hy' : Φ y = y := hy
    rw [hΦ.map_mul_right_of_apply_eq_smul hfaith hinv norm_one hx' y, hy', one_smul]
  algebraMap_mem' c := by
    change Φ (algebraMap ℂ A c) = algebraMap ℂ A c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hΦ.map_one]
  star_mem' {x} hx := by change Φ (star x) = star x; rw [hΦ.map_star, hx]

theorem fixedPointStarSubalgebra_def {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    (hΦ.fixedPointStarSubalgebra hfaith hinv : Set A) = {x : A | Φ x = x} := rfl

@[simp, grind =]
theorem mem_fixedPointStarSubalgebra_iff {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (hinv : ∀ x : A, φ (Φ x) = φ x) {x : A} :
    x ∈ hΦ.fixedPointStarSubalgebra hfaith hinv ↔ Φ x = x := Iff.rfl

@[simp]
theorem toSubmodule_fixedPointStarSubalgebra {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    (hΦ.fixedPointStarSubalgebra hfaith hinv).toSubmodule =
      LinearMap.ker (Φ - LinearMap.id) := by ext x; simp [sub_eq_zero]

end InfiniteDimensional

end IsSchwarzMap

/-- Every $\Phi$-subharmonic $*$-projection is $\Phi$-harmonic when $\Phi$ preserves a faithful
state $\varphi$. -/
theorem IsSubharmonicProj.isHarmonicProj {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {φ : WeakDual ℂ A}
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) {Φ : A →ₗ[ℂ] A}
    (hinv : ∀ x : A, φ (Φ x) = φ x) {p : A} (hp : Φ.IsSubharmonicProj p) :
    Φ.IsHarmonicProj p :=
  ⟨hp.1, (IsSchwarzMap.eq_of_le_of_state_eq hfaith hp.2 (hinv p)).symm⟩

end LinearMap

/-! ### Finite-dimensional spectral structure and mean ergodic theorem -/

namespace LinearMap

namespace IsSchwarzMap

section FiniteDimensional

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A] {φ : WeakDual ℂ A}

private lemma mem_spectrum_of_apply_eq_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} {μ : ℂ} {x : V} (hx : f x = μ • x) (hx0 : x ≠ 0) :
    μ ∈ spectrum ℂ f :=
  (Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩)).mem_spectrum

private lemma l2_opNorm_le_one {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) :
    let e := CStarAlgebra.toFaithfulStateL2 φ hφ hfaith
    ‖((e.toLinearMap.comp Φ).comp e.symm.toLinearMap).toContinuousLinearMap‖ ≤ 1 := by
  intro e; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply]
  rw [CStarAlgebra.norm_sq_faithfulStateL2_eq, CStarAlgebra.norm_sq_faithfulStateL2_eq]
  exact hΦ.re_state_star_map_mul_map_le hφ hinv (e.symm v)

/-- Every eigenvalue $\mu \in \sigma(\Phi)$ of a $\varphi$-preserving unital Schwarz
operator on a finite-dimensional $C^*$-algebra satisfies $\|\mu\| \le 1$. -/
theorem norm_le_one_of_mem_spectrum {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) {μ : ℂ} (hμ : μ ∈ spectrum ℂ Φ) : ‖μ‖ ≤ 1 := by
  obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
  have hx0 : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
  have hnorm_pos : 0 < (φ (star x * x)).re := by
    have hpos := TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg x)
    refine lt_of_le_of_ne (Complex.nonneg_iff.mp hpos).1 fun heq ↦ hx0 (hfaith x ?_)
    exact Complex.ext heq.symm (Complex.nonneg_iff.mp hpos).2.symm
  have hre : (φ (star (Φ x) * Φ x)).re = ‖μ‖ ^ 2 * (φ (star x * x)).re := by
    have hstar : star μ * μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hx.apply_eq_smul, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hstar, map_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
  have hle : ‖μ‖ ^ 2 * (φ (star x * x)).re ≤ 1 * (φ (star x * x)).re := by
    rw [one_mul, ← hre]; exact hΦ.re_state_star_map_mul_map_le hφ hinv x
  nlinarith [le_of_mul_le_mul_right hle hnorm_pos, norm_nonneg μ]

private lemma ker_le_ker_adjoint_of_unit_circle {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    let e := CStarAlgebra.toFaithfulStateL2 φ hφ hfaith
    let T := star μ • ((e.toLinearMap.comp Φ).comp e.symm.toLinearMap)
    LinearMap.ker (T - LinearMap.id) ≤ LinearMap.ker (T.adjoint - LinearMap.id) := by
  intro e T x hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
  have hT_norm : ‖T.toContinuousLinearMap‖ ≤ 1 := by
    have hT_eq : T.toContinuousLinearMap =
        star μ • ((e.toLinearMap.comp Φ).comp e.symm.toLinearMap).toContinuousLinearMap := rfl
    rw [hT_eq, norm_smul, norm_star, hμ, one_mul]; exact hΦ.l2_opNorm_le_one hφ hfaith hinv
  have hTadj_norm : ‖T.adjoint.toContinuousLinearMap‖ ≤ 1 := by
    rw [LinearMap.adjoint_toContinuousLinearMap, LinearIsometryEquiv.norm_map]; exact hT_norm
  have hadj_x : ‖T.adjoint x‖ ≤ ‖x‖ := by
    simpa [LinearMap.coe_toContinuousLinearMap'] using
      T.adjoint.toContinuousLinearMap.le_of_opNorm_le hTadj_norm x
  have hsq : ‖T.adjoint x - x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), LinearMap.adjoint_inner_left, hx,
      (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm]
    nlinarith [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hadj_x]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- For every peripheral scalar $|\mu| = 1$, $\ker(\Phi - \mu \mathrm{id}_A)$ and
$\mathrm{ran}(\Phi - \mu \mathrm{id}_A)$ are orthogonal with respect to
$\langle \cdot, \cdot \rangle_\varphi$. -/
theorem state_star_mul_eq_zero_of_mem_ker_of_mem_range {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) {μ : ℂ} (hμ : ‖μ‖ = 1)
    {x : A} (hx : x ∈ LinearMap.ker (Φ - μ • LinearMap.id))
    {z : A} (hz : z ∈ LinearMap.range (Φ - μ • LinearMap.id)) :
    φ (star x * z) = 0 := by
  let L := CStarAlgebra.FaithfulStateL2 φ hφ hfaith
  let e : A ≃ₗ[ℂ] L := CStarAlgebra.toFaithfulStateL2 φ hφ hfaith
  let T : L →ₗ[ℂ] L := star μ • ((e.toLinearMap.comp Φ).comp e.symm.toLinearMap)
  have hstar_mul : star μ * μ = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ]; simp
  have hxT : e x ∈ LinearMap.ker (T - LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    change star μ • e (Φ x) = e x; rw [hx, map_smul, smul_smul, hstar_mul, one_smul]
  have hxadj := hΦ.ker_le_ker_adjoint_of_unit_circle hφ hfaith hinv hμ hxT
  obtain ⟨y, hy⟩ := hz
  have hyT : e z = (T - (LinearMap.id : L →ₗ[ℂ] L)) (μ • e y) := by
    rw [← hy, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul]
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearMap.id_apply,
          LinearEquiv.symm_apply_apply,
      map_smul, smul_sub, smul_smul]
    rw [mul_comm μ (star μ), hstar_mul, one_smul]
  have hinner : ⟪e x, e z⟫_ℂ = 0 := by
    rw [hyT, ← LinearMap.adjoint_inner_left]
    have hadj : (T - LinearMap.id).adjoint = T.adjoint - LinearMap.id := by
      ext v; refine ext_inner_left ℂ fun w ↦ ?_; simp [LinearMap.adjoint_inner_right]
    rw [hadj, hxadj, inner_zero_left]
  rw [CStarAlgebra.inner_faithfulStateL2_eq] at hinner; exact hinner

/-- For every peripheral scalar $|\mu| = 1$, $\ker(\Phi - \mu \mathrm{id}_A)$ and
$\mathrm{ran}(\Phi - \mu \mathrm{id}_A)$ are disjoint. -/
theorem disjoint_ker_range_sub_smul {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    Disjoint (LinearMap.ker (Φ - μ • LinearMap.id)) (LinearMap.range (Φ - μ • LinearMap.id)) := by
  rw [disjoint_iff, eq_bot_iff]; intro x ⟨hxker, hxran⟩
  exact hfaith x (hΦ.state_star_mul_eq_zero_of_mem_ker_of_mem_range hφ hfaith hinv hμ hxker hxran)

/-- For every peripheral scalar $|\mu| = 1$, $\ker(\Phi - \mu \mathrm{id}_A)$ and
$\mathrm{ran}(\Phi - \mu \mathrm{id}_A)$ span $A$. -/
theorem ker_sup_range_sub_smul_eq_top {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    LinearMap.ker (Φ - μ • LinearMap.id) ⊔ LinearMap.range (Φ - μ • LinearMap.id) = ⊤ := by
  let F := Φ - μ • LinearMap.id
  have hdisj := hΦ.disjoint_ker_range_sub_smul hφ hfaith hinv hμ
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker F) (LinearMap.range F)
  rw [hdisj.eq_bot, finrank_bot, add_zero, add_comm,
    LinearMap.finrank_range_add_finrank_ker] at hsum
  exact Submodule.eq_top_of_finrank_eq hsum

/-- **Peripheral semisimplicity**: for every $\mu \in \mathbb{C}$ with $|\mu| = 1$,
$\ker((\Phi - \mu \mathrm{id}_A)^2) = \ker(\Phi - \mu \mathrm{id}_A)$. -/
theorem ker_sub_smul_sq_eq {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    LinearMap.ker ((Φ - μ • LinearMap.id) ^ 2) = LinearMap.ker (Φ - μ • LinearMap.id) := by
  let F := Φ - μ • LinearMap.id; refine le_antisymm ?_ (LinearMap.ker_le_ker_comp F F)
  intro x hx; rw [LinearMap.mem_ker, pow_two, mul_apply_eq_comp] at hx
  have hmem_inf : F x ∈ LinearMap.ker F ⊓ LinearMap.range F := ⟨hx, ⟨x, rfl⟩⟩
  rwa [(hΦ.disjoint_ker_range_sub_smul hφ hfaith hinv hμ).eq_bot, Submodule.mem_bot] at hmem_inf

/-! ### Cesàro orthogonal projection and mean ergodic convergence -/

private noncomputable def cesaroSubmodule (Φ : A →ₗ[ℂ] A) (hφ : φ ∈ TauCeti.stateSpace A)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) :
    Submodule ℂ (CStarAlgebra.FaithfulStateL2 φ hφ hfaith) :=
  (LinearMap.ker (Φ - LinearMap.id)).map (CStarAlgebra.toFaithfulStateL2 φ hφ hfaith).toLinearMap

/-- The $\langle \cdot, \cdot \rangle_\varphi$-orthogonal projection onto the fixed-point space
$\ker(\Phi - \mathrm{id}_A)$. -/
noncomputable def cesaroProjection {Φ : A →ₗ[ℂ] A} (_hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) :
    A →ₗ[ℂ] A :=
  let e := CStarAlgebra.toFaithfulStateL2 φ hφ hfaith
  let K := (LinearMap.ker (Φ - LinearMap.id)).map e.toLinearMap
  have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  (e.symm.toLinearMap.comp K.starProjection.toLinearMap).comp e.toLinearMap

/-- Definitional formula for `LinearMap.IsSchwarzMap.cesaroProjection`. -/
theorem cesaroProjection_def {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) :
    hΦ.cesaroProjection hφ hfaith =
      let e := CStarAlgebra.toFaithfulStateL2 φ hφ hfaith
      let K := (LinearMap.ker (Φ - LinearMap.id)).map e.toLinearMap
      have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
      (e.symm.toLinearMap.comp K.starProjection.toLinearMap).comp e.toLinearMap := rfl

private lemma cesaroProjection_apply_eq {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (x : A) :
    have : CompleteSpace (cesaroSubmodule Φ hφ hfaith) := FiniteDimensional.completeSpace ℂ _
    hΦ.cesaroProjection hφ hfaith x = (CStarAlgebra.toFaithfulStateL2 φ hφ hfaith).symm
      ((cesaroSubmodule Φ hφ hfaith).starProjection
        (CStarAlgebra.toFaithfulStateL2 φ hφ hfaith x)) := rfl

/-- The range of `cesaroProjection` is $\ker(\Phi - \mathrm{id}_A)$. -/
theorem range_cesaroProjection {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) :
    LinearMap.range (hΦ.cesaroProjection hφ hfaith) = LinearMap.ker (Φ - LinearMap.id) := by
  let e := CStarAlgebra.toFaithfulStateL2 φ hφ hfaith
  have : CompleteSpace (cesaroSubmodule Φ hφ hfaith) := FiniteDimensional.completeSpace ℂ _
  ext x; simp only [LinearMap.mem_range, cesaroProjection_apply_eq]; refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rcases Submodule.mem_map.mp
      ((cesaroSubmodule Φ hφ hfaith).starProjection_apply_mem (e y)) with ⟨z, hz, hze⟩
    simpa [e, ← hze] using hz
  · have hxK : CStarAlgebra.toFaithfulStateL2 φ hφ hfaith x ∈ cesaroSubmodule Φ hφ hfaith :=
      Submodule.mem_map_of_mem hx
    rw [(cesaroSubmodule Φ hφ hfaith).starProjection_eq_self_iff.mpr hxK]; simp

/-- `cesaroProjection` is idempotent: `P ∘ₗ P = P`. -/
theorem cesaroProjection_comp_self {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) :
    (hΦ.cesaroProjection hφ hfaith).comp (hΦ.cesaroProjection hφ hfaith) =
      hΦ.cesaroProjection hφ hfaith := by
  let e := CStarAlgebra.toFaithfulStateL2 φ hφ hfaith
  have : CompleteSpace (cesaroSubmodule Φ hφ hfaith) := FiniteDimensional.completeSpace ℂ _
  ext x; simp only [LinearMap.comp_apply, cesaroProjection_apply_eq, LinearEquiv.apply_symm_apply]
  have happly := congrArg (fun f ↦ f (e x))
    (cesaroSubmodule Φ hφ hfaith).isIdempotentElem_starProjection.eq
  simpa [e, mul_apply_eq_comp] using congrArg e.symm happly

@[simp] theorem cesaroProjection_cesaroProjection {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (x : A) :
    hΦ.cesaroProjection hφ hfaith (hΦ.cesaroProjection hφ hfaith x) =
      hΦ.cesaroProjection hφ hfaith x :=
  LinearMap.congr_fun (hΦ.cesaroProjection_comp_self hφ hfaith) x

/-- `Φ ∘ₗ P = P` for `P = hΦ.cesaroProjection hφ hfaith`. -/
theorem comp_cesaroProjection {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) :
    Φ.comp (hΦ.cesaroProjection hφ hfaith) = hΦ.cesaroProjection hφ hfaith := by
  ext x
  have hmem : hΦ.cesaroProjection hφ hfaith x ∈ LinearMap.ker (Φ - LinearMap.id) := by
    rw [← hΦ.range_cesaroProjection hφ hfaith]; exact ⟨x, rfl⟩
  exact sub_eq_zero.mp hmem

@[simp] theorem apply_cesaroProjection {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (x : A) :
    Φ (hΦ.cesaroProjection hφ hfaith x) = hΦ.cesaroProjection hφ hfaith x :=
  LinearMap.congr_fun (hΦ.comp_cesaroProjection hφ hfaith) x

/-- `P ∘ₗ Φ = P` for `P = hΦ.cesaroProjection hφ hfaith`. -/
theorem cesaroProjection_comp {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) :
    (hΦ.cesaroProjection hφ hfaith).comp Φ = hΦ.cesaroProjection hφ hfaith := by
  let e := CStarAlgebra.toFaithfulStateL2 φ hφ hfaith
  have : CompleteSpace (cesaroSubmodule Φ hφ hfaith) := FiniteDimensional.completeSpace ℂ _
  ext x
  have hdiff : e (Φ x - x) ∈ (cesaroSubmodule Φ hφ hfaith)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro k hk
    rcases Submodule.mem_map.mp hk with ⟨y, hy, rfl⟩
    rw [CStarAlgebra.inner_faithfulStateL2_eq]
    exact hΦ.state_star_mul_eq_zero_of_mem_ker_of_mem_range hφ hfaith hinv norm_one
      (by simpa using hy) ⟨x, by simp [e]⟩
  have hP0 : hΦ.cesaroProjection hφ hfaith (Φ x - x) = 0 := by
    rw [cesaroProjection_apply_eq,
      (Submodule.starProjection_apply_eq_zero_iff (K := cesaroSubmodule Φ hφ hfaith)).mpr hdiff,
      map_zero]
  rw [LinearMap.comp_apply]; exact sub_eq_zero.mp (by rw [← map_sub, hP0])

@[simp] theorem cesaroProjection_apply_map {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) (x : A) :
    hΦ.cesaroProjection hφ hfaith (Φ x) = hΦ.cesaroProjection hφ hfaith x :=
  LinearMap.congr_fun (hΦ.cesaroProjection_comp hφ hfaith hinv) x

/-- `cesaroProjection` is symmetric with respect to $\langle \cdot, \cdot \rangle_\varphi$:
$\varphi(P(x)^* y) = \varphi(x^* P(y))$. -/
theorem state_star_cesaroProjection_mul {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (x y : A) :
    φ (star (hΦ.cesaroProjection hφ hfaith x) * y) =
      φ (star x * hΦ.cesaroProjection hφ hfaith y) := by
  let e := CStarAlgebra.toFaithfulStateL2 φ hφ hfaith
  have : CompleteSpace (cesaroSubmodule Φ hφ hfaith) := FiniteDimensional.completeSpace ℂ _
  have hsymm := (cesaroSubmodule Φ hφ hfaith).starProjection_isSymmetric (e x) (e y)
  rw [CStarAlgebra.inner_faithfulStateL2_eq, CStarAlgebra.inner_faithfulStateL2_eq] at hsymm
  rw [cesaroProjection_apply_eq, cesaroProjection_apply_eq]; exact hsymm

/-- A vector is fixed by `cesaroProjection` iff it is fixed by $\Phi$. -/
theorem cesaroProjection_eq_self_iff {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) {x : A} :
    hΦ.cesaroProjection hφ hfaith x = x ↔ Φ x = x := by
  have : CompleteSpace (cesaroSubmodule Φ hφ hfaith) := FiniteDimensional.completeSpace ℂ _
  refine ⟨fun h ↦ h ▸ hΦ.apply_cesaroProjection hφ hfaith x, fun hx ↦ ?_⟩
  have hxK : CStarAlgebra.toFaithfulStateL2 φ hφ hfaith x ∈ cesaroSubmodule Φ hφ hfaith :=
    Submodule.mem_map_of_mem (sub_eq_zero.mpr hx)
  rw [cesaroProjection_apply_eq, (cesaroSubmodule Φ hφ hfaith).starProjection_eq_self_iff.mpr hxK]
  simp

@[simp] theorem cesaroProjection_one {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) :
    hΦ.cesaroProjection hφ hfaith 1 = 1 :=
  (hΦ.cesaroProjection_eq_self_iff hφ hfaith).mpr hΦ.map_one

@[simp] theorem state_cesaroProjection {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (x : A) :
    φ (hΦ.cesaroProjection hφ hfaith x) = φ x := by
  simpa [hΦ.cesaroProjection_one hφ hfaith] using
    (hΦ.state_star_cesaroProjection_mul hφ hfaith 1 x).symm

private lemma sub_cesaroProjection_mem_range {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) (x : A) :
    x - hΦ.cesaroProjection hφ hfaith x ∈ LinearMap.range (Φ - LinearMap.id) := by
  have hx : x ∈ LinearMap.ker (Φ - (1 : ℂ) • LinearMap.id) ⊔
      LinearMap.range (Φ - (1 : ℂ) • LinearMap.id) := by
    rw [hΦ.ker_sup_range_sub_smul_eq_top hφ hfaith hinv norm_one]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨k, hk, r, hr, rfl⟩
  rw [one_smul] at hk hr
  have hkP : hΦ.cesaroProjection hφ hfaith k = k :=
    (hΦ.cesaroProjection_eq_self_iff hφ hfaith).mpr (sub_eq_zero.mp hk)
  have hrP : hΦ.cesaroProjection hφ hfaith r = 0 := by
    rcases hr with ⟨y, rfl⟩
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      hΦ.cesaroProjection_apply_map hφ hfaith hinv, sub_self]
  rw [map_add, hkP, hrP, add_zero]; simpa using hr

private lemma tendsto_inv_nat_smul_zero_of_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℕ → E) {C : ℝ} (hC : ∀ᶠ n in atTop, ‖f n‖ ≤ C) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • f n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound : ∀ᶠ (n : ℕ) in atTop, ‖(n : ℂ)⁻¹ • f n‖ ≤ (n : ℝ)⁻¹ * max C 0 := by
    filter_upwards [hC] with n hn
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hn.trans (le_max_left C 0)) (by positivity)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * max C 0) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (max C 0)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

/-- **Mean ergodic convergence (`Icc 1 n`)**: as $n \to \infty$, the Cesàro averages
$\frac{1}{n}\sum_{k=1}^n \Phi^k(x)$ converge in norm to `cesaroProjection x`. -/
theorem tendsto_cesaro_Icc {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) (x : A) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (Φ ^ k) x)
      atTop (𝓝 (hΦ.cesaroProjection hφ hfaith x)) := by
  obtain ⟨z, hz⟩ := hΦ.sub_cesaroProjection_mem_range hφ hfaith hinv x
  have hx_split : x = hΦ.cesaroProjection hφ hfaith x + (Φ z - z) := by
    rw [LinearMap.sub_apply, LinearMap.id_apply] at hz; rw [hz]; abel
  have hpow_P (k : ℕ) : (Φ ^ k) (hΦ.cesaroProjection hφ hfaith x) =
      hΦ.cesaroProjection hφ hfaith x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, mul_apply_eq_comp, hΦ.apply_cesaroProjection hφ hfaith, ih]
  have hpow_diff (n : ℕ) (hn : 1 ≤ n) :
      (n : ℂ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (Φ ^ k) x - hΦ.cesaroProjection hφ hfaith x =
        (n : ℂ)⁻¹ • ((Φ ^ (n + 1)) z - Φ z) := by
    have hx' : ∀ k : ℕ, (Φ ^ k) x =
        hΦ.cesaroProjection hφ hfaith x + ((Φ ^ (k + 1)) z - (Φ ^ k) z) := fun k ↦ by
      conv_lhs => rw [hx_split]
      rw [map_add, hpow_P k, map_sub, ← mul_apply_eq_comp (Φ ^ k) Φ z, ← pow_succ]
    have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
    have htel := Finset.sum_Icc_sub hn (fun k ↦ (Φ ^ k) z)
    have hsum : ∑ k ∈ Finset.Icc 1 n, (Φ ^ k) x =
        n • hΦ.cesaroProjection hφ hfaith x + ((Φ ^ (n + 1)) z - Φ z) := by
      simp_rw [hx', Finset.sum_add_distrib, Finset.sum_const, hcard, htel, pow_one]
    rw [hsum, smul_add, ← Nat.cast_smul_eq_nsmul ℂ n, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]; abel
  have htend : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • ((Φ ^ (n + 1)) z - Φ z)) atTop (𝓝 0) := by
    refine tendsto_inv_nat_smul_zero_of_bound (C := 2 * ‖z‖) _ (Eventually.of_forall fun n ↦ ?_)
    calc ‖(Φ ^ (n + 1)) z - Φ z‖ ≤ ‖(Φ ^ (n + 1)) z‖ + ‖Φ z‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + ‖z‖ := add_le_add ((hΦ.pow (n + 1)).norm_map_le z) (hΦ.norm_map_le z)
      _ = 2 * ‖z‖ := (two_mul ‖z‖).symm
  rw [tendsto_iff_norm_sub_tendsto_zero, ← tendsto_zero_iff_norm_tendsto_zero]
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; exact (hpow_diff n hn).symm

/-- **Mean ergodic convergence (`range n`)**: as $n \to \infty$, the Cesàro averages
$\frac{1}{n}\sum_{k=0}^{n-1} \Phi^k(x)$ converge in norm to `cesaroProjection x`. -/
theorem tendsto_cesaro_range {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) (x : A) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, (Φ ^ k) x)
      atTop (𝓝 (hΦ.cesaroProjection hφ hfaith x)) := by
  have hdiff : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • (x - (Φ ^ n) x)) atTop (𝓝 0) := by
    refine tendsto_inv_nat_smul_zero_of_bound (C := 2 * ‖x‖) _ (Eventually.of_forall fun n ↦ ?_)
    calc ‖x - (Φ ^ n) x‖ ≤ ‖x‖ + ‖(Φ ^ n) x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖x‖ := add_le_add le_rfl ((hΦ.pow n).norm_map_le x)
      _ = 2 * ‖x‖ := (two_mul ‖x‖).symm
  have hsum := (hΦ.tendsto_cesaro_Icc hφ hfaith hinv x).add hdiff
  rw [add_zero] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have h1 := Finset.sum_range_succ (fun k ↦ (Φ ^ k) x) n
  have h2 : ∑ k ∈ Finset.range (n + 1), (Φ ^ k) x = x + ∑ k ∈ Finset.Icc 1 n, (Φ ^ k) x := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1),
      pow_zero, one_apply_eq_self, Nat.zero_add, Finset.Ico_add_one_right_eq_Icc]
  have hsub : ∑ k ∈ Finset.Icc 1 n, (Φ ^ k) x + (x - (Φ ^ n) x) =
      ∑ k ∈ Finset.range n, (Φ ^ k) x := by
    calc ∑ k ∈ Finset.Icc 1 n, (Φ ^ k) x + (x - (Φ ^ n) x)
        = (x + ∑ k ∈ Finset.Icc 1 n, (Φ ^ k) x) - (Φ ^ n) x := by abel
      _ = ∑ k ∈ Finset.range (n + 1), (Φ ^ k) x - (Φ ^ n) x := by rw [← h2]
      _ = ∑ k ∈ Finset.range n, (Φ ^ k) x := by rw [h1, add_sub_cancel_right]
  rw [← smul_add, hsub]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma tendsto_clm_of_forall_tendsto {T : ℕ → A →L[ℂ] A} {P : A →L[ℂ] A}
    (h : ∀ x : A, Tendsto (fun n ↦ T n x) atTop (𝓝 (P x))) : Tendsto T atTop (𝓝 P) := by
  let b := Module.finBasis ℂ A; obtain ⟨C, -, hbound⟩ := b.exists_opNorm_le (F := A)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle : ∀ n : ℕ, ‖T n - P‖ ≤ C * ∑ i, ‖T n (b i) - P (b i)‖ := fun n ↦
    hbound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun i ↦ by
      simpa using Finset.single_le_sum (fun j _ ↦ norm_nonneg (T n (b j) - P (b j)))
        (Finset.mem_univ i)
  have hsum : Tendsto (fun n : ℕ ↦ C * ∑ i, ‖T n (b i) - P (b i)‖) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_iff_norm_sub_tendsto_zero.mp (h (b i))).const_mul C
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hsum

omit [FiniteDimensional ℂ A] in
private lemma toContinuousLinearMap_pow_apply {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (k : ℕ) (x : A) : (hΦ.toContinuousLinearMap ^ k) x = (Φ ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, toContinuousLinearMap_apply, ih, pow_succ',
        mul_apply_eq_comp]

/-- **Mean ergodic convergence (`Icc 1 n`, operator norm)**: the Cesàro averages of
`hΦ.toContinuousLinearMap` converge in `A →L[ℂ] A` to
`(hΦ.cesaroProjection hφ hfaith).toContinuousLinearMap`. -/
theorem tendsto_cesaro_Icc_clm {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.Icc 1 n, (hΦ.toContinuousLinearMap ^ k))
      atTop (𝓝 (hΦ.cesaroProjection hφ hfaith).toContinuousLinearMap) :=
  tendsto_clm_of_forall_tendsto fun x ↦ by
    simpa only [smul_apply, sum_apply, toContinuousLinearMap_pow_apply,
      LinearMap.coe_toContinuousLinearMap'] using hΦ.tendsto_cesaro_Icc hφ hfaith hinv x

/-- **Mean ergodic convergence (`range n`, operator norm)**: the Cesàro averages of
`hΦ.toContinuousLinearMap` converge in `A →L[ℂ] A` to
`(hΦ.cesaroProjection hφ hfaith).toContinuousLinearMap`. -/
theorem tendsto_cesaro_range_clm {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0)
    (hinv : ∀ x : A, φ (Φ x) = φ x) :
    Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, (hΦ.toContinuousLinearMap ^ k))
      atTop (𝓝 (hΦ.cesaroProjection hφ hfaith).toContinuousLinearMap) :=
  tendsto_clm_of_forall_tendsto fun x ↦ by
    simpa only [smul_apply, sum_apply, toContinuousLinearMap_pow_apply,
      LinearMap.coe_toContinuousLinearMap'] using hΦ.tendsto_cesaro_range hφ hfaith hinv x

end FiniteDimensional

/-! ### Spectral characterization of ergodicity -/

section Ergodicity

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A] {φ : WeakDual ℂ A}

/-- **Spectral characterization of ergodicity**: for a $\varphi$-preserving unital Schwarz
operator on a finite-dimensional $C^*$-algebra, $\Phi^k(x) \to \varphi(x) 1_A$ for all $x \in A$
if and only if every peripheral eigenvalue is $1$ and the fixed-point space is $\mathbb{C} 1_A$. -/
theorem forall_tendsto_pow_iff_forall_mem_spectrum_norm_eq_one {Φ : A →ₗ[ℂ] A}
    (hΦ : Φ.IsSchwarzMap) (hφ : φ ∈ TauCeti.stateSpace A)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    (∀ x : A, Tendsto (fun k : ℕ ↦ (Φ ^ k) x) atTop (𝓝 (φ x • 1))) ↔
      (∀ μ ∈ spectrum ℂ Φ, ‖μ‖ = 1 → μ = 1) ∧
        LinearMap.ker (Φ - LinearMap.id) = Submodule.span ℂ {(1 : A)} := by
  let H₀ : Submodule ℂ A := LinearMap.ker (WeakDual.toStrongDual φ : A →ₗ[ℂ] ℂ)
  have hH₀_inv : ∀ x ∈ H₀, Φ x ∈ H₀ := fun x hx ↦ by
    change φ (Φ x) = 0; rw [hinv]; exact hx
  let Φ₀ : Module.End ℂ H₀ := Φ.restrict hH₀_inv
  have hspan_le : Submodule.span ℂ {(1 : A)} ≤ LinearMap.ker (Φ - LinearMap.id) := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, hΦ.map_one, sub_self]
  constructor
  · intro hlim
    refine ⟨fun μ hμ hnorm ↦ ?_, le_antisymm (fun x hx ↦ ?_) hspan_le⟩
    · obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
      have hx0 : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
      have hx' : Φ x = μ • x := hx.apply_eq_smul
      by_contra hne
      have hφx : φ x = 0 := by
        have hinvx : φ x = μ * φ x := by
          calc φ x = φ (Φ x) := (hinv x).symm
            _ = φ (μ • x) := by rw [hx']
            _ = μ * φ x := map_smul _ _ _
        exact (mul_eq_zero.mp (by linear_combination hinvx)).resolve_left
          (sub_ne_zero.mpr (Ne.symm hne))
      have hpowx (k : ℕ) : (Φ ^ k) x = (μ ^ k) • x := by
        induction k with | zero => simp | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx', smul_smul, ← pow_succ]
      have hnorm0 : Tendsto (fun k : ℕ ↦ ‖(μ ^ k) • x‖) atTop (𝓝 0) := by
        simpa using (by simpa [hφx, hpowx] using hlim x :
          Tendsto (fun k : ℕ ↦ (μ ^ k) • x) atTop (𝓝 0)).norm
      have hconst : (fun k : ℕ ↦ ‖(μ ^ k) • x‖) = fun _ ↦ ‖x‖ := by
        ext k; rw [norm_smul, norm_pow, hnorm, one_pow, one_mul]
      rw [hconst] at hnorm0
      exact hx0 (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hnorm0))
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
      have hpowx (k : ℕ) : (Φ ^ k) x = x := by
        induction k with | zero => simp | succ k ih => rw [pow_succ, mul_apply_eq_comp, hx, ih]
      have hx_eq : x = φ x • (1 : A) := tendsto_nhds_unique (by simp [hpowx]) (hlim x)
      rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rintro ⟨hperiph, hker⟩ x
    have h1_not_mem : (1 : ℂ) ∉ spectrum ℂ Φ₀ := by
      intro h1
      obtain ⟨⟨v, hv0⟩, hv⟩ :=
        (Module.End.hasEigenvalue_iff_mem_spectrum.mpr h1).exists_hasEigenvector
      have hv_apply : Φ v = v := by simpa [Φ₀] using congrArg Subtype.val hv.apply_eq_smul
      have hv_ker : v ∈ Submodule.span ℂ {(1 : A)} := by
        rw [← hker, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hv_apply, sub_self]
      rcases Submodule.mem_span_singleton.mp hv_ker with ⟨c, rfl⟩
      have hc0 : c = 0 := by
        simpa [H₀, TauCeti.map_one_of_mem_stateSpace hφ] using hv0
      exact (Module.End.hasEigenvector_iff.mp hv).2 (Subtype.ext (by simp [hc0]))
    have hpow_one (k : ℕ) : (Φ ^ k) (φ x • (1 : A)) = φ x • (1 : A) := by
      induction k with | zero => simp | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, map_smul, hΦ.map_one, ih]
    have hy0 : x - φ x • (1 : A) ∈ H₀ := by
      change φ (x - φ x • 1) = 0
      rw [map_sub, map_smul, smul_eq_mul, TauCeti.map_one_of_mem_stateSpace hφ, mul_one, sub_self]
    have htend_y : Tendsto (fun k : ℕ ↦ (Φ ^ k) (x - φ x • 1)) atTop (𝓝 0) := by
      rcases subsingleton_or_nontrivial H₀ with _ | _
      · have hy_eq : x - φ x • (1 : A) = 0 :=
          congrArg Subtype.val (Subsingleton.elim (⟨x - φ x • 1, hy0⟩ : H₀) 0)
        simp [hy_eq]
      · let T : H₀ →L[ℂ] H₀ := LinearMap.toContinuousLinearMap Φ₀
        have hspec_sub : ∀ μ ∈ spectrum ℂ T, ‖μ‖₊ < 1 := by
          intro μ hμ; rw [ContinuousLinearMap.spectrum_eq] at hμ; change μ ∈ spectrum ℂ Φ₀ at hμ
          obtain ⟨⟨v, hv0⟩, hv⟩ :=
            (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
          have hv_apply : Φ v = μ • v := by simpa [Φ₀] using congrArg Subtype.val hv.apply_eq_smul
          have hvne := (Module.End.hasEigenvector_iff.mp hv).2
          have hμΦ := mem_spectrum_of_apply_eq_smul hv_apply (fun h0 ↦ hvne (Subtype.ext h0))
          exact lt_of_le_of_ne (hΦ.norm_le_one_of_mem_spectrum hφ hfaith hinv hμΦ)
            (fun heq ↦ h1_not_mem (hperiph μ hμΦ (congrArg NNReal.toReal heq) ▸ hμ))
        have hρ : spectralRadius ℂ T < 1 :=
          spectrum.spectralRadius_lt_of_forall_lt T
            fun μ hμ ↦ ENNReal.coe_lt_coe.mpr (hspec_sub μ hμ)
        rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_one] at hρ
        set r : ℝ := (gelfandRadius T + 1) / 2
        have hg_lt : gelfandRadius T < r := by dsimp [r]; linarith
        have hr_lt : r < 1 := by dsimp [r]; linarith
        obtain ⟨C, -, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt T hg_lt
        have hpow_coe (k : ℕ) :
            (Φ ^ k) (x - φ x • 1) = (((T ^ k) ⟨x - φ x • 1, hy0⟩ : H₀) : A) := by
          induction k with | zero => rfl | succ k ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]; rfl
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound (k : ℕ) :
            ‖(Φ ^ k) (x - φ x • 1)‖ ≤ C * ‖(⟨x - φ x • 1, hy0⟩ : H₀)‖ * r ^ k := by
          rw [hpow_coe k]; change ‖(T ^ k) ⟨x - φ x • 1, hy0⟩‖ ≤ _
          calc ‖(T ^ k) ⟨x - φ x • 1, hy0⟩‖ ≤ ‖T ^ k‖ * ‖(⟨x - φ x • 1, hy0⟩ : H₀)‖ :=
                (T ^ k).le_opNorm _
            _ ≤ (C * r ^ k) * ‖(⟨x - φ x • 1, hy0⟩ : H₀)‖ := by gcongr; exact hC k
            _ = C * ‖(⟨x - φ x • 1, hy0⟩ : H₀)‖ * r ^ k := by ring
        have hr_lim :
            Tendsto (fun k : ℕ ↦ C * ‖(⟨x - φ x • 1, hy0⟩ : H₀)‖ * r ^ k) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by dsimp [r]; linarith [gelfandRadius_nonneg T]) hr_lt).const_mul
              (C * ‖(⟨x - φ x • 1, hy0⟩ : H₀)‖)
        exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hr_lim
    have hsplit (k : ℕ) : (Φ ^ k) x = φ x • (1 : A) + (Φ ^ k) (x - φ x • 1) := by
      conv_lhs => rw [show x = φ x • (1 : A) + (x - φ x • 1) by abel]
      rw [map_add, hpow_one k]
    simpa [add_zero] using (htend_y.const_add (φ x • (1 : A))).congr fun k ↦ (hsplit k).symm

/-- **Spectral characterization of ergodicity (sphere intersection form)**: on a nontrivial
finite-dimensional $C^*$-algebra, $\Phi^k(x) \to \varphi(x) 1_A$ for all $x \in A$ if and only if
$\sigma(\Phi) \cap \mathbb{T} = \{1\}$ and $\ker(\Phi - \mathrm{id}_A) = \mathbb{C} 1_A$. -/
theorem forall_tendsto_pow_iff_peripheral_spectrum_eq_one [Nontrivial A] {Φ : A →ₗ[ℂ] A}
    (hΦ : Φ.IsSchwarzMap) (hφ : φ ∈ TauCeti.stateSpace A)
    (hfaith : ∀ x : A, φ (star x * x) = 0 → x = 0) (hinv : ∀ x : A, φ (Φ x) = φ x) :
    (∀ x : A, Tendsto (fun k : ℕ ↦ (Φ ^ k) x) atTop (𝓝 (φ x • 1))) ↔
      spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1 = {1} ∧
        LinearMap.ker (Φ - LinearMap.id) = Submodule.span ℂ {(1 : A)} := by
  have h1_mem : (1 : ℂ) ∈ spectrum ℂ Φ :=
    mem_spectrum_of_apply_eq_smul (by simp [hΦ.map_one]) (one_ne_zero : (1 : A) ≠ 0)
  have h_iff :
      (∀ μ ∈ spectrum ℂ Φ, ‖μ‖ = 1 → μ = 1) ↔ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1 = {1} := by
    refine ⟨fun h ↦ ?_, fun h μ hμ hn ↦ ?_⟩
    · ext μ; simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hμ, hn⟩ ↦ h μ hμ hn, fun heq ↦ heq ▸ ⟨h1_mem, norm_one⟩⟩
    · have hmem : μ ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1 := ⟨hμ, by simpa using hn⟩
      rwa [h, Set.mem_singleton_iff] at hmem
  rw [hΦ.forall_tendsto_pow_iff_forall_mem_spectrum_norm_eq_one hφ hfaith hinv, h_iff]

end Ergodicity
end IsSchwarzMap

end LinearMap

/-! ### Concrete non-abelian benchmark witnesses on $\mathcal{B}(\mathbb{C}^2)$ -/

namespace CStarAlgebra

section FinTwoWitness

local notation "e₂" => EuclideanSpace.basisFun (Fin 2) ℂ
local notation "H₂" => EuclideanSpace ℂ (Fin 2)
local notation "M₂" => EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)

private lemma rankOne_basis_mul (i j k l : Fin 2) :
    InnerProductSpace.rankOne ℂ (e₂ i) (e₂ j) * InnerProductSpace.rankOne ℂ (e₂ k) (e₂ l) =
      if j = k then InnerProductSpace.rankOne ℂ (e₂ i) (e₂ l) else 0 := by
  change InnerProductSpace.rankOne ℂ _ _ ∘L InnerProductSpace.rankOne ℂ _ _ = _
  rw [InnerProductSpace.rankOne_comp_rankOne, (e₂).inner_eq_ite]; split_ifs <;> simp

private lemma rankOne_basis_ne_zero (i j : Fin 2) :
    InnerProductSpace.rankOne ℂ (e₂ i) (e₂ j) ≠ 0 :=
  InnerProductSpace.rankOne_ne_zero
    ((e₂).orthonormal.ne_zero i) ((e₂).orthonormal.ne_zero j)

private lemma rankOne_basis_zero_add_one :
    InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) + InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1) = 1 := by
  have happly (i : Fin 2) : (InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) +
      InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1)) (e₂ i) = (1 : M₂) (e₂ i) := by
    rw [add_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, (e₂).inner_eq_ite, (e₂).inner_eq_ite, one_apply_eq_self]
    fin_cases i <;> simp
  apply ContinuousLinearMap.coe_injective; apply (e₂).toBasis.ext; intro i
  simpa using happly i

/-- The normalized trace state $\tau(T) = \frac{1}{2}(\langle e_0, T e_0 \rangle +
\langle e_1, T e_1 \rangle)$ on the non-abelian $C^*$-algebra $\mathcal{B}(\mathbb{C}^2)$. -/
noncomputable def normalizedTraceFinTwo : WeakDual ℂ M₂ :=
  StrongDual.toWeakDual <| LinearMap.mkContinuous
    { toFun := fun T ↦ (1 / 2 : ℂ) * (⟪e₂ 0, T (e₂ 0)⟫_ℂ + ⟪e₂ 1, T (e₂ 1)⟫_ℂ)
      map_add' := fun S T ↦ by simp only [add_apply, inner_add_right]; ring
      map_smul' := fun c T ↦ by simp only [smul_apply, inner_smul_right, RingHom.id_apply]; ring }
    1 fun T ↦ by
      have hle (i : Fin 2) : ‖⟪e₂ i, T (e₂ i)⟫_ℂ‖ ≤ ‖T‖ := by
        have h1 : ‖e₂ i‖ = 1 := (e₂).orthonormal.1 i
        calc ‖⟪e₂ i, T (e₂ i)⟫_ℂ‖ ≤ ‖e₂ i‖ * ‖T (e₂ i)‖ := norm_inner_le_norm _ _
          _ = ‖T (e₂ i)‖ := by rw [h1, one_mul]
          _ ≤ ‖T‖ * ‖e₂ i‖ := T.le_opNorm _
          _ = ‖T‖ := by rw [h1, mul_one]
      calc ‖(1 / 2 : ℂ) * _‖ = ‖(1 / 2 : ℂ)‖ * ‖_‖ := norm_mul _ _
        _ ≤ (1 / 2 : ℝ) * (‖T‖ + ‖T‖) := by
            rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
            exact mul_le_mul_of_nonneg_left
              ((norm_add_le _ _).trans (add_le_add (hle 0) (hle 1))) (by positivity)
        _ = 1 * ‖T‖ := by ring

theorem normalizedTraceFinTwo_def (T : M₂) :
    normalizedTraceFinTwo T = (1 / 2 : ℂ) * (⟪e₂ 0, T (e₂ 0)⟫_ℂ + ⟪e₂ 1, T (e₂ 1)⟫_ℂ) := rfl

@[simp, grind =]
theorem normalizedTraceFinTwo_apply (T : M₂) :
    normalizedTraceFinTwo T = (1 / 2 : ℂ) * (⟪e₂ 0, T (e₂ 0)⟫_ℂ + ⟪e₂ 1, T (e₂ 1)⟫_ℂ) := rfl

/-- The normalized trace $\tau$ belongs to the state space of $\mathcal{B}(\mathbb{C}^2)$. -/
theorem normalizedTraceFinTwo_mem_stateSpace : normalizedTraceFinTwo ∈ TauCeti.stateSpace M₂ := by
  rw [TauCeti.mem_stateSpace_iff_map_one]; refine ⟨fun T hT ↦ ?_, ?_⟩
  · have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
    have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by rw [Complex.nonneg_iff]; norm_num
    rw [normalizedTraceFinTwo_def]
    exact mul_nonneg hhalf (add_nonneg (hpos.inner_nonneg_right _) (hpos.inner_nonneg_right _))
  · rw [normalizedTraceFinTwo_def]; simp only [one_apply_eq_self, (e₂).inner_eq_ite]; norm_num

/-- The normalized trace $\tau$ on $\mathcal{B}(\mathbb{C}^2)$ is faithful. -/
theorem normalizedTraceFinTwo_faithful (T : M₂)
    (hT : normalizedTraceFinTwo (star T * T) = 0) : T = 0 := by
  rw [normalizedTraceFinTwo_def] at hT
  have hinner (i : Fin 2) : ⟪e₂ i, (star T * T) (e₂ i)⟫_ℂ = ((‖T (e₂ i)‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪e₂ i, (T† ∘L T) (e₂ i)⟫_ℂ = _
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [hinner 0, hinner 1, mul_eq_zero] at hT
  have hre : ‖T (e₂ 0)‖ ^ 2 + ‖T (e₂ 1)‖ ^ 2 = 0 := by
    exact_mod_cast congrArg Complex.re (hT.resolve_left (by norm_num : (1 / 2 : ℂ) ≠ 0))
  have hs0 := sq_nonneg ‖T (e₂ 0)‖; have hs1 := sq_nonneg ‖T (e₂ 1)‖
  have h0 : T (e₂ 0) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have h1 : T (e₂ 1) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  apply ContinuousLinearMap.coe_injective; apply (e₂).toBasis.ext; intro i
  fin_cases i; exacts [h0, h1]

/-- $\mathcal{B}(\mathbb{C}^2)$ is genuinely non-abelian. -/
theorem not_isMulCommutative_finTwoCLM : ¬ IsMulCommutative M₂ := by
  intro hcomm
  have h := hcomm.is_comm.comm
    (InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0)) (InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 1))
  rw [rankOne_basis_mul, rankOne_basis_mul] at h
  simp only [↓reduceIte, show ((1 : Fin 2) = 0) ↔ False by decide] at h
  exact rankOne_basis_ne_zero 0 1 h

/-- The diagonal sign unitary $\mathrm{diag}(1, -1)$ on $\mathbb{C}^2$. -/
noncomputable def diagSignFinTwo : M₂ :=
  InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) - InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1)

theorem diagSignFinTwo_def : diagSignFinTwo =
    InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) - InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1) := rfl

private lemma isSelfAdjoint_diagSignFinTwo : IsSelfAdjoint diagSignFinTwo := by
  change (diagSignFinTwo)† = diagSignFinTwo; simp [diagSignFinTwo_def]

private lemma diagSignFinTwo_sq : diagSignFinTwo * diagSignFinTwo = 1 := by
  rw [diagSignFinTwo_def, sub_mul, mul_sub, mul_sub,
    rankOne_basis_mul, rankOne_basis_mul, rankOne_basis_mul, rankOne_basis_mul]
  simp only [↓reduceIte, show ((0 : Fin 2) = 1) ↔ False by decide,
    show ((1 : Fin 2) = 0) ↔ False by decide, sub_zero, zero_sub, sub_neg_eq_add]
  exact rankOne_basis_zero_add_one

/-- Unitary conjugation channel $T \mapsto U T U^*$ by $U = \mathrm{diag}(1, -1)$ on
$\mathcal{B}(\mathbb{C}^2)$. -/
noncomputable def diagSignChannel : M₂ →ₗ[ℂ] M₂ where
  toFun T := diagSignFinTwo * T * diagSignFinTwo
  map_add' S T := by noncomm_ring
  map_smul' c T := by simp

theorem diagSignChannel_def (T : M₂) :
    diagSignChannel T = diagSignFinTwo * T * diagSignFinTwo := rfl

@[simp, grind =] theorem diagSignChannel_apply (T : M₂) :
    diagSignChannel T = diagSignFinTwo * T * diagSignFinTwo := rfl

/-- Conjugation by `diagSignFinTwo` is a unital Schwarz map on $\mathcal{B}(\mathbb{C}^2)$. -/
theorem isSchwarzMap_diagSignChannel : diagSignChannel.IsSchwarzMap := by
  refine ⟨by simp [diagSignChannel_apply, diagSignFinTwo_sq], fun T hT ↦ ?_, fun T ↦ ?_⟩
  · have hconj := star_left_conjugate_nonneg hT diagSignFinTwo
    rwa [isSelfAdjoint_diagSignFinTwo.star_eq] at hconj
  · simp only [diagSignChannel_apply, star_mul, isSelfAdjoint_diagSignFinTwo.star_eq, mul_assoc]
    rw [← mul_assoc diagSignFinTwo diagSignFinTwo, diagSignFinTwo_sq, one_mul]

/-- Conjugation by `diagSignFinTwo` preserves `normalizedTraceFinTwo`. -/
theorem normalizedTraceFinTwo_diagSignChannel (T : M₂) :
    normalizedTraceFinTwo (diagSignChannel T) = normalizedTraceFinTwo T := by
  have hU0 : diagSignFinTwo (e₂ 0) = e₂ 0 := by
    rw [diagSignFinTwo_def, sub_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, (e₂).inner_eq_ite, (e₂).inner_eq_ite]; simp
  have hU1 : diagSignFinTwo (e₂ 1) = -e₂ 1 := by
    rw [diagSignFinTwo_def, sub_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, (e₂).inner_eq_ite, (e₂).inner_eq_ite]; simp
  have hterm (v : H₂) (hv : diagSignFinTwo v = v ∨ diagSignFinTwo v = -v) :
      ⟪v, (diagSignFinTwo * T * diagSignFinTwo) v⟫_ℂ = ⟪v, T v⟫_ℂ := by
    change ⟪v, (diagSignFinTwo ∘L T ∘L diagSignFinTwo) v⟫_ℂ = _
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left,
      show diagSignFinTwo† = diagSignFinTwo from isSelfAdjoint_diagSignFinTwo.adjoint_eq]
    rcases hv with h | h <;> simp [h]
  rw [normalizedTraceFinTwo_def, diagSignChannel_apply,
    hterm (e₂ 0) (Or.inl hU0), hterm (e₂ 1) (Or.inr hU1), normalizedTraceFinTwo_def]

/-- The spectrum of `diagSignChannel` is `{1, -1}`. -/
theorem spectrum_diagSignChannel : spectrum ℂ diagSignChannel = {1, -1} := by
  have hsq : diagSignChannel ^ 2 = LinearMap.id := by
    ext T : 1; rw [pow_two, mul_apply_eq_comp, diagSignChannel_apply, diagSignChannel_apply]
    calc diagSignFinTwo * (diagSignFinTwo * T * diagSignFinTwo) * diagSignFinTwo
        = (diagSignFinTwo * diagSignFinTwo) * T * (diagSignFinTwo * diagSignFinTwo) := by
          noncomm_ring
      _ = T := by rw [diagSignFinTwo_sq, one_mul, mul_one]
  have h1 : (1 : ℂ) ∈ spectrum ℂ diagSignChannel :=
    LinearMap.IsSchwarzMap.mem_spectrum_of_apply_eq_smul
      (by simp [isSchwarzMap_diagSignChannel.map_one]) one_ne_zero
  have hm1 : (-1 : ℂ) ∈ spectrum ℂ diagSignChannel := by
    refine LinearMap.IsSchwarzMap.mem_spectrum_of_apply_eq_smul ?_ (rankOne_basis_ne_zero 0 1)
    have hL : diagSignFinTwo * InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 1) =
        InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 1) := by
      rw [diagSignFinTwo_def, sub_mul, rankOne_basis_mul, rankOne_basis_mul]
      simp only [↓reduceIte, show ((1 : Fin 2) = 0) ↔ False by decide, sub_zero]
    have hR : InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 1) * diagSignFinTwo =
        -InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 1) := by
      rw [diagSignFinTwo_def, mul_sub, rankOne_basis_mul, rankOne_basis_mul]
      simp only [↓reduceIte, show ((1 : Fin 2) = 0) ↔ False by decide, zero_sub]
    rw [diagSignChannel_apply, hL, hR, neg_one_smul]
  ext μ; refine ⟨fun hμ ↦ ?_, by rintro (rfl | rfl); exacts [h1, hm1]⟩
  obtain ⟨T, hT⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
  have hpow2 : (diagSignChannel ^ 2) T = (μ ^ 2) • T := by
    rw [pow_two, mul_apply_eq_comp, hT.apply_eq_smul, map_smul, hT.apply_eq_smul, smul_smul,
      pow_two]
  rw [hsq, LinearMap.id_apply] at hpow2
  have hmu_sq : μ ^ 2 = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (show (μ ^ 2 - 1) • T = 0 by
    rw [sub_smul, one_smul, ← hpow2, sub_self])).resolve_right
    (Module.End.hasEigenvector_iff.mp hT).2)
  rcases sq_eq_one_iff.mp hmu_sq with rfl | rfl <;> simp

/-- The peripheral spectrum of `diagSignChannel` is `{1, -1}`. -/
theorem peripheralSpectrum_diagSignChannel :
    spectrum ℂ diagSignChannel ∩ Metric.sphere (0 : ℂ) 1 = {1, -1} := by
  rw [spectrum_diagSignChannel]; ext μ
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Metric.mem_sphere,
    dist_zero_right]; exact ⟨fun ⟨h, _⟩ ↦ h, by rintro (rfl | rfl) <;> simp⟩

/-- The Cesàro orthogonal projection of `diagSignChannel` is the diagonal conditional expectation
$T \mapsto \frac{1}{2}(T + U T U) = p_0 T p_0 + p_1 T p_1$. -/
theorem cesaroProjection_diagSignChannel (T : M₂) :
    isSchwarzMap_diagSignChannel.cesaroProjection normalizedTraceFinTwo_mem_stateSpace
        normalizedTraceFinTwo_faithful T =
      (1 / 2 : ℂ) • (T + diagSignFinTwo * T * diagSignFinTwo) ∧
      (1 / 2 : ℂ) • (T + diagSignFinTwo * T * diagSignFinTwo) =
        InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) * T * InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) +
          InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1) * T *
            InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1) := by
  let P := isSchwarzMap_diagSignChannel.cesaroProjection normalizedTraceFinTwo_mem_stateSpace
    normalizedTraceFinTwo_faithful
  let Q : M₂ := (1 / 2 : ℂ) • (T + diagSignFinTwo * T * diagSignFinTwo)
  have hQ_fix : diagSignChannel Q = Q := by
    have hUU : diagSignFinTwo * (diagSignFinTwo * T * diagSignFinTwo) * diagSignFinTwo = T := by
      calc diagSignFinTwo * (diagSignFinTwo * T * diagSignFinTwo) * diagSignFinTwo
          = (diagSignFinTwo * diagSignFinTwo) * T * (diagSignFinTwo * diagSignFinTwo) := by
            noncomm_ring
        _ = T := by rw [diagSignFinTwo_sq, one_mul, mul_one]
    simp only [Q, map_smul, map_add, diagSignChannel_apply, hUU, add_comm]
  have hQ_P : P Q = Q := (isSchwarzMap_diagSignChannel.cesaroProjection_eq_self_iff
    normalizedTraceFinTwo_mem_stateSpace normalizedTraceFinTwo_faithful).mpr hQ_fix
  have hdiff_P : P (T - Q) = 0 := by
    rw [show T - Q = (1 / 2 : ℂ) • (T - diagSignChannel T) by
      simp only [Q, diagSignChannel_apply]; module]
    rw [map_smul, map_sub, isSchwarzMap_diagSignChannel.cesaroProjection_apply_map
      normalizedTraceFinTwo_mem_stateSpace normalizedTraceFinTwo_faithful
      normalizedTraceFinTwo_diagSignChannel, sub_self, smul_zero]
  have hPQ : P T = Q := by
    calc P T = P ((T - Q) + Q) := by rw [sub_add_cancel]
      _ = P (T - Q) + P Q := map_add _ _ _
      _ = Q := by rw [hdiff_P, hQ_P, zero_add]
  refine ⟨hPQ, ?_⟩
  let p₀ := InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0)
  let p₁ := InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1)
  have hT_exp : T = (p₀ + p₁) * T * (p₀ + p₁) := by
    rw [rankOne_basis_zero_add_one, one_mul, mul_one]
  change (1 / 2 : ℂ) • (T + (p₀ - p₁) * T * (p₀ - p₁)) = p₀ * T * p₀ + p₁ * T * p₁
  conv_lhs => arg 2; arg 1; rw [hT_exp]
  have hsum : (p₀ + p₁) * T * (p₀ + p₁) + (p₀ - p₁) * T * (p₀ - p₁) =
      (2 : ℂ) • (p₀ * T * p₀ + p₁ * T * p₁) := by rw [two_smul]; noncomm_ring
  rw [hsum, smul_smul]; norm_num

/-- `diagSignChannel` is not ergodic (its peripheral spectrum contains `-1`). -/
theorem not_ergodic_diagSignChannel :
    ¬ ∀ T : M₂, Tendsto (fun k : ℕ ↦ (diagSignChannel ^ k) T) atTop
      (𝓝 (normalizedTraceFinTwo T • 1)) := by
  intro h
  have htr : ∀ T, normalizedTraceFinTwo (diagSignChannel T) = normalizedTraceFinTwo T :=
    normalizedTraceFinTwo_diagSignChannel
  have hP := isSchwarzMap_diagSignChannel.forall_tendsto_pow_iff_peripheral_spectrum_eq_one
    normalizedTraceFinTwo_mem_stateSpace normalizedTraceFinTwo_faithful htr
  have hmem : (-1 : ℂ) ∈ spectrum ℂ diagSignChannel ∩ Metric.sphere (0 : ℂ) 1 := by
    rw [peripheralSpectrum_diagSignChannel]; simp
  rw [(hP.mp h).1, Set.mem_singleton_iff] at hmem; norm_num at hmem

/-- Strict depolarizing channel $T \mapsto \frac{1}{2} T + \frac{1}{2} \tau(T) 1$ on
$\mathcal{B}(\mathbb{C}^2)$. -/
noncomputable def strictDepolarizingChannel : M₂ →ₗ[ℂ] M₂ :=
  ((1 / 2 : ℝ) : ℂ) • LinearMap.id + ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) •
    LinearMap.smulRight (WeakDual.toStrongDual normalizedTraceFinTwo : M₂ →ₗ[ℂ] ℂ) 1

theorem strictDepolarizingChannel_def (T : M₂) : strictDepolarizingChannel T =
    (1 / 2 : ℂ) • T + (1 / 2 : ℂ) • (normalizedTraceFinTwo T • 1) := by
  simp [strictDepolarizingChannel]; norm_num

@[simp, grind =] theorem strictDepolarizingChannel_apply (T : M₂) : strictDepolarizingChannel T =
    (1 / 2 : ℂ) • T + (1 / 2 : ℂ) • (normalizedTraceFinTwo T • 1) :=
  strictDepolarizingChannel_def T

/-- `strictDepolarizingChannel` is a unital Schwarz map on $\mathcal{B}(\mathbb{C}^2)$. -/
theorem isSchwarzMap_strictDepolarizingChannel : strictDepolarizingChannel.IsSchwarzMap :=
  LinearMap.IsSchwarzMap.convexCombo LinearMap.IsSchwarzMap.id
    (LinearMap.IsSchwarzMap.stateMulOne normalizedTraceFinTwo_mem_stateSpace)
    (by norm_num) (by norm_num)

/-- `strictDepolarizingChannel` preserves `normalizedTraceFinTwo`. -/
theorem normalizedTraceFinTwo_strictDepolarizingChannel (T : M₂) :
    normalizedTraceFinTwo (strictDepolarizingChannel T) = normalizedTraceFinTwo T := by
  rw [strictDepolarizingChannel_apply, map_add, map_smul, map_smul, map_smul,
    TauCeti.map_one_of_mem_stateSpace normalizedTraceFinTwo_mem_stateSpace]; ring

/-- The spectrum of `strictDepolarizingChannel` is `{1, 1 / 2}`. -/
theorem spectrum_strictDepolarizingChannel :
    spectrum ℂ strictDepolarizingChannel = {1, (1 / 2 : ℂ)} := by
  have h1 : (1 : ℂ) ∈ spectrum ℂ strictDepolarizingChannel :=
    LinearMap.IsSchwarzMap.mem_spectrum_of_apply_eq_smul
      (by simp [isSchwarzMap_strictDepolarizingChannel.map_one]) one_ne_zero
  have hhalf : (1 / 2 : ℂ) ∈ spectrum ℂ strictDepolarizingChannel := by
    refine LinearMap.IsSchwarzMap.mem_spectrum_of_apply_eq_smul ?_ (rankOne_basis_ne_zero 0 1)
    have h10 : ⟪e₂ 1, e₂ 0⟫_ℂ = 0 := (e₂).orthonormal.2 (by decide)
    have htr : normalizedTraceFinTwo (InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 1)) = 0 := by
      rw [normalizedTraceFinTwo_def, InnerProductSpace.rankOne_apply,
        InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right, h10, mul_zero,
        zero_mul, add_zero, mul_zero]
    rw [strictDepolarizingChannel_apply, htr, zero_smul, smul_zero, add_zero]
  ext μ; refine ⟨fun hμ ↦ ?_, by rintro (rfl | rfl); exacts [h1, hhalf]⟩
  obtain ⟨T, hT⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
  have hTeq : (1 / 2 : ℂ) • T + (1 / 2 : ℂ) • (normalizedTraceFinTwo T • (1 : M₂)) = μ • T := by
    simpa [strictDepolarizingChannel_apply] using hT.apply_eq_smul
  by_cases hmu1 : μ = 1
  · simp [hmu1]
  · have htrT : normalizedTraceFinTwo T = 0 := by
      have hinvT : normalizedTraceFinTwo T = μ * normalizedTraceFinTwo T := by
        calc normalizedTraceFinTwo T = normalizedTraceFinTwo (strictDepolarizingChannel T) :=
              (normalizedTraceFinTwo_strictDepolarizingChannel T).symm
          _ = normalizedTraceFinTwo (μ • T) := by rw [hT.apply_eq_smul]
          _ = μ * normalizedTraceFinTwo T := map_smul _ _ _
      exact (mul_eq_zero.mp (by linear_combination hinvT)).resolve_left
        (sub_ne_zero.mpr (Ne.symm hmu1))
    rw [htrT, zero_smul, smul_zero, add_zero] at hTeq
    have hmu_half : μ = 1 / 2 := (sub_eq_zero.mp ((smul_eq_zero.mp (show (1 / 2 - μ) • T = 0 by
      rw [sub_smul, hTeq, sub_self])).resolve_right (Module.End.hasEigenvector_iff.mp hT).2)).symm
    simp [hmu_half]

/-- The peripheral spectrum of `strictDepolarizingChannel` is `{1}`. -/
theorem peripheralSpectrum_strictDepolarizingChannel :
    spectrum ℂ strictDepolarizingChannel ∩ Metric.sphere (0 : ℂ) 1 = {1} := by
  rw [spectrum_strictDepolarizingChannel]; ext μ
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Metric.mem_sphere,
    dist_zero_right]
  exact ⟨fun ⟨h, hn⟩ ↦ h.elim id fun h' ↦ False.elim (by rw [h'] at hn; norm_num at hn),
    fun h ↦ by simp [h]⟩

/-- The fixed-point space of `strictDepolarizingChannel` is $\mathbb{C} 1$. -/
theorem ker_strictDepolarizingChannel_sub_one :
    LinearMap.ker (strictDepolarizingChannel - LinearMap.id) = Submodule.span ℂ {(1 : M₂)} := by
  ext T; simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    strictDepolarizingChannel_apply, Submodule.mem_span_singleton]
  refine ⟨fun hT ↦ ⟨normalizedTraceFinTwo T, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hsum : (1 / 2 : ℂ) • T + (1 / 2 : ℂ) • (normalizedTraceFinTwo T • (1 : M₂)) =
        (1 / 2 : ℂ) • T + (1 / 2 : ℂ) • T := by rw [hT, ← add_smul]; norm_num
    exact smul_right_injective M₂ (by norm_num : (1 / 2 : ℂ) ≠ 0) (add_left_cancel hsum)
  · rw [← hc, map_smul, TauCeti.map_one_of_mem_stateSpace normalizedTraceFinTwo_mem_stateSpace,
      smul_eq_mul, mul_one, ← add_smul]; norm_num

/-- `strictDepolarizingChannel` is ergodic: its powers converge to `normalizedTraceFinTwo T • 1`. -/
theorem tendsto_pow_strictDepolarizingChannel (T : M₂) :
    Tendsto (fun k : ℕ ↦ (strictDepolarizingChannel ^ k) T) atTop
      (𝓝 (normalizedTraceFinTwo T • 1)) :=
  (isSchwarzMap_strictDepolarizingChannel.forall_tendsto_pow_iff_peripheral_spectrum_eq_one
    normalizedTraceFinTwo_mem_stateSpace normalizedTraceFinTwo_faithful
    normalizedTraceFinTwo_strictDepolarizingChannel).mpr
    ⟨peripheralSpectrum_strictDepolarizingChannel, ker_strictDepolarizingChannel_sub_one⟩ T

end FinTwoWitness
end CStarAlgebra
