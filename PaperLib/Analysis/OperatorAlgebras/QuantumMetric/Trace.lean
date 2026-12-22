module

public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.Analysis.CStarAlgebra.State.Space

/-!
# Faithful Traces, Density Spaces, and GNS Trace Realizations

This module develops positive tracial functionals on complex $C^*$-algebras
(`PaperLib.PositiveLinearMap.IsTracial`) alongside `PositiveLinearMap.IsFaithful` from
`PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction`, the density space
$D_\tau(A) = \{a \in A_+ : \tau(a) = 1\}$ (`PaperLib.CStarAlgebra.densitySpace`), the canonical
injective embedding $\Phi_\tau : D_\tau(A) \hookrightarrow S(A)$ into the weak-$*$ state space
(`PaperLib.CStarAlgebra.stateOfDensity`), right multiplication and modular conjugation on the GNS
Hilbert space of a possibly unnormalized trace (`PaperLib.PositiveLinearMap.IsTracial.gnsRightMul`,
`PaperLib.PositiveLinearMap.IsTracial.gnsConj`), and finite-dimensional norm equivalence and
compactness of $D_\tau(A)$ (`PaperLib.CStarAlgebra.isCompact_densitySpace`).

## Main definitions

* `PaperLib.PositiveLinearMap.IsTracial`: unnormalized tracial property `τ (a * b) = τ (b * a)`
  on positive linear functionals $A \to_p \mathbb{C}$.
* `PaperLib.PositiveLinearMap.IsTracial.rightMulMapPreGNS`,
  `PaperLib.PositiveLinearMap.IsTracial.gnsRightMul`,
  `PaperLib.PositiveLinearMap.starAddHomPreGNS`,
  `PaperLib.PositiveLinearMap.IsTracial.gnsConj`: bounded right multiplication and conjugate-linear
  isometric involution on `τ.GNS`.
* `PaperLib.CStarAlgebra.densitySpace`: the density space $D_\tau(A) = \{a \in A_+ : \tau(a) = 1\}$.
* `PaperLib.CStarAlgebra.stateFunctionalOfDensity`, `PaperLib.CStarAlgebra.stateOfDensity`: the
  weak-$*$-continuous functional $b \mapsto \tau(a b)$ and canonical state-space map
  $D_\tau(A) \to S(A)$.

## Main results

* `PaperLib.PositiveLinearMap.IsTracialState.isTracial`,
  `PaperLib.PositiveLinearMap.IsFaithful.eq_zero_of_map_eq_zero`,
  `PaperLib.PositiveLinearMap.isFaithful_iff_nonneg`,
  `PaperLib.PositiveLinearMap.IsFaithful.map_pos_of_nonneg_of_ne_zero`,
  `PaperLib.PositiveLinearMap.IsFaithful.map_one_pos`: tracial-state implication and positivity
  characterization of faithfulness on unital $C^*$-algebras.
* `PaperLib.PositiveLinearMap.IsTracial.norm_toPreGNS_mul_right_le`,
  `PaperLib.PositiveLinearMap.IsTracial.norm_gnsRightMul_le`,
  `PaperLib.PositiveLinearMap.IsTracial.gnsRightMul_mul`,
  `PaperLib.PositiveLinearMap.IsTracial.gnsRightMul_adjoint`,
  `PaperLib.PositiveLinearMap.IsTracial.inner_toGNS_gnsRightMul`,
  `PaperLib.PositiveLinearMap.IsTracial.norm_gnsConj`,
  `PaperLib.PositiveLinearMap.IsTracial.gnsConj_gnsConj`,
  `PaperLib.PositiveLinearMap.IsTracial.gnsConj_smul`,
  `PaperLib.PositiveLinearMap.IsTracial.gnsRightMul_one`,
  `PaperLib.PositiveLinearMap.IsTracial.isometry_gnsRightMul_of_mem_unitary`: operator-norm,
  anti-multiplicativity, adjoint, unitarity, involution, and conjugate-linearity identities on
  `τ.GNS`.
* `PaperLib.PositiveLinearMap.IsFaithful.exists_norm_le_traceNorm_of_finiteDimensional`:
  equivalence between the $C^*$-norm and the $L^2(\tau)$ trace norm in finite dimensions.
* `PaperLib.CStarAlgebra.densitySpace_nonempty`, `PaperLib.CStarAlgebra.isClosed_densitySpace`,
  `PaperLib.CStarAlgebra.isCompact_densitySpace`: nonemptiness, norm-closedness, and
  finite-dimensional compactness of $D_\tau(A)$.
* `PaperLib.CStarAlgebra.stateFunctionalOfDensity_mem_stateSpace`,
  `PaperLib.CStarAlgebra.stateOfDensity_injective`,
  `PaperLib.CStarAlgebra.continuous_stateOfDensity`: state-space membership, injectivity, and
  weak-$*$ continuity of $\Phi_\tau : D_\tau(A) \to S(A)$.

## References

* O. Bratteli, D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*,
  Springer, 1987, `doi:10.1007/978-3-662-02520-8`.
* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. I & II,
  AMS, 1997, `doi:10.1090/gsm/015`, `doi:10.1090/gsm/016` (1992 ed.,
  `doi:10.1007/978-1-4612-2968-1`).
* A. Uhlmann, *The "transition probability" in the state space of a \*-algebra*,
  Rep. Math. Phys. **9** (1976), no. 2, 273–279, `doi:10.1016/0034-4877(76)90060-4`.
* P. M. Alberti, *A note on the transition probability over $C^*$-algebras*,
  Lett. Math. Phys. **7** (1983), no. 1, 25–32, `doi:10.1007/bf00398708`.
* Konrad Aguilar, Karina Behera, Tron Omland, Nicole Wu, *On the Bures metric, C*-norm, and the
  quantum metric*, arXiv:2406.07219 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace NNReal Topology
open PositiveLinearMap CStarAlgebra Filter WeakDual

namespace PaperLib

namespace PositiveLinearMap

section Classes

/-- A positive linear functional `τ : A →ₚ[ℂ] ℂ` is **tracial** if `τ (a * b) = τ (b * a)` for
all `a, b : A`. Unlike `PositiveLinearMap.IsTracialState`, this does not require `τ 1 = 1`. -/
@[expose]
def IsTracial {A : Type*} [NonUnitalSemiring A] [PartialOrder A] [Module ℂ A]
    (τ : A →ₚ[ℂ] ℂ) : Prop :=
  ∀ a b : A, τ (a * b) = τ (b * a)

/-- Definitional unfolding of `PaperLib.PositiveLinearMap.IsTracial`. -/
lemma isTracial_def {A : Type*} [NonUnitalSemiring A] [PartialOrder A] [Module ℂ A]
    (τ : A →ₚ[ℂ] ℂ) :
    IsTracial τ = ∀ a b : A, τ (a * b) = τ (b * a) :=
  rfl

/-- Characterization of `PaperLib.PositiveLinearMap.IsTracial`. -/
@[grind =]
lemma isTracial_iff {A : Type*} [NonUnitalSemiring A] [PartialOrder A] [Module ℂ A]
    (τ : A →ₚ[ℂ] ℂ) :
    IsTracial τ ↔ ∀ a b : A, τ (a * b) = τ (b * a) :=
  Iff.rfl

/-- Any tracial state is tracial. -/
lemma IsTracialState.isTracial {A : Type*} [Semiring A] [PartialOrder A] [Module ℂ A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) : IsTracial τ :=
  fun a b ↦ hτ.map_mul_comm a b

lemma IsTracial.map_mul_comm {A : Type*} [NonUnitalSemiring A] [PartialOrder A] [Module ℂ A]
    {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (a b : A) : τ (a * b) = τ (b * a) :=
  hτ a b

lemma IsTracial.map_star_mul_self {A : Type*} [NonUnitalSemiring A] [Star A] [PartialOrder A]
    [Module ℂ A] {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (a : A) :
    τ (a * star a) = τ (star a * a) :=
  hτ a (star a)

/-- On a unital $C^*$-algebra, faithfulness of `τ` forces nonnegative kernel elements to vanish:
if `0 ≤ a` and `τ a = 0`, then `a = 0`. -/
theorem IsFaithful.eq_zero_of_map_eq_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) {a : A}
    (ha : 0 ≤ a) (h0 : τ a = 0) : a = 0 := by
  have hsa : IsSelfAdjoint (CFC.sqrt a) := (CFC.sqrt_nonneg a).isSelfAdjoint
  have hmul : star (CFC.sqrt a) * CFC.sqrt a = a := by
    rw [hsa.star_eq, CFC.sqrt_mul_sqrt_self a ha]
  have hsq : CFC.sqrt a = 0 := hfaith (CFC.sqrt a) (by rw [hmul, h0])
  rw [← hmul, hsq, mul_zero]

/-- On a unital $C^*$-algebra, `τ.IsFaithful` holds if and only if `τ a = 0` forces `a = 0` for
all nonnegative `a : A`. -/
theorem isFaithful_iff_nonneg {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) :
    τ.IsFaithful ↔ ∀ a : A, 0 ≤ a → τ a = 0 → a = 0 :=
  ⟨fun hf _ ha h0 ↦ IsFaithful.eq_zero_of_map_eq_zero hf ha h0,
    fun h x hx ↦ by
      have hxx : star x * x = 0 := h _ (star_mul_self_nonneg x) hx
      have hn : ‖x‖ ^ 2 = 0 := by rw [sq, ← CStarRing.norm_star_mul_self, hxx, norm_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)⟩

/-- A faithful positive linear functional takes strictly positive real values at nonzero
nonnegative elements. -/
theorem IsFaithful.map_pos_of_nonneg_of_ne_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) {a : A} (ha : 0 ≤ a)
    (hne : a ≠ 0) : 0 < (τ a).re := by
  have h0 : 0 ≤ τ a := τ.map_nonneg ha
  have hre : 0 ≤ (τ a).re := (Complex.le_def.mp h0).1
  have him : (τ a).im = 0 := (Complex.le_def.mp h0).2.symm
  refine lt_of_le_of_ne hre ?_
  intro hre0
  apply hne
  exact IsFaithful.eq_zero_of_map_eq_zero hfaith ha (Complex.ext hre0.symm him)

/-- On a nontrivial unital $C^*$-algebra, any faithful positive linear functional evaluates to a
strictly positive real number at `1`. -/
theorem IsFaithful.map_one_pos {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Nontrivial A] {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) : 0 < (τ 1).re :=
  IsFaithful.map_pos_of_nonneg_of_ne_zero hfaith zero_le_one one_ne_zero

end Classes

section GNSTrace

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- For a tracial positive linear functional `τ`, right multiplication in `τ.PreGNS` is bounded by
the $C^*$-norm of the right factor. -/
theorem IsTracial.norm_toPreGNS_mul_right_le {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (a b : A) :
    ‖τ.toPreGNS (a * b)‖ ≤ ‖b‖ * ‖τ.toPreGNS a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    ← RCLike.ofReal_le_ofReal (K := ℂ)]
  change ((‖τ.toPreGNS (a * b)‖ ^ 2 : ℝ) : ℂ) ≤ ((‖b‖ ^ 2 * ‖τ.toPreGNS a‖ ^ 2 : ℝ) : ℂ)
  have h1 : ((‖τ.toPreGNS (a * b)‖ ^ 2 : ℝ) : ℂ) = τ (star (a * b) * (a * b)) := by
    rw [Complex.ofReal_pow, preGNS_norm_sq, ofPreGNS_toPreGNS]
  have h2 : ((‖b‖ ^ 2 * ‖τ.toPreGNS a‖ ^ 2 : ℝ) : ℂ) =
      ((‖b‖ ^ 2 : ℝ) : ℂ) * τ (star a * a) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
      preGNS_norm_sq, ofPreGNS_toPreGNS]
  rw [h1, h2]
  have htr : τ (star (a * b) * (a * b)) = τ (a * (b * star b) * star a) := by
    rw [star_mul, mul_assoc, hτ.map_mul_comm (star b), ← mul_assoc,
      mul_assoc (star a * a) b (star b), hτ.map_mul_comm (star a * a),
      ← mul_assoc (b * star b) (star a) a, hτ.map_mul_comm _ a, ← mul_assoc]
  have hle : a * (b * star b) * star a ≤ ‖b‖ ^ 2 • (a * star a) := by
    have hnorm : ‖b * star b‖ = ‖b‖ ^ 2 := by rw [CStarRing.norm_self_mul_star, sq]
    simpa only [hnorm, ← smul_mul_assoc] using
      CStarAlgebra.star_right_conjugate_le_norm_smul a (b * star b) (by cfc_tac)
  calc
    τ (star (a * b) * (a * b)) = τ (a * (b * star b) * star a) := htr
    _ ≤ τ (‖b‖ ^ 2 • (a * star a)) := OrderHomClass.mono τ hle
    _ = ((‖b‖ ^ 2 : ℝ) : ℂ) * τ (a * star a) := by simp [← Complex.coe_smul]
    _ = ((‖b‖ ^ 2 : ℝ) : ℂ) * τ (star a * a) := by rw [hτ.map_star_mul_self]

/-- Continuous right-multiplication operator on `τ.PreGNS` associated to `b : A`. -/
noncomputable def IsTracial.rightMulMapPreGNS {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (b : A) :
    τ.PreGNS →L[ℂ] τ.PreGNS :=
  (τ.toPreGNS.toLinearMap ∘ₗ LinearMap.mulRight ℂ b ∘ₗ τ.ofPreGNS.toLinearMap).mkContinuous
    ‖b‖ fun x ↦ by
      simpa using hτ.norm_toPreGNS_mul_right_le (τ.ofPreGNS x) b

@[simp]
lemma IsTracial.rightMulMapPreGNS_apply {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (b : A)
    (x : τ.PreGNS) :
    hτ.rightMulMapPreGNS b x = τ.toPreGNS (τ.ofPreGNS x * b) := by
  rfl

/-- Bounded right-multiplication operator `hτ.gnsRightMul b : τ.GNS →L[ℂ] τ.GNS` for a tracial
positive linear functional `τ`. -/
noncomputable def IsTracial.gnsRightMul {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (b : A) :
    τ.GNS →L[ℂ] τ.GNS :=
  (hτ.rightMulMapPreGNS b).completion

/-- Definitional unfolding of `PaperLib.PositiveLinearMap.IsTracial.gnsRightMul`. -/
lemma IsTracial.gnsRightMul_def {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (b : A) :
    hτ.gnsRightMul b = (hτ.rightMulMapPreGNS b).completion := by
  rfl

@[simp]
lemma IsTracial.gnsRightMul_apply_coe {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (b a : A) :
    hτ.gnsRightMul b (τ.toPreGNS a : τ.GNS) = (τ.toPreGNS (a * b) : τ.GNS) := by
  simp [IsTracial.gnsRightMul_def]

lemma IsTracial.gnsRightMul_apply_toGNS {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (b a : A) :
    hτ.gnsRightMul b (τ.toGNS a) = τ.toGNS (a * b) := by
  simp [toGNS_apply]

/-- Operator-norm bound `‖hτ.gnsRightMul b‖ ≤ ‖b‖`. -/
theorem IsTracial.norm_gnsRightMul_le {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (b : A) :
    ‖hτ.gnsRightMul b‖ ≤ ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun v ↦ ?_
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    have hx : ‖hτ.rightMulMapPreGNS b x‖ ≤ ‖b‖ * ‖x‖ := by
      simpa using hτ.norm_toPreGNS_mul_right_le (τ.ofPreGNS x) b
    simpa [IsTracial.gnsRightMul_def, UniformSpace.Completion.norm_coe] using hx

/-- Right multiplication is anti-multiplicative:
`hτ.gnsRightMul (b * c) = hτ.gnsRightMul c ∘L hτ.gnsRightMul b`. -/
@[simp]
theorem IsTracial.gnsRightMul_mul {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (b c : A) :
    hτ.gnsRightMul (b * c) = hτ.gnsRightMul c ∘L hτ.gnsRightMul b := by
  ext v
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    have hx1 : (x : τ.GNS) = (τ.toPreGNS (τ.ofPreGNS x) : τ.GNS) := by simp
    simp only [ContinuousLinearMap.comp_apply, hx1, IsTracial.gnsRightMul_apply_coe, mul_assoc]

/-- The adjoint of `hτ.gnsRightMul b` is `hτ.gnsRightMul (star b)`. -/
@[simp]
theorem IsTracial.gnsRightMul_adjoint {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (b : A) :
    (hτ.gnsRightMul b).adjoint = hτ.gnsRightMul (star b) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (hτ.gnsRightMul (star b))
    (hτ.gnsRightMul b)).mpr fun x y ↦ ?_).symm
  induction x, y using UniformSpace.Completion.induction_on₂ with
  | hp => apply isClosed_eq <;> fun_prop
  | ih a c =>
    have ha : (a : τ.GNS) = τ.toGNS (τ.ofPreGNS a) := by simp [toGNS_apply]
    have hc : (c : τ.GNS) = τ.toGNS (τ.ofPreGNS c) := by simp [toGNS_apply]
    rw [ha, hc, IsTracial.gnsRightMul_apply_toGNS, IsTracial.gnsRightMul_apply_toGNS]
    simp only [toGNS_apply, UniformSpace.Completion.inner_coe, preGNS_inner_def,
      ofPreGNS_toPreGNS, star_mul, star_star, mul_assoc]
    rw [hτ.map_mul_comm b (star (τ.ofPreGNS a) * τ.ofPreGNS c)]
    simp [mul_assoc]

/-- Inner product with `hτ.gnsRightMul b` recovers the tracial pairing `τ (star a * c * b)`. -/
theorem IsTracial.inner_toGNS_gnsRightMul {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (a b c : A) :
    ⟪τ.toGNS a, hτ.gnsRightMul b (τ.toGNS c)⟫_ℂ = τ (star a * c * b) := by
  rw [IsTracial.gnsRightMul_apply_toGNS, toGNS_apply, toGNS_apply,
    UniformSpace.Completion.inner_coe, preGNS_inner_def, ofPreGNS_toPreGNS, ofPreGNS_toPreGNS,
    mul_assoc]

/-- Additive conjugation map on `τ.PreGNS` given by `a ↦ star a`. -/
noncomputable def starAddHomPreGNS (τ : A →ₚ[ℂ] ℂ) : τ.PreGNS →+ τ.PreGNS where
  toFun x := τ.toPreGNS (star (τ.ofPreGNS x))
  map_zero' := by simp
  map_add' x y := by simp

private lemma isometry_starAddHomPreGNS {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) :
    Isometry (starAddHomPreGNS τ) := by
  refine AddMonoidHomClass.isometry_of_norm (starAddHomPreGNS τ) fun x ↦ ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← RCLike.ofReal_inj (K := ℂ)]
  simp only [RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, preGNS_norm_sq]
  change τ (star (τ.ofPreGNS (τ.toPreGNS (star (τ.ofPreGNS x)))) *
      τ.ofPreGNS (τ.toPreGNS (star (τ.ofPreGNS x)))) =
    τ (star (τ.ofPreGNS x) * τ.ofPreGNS x)
  simp only [ofPreGNS_toPreGNS, star_star]
  exact hτ.map_star_mul_self (τ.ofPreGNS x)

/-- The conjugate-linear isometric involution `J : τ.GNS →L[ℝ] τ.GNS` extending `a ↦ star a` on a
tracial GNS space. -/
noncomputable def IsTracial.gnsConj {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) : τ.GNS →L[ℝ] τ.GNS where
  toFun := UniformSpace.Completion.map (starAddHomPreGNS τ)
  map_add' v w := by
    have huc : UniformContinuous (starAddHomPreGNS τ) :=
      (isometry_starAddHomPreGNS hτ).uniformContinuous
    have hcont : Continuous (UniformSpace.Completion.map (starAddHomPreGNS τ)) :=
      (isometry_starAddHomPreGNS hτ).completion_map.continuous
    induction v, w using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (hcont.comp continuous_add)
        ((hcont.comp continuous_fst).add (hcont.comp continuous_snd))
    | ih x y =>
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.map_coe huc,
        UniformSpace.Completion.map_coe huc, UniformSpace.Completion.map_coe huc,
        ← UniformSpace.Completion.coe_add, map_add]
  map_smul' r v := by
    have huc : UniformContinuous (starAddHomPreGNS τ) :=
      (isometry_starAddHomPreGNS hτ).uniformContinuous
    have hcont : Continuous (UniformSpace.Completion.map (starAddHomPreGNS τ)) :=
      (isometry_starAddHomPreGNS hτ).completion_map.continuous
    induction v using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (hcont.comp (continuous_const_smul r))
        ((continuous_const_smul r).comp hcont)
    | ih x =>
      have hsmul : (r • (x : τ.GNS)) = (((r : ℂ) • x : τ.PreGNS) : τ.GNS) := by
        rw [← Complex.coe_smul r (x : τ.GNS), UniformSpace.Completion.coe_smul]
      rw [RingHom.id_apply, hsmul, UniformSpace.Completion.map_coe huc,
        UniformSpace.Completion.map_coe huc]
      have hstar : starAddHomPreGNS τ ((r : ℂ) • x) = (r : ℂ) • starAddHomPreGNS τ x := by
        change τ.toPreGNS (star (τ.ofPreGNS ((r : ℂ) • x))) =
          (r : ℂ) • τ.toPreGNS (star (τ.ofPreGNS x))
        rw [map_smul, star_smul, Complex.star_def, Complex.conj_ofReal, map_smul]
      rw [hstar, UniformSpace.Completion.coe_smul, Complex.coe_smul]
  cont := by exact (isometry_starAddHomPreGNS hτ).completion_map.continuous

/-- Definitional unfolding of `PaperLib.PositiveLinearMap.IsTracial.gnsConj`. -/
lemma IsTracial.gnsConj_def {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (v : τ.GNS) :
    hτ.gnsConj v = UniformSpace.Completion.map (starAddHomPreGNS τ) v := by
  rfl

@[simp]
lemma IsTracial.gnsConj_apply_coe {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (a : A) :
    hτ.gnsConj (τ.toPreGNS a : τ.GNS) = (τ.toPreGNS (star a) : τ.GNS) := by
  have huc : UniformContinuous (starAddHomPreGNS τ) :=
    (isometry_starAddHomPreGNS hτ).uniformContinuous
  rw [IsTracial.gnsConj_def, UniformSpace.Completion.map_coe huc]
  simp [starAddHomPreGNS]

lemma IsTracial.gnsConj_apply_toGNS {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (a : A) :
    hτ.gnsConj (τ.toGNS a) = τ.toGNS (star a) := by
  simp [toGNS_apply]

/-- The GNS modular conjugation `hτ.gnsConj` is an isometry. -/
theorem IsTracial.norm_gnsConj {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (v : τ.GNS) :
    ‖hτ.gnsConj v‖ = ‖v‖ := by
  have h : Isometry hτ.gnsConj := (isometry_starAddHomPreGNS hτ).completion_map
  simpa using h.dist_eq v 0

/-- The GNS modular conjugation `hτ.gnsConj` is an involution. -/
@[simp]
theorem IsTracial.gnsConj_gnsConj {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (v : τ.GNS) :
    hτ.gnsConj (hτ.gnsConj v) = v := by
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (hτ.gnsConj.continuous.comp hτ.gnsConj.continuous) continuous_id
  | ih x =>
    have hx : (x : τ.GNS) = τ.toGNS (τ.ofPreGNS x) := by simp [toGNS_apply]
    rw [hx, IsTracial.gnsConj_apply_toGNS, IsTracial.gnsConj_apply_toGNS, star_star]

/-- The GNS modular conjugation `hτ.gnsConj` is `ℂ`-conjugate-linear. -/
theorem IsTracial.gnsConj_smul {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) (c : ℂ) (v : τ.GNS) :
    hτ.gnsConj (c • v) = star c • hτ.gnsConj v := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (hτ.gnsConj.continuous.comp (continuous_const_smul c))
      ((continuous_const_smul (star c)).comp hτ.gnsConj.continuous)
  | ih x =>
    have hx : (x : τ.GNS) = τ.toGNS (τ.ofPreGNS x) := by simp [toGNS_apply]
    rw [hx, ← map_smul, IsTracial.gnsConj_apply_toGNS, star_smul, map_smul,
      IsTracial.gnsConj_apply_toGNS]

end GNSTrace

section UnitalGNS

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- On a unital $C^*$-algebra, `hτ.gnsRightMul 1 = 1`. -/
@[simp]
theorem IsTracial.gnsRightMul_one {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ) :
    hτ.gnsRightMul 1 = 1 := by
  ext v
  induction v using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_id
  | ih x =>
    have hx : (x : τ.GNS) = τ.toGNS (τ.ofPreGNS x) := by simp [toGNS_apply]
    rw [hx, IsTracial.gnsRightMul_apply_toGNS, mul_one]
    rfl

/-- For a unitary element `u ∈ unitary A`, `hτ.gnsRightMul u` is an isometry on `τ.GNS`. -/
theorem IsTracial.isometry_gnsRightMul_of_mem_unitary {τ : A →ₚ[ℂ] ℂ} (hτ : IsTracial τ)
    {u : A} (hu : u ∈ unitary A) : Isometry (hτ.gnsRightMul u) := by
  refine AddMonoidHomClass.isometry_of_norm _ fun v ↦ ?_
  have humul : u * star u = 1 := (Unitary.mem_iff.mp hu).2
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← RCLike.ofReal_inj (K := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← ContinuousLinearMap.adjoint_inner_right,
    IsTracial.gnsRightMul_adjoint, ← ContinuousLinearMap.comp_apply,
    ← IsTracial.gnsRightMul_mul, humul,
    IsTracial.gnsRightMul_one]
  simp

end UnitalGNS

section FiniteDimensionalNormEquiv

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Type synonym of `A` equipped with the $L^2(\tau)$ Hilbert-space norm
`‖a‖_τ = √(τ (star a * a)).re` induced by a faithful positive linear functional `τ`. -/
private def WithTraceNorm (_τ : A →ₚ[ℂ] ℂ) : Type _ := A

private instance (τ : A →ₚ[ℂ] ℂ) : AddCommGroup (WithTraceNorm τ) :=
  inferInstanceAs (AddCommGroup A)

private instance (τ : A →ₚ[ℂ] ℂ) : Module ℂ (WithTraceNorm τ) :=
  inferInstanceAs (Module ℂ A)

/-- In a finite-dimensional unital $C^*$-algebra `A`, the $C^*$-norm is dominated by a positive
multiple of the $L^2(\tau)$ trace norm `a ↦ √(τ (star a * a)).re` for any faithful `τ`. -/
theorem IsFaithful.exists_norm_le_traceNorm_of_finiteDimensional
    [FiniteDimensional ℂ A] {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) :
    ∃ α : ℝ, 0 < α ∧ ∀ a : A, ‖a‖ ≤ α * √(τ (star a * a)).re := by
  let toA : WithTraceNorm τ ≃ₗ[ℂ] A := LinearEquiv.refl ℂ A
  let core : InnerProductSpace.Core ℂ (WithTraceNorm τ) :=
    { inner := fun a b ↦ τ (star (toA a) * toA b)
      conj_inner_symm := fun a b ↦ by
        simp only [← Complex.star_def, ← map_star τ, star_mul, star_star]
      re_inner_nonneg := fun a ↦
        (Complex.le_def.mp (τ.map_nonneg (star_mul_self_nonneg (toA a)))).1
      add_left := fun a b c ↦ by simp [map_add, add_mul]
      smul_left := fun a b r ↦ by simp [map_smul]
      definite := fun a ha ↦ toA.injective (by rw [map_zero]; exact hfaith (toA a) ha) }
  let : NormedAddCommGroup (WithTraceNorm τ) := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ (WithTraceNorm τ) := InnerProductSpace.ofCore core.toCore
  have : FiniteDimensional ℂ (WithTraceNorm τ) := inferInstanceAs (FiniteDimensional ℂ A)
  let e : WithTraceNorm τ ≃L[ℂ] A := toA.toContinuousLinearEquiv
  refine ⟨max ‖e.toContinuousLinearMap‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun a ↦ ?_⟩
  have hle : ‖a‖ ≤ ‖e.toContinuousLinearMap‖ * ‖toA.symm a‖ :=
    e.toContinuousLinearMap.le_opNorm (toA.symm a)
  have hnorm : ‖toA.symm a‖ = √(τ (star a * a)).re := by
    rw [InnerProductSpace.Core.norm_eq_sqrt_re_inner (c := core.toCore)]
    rfl
  calc ‖a‖ ≤ ‖e.toContinuousLinearMap‖ * √(τ (star a * a)).re := by rwa [← hnorm]
    _ ≤ max ‖e.toContinuousLinearMap‖ 1 * √(τ (star a * a)).re := by
      gcongr; exact le_max_left _ _

end FiniteDimensionalNormEquiv

end PositiveLinearMap

namespace CStarAlgebra

section DensitySpaceDef

variable (A : Type*) [CStarAlgebra A] [PartialOrder A]

/-- The **density space** of a unital $C^*$-algebra `A` with respect to a positive linear
functional `τ`:
`densitySpace A τ = {a : A | 0 ≤ a ∧ τ a = 1}`. -/
@[expose]
def densitySpace (τ : A →ₚ[ℂ] ℂ) : Set A :=
  {a : A | 0 ≤ a ∧ τ a = 1}

/-- Definitional unfolding of `PaperLib.CStarAlgebra.densitySpace`. -/
lemma densitySpace_def (τ : A →ₚ[ℂ] ℂ) :
    densitySpace A τ = {a : A | 0 ≤ a ∧ τ a = 1} :=
  rfl

variable {A}

/-- Membership characterization for `PaperLib.CStarAlgebra.densitySpace`. -/
@[simp, grind =]
lemma mem_densitySpace_iff {τ : A →ₚ[ℂ] ℂ} {a : A} :
    a ∈ densitySpace A τ ↔ 0 ≤ a ∧ τ a = 1 :=
  Iff.rfl

end DensitySpaceDef

section DensitySpaceProps

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- On a nontrivial unital $C^*$-algebra with a faithful positive linear functional `τ`, the
density space `densitySpace A τ` is nonempty (witnessed by `(τ 1).re⁻¹ • 1`). -/
theorem densitySpace_nonempty [Nontrivial A] {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) :
    (densitySpace A τ).Nonempty := by
  have h1pos : 0 < (τ 1).re := PositiveLinearMap.IsFaithful.map_one_pos hfaith
  have h1 : τ 1 = ((τ 1).re : ℂ) := by
    have him : (τ 1).im = 0 := (Complex.le_def.mp (τ.map_nonneg zero_le_one)).2.symm
    exact Complex.ext rfl him
  refine ⟨((τ 1).re)⁻¹ • (1 : A), smul_nonneg (inv_nonneg.mpr h1pos.le) zero_le_one, ?_⟩
  rw [← Complex.coe_smul, map_smul, smul_eq_mul, h1]
  norm_cast
  exact inv_mul_cancel₀ h1pos.ne'

/-- The density space `densitySpace A τ` is norm-closed in `A`. -/
theorem isClosed_densitySpace (τ : A →ₚ[ℂ] ℂ) : IsClosed (densitySpace A τ) := by
  have hcont : Continuous (τ : A → ℂ) :=
    (PositiveContinuousLinearMap.ofClass τ).toContinuousLinearMap.continuous
  exact isClosed_nonneg.inter (isClosed_eq hcont continuous_const)

/-- For a finite-dimensional unital $C^*$-algebra `A` and a faithful positive linear functional
`τ`, the density space `densitySpace A τ` is compact in the $C^*$-norm topology. -/
theorem isCompact_densitySpace [FiniteDimensional ℂ A] {τ : A →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) :
    IsCompact (densitySpace A τ) := by
  obtain ⟨α, _, hα⟩ :=
    PositiveLinearMap.IsFaithful.exists_norm_le_traceNorm_of_finiteDimensional hfaith
  have : ProperSpace A := FiniteDimensional.proper ℂ A
  refine (isCompact_closedBall (0 : A) (α ^ 2)).of_isClosed_subset
    (isClosed_densitySpace τ) fun a ha ↦ ?_
  rw [mem_densitySpace_iff] at ha
  have hsq : CFC.sqrt a * CFC.sqrt a = a := CFC.sqrt_mul_sqrt_self a ha.1
  have hsa : IsSelfAdjoint (CFC.sqrt a) := (CFC.sqrt_nonneg a).isSelfAdjoint
  have hnorm_a : ‖a‖ = ‖CFC.sqrt a‖ ^ 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self, hsa.star_eq, hsq]
  have hsqrt_le : ‖CFC.sqrt a‖ ≤ α := by
    have htr : τ (star (CFC.sqrt a) * CFC.sqrt a) = 1 := by
      rw [hsa.star_eq, hsq, ha.2]
    have hle := hα (CFC.sqrt a)
    rwa [htr, Complex.one_re, Real.sqrt_one, mul_one] at hle
  rw [Metric.mem_closedBall, dist_zero_right, hnorm_a]
  exact pow_le_pow_left₀ (norm_nonneg _) hsqrt_le 2

end DensitySpaceProps

section StateEmbedding

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The weak-$*$ continuous functional `b ↦ τ (a * b)` associated to `a : A`. -/
noncomputable def stateFunctionalOfDensity (τ : A →ₚ[ℂ] ℂ) (a : A) : WeakDual ℂ A :=
  StrongDual.toWeakDual
    (((PositiveContinuousLinearMap.ofClass τ) : A →L[ℂ] ℂ).comp
      (ContinuousLinearMap.mul ℂ A a))

/-- Definitional unfolding of `PaperLib.CStarAlgebra.stateFunctionalOfDensity`. -/
lemma stateFunctionalOfDensity_def (τ : A →ₚ[ℂ] ℂ) (a : A) :
    stateFunctionalOfDensity τ a =
      StrongDual.toWeakDual
        (((PositiveContinuousLinearMap.ofClass τ) : A →L[ℂ] ℂ).comp
          (ContinuousLinearMap.mul ℂ A a)) := by
  rfl

@[simp]
lemma stateFunctionalOfDensity_apply (τ : A →ₚ[ℂ] ℂ) (a b : A) :
    stateFunctionalOfDensity τ a b = τ (a * b) := by
  rfl

/-- If `τ` is tracial and `a ∈ densitySpace A τ`, then `stateFunctionalOfDensity τ a` belongs to
the state space `TauCeti.stateSpace A`. -/
theorem stateFunctionalOfDensity_mem_stateSpace {τ : A →ₚ[ℂ] ℂ}
    (hτ : PositiveLinearMap.IsTracial τ) {a : A} (ha : a ∈ densitySpace A τ) :
    stateFunctionalOfDensity τ a ∈ TauCeti.stateSpace A := by
  rw [mem_densitySpace_iff] at ha
  refine TauCeti.mem_stateSpace_iff_map_one.mpr ⟨fun b hb ↦ ?_, ?_⟩
  · have hsa : IsSelfAdjoint (CFC.sqrt a) := (CFC.sqrt_nonneg a).isSelfAdjoint
    have hmul : a * b = CFC.sqrt a * CFC.sqrt a * b := by rw [CFC.sqrt_mul_sqrt_self a ha.1]
    have htr : τ (a * b) = τ (CFC.sqrt a * b * CFC.sqrt a) := by
      rw [hmul, mul_assoc, hτ.map_mul_comm (CFC.sqrt a)]
    rw [stateFunctionalOfDensity_apply, htr]
    exact τ.map_nonneg (hsa.conjugate_nonneg hb)
  · simp [ha.2]

/-- The canonical embedding `Φ_τ : densitySpace A τ → TauCeti.stateSpace A` sending `a` to
`b ↦ τ (a * b)`. -/
noncomputable def stateOfDensity {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ)
    (a : densitySpace A τ) : TauCeti.stateSpace A :=
  ⟨stateFunctionalOfDensity τ a.val, stateFunctionalOfDensity_mem_stateSpace hτ a.property⟩

/-- Definitional unfolding of `PaperLib.CStarAlgebra.stateOfDensity`. -/
lemma stateOfDensity_def {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ)
    (a : densitySpace A τ) :
    stateOfDensity hτ a =
      ⟨stateFunctionalOfDensity τ a.val, stateFunctionalOfDensity_mem_stateSpace hτ a.property⟩ :=
          by
  rfl

@[simp]
lemma stateOfDensity_apply {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ)
    (a : densitySpace A τ) (b : A) :
    ((stateOfDensity hτ a : TauCeti.stateSpace A) : WeakDual ℂ A) b = τ (a.val * b) := by
  rfl

/-- For a faithful tracial positive linear functional `τ`, the state embedding `stateOfDensity hτ`
is injective. -/
theorem stateOfDensity_injective {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ)
    (hfaith : τ.IsFaithful) :
    Function.Injective (stateOfDensity hτ) := by
  intro a a' h
  have h1 : stateFunctionalOfDensity τ a.val (star (a.val - a'.val)) =
      stateFunctionalOfDensity τ a'.val (star (a.val - a'.val)) :=
    congrArg (fun φ : TauCeti.stateSpace A ↦ (φ.val : WeakDual ℂ A) (star (a.val - a'.val))) h
  simp only [stateFunctionalOfDensity_apply] at h1
  have hzero : τ ((a.val - a'.val) * star (a.val - a'.val)) = 0 := by
    rw [sub_mul, map_sub, h1, sub_self]
  have heq0 : (a.val - a'.val) * star (a.val - a'.val) = 0 :=
    PositiveLinearMap.IsFaithful.eq_zero_of_map_eq_zero hfaith
      (mul_star_self_nonneg (a.val - a'.val)) hzero
  have hnorm : ‖a.val - a'.val‖ ^ 2 = 0 := by
    rw [sq, ← CStarRing.norm_self_mul_star, heq0, norm_zero]
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))

/-- The state embedding `stateOfDensity hτ` is continuous from the $C^*$-norm subspace topology on
`densitySpace A τ` to the weak-$*$ topology on `TauCeti.stateSpace A`. -/
theorem continuous_stateOfDensity {τ : A →ₚ[ℂ] ℂ} (hτ : PositiveLinearMap.IsTracial τ) :
    Continuous (stateOfDensity hτ) := by
  refine Continuous.subtype_mk ?_ _
  refine WeakDual.continuous_of_continuous_eval fun b ↦ ?_
  have hcont : Continuous (τ : A → ℂ) :=
    (PositiveContinuousLinearMap.ofClass τ).toContinuousLinearMap.continuous
  exact hcont.comp (continuous_subtypeVal.mul continuous_const)

end StateEmbedding

section Witnesses

/-- Standard unnormalized faithful trace `τ(x₁, x₂) = x₁ + x₂` on `ℂ × ℂ`. -/
private noncomputable def prodSumTrace : (ℂ × ℂ) →ₚ[ℂ] ℂ where
  toFun x := x.1 + x.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c x := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
  monotone' x y h := by
    rw [Prod.le_def] at h
    exact add_le_add h.1 h.2

private lemma prodSumTrace_apply (x : ℂ × ℂ) : prodSumTrace x = x.1 + x.2 := by
  rfl

/-- `prodSumTrace` is tracial on `ℂ × ℂ`. -/
private theorem isTracial_prodSumTrace : PositiveLinearMap.IsTracial prodSumTrace := by
  intro a b
  simp [prodSumTrace_apply, mul_comm]

/-- `prodSumTrace` is faithful on `ℂ × ℂ`. -/
private theorem isFaithful_prodSumTrace : prodSumTrace.IsFaithful := by
  rw [PositiveLinearMap.isFaithful_iff_nonneg]
  intro a ha h0
  have h12 : (0 : ℂ) ≤ a.1 ∧ (0 : ℂ) ≤ a.2 := Prod.le_def.mp ha
  have hre1 : 0 ≤ a.1.re := (Complex.le_def.mp h12.1).1
  have him1 : a.1.im = 0 := (Complex.le_def.mp h12.1).2.symm
  have hre2 : 0 ≤ a.2.re := (Complex.le_def.mp h12.2).1
  have him2 : a.2.im = 0 := (Complex.le_def.mp h12.2).2.symm
  have hre : a.1.re + a.2.re = 0 := by
    simpa [prodSumTrace_apply] using congrArg Complex.re h0
  exact Prod.ext
    (Complex.ext (by simp only [Prod.fst_zero, Complex.zero_re]; linarith)
      (by simp only [Prod.fst_zero, Complex.zero_im, him1]))
    (Complex.ext (by simp only [Prod.snd_zero, Complex.zero_re]; linarith)
      (by simp only [Prod.snd_zero, Complex.zero_im, him2]))

/-- `prodSumTrace` is a faithful trace that is not a state (`prodSumTrace 1 = 2`). -/
example : prodSumTrace (1 : ℂ × ℂ) = 2 := by
  simp [prodSumTrace_apply]; norm_num

/-- `(1, 0)` belongs to `densitySpace (ℂ × ℂ) prodSumTrace`. -/
example :
    ((1 : ℂ), (0 : ℂ)) ∈ densitySpace (ℂ × ℂ) prodSumTrace := by
  rw [mem_densitySpace_iff, Prod.le_def]
  exact ⟨⟨zero_le_one, le_rfl⟩, by simp [prodSumTrace_apply]⟩

/-- Non-vacuity witness for `IsTracial` and `IsFaithful` on `ℂ × ℂ`. -/
example : PositiveLinearMap.IsTracial prodSumTrace ∧ prodSumTrace.IsFaithful :=
  ⟨isTracial_prodSumTrace, isFaithful_prodSumTrace⟩

/-- Negative witness: the zero functional on `ℂ × ℂ` is not faithful. -/
example : ¬ (0 : (ℂ × ℂ) →ₚ[ℂ] ℂ).IsFaithful := by
  intro h
  have h0 : ((1 : ℂ), (0 : ℂ)) = 0 :=
    PositiveLinearMap.IsFaithful.eq_zero_of_map_eq_zero h
      (Prod.le_def.mpr ⟨zero_le_one, le_rfl⟩) rfl
  exact one_ne_zero (congrArg Prod.fst h0)

end Witnesses

end CStarAlgebra

end PaperLib
