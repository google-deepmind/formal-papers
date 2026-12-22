module

public import PaperLib.Geometry.Complex.GeneralizedComplex.Manifold
public import PaperLib.Geometry.Manifold.CourantAlgebroid.Dorfman

import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Symplectic.Manifold.Flat

/-!
# Generalized Almost Contact and Generalized Contact Metric Structures

Pointwise and smooth manifold-level generalized almost contact geometry (`TM ⊕ T*M`),
neutral split-signature pairing, Courant and complexified Courant brackets, eigenbundles
`E^{(1,0)}` and `L⁺`, `L⁻`, generalized contact / strong / normal generalized contact
structures (Sekiya, Poon--Wade, Gomez--Talvacchia), generalized metrics, generalized almost
contact metric structures, and invariance under closed `B`-field gauge transformations.

## Main declarations

- `PaperLib.GeneralizedContact.LinearGeneralizedAlmostContact`: pointwise `(Φ, E₊, E₋)` on
  `V × Module.Dual ℝ V`, with `Φ(E_±) = 0`, `Φ³ + Φ = 0`, and complex eigenbundles
  `eigOneZero`, `eigZeroOne`, `lPlus`, `lMinus`.
- `PaperLib.GeneralizedContact.LinearGeneralizedMetric`,
  `PaperLib.GeneralizedContact.LinearGeneralizedAlmostContact.Compatible`: pointwise generalized
  metric `G` (`G* = G`, `G² = 1`, positive definite) and `-Φ G Φ = G - E₊ ⊗ E₊ - E₋ ⊗ E₋`.
- `PaperLib.GeneralizedContact.courantBracket`,
  `PaperLib.GeneralizedContact.ComplexGeneralizedSection`,
  `PaperLib.GeneralizedContact.complexCourantBracket`: untwisted Courant bracket and
  complexification.
- `PaperLib.GeneralizedContact.AlmostGeneralizedContactStructure`,
  `PaperLib.GeneralizedContact.GeneralizedAlmostContactMetric`: smooth structures on `M`,
  `IsGeneralizedContact`, `IsStrong`, `IsNormal`, and `B`-field transformations.

## References

* Janet Talvacchia, *CR structures, k-contact structures, and generalized Sasakian structures*,
  arXiv:2408.13835 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Manifold PaperLib TauCeti VectorField
open scoped ContDiff Manifold TensorProduct Topology

namespace PaperLib.GeneralizedContact

/-! ### Complexified Neutral Pairing -/

section ComplexPairing

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Complex-bilinear extension of `PaperLib.generalizedPairing` to `ℂ ⊗[ℝ] (V × Module.Dual ℝ V)`,
defined via `TauCeti.realPart` and `TauCeti.imaginaryPart`. -/
def complexPairing :
    (ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) →ₗ[ℂ]
      (ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun z w ↦
      ((generalizedPairing (realPart _ z) (realPart _ w) -
          generalizedPairing (imaginaryPart _ z) (imaginaryPart _ w)) : ℂ) +
        Complex.I *
          ((generalizedPairing (realPart _ z) (imaginaryPart _ w) +
            generalizedPairing (imaginaryPart _ z) (realPart _ w)) : ℂ))
    (fun z₁ z₂ w ↦ by
      simp only [map_add, LinearMap.add_apply, Complex.ofReal_add]
      ring)
    (fun c z w ↦ by
      simp only [realPart_smul, imaginaryPart_smul, map_sub, map_add, map_smul,
        smul_eq_mul]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring)
    (fun z w₁ w₂ ↦ by
      simp only [map_add, Complex.ofReal_add]
      ring)
    (fun c z w ↦ by
      simp only [realPart_smul, imaginaryPart_smul, map_sub, map_add, map_smul, smul_eq_mul]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring)

/-- Definitional formula for `PaperLib.GeneralizedContact.complexPairing`. -/
theorem complexPairing_def (z w : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :
    complexPairing z w =
      ((generalizedPairing (realPart _ z) (realPart _ w) -
          generalizedPairing (imaginaryPart _ z) (imaginaryPart _ w)) : ℂ) +
        Complex.I *
          ((generalizedPairing (realPart _ z) (imaginaryPart _ w) +
            generalizedPairing (imaginaryPart _ z) (realPart _ w)) : ℂ) := by rfl

/-- Evaluation of `complexPairing` on general pure tensors `c₁ ⊗ₜ u` and `c₂ ⊗ₜ v`. -/
@[simp, grind =]
theorem complexPairing_tmul (c₁ c₂ : ℂ) (u v : V × Module.Dual ℝ V) :
    complexPairing (c₁ ⊗ₜ[ℝ] u) (c₂ ⊗ₜ[ℝ] v) = (c₁ * c₂) * (generalizedPairing u v : ℂ) := by
  simp only [complexPairing_def, realPart_tmul, imaginaryPart_tmul, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

/-- Symmetry of `complexPairing`: `complexPairing z w = complexPairing w z`. -/
theorem complexPairing_symm (z w : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :
    complexPairing z w = complexPairing w z := by
  simp only [complexPairing_def, generalizedPairing_symm (realPart _ z) (realPart _ w),
    generalizedPairing_symm (imaginaryPart _ z) (imaginaryPart _ w),
    generalizedPairing_symm (realPart _ z) (imaginaryPart _ w),
    generalizedPairing_symm (imaginaryPart _ z) (realPart _ w), add_comm]

/-- Compatibility of `complexPairing` with base change of a real-linear map `T`. -/
theorem complexPairing_baseChange (T : (V × Module.Dual ℝ V) →ₗ[ℝ] (V × Module.Dual ℝ V))
    (z w : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :
    complexPairing (T.baseChange ℂ z) w =
      ((generalizedPairing (T (realPart _ z)) (realPart _ w) -
          generalizedPairing (T (imaginaryPart _ z)) (imaginaryPart _ w)) : ℂ) +
        Complex.I *
          ((generalizedPairing (T (realPart _ z)) (imaginaryPart _ w) +
            generalizedPairing (T (imaginaryPart _ z)) (realPart _ w)) : ℂ) := by
  simp only [complexPairing_def, realPart_baseChange, imaginaryPart_baseChange]

end ComplexPairing

/-! ### Pointwise Linear Generalized Almost Contact Structures -/

/-- A pointwise linear generalized almost contact structure `(Φ, E₊, E₋)` on a real module `V`,
acting on `V × Module.Dual ℝ V` with `Φ + Φ* = 0`, `⟨E_±, E_±⟩ = 0`, `2⟨E₊, E₋⟩ = 1`
(i.e. `generalizedPairing E₊ E₋ = 1`), and `Φ² = -id + E₊ ⊗ E₋ + E₋ ⊗ E₊`. -/
structure LinearGeneralizedAlmostContact (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The skew-adjoint real-linear endomorphism `Φ` of `V × Module.Dual ℝ V`. -/
  toLinearMap : (V × Module.Dual ℝ V) →ₗ[ℝ] (V × Module.Dual ℝ V)
  /-- The distinguished isotropic vector-covector section `E₊`. -/
  ePlus : V × Module.Dual ℝ V
  /-- The dual distinguished isotropic vector-covector section `E₋`. -/
  eMinus : V × Module.Dual ℝ V
  /-- Skew-adjointness `Φ + Φ* = 0` with respect to `generalizedPairing`. -/
  skew_pairing :
    ∀ u v, generalizedPairing (toLinearMap u) v + generalizedPairing u (toLinearMap v) = 0
  /-- Defining square relation `Φ² u = -u + ⟨E₋, u⟩ E₊ + ⟨E₊, u⟩ E₋`. -/
  sq_eq : ∀ u, toLinearMap (toLinearMap u) =
    -u + generalizedPairing eMinus u • ePlus + generalizedPairing ePlus u • eMinus
  /-- Isotropy of `E₊`: `generalizedPairing E₊ E₊ = 0`. -/
  pairing_ePlus_self : generalizedPairing ePlus ePlus = 0
  /-- Isotropy of `E₋`: `generalizedPairing E₋ E₋ = 0`. -/
  pairing_eMinus_self : generalizedPairing eMinus eMinus = 0
  /-- Dual normalization `generalizedPairing E₊ E₋ = 1` (equivalently `2⟨E₊, E₋⟩ = 1`). -/
  pairing_ePlus_eMinus : generalizedPairing ePlus eMinus = 1

namespace LinearGeneralizedAlmostContact

section Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coercion from a linear generalized almost contact structure to its underlying map `Φ`. -/
instance instCoeFun : CoeFun (LinearGeneralizedAlmostContact V)
    fun _ ↦ (V × Module.Dual ℝ V) → (V × Module.Dual ℝ V) :=
  ⟨fun 𝓟 ↦ 𝓟.toLinearMap⟩

/-- Extensionality for `LinearGeneralizedAlmostContact`: determined by `Φ`, `E₊`, `E₋`. -/
@[ext]
theorem ext {𝓟₁ 𝓟₂ : LinearGeneralizedAlmostContact V}
    (hΦ : ∀ u, 𝓟₁ u = 𝓟₂ u) (hP : 𝓟₁.ePlus = 𝓟₂.ePlus) (hM : 𝓟₁.eMinus = 𝓟₂.eMinus) :
    𝓟₁ = 𝓟₂ := by
  rcases 𝓟₁ with ⟨T₁, p₁, m₁, _, _, _, _, _⟩
  rcases 𝓟₂ with ⟨T₂, p₂, m₂, _, _, _, _, _⟩
  have hT : T₁ = T₂ := LinearMap.ext hΦ
  subst hT; subst hP; subst hM; rfl

/-- Additivity of `𝓟.toLinearMap`. -/
@[simp]
theorem apply_add (𝓟 : LinearGeneralizedAlmostContact V) (u v : V × Module.Dual ℝ V) :
    𝓟 (u + v) = 𝓟 u + 𝓟 v := 𝓟.toLinearMap.map_add u v

/-- Scalar homogeneity of `𝓟.toLinearMap`. -/
theorem apply_smul (𝓟 : LinearGeneralizedAlmostContact V) (c : ℝ) (u : V × Module.Dual ℝ V) :
    𝓟 (c • u) = c • 𝓟 u := 𝓟.toLinearMap.map_smul c u

/-- Zero preservation of `𝓟.toLinearMap`. -/
@[simp]
theorem apply_zero (𝓟 : LinearGeneralizedAlmostContact V) : 𝓟 0 = 0 :=
  𝓟.toLinearMap.map_zero

/-- Dual normalization with arguments swapped: `generalizedPairing E₋ E₊ = 1`. -/
@[grind =]
theorem pairing_eMinus_ePlus (𝓟 : LinearGeneralizedAlmostContact V) :
    generalizedPairing 𝓟.eMinus 𝓟.ePlus = 1 := by
  rw [generalizedPairing_symm, 𝓟.pairing_ePlus_eMinus]

/-- Every linear generalized almost contact endomorphism annihilates `E₊`: `Φ(E₊) = 0`. -/
@[simp, grind =]
theorem apply_ePlus (𝓟 : LinearGeneralizedAlmostContact V) : 𝓟 𝓟.ePlus = 0 := by
  have hsq : 𝓟 (𝓟 𝓟.ePlus) = 0 := by
    rw [𝓟.sq_eq, 𝓟.pairing_eMinus_ePlus, 𝓟.pairing_ePlus_self]
    simp
  have hskew : generalizedPairing 𝓟.ePlus (𝓟 𝓟.ePlus) = 0 := by
    have h := 𝓟.skew_pairing 𝓟.ePlus 𝓟.ePlus
    change generalizedPairing (𝓟 𝓟.ePlus) 𝓟.ePlus + generalizedPairing 𝓟.ePlus (𝓟 𝓟.ePlus) = 0
      at h
    rw [generalizedPairing_symm (𝓟 𝓟.ePlus) 𝓟.ePlus] at h
    linarith
  have hu : 𝓟 𝓟.ePlus = generalizedPairing 𝓟.eMinus (𝓟 𝓟.ePlus) • 𝓟.ePlus := by
    have h := 𝓟.sq_eq (𝓟 𝓟.ePlus)
    change 𝓟 (𝓟 (𝓟 𝓟.ePlus)) = _ at h
    rw [hsq, 𝓟.apply_zero, hskew, zero_smul, add_zero] at h
    exact neg_add_eq_zero.mp h.symm
  let c : ℝ := generalizedPairing 𝓟.eMinus (𝓟 𝓟.ePlus)
  have hu' : 𝓟 𝓟.ePlus = c • 𝓟.ePlus := hu
  have hcube : c ^ 2 • 𝓟.ePlus = 0 := by
    have h1 := congrArg 𝓟 hu'
    change 𝓟 (𝓟 𝓟.ePlus) = 𝓟 (c • 𝓟.ePlus) at h1
    rw [hsq, 𝓟.apply_smul] at h1
    nth_rw 1 [hu'] at h1
    rw [smul_smul, ← pow_two] at h1
    exact h1.symm
  have hc0 : c = 0 := by
    have hp := congrArg (generalizedPairing 𝓟.eMinus) hcube
    rw [map_smul, 𝓟.pairing_eMinus_ePlus, smul_eq_mul, mul_one, map_zero, sq_eq_zero_iff] at hp
    exact hp
  rw [hu', hc0, zero_smul]

/-- Every linear generalized almost contact endomorphism annihilates `E₋`: `Φ(E₋) = 0`. -/
@[simp, grind =]
theorem apply_eMinus (𝓟 : LinearGeneralizedAlmostContact V) : 𝓟 𝓟.eMinus = 0 := by
  have hsq : 𝓟 (𝓟 𝓟.eMinus) = 0 := by
    rw [𝓟.sq_eq, 𝓟.pairing_eMinus_self, 𝓟.pairing_ePlus_eMinus]
    simp
  have hskew : generalizedPairing 𝓟.eMinus (𝓟 𝓟.eMinus) = 0 := by
    have h := 𝓟.skew_pairing 𝓟.eMinus 𝓟.eMinus
    change generalizedPairing (𝓟 𝓟.eMinus) 𝓟.eMinus +
      generalizedPairing 𝓟.eMinus (𝓟 𝓟.eMinus) = 0 at h
    rw [generalizedPairing_symm (𝓟 𝓟.eMinus) 𝓟.eMinus] at h
    linarith
  have hu : 𝓟 𝓟.eMinus = generalizedPairing 𝓟.ePlus (𝓟 𝓟.eMinus) • 𝓟.eMinus := by
    have h := 𝓟.sq_eq (𝓟 𝓟.eMinus)
    change 𝓟 (𝓟 (𝓟 𝓟.eMinus)) = _ at h
    rw [hsq, 𝓟.apply_zero, hskew, zero_smul, add_zero] at h
    exact neg_add_eq_zero.mp h.symm
  let c : ℝ := generalizedPairing 𝓟.ePlus (𝓟 𝓟.eMinus)
  have hu' : 𝓟 𝓟.eMinus = c • 𝓟.eMinus := hu
  have hcube : c ^ 2 • 𝓟.eMinus = 0 := by
    have h1 := congrArg 𝓟 hu'
    change 𝓟 (𝓟 𝓟.eMinus) = 𝓟 (c • 𝓟.eMinus) at h1
    rw [hsq, 𝓟.apply_smul] at h1
    nth_rw 1 [hu'] at h1
    rw [smul_smul, ← pow_two] at h1
    exact h1.symm
  have hc0 : c = 0 := by
    have hp := congrArg (generalizedPairing 𝓟.ePlus) hcube
    rw [map_smul, 𝓟.pairing_ePlus_eMinus, smul_eq_mul, mul_one, map_zero, sq_eq_zero_iff] at hp
    exact hp
  rw [hu', hc0, zero_smul]

/-- The image of `Φ` is orthogonal to `E₊`: `⟨E₊, Φ u⟩ = 0`. -/
@[grind =]
theorem pairing_ePlus_apply (𝓟 : LinearGeneralizedAlmostContact V) (u : V × Module.Dual ℝ V) :
    generalizedPairing 𝓟.ePlus (𝓟 u) = 0 := by
  have h := 𝓟.skew_pairing 𝓟.ePlus u
  change generalizedPairing (𝓟 𝓟.ePlus) u + generalizedPairing 𝓟.ePlus (𝓟 u) = 0 at h
  rw [𝓟.apply_ePlus, map_zero, LinearMap.zero_apply, zero_add] at h
  exact h

/-- The image of `Φ` is orthogonal to `E₋`: `⟨E₋, Φ u⟩ = 0`. -/
@[grind =]
theorem pairing_eMinus_apply (𝓟 : LinearGeneralizedAlmostContact V) (u : V × Module.Dual ℝ V) :
    generalizedPairing 𝓟.eMinus (𝓟 u) = 0 := by
  have h := 𝓟.skew_pairing 𝓟.eMinus u
  change generalizedPairing (𝓟 𝓟.eMinus) u + generalizedPairing 𝓟.eMinus (𝓟 u) = 0 at h
  rw [𝓟.apply_eMinus, map_zero, LinearMap.zero_apply, zero_add] at h
  exact h

/-- Defining cubic identity `Φ³ + Φ = 0`. -/
theorem cube_add (𝓟 : LinearGeneralizedAlmostContact V) (u : V × Module.Dual ℝ V) :
    𝓟 (𝓟 (𝓟 u)) + 𝓟 u = 0 := by
  rw [𝓟.sq_eq (𝓟 u), 𝓟.pairing_eMinus_apply, 𝓟.pairing_ePlus_apply]
  simp

/-- The orthogonal complement `(E₊ ⊕ E₋)^⊥` under `generalizedPairing`. -/
def kerPair (𝓟 : LinearGeneralizedAlmostContact V) : Submodule ℝ (V × Module.Dual ℝ V) :=
  LinearMap.ker (generalizedPairing 𝓟.ePlus) ⊓ LinearMap.ker (generalizedPairing 𝓟.eMinus)

/-- Membership criterion in `(E₊ ⊕ E₋)^⊥`. -/
@[simp, grind =]
theorem mem_kerPair_iff (𝓟 : LinearGeneralizedAlmostContact V) (u : V × Module.Dual ℝ V) :
    u ∈ 𝓟.kerPair ↔ generalizedPairing 𝓟.ePlus u = 0 ∧ generalizedPairing 𝓟.eMinus u = 0 := by
  simp [kerPair]

/-- Orthogonal projection `u ↦ u - ⟨E₋, u⟩ E₊ - ⟨E₊, u⟩ E₋` onto `(E₊ ⊕ E₋)^⊥`. -/
def projKerPair (𝓟 : LinearGeneralizedAlmostContact V) :
    (V × Module.Dual ℝ V) →ₗ[ℝ] (V × Module.Dual ℝ V) where
  toFun u := u - generalizedPairing 𝓟.eMinus u • 𝓟.ePlus - generalizedPairing 𝓟.ePlus u • 𝓟.eMinus
  map_add' u v := by simp only [map_add, add_smul]; abel
  map_smul' c u := by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; module

/-- Pointwise evaluation formula for `projKerPair`. -/
@[simp, grind =]
theorem projKerPair_apply (𝓟 : LinearGeneralizedAlmostContact V) (u : V × Module.Dual ℝ V) :
    𝓟.projKerPair u =
      u - generalizedPairing 𝓟.eMinus u • 𝓟.ePlus - generalizedPairing 𝓟.ePlus u • 𝓟.eMinus := by
  rfl

/-- `projKerPair u` lies in `(E₊ ⊕ E₋)^⊥`. -/
theorem projKerPair_mem_kerPair (𝓟 : LinearGeneralizedAlmostContact V)
    (u : V × Module.Dual ℝ V) : 𝓟.projKerPair u ∈ 𝓟.kerPair := by
  rw [mem_kerPair_iff, projKerPair_apply]
  refine ⟨?_, ?_⟩ <;>
    · simp only [map_sub, map_smul, smul_eq_mul, 𝓟.pairing_ePlus_self, 𝓟.pairing_eMinus_self,
        𝓟.pairing_ePlus_eMinus, 𝓟.pairing_eMinus_ePlus]
      ring

/-- `Φ` annihilates `u - projKerPair u`, so `Φ(projKerPair u) = Φ u`. -/
@[grind =]
theorem apply_projKerPair (𝓟 : LinearGeneralizedAlmostContact V) (u : V × Module.Dual ℝ V) :
    𝓟 (𝓟.projKerPair u) = 𝓟 u := by
  simp [projKerPair_apply, 𝓟.toLinearMap.map_sub, 𝓟.toLinearMap.map_smul, 𝓟.apply_ePlus,
    𝓟.apply_eMinus]

/-- `Φ²` restricts to `-projKerPair`, and `-id` on `kerPair`. -/
theorem apply_apply_of_mem_kerPair (𝓟 : LinearGeneralizedAlmostContact V)
    {u : V × Module.Dual ℝ V} (hu : u ∈ 𝓟.kerPair) : 𝓟 (𝓟 u) = -u := by
  rw [mem_kerPair_iff] at hu
  rw [𝓟.sq_eq, hu.1, hu.2]
  simp

/-- The `+i`-eigenspace `E^{(1,0)}` of `Φ_ℂ` orthogonal to `E_±` inside
`ℂ ⊗[ℝ] (V × Module.Dual ℝ V)`. -/
def eigOneZero (𝓟 : LinearGeneralizedAlmostContact V) :
    Submodule ℂ (ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :=
  LinearMap.ker (𝓟.toLinearMap.baseChange ℂ - Complex.I • LinearMap.id) ⊓
    LinearMap.ker (complexPairing ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus)) ⊓
    LinearMap.ker (complexPairing ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus))

/-- The `-i`-eigenspace `E^{(0,1)}` of `Φ_ℂ` orthogonal to `E_±`. -/
@[expose] def eigZeroOne (𝓟 : LinearGeneralizedAlmostContact V) :
    Submodule ℂ (ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :=
  LinearMap.ker (𝓟.toLinearMap.baseChange ℂ + Complex.I • LinearMap.id) ⊓
    LinearMap.ker (complexPairing ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus)) ⊓
    LinearMap.ker (complexPairing ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus))

/-- Membership criterion for `eigOneZero`. -/
@[grind =]
theorem mem_eigOneZero_iff (𝓟 : LinearGeneralizedAlmostContact V)
    (z : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :
    z ∈ 𝓟.eigOneZero ↔
      𝓟.toLinearMap.baseChange ℂ z = Complex.I • z ∧
        complexPairing ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus) z = 0 ∧
        complexPairing ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus) z = 0 := by
  simp only [eigOneZero, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero, and_assoc]

/-- Explicit real-coordinate description of `E^{(1,0)}`:
`z ∈ E^{(1,0)}` iff `z = 1 ⊗ₜ u - i ⊗ₜ Φ u` for some `u ∈ (E₊ ⊕ E₋)^⊥`. -/
theorem mem_eigOneZero_iff_exists (𝓟 : LinearGeneralizedAlmostContact V)
    (z : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :
    z ∈ 𝓟.eigOneZero ↔ ∃ u ∈ 𝓟.kerPair, z = (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] (𝓟 u) := by
  rw [mem_eigOneZero_iff]
  constructor
  · rintro ⟨heig, hp, hm⟩
    obtain ⟨u, v, rfl⟩ := exists_one_tmul_add_I_tmul z
    have hre : 𝓟 u = -v := by
      have h' := congrArg (realPart (V × Module.Dual ℝ V)) heig
      simpa using h'
    have hpu : generalizedPairing 𝓟.ePlus u = 0 := by
      have hre_p := congrArg Complex.re hp
      simp only [map_add, complexPairing_tmul, _root_.one_mul, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
        zero_mul, add_zero] at hre_p
      exact hre_p
    have hmu : generalizedPairing 𝓟.eMinus u = 0 := by
      have hre_m := congrArg Complex.re hm
      simp only [map_add, complexPairing_tmul, _root_.one_mul, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
        zero_mul, add_zero] at hre_m
      exact hre_m
    refine ⟨u, (𝓟.mem_kerPair_iff u).mpr ⟨hpu, hmu⟩, ?_⟩
    have hv_eq : v = -𝓟 u := by
      have hneg := congrArg Neg.neg hre
      rw [neg_neg] at hneg
      exact hneg.symm
    rw [hv_eq, TensorProduct.tmul_neg, ← sub_eq_add_neg]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · have h2 : 𝓟.toLinearMap (𝓟.toLinearMap u) = -u := 𝓟.apply_apply_of_mem_kerPair hu
      simp only [map_sub, LinearMap.baseChange_tmul, smul_sub, TensorProduct.smul_tmul',
        smul_eq_mul, _root_.mul_one, Complex.I_mul_I, TensorProduct.neg_tmul,
        show 𝓟.toLinearMap u = 𝓟 u from rfl, h2, TensorProduct.tmul_neg, sub_neg_eq_add]
      exact add_comm _ _
    · simp only [map_sub, complexPairing_tmul, _root_.one_mul,
        (𝓟.mem_kerPair_iff u).mp hu |>.1, 𝓟.pairing_ePlus_apply, Complex.ofReal_zero,
        mul_zero, sub_self]
    · simp only [map_sub, complexPairing_tmul, _root_.one_mul,
        (𝓟.mem_kerPair_iff u).mp hu |>.2, 𝓟.pairing_eMinus_apply, Complex.ofReal_zero,
        mul_zero, sub_self]

/-- The maximal isotropic subbundle `L⁺ = ℂ E₊ ⊕ E^{(1,0)}`. -/
@[expose] def lPlus (𝓟 : LinearGeneralizedAlmostContact V) :
    Submodule ℂ (ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :=
  (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus)) ⊔ 𝓟.eigOneZero

/-- The maximal isotropic subbundle `L⁻ = ℂ E₋ ⊕ E^{(1,0)}`. -/
@[expose] def lMinus (𝓟 : LinearGeneralizedAlmostContact V) :
    Submodule ℂ (ℂ ⊗[ℝ] (V × Module.Dual ℝ V)) :=
  (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus)) ⊔ 𝓟.eigOneZero

/-- Isotropy of `E^{(1,0)}` under `complexPairing`. -/
theorem complexPairing_eigOneZero (𝓟 : LinearGeneralizedAlmostContact V)
    {z w : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)} (hz : z ∈ 𝓟.eigOneZero) (hw : w ∈ 𝓟.eigOneZero) :
    complexPairing z w = 0 := by
  rw [𝓟.mem_eigOneZero_iff_exists] at hz hw
  rcases hz with ⟨u, _, rfl⟩
  rcases hw with ⟨v, hv, rfl⟩
  have h1 : generalizedPairing u (𝓟 v) + generalizedPairing (𝓟 u) v = 0 := by
    rw [add_comm]
    exact 𝓟.skew_pairing u v
  have h2 : generalizedPairing (𝓟 u) (𝓟 v) = generalizedPairing u v := by
    have hs := 𝓟.skew_pairing u (𝓟 v)
    change generalizedPairing (𝓟 u) (𝓟 v) + generalizedPairing u (𝓟 (𝓟 v)) = 0 at hs
    rw [𝓟.apply_apply_of_mem_kerPair hv, map_neg, ← eq_neg_iff_add_eq_zero, neg_neg] at hs
    exact hs
  simp only [map_sub, LinearMap.sub_apply, complexPairing_tmul, _root_.one_mul, _root_.mul_one,
    Complex.I_mul_I, h2, neg_one_mul, sub_neg_eq_add]
  have h1c : ((generalizedPairing u (𝓟 v) : ℂ) + (generalizedPairing (𝓟 u) v : ℂ)) = 0 := by
    rw [← Complex.ofReal_add, h1, Complex.ofReal_zero]
  linear_combination -Complex.I * h1c

/-- `L⁺` is isotropic under `complexPairing`. -/
theorem complexPairing_lPlus (𝓟 : LinearGeneralizedAlmostContact V)
    {z w : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)} (hz : z ∈ 𝓟.lPlus) (hw : w ∈ 𝓟.lPlus) :
    complexPairing z w = 0 := by
  rw [lPlus, Submodule.mem_sup] at hz hw
  rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rw [Submodule.mem_span_singleton] at hz₁ hw₁
  rcases hz₁ with ⟨a, rfl⟩
  rcases hw₁ with ⟨b, rfl⟩
  have hzw2 : complexPairing z₂ w₂ = 0 := 𝓟.complexPairing_eigOneZero hz₂ hw₂
  have hz2p := (𝓟.mem_eigOneZero_iff z₂).mp hz₂
  have hw2p := (𝓟.mem_eigOneZero_iff w₂).mp hw₂
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    complexPairing_tmul, _root_.one_mul, 𝓟.pairing_ePlus_self, Complex.ofReal_zero, mul_zero,
    hw2p.2.1, add_zero, zero_add, hzw2]
  rw [complexPairing_symm z₂, hz2p.2.1, mul_zero]

/-- `L⁻` is isotropic under `complexPairing`. -/
theorem complexPairing_lMinus (𝓟 : LinearGeneralizedAlmostContact V)
    {z w : ℂ ⊗[ℝ] (V × Module.Dual ℝ V)} (hz : z ∈ 𝓟.lMinus) (hw : w ∈ 𝓟.lMinus) :
    complexPairing z w = 0 := by
  rw [lMinus, Submodule.mem_sup] at hz hw
  rcases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  rw [Submodule.mem_span_singleton] at hz₁ hw₁
  rcases hz₁ with ⟨a, rfl⟩
  rcases hw₁ with ⟨b, rfl⟩
  have hzw2 : complexPairing z₂ w₂ = 0 := 𝓟.complexPairing_eigOneZero hz₂ hw₂
  have hz2p := (𝓟.mem_eigOneZero_iff z₂).mp hz₂
  have hw2p := (𝓟.mem_eigOneZero_iff w₂).mp hw₂
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    complexPairing_tmul, _root_.one_mul, 𝓟.pairing_eMinus_self, Complex.ofReal_zero, mul_zero,
    hw2p.2.2, add_zero, zero_add, hzw2]
  rw [complexPairing_symm z₂, hz2p.2.2, mul_zero]

private theorem finrank_eigOneZero_add_one [FiniteDimensional ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) :
    Module.finrank ℂ 𝓟.eigOneZero + 1 = Module.finrank ℝ V := by
  have hker : Module.finrank ℝ 𝓟.kerPair + 2 = Module.finrank ℝ (V × Module.Dual ℝ V) := by
    let ev : (V × Module.Dual ℝ V) →ₗ[ℝ] ℝ × ℝ :=
      (generalizedPairing 𝓟.ePlus).prod (generalizedPairing 𝓟.eMinus)
    have hke : LinearMap.ker ev = 𝓟.kerPair := by
      ext u; simp [ev, kerPair]
    have hsurj : Function.Surjective ev := fun ⟨a, b⟩ ↦
      ⟨b • 𝓟.ePlus + a • 𝓟.eMinus, Prod.ext
        (by
          change generalizedPairing 𝓟.ePlus (b • 𝓟.ePlus + a • 𝓟.eMinus) = a
          rw [map_add, map_smul, map_smul, 𝓟.pairing_ePlus_self, 𝓟.pairing_ePlus_eMinus]
          ring)
        (by
          change generalizedPairing 𝓟.eMinus (b • 𝓟.ePlus + a • 𝓟.eMinus) = b
          rw [map_add, map_smul, map_smul, 𝓟.pairing_eMinus_ePlus, 𝓟.pairing_eMinus_self]
          ring)⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
      Module.finrank_self, hke] at hrank
    omega
  have hdim_ker : Module.finrank ℝ 𝓟.kerPair = 2 * Module.finrank ℂ 𝓟.eigOneZero := by
    let ψ : 𝓟.kerPair →ₗ[ℝ] 𝓟.eigOneZero :=
      { toFun u :=
          ⟨(1 : ℂ) ⊗ₜ[ℝ] u.val - Complex.I ⊗ₜ[ℝ] (𝓟 u.val),
            (𝓟.mem_eigOneZero_iff_exists _).mpr ⟨u.val, u.property, rfl⟩⟩
        map_add' u v := Subtype.ext <| by
          simp only [Submodule.coe_add, map_add, TensorProduct.tmul_add]
          abel
        map_smul' c u := Subtype.ext <| by
          change (1 : ℂ) ⊗ₜ[ℝ] (c • u.val) - Complex.I ⊗ₜ[ℝ] (𝓟 (c • u.val)) =
            c • ((1 : ℂ) ⊗ₜ[ℝ] u.val - Complex.I ⊗ₜ[ℝ] (𝓟 u.val))
          simp only [𝓟.apply_smul, TensorProduct.tmul_smul]
          module }
    have hψ_inj : Function.Injective ψ := fun u v h ↦ by
      have hv := congrArg Subtype.val h
      simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_add_neg, ← TensorProduct.tmul_neg,
        one_tmul_add_I_tmul_inj] at hv
      exact Subtype.ext hv.1
    have hψ_surj : Function.Surjective ψ := fun z ↦ by
      obtain ⟨u, hu, hzu⟩ := (𝓟.mem_eigOneZero_iff_exists z.val).mp z.property
      exact ⟨⟨u, hu⟩, Subtype.ext hzu.symm⟩
    let eR : 𝓟.kerPair ≃ₗ[ℝ] 𝓟.eigOneZero := LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
    have hrf := eR.finrank_eq
    have hc : Module.finrank ℝ 𝓟.eigOneZero = 2 * Module.finrank ℂ 𝓟.eigOneZero := by
      have := Module.finrank_mul_finrank ℝ ℂ 𝓟.eigOneZero
      rw [Complex.finrank_real_complex] at this
      linarith
    omega
  have hprod : Module.finrank ℝ (V × Module.Dual ℝ V) = 2 * Module.finrank ℝ V := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, two_mul]
  omega

/-- `L⁺` has complex dimension equal to `finrank ℝ V` (maximal isotropic in `ℂ ⊗[ℝ] (V × V*)`). -/
theorem finrank_lPlus [FiniteDimensional ℝ V] (𝓟 : LinearGeneralizedAlmostContact V) :
    Module.finrank ℂ 𝓟.lPlus = Module.finrank ℝ V := by
  have hp_ne : (1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus ≠ 0 := by
    intro h0
    have hp := congrArg (complexPairing ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus)) h0
    simp [𝓟.pairing_eMinus_ePlus] at hp
  have hdisj : Disjoint (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus)) 𝓟.eigOneZero := by
    rw [Submodule.disjoint_def]
    intro z hz₁ hz₂
    rcases Submodule.mem_span_singleton.mp hz₁ with ⟨c, rfl⟩
    have hcm := ((𝓟.mem_eigOneZero_iff _).mp hz₂).2.2
    simp [𝓟.pairing_eMinus_ePlus] at hcm
    simp [hcm]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus)) 𝓟.eigOneZero
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hp_ne] at hsup
  rw [lPlus, hsup]
  have := 𝓟.finrank_eigOneZero_add_one
  omega

/-- `L⁻` has complex dimension equal to `finrank ℝ V` (maximal isotropic in `ℂ ⊗[ℝ] (V × V*)`). -/
theorem finrank_lMinus [FiniteDimensional ℝ V] (𝓟 : LinearGeneralizedAlmostContact V) :
    Module.finrank ℂ 𝓟.lMinus = Module.finrank ℝ V := by
  have hm_ne : (1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus ≠ 0 := by
    intro h0
    have hp := congrArg (complexPairing ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus)) h0
    simp [𝓟.pairing_ePlus_eMinus] at hp
  have hdisj : Disjoint (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus)) 𝓟.eigOneZero := by
    rw [Submodule.disjoint_def]
    intro z hz₁ hz₂
    rcases Submodule.mem_span_singleton.mp hz₁ with ⟨c, rfl⟩
    have hcp := ((𝓟.mem_eigOneZero_iff _).mp hz₂).2.1
    simp [𝓟.pairing_ePlus_eMinus] at hcp
    simp [hcp]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus)) 𝓟.eigOneZero
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hm_ne] at hsup
  rw [lMinus, hsup]
  have := 𝓟.finrank_eigOneZero_add_one
  omega

/-- Pointwise `B`-field transform of a linear generalized almost contact structure. -/
def bFieldTransform (𝓟 : LinearGeneralizedAlmostContact V)
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) : LinearGeneralizedAlmostContact V where
  toLinearMap := (linearBFieldGauge B).comp (𝓟.toLinearMap.comp (linearBFieldGauge (-B)))
  ePlus := linearBFieldGauge B 𝓟.ePlus
  eMinus := linearBFieldGauge B 𝓟.eMinus
  skew_pairing u v := by
    have adj (x y) : generalizedPairing (linearBFieldGauge B x) y =
        generalizedPairing x (linearBFieldGauge (-B) y) := by
      have hy : linearBFieldGauge B (linearBFieldGauge (-B) y) = y := by simp
      conv_lhs => rw [← hy, generalizedPairing_linearBFieldGauge hB]
    have hv (x y) : generalizedPairing x (linearBFieldGauge B y) =
        generalizedPairing (linearBFieldGauge (-B) x) y := by
      rw [generalizedPairing_symm, adj, generalizedPairing_symm]
    simpa only [LinearMap.comp_apply, adj, hv] using
      𝓟.skew_pairing (linearBFieldGauge (-B) u) (linearBFieldGauge (-B) v)
  sq_eq u := by
    have h1 (w) : linearBFieldGauge (-B) (linearBFieldGauge B w) = w := by simp
    have h2 : linearBFieldGauge B (linearBFieldGauge (-B) u) = u := by simp
    have adj (x y) : generalizedPairing (linearBFieldGauge B x) y =
        generalizedPairing x (linearBFieldGauge (-B) y) := by
      have hy : linearBFieldGauge B (linearBFieldGauge (-B) y) = y := by simp
      conv_lhs => rw [← hy, generalizedPairing_linearBFieldGauge hB]
    simp only [LinearMap.comp_apply, h1]
    rw [𝓟.sq_eq, map_add, map_add, map_neg, map_smul, map_smul, h2, adj, adj]
  pairing_ePlus_self := by
    rw [generalizedPairing_linearBFieldGauge hB, 𝓟.pairing_ePlus_self]
  pairing_eMinus_self := by
    rw [generalizedPairing_linearBFieldGauge hB, 𝓟.pairing_eMinus_self]
  pairing_ePlus_eMinus := by
    rw [generalizedPairing_linearBFieldGauge hB, 𝓟.pairing_ePlus_eMinus]

private lemma linearBFieldGauge_comp_apply
    (B₁ B₂ : LinearMap.BilinForm ℝ V) (u : V × Module.Dual ℝ V) :
    linearBFieldGauge B₁ (linearBFieldGauge B₂ u) = linearBFieldGauge (B₁ + B₂) u :=
  LinearMap.congr_fun (linearBFieldGauge_comp B₁ B₂) u

@[simp]
theorem bFieldTransform_apply (𝓟 : LinearGeneralizedAlmostContact V)
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) (u : V × Module.Dual ℝ V) :
    𝓟.bFieldTransform B hB u = linearBFieldGauge B (𝓟 (linearBFieldGauge (-B) u)) := by rfl

@[simp]
theorem bFieldTransform_ePlus (𝓟 : LinearGeneralizedAlmostContact V)
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) :
    (𝓟.bFieldTransform B hB).ePlus = linearBFieldGauge B 𝓟.ePlus := by rfl

@[simp]
theorem bFieldTransform_eMinus (𝓟 : LinearGeneralizedAlmostContact V)
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) :
    (𝓟.bFieldTransform B hB).eMinus = linearBFieldGauge B 𝓟.eMinus := by rfl

end Pointwise

end LinearGeneralizedAlmostContact

/-! ### Pointwise Generalized Metrics and Compatibility -/

/-- A pointwise linear generalized metric `G` on `V × Module.Dual ℝ V`:
a symmetric involution (`G* = G`, `G² = 1`) positive definite for `generalizedPairing`. -/
structure LinearGeneralizedMetric (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The underlying real-linear endomorphism `G`. -/
  toLinearMap : (V × Module.Dual ℝ V) →ₗ[ℝ] (V × Module.Dual ℝ V)
  /-- Symmetry `⟨G u, v⟩ = ⟨u, G v⟩`. -/
  symm_pairing : ∀ u v, generalizedPairing (toLinearMap u) v = generalizedPairing u (toLinearMap v)
  /-- Involution identity `G(G u) = u`. -/
  sq_eq_id : ∀ u, toLinearMap (toLinearMap u) = u
  /-- Positive definiteness `0 < ⟨G u, u⟩` for nonzero `u`. -/
  pos_def : ∀ u ≠ 0, 0 < generalizedPairing (toLinearMap u) u

namespace LinearGeneralizedMetric

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Coercion from a linear generalized metric to its underlying linear map. -/
instance instCoeFun : CoeFun (LinearGeneralizedMetric V)
    fun _ ↦ (V × Module.Dual ℝ V) → (V × Module.Dual ℝ V) :=
  ⟨fun G ↦ G.toLinearMap⟩

@[ext]
theorem ext {G₁ G₂ : LinearGeneralizedMetric V} (h : ∀ u, G₁ u = G₂ u) : G₁ = G₂ := by
  rcases G₁ with ⟨T₁, _, _, _⟩
  rcases G₂ with ⟨T₂, _, _, _⟩
  have hT : T₁ = T₂ := LinearMap.ext h
  subst hT; rfl

/-- Pointwise `B`-field transform `e^B ∘ G ∘ e^{-B}` of a linear generalized metric. -/
def bFieldTransform (G : LinearGeneralizedMetric V) (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) :
    LinearGeneralizedMetric V where
  toLinearMap := (linearBFieldGauge B).comp (G.toLinearMap.comp (linearBFieldGauge (-B)))
  symm_pairing u v := by
    have adj (x y) : generalizedPairing (linearBFieldGauge B x) y =
        generalizedPairing x (linearBFieldGauge (-B) y) := by
      have hy : linearBFieldGauge B (linearBFieldGauge (-B) y) = y := by simp
      conv_lhs => rw [← hy, generalizedPairing_linearBFieldGauge hB]
    have hv (x y) : generalizedPairing x (linearBFieldGauge B y) =
        generalizedPairing (linearBFieldGauge (-B) x) y := by
      rw [generalizedPairing_symm, adj, generalizedPairing_symm]
    simpa only [LinearMap.comp_apply, adj, hv] using
      G.symm_pairing (linearBFieldGauge (-B) u) (linearBFieldGauge (-B) v)
  sq_eq_id u := by
    have h1 (w) : linearBFieldGauge (-B) (linearBFieldGauge B w) = w := by simp
    simp only [LinearMap.comp_apply, h1, G.sq_eq_id]
    simp
  pos_def u hu := by
    have hne : linearBFieldGauge (-B) u ≠ 0 := fun h0 ↦ hu <| by
      have h1 := congrArg (linearBFieldGauge B) h0
      rw [map_zero, LinearGeneralizedAlmostContact.linearBFieldGauge_comp_apply,
        show B + -B = 0 from by ext x y; simp,
        linearBFieldGauge_zero, LinearMap.id_apply] at h1
      exact h1
    have adj (x y) : generalizedPairing (linearBFieldGauge B x) y =
        generalizedPairing x (linearBFieldGauge (-B) y) := by
      have hy : linearBFieldGauge B (linearBFieldGauge (-B) y) = y := by simp
      conv_lhs => rw [← hy, generalizedPairing_linearBFieldGauge hB]
    simpa only [LinearMap.comp_apply, adj] using G.pos_def _ hne

@[simp]
theorem bFieldTransform_apply (G : LinearGeneralizedMetric V)
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) (u : V × Module.Dual ℝ V) :
    G.bFieldTransform B hB u = linearBFieldGauge B (G (linearBFieldGauge (-B) u)) := by rfl

end LinearGeneralizedMetric

section Compatible

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Compatibility `-Φ G Φ = G - E₊ ⊗ E₊ - E₋ ⊗ E₋` between a linear generalized almost
contact structure `𝓟` and a linear generalized metric `G`. -/
def LinearGeneralizedAlmostContact.Compatible (𝓟 : LinearGeneralizedAlmostContact V)
    (G : LinearGeneralizedMetric V) : Prop :=
  ∀ u, -(𝓟 (G (𝓟 u))) =
    G u - generalizedPairing 𝓟.ePlus u • 𝓟.ePlus - generalizedPairing 𝓟.eMinus u • 𝓟.eMinus

/-- Pointwise characterization of compatibility `-Φ G Φ = G - E₊ ⊗ E₊ - E₋ ⊗ E₋`. -/
@[grind =]
theorem LinearGeneralizedAlmostContact.compatible_iff (𝓟 : LinearGeneralizedAlmostContact V)
    (G : LinearGeneralizedMetric V) :
    𝓟.Compatible G ↔ ∀ u, -(𝓟 (G (𝓟 u))) =
      G u - generalizedPairing 𝓟.ePlus u • 𝓟.ePlus - generalizedPairing 𝓟.eMinus u • 𝓟.eMinus :=
  Iff.rfl

/-- Compatibility implies `G(E₊) = E₋` and `G(E₋) = E₊`. -/
theorem LinearGeneralizedAlmostContact.Compatible.apply_ePlus
    {𝓟 : LinearGeneralizedAlmostContact V} {G : LinearGeneralizedMetric V}
    (h : 𝓟.Compatible G) : G 𝓟.ePlus = 𝓟.eMinus := by
  have h1 := h 𝓟.ePlus
  rw [𝓟.apply_ePlus, map_zero, 𝓟.apply_zero, neg_zero, 𝓟.pairing_ePlus_self, zero_smul,
    sub_zero, 𝓟.pairing_eMinus_ePlus, one_smul, eq_comm, sub_eq_zero] at h1
  exact h1

/-- Compatibility implies `G(E₋) = E₊`. -/
theorem LinearGeneralizedAlmostContact.Compatible.apply_eMinus
    {𝓟 : LinearGeneralizedAlmostContact V} {G : LinearGeneralizedMetric V}
    (h : 𝓟.Compatible G) : G 𝓟.eMinus = 𝓟.ePlus := by
  have h1 := h 𝓟.eMinus
  rw [𝓟.apply_eMinus, map_zero, 𝓟.apply_zero, neg_zero, 𝓟.pairing_ePlus_eMinus, one_smul,
    𝓟.pairing_eMinus_self, zero_smul, sub_zero, eq_comm, sub_eq_zero] at h1
  exact h1

/-- `B`-field transformations preserve compatibility `-Φ G Φ = G - E₊ ⊗ E₊ - E₋ ⊗ E₋`. -/
theorem LinearGeneralizedAlmostContact.Compatible.bFieldTransform
    {𝓟 : LinearGeneralizedAlmostContact V} {G : LinearGeneralizedMetric V}
    (h : 𝓟.Compatible G) (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) :
    (𝓟.bFieldTransform B hB).Compatible (G.bFieldTransform B hB) := by
  intro u
  have adj (x y) : generalizedPairing (linearBFieldGauge B x) y =
      generalizedPairing x (linearBFieldGauge (-B) y) := by
    have hy : linearBFieldGauge B (linearBFieldGauge (-B) y) = y := by simp
    conv_lhs => rw [← hy, generalizedPairing_linearBFieldGauge hB]
  simp only [LinearGeneralizedAlmostContact.bFieldTransform_apply,
    LinearGeneralizedMetric.bFieldTransform_apply,
    LinearGeneralizedAlmostContact.bFieldTransform_ePlus,
    LinearGeneralizedAlmostContact.bFieldTransform_eMinus, adj]
  have hcomp := h (linearBFieldGauge (-B) u)
  have h1 (w) : linearBFieldGauge (-B) (linearBFieldGauge B w) = w := by simp
  simp only [h1]
  rw [← map_neg (linearBFieldGauge B), hcomp, map_sub, map_sub, map_smul, map_smul]

end Compatible

/-! ### Courant Bracket and Smooth Generalized Contact Structures -/

section SmoothBasic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private lemma courantPairing_smul_left_real (c : ℝ) (e₁ e₂ : GeneralizedTangentSection I M) :
    courantPairing (c • e₁) e₂ = c • courantPairing e₁ e₂ := by
  ext x
  rw [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, courantPairing_def, courantPairing_def]
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    FunLike.coe_smul, smul_eq_mul]
  ring

private lemma courantPairing_smul_right_real (c : ℝ) (e₁ e₂ : GeneralizedTangentSection I M) :
    courantPairing e₁ (c • e₂) = c • courantPairing e₁ e₂ := by
  rw [courantPairing_symm, courantPairing_smul_left_real, courantPairing_symm]

private lemma bFieldGauge_smul_real (B : SmoothForm I M ℝ 2) (c : ℝ)
    (e : GeneralizedTangentSection I M) : bFieldGauge B (c • e) = c • bFieldGauge B e := by
  ext x v <;> simp [smul_add]

end SmoothBasic

section ComplexSection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A smooth complex generalized tangent section `s = re + i • im` on `M`. -/
abbrev ComplexGeneralizedSection (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] : Type _ :=
  GeneralizedTangentSection I M × GeneralizedTangentSection I M

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Pointwise evaluation of a `ComplexGeneralizedSection` inside
`ℂ ⊗[ℝ] (TangentSpace I x × Module.Dual ℝ (TangentSpace I x))`. -/
@[expose] def ComplexGeneralizedSection.evalAt (s : ComplexGeneralizedSection I M) (x : M) :
    ℂ ⊗[ℝ] (TangentSpace I x × Module.Dual ℝ (TangentSpace I x)) :=
  (1 : ℂ) ⊗ₜ[ℝ] (s.1.1 x, (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap) +
    Complex.I ⊗ₜ[ℝ] (s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap)

/-- `B`-field gauge action on `ComplexGeneralizedSection I M`. -/
def complexBFieldGauge (B : SmoothForm I M ℝ 2) (s : ComplexGeneralizedSection I M) :
    ComplexGeneralizedSection I M :=
  (bFieldGauge B s.1, bFieldGauge B s.2)

/-- Evaluation of `complexBFieldGauge B s` at `x` equals
`(linearBFieldGauge (B.bilinFormAt x)).baseChange ℂ (s.evalAt x)`. -/
theorem ComplexGeneralizedSection.evalAt_complexBFieldGauge (B : SmoothForm I M ℝ 2)
    (s : ComplexGeneralizedSection I M) (x : M) :
    (complexBFieldGauge B s).evalAt x =
      (linearBFieldGauge (B.bilinFormAt x)).baseChange ℂ (s.evalAt x) := by
  have hb (g : GeneralizedTangentSection I M) :
      ((bFieldGauge B g).1 x, (SmoothForm.degreeOneEquiv (bFieldGauge B g).2 x).toLinearMap) =
        linearBFieldGauge (B.bilinFormAt x)
          (g.1 x, (SmoothForm.degreeOneEquiv g.2 x).toLinearMap) := by
    refine Prod.ext (by simp) (LinearMap.ext fun v ↦ ?_)
    simp [SmoothForm.degreeOneEquiv_coe_apply, SmoothForm.bilinFormAt_apply]
  simp only [evalAt, complexBFieldGauge, map_add, LinearMap.baseChange_tmul, hb]

end ComplexSection

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The untwisted Courant bracket `[[e₁, e₂]] = ⟦e₁, e₂⟧ - (1 / 2) • 𝓓⟨e₁, e₂⟩` on smooth
generalized tangent sections. -/
def courantBracket :
    GeneralizedTangentSection I M →ₗ[ℝ]
      GeneralizedTangentSection I M →ₗ[ℝ] GeneralizedTangentSection I M :=
  LinearMap.mk₂ ℝ
    (fun e₁ e₂ ↦ dorfmanBracket e₁ e₂ - (2⁻¹ : ℝ) • courantDiffLift (courantPairing e₁ e₂))
    (fun e₁ e₁' e₂ ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]
      abel)
    (fun c e₁ e₂ ↦ by
      simp only [map_smul, LinearMap.smul_apply, courantPairing_smul_left_real, smul_sub]
      rw [smul_comm])
    (fun e₁ e₂ e₂' ↦ by
      simp only [map_add, smul_add]
      abel)
    (fun c e₁ e₂ ↦ by
      simp only [map_smul, courantPairing_smul_right_real, smul_sub]
      rw [smul_comm])

/-- Definitional formula for `courantBracket`. -/
theorem courantBracket_def (e₁ e₂ : GeneralizedTangentSection I M) :
    courantBracket e₁ e₂ =
      dorfmanBracket e₁ e₂ - (2⁻¹ : ℝ) • courantDiffLift (courantPairing e₁ e₂) := by rfl

/-- Vector-field component of `courantBracket e₁ e₂`. -/
@[simp, grind =]
theorem courantBracket_fst (e₁ e₂ : GeneralizedTangentSection I M) :
    (courantBracket e₁ e₂).1 = (LieAlgebroid.tangent I M).bracket e₁.1 e₂.1 := by
  simp [courantBracket_def]

/-- Antisymmetry of the Courant bracket: `[[e₁, e₂]] = -[[e₂, e₁]]`. -/
theorem courantBracket_swap (e₁ e₂ : GeneralizedTangentSection I M) :
    courantBracket e₁ e₂ = -courantBracket e₂ e₁ := by
  rw [courantBracket_def, courantBracket_def, courantPairing_symm e₂ e₁]
  have hs := dorfmanBracket_add_swap e₁ e₂
  have hd : dorfmanBracket e₂ e₁ = courantDiffLift (courantPairing e₁ e₂) - dorfmanBracket e₁ e₂ :=
    eq_sub_of_add_eq' hs
  rw [hd]
  module

/-- Closed `B`-field gauge covariance of `courantBracket`:
`[[e^B e₁, e^B e₂]] = e^B [[e₁, e₂]]` when `B` is closed. -/
theorem courantBracket_bFieldGauge {B : SmoothForm I M ℝ 2} (hB : B.IsClosed)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    courantBracket (bFieldGauge B e₁) (bFieldGauge B e₂) =
      bFieldGauge B (courantBracket e₁ e₂) := by
  rw [courantBracket_def, courantBracket_def, dorfmanBracket_bFieldGauge,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero B).mp hB, ← dorfmanBracket_def,
    courantPairing_bFieldGauge, map_sub, bFieldGauge_smul_real]
  have hlift : bFieldGauge B (courantDiffLift (courantPairing e₁ e₂)) =
      courantDiffLift (courantPairing e₁ e₂) := by
    ext x v <;> simp [SmoothForm.interior_zero_field]
  rw [hlift]

/-- Complex-bilinear extension of the Courant bracket to `ComplexGeneralizedSection I M`. -/
@[expose] def complexCourantBracket (s₁ s₂ : ComplexGeneralizedSection I M) :
    ComplexGeneralizedSection I M :=
  (courantBracket s₁.1 s₂.1 - courantBracket s₁.2 s₂.2,
    courantBracket s₁.1 s₂.2 + courantBracket s₁.2 s₂.1)

/-- Closed `B`-field gauge covariance of `complexCourantBracket`. -/
theorem complexCourantBracket_bFieldGauge {B : SmoothForm I M ℝ 2} (hB : B.IsClosed)
    (s₁ s₂ : ComplexGeneralizedSection I M) :
    complexCourantBracket (complexBFieldGauge B s₁) (complexBFieldGauge B s₂) =
      complexBFieldGauge B (complexCourantBracket s₁ s₂) := by
  ext x v <;> simp [complexCourantBracket, complexBFieldGauge, courantBracket_bFieldGauge hB]

/-- Smoothness helper: a `LinearGeneralizedAlmostContact` field packaged as a bundle endomorphism
section on `GeneralizedTangentFiber I M`. -/
def LinearGeneralizedAlmostContact.toContinuousEndomorphism
    {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    (𝓟 : LinearGeneralizedAlmostContact W) :
    (W × (W →L[ℝ] ℝ)) →L[ℝ] (W × (W →L[ℝ] ℝ)) :=
  let e : (W × Module.Dual ℝ W) ≃ₗ[ℝ] (W × (W →L[ℝ] ℝ)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℝ W) LinearMap.toContinuousLinearMap
  (e.toLinearMap.comp (𝓟.toLinearMap.comp e.symm.toLinearMap)).toContinuousLinearMap

@[simp]
theorem LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply
    {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    (𝓟 : LinearGeneralizedAlmostContact W) (u : W × (W →L[ℝ] ℝ)) :
    𝓟.toContinuousEndomorphism u =
      ((𝓟 (u.1, u.2.toLinearMap)).1, (𝓟 (u.1, u.2.toLinearMap)).2.toContinuousLinearMap) := by rfl

/-- Smoothness helper: a `LinearGeneralizedMetric` packaged as a bundle endomorphism. -/
def LinearGeneralizedMetric.toContinuousEndomorphism
    {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    (G : LinearGeneralizedMetric W) :
    (W × (W →L[ℝ] ℝ)) →L[ℝ] (W × (W →L[ℝ] ℝ)) :=
  let e : (W × Module.Dual ℝ W) ≃ₗ[ℝ] (W × (W →L[ℝ] ℝ)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℝ W) LinearMap.toContinuousLinearMap
  (e.toLinearMap.comp (G.toLinearMap.comp e.symm.toLinearMap)).toContinuousLinearMap

@[simp]
theorem LinearGeneralizedMetric.toContinuousEndomorphism_apply
    {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] [T2Space W] [FiniteDimensional ℝ W]
    (G : LinearGeneralizedMetric W) (u : W × (W →L[ℝ] ℝ)) :
    G.toContinuousEndomorphism u =
      ((G (u.1, u.2.toLinearMap)).1, (G (u.1, u.2.toLinearMap)).2.toContinuousLinearMap) := by rfl

private noncomputable def bFieldBundleMap (B : SmoothTwoForm I M) (s : ℝ) (x : M) :
    GeneralizedTangentFiber I M x →L[ℝ] GeneralizedTangentFiber I M x :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.fst ℝ _ _)
    ((s • SmoothTwoForm.flat B x).comp (ContinuousLinearMap.fst ℝ _ _) +
      ContinuousLinearMap.snd ℝ _ _)

private theorem contMDiff_bFieldBundleMap (B : SmoothTwoForm I M) (s : ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))) ∞
      (fun x : M ↦
        TotalSpace.mk' ((E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))
          (E := fun y : M ↦
            GeneralizedTangentFiber I M y →L[ℝ] GeneralizedTangentFiber I M y)
          x (bFieldBundleMap B s x)) := by
  rw [TauCeti.contMDiff_hom_bundle_iff]
  intro q
  have hq : ContMDiffAt (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, E)) ∞
      (fun r : TotalSpace (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) ↦
        TotalSpace.mk' E (E := TangentSpace I) r.proj r.snd.1) q ∧
      ContMDiffAt (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun r : TotalSpace (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) ↦
        TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) r.proj r.snd.2) q :=
    (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mp contMDiffAt_id
  have hproj : ContMDiffAt (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) I ∞
      (fun r : TotalSpace (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) ↦ r.proj) q :=
    (contMDiff_proj _).contMDiffAt
  have hB : ContMDiffAt (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun r : TotalSpace (E × (E →L[ℝ] ℝ)) (GeneralizedTangentFiber I M) ↦
        TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) r.proj
          ((s • SmoothTwoForm.flat B r.proj) r.snd.1)) q :=
    ((contMDiff_const.smul_section (SmoothTwoForm.contMDiff_flat B) q.proj).comp q
      hproj).clm_bundle_apply hq.1
  exact (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
    (E₂ := CotangentFiber I M)).mpr ⟨hq.1, hB.add_sectionAlong hq.2⟩

omit [FiniteDimensional ℝ E] in
private lemma bFieldBundleMap_eq_linearBFieldGauge_pos (B : SmoothTwoForm I M) (x : M)
    (u : GeneralizedTangentFiber I M x) :
    ((bFieldBundleMap B 1 x u).1, (bFieldBundleMap B 1 x u).2.toLinearMap) =
      linearBFieldGauge (B.bilinFormAt x) (u.1, u.2.toLinearMap) := by
  refine Prod.ext rfl (LinearMap.ext fun w ↦ ?_)
  simp [bFieldBundleMap, SmoothTwoForm.flat_apply, SmoothForm.bilinFormAt_apply, add_comm]

omit [FiniteDimensional ℝ E] in
private lemma bFieldBundleMap_eq_linearBFieldGauge_neg (B : SmoothTwoForm I M) (x : M)
    (u : GeneralizedTangentFiber I M x) :
    ((bFieldBundleMap B (-1) x u).1, (bFieldBundleMap B (-1) x u).2.toLinearMap) =
      linearBFieldGauge (-B.bilinFormAt x) (u.1, u.2.toLinearMap) := by
  refine Prod.ext rfl (LinearMap.ext fun w ↦ ?_)
  simp [bFieldBundleMap, SmoothTwoForm.flat_apply, SmoothForm.bilinFormAt_apply, add_comm]

omit [FiniteDimensional ℝ E] in
private lemma bilinFormAt_add (B₁ B₂ : SmoothTwoForm I M) (x : M) :
    (B₁ + B₂).bilinFormAt x = B₁.bilinFormAt x + B₂.bilinFormAt x :=
  LinearMap.ext₂ fun v w ↦ by simp [SmoothForm.bilinFormAt_apply]

variable (I M) in
/-- A smooth generalized almost contact structure `(Φ, E₊, E₋)` on a finite-dimensional smooth
manifold `M`. -/
structure AlmostGeneralizedContactStructure where
  /-- Pointwise linear generalized almost contact structure on `TangentSpace I x`. -/
  atPoint (x : M) : LinearGeneralizedAlmostContact (TangentSpace I x)
  /-- Smooth global generalized section representing `E₊`. -/
  ePlusSection : GeneralizedTangentSection I M
  /-- Smooth global generalized section representing `E₋`. -/
  eMinusSection : GeneralizedTangentSection I M
  /-- Pointwise agreement of `ePlusSection` with `(atPoint x).ePlus`. -/
  ePlus_eq : ∀ x, (atPoint x).ePlus =
    (ePlusSection.1 x, (SmoothForm.degreeOneEquiv ePlusSection.2 x).toLinearMap)
  /-- Pointwise agreement of `eMinusSection` with `(atPoint x).eMinus`. -/
  eMinus_eq : ∀ x, (atPoint x).eMinus =
    (eMinusSection.1 x, (SmoothForm.degreeOneEquiv eMinusSection.2 x).toLinearMap)
  /-- Smoothness of the bundle endomorphism `Φ : TM ⊕ T*M → TM ⊕ T*M`. -/
  contMDiff_toEndomorphism :
    ContMDiff I (I.prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))) ∞
      (fun x : M ↦
        TotalSpace.mk' ((E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))
          (E := fun y : M ↦
            GeneralizedTangentFiber I M y →L[ℝ] GeneralizedTangentFiber I M y)
          x (atPoint x).toContinuousEndomorphism)

namespace AlmostGeneralizedContactStructure

/-- Smooth `1`-form `η = pr_{T*M} E₊ + pr_{T*M} E₋` associated with a generalized almost contact
structure. -/
def etaForm (𝓟 : AlmostGeneralizedContactStructure I M) : SmoothForm I M ℝ 1 :=
  𝓟.ePlusSection.2 + 𝓟.eMinusSection.2

@[grind =]
theorem etaForm_def (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.etaForm = 𝓟.ePlusSection.2 + 𝓟.eMinusSection.2 := by rfl

/-- Closure of `L⁺` under the complexified Courant bracket on smooth complex generalized
sections. -/
@[expose] def IsLPlusClosed (𝓟 : AlmostGeneralizedContactStructure I M) : Prop :=
  ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
    (∀ x, s₁.evalAt x ∈ (𝓟.atPoint x).lPlus) →
    (∀ x, s₂.evalAt x ∈ (𝓟.atPoint x).lPlus) →
    ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓟.atPoint x).lPlus

/-- Closure of `L⁻` under the complexified Courant bracket on smooth complex generalized
sections. -/
@[expose] def IsLMinusClosed (𝓟 : AlmostGeneralizedContactStructure I M) : Prop :=
  ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
    (∀ x, s₁.evalAt x ∈ (𝓟.atPoint x).lMinus) →
    (∀ x, s₂.evalAt x ∈ (𝓟.atPoint x).lMinus) →
    ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓟.atPoint x).lMinus

/-- A generalized almost contact structure is a **generalized contact structure** (Poon--Wade)
if either `L⁺` or `L⁻` is Courant-closed. -/
def IsGeneralizedContact (𝓟 : AlmostGeneralizedContactStructure I M) : Prop :=
  𝓟.IsLPlusClosed ∨ 𝓟.IsLMinusClosed

/-- A generalized almost contact structure is **strong** if both `L⁺` and `L⁻` are
Courant-closed. -/
def IsStrong (𝓟 : AlmostGeneralizedContactStructure I M) : Prop :=
  𝓟.IsLPlusClosed ∧ 𝓟.IsLMinusClosed

/-- A generalized almost contact structure is **normal** (Gomez--Talvacchia) if it is strong
and `[[E₊, E₋]] = 0`. -/
def IsNormal (𝓟 : AlmostGeneralizedContactStructure I M) : Prop :=
  𝓟.IsStrong ∧ courantBracket 𝓟.ePlusSection 𝓟.eMinusSection = 0

@[simp, grind =]
theorem isGeneralizedContact_iff (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.IsGeneralizedContact ↔ 𝓟.IsLPlusClosed ∨ 𝓟.IsLMinusClosed := Iff.rfl

@[simp, grind =]
theorem isStrong_iff (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.IsStrong ↔ 𝓟.IsLPlusClosed ∧ 𝓟.IsLMinusClosed := Iff.rfl

@[grind =]
theorem isNormal_iff (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.IsNormal ↔ 𝓟.IsLPlusClosed ∧ 𝓟.IsLMinusClosed ∧
      courantBracket 𝓟.ePlusSection 𝓟.eMinusSection = 0 := by
  rw [IsNormal, IsStrong, and_assoc]

/-- Extensionality for `AlmostGeneralizedContactStructure`. -/
@[ext]
theorem ext {𝓟₁ 𝓟₂ : AlmostGeneralizedContactStructure I M}
    (hpt : ∀ x, 𝓟₁.atPoint x = 𝓟₂.atPoint x)
    (hp : 𝓟₁.ePlusSection = 𝓟₂.ePlusSection)
    (hm : 𝓟₁.eMinusSection = 𝓟₂.eMinusSection) : 𝓟₁ = 𝓟₂ := by
  rcases 𝓟₁ with ⟨A₁, p₁, m₁, _, _, _⟩
  rcases 𝓟₂ with ⟨A₂, p₂, m₂, _, _, _⟩
  have hA : A₁ = A₂ := funext hpt
  subst hA; subst hp; subst hm; rfl

/-- Smooth `B`-field gauge transform `(e^B Φ e^{-B}, e^B E₊, e^B E₋)` on an
`AlmostGeneralizedContactStructure`. -/
def bFieldTransform (B : SmoothTwoForm I M) (𝓟 : AlmostGeneralizedContactStructure I M) :
    AlmostGeneralizedContactStructure I M where
  atPoint x := (𝓟.atPoint x).bFieldTransform (B.bilinFormAt x) (SmoothForm.isAlt_bilinFormAt B x)
  ePlusSection := bFieldGauge B 𝓟.ePlusSection
  eMinusSection := bFieldGauge B 𝓟.eMinusSection
  ePlus_eq x := by
    simp only [LinearGeneralizedAlmostContact.bFieldTransform_ePlus, 𝓟.ePlus_eq x]
    refine Prod.ext (by simp) (LinearMap.ext fun v ↦ ?_)
    simp [SmoothForm.degreeOneEquiv_coe_apply, SmoothForm.bilinFormAt_apply]
  eMinus_eq x := by
    simp only [LinearGeneralizedAlmostContact.bFieldTransform_eMinus, 𝓟.eMinus_eq x]
    refine Prod.ext (by simp) (LinearMap.ext fun v ↦ ?_)
    simp [SmoothForm.degreeOneEquiv_coe_apply, SmoothForm.bilinFormAt_apply]
  contMDiff_toEndomorphism := by
    have hcomp := (contMDiff_bFieldBundleMap B 1).clm_bundle_comp
      (𝓟.contMDiff_toEndomorphism.clm_bundle_comp (contMDiff_bFieldBundleMap B (-1)))
    refine hcomp.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp only [ContinuousLinearMap.comp_apply,
      LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply,
      LinearGeneralizedAlmostContact.bFieldTransform_apply]
    have hneg := bFieldBundleMap_eq_linearBFieldGauge_neg B x u
    have hpos := bFieldBundleMap_eq_linearBFieldGauge_pos B x
      ((𝓟.atPoint x).toContinuousEndomorphism (bFieldBundleMap B (-1) x u))
    refine Prod.ext ?_ (ContinuousLinearMap.ext fun w ↦ ?_)
    · have h1 := congrArg (fun p ↦ ((𝓟.atPoint x) p).1) hneg
      simpa [bFieldBundleMap] using h1.symm
    · have h1 := LinearMap.congr_fun (congrArg Prod.snd hpos) w
      have h2 := congrArg
        (fun p ↦ (linearBFieldGauge (B.bilinFormAt x) ((𝓟.atPoint x) p)).2 w) hneg
      simpa [LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply] using (h1.trans h2).symm

@[simp]
theorem bFieldTransform_atPoint (B : SmoothTwoForm I M)
    (𝓟 : AlmostGeneralizedContactStructure I M) (x : M) :
    (𝓟.bFieldTransform B).atPoint x =
      (𝓟.atPoint x).bFieldTransform (B.bilinFormAt x) (SmoothForm.isAlt_bilinFormAt B x) := by rfl

@[simp]
theorem bFieldTransform_ePlusSection (B : SmoothTwoForm I M)
    (𝓟 : AlmostGeneralizedContactStructure I M) :
    (𝓟.bFieldTransform B).ePlusSection = bFieldGauge B 𝓟.ePlusSection := by rfl

@[simp]
theorem bFieldTransform_eMinusSection (B : SmoothTwoForm I M)
    (𝓟 : AlmostGeneralizedContactStructure I M) :
    (𝓟.bFieldTransform B).eMinusSection = bFieldGauge B 𝓟.eMinusSection := by rfl

@[simp]
theorem bFieldTransform_zero (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.bFieldTransform 0 = 𝓟 := by
  refine ext (fun x ↦ LinearGeneralizedAlmostContact.ext (fun u ↦ ?_) ?_ ?_)
    (by simp) (by simp) <;>
    simp [(SmoothForm.bilinFormAt_eq_zero_iff (0 : SmoothTwoForm I M) _).mpr rfl]

@[simp]
theorem bFieldTransform_bFieldTransform (B₁ B₂ : SmoothTwoForm I M)
    (𝓟 : AlmostGeneralizedContactStructure I M) :
    (𝓟.bFieldTransform B₂).bFieldTransform B₁ = 𝓟.bFieldTransform (B₁ + B₂) := by
  have hneg (x : M) : -B₂.bilinFormAt x + -B₁.bilinFormAt x = -(B₁ + B₂).bilinFormAt x := by
    rw [bilinFormAt_add]; abel
  refine ext (fun x ↦ LinearGeneralizedAlmostContact.ext (fun u ↦ ?_) ?_ ?_)
    (by simp) (by simp)
  · simp only [bFieldTransform_atPoint, LinearGeneralizedAlmostContact.bFieldTransform_apply,
      LinearGeneralizedAlmostContact.linearBFieldGauge_comp_apply, bilinFormAt_add, hneg]
  · simp [bilinFormAt_add]; abel
  · simp [bilinFormAt_add]; abel

private theorem evalAt_bFieldTransform_lPlus_iff (B : SmoothTwoForm I M)
    (𝓟 : AlmostGeneralizedContactStructure I M) (s : ComplexGeneralizedSection I M) (x : M) :
    (complexBFieldGauge B s).evalAt x ∈ ((𝓟.bFieldTransform B).atPoint x).lPlus ↔
      s.evalAt x ∈ (𝓟.atPoint x).lPlus := by
  rw [ComplexGeneralizedSection.evalAt_complexBFieldGauge]
  let eB := linearBFieldGauge (B.bilinFormAt x)
  let eBm := linearBFieldGauge (-B.bilinFormAt x)
  have hinv' (z) : eBm.baseChange ℂ (eB.baseChange ℂ z) = z := by
    dsimp only [eBm, eB]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, linearBFieldGauge_comp,
      show -B.bilinFormAt x + B.bilinFormAt x = 0 from by ext v w; simp,
      linearBFieldGauge_zero, LinearMap.baseChange_id, LinearMap.id_apply]
  refine ⟨fun hw ↦ ?_, fun hz ↦ ?_⟩
  · rw [← hinv' (s.evalAt x)]
    dsimp only [LinearGeneralizedAlmostContact.lPlus] at hw ⊢
    rw [Submodule.mem_sup] at hw ⊢
    rcases hw with ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩
    rcases Submodule.mem_span_singleton.mp hw₁ with ⟨c, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (((𝓟.bFieldTransform B).atPoint x).mem_eigOneZero_iff_exists w₂).mp hw₂
    refine ⟨c • ((1 : ℂ) ⊗ₜ[ℝ] (𝓟.atPoint x).ePlus), Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
      (1 : ℂ) ⊗ₜ[ℝ] eBm u - Complex.I ⊗ₜ[ℝ] ((𝓟.atPoint x) (eBm u)), ?_, ?_⟩
    · rw [(𝓟.atPoint x).mem_eigOneZero_iff_exists]
      refine ⟨eBm u, ?_, rfl⟩
      rw [LinearGeneralizedAlmostContact.mem_kerPair_iff]
      have hu' := (((𝓟.bFieldTransform B).atPoint x).mem_kerPair_iff u).mp hu
      have h2 : linearBFieldGauge (B.bilinFormAt x) (eBm u) = u := by simp [eBm]
      have he1 := hu'.1; have he2 := hu'.2
      rw [bFieldTransform_atPoint, LinearGeneralizedAlmostContact.bFieldTransform_ePlus,
        ← h2, generalizedPairing_linearBFieldGauge (SmoothForm.isAlt_bilinFormAt B x)] at he1
      rw [bFieldTransform_atPoint, LinearGeneralizedAlmostContact.bFieldTransform_eMinus,
        ← h2, generalizedPairing_linearBFieldGauge (SmoothForm.isAlt_bilinFormAt B x)] at he2
      exact ⟨he1, he2⟩
    · rw [← hw_eq]
      simp only [map_add, map_smul, map_sub, LinearMap.baseChange_tmul, bFieldTransform_atPoint,
        LinearGeneralizedAlmostContact.bFieldTransform_apply,
        LinearGeneralizedAlmostContact.bFieldTransform_ePlus]
      have h1 : eBm (eB (𝓟.atPoint x).ePlus) = (𝓟.atPoint x).ePlus := by simp [eBm, eB]
      have h2 : eBm (eB ((𝓟.atPoint x) (linearBFieldGauge (-B.bilinFormAt x) u))) =
          (𝓟.atPoint x) (eBm u) := by simp [eBm, eB]
      rw [h1, h2]
  · dsimp only [LinearGeneralizedAlmostContact.lPlus] at hz ⊢
    rw [Submodule.mem_sup] at hz ⊢
    rcases hz with ⟨z₁, hz₁, z₂, hz₂, hz_eq⟩
    rcases Submodule.mem_span_singleton.mp hz₁ with ⟨c, rfl⟩
    obtain ⟨u, hu, rfl⟩ := ((𝓟.atPoint x).mem_eigOneZero_iff_exists z₂).mp hz₂
    refine ⟨c • ((1 : ℂ) ⊗ₜ[ℝ] ((𝓟.bFieldTransform B).atPoint x).ePlus),
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
      (1 : ℂ) ⊗ₜ[ℝ] eB u - Complex.I ⊗ₜ[ℝ] (((𝓟.bFieldTransform B).atPoint x) (eB u)), ?_, ?_⟩
    · rw [((𝓟.bFieldTransform B).atPoint x).mem_eigOneZero_iff_exists]
      refine ⟨eB u, ?_, rfl⟩
      rw [LinearGeneralizedAlmostContact.mem_kerPair_iff]
      have hu' := ((𝓟.atPoint x).mem_kerPair_iff u).mp hu
      dsimp only [eB]
      rw [bFieldTransform_atPoint, LinearGeneralizedAlmostContact.bFieldTransform_ePlus,
        LinearGeneralizedAlmostContact.bFieldTransform_eMinus,
        generalizedPairing_linearBFieldGauge (SmoothForm.isAlt_bilinFormAt B x),
        generalizedPairing_linearBFieldGauge (SmoothForm.isAlt_bilinFormAt B x)]
      exact hu'
    · rw [← hz_eq]
      simp only [map_add, map_smul, map_sub, LinearMap.baseChange_tmul, bFieldTransform_atPoint,
        LinearGeneralizedAlmostContact.bFieldTransform_apply,
        LinearGeneralizedAlmostContact.bFieldTransform_ePlus]
      have hbu : linearBFieldGauge (-B.bilinFormAt x) (eB u) = u := by simp [eB]
      rw [hbu]

private theorem evalAt_bFieldTransform_lMinus_iff (B : SmoothTwoForm I M)
    (𝓟 : AlmostGeneralizedContactStructure I M) (s : ComplexGeneralizedSection I M) (x : M) :
    (complexBFieldGauge B s).evalAt x ∈ ((𝓟.bFieldTransform B).atPoint x).lMinus ↔
      s.evalAt x ∈ (𝓟.atPoint x).lMinus := by
  rw [ComplexGeneralizedSection.evalAt_complexBFieldGauge]
  let eB := linearBFieldGauge (B.bilinFormAt x)
  let eBm := linearBFieldGauge (-B.bilinFormAt x)
  have hinv' (z) : eBm.baseChange ℂ (eB.baseChange ℂ z) = z := by
    dsimp only [eBm, eB]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, linearBFieldGauge_comp,
      show -B.bilinFormAt x + B.bilinFormAt x = 0 from by ext v w; simp,
      linearBFieldGauge_zero, LinearMap.baseChange_id, LinearMap.id_apply]
  refine ⟨fun hw ↦ ?_, fun hz ↦ ?_⟩
  · rw [← hinv' (s.evalAt x)]
    dsimp only [LinearGeneralizedAlmostContact.lMinus] at hw ⊢
    rw [Submodule.mem_sup] at hw ⊢
    rcases hw with ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩
    rcases Submodule.mem_span_singleton.mp hw₁ with ⟨c, rfl⟩
    obtain ⟨u, hu, rfl⟩ :=
      (((𝓟.bFieldTransform B).atPoint x).mem_eigOneZero_iff_exists w₂).mp hw₂
    refine ⟨c • ((1 : ℂ) ⊗ₜ[ℝ] (𝓟.atPoint x).eMinus), Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
      (1 : ℂ) ⊗ₜ[ℝ] eBm u - Complex.I ⊗ₜ[ℝ] ((𝓟.atPoint x) (eBm u)), ?_, ?_⟩
    · rw [(𝓟.atPoint x).mem_eigOneZero_iff_exists]
      refine ⟨eBm u, ?_, rfl⟩
      rw [LinearGeneralizedAlmostContact.mem_kerPair_iff]
      have hu' := (((𝓟.bFieldTransform B).atPoint x).mem_kerPair_iff u).mp hu
      have h2 : linearBFieldGauge (B.bilinFormAt x) (eBm u) = u := by simp [eBm]
      have he1 := hu'.1; have he2 := hu'.2
      rw [bFieldTransform_atPoint, LinearGeneralizedAlmostContact.bFieldTransform_ePlus,
        ← h2, generalizedPairing_linearBFieldGauge (SmoothForm.isAlt_bilinFormAt B x)] at he1
      rw [bFieldTransform_atPoint, LinearGeneralizedAlmostContact.bFieldTransform_eMinus,
        ← h2, generalizedPairing_linearBFieldGauge (SmoothForm.isAlt_bilinFormAt B x)] at he2
      exact ⟨he1, he2⟩
    · rw [← hw_eq]
      simp only [map_add, map_smul, map_sub, LinearMap.baseChange_tmul, bFieldTransform_atPoint,
        LinearGeneralizedAlmostContact.bFieldTransform_apply,
        LinearGeneralizedAlmostContact.bFieldTransform_eMinus]
      have h1 : eBm (eB (𝓟.atPoint x).eMinus) = (𝓟.atPoint x).eMinus := by simp [eBm, eB]
      have h2 : eBm (eB ((𝓟.atPoint x) (linearBFieldGauge (-B.bilinFormAt x) u))) =
          (𝓟.atPoint x) (eBm u) := by simp [eBm, eB]
      rw [h1, h2]
  · dsimp only [LinearGeneralizedAlmostContact.lMinus] at hz ⊢
    rw [Submodule.mem_sup] at hz ⊢
    rcases hz with ⟨z₁, hz₁, z₂, hz₂, hz_eq⟩
    rcases Submodule.mem_span_singleton.mp hz₁ with ⟨c, rfl⟩
    obtain ⟨u, hu, rfl⟩ := ((𝓟.atPoint x).mem_eigOneZero_iff_exists z₂).mp hz₂
    refine ⟨c • ((1 : ℂ) ⊗ₜ[ℝ] ((𝓟.bFieldTransform B).atPoint x).eMinus),
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩,
      (1 : ℂ) ⊗ₜ[ℝ] eB u - Complex.I ⊗ₜ[ℝ] (((𝓟.bFieldTransform B).atPoint x) (eB u)), ?_, ?_⟩
    · rw [((𝓟.bFieldTransform B).atPoint x).mem_eigOneZero_iff_exists]
      refine ⟨eB u, ?_, rfl⟩
      rw [LinearGeneralizedAlmostContact.mem_kerPair_iff]
      have hu' := ((𝓟.atPoint x).mem_kerPair_iff u).mp hu
      dsimp only [eB]
      rw [bFieldTransform_atPoint, LinearGeneralizedAlmostContact.bFieldTransform_ePlus,
        LinearGeneralizedAlmostContact.bFieldTransform_eMinus,
        generalizedPairing_linearBFieldGauge (SmoothForm.isAlt_bilinFormAt B x),
        generalizedPairing_linearBFieldGauge (SmoothForm.isAlt_bilinFormAt B x)]
      exact hu'
    · rw [← hz_eq]
      simp only [map_add, map_smul, map_sub, LinearMap.baseChange_tmul, bFieldTransform_atPoint,
        LinearGeneralizedAlmostContact.bFieldTransform_apply,
        LinearGeneralizedAlmostContact.bFieldTransform_eMinus]
      have hbu : linearBFieldGauge (-B.bilinFormAt x) (eB u) = u := by simp [eB]
      rw [hbu]

/-- Closed `B`-field transformations preserve `IsLPlusClosed`. -/
theorem IsLPlusClosed.bFieldTransform {B : SmoothTwoForm I M} (hB : B.IsClosed)
    {𝓟 : AlmostGeneralizedContactStructure I M} (h𝓟 : 𝓟.IsLPlusClosed) :
    (𝓟.bFieldTransform B).IsLPlusClosed := by
  have heB_inv (s : ComplexGeneralizedSection I M) :
      complexBFieldGauge B (complexBFieldGauge (-B) s) = s := by
    ext x v <;> simp [complexBFieldGauge]
  intro s₁ s₂ hs₁ hs₂ x
  have hs₁' : ∀ y, (complexBFieldGauge (-B) s₁).evalAt y ∈ (𝓟.atPoint y).lPlus := fun y ↦
    (evalAt_bFieldTransform_lPlus_iff B 𝓟 _ y).mp (by simpa [heB_inv] using hs₁ y)
  have hs₂' : ∀ y, (complexBFieldGauge (-B) s₂).evalAt y ∈ (𝓟.atPoint y).lPlus := fun y ↦
    (evalAt_bFieldTransform_lPlus_iff B 𝓟 _ y).mp (by simpa [heB_inv] using hs₂ y)
  have hbr := (evalAt_bFieldTransform_lPlus_iff B 𝓟
    (complexCourantBracket (complexBFieldGauge (-B) s₁)
      (complexBFieldGauge (-B) s₂)) x).mpr (h𝓟 hs₁' hs₂' x)
  rwa [← complexCourantBracket_bFieldGauge hB, heB_inv, heB_inv] at hbr

/-- Closed `B`-field transformations preserve `IsLMinusClosed`. -/
theorem IsLMinusClosed.bFieldTransform {B : SmoothTwoForm I M} (hB : B.IsClosed)
    {𝓟 : AlmostGeneralizedContactStructure I M} (h𝓟 : 𝓟.IsLMinusClosed) :
    (𝓟.bFieldTransform B).IsLMinusClosed := by
  have heB_inv (s : ComplexGeneralizedSection I M) :
      complexBFieldGauge B (complexBFieldGauge (-B) s) = s := by
    ext x v <;> simp [complexBFieldGauge]
  intro s₁ s₂ hs₁ hs₂ x
  have hs₁' : ∀ y, (complexBFieldGauge (-B) s₁).evalAt y ∈ (𝓟.atPoint y).lMinus := fun y ↦
    (evalAt_bFieldTransform_lMinus_iff B 𝓟 _ y).mp (by simpa [heB_inv] using hs₁ y)
  have hs₂' : ∀ y, (complexBFieldGauge (-B) s₂).evalAt y ∈ (𝓟.atPoint y).lMinus := fun y ↦
    (evalAt_bFieldTransform_lMinus_iff B 𝓟 _ y).mp (by simpa [heB_inv] using hs₂ y)
  have hbr := (evalAt_bFieldTransform_lMinus_iff B 𝓟
    (complexCourantBracket (complexBFieldGauge (-B) s₁)
      (complexBFieldGauge (-B) s₂)) x).mpr (h𝓟 hs₁' hs₂' x)
  rwa [← complexCourantBracket_bFieldGauge hB, heB_inv, heB_inv] at hbr

/-- Closed `B`-field transformations preserve generalized contactness. -/
theorem IsGeneralizedContact.bFieldTransform {B : SmoothTwoForm I M} (hB : B.IsClosed)
    {𝓟 : AlmostGeneralizedContactStructure I M} (h𝓟 : 𝓟.IsGeneralizedContact) :
    (𝓟.bFieldTransform B).IsGeneralizedContact :=
  h𝓟.elim (fun h ↦ Or.inl (h.bFieldTransform hB)) (fun h ↦ Or.inr (h.bFieldTransform hB))

/-- Closed `B`-field transformations preserve strongness. -/
theorem IsStrong.bFieldTransform {B : SmoothTwoForm I M} (hB : B.IsClosed)
    {𝓟 : AlmostGeneralizedContactStructure I M} (h𝓟 : 𝓟.IsStrong) :
    (𝓟.bFieldTransform B).IsStrong :=
  ⟨h𝓟.1.bFieldTransform hB, h𝓟.2.bFieldTransform hB⟩

/-- Closed `B`-field gauge transformations preserve normality (`IsNormal`). -/
theorem IsNormal.bFieldTransform {B : SmoothTwoForm I M} (hB : B.IsClosed)
    {𝓟 : AlmostGeneralizedContactStructure I M} (h𝓟 : 𝓟.IsNormal) :
    (𝓟.bFieldTransform B).IsNormal := by
  refine ⟨h𝓟.1.bFieldTransform hB, ?_⟩
  change courantBracket (bFieldGauge B 𝓟.ePlusSection) (bFieldGauge B 𝓟.eMinusSection) = 0
  rw [courantBracket_bFieldGauge hB, h𝓟.2, map_zero]

/-- Characterization of normality under a closed `B`-field gauge transformation. -/
theorem isNormal_bFieldTransform_iff {B : SmoothTwoForm I M} (hB : B.IsClosed)
    (𝓟 : AlmostGeneralizedContactStructure I M) :
    (𝓟.bFieldTransform B).IsNormal ↔ 𝓟.IsNormal := by
  have hBm : (-B).IsClosed := by
    rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_neg,
      (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero B).mp hB, neg_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ h.bFieldTransform hB⟩
  have h' := h.bFieldTransform hBm
  rwa [bFieldTransform_bFieldTransform, neg_add_cancel, bFieldTransform_zero] at h'

end AlmostGeneralizedContactStructure

variable (I M) in
/-- A smooth generalized metric `G` on `M`. -/
structure GeneralizedMetricStructure where
  /-- Pointwise linear generalized metric on `TangentSpace I x`. -/
  atPoint (x : M) : LinearGeneralizedMetric (TangentSpace I x)
  /-- Smoothness of `G : TM ⊕ T*M → TM ⊕ T*M`. -/
  contMDiff_toEndomorphism :
    ContMDiff I (I.prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))) ∞
      (fun x : M ↦
        TotalSpace.mk' ((E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))
          (E := fun y : M ↦
            GeneralizedTangentFiber I M y →L[ℝ] GeneralizedTangentFiber I M y)
          x (atPoint x).toContinuousEndomorphism)

variable (I M) in
/-- A smooth generalized almost contact metric structure `(Φ, E₊, E₋, G)` on `M`. -/
structure GeneralizedAlmostContactMetric extends AlmostGeneralizedContactStructure I M where
  /-- Underlying smooth generalized metric `G`. -/
  metric : GeneralizedMetricStructure I M
  /-- Pointwise compatibility `-Φ G Φ = G - E₊ ⊗ E₊ - E₋ ⊗ E₋`. -/
  compatible : ∀ x : M, (toAlmostGeneralizedContactStructure.atPoint x).Compatible
    (metric.atPoint x)

/-- Smooth `B`-field gauge transform on a `GeneralizedMetricStructure`. -/
def GeneralizedMetricStructure.bFieldTransform (B : SmoothTwoForm I M)
    (G : GeneralizedMetricStructure I M) : GeneralizedMetricStructure I M where
  atPoint x := (G.atPoint x).bFieldTransform (B.bilinFormAt x) (SmoothForm.isAlt_bilinFormAt B x)
  contMDiff_toEndomorphism := by
    have hcomp := (contMDiff_bFieldBundleMap B 1).clm_bundle_comp
      (G.contMDiff_toEndomorphism.clm_bundle_comp (contMDiff_bFieldBundleMap B (-1)))
    refine hcomp.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp only [ContinuousLinearMap.comp_apply,
      LinearGeneralizedMetric.toContinuousEndomorphism_apply,
      LinearGeneralizedMetric.bFieldTransform_apply]
    have hneg := bFieldBundleMap_eq_linearBFieldGauge_neg B x u
    have hpos := bFieldBundleMap_eq_linearBFieldGauge_pos B x
      ((G.atPoint x).toContinuousEndomorphism (bFieldBundleMap B (-1) x u))
    refine Prod.ext ?_ (ContinuousLinearMap.ext fun w ↦ ?_)
    · have h1 := congrArg (fun p ↦ ((G.atPoint x) p).1) hneg
      simpa [bFieldBundleMap] using h1.symm
    · have h1 := LinearMap.congr_fun (congrArg Prod.snd hpos) w
      have h2 := congrArg
        (fun p ↦ (linearBFieldGauge (B.bilinFormAt x) ((G.atPoint x) p)).2 w) hneg
      simpa [LinearGeneralizedMetric.toContinuousEndomorphism_apply] using (h1.trans h2).symm

/-- Pointwise evaluation of `GeneralizedMetricStructure.bFieldTransform`. -/
theorem GeneralizedMetricStructure.bFieldTransform_atPoint (B : SmoothTwoForm I M)
    (G : GeneralizedMetricStructure I M) (x : M) :
    (G.bFieldTransform B).atPoint x =
      (G.atPoint x).bFieldTransform (B.bilinFormAt x) (SmoothForm.isAlt_bilinFormAt B x) := by rfl

/-- Smooth `B`-field gauge transform on a `GeneralizedAlmostContactMetric`. -/
def GeneralizedAlmostContactMetric.bFieldTransform (B : SmoothTwoForm I M)
    (G𝓟 : GeneralizedAlmostContactMetric I M) : GeneralizedAlmostContactMetric I M where
  toAlmostGeneralizedContactStructure := G𝓟.toAlmostGeneralizedContactStructure.bFieldTransform B
  metric := G𝓟.metric.bFieldTransform B
  compatible x := (G𝓟.compatible x).bFieldTransform (B.bilinFormAt x)
    (SmoothForm.isAlt_bilinFormAt B x)

@[simp]
theorem GeneralizedAlmostContactMetric.bFieldTransform_toAlmostGeneralizedContactStructure
    (B : SmoothTwoForm I M) (G𝓟 : GeneralizedAlmostContactMetric I M) :
    (G𝓟.bFieldTransform B).toAlmostGeneralizedContactStructure =
      G𝓟.toAlmostGeneralizedContactStructure.bFieldTransform B := by rfl

end Smooth

/-! ### Pointwise Model Witness on `ℝ` -/

section Witness

private lemma dual_real_apply (α : Module.Dual ℝ ℝ) (t : ℝ) : α t = t * α 1 := by
  simpa [smul_eq_mul] using map_smul α t (1 : ℝ)

/-- Standard linear generalized almost contact metric structure on `ℝ`:
`Φ = 0`, `E₊ = (1, 0)`, `E₋ = (0, id)`, `G(x, α) = (α(1), x • id)`. -/
def lineLinearGeneralizedAlmostContact : LinearGeneralizedAlmostContact ℝ where
  toLinearMap := 0
  ePlus := (1, 0)
  eMinus := (0, LinearMap.id)
  skew_pairing _ _ := by simp
  sq_eq u := by
    rcases u with ⟨x, α⟩
    refine Prod.ext ?_ (LinearMap.ext fun t ↦ ?_)
    · simp
    · simp [dual_real_apply α t]
  pairing_ePlus_self := by simp
  pairing_eMinus_self := by simp
  pairing_ePlus_eMinus := by simp

/-- Standard linear generalized metric on `ℝ`. -/
def lineLinearGeneralizedMetric : LinearGeneralizedMetric ℝ where
  toLinearMap :=
    { toFun u := (u.2 1, u.1 • LinearMap.id)
      map_add' _ _ := Prod.ext rfl (LinearMap.ext fun _ ↦ by simp [add_mul])
      map_smul' _ _ := Prod.ext rfl (LinearMap.ext fun _ ↦ by simp [mul_assoc]) }
  symm_pairing u v := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, generalizedPairing_apply,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    rw [dual_real_apply v.2 (u.2 1), dual_real_apply u.2 (v.2 1)]
    ring
  sq_eq_id u := by
    rcases u with ⟨x, α⟩
    refine Prod.ext (by simp) (LinearMap.ext fun t ↦ ?_)
    simp [dual_real_apply α t, mul_comm]
  pos_def u hu := by
    rcases u with ⟨x, α⟩
    have hx : x ≠ 0 ∨ α ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (Prod.ext h.1 h.2)
    have hpos : generalizedPairing (α 1, x • LinearMap.id) (x, α) = x * x + α 1 * α 1 := by
      simp only [generalizedPairing_apply, LinearMap.smul_apply, LinearMap.id_apply,
        smul_eq_mul, dual_real_apply α (α 1)]
    change 0 < generalizedPairing (α 1, x • LinearMap.id) (x, α)
    rw [hpos]
    rcases hx with hx0 | hα0
    · nlinarith [mul_self_pos.mpr hx0, mul_self_nonneg (α 1)]
    · have h1 : α 1 ≠ 0 := fun h0 ↦ hα0 (LinearMap.ext fun t ↦ by
        rw [dual_real_apply α t, h0, mul_zero]; rfl)
      nlinarith [mul_self_pos.mpr h1, mul_self_nonneg x]

/-- Compatibility check on `ℝ`: `lineLinearGeneralizedAlmostContact` is compatible with
`lineLinearGeneralizedMetric`. -/
theorem compatible_lineLinearGeneralized :
    lineLinearGeneralizedAlmostContact.Compatible lineLinearGeneralizedMetric := by
  intro ⟨x, α⟩
  refine Prod.ext ?_ (LinearMap.ext fun t ↦ ?_)
  · simp [lineLinearGeneralizedAlmostContact, lineLinearGeneralizedMetric]
  · simp [lineLinearGeneralizedAlmostContact, lineLinearGeneralizedMetric]

end Witness

end PaperLib.GeneralizedContact
