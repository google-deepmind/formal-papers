module

public import PaperLib.Geometry.Contact.Cosymplectic
public import PaperLib.Geometry.HamiltonianCircle.CartanCohomology
public import PaperLib.Geometry.Manifold.CartanCalculus
public import TauCeti.Geometry.Contact.Basic
public import TauCeti.Geometry.Contact.Contactization
public import TauCeti.Geometry.Contact.Reeb
public import TauCeti.Geometry.Contact.Symplectization.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechDeRham
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ShortExact
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import TauCeti.Geometry.Contact.Flat
import TauCeti.Geometry.Contact.Volume
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Symplectic.Volume
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Covector

/-!
# Cocontact Manifolds, Musical Isomorphism, Reeb Vector Fields, and Darboux Model

On a smooth `(2n + 2)`-manifold `M`, an **almost cocontact pair** `(τ, η)` of rank `n` satisfies
`τ ∧ (dη)ⁿ ∧ η ≠ 0` everywhere (`CocontactGeometry.IsAlmostCocontact`). A **cocontact structure**
(`CocontactGeometry.CocontactStructure`) further assumes `dτ = 0` and `(dη)^{n + 1} = 0`, yielding
the musical isomorphism `CocontactStructure.flatEquiv` (`TM ≃ T*M`), commuting Reeb fields
`R^τ, R^η`, canonical constructions, and the Darboux coordinate model `(t, q, p, z)`.

## References

- M. de León, J. Gaset, M. Lainz, M. C. Muñoz-Lecanda, N. Román-Roy,
  *A geometric framework for time-dependent contact mechanics*, J. Math. Phys. 64 (2023), 092901.
- X. Rivas, *Nonautonomous contact Hamiltonian systems*, J. Geom. Phys. 191 (2023), 104894.
* Begüm Ateşli, Oğul Esen, Manuel de León, Cristina Sardón, *On Non-autonomous Hamiltonian
  Dynamics, Dual Spaces, and Kinetic Lifts*, arXiv:2308.10336 (2023) (source licensed under CC0
  1.0).
-/

public section

noncomputable section

open Bundle Filter Function Manifold Module Set
open scoped ContDiff Manifold Topology

namespace CocontactGeometry

section AlmostCocontact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

private theorem oneForm_smul (φ : TauCeti.SmoothForm I M ℝ 1) (x : M) (c : ℝ)
    (v : TangentSpace I x) : φ.val x ![c • v] = c * φ.val x ![v] := by
  rw [← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul]

private theorem oneForm_sub (φ : TauCeti.SmoothForm I M ℝ 1) (x : M) (v w : TangentSpace I x) :
    φ.val x ![v - w] = φ.val x ![v] - φ.val x ![w] := by
  rw [← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, map_sub,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]

private theorem oneForm_add (φ : TauCeti.SmoothForm I M ℝ 1) (x : M) (v w : TangentSpace I x) :
    φ.val x ![v + w] = φ.val x ![v] + φ.val x ![w] := by
  rw [← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, map_add,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- The top-degree form `(τ ∧ (dη)ⁿ) ∧ η` associated to a pair of smooth `1`-forms `(τ, η)`. -/
def cocontactTopForm (τ η : TauCeti.SmoothForm I M ℝ 1) (n : ℕ) :
    TauCeti.SmoothForm I M ℝ (1 + 2 * n + 1) :=
  (τ.wedge ((TauCeti.mextDerivₗ I 1 η).wedgePow n)).wedge η

/-- Definitional unfolding of `cocontactTopForm`. -/
theorem cocontactTopForm_def (τ η : TauCeti.SmoothForm I M ℝ 1) (n : ℕ) :
    cocontactTopForm τ η n = (τ.wedge ((TauCeti.mextDerivₗ I 1 η).wedgePow n)).wedge η := by rfl

/-- Pointwise evaluation of `cocontactTopForm`. -/
@[simp] theorem cocontactTopForm_apply (τ η : TauCeti.SmoothForm I M ℝ 1) (n : ℕ) (x : M)
    (v : Fin (1 + 2 * n + 1) → TangentSpace I x) : (cocontactTopForm τ η n).val x v =
      ((τ.wedge ((TauCeti.mextDerivₗ I 1 η).wedgePow n)).wedge η).val x v := by rfl

/-- An **almost cocontact condition** of rank `n` for two smooth `1`-forms `τ, η`: the top-degree
form `(τ ∧ (dη)ⁿ) ∧ η` vanishes nowhere on `M`. -/
def IsAlmostCocontact (τ η : TauCeti.SmoothForm I M ℝ 1) (n : ℕ) : Prop :=
  ∀ x : M, ((τ.wedge ((TauCeti.mextDerivₗ I 1 η).wedgePow n)).wedge η).val x ≠ 0

/-- Definitional characterization of `IsAlmostCocontact`. -/
theorem isAlmostCocontact_def (τ η : TauCeti.SmoothForm I M ℝ 1) (n : ℕ) :
    IsAlmostCocontact τ η n ↔
      ∀ x : M, ((τ.wedge ((TauCeti.mextDerivₗ I 1 η).wedgePow n)).wedge η).val x ≠ 0 := Iff.rfl

/-- The normalized **cocontact volume form** `(n!)⁻¹ τ ∧ η ∧ (dη)ⁿ` of degree `2n + 2`. -/
def cocontactVolumeForm (τ η : TauCeti.SmoothForm I M ℝ 1) (n : ℕ) :
    TauCeti.SmoothForm I M ℝ (2 * n + 2) :=
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  ((n.factorial : ℝ)⁻¹) • TauCeti.SmoothForm.castDegree (by omega : 1 + (1 + 2 * n) = 2 * n + 2)
    (τ.wedge (η.wedge ((TauCeti.mextDerivₗ I 1 η).wedgePow n)))

/-- Definitional unfolding of `cocontactVolumeForm`. -/
theorem cocontactVolumeForm_def (τ η : TauCeti.SmoothForm I M ℝ 1) (n : ℕ) :
    cocontactVolumeForm τ η n = let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
      ((n.factorial : ℝ)⁻¹) • TauCeti.SmoothForm.castDegree (by omega : 1 + (1 + 2 * n) = 2 * n + 2)
        (τ.wedge (η.wedge ((TauCeti.mextDerivₗ I 1 η).wedgePow n))) := by rfl

private theorem pairedWedge_wedgePow_wedge_eq_cast (a b : E [⋀^Fin 1]→L[ℝ] ℝ)
    (σ : E [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) (v : Fin (1 + 2 * n + 1) → E) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a (σ.wedgePow n)) b v =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
        (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ b (σ.wedgePow n))
        (v ∘ Fin.cast (by omega : 1 + (1 + 2 * n) = 1 + 2 * n + 1)) := by
  let μ := ContinuousLinearMap.mul ℝ ℝ
  simp only [← ContinuousAlternatingMap.wedge_def]
  rw [ContinuousAlternatingMap.wedge_assoc, ContinuousAlternatingMap.wedge_comm a]
  have hcomm : ∀ w, ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (σ.wedgePow n) b w =
      (1 : ℝ) • ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ b (σ.wedgePow n)
        (w ∘ Fin.cast (Nat.add_comm 1 (2 * n))) := fun w ↦ by
    rw [← ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.wedge_comm,
      Even.neg_one_pow ⟨n, by ring⟩, one_smul, ContinuousAlternatingMap.wedge_def, one_smul]
  conv_lhs => rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.wedge_def]
  rw [ContinuousAlternatingMap.pairedWedge_apply_of_left_eq_smul_cast μ μ.continuous₂
      (Nat.add_comm 1 (2 * n)) 1 hcomm, ← ContinuousAlternatingMap.wedge_def,
    ← ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.wedge_comm _ a]
  have ho1 : Odd (2 * n + 1) := ⟨n, rfl⟩; have ho2 : Odd (1 + 2 * n) := ⟨n, by omega⟩
  simp [ho1.neg_one_pow, ho2.neg_one_pow, Function.comp_def]

/-- Pointwise relation between `(τ ∧ (dη)ⁿ) ∧ η` and `τ ∧ (η ∧ (dη)ⁿ)`. -/
theorem cocontactTopForm_apply_eq_wedge_wedge (τ η : TauCeti.SmoothForm I M ℝ 1) (n : ℕ)
    (x : M) (v : Fin (1 + 2 * n + 1) → TangentSpace I x) :
    (cocontactTopForm τ η n).val x v =
        (τ.wedge (η.wedge ((TauCeti.mextDerivₗ I 1 η).wedgePow n))).val
      x (v ∘ Fin.cast (by omega : 1 + (1 + 2 * n) = 1 + 2 * n + 1)) := by
  rw [cocontactTopForm_def]; simp only [TauCeti.SmoothForm.coe_wedge, TauCeti.RoughForm.wedge_def,
    TauCeti.RoughForm.wedgeWith_apply', TauCeti.SmoothForm.wedgePow_apply]
  exact pairedWedge_wedgePow_wedge_eq_cast (E := E) (τ.val x) (η.val x)
    ((TauCeti.mextDerivₗ I 1 η).val x) n v

/-- Pointwise evaluation of `cocontactVolumeForm` in terms of `cocontactTopForm`. -/
theorem cocontactVolumeForm_apply_eq (τ η : TauCeti.SmoothForm I M ℝ 1) (n : ℕ) (x : M)
    (v : Fin (2 * n + 2) → TangentSpace I x) :
    (cocontactVolumeForm τ η n).val x v = (n.factorial : ℝ)⁻¹ * (cocontactTopForm τ η n).val x
      (v ∘ Fin.cast (by omega : 1 + 2 * n + 1 = 2 * n + 2)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  rw [cocontactVolumeForm_def, TauCeti.SmoothForm.smul_toRoughForm, Pi.smul_apply,
    smul_apply, smul_eq_mul, TauCeti.SmoothForm.castDegree_apply_eval,
    cocontactTopForm_apply_eq_wedge_wedge]; congr 2

/-- `cocontactVolumeForm` vanishes nowhere on `M` if and only if `(τ, η)` is almost cocontact. -/
theorem cocontactVolumeForm_ne_zero_iff_isAlmostCocontact (τ η : TauCeti.SmoothForm I M ℝ 1)
    (n : ℕ) : (∀ x : M, (cocontactVolumeForm τ η n).val x ≠ 0) ↔ IsAlmostCocontact τ η n := by
  refine forall_congr' fun x ↦ not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext v; have hv := congrArg (fun A : TangentSpace I x [⋀^Fin (2 * n + 2)]→L[ℝ] ℝ ↦
      A (v ∘ Fin.cast (by omega : 2 * n + 2 = 1 + 2 * n + 1))) h
    rw [cocontactVolumeForm_apply_eq] at hv
    simp only [FunLike.coe_zero, Pi.zero_apply, mul_eq_zero, inv_eq_zero,
      Nat.cast_eq_zero, n.factorial_ne_zero, false_or] at hv
    simpa [Function.comp_def] using hv
  · ext v; rw [cocontactVolumeForm_apply_eq, show (cocontactTopForm τ η n).val x = 0 from h]; simp

private theorem exists_dualFraming_of_apply_ne_zero (x : M) {τ η : TauCeti.SmoothForm I M ℝ 1}
    (hη0 : (η.val x).compContinuousLinearMap (τ.kerDistribution x).subtypeL ≠ 0)
    {r : TangentSpace I x} (hr : τ.val x ![r] = 1) :
    ∃ vτ vη : TangentSpace I x,
      τ.val x ![vτ] = 1 ∧ η.val x ![vτ] = 0 ∧ τ.val x ![vη] = 0 ∧ η.val x ![vη] = 1 := by
  obtain ⟨u, hu⟩ : ∃ u : τ.kerDistribution x, η.val x ![u.val] ≠ 0 := by
    by_contra! h0; apply hη0; ext w
    have hw : (⇑(τ.kerDistribution x).subtypeL ∘ w) = ![(w 0).val] := by ext i; fin_cases i; rfl
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hw]; exact h0 (w 0)
  let vη : TangentSpace I x := (η.val x ![u.val])⁻¹ • u.val
  have hvητ : τ.val x ![vη] = 0 := by
    rw [oneForm_smul, TauCeti.SmoothForm.mem_kerDistribution.mp u.property, mul_zero]
  have hvηη : η.val x ![vη] = 1 := by rw [oneForm_smul, inv_mul_cancel₀ hu]
  exact ⟨r - η.val x ![r] • vη, vη,
    by rw [oneForm_sub, oneForm_smul, hr, hvητ, mul_zero, sub_zero],
    by rw [oneForm_sub, oneForm_smul, hvηη, mul_one, sub_self], hvητ, hvηη⟩

/-- **Pointwise kernel characterization of almost cocontact pairs.** On a manifold of dimension
`2n + 2`, `τ ∧ (dη)ⁿ ∧ η ≠ 0` at every `x` if and only if `(τ_x, η_x)` admits a dual tangent
framing at `x` and `dη_x` is nondegenerate on `ker τ_x ⊓ ker η_x`. -/
theorem isAlmostCocontact_iff_ker [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E = 2 * n + 2)
    (τ η : TauCeti.SmoothForm I M ℝ 1) :
    IsAlmostCocontact τ η n ↔ ∀ x : M,
      (∃ vτ vη : TangentSpace I x,
        τ.val x ![vτ] = 1 ∧ η.val x ![vτ] = 0 ∧ τ.val x ![vη] = 0 ∧ η.val x ![vη] = 1) ∧
      ∀ v : TangentSpace I x, τ.val x ![v] = 0 → η.val x ![v] = 0 →
        (∀ w : TangentSpace I x, τ.val x ![w] = 0 → η.val x ![w] = 0 →
          (TauCeti.mextDerivₗ I 1 η).val x ![v, w] = 0) → v = 0 := by
  refine forall_congr' fun x ↦ ?_
  let μ := ContinuousLinearMap.mul ℝ ℝ; let a := τ.val x; let b := η.val x
  let σ := (TauCeti.mextDerivₗ I 1 η).val x; let K := τ.kerDistribution x
  have htop : ((τ.wedge ((TauCeti.mextDerivₗ I 1 η).wedgePow n)).wedge η).val x ≠ 0 ↔
      ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ a
        (ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ b (σ.wedgePow n)) ≠ 0 :=
    not_congr ⟨fun h ↦ by
      ext v; have h' := cocontactTopForm_apply_eq_wedge_wedge τ η n x
        (v ∘ Fin.cast (by omega : 1 + 2 * n + 1 = 1 + (1 + 2 * n)))
      rw [cocontactTopForm_def, h, FunLike.coe_zero, Pi.zero_apply] at h'
      simpa [a, b, σ, μ, TauCeti.SmoothForm.coe_wedge, TauCeti.RoughForm.wedge_def,
        TauCeti.RoughForm.wedgeWith_apply', TauCeti.SmoothForm.wedgePow_apply,
        Function.comp_def] using h'.symm,
    fun h ↦ by
      ext v; have h' := cocontactTopForm_apply_eq_wedge_wedge τ η n x v
      rw [cocontactTopForm_def] at h'
      simpa only [a, b, σ, μ, TauCeti.SmoothForm.coe_wedge, TauCeti.RoughForm.wedge_def,
        TauCeti.RoughForm.wedgeWith_apply', TauCeti.SmoothForm.wedgePow_apply, h,
        FunLike.coe_zero, Pi.zero_apply] using h'⟩
  have hnE : finrank ℝ (TangentSpace I x) = (1 + 2 * n) + 1 := by change finrank ℝ E = _; omega
  have hc₁ (u : K) : (⇑K.subtypeL ∘ ![u]) = ![u.val] := by ext i; fin_cases i; rfl
  have hc₂ (u₁ u₂ : K) : (⇑K.subtypeL ∘ ![u₁, u₂]) = ![u₁.val, u₂.val] := by
      ext i; fin_cases i <;> rfl
  have hker {r : TangentSpace I x} (hτ0 : a ≠ 0) (hr : a ![r] = 1) :
      ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ a
          (ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ b (σ.wedgePow n)) ≠ 0 ↔
        b.compContinuousLinearMap K.subtypeL ≠ 0 ∧ ∀ v : K,
          (b.compContinuousLinearMap K.subtypeL) ![v] = 0 → (∀ w : K,
            (b.compContinuousLinearMap K.subtypeL) ![w] = 0 →
              (σ.compContinuousLinearMap K.subtypeL) ![v, w] = 0) → v = 0 := by
    have hKdim : finrank ℝ K = 2 * n + 1 := by
      have hk : finrank ℝ (τ.kerDistribution x) + 1 = finrank ℝ (TangentSpace I x) := by
        rw [TauCeti.SmoothForm.kerDistribution_def]
        exact Module.Dual.finrank_ker_add_one_of_ne_zero fun h0 ↦
          hτ0 (TauCeti.SmoothForm.degreeOneEquiv_coe_eq_zero_iff.mp h0)
      change finrank ℝ K + 1 = finrank ℝ E at hk; omega
    rw [Ne,
      ContinuousAlternatingMap.pairedWedge_eq_zero_iff_compContinuousLinearMap_subtypeL_eq_zero
        hnE a _ (fun _ ↦ TauCeti.SmoothForm.mem_kerDistribution) hr,
      ← Ne, ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
      ContinuousAlternatingMap.wedgePow_compContinuousLinearMap,
      ContinuousAlternatingMap.pairedWedge_wedgePow_ne_zero_iff hKdim]
  rw [htop]; constructor
  · intro hne
    have hτ0 : a ≠ 0 := fun h0 ↦ hne (by rw [h0, ContinuousAlternatingMap.pairedWedge_zero_left])
    obtain ⟨r, hr⟩ : ∃ r : TangentSpace I x, a ![r] = 1 := by
      by_contra! hno; apply hτ0; ext w
      have hw : w = ![w 0] := by ext i; fin_cases i; rfl
      rw [hw]; by_contra hu
      exact hno ((a ![w 0])⁻¹ • w 0) (by rw [oneForm_smul, inv_mul_cancel₀ hu])
    have hne' := (hker hτ0 hr).1 hne
    refine ⟨exists_dualFraming_of_apply_ne_zero x hne'.1 hr, fun v hvτ hvη hvw ↦ ?_⟩
    refine congrArg Subtype.val <| hne'.2 ⟨v, TauCeti.SmoothForm.mem_kerDistribution.mpr hvτ⟩
      (by rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hc₁]; exact hvη) fun w hw ↦ ?_
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hc₁] at hw
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hc₂]
    exact hvw w.val (TauCeti.SmoothForm.mem_kerDistribution.mp w.property) hw
  · rintro ⟨⟨vτ, vη, hvττ, _, hvητ, hvηη⟩, hnd⟩
    have hτ0 : a ≠ 0 := fun h0 ↦ by simp [a, h0] at hvττ
    refine (hker hτ0 hvττ).2 ⟨fun h0 ↦ (one_ne_zero (α := ℝ)) ?_, fun v hv hvw ↦ ?_⟩
    · have h1 := congrArg (fun f ↦ f ![⟨vη, TauCeti.SmoothForm.mem_kerDistribution.mpr hvητ⟩]) h0
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hc₁,
        FunLike.coe_zero, Pi.zero_apply] at h1; exact hvηη.symm.trans h1
    · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hc₁] at hv
      refine Subtype.ext <| hnd v.val (TauCeti.SmoothForm.mem_kerDistribution.mp v.property) hv
        fun w hwτ hwη ↦ ?_
      have h1 := hvw ⟨w, TauCeti.SmoothForm.mem_kerDistribution.mpr hwτ⟩
        (by rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hc₁]; exact hwη)
      rwa [ContinuousAlternatingMap.compContinuousLinearMap_apply, hc₂] at h1

end AlmostCocontact

section CocontactDef

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- A **cocontact structure** of rank `n` on a smooth manifold `M` is a pair `(τ, η)` of smooth
`1`-forms such that `dτ = 0`, `(dη)^{n + 1} = 0`, and `τ ∧ (dη)ⁿ ∧ η` vanishes nowhere on `M`. -/
@[ext] structure CocontactStructure (n : ℕ) where
  /-- The closed structure `1`-form `τ`. -/
  tau : TauCeti.SmoothForm I M ℝ 1
  /-- The contact-like structure `1`-form `η`. -/
  eta : TauCeti.SmoothForm I M ℝ 1
  /-- Closedness `dτ = 0`. -/
  closed_tau : tau.IsClosed
  /-- Rank condition `(dη)^{n + 1} = 0`. -/
  wedgePow_mextDeriv_eta : (TauCeti.mextDerivₗ I 1 eta).wedgePow (n + 1) = 0
  /-- Nondegeneracy `τ ∧ (dη)ⁿ ∧ η ≠ 0` at every point. -/
  nondegenerate : IsAlmostCocontact tau eta n

end CocontactDef

namespace CocontactStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] {n : ℕ} (S : CocontactStructure I M n)

include S

/-! ### Musical isomorphism and two Reeb vector fields -/

private def flatTwoAt (x : M) : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  ContinuousAlternatingMap.flatL ℝ E ℝ ((TauCeti.mextDerivₗ I 1 S.eta).val x)

/-- The **cocontact musical flat map** `♭_x : T_x M → T_x^* M` at `x`, defined by
`♭_x(v) = τ_x(v) τ_x + ι_v dη_x + η_x(v) η_x`. -/
def flatAt (x : M) : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  (TauCeti.SmoothForm.degreeOneEquiv S.tau x).smulRight
      (TauCeti.SmoothForm.degreeOneEquiv S.tau x) + S.flatTwoAt x +
    (TauCeti.SmoothForm.degreeOneEquiv S.eta x).smulRight
      (TauCeti.SmoothForm.degreeOneEquiv S.eta x)

/-- Pointwise evaluation formula `♭_x(v)(w) = τ_x(v) τ_x(w) + dη_x(v, w) + η_x(v) η_x(w)`. -/
@[simp, grind =] theorem flatAt_apply (x : M) (v w : TangentSpace I x) :
    S.flatAt x v w = S.tau.val x ![v] * S.tau.val x ![w] +
      (TauCeti.mextDerivₗ I 1 S.eta).val x ![v, w] + S.eta.val x ![v] * S.eta.val x ![w] := by
  simp only [flatAt, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]
  exact congrArg (fun t ↦ S.tau.val x ![v] * S.tau.val x ![w] + t +
      S.eta.val x ![v] * S.eta.val x ![w])
    (ContinuousAlternatingMap.flatL_apply_apply (E := E) ((TauCeti.mextDerivₗ I 1 S.eta).val x) v w)

/-- `♭_x` is injective at every point of a `(2n + 2)`-dimensional cocontact manifold. -/
theorem injective_flatAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    Injective (S.flatAt x) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  have hvv : S.flatAt x v v = 0 := by rw [hv, zero_apply]
  have halt : (TauCeti.mextDerivₗ I 1 S.eta).val x ![v, v] = 0 :=
    ((TauCeti.mextDerivₗ I 1 S.eta).val x).map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one
  rw [flatAt_apply, halt, add_zero] at hvv
  have hτv : S.tau.val x ![v] = 0 := by
    nlinarith [sq_nonneg (S.tau.val x ![v]), sq_nonneg (S.eta.val x ![v])]
  have hηv : S.eta.val x ![v] = 0 := by
    nlinarith [sq_nonneg (S.tau.val x ![v]), sq_nonneg (S.eta.val x ![v])]
  refine ((isAlmostCocontact_iff_ker hn S.tau S.eta).1 S.nondegenerate x).2 v hτv hηv
    fun w _ _ ↦ ?_
  have hvw : S.flatAt x v w = 0 := by rw [hv, zero_apply]
  rwa [flatAt_apply, hτv, hηv, zero_mul, zero_mul, zero_add, add_zero] at hvw

/-- At every point `x` of a `(2n + 2)`-manifold, `♭_x` is an invertible continuous linear map. -/
theorem isInvertible_flatAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    (S.flatAt x).IsInvertible := by
  have hfin : finrank ℝ (TangentSpace I x →L[ℝ] ℝ) = finrank ℝ (TangentSpace I x) :=
    (LinearMap.toContinuousLinearMap :
      (TangentSpace I x →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ)).symm.finrank_eq.trans
      Subspace.dual_finrank_eq
  have hsurj : Surjective (S.flatAt x).toLinearMap := LinearMap.range_eq_top.mp <|
    Submodule.eq_top_of_finrank_eq <|
      (LinearMap.finrank_range_of_inj (S.injective_flatAt hn x)).trans hfin.symm
  exact ⟨(LinearEquiv.ofBijective (S.flatAt x).toLinearMap
    ⟨S.injective_flatAt hn x, hsurj⟩).toContinuousLinearEquiv, rfl⟩

/-- The **cocontact musical sharp map** `♯_x = (♭_x)⁻¹ : T_x^* M → T_x M`. -/
def sharpAt (x : M) : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x := (S.flatAt x).inverse

/-- `♭_x (♯_x α) = α` for every covector `α ∈ T_x^* M`. -/
@[simp] theorem flatAt_sharpAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : S.flatAt x (S.sharpAt x α) = α :=
  (S.isInvertible_flatAt hn x).self_apply_inverse α

/-- `♯_x (♭_x v) = v` for every tangent vector `v ∈ T_x M`. -/
@[simp] theorem sharpAt_flatAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M)
    (v : TangentSpace I x) : S.sharpAt x (S.flatAt x v) = v :=
  (S.isInvertible_flatAt hn x).inverse_apply_self v

/-- The **first Reeb tangent vector** `R^τ(x) = ♯_x(τ_x)` at `x ∈ M`. -/
def reebTauAt (x : M) : TangentSpace I x := S.sharpAt x (TauCeti.SmoothForm.degreeOneEquiv S.tau x)

/-- The **second Reeb tangent vector** `R^η(x) = ♯_x(η_x)` at `x ∈ M`. -/
def reebEtaAt (x : M) : TangentSpace I x := S.sharpAt x (TauCeti.SmoothForm.degreeOneEquiv S.eta x)

/-- `♭_x(R^τ(x)) = τ_x`. -/
@[simp] theorem flatAt_reebTauAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    S.flatAt x (S.reebTauAt x) = TauCeti.SmoothForm.degreeOneEquiv S.tau x :=
  S.flatAt_sharpAt hn x _

/-- `♭_x(R^η(x)) = η_x`. -/
@[simp] theorem flatAt_reebEtaAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    S.flatAt x (S.reebEtaAt x) = TauCeti.SmoothForm.degreeOneEquiv S.eta x :=
  S.flatAt_sharpAt hn x _

private theorem exists_reebVectorsAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2)
    (x : M) :
    (∃ rτ : TangentSpace I x, S.tau.val x ![rτ] = 1 ∧ S.eta.val x ![rτ] = 0 ∧
        ∀ w, (TauCeti.mextDerivₗ I 1 S.eta).val x ![rτ, w] = 0) ∧
      (∃ rη : TangentSpace I x, S.tau.val x ![rη] = 0 ∧ S.eta.val x ![rη] = 1 ∧
        ∀ w, (TauCeti.mextDerivₗ I 1 S.eta).val x ![rη, w] = 0) := by
  let B := (TauCeti.mextDerivₗ I 1 S.eta).bilinFormAt x
  have hBalt : B.IsAlt := TauCeti.SmoothForm.isAlt_bilinFormAt (TauCeti.mextDerivₗ I 1 S.eta) x
  let K : Submodule ℝ (TangentSpace I x) := LinearMap.ker B
  have hKm : ∀ v, v ∈ K ↔ ∀ w, (TauCeti.mextDerivₗ I 1 S.eta).val x ![v, w] = 0 := fun v ↦ by
    simp [K, B, LinearMap.mem_ker, LinearMap.ext_iff, TauCeti.SmoothForm.bilinFormAt_apply,
      TauCeti.SmoothBundleForm.eval₂_apply]
  have hdim_succ : finrank ℝ (TangentSpace I x) = 2 * (n + 1) := by change finrank ℝ E = _; omega
  have hKne : K ≠ ⊥ := fun hKbot ↦ by
    have hpow0 : ((TauCeti.mextDerivₗ I 1 S.eta).val x).wedgePow (n + 1) = 0 := by
      simpa [TauCeti.SmoothForm.wedgePow_apply] using
        congrArg (fun φ : TauCeti.SmoothForm I M ℝ (2 * (n + 1)) ↦ φ.val x) S.wedgePow_mextDeriv_eta
    refine ((ContinuousAlternatingMap.wedgePow_ne_zero_iff hdim_succ
      ((TauCeti.mextDerivₗ I 1 S.eta).val x)).2 fun v hv ↦ ?_) hpow0
    have hmem : v ∈ K := (hKm v).mpr hv; rwa [hKbot, Submodule.mem_bot] at hmem
  let Bq₁ : TangentSpace I x →ₗ[ℝ] (TangentSpace I x ⧸ K →ₗ[ℝ] ℝ) :=
    { toFun := fun v ↦ K.liftQ (B v) fun w hw ↦ LinearMap.mem_ker.mpr <| by
        rw [← hBalt.neg_eq, LinearMap.mem_ker.mp hw, LinearMap.zero_apply, neg_zero]
      map_add' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        rcases Submodule.Quotient.mk_surjective K q with ⟨w, rfl⟩; simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun q ↦ by
        rcases Submodule.Quotient.mk_surjective K q with ⟨w, rfl⟩; simp }
  let Bq : TangentSpace I x ⧸ K →ₗ[ℝ] (TangentSpace I x ⧸ K →ₗ[ℝ] ℝ) := K.liftQ Bq₁ fun v hv ↦
    LinearMap.ext fun q ↦ by
      rcases Submodule.Quotient.mk_surjective K q with ⟨w, rfl⟩; simp [Bq₁, LinearMap.mem_ker.mp hv]
  have hBq_alt : Bq.IsAlt := fun q ↦ by
    rcases Submodule.Quotient.mk_surjective K q with ⟨v, rfl⟩; change B v v = 0; exact hBalt v
  have hBq_inj : Injective Bq := (injective_iff_map_eq_zero Bq).2 fun q hq ↦ by
    rcases Submodule.Quotient.mk_surjective K q with ⟨v, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    exact LinearMap.ext fun w ↦ congrArg (fun f ↦ f (Submodule.Quotient.mk w)) hq
  have hK_ge_two : 2 ≤ finrank ℝ K := by
    have hsum := Submodule.finrank_quotient_add_finrank K
    rcases hBq_alt.even_finrank_of_injective hBq_inj (Module.finrank_self ℝ) with ⟨m, hm⟩
    have hpos : 0 < finrank ℝ K := by
      by_contra h0; exact hKne (Submodule.finrank_eq_zero.mp (by omega))
    omega
  let Φ : K →ₗ[ℝ] ℝ × ℝ :=
    ((TauCeti.SmoothForm.degreeOneEquiv S.tau x).toLinearMap.comp K.subtype).prod
      ((TauCeti.SmoothForm.degreeOneEquiv S.eta x).toLinearMap.comp K.subtype)
  have hΦ_app (v : K) : Φ v = (S.tau.val x ![v.val], S.eta.val x ![v.val]) := Prod.ext
    (TauCeti.SmoothForm.degreeOneEquiv_coe_apply S.tau x v.val)
    (TauCeti.SmoothForm.degreeOneEquiv_coe_apply S.eta x v.val)
  have hΦ_inj : Injective Φ := (injective_iff_map_eq_zero Φ).2 fun v hv ↦ Subtype.ext <| by
    rw [hΦ_app] at hv; exact ((isAlmostCocontact_iff_ker hn S.tau S.eta).1 S.nondegenerate x).2
      v.val (congrArg Prod.fst hv) (congrArg Prod.snd hv) fun w _ _ ↦ (hKm v.val).mp v.property w
  have hdim_eq : finrank ℝ K = finrank ℝ (ℝ × ℝ) := by
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    have hprod : finrank ℝ (ℝ × ℝ) = 2 := by simp
    omega
  have hΦ_surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hΦ_inj
  obtain ⟨rτ, hrτ⟩ := hΦ_surj (1, 0); obtain ⟨rη, hrη⟩ := hΦ_surj (0, 1)
  rw [hΦ_app] at hrτ hrη
  exact ⟨⟨rτ.val, congrArg Prod.fst hrτ, congrArg Prod.snd hrτ, (hKm rτ.val).mp rτ.property⟩,
    ⟨rη.val, congrArg Prod.fst hrη, congrArg Prod.snd hrη, (hKm rη.val).mp rη.property⟩⟩

private theorem reebVectorsAt_spec [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    (S.tau.val x ![S.reebTauAt x] = 1 ∧ S.eta.val x ![S.reebTauAt x] = 0 ∧
        ∀ w, (TauCeti.mextDerivₗ I 1 S.eta).val x ![S.reebTauAt x, w] = 0) ∧
      (S.tau.val x ![S.reebEtaAt x] = 0 ∧ S.eta.val x ![S.reebEtaAt x] = 1 ∧
        ∀ w, (TauCeti.mextDerivₗ I 1 S.eta).val x ![S.reebEtaAt x, w] = 0) := by
  obtain ⟨⟨rτ, hτ₁, hτ₂, hτ₃⟩, ⟨rη, hη₁, hη₂, hη₃⟩⟩ := S.exists_reebVectorsAt hn x
  have hRτ : S.reebTauAt x = rτ := S.injective_flatAt hn x <| by
    ext w; rw [S.flatAt_reebTauAt hn x, TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
      flatAt_apply, hτ₁, hτ₂, hτ₃ w, one_mul, zero_mul, add_zero, add_zero]
  have hRη : S.reebEtaAt x = rη := S.injective_flatAt hn x <| by
    ext w; rw [S.flatAt_reebEtaAt hn x, TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec,
      flatAt_apply, hη₁, hη₂, hη₃ w, zero_mul, one_mul, zero_add, zero_add]
  exact ⟨hRτ ▸ ⟨hτ₁, hτ₂, hτ₃⟩, hRη ▸ ⟨hη₁, hη₂, hη₃⟩⟩

private theorem eval_swap_eq_zero {x : M} {v w : TangentSpace I x}
    (h : TauCeti.mextDeriv S.eta.val x ![v, w] = 0) :
    TauCeti.mextDeriv S.eta.val x ![w, v] = 0 := by
  have hswap := ((TauCeti.mextDerivₗ I 1 S.eta).val x).map_swap ![w, v] Fin.zero_ne_one
  have hvec : (![w, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, w] := by ext i; fin_cases i <;> rfl
  change (TauCeti.mextDerivₗ I 1 S.eta).val x (![w, v] ∘ Equiv.swap (0 : Fin 2) 1) =
    -(TauCeti.mextDerivₗ I 1 S.eta).val x ![w, v] at hswap
  rw [TauCeti.mextDerivₗ_apply, hvec, h] at hswap
  exact neg_eq_zero.mp hswap.symm

/-- `τ(R^τ) = 1` at every point. -/
@[simp] theorem tau_reebTauAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    S.tau.val x ![S.reebTauAt x] = 1 := (S.reebVectorsAt_spec hn x).1.1

/-- `η(R^τ) = 0` at every point. -/
@[simp] theorem eta_reebTauAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    S.eta.val x ![S.reebTauAt x] = 0 := (S.reebVectorsAt_spec hn x).1.2.1

/-- `ι_{R^τ} dη = 0` at every point. -/
@[simp] theorem mextDeriv_eta_reebTauAt_left [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 2) (x : M) (w : TangentSpace I x) :
    TauCeti.mextDeriv S.eta.val x ![S.reebTauAt x, w] = 0 := by
  have h := (S.reebVectorsAt_spec hn x).1.2.2 w
  rwa [TauCeti.mextDerivₗ_apply] at h

/-- Skew-symmetric counterpart `dη_x(w, R^τ(x)) = 0`. -/
@[simp] theorem mextDeriv_eta_reebTauAt_right [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 2) (x : M) (w : TangentSpace I x) :
    TauCeti.mextDeriv S.eta.val x ![w, S.reebTauAt x] = 0 :=
  S.eval_swap_eq_zero (S.mextDeriv_eta_reebTauAt_left hn x w)

/-- `τ(R^η) = 0` at every point. -/
@[simp] theorem tau_reebEtaAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    S.tau.val x ![S.reebEtaAt x] = 0 := (S.reebVectorsAt_spec hn x).2.1

/-- `η(R^η) = 1` at every point. -/
@[simp] theorem eta_reebEtaAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    S.eta.val x ![S.reebEtaAt x] = 1 := (S.reebVectorsAt_spec hn x).2.2.1

/-- `ι_{R^η} dη = 0` at every point. -/
@[simp] theorem mextDeriv_eta_reebEtaAt_left [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 2) (x : M) (w : TangentSpace I x) :
    TauCeti.mextDeriv S.eta.val x ![S.reebEtaAt x, w] = 0 := by
  have h := (S.reebVectorsAt_spec hn x).2.2.2 w
  rwa [TauCeti.mextDerivₗ_apply] at h

/-- Skew-symmetric counterpart `dη_x(w, R^η(x)) = 0`. -/
@[simp] theorem mextDeriv_eta_reebEtaAt_right [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 2) (x : M) (w : TangentSpace I x) :
    TauCeti.mextDeriv S.eta.val x ![w, S.reebEtaAt x] = 0 :=
  S.eval_swap_eq_zero (S.mextDeriv_eta_reebEtaAt_left hn x w)

/-- **Uniqueness of `R^τ`**: `v = R^τ(x)` iff `τ_x(v) = 1`, `η_x(v) = 0`, and `ι_v dη_x = 0`. -/
theorem eq_reebTauAt_iff [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2)
    {x : M} {v : TangentSpace I x} :
    v = S.reebTauAt x ↔ S.tau.val x ![v] = 1 ∧ S.eta.val x ![v] = 0 ∧
      ∀ w : TangentSpace I x, (TauCeti.mextDerivₗ I 1 S.eta).val x ![v, w] = 0 := by
  refine ⟨by rintro rfl; exact (S.reebVectorsAt_spec hn x).1, fun ⟨hτ, hη, hd⟩ ↦ ?_⟩
  apply S.injective_flatAt hn x; ext w; rw [flatAt_apply, hτ, hη, hd w, one_mul, zero_mul,
    add_zero, add_zero, S.flatAt_reebTauAt hn x, TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- **Uniqueness of `R^η`**: `v = R^η(x)` iff `τ_x(v) = 0`, `η_x(v) = 1`, and `ι_v dη_x = 0`. -/
theorem eq_reebEtaAt_iff [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2)
    {x : M} {v : TangentSpace I x} :
    v = S.reebEtaAt x ↔ S.tau.val x ![v] = 0 ∧ S.eta.val x ![v] = 1 ∧
      ∀ w : TangentSpace I x, (TauCeti.mextDerivₗ I 1 S.eta).val x ![v, w] = 0 := by
  refine ⟨by rintro rfl; exact (S.reebVectorsAt_spec hn x).2, fun ⟨hτ, hη, hd⟩ ↦ ?_⟩
  apply S.injective_flatAt hn x; ext w; rw [flatAt_apply, hτ, hη, hd w, zero_mul, one_mul,
    zero_add, zero_add, S.flatAt_reebEtaAt hn x, TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- The first Reeb vector field `R^τ` vanishes nowhere. -/
theorem reebTauAt_ne_zero [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    S.reebTauAt x ≠ 0 := fun h0 ↦ zero_ne_one <| by
  have h1 := S.tau_reebTauAt hn x
  rwa [h0, ← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, map_zero] at h1

/-- The second Reeb vector field `R^η` vanishes nowhere. -/
theorem reebEtaAt_ne_zero [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    S.reebEtaAt x ≠ 0 := fun h0 ↦ zero_ne_one <| by
  have h1 := S.eta_reebEtaAt hn x
  rwa [h0, ← TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, map_zero] at h1

/-- The two Reeb vectors `R^τ(x)` and `R^η(x)` are distinct at every point. -/
theorem reebTauAt_ne_reebEtaAt [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    S.reebTauAt x ≠ S.reebEtaAt x := fun h ↦ zero_ne_one <| by
  have h1 := S.tau_reebTauAt hn x; rwa [h, S.tau_reebEtaAt hn x] at h1

/-- At every point `x ∈ M`, `T_x M = (ker τ_x ⊓ ker η_x) ⊕ span {R^τ(x), R^η(x)}`. -/
theorem isCompl_ker_inf_span_reeb [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    IsCompl (S.tau.kerDistribution x ⊓ S.eta.kerDistribution x)
      (Submodule.span ℝ {S.reebTauAt x, S.reebEtaAt x}) := by
  have eval_lin (a b : ℝ) (φ : TauCeti.SmoothForm I M ℝ 1) :
      φ.val x ![a • S.reebTauAt x + b • S.reebEtaAt x] =
        a * φ.val x ![S.reebTauAt x] + b * φ.val x ![S.reebEtaAt x] := by
    rw [oneForm_add, oneForm_smul, oneForm_smul]
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]; constructor
  · rw [Submodule.eq_bot_iff]; rintro v hv
    rw [Submodule.mem_inf, Submodule.mem_inf, TauCeti.SmoothForm.mem_kerDistribution,
      TauCeti.SmoothForm.mem_kerDistribution, Submodule.mem_span_pair] at hv
    rcases hv with ⟨⟨hτ, hη⟩, a, b, rfl⟩
    rw [eval_lin, S.tau_reebTauAt hn x, S.tau_reebEtaAt hn x, mul_one, mul_zero, add_zero] at hτ
    rw [eval_lin, S.eta_reebTauAt hn x, S.eta_reebEtaAt hn x, mul_zero, mul_one, zero_add] at hη
    rw [hτ, hη, zero_smul, zero_smul, add_zero]
  · rw [eq_top_iff]; intro v _; rw [Submodule.mem_sup]
    let c₁ := S.tau.val x ![v]; let c₂ := S.eta.val x ![v]
    refine ⟨v - (c₁ • S.reebTauAt x + c₂ • S.reebEtaAt x), ?_,
      c₁ • S.reebTauAt x + c₂ • S.reebEtaAt x, Submodule.mem_span_pair.mpr ⟨c₁, c₂, rfl⟩,
      sub_add_cancel _ _⟩
    rw [Submodule.mem_inf, TauCeti.SmoothForm.mem_kerDistribution,
      TauCeti.SmoothForm.mem_kerDistribution]
    refine ⟨?_, ?_⟩ <;> (rw [oneForm_sub, eval_lin]; simp [c₁, c₂, S.tau_reebTauAt hn x,
      S.tau_reebEtaAt hn x, S.eta_reebTauAt hn x, S.eta_reebEtaAt hn x])

omit S in
private theorem interior_one_eq_one {φ : TauCeti.SmoothForm I M ℝ 1}
    {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} (h : ∀ x, φ.val x ![X x] = 1) :
    φ.interior X = TauCeti.SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯) := by
  ext x v; have hv : Matrix.vecCons (X x) v = ![X x] := by ext i; fin_cases i; rfl
  rw [TauCeti.SmoothForm.interior_apply, hv, h x, TauCeti.SmoothForm.coe_ofFunction,
    TauCeti.RoughForm.ofFunction_apply]; rfl

omit S in
private theorem interior_one_eq_zero {φ : TauCeti.SmoothForm I M ℝ 1}
    {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} (h : ∀ x, φ.val x ![X x] = 0) :
    φ.interior X = 0 := by
  ext x v; have hv : Matrix.vecCons (X x) v = ![X x] := by ext i; fin_cases i; rfl
  rw [TauCeti.SmoothForm.interior_apply, hv, h x]; rfl

omit S in
private theorem interior_mextDeriv_eq_zero {φ : TauCeti.SmoothForm I M ℝ 1}
    {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯}
    (h : ∀ x w, TauCeti.mextDeriv φ.val x ![X x, w] = 0) :
    (TauCeti.mextDerivₗ I 1 φ).interior X = 0 := by
  ext x v; have hv : Matrix.vecCons (X x) v = ![X x, v 0] := by ext i; fin_cases i <;> rfl
  rw [TauCeti.SmoothForm.interior_apply, hv, TauCeti.mextDerivₗ_apply, h x (v 0)]; rfl

section SmoothSections

variable [IsManifold I ∞ M]

/-- The musical flat map as a smooth section of `Hom(TM, T*M)`. -/
def flatSection : Cₛ^∞⟮I; E →L[ℝ] (E →L[ℝ] ℝ),
    fun x : M ↦ TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯ where
  toFun := S.flatAt
  contMDiff_toFun := by
    let fSum : Cₛ^∞⟮I; E →L[ℝ] (E →L[ℝ] ℝ),
        fun x : M ↦ TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)⟯ :=
      ⟨S.tau.contactFlat, S.tau.contMDiff_contactFlat⟩ +
        ⟨S.eta.contactFlat, S.eta.contMDiff_contactFlat⟩
    have hsum : S.flatAt = ⇑fSum := by
      ext x v w; have hτ0 : TauCeti.mextDeriv S.tau.val x = 0 := by
        rw [(TauCeti.SmoothForm.isClosed_def _).1 S.closed_tau, Pi.zero_apply]
      simp [fSum, flatAt_apply, TauCeti.SmoothForm.contactFlat_apply, TauCeti.mextDerivₗ_apply,
        hτ0]; ring
    rw [hsum]; exact fSum.contMDiff

/-- Pointwise evaluation of `flatSection`. -/
@[simp] theorem flatSection_apply (x : M) : S.flatSection x = S.flatAt x := by rfl

/-- The musical flat map on smooth vector fields, `X ↦ τ(X) τ + ι_X dη + η(X) η`. -/
def flat (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) : TauCeti.SmoothForm I M ℝ 1 :=
  (TauCeti.SmoothForm.evalVectorField S.tau X) • S.tau +
    TauCeti.SmoothTwoForm.interiorₗ (TauCeti.mextDerivₗ I 1 S.eta) X +
    (TauCeti.SmoothForm.evalVectorField S.eta X) • S.eta

/-- Pointwise evaluation of `S.flat X`. -/
@[simp] theorem flat_apply (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (x : M)
    (w : Fin 1 → TangentSpace I x) : (S.flat X).val x w = S.flatAt x (X x) (w 0) := by
  have hw : w = ![w 0] := by ext i; fin_cases i; rfl
  rw [hw]; change ((TauCeti.SmoothForm.evalVectorField S.tau X) • S.tau).val x ![w 0] +
    (TauCeti.SmoothTwoForm.interiorₗ (TauCeti.mextDerivₗ I 1 S.eta) X).val x ![w 0] +
    ((TauCeti.SmoothForm.evalVectorField S.eta X) • S.eta).val x ![w 0] = S.flatAt x (X x) (w 0)
  simp only [TauCeti.SmoothTwoForm.coe_interiorₗ, TauCeti.RoughForm.interior_apply,
    TauCeti.SmoothForm.smul_contMDiffMap_apply, TauCeti.SmoothForm.evalVectorField_apply,
    TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul, flatAt_apply]

/-- As a covector field, `S.flat X` evaluates pointwise as `S.flatAt x (X x)`. -/
@[simp] theorem degreeOneEquiv_flat (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (x : M) :
    TauCeti.SmoothForm.degreeOneEquiv (S.flat X) x = S.flatAt x (X x) := by
  ext w; rw [TauCeti.SmoothForm.degreeOneEquiv_apply_apply_vec, flat_apply]; rfl

/-- The musical sharp map on smooth `1`-forms, `α ↦ ♯ α`. -/
def sharp [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2)
    (α : TauCeti.SmoothForm I M ℝ 1) : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ where
  toFun x := S.sharpAt x (TauCeti.SmoothForm.degreeOneEquiv α x)
  contMDiff_toFun :=
    (S.flatSection.contMDiff.clm_bundle_inverse (S.isInvertible_flatAt hn)).clm_bundle_apply
      (TauCeti.SmoothForm.degreeOneEquiv α).contMDiff

/-- Pointwise evaluation of `S.sharp hn α`. -/
@[simp] theorem sharp_apply [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2)
    (α : TauCeti.SmoothForm I M ℝ 1) (x : M) :
    S.sharp hn α x = S.sharpAt x (TauCeti.SmoothForm.degreeOneEquiv α x) := by rfl

/-- The cocontact musical isomorphism `S.flatEquiv : Γ(TM) ≃ₗ[ℝ] Ω¹(M)`. -/
def flatEquiv [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) :
    Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ ≃ₗ[ℝ] TauCeti.SmoothForm I M ℝ 1 where
  toFun := S.flat
  invFun := S.sharp hn
  map_add' _ _ := TauCeti.SmoothForm.degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ by
    simp only [map_add, degreeOneEquiv_flat, ContMDiffSection.coe_add, Pi.add_apply]
  map_smul' _ _ := TauCeti.SmoothForm.degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ by
    simp only [map_smul, degreeOneEquiv_flat, ContMDiffSection.coe_smul, Pi.smul_apply,
      RingHom.id_apply]
  left_inv _ := ContMDiffSection.ext fun x ↦ by
    simp only [sharp_apply, degreeOneEquiv_flat, S.sharpAt_flatAt hn]
  right_inv _ := TauCeti.SmoothForm.degreeOneEquiv.injective <| ContMDiffSection.ext fun x ↦ by
    rw [degreeOneEquiv_flat]; exact S.flatAt_sharpAt hn x _

/-- Forward evaluation of `S.flatEquiv hn`. -/
@[simp] theorem flatEquiv_apply [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) : S.flatEquiv hn X = S.flat X := by rfl

/-- Inverse evaluation of `S.flatEquiv hn`. -/
@[simp] theorem flatEquiv_symm_apply [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2)
    (α : TauCeti.SmoothForm I M ℝ 1) : (S.flatEquiv hn).symm α = S.sharp hn α := by rfl

/-- The **first Reeb vector field** `R^τ = ♯(τ)` as a smooth vector field on `M`. -/
def reebTau [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) :
    Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := S.sharp hn S.tau

/-- The **second Reeb vector field** `R^η = ♯(η)` as a smooth vector field on `M`. -/
def reebEta [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) :
    Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := S.sharp hn S.eta

/-- Pointwise evaluation of `S.reebTau hn`. -/
@[simp] theorem reebTau_apply [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    S.reebTau hn x = S.reebTauAt x := by rfl

/-- Pointwise evaluation of `S.reebEta hn`. -/
@[simp] theorem reebEta_apply [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) (x : M) :
    S.reebEta hn x = S.reebEtaAt x := by rfl

/-- `L_{R^τ} τ = 0`. -/
@[simp] theorem lieDeriv_reebTau_tau [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) :
    TauCeti.SmoothForm.lieDeriv (S.reebTau hn) S.tau = 0 := by
  rw [TauCeti.SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_tau,
    interior_one_eq_one (S.tau_reebTauAt hn), ← TauCeti.SmoothForm.extDerivDerivation_apply,
    Derivation.map_one_eq_zero]

/-- `L_{R^τ} η = 0`. -/
@[simp] theorem lieDeriv_reebTau_eta [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) :
    TauCeti.SmoothForm.lieDeriv (S.reebTau hn) S.eta = 0 := by
  rw [TauCeti.SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
    interior_mextDeriv_eq_zero (S.mextDeriv_eta_reebTauAt_left hn),
    interior_one_eq_zero (S.eta_reebTauAt hn), map_zero, add_zero]

/-- `L_{R^τ} dη = 0`. -/
@[simp] theorem lieDeriv_reebTau_mextDeriv_eta [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 2) :
    TauCeti.SmoothForm.lieDeriv (S.reebTau hn) (TauCeti.mextDerivₗ I 1 S.eta) = 0 := by
  rw [← TauCeti.SmoothForm.mextDerivₗ_lieDeriv, S.lieDeriv_reebTau_eta hn, map_zero]

/-- `L_{R^η} τ = 0`. -/
@[simp] theorem lieDeriv_reebEta_tau [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) :
    TauCeti.SmoothForm.lieDeriv (S.reebEta hn) S.tau = 0 := by
  rw [TauCeti.SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed _ S.closed_tau,
    interior_one_eq_zero (S.tau_reebEtaAt hn), map_zero]

/-- `L_{R^η} η = 0`. -/
@[simp] theorem lieDeriv_reebEta_eta [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2) :
    TauCeti.SmoothForm.lieDeriv (S.reebEta hn) S.eta = 0 := by
  rw [TauCeti.SmoothForm.lieDeriv_eq_interior_mextDeriv_add,
    interior_mextDeriv_eq_zero (S.mextDeriv_eta_reebEtaAt_left hn),
    interior_one_eq_one (S.eta_reebEtaAt hn), ← TauCeti.SmoothForm.extDerivDerivation_apply,
    Derivation.map_one_eq_zero, zero_add]

/-- `L_{R^η} dη = 0`. -/
@[simp] theorem lieDeriv_reebEta_mextDeriv_eta [FiniteDimensional ℝ E]
    (hn : finrank ℝ E = 2 * n + 2) :
    TauCeti.SmoothForm.lieDeriv (S.reebEta hn) (TauCeti.mextDerivₗ I 1 S.eta) = 0 := by
  rw [← TauCeti.SmoothForm.mextDerivₗ_lieDeriv, S.lieDeriv_reebEta_eta hn, map_zero]

/-- **Commutation of the two Reeb vector fields**: `[R^τ, R^η] = 0`. -/
theorem mlieBracket_reebTau_reebEta [FiniteDimensional ℝ E] (hn : finrank ℝ E = 2 * n + 2)
    (x : M) : VectorField.mlieBracket I (S.reebTau hn) (S.reebEta hn) x = 0 := by
  let B := (TauCeti.LieAlgebroid.tangent I M).bracket (S.reebTau hn) (S.reebEta hn)
  have hBτ : S.tau.interior B = 0 := by
    have h := TauCeti.SmoothForm.lieDeriv_interior (S.reebTau hn) (S.reebEta hn) S.tau
    rw [interior_one_eq_zero (S.tau_reebEtaAt hn), S.lieDeriv_reebTau_tau hn, map_zero,
      TauCeti.SmoothForm.interior_zero, add_zero] at h; exact h.symm
  have hBη : S.eta.interior B = 0 := by
    have h := TauCeti.SmoothForm.lieDeriv_interior (S.reebTau hn) (S.reebEta hn) S.eta
    have hL1 : TauCeti.SmoothForm.lieDeriv (S.reebTau hn)
        (TauCeti.SmoothForm.ofFunction (1 : C^∞⟮I, M; ℝ⟯)) = 0 := by
      rw [TauCeti.SmoothForm.lieDeriv_zero_eq_interior_mextDeriv,
        ← TauCeti.SmoothForm.extDerivDerivation_apply, Derivation.map_one_eq_zero,
        TauCeti.SmoothForm.interior_zero]
    rw [interior_one_eq_one (S.eta_reebEtaAt hn), hL1, S.lieDeriv_reebTau_eta hn,
      TauCeti.SmoothForm.interior_zero, add_zero] at h; exact h.symm
  have hBdη : (TauCeti.mextDerivₗ I 1 S.eta).interior B = 0 := by
    have h := TauCeti.SmoothForm.lieDeriv_interior (S.reebTau hn) (S.reebEta hn)
      (TauCeti.mextDerivₗ I 1 S.eta)
    rw [interior_mextDeriv_eq_zero (S.mextDeriv_eta_reebEtaAt_left hn),
      S.lieDeriv_reebTau_mextDeriv_eta hn, map_zero, TauCeti.SmoothForm.interior_zero,
      add_zero] at h; exact h.symm
  rw [← TauCeti.LieAlgebroid.tangent_bracket_apply]; change B x = 0
  apply S.injective_flatAt hn x; ext w
  have h1 : S.tau.val x ![B x] = 0 := by
    simpa [TauCeti.SmoothForm.interior_apply] using congrArg (fun φ ↦ φ.val x 0) hBτ
  have h2 : S.eta.val x ![B x] = 0 := by
    simpa [TauCeti.SmoothForm.interior_apply] using congrArg (fun φ ↦ φ.val x 0) hBη
  have h3 : (TauCeti.mextDerivₗ I 1 S.eta).val x ![B x, w] = 0 := by
    simpa [TauCeti.SmoothForm.interior_apply] using congrArg (fun φ ↦ φ.val x ![w]) hBdη
  rw [flatAt_apply, h1, h2, h3, zero_mul, zero_mul, add_zero, add_zero, map_zero, zero_apply]

end SmoothSections

end CocontactStructure

section Constructions

section ProdHelpers

variable {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

private theorem wedgePow_mextDeriv_eq_zero_of_mpullback [FiniteDimensional ℝ E']
    (f : M → M') (hf : ContMDiff I I' ∞ f) {n : ℕ} (hdim : finrank ℝ E' < 2 * (n + 1))
    (σ : TauCeti.SmoothForm I' M' ℝ 2) {η : TauCeti.SmoothForm I M ℝ 1}
    (hη : TauCeti.mextDerivₗ I 1 η = TauCeti.SmoothForm.mpullback f hf σ) :
    (TauCeti.mextDerivₗ I 1 η).wedgePow (n + 1) = 0 := by
  have hmp : ∀ m : ℕ, TauCeti.SmoothForm.mpullback f hf (σ.wedgePow m) =
      (TauCeti.SmoothForm.mpullback f hf σ).wedgePow m := fun m ↦ by
    induction m with
    | zero => ext x v; simp [TauCeti.SmoothForm.wedgePow_apply]
    | succ m ih => rw [TauCeti.SmoothForm.wedgePow_succ, TauCeti.SmoothForm.wedgePow_succ,
        TauCeti.SmoothForm.mpullback_wedge, ih]
  rw [hη, ← hmp, TauCeti.SmoothForm.eq_zero_of_finrank_lt hdim (σ.wedgePow (n + 1)), map_zero]

private theorem mpullback_fst_single (φ : TauCeti.SmoothForm I M ℝ 1) (p : M × M')
    (v : TangentSpace (I.prod I') p) :
    (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst φ).val p ![v] =
      φ.val p.1 ![(TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := I') p v).1] := by
  rw [TauCeti.SmoothForm.mpullback_fst_apply]; congr 1; ext i; fin_cases i; rfl

private theorem mpullback_snd_single (φ : TauCeti.SmoothForm I' M' ℝ 1) (p : M × M')
    (v : TangentSpace (I.prod I') p) :
    (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd φ).val p ![v] =
      φ.val p.2 ![(TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := I') p v).2] := by
  rw [TauCeti.SmoothForm.mpullback_snd_apply]; congr 1; ext i; fin_cases i; rfl

private theorem mpullback_fst_realLineCoordForm_symm (p : ℝ × M') (t : ℝ)
    (v : TangentSpace I' p.2) :
    (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst
        TauCeti.SmoothForm.realLineCoordForm).val p
      ![(TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I') p).symm (t, v)] = t := by
  rw [mpullback_fst_single, ContinuousLinearEquiv.apply_symm_apply,
    TauCeti.SmoothForm.realLineCoordForm_apply]; rfl

private theorem mextDeriv_mpullback_snd_apply (φ : TauCeti.SmoothForm I' M' ℝ 1) (p : M × M')
    (v w : TangentSpace (I.prod I') p) :
    (TauCeti.mextDerivₗ (I.prod I') 1
        (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd φ)).val p ![v, w] =
      (TauCeti.mextDerivₗ I' 1 φ).val p.2
        ![(TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := I') p v).2,
          (TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := I') p w).2] := by
  have h := TauCeti.SmoothForm.eval₂_mpullback_snd (TauCeti.mextDerivₗ I' 1 φ) p v w
  rwa [← TauCeti.SmoothForm.mextDerivₗ_mpullback, TauCeti.SmoothBundleForm.eval₂_apply,
    TauCeti.SmoothBundleForm.eval₂_apply] at h

private theorem contactization_symm_apply (Θ : TauCeti.SmoothForm I M ℝ 1) (p : M × ℝ)
    (v : TangentSpace I p.1) (z : ℝ) :
    Θ.contactization.val p
      ![(TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p).symm (v, z)] =
      z - Θ.val p.1 ![v] := by
  rw [TauCeti.SmoothForm.contactization_apply, ContinuousLinearEquiv.apply_symm_apply,
    NormedSpace.fromTangentSpace_apply]

private theorem mextDeriv_contactization_apply (Θ : TauCeti.SmoothForm I M ℝ 1) (p : M × ℝ)
    (v w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    (TauCeti.mextDerivₗ (I.prod 𝓘(ℝ)) 1 Θ.contactization).val p ![v, w] =
      (-TauCeti.mextDerivₗ I 1 Θ).val p.1
        ![(TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p v).1,
          (TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p w).1] := by
  have h := TauCeti.SmoothForm.eval₂_mextDerivₗ_contactization Θ p v w
  rwa [TauCeti.SmoothBundleForm.eval₂_apply, TauCeti.SmoothBundleForm.eval₂_apply] at h

end ProdHelpers

section OfContact

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]

/-- **Product characterization of almost cocontact and contact forms**: on `ℝ × N`,
`(pr₁^* dt, pr₂^* η)` is almost cocontact iff `η` is a contact form on `N`. -/
theorem isAlmostCocontact_prod_iff_isContactForm {n : ℕ} (hn : finrank ℝ E' = 2 * n + 1)
    (η : TauCeti.SmoothForm J N ℝ 1) :
    IsAlmostCocontact
        (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst TauCeti.SmoothForm.realLineCoordForm)
        (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd η) n ↔
      η.IsContactForm := by
  have hdim : finrank ℝ (ℝ × E') = 2 * n + 2 := by simp [Module.finrank_prod, hn]; omega
  rw [isAlmostCocontact_iff_ker hdim, TauCeti.SmoothForm.isContactForm_iff]
  constructor
  · intro h x; obtain ⟨⟨_, vη, -, -, _, hvηη⟩, hnd⟩ := h (0, x)
    let e := TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) ((0 : ℝ), x)
    rw [mpullback_snd_single] at hvηη
    refine ⟨⟨(e vη).2, by rw [hvηη]; exact one_ne_zero⟩, fun v hv hvw ↦ ?_⟩
    have hv' : e.symm (0, v) = 0 := hnd (e.symm (0, v))
      (mpullback_fst_realLineCoordForm_symm (0, x) 0 v)
      (by rw [mpullback_snd_single, ContinuousLinearEquiv.apply_symm_apply]; exact hv)
      fun w _ hwη ↦ by
        rw [mpullback_snd_single] at hwη; rw [mextDeriv_mpullback_snd_apply,
          ContinuousLinearEquiv.apply_symm_apply, TauCeti.mextDerivₗ_apply]
        exact hvw (e w).2 hwη
    have h0 : (e (e.symm (0, v))).2 = (e 0).2 := congrArg (fun u ↦ (e u).2) hv'
    rwa [ContinuousLinearEquiv.apply_symm_apply, map_zero, Prod.snd_zero] at h0
  · intro hη p; let e := TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) p
    obtain ⟨r, hr⟩ := (hη p.2).1; let r₁ : TangentSpace J p.2 := (η.val p.2 ![r])⁻¹ • r
    have hr₁ : η.val p.2 ![r₁] = 1 := by rw [oneForm_smul, inv_mul_cancel₀ hr]
    refine ⟨⟨e.symm ((1 : ℝ), 0), e.symm (0, r₁), mpullback_fst_realLineCoordForm_symm p 1 0,
        (by rw [mpullback_snd_single, ContinuousLinearEquiv.apply_symm_apply]
            exact (η.val p.2).map_coord_zero 0 rfl),
        mpullback_fst_realLineCoordForm_symm p 0 r₁,
        (by rw [mpullback_snd_single, ContinuousLinearEquiv.apply_symm_apply, hr₁])⟩, ?_⟩
    intro v hvτ hvη hvw
    rw [mpullback_fst_single, TauCeti.SmoothForm.realLineCoordForm_apply] at hvτ
    rw [mpullback_snd_single] at hvη
    have hev2 : (e v).2 = 0 := (hη p.2).2 (e v).2 hvη fun w hw ↦ by
      have h0 := hvw (e.symm (0, w)) (mpullback_fst_realLineCoordForm_symm p 0 w)
        (by rw [mpullback_snd_single, ContinuousLinearEquiv.apply_symm_apply]; exact hw)
      rwa [mextDeriv_mpullback_snd_apply, ContinuousLinearEquiv.apply_symm_apply,
        TauCeti.mextDerivₗ_apply] at h0
    exact e.injective (by rw [map_zero]; exact Prod.ext hvτ hev2)

/-- `(ℝ × N, pr₁^* dt, pr₂^* η)` is almost cocontact iff the symplectization
`(ℝ × N, d(eᵗ pr₂^* η))` is symplectic. -/
theorem isAlmostCocontact_prod_iff_isSymplectic_symplectization {n : ℕ}
    (hn : finrank ℝ E' = 2 * n + 1) (η : TauCeti.SmoothForm J N ℝ 1) :
    IsAlmostCocontact
        (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst TauCeti.SmoothForm.realLineCoordForm)
        (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd η) n ↔
      TauCeti.SmoothTwoForm.IsSymplectic
        (TauCeti.mextDerivₗ (𝓘(ℝ).prod J) 1 η.symplectization) :=
  (isAlmostCocontact_prod_iff_isContactForm hn η).trans
    TauCeti.SmoothForm.isSymplectic_mextDerivₗ_symplectization_iff.symm

/-- **Cocontactization of a contact manifold**: on `ℝ × N`, for a contact form `η` on a
`(2n + 1)`-manifold `N`, `(pr₁^* dt, pr₂^* η)` is a cocontact structure of rank `n`. -/
def cocontactizationOfContact {n : ℕ} (hn : finrank ℝ E' = 2 * n + 1)
    {η : TauCeti.SmoothForm J N ℝ 1} (hη : η.IsContactForm) :
    CocontactStructure (𝓘(ℝ).prod J) (ℝ × N) n where
  tau := TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst TauCeti.SmoothForm.realLineCoordForm
  eta := TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd η
  closed_tau := TauCeti.SmoothForm.isClosed_realLineCoordForm.mpullback Prod.fst contMDiff_fst
  wedgePow_mextDeriv_eta := wedgePow_mextDeriv_eq_zero_of_mpullback Prod.snd contMDiff_snd
    (by omega) (TauCeti.mextDerivₗ J 1 η)
    (TauCeti.SmoothForm.mextDerivₗ_mpullback Prod.snd contMDiff_snd 1 η)
  nondegenerate := (isAlmostCocontact_prod_iff_isContactForm hn η).mpr hη

/-- The `τ` component of `cocontactizationOfContact` is `pr₁^* dt`. -/
@[simp] theorem cocontactizationOfContact_tau {n : ℕ} (hn : finrank ℝ E' = 2 * n + 1)
    {η : TauCeti.SmoothForm J N ℝ 1} (hη : η.IsContactForm) :
    (cocontactizationOfContact hn hη).tau = TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst
      TauCeti.SmoothForm.realLineCoordForm := by rfl

/-- The `η` component of `cocontactizationOfContact` is `pr₂^* η`. -/
@[simp] theorem cocontactizationOfContact_eta {n : ℕ} (hn : finrank ℝ E' = 2 * n + 1)
    {η : TauCeti.SmoothForm J N ℝ 1} (hη : η.IsContactForm) :
    (cocontactizationOfContact hn hη).eta =
      TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd η := by rfl

/-- For `cocontactizationOfContact`, `R^τ = ∂_t`. -/
@[simp] theorem cocontactizationOfContact_reebTauAt {n : ℕ} (hn : finrank ℝ E' = 2 * n + 1)
    {η : TauCeti.SmoothForm J N ℝ 1} (hη : η.IsContactForm) (p : ℝ × N) :
    (cocontactizationOfContact hn hη).reebTauAt p =
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) p).symm ((1 : ℝ), 0) := by
  refine Eq.symm <| ((cocontactizationOfContact hn hη).eq_reebTauAt_iff
      (by simp [Module.finrank_prod, hn]; omega)).2
    ⟨mpullback_fst_realLineCoordForm_symm p 1 0,
      (by rw [cocontactizationOfContact_eta, mpullback_snd_single,
          ContinuousLinearEquiv.apply_symm_apply]; exact (η.val p.2).map_coord_zero 0 rfl),
      fun w ↦ by rw [cocontactizationOfContact_eta, mextDeriv_mpullback_snd_apply,
        ContinuousLinearEquiv.apply_symm_apply,
        ((TauCeti.mextDerivₗ J 1 η).val p.2).map_coord_zero 0 rfl]⟩

/-- For `cocontactizationOfContact`, `R^η = (0, R_η)`. -/
@[simp] theorem cocontactizationOfContact_reebEtaAt {n : ℕ} (hn : finrank ℝ E' = 2 * n + 1)
    {η : TauCeti.SmoothForm J N ℝ 1} (hη : η.IsContactForm) (p : ℝ × N) :
    (cocontactizationOfContact hn hη).reebEtaAt p =
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) p).symm
        (0, η.reebVectorField p.2) := by
  refine Eq.symm <| ((cocontactizationOfContact hn hη).eq_reebEtaAt_iff
      (by simp [Module.finrank_prod, hn]; omega)).2
    ⟨mpullback_fst_realLineCoordForm_symm p 0 (η.reebVectorField p.2),
      (by rw [cocontactizationOfContact_eta, mpullback_snd_single,
          ContinuousLinearEquiv.apply_symm_apply]; exact hη.apply_reebVectorField p.2),
      fun w ↦ by rw [cocontactizationOfContact_eta, mextDeriv_mpullback_snd_apply,
        ContinuousLinearEquiv.apply_symm_apply, TauCeti.mextDerivₗ_apply,
        hη.mextDeriv_reebVectorField_left]⟩

end OfContact

section OfExactCosymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Cocontactization of an exact cosymplectic manifold**: on `M × ℝ`, given a cosymplectic
structure `(Ω, τ)` with `-dΘ = Ω`, `(pr₁^* τ, dz - pr₁^* Θ)` is a cocontact structure. -/
def cocontactizationOfExactCosymplectic {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n)
    {Θ : TauCeti.SmoothForm I M ℝ 1} (hΘ : -TauCeti.mextDerivₗ I 1 Θ = S.twoForm) :
    CocontactStructure (I.prod 𝓘(ℝ)) (M × ℝ) n where
  tau := TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst S.oneForm
  eta := Θ.contactization
  closed_tau := S.closed_oneForm.mpullback Prod.fst contMDiff_fst
  wedgePow_mextDeriv_eta := wedgePow_mextDeriv_eq_zero_of_mpullback Prod.fst contMDiff_fst
    (by omega) S.twoForm (by rw [TauCeti.SmoothForm.mextDerivₗ_contactization, hΘ])
  nondegenerate := by
    rw [isAlmostCocontact_iff_ker (by simp [Module.finrank_prod, hn])]; intro p
    let e := TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    have hnd := (CosymplecticGeometry.isAlmostCosymplectic_iff_ker hn S.twoForm S.oneForm).1
      S.nondegenerate p.1
    refine ⟨⟨e.symm (S.reebAt p.1, Θ.val p.1 ![S.reebAt p.1]), e.symm (0, (1 : ℝ)),
        (by rw [mpullback_fst_single, ContinuousLinearEquiv.apply_symm_apply]
            exact S.oneForm_reebAt hn p.1),
        (by rw [contactization_symm_apply, sub_self]),
        (by rw [mpullback_fst_single, ContinuousLinearEquiv.apply_symm_apply]
            exact (S.oneForm.val p.1).map_coord_zero 0 rfl),
        (by rw [contactization_symm_apply, (Θ.val p.1).map_coord_zero 0 rfl, sub_zero])⟩, ?_⟩
    intro v hvτ hvη hvw; rw [mpullback_fst_single] at hvτ
    rw [TauCeti.SmoothForm.contactization_apply, sub_eq_zero] at hvη
    have hev1 : (e v).1 = 0 := hnd.2 (e v).1 hvτ fun w hw ↦ by
      have h0 := hvw (e.symm (w, Θ.val p.1 ![w]))
        (by rw [mpullback_fst_single, ContinuousLinearEquiv.apply_symm_apply]; exact hw)
        (by rw [contactization_symm_apply, sub_self])
      rwa [mextDeriv_contactization_apply, ContinuousLinearEquiv.apply_symm_apply, hΘ] at h0
    have hev2 : (e v).2 = 0 := by
      rw [hev1, (Θ.val p.1).map_coord_zero 0 rfl] at hvη
      exact (NormedSpace.fromTangentSpace p.2).map_eq_zero_iff.1 hvη
    exact e.injective (by rw [map_zero]; exact Prod.ext hev1 hev2)

/-- The `τ` component of `cocontactizationOfExactCosymplectic` is `pr₁^* S.oneForm`. -/
@[simp] theorem cocontactizationOfExactCosymplectic_tau {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n)
    {Θ : TauCeti.SmoothForm I M ℝ 1} (hΘ : -TauCeti.mextDerivₗ I 1 Θ = S.twoForm) :
    (cocontactizationOfExactCosymplectic hn S hΘ).tau =
      TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst S.oneForm := by rfl

/-- The `η` component of `cocontactizationOfExactCosymplectic` is `Θ.contactization`. -/
@[simp] theorem cocontactizationOfExactCosymplectic_eta {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n)
    {Θ : TauCeti.SmoothForm I M ℝ 1} (hΘ : -TauCeti.mextDerivₗ I 1 Θ = S.twoForm) :
    (cocontactizationOfExactCosymplectic hn S hΘ).eta = Θ.contactization := by rfl

/-- For `cocontactizationOfExactCosymplectic`, `R^τ(x, z) = (R(x), Θ_x(R(x)))`. -/
@[simp] theorem cocontactizationOfExactCosymplectic_reebTauAt {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n)
    {Θ : TauCeti.SmoothForm I M ℝ 1} (hΘ : -TauCeti.mextDerivₗ I 1 Θ = S.twoForm) (p : M × ℝ) :
    (cocontactizationOfExactCosymplectic hn S hΘ).reebTauAt p =
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p).symm
        (S.reebAt p.1, Θ.val p.1 ![S.reebAt p.1]) := by
  refine Eq.symm <| ((cocontactizationOfExactCosymplectic hn S hΘ).eq_reebTauAt_iff
      (by simp [Module.finrank_prod, hn])).2
    ⟨(by rw [cocontactizationOfExactCosymplectic_tau, mpullback_fst_single,
          ContinuousLinearEquiv.apply_symm_apply]; exact S.oneForm_reebAt hn p.1),
      (by rw [cocontactizationOfExactCosymplectic_eta, contactization_symm_apply, sub_self]),
      fun w ↦ by rw [cocontactizationOfExactCosymplectic_eta, mextDeriv_contactization_apply,
        ContinuousLinearEquiv.apply_symm_apply, hΘ, S.twoForm_reebAt_left hn p.1]⟩

/-- For `cocontactizationOfExactCosymplectic`, `R^η(x, z) = (0, 1) = ∂_z`. -/
@[simp] theorem cocontactizationOfExactCosymplectic_reebEtaAt {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    (S : CosymplecticGeometry.CosymplecticStructure I M n)
    {Θ : TauCeti.SmoothForm I M ℝ 1} (hΘ : -TauCeti.mextDerivₗ I 1 Θ = S.twoForm) (p : M × ℝ) :
    (cocontactizationOfExactCosymplectic hn S hΘ).reebEtaAt p =
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p).symm (0, (1 : ℝ)) := by
  refine Eq.symm <| ((cocontactizationOfExactCosymplectic hn S hΘ).eq_reebEtaAt_iff
      (by simp [Module.finrank_prod, hn])).2
    ⟨(by rw [cocontactizationOfExactCosymplectic_tau, mpullback_fst_single,
          ContinuousLinearEquiv.apply_symm_apply]; exact (S.oneForm.val p.1).map_coord_zero 0 rfl),
      (by rw [cocontactizationOfExactCosymplectic_eta, contactization_symm_apply,
          (Θ.val p.1).map_coord_zero 0 rfl, sub_zero]),
      fun w ↦ by rw [cocontactizationOfExactCosymplectic_eta, mextDeriv_contactization_apply,
        ContinuousLinearEquiv.apply_symm_apply, hΘ, (S.twoForm.val p.1).map_coord_zero 0 rfl]⟩

end OfExactCosymplectic

section OfExactSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Cocontactization of an exact symplectic manifold**: on `ℝ × M × ℝ`, for an exact
symplectic manifold `(M, Ω = -dΘ)` of dimension `2n`, `(dt, dz - pr_M^* Θ)` is a cocontact
structure of rank `n`. -/
def cocontactizationOfExactSymplectic {n : ℕ} (hn : finrank ℝ E = 2 * n)
    {Θ : TauCeti.SmoothForm I M ℝ 1}
    (hΘ : TauCeti.SmoothTwoForm.IsNondegenerate (-TauCeti.mextDerivₗ I 1 Θ)) :
    CocontactStructure (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (ℝ × M × ℝ) n :=
  cocontactizationOfContact (by simp [Module.finrank_prod, hn])
    (TauCeti.SmoothForm.isContactForm_contactization_iff.mpr hΘ)

/-- The `τ` component of `cocontactizationOfExactSymplectic` is `pr₁^* dt`. -/
@[simp] theorem cocontactizationOfExactSymplectic_tau {n : ℕ} (hn : finrank ℝ E = 2 * n)
    {Θ : TauCeti.SmoothForm I M ℝ 1}
    (hΘ : TauCeti.SmoothTwoForm.IsNondegenerate (-TauCeti.mextDerivₗ I 1 Θ)) :
    (cocontactizationOfExactSymplectic hn hΘ).tau = TauCeti.SmoothForm.mpullback Prod.fst
      contMDiff_fst TauCeti.SmoothForm.realLineCoordForm := by rfl

/-- The `η` component of `cocontactizationOfExactSymplectic` is `pr₂^* Θ.contactization`. -/
@[simp] theorem cocontactizationOfExactSymplectic_eta {n : ℕ} (hn : finrank ℝ E = 2 * n)
    {Θ : TauCeti.SmoothForm I M ℝ 1}
    (hΘ : TauCeti.SmoothTwoForm.IsNondegenerate (-TauCeti.mextDerivₗ I 1 Θ)) :
    (cocontactizationOfExactSymplectic hn hΘ).eta =
      TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd Θ.contactization := by rfl

/-- For `cocontactizationOfExactSymplectic`, `R^τ = ∂_t`. -/
@[simp] theorem cocontactizationOfExactSymplectic_reebTauAt {n : ℕ} (hn : finrank ℝ E = 2 * n)
    {Θ : TauCeti.SmoothForm I M ℝ 1}
    (hΘ : TauCeti.SmoothTwoForm.IsNondegenerate (-TauCeti.mextDerivₗ I 1 Θ)) (p : ℝ × M × ℝ) :
    (cocontactizationOfExactSymplectic hn hΘ).reebTauAt p =
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I.prod 𝓘(ℝ)) p).symm
        ((1 : ℝ), 0) :=
  cocontactizationOfContact_reebTauAt _ _ p

/-- For `cocontactizationOfExactSymplectic`, `R^η = ∂_z`. -/
@[simp] theorem cocontactizationOfExactSymplectic_reebEtaAt {n : ℕ} (hn : finrank ℝ E = 2 * n)
    {Θ : TauCeti.SmoothForm I M ℝ 1}
    (hΘ : TauCeti.SmoothTwoForm.IsNondegenerate (-TauCeti.mextDerivₗ I 1 Θ)) (p : ℝ × M × ℝ) :
    (cocontactizationOfExactSymplectic hn hΘ).reebEtaAt p =
      (TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I.prod 𝓘(ℝ)) p).symm
        (0, (TauCeti.Manifold.tangentSpaceProdEquiv (I := I) (J := 𝓘(ℝ)) p.2).symm
          (0, (1 : ℝ))) := by
  rw [cocontactizationOfExactSymplectic, cocontactizationOfContact_reebEtaAt]; congr 2
  refine Eq.symm <|
    (TauCeti.SmoothForm.isContactForm_contactization_iff.mpr hΘ).eq_reebVectorField_iff.2
      ⟨(by rw [contactization_symm_apply, (Θ.val p.2.1).map_coord_zero 0 rfl, sub_zero]),
        fun w ↦ by rw [← TauCeti.mextDerivₗ_apply, mextDeriv_contactization_apply,
          ContinuousLinearEquiv.apply_symm_apply,
          ((-TauCeti.mextDerivₗ I 1 Θ).val p.2.1).map_coord_zero 0 rfl]⟩

end OfExactSymplectic

end Constructions

section DarbouxModel

/-- Standard cocontact Darboux space `ℝ × (Fin n → ℝ) × (Fin n → ℝ) × ℝ` with coordinates
`(t, q, p, z)`. -/
abbrev CocontactDarbouxSpace (n : ℕ) : Type := ℝ × (Fin n → ℝ) × (Fin n → ℝ) × ℝ

/-- Dimension `2n + 2` of `CocontactDarbouxSpace n`. -/
theorem finrank_cocontactDarbouxSpace (n : ℕ) :
    finrank ℝ (CocontactDarbouxSpace n) = 2 * n + 2 := by
  simp only [CocontactDarbouxSpace, Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin]; ring

/-- Standard Darboux `1`-form `τ = dt` on `CocontactDarbouxSpace n`. -/
def stdCocontactOneFormTau (n : ℕ) :
    TauCeti.SmoothForm (modelWithCornersSelf ℝ (CocontactDarbouxSpace n))
      (CocontactDarbouxSpace n) ℝ 1 :=
  TauCeti.SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (CocontactDarbouxSpace n)
    ℝ 0 (ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)))

/-- Coordinate evaluation of `stdCocontactOneFormTau`. -/
@[simp] theorem stdCocontactOneFormTau_apply (n : ℕ) (x : CocontactDarbouxSpace n)
    (v : Fin 1 → TangentSpace (modelWithCornersSelf ℝ (CocontactDarbouxSpace n)) x) :
    (stdCocontactOneFormTau n).val x v = (v 0).1 := by
  change (TauCeti.SmoothForm.const _).val x v = _; rw [TauCeti.SmoothForm.const_apply]; rfl

private def stdDarbouxDzCLM (n : ℕ) : CocontactDarbouxSpace n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp ((ContinuousLinearMap.snd ℝ (Fin n → ℝ)
    ((Fin n → ℝ) × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)))

private def stdDarbouxDqCLM (n : ℕ) (i : Fin n) : CocontactDarbouxSpace n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Fin n → ℝ)
    ((Fin n → ℝ) × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)))

private def stdDarbouxDpCLM (n : ℕ) (i : Fin n) : CocontactDarbouxSpace n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
    ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ) × ℝ))))

private def stdCocontactEtaFun (n : ℕ) (x : CocontactDarbouxSpace n) :
    CocontactDarbouxSpace n [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (CocontactDarbouxSpace n) ℝ (0 : Fin 1)
    (stdDarbouxDzCLM n - ∑ i : Fin n, (stdDarbouxDpCLM n i x) • stdDarbouxDqCLM n i)

private theorem contDiff_stdCocontactEtaFun (n : ℕ) : ContDiff ℝ ∞ (stdCocontactEtaFun n) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := CocontactDarbouxSpace n) (F := ℝ) (0 : Fin 1)).contDiff.comp <|
    contDiff_const.sub <| ContDiff.sum fun i _ ↦ (stdDarbouxDpCLM n i).contDiff.smul contDiff_const

/-- Standard Darboux `1`-form `η = dz - ∑ i p_i dq^i` on `CocontactDarbouxSpace n`. -/
def stdCocontactOneFormEta (n : ℕ) :
    TauCeti.SmoothForm (modelWithCornersSelf ℝ (CocontactDarbouxSpace n))
      (CocontactDarbouxSpace n) ℝ 1 :=
  ⟨stdCocontactEtaFun n,
    (TauCeti.isSmoothForm_modelSpace_iff.mpr (contDiff_stdCocontactEtaFun n)).mem_smoothBundleForms⟩

/-- Coordinate evaluation of `stdCocontactOneFormEta`. -/
@[simp] theorem stdCocontactOneFormEta_apply (n : ℕ) (x : CocontactDarbouxSpace n)
    (v : Fin 1 → TangentSpace (modelWithCornersSelf ℝ (CocontactDarbouxSpace n)) x) :
    (stdCocontactOneFormEta n).val x v = (v 0).2.2.2 - ∑ i : Fin n, x.2.2.1 i * (v 0).2.1 i := by
  let v₀ : Fin 1 → CocontactDarbouxSpace n := v
  change (stdDarbouxDzCLM n - ∑ i : Fin n, (stdDarbouxDpCLM n i x) • stdDarbouxDqCLM n i)
    (v₀ 0) = (v₀ 0).2.2.2 - ∑ i : Fin n, x.2.2.1 i * (v₀ 0).2.1 i
  simp only [stdDarbouxDzCLM, stdDarbouxDqCLM, stdDarbouxDpCLM, sub_apply, sum_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]; rfl

/-- Coordinate formula for `dη = ∑ i dq^i ∧ dp_i` on `CocontactDarbouxSpace n`. -/
@[simp] theorem mextDeriv_stdCocontactOneFormEta_apply (n : ℕ) (x : CocontactDarbouxSpace n)
    (v w : TangentSpace (modelWithCornersSelf ℝ (CocontactDarbouxSpace n)) x) :
    TauCeti.mextDeriv (stdCocontactOneFormEta n).val x ![v, w] =
      ∑ i : Fin n, (v.2.1 i * w.2.2.1 i - w.2.1 i * v.2.2.1 i) := by
  let v₀ : CocontactDarbouxSpace n := v; let w₀ : CocontactDarbouxSpace n := w
  have hm : TauCeti.mextDeriv (stdCocontactOneFormEta n).val x ![v₀, w₀] =
      extDeriv (stdCocontactEtaFun n) x ![v₀, w₀] :=
    congrArg (fun A : CocontactDarbouxSpace n [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![v₀, w₀])
      (TauCeti.mextDeriv_eq_extDeriv (stdCocontactOneFormEta n).val x)
  have hdiff : DifferentiableAt ℝ (stdCocontactEtaFun n) x :=
    (contDiff_stdCocontactEtaFun n).differentiable (by simp) x
  change TauCeti.mextDeriv (stdCocontactOneFormEta n).val x ![v₀, w₀] = _
  rw [hm, TauCeti.extDeriv_apply_pair_of_differentiableAt hdiff v₀ w₀]
  have hder (u z : CocontactDarbouxSpace n) :
      fderiv ℝ (fun y ↦ stdCocontactEtaFun n y (fun _ ↦ u)) x z =
        -∑ i : Fin n, z.2.2.1 i * u.2.1 i := by
    let L : CocontactDarbouxSpace n →L[ℝ] ℝ := -∑ i : Fin n, (u.2.1 i) • stdDarbouxDpCLM n i
    have hfun : (fun y ↦ stdCocontactEtaFun n y (fun _ ↦ u)) = (fun _ ↦ u.2.2.2) + ⇑L := by
      funext y; change (stdDarbouxDzCLM n - ∑ i : Fin n, (stdDarbouxDpCLM n i y) •
        stdDarbouxDqCLM n i) u = u.2.2.2 + L y
      simp [L, stdDarbouxDzCLM, stdDarbouxDqCLM, stdDarbouxDpCLM, mul_comm]; ring
    rw [hfun, ((hasFDerivAt_const u.2.2.2 x).add L.hasFDerivAt).fderiv, zero_add]
    simp [L, stdDarbouxDpCLM, mul_comm]
  rw [hder w₀ v₀, hder v₀ w₀, neg_sub_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Standard **Darboux cocontact structure** `(dt, dz - ∑ i p_i dq^i)` on
`ℝ × (Fin n → ℝ) × (Fin n → ℝ) × ℝ`. -/
def stdCocontact (n : ℕ) : CocontactStructure (modelWithCornersSelf ℝ (CocontactDarbouxSpace n))
    (CocontactDarbouxSpace n) n where
  tau := stdCocontactOneFormTau n
  eta := stdCocontactOneFormEta n
  closed_tau := TauCeti.SmoothForm.isClosed_const _
  wedgePow_mextDeriv_eta := by
    let prQP : CocontactDarbouxSpace n →L[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ _)).prod
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ _)))
    let ωQP : ((Fin n → ℝ) × (Fin n → ℝ)) [⋀^Fin 2]→L[ℝ] ℝ :=
      { toFun := fun v ↦ ∑ i : Fin n, ((v 0).1 i * (v 1).2 i - (v 1).1 i * (v 0).2 i)
        map_update_add' := fun v i _ _ ↦ by
          fin_cases i <;> simp [Finset.sum_add_distrib, add_mul, mul_add] <;> ring
        map_update_smul' := fun v i _ _ ↦ by
          fin_cases i <;> simp [smul_eq_mul, Finset.mul_sum, mul_sub, mul_left_comm, mul_assoc]
        map_eq_zero_of_eq' := fun v i j _ _ ↦ by fin_cases i <;> fin_cases j <;> simp_all [sub_self]
        cont := by fun_prop }
    have hpow : ωQP.wedgePow (n + 1) = 0 :=
      ContinuousAlternatingMap.eq_zero_of_finrank_lt (ωQP.wedgePow (n + 1))
        (by simp [Module.finrank_prod]; omega)
    have hηd : TauCeti.mextDerivₗ (modelWithCornersSelf ℝ (CocontactDarbouxSpace n)) 1
        (stdCocontactOneFormEta n) =
        TauCeti.SmoothForm.const (ωQP.compContinuousLinearMap prQP) := by
      ext x v; have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
      rw [hv, TauCeti.mextDerivₗ_apply, mextDeriv_stdCocontactOneFormEta_apply,
        TauCeti.SmoothForm.const_apply]; rfl
    rw [hηd]; ext x v
    have hconst : (TauCeti.SmoothForm.const (ωQP.compContinuousLinearMap prQP)).val x =
        ωQP.compContinuousLinearMap (prQP.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (E := CocontactDarbouxSpace n) x).toContinuousLinearMap) := by
      ext w; rw [TauCeti.SmoothForm.const_apply]; rfl
    rw [TauCeti.SmoothForm.wedgePow_apply, hconst,
      ← ContinuousAlternatingMap.wedgePow_compContinuousLinearMap, hpow,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]; rfl
  nondegenerate := by
    rw [isAlmostCocontact_iff_ker (finrank_cocontactDarbouxSpace n)]; intro x
    refine ⟨⟨((1, 0, 0, 0) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x),
        ((0, 0, 0, 1) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x),
        by simp, by simp, by simp, by simp⟩, ?_⟩
    intro v hvτ hvη hdη
    simp only [stdCocontactOneFormTau_apply, stdCocontactOneFormEta_apply] at hvτ hvη
    have hvq : (v : CocontactDarbouxSpace n).2.1 = 0 := by
      ext i; let wp : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x := (0, 0, Pi.single i 1, 0)
      have h0 := hdη wp (by simp [wp]) (by simp [wp])
      rw [TauCeti.mextDerivₗ_apply, mextDeriv_stdCocontactOneFormEta_apply] at h0
      simpa [wp, Pi.single_apply] using h0
    have hvp : (v : CocontactDarbouxSpace n).2.2.1 = 0 := by
      ext i; let wq : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x :=
        (0, Pi.single i 1, 0, x.2.2.1 i)
      have h0 := hdη wq (by simp [wq]) (by simp [wq, Pi.single_apply])
      rw [TauCeti.mextDerivₗ_apply, mextDeriv_stdCocontactOneFormEta_apply] at h0
      simpa [wq, Pi.single_apply] using h0
    have hvz : (v : CocontactDarbouxSpace n).2.2.2 = 0 := by simpa [hvq] using hvη
    exact Prod.ext hvτ (Prod.ext hvq (Prod.ext hvp hvz))

/-- The `τ` component of `stdCocontact` is `stdCocontactOneFormTau`. -/
@[simp] theorem stdCocontact_tau (n : ℕ) : (stdCocontact n).tau = stdCocontactOneFormTau n := by rfl

/-- The `η` component of `stdCocontact` is `stdCocontactOneFormEta`. -/
@[simp] theorem stdCocontact_eta (n : ℕ) : (stdCocontact n).eta = stdCocontactOneFormEta n := by rfl

/-- On `CocontactDarbouxSpace n`, the first Reeb vector field is `∂_t = (1, 0, 0, 0)`. -/
@[simp] theorem stdCocontact_reebTauAt (n : ℕ) (x : CocontactDarbouxSpace n) :
    (stdCocontact n).reebTauAt x =
      ((1, 0, 0, 0) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x) := by
  let bt : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x := (1, 0, 0, 0)
  change (stdCocontact n).reebTauAt x = bt
  refine Eq.symm <| ((stdCocontact n).eq_reebTauAt_iff (finrank_cocontactDarbouxSpace n)).2
    ⟨by simp [bt], by simp [bt], fun w ↦ by
      rw [stdCocontact_eta, TauCeti.mextDerivₗ_apply, mextDeriv_stdCocontactOneFormEta_apply]
      simp [bt]⟩

/-- On `CocontactDarbouxSpace n`, the second Reeb vector field is `∂_z = (0, 0, 0, 1)`. -/
@[simp] theorem stdCocontact_reebEtaAt (n : ℕ) (x : CocontactDarbouxSpace n) :
    (stdCocontact n).reebEtaAt x =
      ((0, 0, 0, 1) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x) := by
  let bz : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x := (0, 0, 0, 1)
  change (stdCocontact n).reebEtaAt x = bz
  refine Eq.symm <| ((stdCocontact n).eq_reebEtaAt_iff (finrank_cocontactDarbouxSpace n)).2
    ⟨by simp [bz], by simp [bz], fun w ↦ by
      rw [stdCocontact_eta, TauCeti.mextDerivₗ_apply, mextDeriv_stdCocontactOneFormEta_apply]
      simp [bz]⟩

/-- Coordinate formula for the musical flat map `♭^{cc}` on `CocontactDarbouxSpace n`. -/
theorem stdCocontact_flatAt_apply (n : ℕ) (x : CocontactDarbouxSpace n)
    (v w : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x) :
    (stdCocontact n).flatAt x v w =
      v.1 * w.1 + ∑ i : Fin n, (v.2.1 i * w.2.2.1 i - w.2.1 i * v.2.2.1 i) +
        (v.2.2.2 - ∑ i : Fin n, x.2.2.1 i * v.2.1 i) *
          (w.2.2.2 - ∑ i : Fin n, x.2.2.1 i * w.2.1 i) := by
  rw [(stdCocontact n).flatAt_apply]; simp

/-- Coordinate formula for the musical sharp map `♯^{cc}` on `CocontactDarbouxSpace n`:
`♯^{cc}(u dt + α_i dq^i + α^i dp_i + ζ dz) = (u, α^i, -(α_i + p_i ζ), ζ + ∑ p_i α^i)`. -/
theorem stdCocontact_sharpAt_apply (n : ℕ) (x : CocontactDarbouxSpace n)
    (α : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x →L[ℝ] ℝ) :
    (stdCocontact n).sharpAt x α =
      ((α ((1, 0, 0, 0) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x),
        fun i : Fin n ↦
          α ((0, 0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x),
        fun i : Fin n ↦
          -(α ((0, Pi.single i 1, 0, 0) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x) +
            x.2.2.1 i * α ((0, 0, 0, 1) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x)),
        α ((0, 0, 0, 1) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x) +
          ∑ i : Fin n, x.2.2.1 i *
            α ((0, 0, Pi.single i 1, 0) : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x)) :
        TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x) := by
  let bt : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x := (1, 0, 0, 0)
  let bq : Fin n → TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x := fun i ↦ (0, Pi.single i 1, 0, 0)
  let bp : Fin n → TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x := fun i ↦ (0, 0, Pi.single i 1, 0)
  let bz : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x := (0, 0, 0, 1)
  let vS : TangentSpace 𝓘(ℝ, CocontactDarbouxSpace n) x :=
    (α bt, fun i ↦ α (bp i), fun i ↦ -(α (bq i) + x.2.2.1 i * α bz),
      α bz + ∑ i : Fin n, x.2.2.1 i * α (bp i))
  change (stdCocontact n).sharpAt x α = vS
  apply (stdCocontact n).injective_flatAt (finrank_cocontactDarbouxSpace n) x
  rw [(stdCocontact n).flatAt_sharpAt (finrank_cocontactDarbouxSpace n) x]; ext w
  let w₀ : CocontactDarbouxSpace n := w
  have hw_split : w = w₀.1 • bt + (∑ i : Fin n, w₀.2.1 i • bq i) +
      (∑ i : Fin n, w₀.2.2.1 i • bp i) + w₀.2.2.2 • bz := by
    change w₀ = ((w₀.1 • ((1 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ), (0 : ℝ)) :
        CocontactDarbouxSpace n) +
      (∑ i : Fin n, w₀.2.1 i • ((0 : ℝ), Pi.single i 1, (0 : Fin n → ℝ), (0 : ℝ)) :
        CocontactDarbouxSpace n) +
      (∑ i : Fin n, w₀.2.2.1 i • ((0 : ℝ), (0 : Fin n → ℝ), Pi.single i 1, (0 : ℝ)) :
        CocontactDarbouxSpace n) +
      w₀.2.2.2 • ((0 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ), (1 : ℝ)))
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
  have hlin : α w = w₀.1 * α bt + (∑ i : Fin n, w₀.2.1 i * α (bq i)) +
      (∑ i : Fin n, w₀.2.2.1 i * α (bp i)) + w₀.2.2.2 * α bz := by
    rw [hw_split]; simp only [map_add, map_sum, map_smul, smul_eq_mul]
  rw [stdCocontact_flatAt_apply, hlin]
  have hη : (vS.2.2.2 - ∑ i : Fin n, x.2.2.1 i * vS.2.1 i) = α bz := by
    change (α bz + ∑ i : Fin n, x.2.2.1 i * α (bp i)) -
      ∑ i : Fin n, x.2.2.1 i * α (bp i) = α bz; ring
  rw [hη]
  have hsum : ∑ i : Fin n, (vS.2.1 i * w₀.2.2.1 i - w₀.2.1 i * vS.2.2.1 i) =
      (∑ i : Fin n, w₀.2.2.1 i * α (bp i)) + (∑ i : Fin n, w₀.2.1 i * α (bq i)) +
        α bz * ∑ i : Fin n, x.2.2.1 i * w₀.2.1 i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp [vS]; ring
  change w₀.1 * α bt + _ + _ + _ = α bt * w₀.1 + _ + _
  rw [hsum]; ring

end DarbouxModel

end CocontactGeometry
