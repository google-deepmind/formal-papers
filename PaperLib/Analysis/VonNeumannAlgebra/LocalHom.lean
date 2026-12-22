module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.RCLike
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Basic

import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Local Homomorphisms and Spectral Step Approximation on Von Neumann Algebras

This module develops two closely linked tools for concrete von Neumann algebras
`M : VonNeumannAlgebra H`:

1. **Algebraic multiplicativity on commuting idempotents:** any $\mathbb{C}$-linear map
   `T : A →ₗ[ℂ] B` between complex algebras (not necessarily unital or continuous) that preserves
   idempotents — in particular any linear local homomorphism — preserves products of orthogonal
   idempotents and hence preserves products of arbitrary commuting idempotents.
2. **Borel spectral projections and step-function approximation:** for every normal element `a : M`
   of a concrete von Neumann algebra, its Borel spectral projections
   `VonNeumannAlgebra.normalSpectralProj a B hB` live in `M`. When `a` is self-adjoint, the real
   Borel spectral projections `ContinuousLinearMap.spectralProj` from
   `PaperLib.Analysis.Spectral.LebesgueDecomposition.RCLike` coincide with the complex spectral
   PVM pulled back along `Complex.re`, yield `VonNeumannAlgebra.selfAdjointSpectralProj a ha B hB`
   in `M`, and approximate `a` within any $\varepsilon > 0$ in operator norm both by a finite real
   linear combination of mutually orthogonal real Borel spectral projections in `M` and by a finite
   real linear combination of closed-interval spectral projections. Consequently,
   `Submodule.span ℂ {p : M | IsStarProjection p}` is norm-dense in `M`.
3. **Pop's local homomorphism theorem and Jordan consequences:** every bounded linear local
   homomorphism from a commutative concrete von Neumann algebra `M` into a complex normed algebra
   `B` is multiplicative (Pop 2004, Proposition 1.4). Without assuming commutativity of `M`, every
   bounded linear local homomorphism `T : M →L[ℂ] B` preserves squares (`T (a * a) = T a * T a`),
   and every (not a priori bounded) linear local $*$-homomorphism from `M` into a complex
   $C^*$-algebra `B` is automatically contractive, continuous, $*$-preserving, and a Jordan
   $*$-homomorphism.

## Main declarations

* `LinearMap.map_mul_of_idempotent_orthogonal`, `LinearMap.map_mul_of_idempotent_commute`:
  idempotent-preserving $\mathbb{C}$-linear maps preserve products of orthogonal and commuting
  idempotents.
* `ContinuousLinearMap.spectralProj_eq_realSpectralPVM_proj`,
  `VonNeumannAlgebra.selfAdjointSpectralProj_mem`, `VonNeumannAlgebra.selfAdjointSpectralProj`,
  `VonNeumannAlgebra.normalSpectralProj_mem`, `VonNeumannAlgebra.normalSpectralProj`,
  `VonNeumannAlgebra.normalSpectralProj_preimage_re_eq_selfAdjointSpectralProj`:
  equivalence between real Borel spectral projections `ContinuousLinearMap.spectralProj` and
  complex Borel spectral projections pulled back via `Complex.re`, together with membership in `M`
  and the general normal specialization `normalSpectralProj`.
* `VonNeumannAlgebra.exists_step_approx_of_isSelfAdjoint`,
  `VonNeumannAlgebra.exists_closed_interval_step_approx_of_isSelfAdjoint`,
  `VonNeumannAlgebra.dense_span_starProjection`:
  norm approximation of self-adjoint elements by orthogonal spectral step sums and
  closed-interval spectral step sums, and norm-density of the linear span of $*$-projections.
* `VonNeumannAlgebra.pop_localHom_mul_of_comm`: Pop's theorem that a bounded linear local
  homomorphism from a commutative concrete von Neumann algebra is multiplicative.
* `VonNeumannAlgebra.localHom_map_sq`: every bounded linear local homomorphism from a concrete
  von Neumann algebra preserves squares.
* `VonNeumannAlgebra.localStarHom_isJordanStarHom`: every linear local $*$-homomorphism from a
  concrete von Neumann algebra into a non-unital $C^*$-algebra is contractive, continuous,
  $*$-preserving, and square-preserving.

## References

* Antonio M. Peralta, *A note on 2-local representations of C$^*$-algebras*, arXiv:1312.6850
  (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open Filter Topology TauCeti
open scoped ComplexStarModule InnerProductSpace

/-! ### Section 1: Algebraic Multiplicativity on Commuting Idempotents -/

namespace LinearMap

section Idempotents

variable {A B : Type*} [NonUnitalRing A] [Module ℂ A] [NonUnitalRing B] [Module ℂ B]

private lemma mul_eq_zero_of_idempotent_add {e f : B} (he : e * e = e) (hf : f * f = f)
    (hef : (e + f) * (e + f) = e + f) : e * f = 0 ∧ f * e = 0 := by
  have hsum : e * f + f * e = 0 := by
    have h1 : e * e + f * e + (e * f + f * f) = e + f := by
      simpa only [add_mul, mul_add] using hef
    rw [he, hf] at h1
    have h2 : (e + f) + (e * f + f * e) = (e + f) + 0 := by
      calc (e + f) + (e * f + f * e)
          = e + f * e + (e * f + f) := by abel
        _ = e + f := h1
        _ = (e + f) + 0 := (add_zero _).symm
    exact add_left_cancel h2
  have hleft : e * f * e = -(e * f) := by
    have h1 : e * (e * f + f * e) = 0 := by rw [hsum, mul_zero]
    rw [mul_add, ← mul_assoc, he, ← mul_assoc] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hright : e * f * e = -(f * e) := by
    have h1 : (e * f + f * e) * e = 0 := by rw [hsum, zero_mul]
    rw [add_mul, mul_assoc f e e, he] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hcomm : e * f = f * e := neg_injective (hleft.symm.trans hright)
  have htwo : (2 : ℂ) • (e * f) = 0 := by
    rw [two_smul, ← hsum, hcomm]
  have hef0 : e * f = 0 := by
    have h := congrArg ((2 : ℂ)⁻¹ • ·) htwo
    simpa [smul_smul] using h
  exact ⟨hef0, hcomm.symm.trans hef0⟩

/-- A $\mathbb{C}$-linear map sending idempotents to idempotents sends orthogonal idempotents to
orthogonal idempotents. -/
theorem map_mul_of_idempotent_orthogonal (T : A →ₗ[ℂ] B)
    (hidem : ∀ p : A, p * p = p → T p * T p = T p)
    {p q : A} (hp : p * p = p) (hq : q * q = q) (hpq : p * q = 0) (hqp : q * p = 0) :
    T p * T q = 0 ∧ T q * T p = 0 := by
  have hpq_idem : (p + q) * (p + q) = p + q := by
    rw [add_mul, mul_add, mul_add, hp, hq, hpq, hqp, add_zero, zero_add]
  have hTsum : (T p + T q) * (T p + T q) = T p + T q := by
    rw [← map_add, hidem (p + q) hpq_idem]
  exact mul_eq_zero_of_idempotent_add (hidem p hp) (hidem q hq) hTsum

/-- A $\mathbb{C}$-linear map sending idempotents to idempotents is multiplicative on any pair of
commuting idempotents. -/
theorem map_mul_of_idempotent_commute (T : A →ₗ[ℂ] B)
    (hidem : ∀ p : A, p * p = p → T p * T p = T p)
    {p q : A} (hp : p * p = p) (hq : q * q = q) (hcomm : p * q = q * p) :
    T (p * q) = T p * T q := by
  let r : A := p * q
  let p' : A := p - r
  let q' : A := q - r
  have hr : r * r = r := by
    calc r * r = p * (q * p) * q := by simp only [r, mul_assoc]
      _ = p * (p * q) * q := by rw [← hcomm]
      _ = (p * p) * (q * q) := by simp only [mul_assoc]
      _ = r := by rw [hp, hq]
  have hpr : p * r = r := by simp only [r, ← mul_assoc, hp]
  have hrp : r * p = r := by
    calc r * p = p * (q * p) := by simp only [r, mul_assoc]
      _ = p * (p * q) := by rw [← hcomm]
      _ = r := by rw [← mul_assoc, hp]
  have hqr : q * r = r := by
    calc q * r = (q * p) * q := by simp only [r, mul_assoc]
      _ = (p * q) * q := by rw [← hcomm]
      _ = r := by rw [mul_assoc, hq]
  have hrq : r * q = r := by simp only [r, mul_assoc, hq]
  have hp' : p' * p' = p' := by
    simp only [p', sub_mul, mul_sub, hp, hpr, hrp, hr, sub_self, sub_zero]
  have hq' : q' * q' = q' := by
    simp only [q', sub_mul, mul_sub, hq, hqr, hrq, hr, sub_self, sub_zero]
  have hrp' : r * p' = 0 := by simp only [p', mul_sub, hrp, hr, sub_self]
  have hp'r : p' * r = 0 := by simp only [p', sub_mul, hpr, hr, sub_self]
  have hrq' : r * q' = 0 := by simp only [q', mul_sub, hrq, hr, sub_self]
  have hq'r : q' * r = 0 := by simp only [q', sub_mul, hqr, hr, sub_self]
  have hp'q' : p' * q' = 0 := by
    simp only [p', q', sub_mul, mul_sub, hrq, hpr, hr, sub_self, sub_zero]
    exact sub_self r
  have hq'p' : q' * p' = 0 := by
    simp only [p', q', sub_mul, mul_sub, hqr, hrp, hr, sub_self, sub_zero]
    rw [← hcomm]
    exact sub_self r
  have h1 := (T.map_mul_of_idempotent_orthogonal hidem hr hp' hrp' hp'r).2
  have h2 := (T.map_mul_of_idempotent_orthogonal hidem hr hq' hrq' hq'r).1
  have h3 := (T.map_mul_of_idempotent_orthogonal hidem hp' hq' hp'q' hq'p').1
  have hp_eq : p = r + p' := by simp only [p', add_sub_cancel]
  have hq_eq : q = r + q' := by simp only [q', add_sub_cancel]
  calc T (p * q) = T r := rfl
    _ = T r * T r := (hidem r hr).symm
    _ = T r * T r + T r * T q' + (T p' * T r + T p' * T q') := by
      rw [h1, h2, h3, add_zero, zero_add, add_zero]
    _ = (T r + T p') * (T r + T q') := by rw [add_mul, mul_add, mul_add]
    _ = T (r + p') * T (r + q') := by rw [map_add, map_add]
    _ = T p * T q := by rw [← hp_eq, ← hq_eq]

/-- A $\mathbb{C}$-linear local homomorphism sends every idempotent to an idempotent. -/
theorem map_idempotent_of_localHom
    (T : A →ₗ[ℂ] B) (hloc : ∀ a : A, ∃ Φ : A →ₙₐ[ℂ] B, T a = Φ a) {p : A} (hp : p * p = p) :
    T p * T p = T p := by
  obtain ⟨Φ, hΦ⟩ := hloc p
  rw [hΦ, ← map_mul, hp]

end Idempotents

end LinearMap

/-! ### Section 2: Spectral Projections and Step Approximation in Concrete Von Neumann Algebras -/

namespace ContinuousLinearMap

section SpectralBridge

open scoped ComplexInnerProductSpace

private lemma spectralDiagMeasure_eq_realSpectralPVM_diag
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (ψ : H) :
    A.spectralDiagMeasure hA ψ = (A.realSpectralPVM hA).diag ψ := by
  let _ : IsStarNormal A := hA.isStarNormal
  refine MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have h1 := ContinuousLinearMap.re_inner_cfc_eq_integral_spectralDiagMeasure A hA
    f.continuous.continuousOn ψ
  have hκ : Measurable (fun z : spectrum ℂ A ↦ (z : ℂ).re) :=
    Complex.continuous_re.measurable.comp measurable_subtypeVal
  have hC : ∫ t : ℝ, (f t : ℂ) ∂((A.realSpectralPVM hA).diag ψ) =
      ⟪ψ, cfc (fun x : ℝ ↦ f x) A ψ⟫_ℂ := by
    rw [A.realSpectralPVM_diag hA ψ]
    change ∫ t : ℝ, (Complex.ofReal ∘ f) t ∂(MeasureTheory.Measure.map _ _) = _
    rw [MeasureTheory.integral_map hκ.aemeasurable
      (Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable]
    have hfℂ : ContinuousOn (fun z : ℂ ↦ (f z.re : ℂ)) (spectrum ℂ A) :=
      (Complex.continuous_ofReal.comp (f.continuous.comp Complex.continuous_re)).continuousOn
    have hint := A.integral_diagMeasure_eq_inner_cfc ψ (fun z : ℂ ↦ (f z.re : ℂ)) hfℂ
    rw [cfc_real_eq_complex (a := A) f hA, ← hint]
    rfl
  have hint_ℂ : MeasureTheory.Integrable (fun t : ℝ ↦ (f t : ℂ))
      ((A.realSpectralPVM hA).diag ψ) := by
    refine MeasureTheory.Integrable.of_bound
      (Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable ‖f‖ ?_
    filter_upwards with t
    simpa [Complex.norm_real, Real.norm_eq_abs] using f.norm_coe_le_norm t
  have hre := Complex.reCLM.integral_comp_comm hint_ℂ
  rw [hC] at hre
  have hre' : (⟪ψ, cfc (fun x : ℝ ↦ f x) A ψ⟫_ℂ).re =
      ∫ x : ℝ, f x ∂((A.realSpectralPVM hA).diag ψ) := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre.symm
  exact h1.symm.trans hre'

/-- For a bounded self-adjoint operator `A : H →L[ℂ] H`, the canonical real Borel spectral
projection `ContinuousLinearMap.spectralProj A hA B hB` agrees with the complex spectral PVM
applied to the `Complex.re`-preimage of `B` on `spectrum ℂ A`. -/
theorem spectralProj_eq_realSpectralPVM_proj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (B : Set ℝ) (hB : MeasurableSet B) :
    let _ : IsStarNormal A := hA.isStarNormal
    A.spectralProj hA B hB =
      A.spectralPVM.proj ((fun z : spectrum ℂ A ↦ (z : ℂ).re) ⁻¹' B)
        (hB.preimage (Complex.continuous_re.comp continuous_subtypeVal).measurable) := by
  let _ : IsStarNormal A := hA.isStarNormal
  have hPsa : IsSelfAdjoint (A.spectralProj hA B hB) :=
    ContinuousLinearMap.isSelfAdjoint_spectralProj A hA B hB
  have hPid : A.spectralProj hA B hB * A.spectralProj hA B hB = A.spectralProj hA B hB :=
    ContinuousLinearMap.spectralProj_idem A hA B hB
  have hPVM : A.spectralProj hA B hB = (A.realSpectralPVM hA).proj B hB := by
    refine ContinuousLinearMap.eq_of_diagonal _ _ fun ψ ↦ ?_
    have hdiag := spectralDiagMeasure_eq_realSpectralPVM_diag A hA ψ
    have hL : ⟪ψ, A.spectralProj hA B hB ψ⟫_ℂ =
        (((A.spectralDiagMeasure hA ψ) B).toReal : ℂ) := by
      have hp : (A.spectralProj hA B hB) ((A.spectralProj hA B hB) ψ) =
          A.spectralProj hA B hB ψ :=
        ContinuousLinearMap.ext_iff.mp hPid ψ
      calc ⟪ψ, A.spectralProj hA B hB ψ⟫_ℂ
          = ⟪ψ, A.spectralProj hA B hB (A.spectralProj hA B hB ψ)⟫_ℂ := by rw [hp]
        _ = ⟪ContinuousLinearMap.adjoint (A.spectralProj hA B hB) ψ,
              A.spectralProj hA B hB ψ⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪A.spectralProj hA B hB ψ, A.spectralProj hA B hB ψ⟫_ℂ := by
            rw [hPsa.adjoint_eq]
        _ = (((A.spectralDiagMeasure hA ψ) B).toReal : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
            norm_cast
            rw [ContinuousLinearMap.norm_spectralProj_apply_sq, MeasureTheory.Measure.real_def]
            rfl
    have hR : ⟪ψ, (A.realSpectralPVM hA).proj B hB ψ⟫_ℂ =
        ((((A.realSpectralPVM hA).diag ψ) B).toReal : ℂ) :=
      (A.realSpectralPVM hA).inner_proj B hB ψ
    rw [hL, hR, hdiag]
  exact hPVM.trans (A.realSpectralPVM_proj hA B hB)

end SpectralBridge

end ContinuousLinearMap

namespace VonNeumannAlgebra

section SpectralApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every Borel spectral projection of a normal element `a : M` belongs to `M`. -/
theorem normalSpectralProj_mem {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] (B : Set (spectrum ℂ (a : H →L[ℂ] H)))
    (hB : MeasurableSet B) :
    (a : H →L[ℂ] H).spectralPVM.proj B hB ∈ M := by
  have hmem : (a : H →L[ℂ] H).spectralPVM.proj B hB ∈ M.commutant.commutant := by
    rw [mem_commutant_iff]
    intro y hy
    exact (((a : H →L[ℂ] H).forall_commute_spectralPVM_proj_iff y).mpr
      (mem_commutant_iff.mp hy (a : H →L[ℂ] H) a.property).symm B hB).eq
  simpa only [M.commutant_commutant] using hmem

/-- The Borel spectral projection `P_a(B)` of a normal element `a : M` over a Borel subset
`B ⊆ spectrum ℂ (a : H →L[ℂ] H)`, viewed as an element of `M`. (Unlike
`ContinuousLinearMap.spectralProj`, which acts on real Borel sets for self-adjoint operators,
`normalSpectralProj` handles arbitrary normal elements and complex spectral Borel sets.) -/
noncomputable def normalSpectralProj {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] (B : Set (spectrum ℂ (a : H →L[ℂ] H)))
    (hB : MeasurableSet B) : M :=
  ⟨(a : H →L[ℂ] H).spectralPVM.proj B hB, normalSpectralProj_mem a B hB⟩

/-- Definitional unfolding of `VonNeumannAlgebra.normalSpectralProj`. -/
theorem normalSpectralProj_def {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] (B : Set (spectrum ℂ (a : H →L[ℂ] H)))
    (hB : MeasurableSet B) :
    ((normalSpectralProj a B hB : M) : H →L[ℂ] H) = (a : H →L[ℂ] H).spectralPVM.proj B hB := rfl

/-- Coercion of `VonNeumannAlgebra.normalSpectralProj a B hB` to `H →L[ℂ] H`. -/
@[simp]
theorem coe_normalSpectralProj {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] (B : Set (spectrum ℂ (a : H →L[ℂ] H)))
    (hB : MeasurableSet B) :
    ((normalSpectralProj a B hB : M) : H →L[ℂ] H) = (a : H →L[ℂ] H).spectralPVM.proj B hB := rfl

/-- Every Borel spectral projection `VonNeumannAlgebra.normalSpectralProj a B hB` is a
$*$-projection in `M`. -/
@[simp]
theorem isStarProjection_normalSpectralProj {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] (B : Set (spectrum ℂ (a : H →L[ℂ] H)))
    (hB : MeasurableSet B) :
    IsStarProjection (normalSpectralProj a B hB) := by
  have h := (a : H →L[ℂ] H).spectralPVM.isStarProjection_proj B hB
  exact ⟨Subtype.ext h.isIdempotentElem.eq, Subtype.ext h.isSelfAdjoint.star_eq⟩

/-- Spectral projections of disjoint Borel subsets have zero product in `M`. -/
theorem normalSpectralProj_mul_eq_zero_of_disjoint {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] {B C : Set (spectrum ℂ (a : H →L[ℂ] H))}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hd : Disjoint B C) :
    normalSpectralProj a B hB * normalSpectralProj a C hC = 0 := by
  apply Subtype.ext
  exact (a : H →L[ℂ] H).spectralPVM.proj_mul_eq_zero_of_disjoint hB hC hd

/-- Every real Borel spectral projection `ContinuousLinearMap.spectralProj` of a self-adjoint
element `a : M` belongs to `M`. -/
theorem selfAdjointSpectralProj_mem {M : VonNeumannAlgebra H} (a : M)
    (ha : IsSelfAdjoint a) (B : Set ℝ) (hB : MeasurableSet B) :
    ContinuousLinearMap.spectralProj (a : H →L[ℂ] H) (congrArg Subtype.val ha.star_eq) B hB ∈
      M := by
  have ha_coe : IsSelfAdjoint (a : H →L[ℂ] H) := congrArg Subtype.val ha.star_eq
  let _ : IsStarNormal (a : H →L[ℂ] H) := ha_coe.isStarNormal
  rw [ContinuousLinearMap.spectralProj_eq_realSpectralPVM_proj (a : H →L[ℂ] H) ha_coe B hB]
  exact normalSpectralProj_mem a ((fun z : spectrum ℂ (a : H →L[ℂ] H) ↦ (z : ℂ).re) ⁻¹' B)
    (hB.preimage (Complex.continuous_re.comp continuous_subtypeVal).measurable)

/-- The real Borel spectral projection `ContinuousLinearMap.spectralProj` of a self-adjoint element
`a : M` over a real Borel set `B : Set ℝ`, lifted into `M`. -/
noncomputable def selfAdjointSpectralProj {M : VonNeumannAlgebra H} (a : M)
    (ha : IsSelfAdjoint a) (B : Set ℝ) (hB : MeasurableSet B) : M :=
  ⟨ContinuousLinearMap.spectralProj (a : H →L[ℂ] H) (congrArg Subtype.val ha.star_eq) B hB,
    selfAdjointSpectralProj_mem a ha B hB⟩

/-- Definitional unfolding of `VonNeumannAlgebra.selfAdjointSpectralProj`. -/
theorem selfAdjointSpectralProj_def {M : VonNeumannAlgebra H} (a : M)
    (ha : IsSelfAdjoint a) (B : Set ℝ) (hB : MeasurableSet B) :
    ((selfAdjointSpectralProj a ha B hB : M) : H →L[ℂ] H) =
      ContinuousLinearMap.spectralProj (a : H →L[ℂ] H) (congrArg Subtype.val ha.star_eq) B hB :=
  rfl

/-- Coercion of `VonNeumannAlgebra.selfAdjointSpectralProj a ha B hB` to `H →L[ℂ] H`. -/
@[simp]
theorem coe_selfAdjointSpectralProj {M : VonNeumannAlgebra H} (a : M)
    (ha : IsSelfAdjoint a) (B : Set ℝ) (hB : MeasurableSet B) :
    ((selfAdjointSpectralProj a ha B hB : M) : H →L[ℂ] H) =
      ContinuousLinearMap.spectralProj (a : H →L[ℂ] H) (congrArg Subtype.val ha.star_eq) B hB :=
  rfl

/-- Every real Borel spectral projection `VonNeumannAlgebra.selfAdjointSpectralProj a ha B hB` is
a $*$-projection in `M`. -/
@[simp]
theorem isStarProjection_selfAdjointSpectralProj {M : VonNeumannAlgebra H} (a : M)
    (ha : IsSelfAdjoint a) (B : Set ℝ) (hB : MeasurableSet B) :
    IsStarProjection (selfAdjointSpectralProj a ha B hB) := by
  have ha_coe : IsSelfAdjoint (a : H →L[ℂ] H) := congrArg Subtype.val ha.star_eq
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · exact ContinuousLinearMap.spectralProj_idem (a : H →L[ℂ] H) ha_coe B hB
  · exact (ContinuousLinearMap.isSelfAdjoint_spectralProj (a : H →L[ℂ] H) ha_coe B hB).star_eq

/-- Real Borel spectral projections of disjoint real Borel subsets have zero product in `M`. -/
theorem selfAdjointSpectralProj_mul_eq_zero_of_disjoint {M : VonNeumannAlgebra H} (a : M)
    (ha : IsSelfAdjoint a) {B C : Set ℝ}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hd : Disjoint B C) :
    selfAdjointSpectralProj a ha B hB * selfAdjointSpectralProj a ha C hC = 0 := by
  apply Subtype.ext
  have ha_coe : IsSelfAdjoint (a : H →L[ℂ] H) := congrArg Subtype.val ha.star_eq
  change ContinuousLinearMap.spectralProj (a : H →L[ℂ] H) ha_coe B hB *
      ContinuousLinearMap.spectralProj (a : H →L[ℂ] H) ha_coe C hC = 0
  rw [ContinuousLinearMap.spectralProj_inter]
  simp only [hd.inter_eq]
  exact ContinuousLinearMap.spectralProj_empty (a : H →L[ℂ] H) ha_coe

/-- For a self-adjoint element `a : M` and Borel set `B : Set ℝ`, pulling `B` back along
`Complex.re` under `normalSpectralProj` coincides in `M` with `selfAdjointSpectralProj`. -/
theorem normalSpectralProj_preimage_re_eq_selfAdjointSpectralProj
    {M : VonNeumannAlgebra H} (a : M) (ha : IsSelfAdjoint a) (B : Set ℝ)
    (hB : MeasurableSet B) :
    let ha_coe : IsSelfAdjoint (a : H →L[ℂ] H) := congrArg Subtype.val ha.star_eq
    let _ : IsStarNormal (a : H →L[ℂ] H) := ha_coe.isStarNormal
    normalSpectralProj a ((fun z : spectrum ℂ (a : H →L[ℂ] H) ↦ (z : ℂ).re) ⁻¹' B)
      (hB.preimage (Complex.continuous_re.comp continuous_subtypeVal).measurable) =
      selfAdjointSpectralProj a ha B hB := by
  have ha_coe : IsSelfAdjoint (a : H →L[ℂ] H) := congrArg Subtype.val ha.star_eq
  let _ : IsStarNormal (a : H →L[ℂ] H) := ha_coe.isStarNormal
  apply Subtype.ext
  exact (ContinuousLinearMap.spectralProj_eq_realSpectralPVM_proj
    (a : H →L[ℂ] H) ha_coe B hB).symm

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `VonNeumannAlgebra.normalSpectralProj_mem`. -/
theorem spectralProj_mem {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] (B : Set (spectrum ℂ (a : H →L[ℂ] H)))
    (hB : MeasurableSet B) :
    (a : H →L[ℂ] H).spectralPVM.proj B hB ∈ M :=
  normalSpectralProj_mem a B hB

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility forwarding alias for `VonNeumannAlgebra.normalSpectralProj`. -/
noncomputable abbrev spectralProj {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] (B : Set (spectrum ℂ (a : H →L[ℂ] H)))
    (hB : MeasurableSet B) : M :=
  normalSpectralProj a B hB

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `VonNeumannAlgebra.normalSpectralProj_def`. -/
theorem spectralProj_def {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] (B : Set (spectrum ℂ (a : H →L[ℂ] H)))
    (hB : MeasurableSet B) :
    ((spectralProj a B hB : M) : H →L[ℂ] H) = (a : H →L[ℂ] H).spectralPVM.proj B hB :=
  normalSpectralProj_def a B hB

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `VonNeumannAlgebra.coe_normalSpectralProj`. -/
theorem coe_spectralProj {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] (B : Set (spectrum ℂ (a : H →L[ℂ] H)))
    (hB : MeasurableSet B) :
    ((spectralProj a B hB : M) : H →L[ℂ] H) = (a : H →L[ℂ] H).spectralPVM.proj B hB :=
  coe_normalSpectralProj a B hB

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `VonNeumannAlgebra.isStarProjection_normalSpectralProj`. -/
theorem isStarProjection_spectralProj {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] (B : Set (spectrum ℂ (a : H →L[ℂ] H)))
    (hB : MeasurableSet B) :
    IsStarProjection (spectralProj a B hB) :=
  isStarProjection_normalSpectralProj a B hB

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `VonNeumannAlgebra.normalSpectralProj_mul_eq_zero_of_disjoint`. -/
theorem spectralProj_mul_eq_zero_of_disjoint {M : VonNeumannAlgebra H} (a : M)
    [IsStarNormal (a : H →L[ℂ] H)] {B C : Set (spectrum ℂ (a : H →L[ℂ] H))}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hd : Disjoint B C) :
    spectralProj a B hB * spectralProj a C hC = 0 :=
  normalSpectralProj_mul_eq_zero_of_disjoint a hB hC hd

private lemma spectrum_re_bounds_of_isSelfAdjoint {a : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    (z : spectrum ℂ a) :
    ((z : ℂ).re : ℂ) = (z : ℂ) ∧ |(z : ℂ).re| ≤ ‖a‖ := by
  have hre : ((z : ℂ).re : ℂ) = (z : ℂ) := (ha.mem_spectrum_eq_re z.property).symm
  have hnorm' : ‖(z : ℂ)‖ ≤ ‖a‖ := spectrum.norm_le_norm_of_mem z.property
  refine ⟨hre, ?_⟩
  have hre_norm : |(z : ℂ).re| = ‖((z : ℂ).re : ℂ)‖ := (Complex.norm_real _).symm
  rw [hre_norm, hre]
  exact hnorm'

/-- Half-open / closed partition cells covering `[-R, R]` with `N` equal subintervals of width
`2R / N`: cell `0` is `[t 0, t 1]` and cell `k` (`k > 0`) is `(t k, t (k + 1)]`. -/
private noncomputable def partitionSet (R : ℝ) (N : ℕ) (k : Fin N) : Set ℝ :=
  let h : ℝ := 2 * R / N
  let lo : ℝ := -R + (k : ℕ) * h
  let hi : ℝ := -R + ((k : ℕ) + 1) * h
  if k.val = 0 then Set.Icc lo hi else Set.Ioc lo hi

private lemma measurableSet_partitionSet (R : ℝ) (N : ℕ) (k : Fin N) :
    MeasurableSet (partitionSet R N k) := by
  unfold partitionSet
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

private lemma partitionSet_pairwiseDisjoint (R : ℝ) (hR : 0 < R) (N : ℕ) :
    Pairwise (fun i j : Fin N ↦ Disjoint (partitionSet R N i) (partitionSet R N j)) := by
  have hstep : 0 ≤ 2 * R / (N : ℝ) := by positivity
  suffices ∀ i j : Fin N, i < j → Disjoint (partitionSet R N i) (partitionSet R N j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact this i j hlt
    · exact (this j i hgt).symm
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hj0 : j.val ≠ 0 := Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt hij)
  have hi_le : x ≤ -R + ((i : ℕ) + 1) * (2 * R / N) := by
    unfold partitionSet at hxi
    split_ifs at hxi with hi0
    · exact hxi.2
    · exact hxi.2
  have hj_gt : -R + (j : ℕ) * (2 * R / N) < x := by
    unfold partitionSet at hxj
    simp only [hj0, ↓reduceIte] at hxj
    exact hxj.1
  have hij_le : ((i : ℕ) + 1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hij
  have hmono : -R + ((i : ℕ) + 1) * (2 * R / N) ≤ -R + (j : ℕ) * (2 * R / N) := by
    gcongr
  linarith

private lemma exists_unique_mem_partitionSet {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Set.Icc (-R) R) :
    ∃! k : Fin N, x ∈ partitionSet R N k := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep_pos : 0 < 2 * R / (N : ℝ) := by positivity
  have hex : ∃ k : Fin N, x ∈ partitionSet R N k := by
    by_cases hx0 : x = -R
    · refine ⟨⟨0, hN⟩, ?_⟩
      unfold partitionSet
      simp only [↓reduceIte, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul, Set.mem_Icc,
        hx0, le_refl, true_and]
      linarith
    · have hgt : -R < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      let t : ℝ := (x + R) / (2 * R / N)
      have ht_pos : 0 < t := div_pos (by linarith) hstep_pos
      have ht_le : t ≤ N := by
        rw [div_le_iff₀ hstep_pos]
        have hmul : (N : ℝ) * (2 * R / N) = 2 * R := mul_div_cancel₀ _ hN_pos.ne'
        linarith [hx.2]
      let m : ℕ := Nat.ceil t - 1
      have hceil_pos : 0 < Nat.ceil t := Nat.ceil_pos.mpr ht_pos
      have hm_lt : m < N := by
        have hceil_le : Nat.ceil t ≤ N := Nat.ceil_le.mpr ht_le
        have h1 : Nat.ceil t - 1 < Nat.ceil t := Nat.sub_lt hceil_pos Nat.one_pos
        exact lt_of_lt_of_le h1 hceil_le
      refine ⟨⟨m, hm_lt⟩, ?_⟩
      have hm_succ : (m + 1 : ℕ) = Nat.ceil t := Nat.sub_add_cancel hceil_pos
      have hx_le : x ≤ -R + ((m : ℕ) + 1) * (2 * R / N) := by
        have hle : t ≤ (Nat.ceil t : ℝ) := Nat.le_ceil t
        rw [← hm_succ, Nat.cast_add, Nat.cast_one] at hle
        have h1 := (div_le_iff₀ hstep_pos).mp hle
        linarith
      have hlo_lt : -R + (m : ℕ) * (2 * R / N) < x := by
        have hm_lt_ceil : m < Nat.ceil t := Nat.sub_lt hceil_pos Nat.one_pos
        have hlt : (m : ℝ) < t := (Nat.lt_ceil (a := t) (n := m)).mp hm_lt_ceil
        have h1 := (lt_div_iff₀ hstep_pos).mp hlt
        linarith
      unfold partitionSet
      split_ifs with hm0
      · exact ⟨hlo_lt.le, hx_le⟩
      · exact ⟨hlo_lt, hx_le⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (partitionSet_pairwiseDisjoint R hR N hne) hj hk

private lemma abs_sub_left_of_mem_partitionSet {R : ℝ} {N : ℕ} {k : Fin N} {x : ℝ}
    (hx : x ∈ partitionSet R N k) :
    |x - (-R + (k : ℕ) * (2 * R / N))| ≤ 2 * R / N := by
  have hbounds : -R + (k : ℕ) * (2 * R / N) ≤ x ∧ x ≤ -R + ((k : ℕ) + 1) * (2 * R / N) := by
    unfold partitionSet at hx
    split_ifs at hx
    · exact hx
    · exact ⟨hx.1.le, hx.2⟩
  rw [abs_le]
  constructor <;> linarith

private lemma norm_sub_partition_step_lt (a : H →L[ℂ] H) (ha : IsSelfAdjoint a)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : IsStarNormal a := ha.isStarNormal
    let R : ℝ := ‖a‖ + 1
    ∃ N : ℕ, 0 < N ∧
      ‖a - ∑ k : Fin N, ((-R + (k : ℕ) * (2 * R / N) : ℝ) : ℂ) •
        a.spectralPVM.proj {z : spectrum ℂ a | (z : ℂ).re ∈ partitionSet R N k}
          ((measurableSet_partitionSet R N k).preimage
            (Complex.continuous_re.comp continuous_subtypeVal).measurable)‖ < ε := by
  let _ : IsStarNormal a := ha.isStarNormal
  let R : ℝ := ‖a‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * R / ε)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have hpos : (0 : ℝ) < 2 * R / ε := by positivity
    linarith [hN_gt]
  have hstep_lt : 2 * R / (N : ℝ) < ε := by
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN_real]
    have hmul := (div_lt_iff₀ hε).mp hN_gt
    linarith
  let S : Fin N → Set (spectrum ℂ a) := fun k ↦ {z | (z : ℂ).re ∈ partitionSet R N k}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (measurableSet_partitionSet R N k).preimage
      (Complex.continuous_re.comp continuous_subtypeVal).measurable
  let c : Fin N → ℝ := fun k ↦ -R + (k : ℕ) * (2 * R / N)
  let idSym : BoundedBorelFunction (spectrum ℂ a) := a.spectrumId
  let stepSym : BoundedBorelFunction (spectrum ℂ a) :=
    ∑ k : Fin N, (c k : ℂ) • BoundedBorelFunction.indicator (S k) (hS_meas k) 1
  have hcalc : a.borelCalculus (idSym - stepSym) =
      a - ∑ k : Fin N, (c k : ℂ) • a.spectralPVM.proj (S k) (hS_meas k) := by
    rw [map_sub, a.borelCalculus_spectrumId, map_sum]
    simp only [map_smul, a.borelCalculus_indicator]
  have hpt : ∀ z : spectrum ℂ a, ‖(idSym - stepSym) z‖ ≤ 2 * R / N := by
    intro z
    have ⟨hre, hbd⟩ := spectrum_re_bounds_of_isSelfAdjoint ha z
    have hz_mem : (z : ℂ).re ∈ Set.Icc (-R) R := by
      have hle := abs_le.mp hbd
      exact ⟨by linarith [hle.1], by linarith [hle.2]⟩
    obtain ⟨k0, hk0, huniq⟩ := exists_unique_mem_partitionSet hR hN_pos hz_mem
    have hstep_val : stepSym z = (c k0 : ℂ) := by
      have hsum_univ :
          stepSym z =
            ∑ k : Fin N, ((c k : ℂ) • BoundedBorelFunction.indicator (S k) (hS_meas k) 1) z :=
        sum_apply Finset.univ
          (fun k : Fin N ↦ (c k : ℂ) • BoundedBorelFunction.indicator (S k) (hS_meas k) 1) z
      rw [hsum_univ]
      rw [Finset.sum_eq_single k0]
      · have hzS : z ∈ S k0 := hk0
        rw [smul_apply, smul_eq_mul, BoundedBorelFunction.indicator_apply,
          Set.indicator_of_mem hzS, one_apply, mul_one]
      · intro k _ hk_ne
        have hnot : z ∉ S k := fun hmem ↦ hk_ne (huniq k hmem)
        rw [smul_apply, smul_eq_mul, BoundedBorelFunction.indicator_apply,
          Set.indicator_of_notMem hnot, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ k0) hmem
    have hdiff : (idSym - stepSym) z = (((z : ℂ).re - c k0 : ℝ) : ℂ) := by
      rw [sub_apply, hstep_val, a.spectrumId_apply, Complex.ofReal_sub, hre]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_sub_left_of_mem_partitionSet hk0
  have hnorm_le : ‖a.borelCalculus (idSym - stepSym)‖ ≤ 2 * R / N :=
    a.norm_borelCalculus_le (by positivity) hpt
  rw [hcalc] at hnorm_le
  exact ⟨N, hN_pos, lt_of_le_of_lt hnorm_le hstep_lt⟩

/-- **Spectral step-function approximation (orthogonal projections):** every self-adjoint element
`a` of a concrete von Neumann algebra `M` is approximated within any `ε > 0` in operator norm by
a finite real linear combination of mutually orthogonal Borel spectral projections in `M`. -/
theorem exists_step_approx_of_isSelfAdjoint {M : VonNeumannAlgebra H} {a : M}
    (ha : IsSelfAdjoint a) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (p : Fin N → M),
      (∀ k, IsStarProjection (p k)) ∧
      (∀ i j, i ≠ j → p i * p j = 0) ∧
      ‖a - ∑ k : Fin N, (c k : ℂ) • p k‖ < ε := by
  have ha_coe : IsSelfAdjoint (a : H →L[ℂ] H) := congrArg Subtype.val ha.star_eq
  let _ : IsStarNormal (a : H →L[ℂ] H) := ha_coe.isStarNormal
  let R : ℝ := ‖(a : H →L[ℂ] H)‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨N, -, hnorm_lt⟩ := norm_sub_partition_step_lt (a : H →L[ℂ] H) ha_coe hε
  let I : Fin N → Set ℝ := fun k ↦ partitionSet R N k
  have hI_meas : ∀ k, MeasurableSet (I k) := fun k ↦ measurableSet_partitionSet R N k
  let c : Fin N → ℝ := fun k ↦ -R + (k : ℕ) * (2 * R / N)
  let p : Fin N → M := fun k ↦ selfAdjointSpectralProj a ha (I k) (hI_meas k)
  refine ⟨N, c, p, fun k ↦ isStarProjection_selfAdjointSpectralProj a ha (I k) (hI_meas k), ?_, ?_⟩
  · intro i j hij
    exact selfAdjointSpectralProj_mul_eq_zero_of_disjoint a ha (hI_meas i) (hI_meas j)
      (partitionSet_pairwiseDisjoint R hR N hij)
  · change ‖((a - ∑ k : Fin N, (c k : ℂ) • p k : M) : H →L[ℂ] H)‖ < ε
    have hproj_eq : ∀ k : Fin N,
        ((p k : M) : H →L[ℂ] H) = (a : H →L[ℂ] H).spectralPVM.proj
          {z : spectrum ℂ (a : H →L[ℂ] H) | (z : ℂ).re ∈ I k}
          ((hI_meas k).preimage (Complex.continuous_re.comp continuous_subtypeVal).measurable) :=
      fun k ↦ (coe_selfAdjointSpectralProj a ha (I k) (hI_meas k)).trans
        (ContinuousLinearMap.spectralProj_eq_realSpectralPVM_proj
          (a : H →L[ℂ] H) ha_coe (I k) (hI_meas k))
    have hcoe : ((a - ∑ k : Fin N, (c k : ℂ) • p k : M) : H →L[ℂ] H) =
        (a : H →L[ℂ] H) - ∑ k : Fin N, (c k : ℂ) • (a : H →L[ℂ] H).spectralPVM.proj
          {z : spectrum ℂ (a : H →L[ℂ] H) | (z : ℂ).re ∈ I k}
          ((hI_meas k).preimage
            (Complex.continuous_re.comp continuous_subtypeVal).measurable) := by
      simp [hproj_eq]
    rw [hcoe]
    exact hnorm_lt

/-- **Spectral step-function approximation (closed-interval projections):** every self-adjoint
element `a` of a concrete von Neumann algebra `M` is approximated within any `ε > 0` in operator
norm by a finite real linear combination of Borel spectral projections of closed intervals
`Set.Icc (α k) (β k)`. -/
theorem exists_closed_interval_step_approx_of_isSelfAdjoint {M : VonNeumannAlgebra H} {a : M}
    (ha : IsSelfAdjoint a) {ε : ℝ} (hε : 0 < ε) :
    let _ : IsStarNormal (a : H →L[ℂ] H) :=
      (show IsSelfAdjoint (a : H →L[ℂ] H) from congrArg Subtype.val ha.star_eq).isStarNormal
    ∃ (m : ℕ) (d : Fin m → ℝ) (α β : Fin m → ℝ),
      ‖(a : H →L[ℂ] H) - ∑ k : Fin m, (d k : ℂ) •
        (a : H →L[ℂ] H).spectralPVM.proj {z | (z : ℂ).re ∈ Set.Icc (α k) (β k)}
          (isClosed_Icc.preimage (Complex.continuous_re.comp continuous_subtypeVal)).measurableSet‖
        < ε := by
  have ha_coe : IsSelfAdjoint (a : H →L[ℂ] H) := congrArg Subtype.val ha.star_eq
  let _ : IsStarNormal (a : H →L[ℂ] H) := ha_coe.isStarNormal
  let R : ℝ := ‖(a : H →L[ℂ] H)‖ + 1
  obtain ⟨N, -, hnorm_lt⟩ := norm_sub_partition_step_lt (a : H →L[ℂ] H) ha_coe hε
  let lo : Fin N → ℝ := fun k ↦ -R + (k : ℕ) * (2 * R / N)
  let hi : Fin N → ℝ := fun k ↦ -R + ((k : ℕ) + 1) * (2 * R / N)
  have hlo_le_hi : ∀ k : Fin N, lo k ≤ hi k := fun k ↦ by
    dsimp [lo, hi]
    have hstep_nn : 0 ≤ 2 * R / (N : ℝ) := by positivity
    linarith
  let m : ℕ := N + N
  let d : Fin m → ℝ := Fin.addCases (fun k : Fin N ↦ lo k)
    (fun k : Fin N ↦ if k.val = 0 then 0 else -(lo k))
  let α : Fin m → ℝ := Fin.addCases lo lo
  let β : Fin m → ℝ := Fin.addCases hi lo
  refine ⟨m, d, α, β, ?_⟩
  let hmeasIcc : ∀ r s : ℝ, MeasurableSet {z : spectrum ℂ (a : H →L[ℂ] H) |
      (z : ℂ).re ∈ Set.Icc r s} := fun r s ↦
    (isClosed_Icc.preimage (Complex.continuous_re.comp continuous_subtypeVal)).measurableSet
  let S : Fin N → Set (spectrum ℂ (a : H →L[ℂ] H)) := fun k ↦
    {z | (z : ℂ).re ∈ partitionSet R N k}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    (measurableSet_partitionSet R N k).preimage
      (Complex.continuous_re.comp continuous_subtypeVal).measurable
  have hcell_eq : ∀ k : Fin N,
      (lo k : ℂ) • (a : H →L[ℂ] H).spectralPVM.proj (S k) (hS_meas k) =
        (lo k : ℂ) • (a : H →L[ℂ] H).spectralPVM.proj
            {z | (z : ℂ).re ∈ Set.Icc (lo k) (hi k)} (hmeasIcc (lo k) (hi k)) +
          (((if k.val = 0 then 0 else -(lo k) : ℝ) : ℂ)) •
            (a : H →L[ℂ] H).spectralPVM.proj
              {z | (z : ℂ).re ∈ Set.Icc (lo k) (lo k)} (hmeasIcc (lo k) (lo k)) := by
    intro k
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, Complex.ofReal_zero, zero_smul, add_zero]
      congr 1
      apply (a : H →L[ℂ] H).spectralPVM.proj_congr
      ext z
      simp [S, partitionSet, hk0, lo, hi]
    · simp only [hk0, ↓reduceIte, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg, ← smul_sub]
      congr 1
      have hdisj : Disjoint {z : spectrum ℂ (a : H →L[ℂ] H) | (z : ℂ).re ∈ Set.Icc (lo k) (lo k)}
          (S k) := by
        rw [Set.disjoint_left]
        intro z hz1 hz2
        simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hz1
        simp only [S, Set.mem_ofPred_eq, partitionSet, hk0, ↓reduceIte, Set.mem_Ioc] at hz2
        linarith [hz1.2, hz2.1]
      have hunion : {z : spectrum ℂ (a : H →L[ℂ] H) | (z : ℂ).re ∈ Set.Icc (lo k) (lo k)} ∪ S k =
          {z : spectrum ℂ (a : H →L[ℂ] H) | (z : ℂ).re ∈ Set.Icc (lo k) (hi k)} := by
        ext z
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, S, partitionSet, hk0, ↓reduceIte,
          Set.mem_Ioc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans (hlo_le_hi k)⟩
          · exact ⟨h1.le, h2⟩
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with heq | hlt
          · exact Or.inl ⟨h1, heq.symm.le⟩
          · exact Or.inr ⟨hlt, h2⟩
      have hadd := (a : H →L[ℂ] H).spectralPVM.proj_union (hmeasIcc (lo k) (lo k)) (hS_meas k) hdisj
      have hcongr := (a : H →L[ℂ] H).spectralPVM.proj_congr hunion
        ((hmeasIcc (lo k) (lo k)).union (hS_meas k)) (hmeasIcc (lo k) (hi k))
      rw [hadd] at hcongr
      exact eq_sub_of_add_eq' hcongr
  have hsum_eq :
      ∑ k : Fin m, (d k : ℂ) •
        (a : H →L[ℂ] H).spectralPVM.proj {z | (z : ℂ).re ∈ Set.Icc (α k) (β k)}
          (hmeasIcc (α k) (β k)) =
      ∑ k : Fin N, (lo k : ℂ) • (a : H →L[ℂ] H).spectralPVM.proj (S k) (hS_meas k) := by
    rw [Fin.sum_univ_add]
    simp only [d, α, β, Fin.addCases_left, Fin.addCases_right]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ (hcell_eq k).symm
  rw [hsum_eq]
  exact hnorm_lt

private lemma cartesian_decomp {A : Type*} [AddCommGroup A] [StarAddMonoid A]
    [Module ℂ A] [StarModule ℂ A] (a : A) :
    ∃ h₁ h₂ : A, IsSelfAdjoint h₁ ∧ IsSelfAdjoint h₂ ∧ a = h₁ + Complex.I • h₂ :=
  ⟨ℜ a, ℑ a, (ℜ a).property, (ℑ a).property, (realPart_add_I_smul_imaginaryPart a).symm⟩

/-- In any concrete von Neumann algebra `M`, the $\mathbb{C}$-linear span of its $*$-projections is
norm-dense in `M`. -/
theorem dense_span_starProjection (M : VonNeumannAlgebra H) :
    Dense (Submodule.span ℂ {p : M | IsStarProjection p} : Set M) := by
  rw [Metric.dense_iff]
  intro a ε hε
  obtain ⟨h₁, h₂, hh₁, hh₂, rfl⟩ := cartesian_decomp a
  obtain ⟨N₁, c₁, p₁, hp₁, -, happrox₁⟩ :=
    exists_step_approx_of_isSelfAdjoint hh₁ (half_pos hε)
  obtain ⟨N₂, c₂, p₂, hp₂, -, happrox₂⟩ :=
    exists_step_approx_of_isSelfAdjoint hh₂ (half_pos hε)
  let s₁ : M := ∑ k : Fin N₁, (c₁ k : ℂ) • p₁ k
  let s₂ : M := ∑ k : Fin N₂, (c₂ k : ℂ) • p₂ k
  refine ⟨s₁ + Complex.I • s₂, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : s₁ + Complex.I • s₂ - (h₁ + Complex.I • h₂) =
        -(h₁ - s₁) + Complex.I • -(h₂ - s₂) := by
      rw [neg_sub, neg_sub, smul_sub]
      abel
    rw [hdiff]
    calc ‖-(h₁ - s₁) + Complex.I • -(h₂ - s₂)‖
        ≤ ‖-(h₁ - s₁)‖ + ‖Complex.I • -(h₂ - s₂)‖ := norm_add_le _ _
      _ = ‖h₁ - s₁‖ + ‖h₂ - s₂‖ := by simp [norm_smul, norm_sub_rev]
      _ < ε / 2 + ε / 2 := add_lt_add happrox₁ happrox₂
      _ = ε := add_halves ε
  · refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ Complex.I ?_)
    · exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (hp₁ k))
    · exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (hp₂ k))

end SpectralApproximation

/-! ### Section 3: Pop's Local Homomorphism Theorem and Jordan Consequences -/

section LocalHom

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Pop's theorem (Pop 2004, Proposition 1.4):** every bounded $\mathbb{C}$-linear local
homomorphism from a commutative concrete von Neumann algebra `M` into a complex normed algebra `B`
is multiplicative. -/
theorem pop_localHom_mul_of_comm {M : VonNeumannAlgebra H} [IsMulCommutative M]
    {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (T : M →L[ℂ] B) (hloc : ∀ a : M, ∃ Φ : M →ₙₐ[ℂ] B, T a = Φ a) (a b : M) :
    T (a * b) = T a * T b := by
  have hidem : ∀ p : M, p * p = p → T p * T p = T p := fun p hp ↦
    T.toLinearMap.map_idempotent_of_localHom hloc hp
  have hproj : ∀ p q : M, IsStarProjection p → IsStarProjection q → T (p * q) = T p * T q :=
    fun p q hp hq ↦ T.toLinearMap.map_mul_of_idempotent_commute hidem
      hp.isIdempotentElem.eq hq.isIdempotentElem.eq (mul_comm' p q)
  let S : Submodule ℂ M := Submodule.span ℂ {p : M | IsStarProjection p}
  have hspan_right : ∀ p : M, IsStarProjection p → ∀ y ∈ S, T (p * y) = T p * T y := by
    intro p hp y hy
    induction hy using Submodule.span_induction with
    | mem q hq => exact hproj p q hp hq
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [mul_add, map_add, map_add, mul_add, ih₁, ih₂]
    | smul c x _ ih => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, ih]
  have hspan : ∀ x ∈ S, ∀ y ∈ S, T (x * y) = T x * T y := by
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem p hp => exact hspan_right p hp y hy
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, map_add, map_add, add_mul, ih₁, ih₂]
    | smul c x _ ih => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, ih]
  have hdense : Dense (S : Set M) := dense_span_starProjection M
  have hright : ∀ x ∈ S, ∀ y : M, T (x * y) = T x * T y := by
    intro x hx
    have hcont₁ : Continuous (fun y : M ↦ T (x * y)) :=
      T.continuous.comp (continuous_const.mul continuous_id)
    have hcont₂ : Continuous (fun y : M ↦ T x * T y) := continuous_const.mul T.continuous
    have heq := hdense.denseRange_subtypeVal.equalizer hcont₁ hcont₂
      (funext fun y ↦ hspan x hx y.val y.property)
    exact fun y ↦ congrFun heq y
  have hcont₁ : Continuous (fun x : M ↦ T (x * b)) :=
    T.continuous.comp (continuous_id.mul continuous_const)
  have hcont₂ : Continuous (fun x : M ↦ T x * T b) := T.continuous.mul continuous_const
  have heq := hdense.denseRange_subtypeVal.equalizer hcont₁ hcont₂
      (funext fun x ↦ hright x.val x.property b)
  exact congrFun heq a

/-- Every bounded $\mathbb{C}$-linear local homomorphism from a (not necessarily commutative)
concrete von Neumann algebra `M` into a complex normed algebra `B` preserves squares:
`T (a * a) = T a * T a` for all `a : M`. -/
theorem localHom_map_sq {M : VonNeumannAlgebra H}
    {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (T : M →L[ℂ] B) (hloc : ∀ a : M, ∃ Φ : M →ₙₐ[ℂ] B, T a = Φ a) (a : M) :
    T (a * a) = T a * T a := by
  have hidem : ∀ p : M, p * p = p → T p * T p = T p := fun p hp ↦
    T.toLinearMap.map_idempotent_of_localHom hloc hp
  have hsq_sa : ∀ h : M, IsSelfAdjoint h → T (h * h) = T h * T h := by
    intro h hh
    have hseq : ∀ n : ℕ, ∃ s : M, ‖h - s‖ < ((n : ℝ) + 1)⁻¹ ∧ T (s * s) = T s * T s := by
      intro n
      have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      obtain ⟨N, c, p, hp, horth, happrox⟩ := exists_step_approx_of_isSelfAdjoint hh hε
      let s : M := ∑ k : Fin N, (c k : ℂ) • p k
      refine ⟨s, happrox, ?_⟩
      have hcomm : ∀ i j : Fin N, p i * p j = p j * p i := by
        intro i j
        by_cases hij : i = j
        · rw [hij]
        · rw [horth i j hij, horth j i (Ne.symm hij)]
      have hmul : ∀ i j : Fin N, T (p i * p j) = T (p i) * T (p j) := fun i j ↦
        T.toLinearMap.map_mul_of_idempotent_commute hidem
          (hp i).isIdempotentElem.eq (hp j).isIdempotentElem.eq (hcomm i j)
      have hs1 : s * s = ∑ i : Fin N, ∑ j : Fin N, ((c i : ℂ) * (c j : ℂ)) • (p i * p j) := by
        simp only [s, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
        exact Finset.sum_comm
      have hs2 : ∑ i : Fin N, ∑ j : Fin N, ((c i : ℂ) * (c j : ℂ)) • (T (p i) * T (p j)) =
          (∑ i : Fin N, (c i : ℂ) • T (p i)) * (∑ j : Fin N, (c j : ℂ) • T (p j)) := by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
        exact Finset.sum_comm
      calc T (s * s)
          = T (∑ i : Fin N, ∑ j : Fin N, ((c i : ℂ) * (c j : ℂ)) • (p i * p j)) :=
            congrArg T hs1
        _ = ∑ i : Fin N, ∑ j : Fin N, ((c i : ℂ) * (c j : ℂ)) • T (p i * p j) := by
            simp only [map_sum, map_smul]
        _ = ∑ i : Fin N, ∑ j : Fin N, ((c i : ℂ) * (c j : ℂ)) • (T (p i) * T (p j)) := by
            simp only [hmul]
        _ = (∑ i : Fin N, (c i : ℂ) • T (p i)) * (∑ j : Fin N, (c j : ℂ) • T (p j)) := hs2
        _ = T s * T s := by simp only [s, map_sum, map_smul]
    choose s hs_approx hs_sq using hseq
    have hs_tendsto : Tendsto s atTop (𝓝 h) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      calc ‖h - s n‖ < ((n : ℝ) + 1)⁻¹ := hs_approx n
        _ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
        _ = 1 / ((N : ℝ) + 1) := (one_div ((N : ℝ) + 1)).symm
        _ < ε := hN
    have hlim₁ : Tendsto (fun n ↦ T (s n * s n)) atTop (𝓝 (T (h * h))) :=
      (T.continuous.tendsto (h * h)).comp (hs_tendsto.mul hs_tendsto)
    have hlim₂ : Tendsto (fun n ↦ T (s n) * T (s n)) atTop (𝓝 (T h * T h)) :=
      ((T.continuous.tendsto h).comp hs_tendsto).mul ((T.continuous.tendsto h).comp hs_tendsto)
    have hlim₁' : Tendsto (fun n ↦ T (s n) * T (s n)) atTop (𝓝 (T (h * h))) := by
      simpa only [hs_sq] using hlim₁
    exact tendsto_nhds_unique hlim₁' hlim₂
  obtain ⟨h₁, h₂, hh₁, hh₂, rfl⟩ := cartesian_decomp a
  have h12 : T (h₁ * h₂ + h₂ * h₁) = T h₁ * T h₂ + T h₂ * T h₁ := by
    have hsum := hsq_sa (h₁ + h₂) (hh₁.add hh₂)
    rw [add_mul, mul_add, mul_add, map_add, map_add, map_add, map_add,
      add_mul, mul_add, mul_add, hsq_sa h₁ hh₁, hsq_sa h₂ hh₂] at hsum
    have hcancel : (T h₁ * T h₁ + T h₂ * T h₂) + (T (h₁ * h₂) + T (h₂ * h₁)) =
        (T h₁ * T h₁ + T h₂ * T h₂) + (T h₁ * T h₂ + T h₂ * T h₁) := by
      calc (T h₁ * T h₁ + T h₂ * T h₂) + (T (h₁ * h₂) + T (h₂ * h₁))
          = T h₁ * T h₁ + T (h₁ * h₂) + (T (h₂ * h₁) + T h₂ * T h₂) := by abel
        _ = T h₁ * T h₁ + T h₁ * T h₂ + (T h₂ * T h₁ + T h₂ * T h₂) := hsum
        _ = (T h₁ * T h₁ + T h₂ * T h₂) + (T h₁ * T h₂ + T h₂ * T h₁) := by abel
    rw [map_add]
    exact add_left_cancel hcancel
  calc T ((h₁ + Complex.I • h₂) * (h₁ + Complex.I • h₂))
      = T (h₁ * h₁ + Complex.I • (h₁ * h₂ + h₂ * h₁) + (Complex.I * Complex.I) • (h₂ * h₂)) := by
        congr 1
        rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm, smul_add]
        abel
    _ = T (h₁ * h₁) + Complex.I • T (h₁ * h₂ + h₂ * h₁) +
          (Complex.I * Complex.I) • T (h₂ * h₂) := by
        simp only [map_add, map_smul]
    _ = T h₁ * T h₁ + Complex.I • (T h₁ * T h₂ + T h₂ * T h₁) +
          (Complex.I * Complex.I) • (T h₂ * T h₂) := by
        rw [hsq_sa h₁ hh₁, h12, hsq_sa h₂ hh₂]
    _ = (T h₁ + Complex.I • T h₂) * (T h₁ + Complex.I • T h₂) := by
        rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm, smul_add]
        abel
    _ = T (h₁ + Complex.I • h₂) * T (h₁ + Complex.I • h₂) := by
        simp only [map_add, map_smul]

/-- Every $\mathbb{C}$-linear local $*$-homomorphism (without any a priori continuity assumption)
from a concrete von Neumann algebra `M` into a complex non-unital $C^*$-algebra `B` is contractive,
continuous, $*$-preserving, and square-preserving (hence a Jordan $*$-homomorphism). -/
theorem localStarHom_isJordanStarHom {M : VonNeumannAlgebra H}
    {B : Type*} [NonUnitalCStarAlgebra B]
    (T : M →ₗ[ℂ] B) (hloc : ∀ a : M, ∃ Φ : M →⋆ₙₐ[ℂ] B, T a = Φ a) :
    (∀ a : M, ‖T a‖ ≤ ‖a‖) ∧
    Continuous T ∧
    (∀ a : M, T (star a) = star (T a)) ∧
    (∀ a : M, T (a * a) = T a * T a) := by
  have hnorm : ∀ a : M, ‖T a‖ ≤ ‖a‖ := by
    intro a
    obtain ⟨Φ, hΦ⟩ := hloc a
    rw [hΦ]
    exact NonUnitalStarAlgHom.norm_apply_le Φ a
  have hcont : Continuous T := by
    refine AddMonoidHomClass.continuous_of_bound T 1 fun a ↦ ?_
    simpa only [one_mul] using hnorm a
  let Tc : M →L[ℂ] B := ⟨T, hcont⟩
  have hstar : ∀ a : M, T (star a) = star (T a) := by
    have hstar_sa : ∀ h : M, IsSelfAdjoint h → star (T h) = T h := by
      intro h hh
      obtain ⟨Φ, hΦ⟩ := hloc h
      rw [hΦ, ← map_star, hh.star_eq]
    intro a
    obtain ⟨h₁, h₂, hh₁, hh₂, rfl⟩ := cartesian_decomp a
    rw [star_add, star_smul, hh₁.star_eq, hh₂.star_eq, RCLike.star_def, Complex.conj_I,
      map_add, map_smul, map_add, map_smul, star_add, star_smul,
      hstar_sa h₁ hh₁, hstar_sa h₂ hh₂, RCLike.star_def, Complex.conj_I]
  have hsq : ∀ a : M, T (a * a) = T a * T a := by
    refine localHom_map_sq Tc (fun a ↦ ?_)
    obtain ⟨Φ, hΦ⟩ := hloc a
    exact ⟨Φ.toNonUnitalAlgHom, hΦ⟩
  exact ⟨hnorm, hcont, hstar, hsq⟩

end LocalHom

end VonNeumannAlgebra
