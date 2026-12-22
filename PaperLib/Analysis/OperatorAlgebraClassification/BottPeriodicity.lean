/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.ToeplitzEquivalence
public import PaperLib.Analysis.OperatorAlgebraClassification.KTheorySuspension
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.Circle.Loop
import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Bott Periodicity via Cuntz's Toeplitz Proof

Establishes the natural Bott periodicity isomorphism
$$\beta_A : K_1(SA) \xrightarrow{\;\simeq_+\;} K_0(A)$$
for every (possibly non-unital) complex $C^*$-algebra `A`, following Cuntz's proof via the
trivial Toeplitz extension `0 → K(H) ⊗ A → 𝒯(A, id) → A ⋊_id ℤ → 0`:

1. Identifies `IntCrossedProduct A (StarAlgEquiv.refl ℂ A)` with `C(Circle, A)` via pure-state
   irreducible representations + Schur's lemma (injectivity) and tent partition of unity +
   complex Stone–Weierstrass on `Circle` (surjectivity).
2. Extracts the kernel `𝒯₀(A) := ker(ε_A : 𝒯(A, id) → A)` and shows `K₀(𝒯₀(A)) = 0` and
   `K₁(𝒯₀(A)) = 0` from `NonUnitalK0.map_toeplitzOfA_bijective` /
   `NonUnitalK1.map_toeplitzOfA_bijective` and `SplitExactness`.
3. Applies `IndexExactness` and `CompactStability` to `0 → CompactStabilization A → 𝒯₀(A) → SA → 0`
   to produce the natural isomorphism
   `bottEquivUnital A : NonUnitalK1 (SuspCStar A) ≃+ NonUnitalK0 A`.
4. Extends to arbitrary non-unital $C^*$-algebras `A` via split exactness of the unitization
   `0 → A → Unitization ℂ A ⇄ (PUnit →ᵇ ℂ) → 0` (keeping all algebras in the same universe `u`).

## Main declarations

* `CStarAlgebra.unitToCircle_eq_iff`, `CStarAlgebra.isQuotientMap_unitToCircle`: fiber
  characterization and quotient-map property of `TauCeti.unitToCircle : [0, 1] → Circle`.
* `CStarAlgebra.crossedIdToCircle`, `CStarAlgebra.crossedIdToCircle_injective`,
  `CStarAlgebra.crossedIdToCircle_surjective`: $\ast$-isomorphism
  $A \rtimes_{\mathrm{id}} \mathbb{Z} \simeq C(\mathbb{T}, A)$.
* `CStarAlgebra.toeplitzIdEvalOne`, `CStarAlgebra.ToeplitzKernel`,
  `CStarAlgebra.NonUnitalK0.toeplitzKernel_eq_zero`,
  `CStarAlgebra.NonUnitalK1.toeplitzKernel_eq_zero`: Toeplitz kernel $\mathcal{T}_0(A)$ and
  vanishing of its $K_0$- and $K_1$-groups.
* `CStarAlgebra.bottIndexHom`, `CStarAlgebra.bottIndexHom_bijective`,
  `CStarAlgebra.bottEquivUnital`, `CStarAlgebra.bottEquivUnital_natural`: unital Bott periodicity
  isomorphism $\beta_A : K_1(SA) \simeq_+ K_0(A)$ and its naturality.
* `CStarAlgebra.bottEquiv`, `CStarAlgebra.bottEquiv_natural`: general (non-unital) Bott
  periodicity isomorphism $\beta_A : K_1(SA) \simeq_+ K_0(A)$ and its naturality.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology
open Complex

universe u

namespace CStarAlgebra

/-! ### Circle Quotient Map $[0, 1] \to \mathbb{T}$ -/

section CircleQuotient

/-- Two points in `[0, 1]` have the same image under `TauCeti.unitToCircle` iff they are equal or
are the endpoints `0` and `1`. -/
lemma unitToCircle_eq_iff (t₁ t₂ : unitInterval) :
    TauCeti.unitToCircle t₁ = TauCeti.unitToCircle t₂ ↔
      t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
  refine ⟨TauCeti.eq_or_of_unitToCircle_eq, ?_⟩
  rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rfl
  · rw [TauCeti.unitToCircle_zero, TauCeti.unitToCircle_one]
  · rw [TauCeti.unitToCircle_one, TauCeti.unitToCircle_zero]

/-- The surjection `TauCeti.unitToCircle : [0, 1] → Circle` is a topological quotient map. -/
lemma isQuotientMap_unitToCircle : Topology.IsQuotientMap TauCeti.unitToCircle :=
  TauCeti.unitToCircle.continuous.isClosedMap.isQuotientMap
    TauCeti.unitToCircle.continuous TauCeti.unitToCircle_surjective

end CircleQuotient

/-! ### Identification $A \rtimes_{\mathrm{id}} \mathbb{Z} \simeq C(\mathbb{T}, A)$ -/

section TrivialCrossedProduct

/-- Constant-function inclusion $A \to C(\mathbb{T}, A)$. -/
noncomputable def circleConstHom (A : Type u) [CStarAlgebra A] : A →⋆ₐ[ℂ] C(Circle, A) where
  toFun a := ContinuousMap.const Circle a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := ContinuousMap.ext fun _ ↦ rfl
  map_star' _ := rfl

/-- Pointwise evaluation of the constant-function inclusion `circleConstHom`. -/
@[simp] lemma circleConstHom_apply {A : Type u} [CStarAlgebra A] (a : A) (z : Circle) :
    circleConstHom A a z = a := rfl

/-- Generating unitary $z \mapsto z \cdot 1_A$ in $C(\mathbb{T}, A)$. -/
def circleGenUnitary (A : Type u) [CStarAlgebra A] : C(Circle, A) :=
  ⟨fun z ↦ (z : ℂ) • (1 : A), continuous_subtypeVal.smul continuous_const⟩

/-- Pointwise evaluation of the generating unitary `circleGenUnitary`. -/
@[simp] lemma circleGenUnitary_apply {A : Type u} [CStarAlgebra A] (z : Circle) :
    circleGenUnitary A z = (z : ℂ) • (1 : A) := rfl

/-- Left unitarity of `circleGenUnitary A`: $u^* u = 1$ in $C(\mathbb{T}, A)$. -/
lemma star_circleGenUnitary_mul (A : Type u) [CStarAlgebra A] :
    star (circleGenUnitary A) * circleGenUnitary A = 1 := by
  refine ContinuousMap.ext fun z ↦ ?_
  change star ((z : ℂ) • (1 : A)) * ((z : ℂ) • (1 : A)) = 1
  rw [star_smul, star_one, smul_mul_smul_comm, mul_one, Complex.star_def, mul_comm,
    Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow, one_smul]

/-- Right unitarity of `circleGenUnitary A`: $u u^* = 1$ in $C(\mathbb{T}, A)$. -/
lemma circleGenUnitary_mul_star (A : Type u) [CStarAlgebra A] :
    circleGenUnitary A * star (circleGenUnitary A) = 1 := by
  refine ContinuousMap.ext fun z ↦ ?_
  change ((z : ℂ) • (1 : A)) * star ((z : ℂ) • (1 : A)) = 1
  rw [star_smul, star_one, smul_mul_smul_comm, mul_one, Complex.star_def,
    Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow, one_smul]

/-- Canonical $\ast$-homomorphism
$\Phi_A : A \rtimes_{\mathrm{id}} \mathbb{Z} \to C(\mathbb{T}, A)$. -/
noncomputable def crossedIdToCircle (A : Type u) [CStarAlgebra A] :
    IntCrossedProduct A (StarAlgEquiv.refl ℂ A) →⋆ₐ[ℂ] C(Circle, A) :=
  IntCrossedProduct.lift (circleConstHom A) (circleGenUnitary A)
    (star_circleGenUnitary_mul A) (circleGenUnitary_mul_star A) fun a ↦ by
      refine ContinuousMap.ext fun z ↦ ?_
      change ((z : ℂ) • (1 : A)) * a = a * ((z : ℂ) • (1 : A))
      simp

/-- Action of `crossedIdToCircle` on the canonical copy of `A`. -/
@[simp] lemma crossedIdToCircle_ofA {A : Type u} [CStarAlgebra A] (a : A) :
    crossedIdToCircle A (IntCrossedProduct.ofA A (StarAlgEquiv.refl ℂ A) a) =
      circleConstHom A a :=
  IntCrossedProduct.lift_ofA _ _ _ _ _ a

/-- Action of `crossedIdToCircle` on the canonical crossed-product unitary `unitaryU`. -/
@[simp] lemma crossedIdToCircle_unitaryU (A : Type u) [CStarAlgebra A] :
    crossedIdToCircle A (IntCrossedProduct.unitaryU A (StarAlgEquiv.refl ℂ A)) =
      circleGenUnitary A :=
  IntCrossedProduct.lift_unitaryU _ _ _ _ _

private lemma starAlgEquiv_refl_comm {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (a : A) :
    f ((StarAlgEquiv.refl ℂ A) a) = (StarAlgEquiv.refl ℂ B) (f a) := rfl

private lemma circleMap_comp_crossedIdToCircle {A : Type*} {B : Type*} [CStarAlgebra A]
    [CStarAlgebra B] (f : A →⋆ₐ[ℂ] B) :
    (ContinuousMap.compStarAlgHom Circle f (map_continuous f)).comp (crossedIdToCircle A) =
      (crossedIdToCircle B).comp
        (IntCrossedProduct.map (α := StarAlgEquiv.refl ℂ A) (β := StarAlgEquiv.refl ℂ B)
          f (starAlgEquiv_refl_comm f)) := by
  refine IntCrossedProduct.hom_ext (fun a ↦ ?_) ?_
  · refine ContinuousMap.ext fun z ↦ ?_
    change f (crossedIdToCircle A (IntCrossedProduct.ofA A _ a) z) =
      crossedIdToCircle B
        (IntCrossedProduct.map (α := StarAlgEquiv.refl ℂ A) (β := StarAlgEquiv.refl ℂ B)
          f (starAlgEquiv_refl_comm f) (IntCrossedProduct.ofA A _ a)) z
    rw [IntCrossedProduct.map_ofA, crossedIdToCircle_ofA, crossedIdToCircle_ofA,
      circleConstHom_apply, circleConstHom_apply]
  · refine ContinuousMap.ext fun z ↦ ?_
    change f (crossedIdToCircle A (IntCrossedProduct.unitaryU A _) z) =
      crossedIdToCircle B
        (IntCrossedProduct.map (α := StarAlgEquiv.refl ℂ A) (β := StarAlgEquiv.refl ℂ B)
          f (starAlgEquiv_refl_comm f) (IntCrossedProduct.unitaryU A _)) z
    rw [IntCrossedProduct.map_unitaryU, crossedIdToCircle_unitaryU, crossedIdToCircle_unitaryU,
      circleGenUnitary_apply, circleGenUnitary_apply, map_smul, map_one]

/-- Evaluation at $z \in \mathbb{T}$ on $C(\mathbb{T}, A)$. -/
def circleEval (A : Type u) [CStarAlgebra A] (z : Circle) : C(Circle, A) →⋆ₐ[ℂ] A where
  toFun g := g z
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Evaluation formula for `circleEval A z`. -/
@[simp] lemma circleEval_apply {A : Type u} [CStarAlgebra A] (z : Circle) (g : C(Circle, A)) :
    circleEval A z g = g z := rfl

private lemma crossedId_unitaryU_central (A : Type u) [CStarAlgebra A]
    (d : IntCrossedProduct A (StarAlgEquiv.refl ℂ A)) :
    IntCrossedProduct.unitaryU A (StarAlgEquiv.refl ℂ A) * d =
      d * IntCrossedProduct.unitaryU A (StarAlgEquiv.refl ℂ A) := by
  let U := IntCrossedProduct.unitaryU A (StarAlgEquiv.refl ℂ A)
  have hU1 : star U * U = 1 := IntCrossedProduct.unitaryU_star_mul
  have hU2 : U * star U = 1 := IntCrossedProduct.unitaryU_mul_star
  let conjU : IntCrossedProduct A (StarAlgEquiv.refl ℂ A) →⋆ₐ[ℂ]
      IntCrossedProduct A (StarAlgEquiv.refl ℂ A) :=
    { toFun := fun x ↦ U * x * star U
      map_one' := by rw [mul_one, hU2]
      map_mul' := fun x y ↦ by
        calc U * (x * y) * star U = U * x * (1 * y) * star U := by simp only [one_mul, mul_assoc]
          _ = U * x * ((star U * U) * y) * star U := by rw [hU1]
          _ = (U * x * star U) * (U * y * star U) := by simp only [mul_assoc]
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [mul_add, add_mul]
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, hU2]
      map_star' := fun x ↦ by simp only [star_mul, star_star, mul_assoc] }
  have hconj : conjU = StarAlgHom.id ℂ _ := IntCrossedProduct.hom_ext
    (fun a ↦ by
      change U * IntCrossedProduct.ofA A _ a * star U = IntCrossedProduct.ofA A _ a
      rw [IntCrossedProduct.unitaryU_mul_ofA]
      change IntCrossedProduct.ofA A _ a * U * star U = IntCrossedProduct.ofA A _ a
      rw [mul_assoc, hU2, mul_one])
    (by
      change U * U * star U = U
      rw [mul_assoc, hU2, mul_one])
  have hd : U * d * star U = d := DFunLike.congr_fun hconj d
  calc U * d = U * d * (star U * U) := by rw [hU1, mul_one]
    _ = (U * d * star U) * U := by simp only [mul_assoc]
    _ = d * U := by rw [hd]

private lemma crossedId_rep_eq_zero_of_circle_eq_zero
    {A : Type u} [CStarAlgebra A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : IntCrossedProduct A (StarAlgEquiv.refl ℂ A) →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hπ_irr : π.toNonUnitalStarAlgHom.IsIrreducible)
    {x : IntCrossedProduct A (StarAlgEquiv.refl ℂ A)}
    (hx : crossedIdToCircle A x = 0) :
    π x = 0 := by
  obtain ⟨hntH, _, hcomm⟩ :=
    NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_isNondegenerate_and_commutant_eq_bot.mp
      hπ_irr
  let U : IntCrossedProduct A (StarAlgEquiv.refl ℂ A) :=
    IntCrossedProduct.unitaryU A (StarAlgEquiv.refl ℂ A)
  have hU_mem : π U ∈ π.toNonUnitalStarAlgHom.commutant := by
    rw [NonUnitalStarAlgHom.mem_commutant_iff]
    intro d
    change π U * π d = π d * π U
    exact (π.map_mul U d).symm.trans
      ((congrArg π (crossedId_unitaryU_central A d)).trans (π.map_mul d U))
  rw [hcomm, VonNeumannAlgebra.mem_bot] at hU_mem
  obtain ⟨z, hz⟩ := hU_mem
  obtain ⟨v, hv⟩ := @exists_ne H hntH 0
  have hz' : π U = z • (1 : H →L[ℂ] H) := by
    rw [← hz, Algebra.algebraMap_eq_smul_one]
  have hz_unit : star z * z = 1 := by
    have h1 : (star z * z) • (1 : H →L[ℂ] H) = 1 := by
      calc (star z * z) • (1 : H →L[ℂ] H)
          = star (z • (1 : H →L[ℂ] H)) * (z • (1 : H →L[ℂ] H)) := by
            rw [star_smul, star_one, smul_mul_smul_comm, mul_one]
        _ = star (π U) * π U := by rw [hz']
        _ = π (star U * U) := by rw [← map_star, ← map_mul]
        _ = 1 := by rw [IntCrossedProduct.unitaryU_star_mul, map_one]
    have h2 : (star z * z) • v = (1 : ℂ) • v := by
      have hv1 := congrArg (fun T : H →L[ℂ] H ↦ T v) h1
      simpa using hv1
    exact smul_left_injective ℂ hv h2
  have hznorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', mul_comm, ← Complex.star_def, hz_unit]
      exact_mod_cast h1
    nlinarith [norm_nonneg z]
  let z₀ : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hznorm⟩
  have hfactor : π = (π.comp (IntCrossedProduct.ofA A (StarAlgEquiv.refl ℂ A))).comp
      ((circleEval A z₀).comp (crossedIdToCircle A)) := by
    refine IntCrossedProduct.hom_ext (fun a ↦ ?_) ?_
    · simp
    · simp only [StarAlgHom.comp_apply, crossedIdToCircle_unitaryU, circleEval_apply,
        circleGenUnitary_apply, map_smul, map_one]
      exact hz'
  have h := DFunLike.congr_fun hfactor x
  simp only [StarAlgHom.comp_apply, hx, map_zero] at h
  exact h

/-- **Injectivity** of $\Phi_A : A \rtimes_{\mathrm{id}} \mathbb{Z} \to C(\mathbb{T}, A)$
via pure-state irreducible representations and Schur's lemma. -/
theorem crossedIdToCircle_injective (A : Type u) [CStarAlgebra A] :
    Function.Injective (crossedIdToCircle A) := by
  refine (injective_iff_map_eq_zero (crossedIdToCircle A)).mpr fun x hx ↦ ?_
  let D := IntCrossedProduct A (StarAlgEquiv.refl ℂ A)
  by_cases hsub : Subsingleton D
  · exact Subsingleton.elim x 0
  · have hntD : Nontrivial D := not_subsingleton_iff_nontrivial.mp hsub
    let _ : PartialOrder D := CStarAlgebra.spectralOrder D
    let _ : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
    obtain ⟨φ, hφ_ext, hφ_norm⟩ :=
      @TauCeti.exists_mem_extremePoints_stateSpace_star_mul_self D _ _ _ hntD x
    let ω : D →ₚ[ℂ] ℂ := TauCeti.stateToPositiveLinearMap φ hφ_ext.1
    let π : D →⋆ₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) := ω.gnsStarAlgHom
    have hπ_irr : π.toNonUnitalStarAlgHom.IsIrreducible :=
      StarAlgHom.isIrreducible_iff.mp
        ((TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hφ_ext.1).mp hφ_ext)
    have hπx : π x = 0 := crossedId_rep_eq_zero_of_circle_eq_zero π hπ_irr hx
    have hωx : ω (star x * x) = 0 := by
      rw [← PositiveLinearMap.inner_gnsStarAlgHom_gnsVector ω x x]
      change inner ℂ (π x ω.gnsVector) (π x ω.gnsVector) = 0
      rw [hπx]; simp
    have hnsq : ((‖x‖ : ℝ) : ℂ) ^ 2 = 0 := by
      rw [← hφ_norm, ← TauCeti.stateToPositiveLinearMap_apply φ hφ_ext.1]; exact hωx
    have hnr : ‖x‖ = 0 := by
      simpa [Complex.ofReal_eq_zero] using sq_eq_zero_iff.mp hnsq
    exact norm_eq_zero.mp hnr

private lemma denseRange_crossedIdToCircle_complex :
    DenseRange (crossedIdToCircle ℂ) := by
  let S : StarSubalgebra ℂ C(Circle, ℂ) := (crossedIdToCircle ℂ).range
  have hsep : S.SeparatesPoints := by
    intro z₁ z₂ hne
    refine ⟨(circleGenUnitary ℂ : Circle → ℂ),
      ⟨circleGenUnitary ℂ,
        ⟨IntCrossedProduct.unitaryU ℂ (StarAlgEquiv.refl ℂ ℂ), crossedIdToCircle_unitaryU ℂ⟩,
        rfl⟩, ?_⟩
    change (z₁ : ℂ) • (1 : ℂ) ≠ (z₂ : ℂ) • (1 : ℂ)
    simp only [smul_eq_mul, mul_one]
    exact fun h ↦ hne (Subtype.ext h)
  have htop : S.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S hsep
  intro f
  have hf : f ∈ (S.topologicalClosure : Set C(Circle, ℂ)) := htop ▸ Set.mem_univ f
  exact hf

/-- **Surjectivity** of $\Phi_A : A \rtimes_{\mathrm{id}} \mathbb{Z} \to C(\mathbb{T}, A)$
via tent partition of unity on $[0, 1]$ and complex Stone–Weierstrass on $\mathbb{T}$. -/
theorem crossedIdToCircle_surjective (A : Type u) [CStarAlgebra A] :
    Function.Surjective (crossedIdToCircle A) := by
  refine StarAlgHom.surjective_of_denseRange ?_
  rw [Metric.denseRange_iff]
  intro f ε hε
  let g : C(unitInterval, A) := f.comp TauCeti.unitToCircle
  have hg01 : g 0 = g 1 := by
    change f (TauCeti.unitToCircle 0) = f (TauCeti.unitToCircle 1)
    rw [TauCeti.unitToCircle_zero, TauCeti.unitToCircle_one]
  have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 4) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [one_div_pos.mpr hδpos]
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hinv_lt : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hNposR]
    have h1 := (div_lt_iff₀ hδpos).mp hN
    linarith
  let gridPt : Fin (N + 1) → unitInterval := fun k ↦
    ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      (div_le_one hNposR).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩
  let hLoop : Fin N → C(unitInterval, ℂ) := fun k ↦
    if k.val = 0 then
      ⟨fun t ↦ ((tentFun N ⟨0, by omega⟩ t + tentFun N ⟨N, by omega⟩ t : ℝ) : ℂ),
        Complex.continuous_ofReal.comp
          ((continuous_tentFun N ⟨0, by omega⟩).add (continuous_tentFun N ⟨N, by omega⟩))⟩
    else
      ⟨fun t ↦ ((tentFun N ⟨k.val, by omega⟩ t : ℝ) : ℂ),
        Complex.continuous_ofReal.comp (continuous_tentFun N ⟨k.val, by omega⟩)⟩
  have hhLoop01 : ∀ k : Fin N, hLoop k 0 = hLoop k 1 := fun k ↦ by
    dsimp only [hLoop]
    split_ifs with hk0
    · change ((tentFun N ⟨0, by omega⟩ 0 + tentFun N ⟨N, by omega⟩ 0 : ℝ) : ℂ) =
        ((tentFun N ⟨0, by omega⟩ 1 + tentFun N ⟨N, by omega⟩ 1 : ℝ) : ℂ)
      have h00 : tentFun N ⟨0, by omega⟩ 0 = 1 := by
        have hsum := sum_tentFun hNpos 0
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (N + 1))] at hsum
        · exact hsum
        · intro j _ hj
          exact tentFun_zero_of_pos hNpos j (Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h))
        · intro h; exact absurd (Finset.mem_univ _) h
      have hN0 : tentFun N ⟨N, by omega⟩ 0 = 0 := tentFun_zero_of_pos hNpos ⟨N, by omega⟩ hNpos
      have h01 : tentFun N ⟨0, by omega⟩ 1 = 0 := tentFun_one_of_lt hNpos ⟨0, by omega⟩ hNpos
      have hN1 : tentFun N ⟨N, by omega⟩ 1 = 1 := by
        have hsum := sum_tentFun hNpos 1
        rw [Finset.sum_eq_single (⟨N, by omega⟩ : Fin (N + 1))] at hsum
        · exact hsum
        · intro j _ hj
          exact tentFun_one_of_lt hNpos j
            (lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h ↦ hj (Fin.ext h))
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h00, hN0, h01, hN1, add_zero, zero_add]
    · change ((tentFun N ⟨k.val, by omega⟩ 0 : ℝ) : ℂ) =
        ((tentFun N ⟨k.val, by omega⟩ 1 : ℝ) : ℂ)
      rw [tentFun_zero_of_pos hNpos ⟨k.val, by omega⟩ (Nat.pos_of_ne_zero hk0),
        tentFun_one_of_lt hNpos ⟨k.val, by omega⟩ k.isLt]
  let ψ : Fin N → C(Circle, ℂ) := fun k ↦
    Path.toCircle (⟨hLoop k, rfl, (hhLoop01 k).symm⟩ : Path (hLoop k 0) (hLoop k 0))
  let coeff : Fin N → A := fun k ↦ g (gridPt ⟨k.val, by omega⟩)
  let ι : ℂ →⋆ₐ[ℂ] A :=
    { toFun := fun c ↦ c • (1 : A)
      map_one' := one_smul ℂ (1 : A)
      map_mul' := fun c d ↦ by rw [smul_mul_smul_comm, mul_one]
      map_zero' := zero_smul ℂ (1 : A)
      map_add' := fun c d ↦ add_smul c d (1 : A)
      commutes' := fun c ↦ (Algebra.algebraMap_eq_smul_one c).symm
      map_star' := fun c ↦ by rw [star_smul, star_one] }
  have happrox_scalar : ∀ k : Fin N, ∃ p : IntCrossedProduct ℂ (StarAlgEquiv.refl ℂ ℂ),
      ‖crossedIdToCircle ℂ p - ψ k‖ < (ε / 4) / ((N : ℝ) * (‖coeff k‖ + 1)) := fun k ↦ by
    have hη : 0 < (ε / 4) / ((N : ℝ) * (‖coeff k‖ + 1)) := by positivity
    obtain ⟨p, hp⟩ := Metric.denseRange_iff.mp denseRange_crossedIdToCircle_complex (ψ k) _ hη
    exact ⟨p, by rwa [dist_comm, dist_eq_norm] at hp⟩
  choose p hp using happrox_scalar
  let x : IntCrossedProduct A (StarAlgEquiv.refl ℂ A) :=
    ∑ k : Fin N,
      IntCrossedProduct.map (α := StarAlgEquiv.refl ℂ ℂ) (β := StarAlgEquiv.refl ℂ A)
        ι (starAlgEquiv_refl_comm ι) (p k) *
      IntCrossedProduct.ofA A (StarAlgEquiv.refl ℂ A) (coeff k)
  refine ⟨x, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by linarith)).mpr fun z ↦ ?_)
    (by linarith : ε / 2 < ε)
  obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
  have hval : crossedIdToCircle A x (TauCeti.unitToCircle t) =
      ∑ k : Fin N, (crossedIdToCircle ℂ (p k) (TauCeti.unitToCircle t)) • coeff k := by
    simp only [x, map_sum, FunLike.coe_sum, Finset.sum_apply, map_mul,
      mul_apply, crossedIdToCircle_ofA, circleConstHom_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnat := DFunLike.congr_fun (circleMap_comp_crossedIdToCircle ι) (p k)
    simp only [StarAlgHom.comp_apply] at hnat
    have hpt := congrArg (fun h : C(Circle, A) ↦ h (TauCeti.unitToCircle t)) hnat
    rw [← hpt]
    change (crossedIdToCircle ℂ (p k) (TauCeti.unitToCircle t) • (1 : A)) * coeff k = _
    rw [smul_mul_assoc, one_mul]
  have hsum_approx : ∑ k : Fin N, ψ k (TauCeti.unitToCircle t) • coeff k =
      ∑ k : Fin (N + 1), ((tentFun N k t : ℝ) : ℂ) • g (gridPt k) := by
    have hsplit : ∑ k : Fin (N + 1), ((tentFun N k t : ℝ) : ℂ) • g (gridPt k) =
        (∑ k : Fin N, ((tentFun N ⟨k.val, by omega⟩ t : ℝ) : ℂ) • g (gridPt ⟨k.val, by omega⟩)) +
        ((tentFun N ⟨N, by omega⟩ t : ℝ) : ℂ) • g (gridPt ⟨N, by omega⟩) :=
      Fin.sum_univ_castSucc (fun k : Fin (N + 1) ↦ ((tentFun N k t : ℝ) : ℂ) • g (gridPt k))
    rw [hsplit]
    have h0 : gridPt ⟨0, by omega⟩ = 0 := Subtype.ext (by simp [gridPt])
    have hNpt : gridPt ⟨N, by omega⟩ = 1 := Subtype.ext (by simp [gridPt, hNposR.ne'])
    have hgN : g (gridPt ⟨N, by omega⟩) = g (gridPt ⟨0, by omega⟩) := by
      rw [h0, hNpt, hg01]
    rw [hgN]
    let k0 : Fin N := ⟨0, hNpos⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    have hrest : ∑ k ∈ Finset.univ.erase k0, ψ k (TauCeti.unitToCircle t) • coeff k =
        ∑ k ∈ Finset.univ.erase k0,
          ((tentFun N ⟨k.val, by omega⟩ t : ℝ) : ℂ) • g (gridPt ⟨k.val, by omega⟩) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkne : k.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      simp only [ψ, Path.toCircle_unitToCircle, Path.coe_mk_mk, hLoop, hkne, ↓reduceIte, coeff]
    rw [hrest]
    have hhead : ψ k0 (TauCeti.unitToCircle t) • coeff k0 =
        ((tentFun N ⟨0, by omega⟩ t : ℝ) : ℂ) • g (gridPt ⟨0, by omega⟩) +
        ((tentFun N ⟨N, by omega⟩ t : ℝ) : ℂ) • g (gridPt ⟨0, by omega⟩) := by
      simp only [ψ, Path.toCircle_unitToCircle, Path.coe_mk_mk, hLoop, k0, ↓reduceIte, coeff]
      change ((tentFun N ⟨0, by omega⟩ t + tentFun N ⟨N, by omega⟩ t : ℝ) : ℂ) •
        g (gridPt ⟨0, by omega⟩) = _
      rw [Complex.ofReal_add, add_smul]
    rw [hhead]; abel
  have h1 : ‖crossedIdToCircle A x (TauCeti.unitToCircle t) -
      ∑ k : Fin N, ψ k (TauCeti.unitToCircle t) • coeff k‖ ≤ ε / 4 := by
    rw [hval, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin N, (crossedIdToCircle ℂ (p k) (TauCeti.unitToCircle t) • coeff k -
            ψ k (TauCeti.unitToCircle t) • coeff k)‖
        ≤ ∑ k : Fin N, ‖(crossedIdToCircle ℂ (p k) (TauCeti.unitToCircle t) -
            ψ k (TauCeti.unitToCircle t)) • coeff k‖ := by
          simpa [sub_smul] using norm_sum_le Finset.univ
            (fun k : Fin N ↦ (crossedIdToCircle ℂ (p k) (TauCeti.unitToCircle t) -
              ψ k (TauCeti.unitToCircle t)) • coeff k)
      _ ≤ ∑ k : Fin N, (ε / 4) / (N : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul]
          have hpt :
              ‖crossedIdToCircle ℂ (p k) (TauCeti.unitToCircle t) -
                  ψ k (TauCeti.unitToCircle t)‖ ≤
                ‖crossedIdToCircle ℂ (p k) - ψ k‖ :=
            ContinuousMap.norm_coe_le_norm (crossedIdToCircle ℂ (p k) - ψ k)
              (TauCeti.unitToCircle t)
          have hlt :
              ‖crossedIdToCircle ℂ (p k) (TauCeti.unitToCircle t) -
                  ψ k (TauCeti.unitToCircle t)‖ ≤
                (ε / 4) / ((N : ℝ) * (‖coeff k‖ + 1)) := le_trans hpt (le_of_lt (hp k))
          calc ‖crossedIdToCircle ℂ (p k) (TauCeti.unitToCircle t) -
                  ψ k (TauCeti.unitToCircle t)‖ * ‖coeff k‖
              ≤ (ε / 4) / ((N : ℝ) * (‖coeff k‖ + 1)) * ‖coeff k‖ :=
                mul_le_mul_of_nonneg_right hlt (norm_nonneg _)
            _ ≤ (ε / 4) / ((N : ℝ) * (‖coeff k‖ + 1)) * (‖coeff k‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (ε / 4) / (N : ℝ) := by
                have hpos1 : ‖coeff k‖ + 1 ≠ 0 := by positivity
                field_simp
      _ = ε / 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hNposR.ne']
  have h2 :
      ‖(∑ k : Fin N, ψ k (TauCeti.unitToCircle t) • coeff k) -
          f (TauCeti.unitToCircle t)‖ ≤ ε / 4 := by
    rw [hsum_approx]
    change ‖(∑ k : Fin (N + 1), ((tentFun N k t : ℝ) : ℂ) • g (gridPt k)) - g t‖ ≤ ε / 4
    have hgt : g t = ∑ k : Fin (N + 1), ((tentFun N k t : ℝ) : ℂ) • g t := by
      rw [← Finset.sum_smul]
      have hsumC : (∑ k : Fin (N + 1), ((tentFun N k t : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, sum_tentFun hNpos t, Complex.ofReal_one]
      rw [hsumC, one_smul]
    conv_lhs => rw [hgt, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin (N + 1), (((tentFun N k t : ℝ) : ℂ) • g (gridPt k) -
            ((tentFun N k t : ℝ) : ℂ) • g t)‖
        ≤ ∑ k : Fin (N + 1), ‖((tentFun N k t : ℝ) : ℂ) • (g (gridPt k) - g t)‖ := by
          simpa [smul_sub] using norm_sum_le Finset.univ
            (fun k ↦ ((tentFun N k t : ℝ) : ℂ) • (g (gridPt k) - g t))
      _ = ∑ k : Fin (N + 1), tentFun N k t * ‖g (gridPt k) - g t‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (tentFun_nonneg N k t)]
      _ ≤ ∑ k : Fin (N + 1), tentFun N k t * (ε / 4) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hpos : 0 < tentFun N k t
          · refine mul_le_mul_of_nonneg_left (le_of_lt ?_) (tentFun_nonneg N k t)
            rw [← dist_eq_norm]
            refine hδ ?_
            change |(k : ℝ) / (N : ℝ) - (t : ℝ)| < δ
            rw [abs_sub_comm]
            exact lt_trans (dist_lt_of_tentFun_pos hNpos k t hpos) hinv_lt
          · have h0 : tentFun N k t = 0 :=
              le_antisymm (not_lt.mp hpos) (tentFun_nonneg N k t)
            rw [h0, zero_mul, zero_mul]
      _ = ε / 4 := by rw [← Finset.sum_mul, sum_tentFun hNpos t, one_mul]
  change ‖crossedIdToCircle A x (TauCeti.unitToCircle t) - f (TauCeti.unitToCircle t)‖ ≤ ε / 2
  calc ‖crossedIdToCircle A x (TauCeti.unitToCircle t) - f (TauCeti.unitToCircle t)‖
      = ‖(crossedIdToCircle A x (TauCeti.unitToCircle t) -
            ∑ k : Fin N, ψ k (TauCeti.unitToCircle t) • coeff k) +
          ((∑ k : Fin N, ψ k (TauCeti.unitToCircle t) • coeff k) -
            f (TauCeti.unitToCircle t))‖ := by
        congr 1; abel
    _ ≤ ‖crossedIdToCircle A x (TauCeti.unitToCircle t) -
            ∑ k : Fin N, ψ k (TauCeti.unitToCircle t) • coeff k‖ +
        ‖(∑ k : Fin N, ψ k (TauCeti.unitToCircle t) • coeff k) - f (TauCeti.unitToCircle t)‖ :=
        norm_add_le _ _
    _ ≤ ε / 4 + ε / 4 := add_le_add h1 h2
    _ = ε / 2 := by ring

end TrivialCrossedProduct

/-! ### Unital Bott Periodicity via the Toeplitz Kernel $\mathcal{T}_0(A)$ -/

section UnitalBott

/-- Canonical evaluation retraction $\varepsilon_A : \mathcal{T}(A, \mathrm{id}) \to A$ sending
`ofA a ↦ a` and `isometryV ↦ 1`. -/
noncomputable def toeplitzIdEvalOne (A : Type u) [CStarAlgebra A] :
    ToeplitzExt A (StarAlgEquiv.refl ℂ A) →⋆ₐ[ℂ] A :=
  ToeplitzExt.lift (StarAlgHom.id ℂ A) (1 : A) (by simp) (fun _ ↦ by simp)

/-- The evaluation retraction `toeplitzIdEvalOne` acts as the identity on `ToeplitzExt.ofA`. -/
@[simp] lemma toeplitzIdEvalOne_ofA {A : Type u} [CStarAlgebra A] (a : A) :
    toeplitzIdEvalOne A (ToeplitzExt.ofA A (StarAlgEquiv.refl ℂ A) a) = a :=
  ToeplitzExt.lift_ofA _ _ _ _ a

/-- The evaluation retraction `toeplitzIdEvalOne` sends the generating isometry `isometryV` to
`1`. -/
@[simp] lemma toeplitzIdEvalOne_isometryV (A : Type u) [CStarAlgebra A] :
    toeplitzIdEvalOne A (ToeplitzExt.isometryV A (StarAlgEquiv.refl ℂ A)) = 1 :=
  ToeplitzExt.lift_isometryV _ _ _ _

/-- `toeplitzIdEvalOne A` factors as evaluation at `1 : Circle` after `crossedIdToCircle A` and
the Toeplitz quotient map. -/
lemma toeplitzIdEvalOne_eq_eval_quotient (A : Type u) [CStarAlgebra A] :
    toeplitzIdEvalOne A =
      (circleEval A 1).comp
        ((crossedIdToCircle A).comp (ToeplitzExt.quotientMap A (StarAlgEquiv.refl ℂ A))) := by
  refine ToeplitzExt.hom_ext (fun a ↦ ?_) ?_
  · simp
  · simp [Circle.coe_one]

private lemma toeplitzIdEvalOne_natural {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) :
    (toeplitzIdEvalOne B).comp
        (ToeplitzExt.map (α := StarAlgEquiv.refl ℂ A) (β := StarAlgEquiv.refl ℂ B)
          f (starAlgEquiv_refl_comm f)) =
      f.comp (toeplitzIdEvalOne A) := by
  refine ToeplitzExt.hom_ext (fun a ↦ ?_) ?_
  · change toeplitzIdEvalOne B
      (ToeplitzExt.map (α := StarAlgEquiv.refl ℂ A) (β := StarAlgEquiv.refl ℂ B)
        f (starAlgEquiv_refl_comm f) (ToeplitzExt.ofA A (StarAlgEquiv.refl ℂ A) a)) =
      f (toeplitzIdEvalOne A (ToeplitzExt.ofA A (StarAlgEquiv.refl ℂ A) a))
    rw [ToeplitzExt.map_ofA, toeplitzIdEvalOne_ofA, toeplitzIdEvalOne_ofA]
  · change toeplitzIdEvalOne B
      (ToeplitzExt.map (α := StarAlgEquiv.refl ℂ A) (β := StarAlgEquiv.refl ℂ B)
        f (starAlgEquiv_refl_comm f) (ToeplitzExt.isometryV A (StarAlgEquiv.refl ℂ A))) =
      f (toeplitzIdEvalOne A (ToeplitzExt.isometryV A (StarAlgEquiv.refl ℂ A)))
    rw [ToeplitzExt.map_isometryV, toeplitzIdEvalOne_isometryV, toeplitzIdEvalOne_isometryV,
      map_one]

/-- The Toeplitz kernel $\mathcal{T}_0(A) = \ker(\varepsilon_A)$ as a `NonUnitalStarSubalgebra`. -/
noncomputable def toeplitzKernelSubalg (A : Type u) [CStarAlgebra A] :
    NonUnitalStarSubalgebra ℂ (ToeplitzExt A (StarAlgEquiv.refl ℂ A)) where
  carrier := {x | toeplitzIdEvalOne A x = 0}
  add_mem' {x y} hx hy := by
    change toeplitzIdEvalOne A (x + y) = 0; rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero (toeplitzIdEvalOne A)
  mul_mem' {x y} hx _ := by
    change toeplitzIdEvalOne A (x * y) = 0; rw [map_mul, hx, zero_mul]
  smul_mem' c {x} hx := by
    change toeplitzIdEvalOne A (c • x) = 0; rw [map_smul, hx, smul_zero]
  star_mem' {x} hx := by
    change toeplitzIdEvalOne A (star x) = 0; rw [map_star, hx, star_zero]

/-- The Toeplitz kernel `toeplitzKernelSubalg A` is closed in `ToeplitzExt A (refl)`. -/
instance isClosed_toeplitzKernelSubalg (A : Type u) [CStarAlgebra A] :
    IsClosed (toeplitzKernelSubalg A : Set (ToeplitzExt A (StarAlgEquiv.refl ℂ A))) :=
  isClosed_eq (map_continuous (toeplitzIdEvalOne A)) continuous_const

/-- The Toeplitz kernel $C^*$-algebra $\mathcal{T}_0(A)$. -/
abbrev ToeplitzKernel (A : Type u) [CStarAlgebra A] : Type u :=
  toeplitzKernelSubalg A

/-- Inclusion $\mathcal{T}_0(A) \hookrightarrow \mathcal{T}(A, \mathrm{id})$. -/
noncomputable def toeplitzKernelIncl (A : Type u) [CStarAlgebra A] :
    ToeplitzKernel A →⋆ₙₐ[ℂ] ToeplitzExt A (StarAlgEquiv.refl ℂ A) where
  toFun x := x.val
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- The canonical inclusion `toeplitzKernelIncl A` of $\mathcal{T}_0(A)$ into
$\mathcal{T}(A, \mathrm{id})$ is injective. -/
lemma toeplitzKernelIncl_injective (A : Type u) [CStarAlgebra A] :
    Function.Injective (toeplitzKernelIncl A) :=
  fun _ _ h ↦ Subtype.ext h

/-- Exactness of the split sequence $0 \to \mathcal{T}_0(A) \to \mathcal{T}(A, \mathrm{id}) \to A$
at the middle term: the kernel of `toeplitzIdEvalOne A` equals the range of
`toeplitzKernelIncl A`. -/
lemma toeplitzKernel_split_exact (A : Type u) [CStarAlgebra A]
    (x : ToeplitzExt A (StarAlgEquiv.refl ℂ A)) :
    (toeplitzIdEvalOne A).toNonUnitalStarAlgHom x = 0 ↔
      x ∈ Set.range (toeplitzKernelIncl A) :=
  ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩

/-- $K_0(\mathcal{T}_0(A)) = 0$ via `NonUnitalK0.map_toeplitzOfA_bijective` and split exactness. -/
theorem NonUnitalK0.toeplitzKernel_eq_zero (A : Type u) [CStarAlgebra A]
    (x : NonUnitalK0 (ToeplitzKernel A)) : x = 0 := by
  have hcomp : (toeplitzIdEvalOne A).toNonUnitalStarAlgHom.comp
      (ToeplitzExt.ofA A (StarAlgEquiv.refl ℂ A)).toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ A :=
    NonUnitalStarAlgHom.ext fun a ↦ toeplitzIdEvalOne_ofA a
  have hsec : ∀ z : A, (toeplitzIdEvalOne A).toNonUnitalStarAlgHom
      ((ToeplitzExt.ofA A (StarAlgEquiv.refl ℂ A)).toNonUnitalStarAlgHom z) = z :=
    fun z ↦ toeplitzIdEvalOne_ofA z
  have hinj_j : Function.Injective (NonUnitalK0.map (toeplitzKernelIncl A)) :=
    NonUnitalK0.splitExact_injective (toeplitzKernelIncl_injective A) hsec
      (toeplitzKernel_split_exact A)
  have hker : NonUnitalK0.map (toeplitzIdEvalOne A).toNonUnitalStarAlgHom
      (NonUnitalK0.map (toeplitzKernelIncl A) x) = 0 :=
    (NonUnitalK0.splitExact_ker_eq_range (toeplitzKernelIncl_injective A) hsec
      (toeplitzKernel_split_exact A) _).mpr ⟨x, rfl⟩
  have hbij_ofA : Function.Bijective
      (NonUnitalK0.map (ToeplitzExt.ofA A (StarAlgEquiv.refl ℂ A)).toNonUnitalStarAlgHom) :=
    NonUnitalK0.map_toeplitzOfA_bijective A (StarAlgEquiv.refl ℂ A)
  have hleft_inv : (NonUnitalK0.map (toeplitzIdEvalOne A).toNonUnitalStarAlgHom).comp
      (NonUnitalK0.map (ToeplitzExt.ofA A (StarAlgEquiv.refl ℂ A)).toNonUnitalStarAlgHom) =
      AddMonoidHom.id _ := by
    rw [← NonUnitalK0.map_comp, hcomp, NonUnitalK0.map_id]
  have hinj_q : Function.Injective
      (NonUnitalK0.map (toeplitzIdEvalOne A).toNonUnitalStarAlgHom) := by
    intro y₁ y₂ hy
    obtain ⟨a₁, rfl⟩ := hbij_ofA.2 y₁
    obtain ⟨a₂, rfl⟩ := hbij_ofA.2 y₂
    have ha : a₁ = a₂ := by
      have h1 := DFunLike.congr_fun hleft_inv a₁
      have h2 := DFunLike.congr_fun hleft_inv a₂
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h1 h2
      rw [← h1, ← h2, hy]
    rw [ha]
  exact hinj_j (hinj_q (by rw [hker, map_zero, map_zero]))

/-- $K_1(\mathcal{T}_0(A)) = 0$ via `NonUnitalK1.map_toeplitzOfA_bijective` and split exactness. -/
theorem NonUnitalK1.toeplitzKernel_eq_zero (A : Type u) [CStarAlgebra A]
    (x : NonUnitalK1 (ToeplitzKernel A)) : x = 0 := by
  have hcomp : (toeplitzIdEvalOne A).toNonUnitalStarAlgHom.comp
      (ToeplitzExt.ofA A (StarAlgEquiv.refl ℂ A)).toNonUnitalStarAlgHom =
      NonUnitalStarAlgHom.id ℂ A :=
    NonUnitalStarAlgHom.ext fun a ↦ toeplitzIdEvalOne_ofA a
  have hsec : ∀ z : A, (toeplitzIdEvalOne A).toNonUnitalStarAlgHom
      ((ToeplitzExt.ofA A (StarAlgEquiv.refl ℂ A)).toNonUnitalStarAlgHom z) = z :=
    fun z ↦ toeplitzIdEvalOne_ofA z
  have hinj_j : Function.Injective (NonUnitalK1.map (toeplitzKernelIncl A)) :=
    NonUnitalK1.splitExact_injective (toeplitzKernelIncl_injective A) hsec
      (toeplitzKernel_split_exact A)
  have hker : NonUnitalK1.map (toeplitzIdEvalOne A).toNonUnitalStarAlgHom
      (NonUnitalK1.map (toeplitzKernelIncl A) x) = 0 :=
    (NonUnitalK1.splitExact_ker_eq_range (toeplitzKernelIncl_injective A) hsec
      (toeplitzKernel_split_exact A) _).mpr ⟨x, rfl⟩
  have hbij_ofA : Function.Bijective
      (NonUnitalK1.map (ToeplitzExt.ofA A (StarAlgEquiv.refl ℂ A)).toNonUnitalStarAlgHom) :=
    NonUnitalK1.map_toeplitzOfA_bijective A (StarAlgEquiv.refl ℂ A)
  have hleft_inv : (NonUnitalK1.map (toeplitzIdEvalOne A).toNonUnitalStarAlgHom).comp
      (NonUnitalK1.map (ToeplitzExt.ofA A (StarAlgEquiv.refl ℂ A)).toNonUnitalStarAlgHom) =
      AddMonoidHom.id _ := by
    rw [← NonUnitalK1.map_comp, hcomp, NonUnitalK1.map_id]
  have hinj_q : Function.Injective
      (NonUnitalK1.map (toeplitzIdEvalOne A).toNonUnitalStarAlgHom) := by
    intro y₁ y₂ hy
    obtain ⟨a₁, rfl⟩ := hbij_ofA.2 y₁
    obtain ⟨a₂, rfl⟩ := hbij_ofA.2 y₂
    have ha : a₁ = a₂ := by
      have h1 := DFunLike.congr_fun hleft_inv a₁
      have h2 := DFunLike.congr_fun hleft_inv a₂
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at h1 h2
      rw [← h1, ← h2, hy]
    rw [ha]
  exact hinj_j (hinj_q (by rw [hker, map_zero, map_zero]))

/-- Embedding $\mathcal{K} \otimes A \hookrightarrow \mathcal{T}_0(A)$. -/
noncomputable def compactToToeplitzKernel (A : Type u) [CStarAlgebra A] :
    CompactStabilization A →⋆ₙₐ[ℂ] ToeplitzKernel A where
  toFun k :=
    ⟨ToeplitzExt.compactEmbedding A (StarAlgEquiv.refl ℂ A) k, by
      change toeplitzIdEvalOne A (ToeplitzExt.compactEmbedding A (StarAlgEquiv.refl ℂ A) k) = 0
      rw [toeplitzIdEvalOne_eq_eval_quotient]
      have hq : ToeplitzExt.quotientMap A (StarAlgEquiv.refl ℂ A)
          (ToeplitzExt.compactEmbedding A (StarAlgEquiv.refl ℂ A) k) = 0 :=
        DFunLike.congr_fun
          (ToeplitzExt.quotientMap_comp_compactEmbedding (α := StarAlgEquiv.refl ℂ A)) k
      simp [hq]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  map_star' _ := Subtype.ext (map_star _ _)

/-- The canonical embedding `compactToToeplitzKernel A` of $\mathcal{K} \otimes A$ into
$\mathcal{T}_0(A)$ is injective. -/
lemma compactToToeplitzKernel_injective (A : Type u) [CStarAlgebra A] :
    Function.Injective (compactToToeplitzKernel A) := fun _ _ h ↦
  ToeplitzExt.compactEmbedding_injective A (StarAlgEquiv.refl ℂ A) (congrArg Subtype.val h)

/-- Surjection $\mathcal{T}_0(A) \to SA$ sending $x \mapsto \Phi_A(\pi(x)) \circ e^{2\pi i(\cdot)}$
via `TauCeti.unitToCircle`. -/
noncomputable def toeplitzKernelToSusp (A : Type u) [CStarAlgebra A] :
    ToeplitzKernel A →⋆ₙₐ[ℂ] SuspCStar A where
  toFun x :=
    ⟨(crossedIdToCircle A (ToeplitzExt.quotientMap A (StarAlgEquiv.refl ℂ A) x.val)).comp
        TauCeti.unitToCircle,
      ⟨by
        change crossedIdToCircle A
          (ToeplitzExt.quotientMap A _ x.val) (TauCeti.unitToCircle 0) = 0
        rw [TauCeti.unitToCircle_zero]
        have h := DFunLike.congr_fun (toeplitzIdEvalOne_eq_eval_quotient A) x.val
        simp only [StarAlgHom.comp_apply, circleEval_apply] at h
        rw [← h]; exact x.property,
       by
        change crossedIdToCircle A
          (ToeplitzExt.quotientMap A _ x.val) (TauCeti.unitToCircle 1) = 0
        rw [TauCeti.unitToCircle_one]
        have h := DFunLike.congr_fun (toeplitzIdEvalOne_eq_eval_quotient A) x.val
        simp only [StarAlgHom.comp_apply, circleEval_apply] at h
        rw [← h]; exact x.property⟩⟩
  map_add' x y := Subtype.ext (ContinuousMap.ext fun t ↦ by
    change crossedIdToCircle A
        (ToeplitzExt.quotientMap A _ (x.val + y.val)) (TauCeti.unitToCircle t) =
      crossedIdToCircle A (ToeplitzExt.quotientMap A _ x.val) (TauCeti.unitToCircle t) +
      crossedIdToCircle A (ToeplitzExt.quotientMap A _ y.val) (TauCeti.unitToCircle t)
    simp only [map_add, add_apply])
  map_zero' := Subtype.ext (ContinuousMap.ext fun t ↦ by
    change crossedIdToCircle A (ToeplitzExt.quotientMap A _ 0) (TauCeti.unitToCircle t) = 0
    simp only [map_zero, zero_apply])
  map_mul' x y := Subtype.ext (ContinuousMap.ext fun t ↦ by
    change crossedIdToCircle A
        (ToeplitzExt.quotientMap A _ (x.val * y.val)) (TauCeti.unitToCircle t) =
      crossedIdToCircle A (ToeplitzExt.quotientMap A _ x.val) (TauCeti.unitToCircle t) *
      crossedIdToCircle A (ToeplitzExt.quotientMap A _ y.val) (TauCeti.unitToCircle t)
    simp only [map_mul, mul_apply])
  map_smul' c x := Subtype.ext (ContinuousMap.ext fun t ↦ by
    change crossedIdToCircle A
        (ToeplitzExt.quotientMap A _ (c • x.val)) (TauCeti.unitToCircle t) =
      c • crossedIdToCircle A (ToeplitzExt.quotientMap A _ x.val) (TauCeti.unitToCircle t)
    simp only [map_smul, smul_apply])
  map_star' x := Subtype.ext (ContinuousMap.ext fun t ↦ by
    change crossedIdToCircle A
        (ToeplitzExt.quotientMap A _ (star x.val)) (TauCeti.unitToCircle t) =
      star (crossedIdToCircle A (ToeplitzExt.quotientMap A _ x.val) (TauCeti.unitToCircle t))
    simp only [map_star, ContinuousMap.star_apply])

/-- The canonical homomorphism `toeplitzKernelToSusp A : 𝒯₀(A) → SA` is surjective. -/
lemma toeplitzKernelToSusp_surjective (A : Type u) [CStarAlgebra A] :
    Function.Surjective (toeplitzKernelToSusp A) := by
  intro g
  let γ : Path (0 : A) 0 := ⟨g.val, g.property.1, g.property.2⟩
  obtain ⟨y, hy⟩ := crossedIdToCircle_surjective A γ.toCircle
  obtain ⟨x, hx⟩ := ToeplitzExt.quotientMap_surjective A (StarAlgEquiv.refl ℂ A) y
  have hx0 : toeplitzIdEvalOne A x = 0 := by
    rw [toeplitzIdEvalOne_eq_eval_quotient]
    change crossedIdToCircle A (ToeplitzExt.quotientMap A _ x) 1 = 0
    rw [hx, hy, Path.toCircle_one]
  refine ⟨⟨x, hx0⟩, Subtype.ext (ContinuousMap.ext fun t ↦ ?_)⟩
  change crossedIdToCircle A (ToeplitzExt.quotientMap A _ x) (TauCeti.unitToCircle t) = g.val t
  rw [hx, hy, Path.toCircle_unitToCircle]
  rfl

/-- Exactness of $0 \to \mathcal{K} \otimes A \to \mathcal{T}_0(A) \to SA \to 0$ at
$\mathcal{T}_0(A)$: the kernel of `toeplitzKernelToSusp A` equals the range of
`compactToToeplitzKernel A`. -/
lemma toeplitzKernel_exact (A : Type u) [CStarAlgebra A] (x : ToeplitzKernel A) :
    toeplitzKernelToSusp A x = 0 ↔ x ∈ Set.range (compactToToeplitzKernel A) := by
  constructor
  · intro hx
    have hphi : crossedIdToCircle A
        (ToeplitzExt.quotientMap A (StarAlgEquiv.refl ℂ A) x.val) = 0 := by
      refine ContinuousMap.ext fun z ↦ ?_
      obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
      exact congrFun (congrArg DFunLike.coe (congrArg Subtype.val hx)) t
    have hq0 : ToeplitzExt.quotientMap A (StarAlgEquiv.refl ℂ A) x.val = 0 :=
      crossedIdToCircle_injective A (by rw [hphi, map_zero])
    obtain ⟨k, hk⟩ :=
      (ToeplitzExt.ker_quotientMap_eq_range_compactEmbedding A (StarAlgEquiv.refl ℂ A) x.val).mp hq0
    exact ⟨k, Subtype.ext hk⟩
  · rintro ⟨k, rfl⟩
    refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
    change crossedIdToCircle A
      (ToeplitzExt.quotientMap A _ (ToeplitzExt.compactEmbedding A _ k))
      (TauCeti.unitToCircle t) = 0
    have hq : ToeplitzExt.quotientMap A (StarAlgEquiv.refl ℂ A)
        (ToeplitzExt.compactEmbedding A (StarAlgEquiv.refl ℂ A) k) = 0 :=
      DFunLike.congr_fun
        (ToeplitzExt.quotientMap_comp_compactEmbedding (α := StarAlgEquiv.refl ℂ A)) k
    rw [hq, map_zero]; rfl

/-- Functorial map $\mathcal{T}_0(f) : \mathcal{T}_0(A) \to \mathcal{T}_0(B)$ for unital $f$. -/
private noncomputable def toeplitzKernelMap {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) : ToeplitzKernel A →⋆ₙₐ[ℂ] ToeplitzKernel B where
  toFun x :=
    ⟨ToeplitzExt.map (α := StarAlgEquiv.refl ℂ A) (β := StarAlgEquiv.refl ℂ B)
        f (starAlgEquiv_refl_comm f) x.val,
      by
        change toeplitzIdEvalOne B
          (ToeplitzExt.map (α := StarAlgEquiv.refl ℂ A) (β := StarAlgEquiv.refl ℂ B)
            f (starAlgEquiv_refl_comm f) x.val) = 0
        have h := DFunLike.congr_fun (toeplitzIdEvalOne_natural f) x.val
        simp only [StarAlgHom.comp_apply] at h
        rw [h, x.property, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  map_star' _ := Subtype.ext (map_star _ _)

/-- Connecting homomorphism $K_1(SA) \to_+ K_0(\mathcal{K} \otimes A)$ of the Toeplitz kernel
short exact sequence. -/
noncomputable def bottIndexHom (A : Type u) [CStarAlgebra A] :
    NonUnitalK1 (SuspCStar A) →+ NonUnitalK0 (CompactStabilization A) :=
  NonUnitalK1.indexMap (compactToToeplitzKernel_injective A)
    (toeplitzKernelToSusp_surjective A) (toeplitzKernel_exact A)

/-- The connecting homomorphism `bottIndexHom A : K₁(SA) →+ K₀(𝒦 ⊗ A)` is bijective. -/
lemma bottIndexHom_bijective (A : Type u) [CStarAlgebra A] :
    Function.Bijective (bottIndexHom A) := by
  constructor
  · refine (injective_iff_map_eq_zero (bottIndexHom A)).mpr fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (NonUnitalK1.indexMap_ker_eq_range
      (compactToToeplitzKernel_injective A) (toeplitzKernelToSusp_surjective A)
      (toeplitzKernel_exact A) x).mp hx
    rw [NonUnitalK1.toeplitzKernel_eq_zero A y, map_zero]
  · intro y
    have hy : NonUnitalK0.map (compactToToeplitzKernel A) y = 0 :=
      NonUnitalK0.toeplitzKernel_eq_zero A _
    exact (NonUnitalK0.ker_map_eq_range_indexMap
      (compactToToeplitzKernel_injective A) (toeplitzKernelToSusp_surjective A)
      (toeplitzKernel_exact A) y).mp hy

/-- **Unital Bott periodicity isomorphism** $\beta_A : K_1(SA) \simeq_+ K_0(A)$. -/
noncomputable def bottEquivUnital (A : Type u) [CStarAlgebra A] :
    NonUnitalK1 (SuspCStar A) ≃+ NonUnitalK0 A :=
  (AddEquiv.ofBijective (bottIndexHom A) (bottIndexHom_bijective A)).trans
    (AddEquiv.ofBijective _ (NonUnitalK0.map_cornerToCompact_bijective A)).symm

/-- Composing `bottEquivUnital A` with the corner stabilization map recovers `bottIndexHom A`. -/
lemma cornerToCompact_bottEquivUnital (A : Type u) [CStarAlgebra A]
    (x : NonUnitalK1 (SuspCStar A)) :
    NonUnitalK0.map (CompactStabilization.cornerToCompact A) (bottEquivUnital A x) =
      bottIndexHom A x :=
  (AddEquiv.ofBijective _ (NonUnitalK0.map_cornerToCompact_bijective A)).apply_symm_apply _

/-- Naturality of the corner embedding `CompactStabilization.cornerToCompact` with respect to
non-unital $\ast$-homomorphisms. -/
lemma compactStabilization_map_comp_cornerToCompact {A B : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) :
    (CompactStabilization.map φ).comp (CompactStabilization.cornerToCompact A) =
      (CompactStabilization.cornerToCompact B).comp φ := by
  refine NonUnitalStarAlgHom.ext fun a ↦ ?_
  change CompactStabilization.map φ (CompactStabilization.cornerToCompact A a) =
    CompactStabilization.cornerToCompact B (φ a)
  rw [CompactStabilization.cornerToCompact_apply, CompactStabilization.cornerToCompact_apply,
    CompactStabilization.map_single]

/-- **Naturality of unital Bott periodicity**:
$K_0(f) \circ \beta_A = \beta_B \circ K_1(Sf)$ for every unital $f : A \to⋆ₐ[ℂ] B$. -/
theorem bottEquivUnital_natural {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (f : A →⋆ₐ[ℂ] B) (x : NonUnitalK1 (SuspCStar A)) :
    NonUnitalK0.map f.toNonUnitalStarAlgHom (bottEquivUnital A x) =
      bottEquivUnital B (NonUnitalK1.map (SuspCStar.map f.toNonUnitalStarAlgHom) x) := by
  apply (NonUnitalK0.map_cornerToCompact_bijective B).1
  rw [cornerToCompact_bottEquivUnital, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
    ← compactStabilization_map_comp_cornerToCompact, NonUnitalK0.map_comp, AddMonoidHom.comp_apply,
    cornerToCompact_bottEquivUnital]
  refine NonUnitalK1.indexMap_natural
    (compactToToeplitzKernel_injective A) (toeplitzKernelToSusp_surjective A)
    (toeplitzKernel_exact A)
    (compactToToeplitzKernel_injective B) (toeplitzKernelToSusp_surjective B)
    (toeplitzKernel_exact B)
    (CompactStabilization.map f.toNonUnitalStarAlgHom) (toeplitzKernelMap f)
    (SuspCStar.map f.toNonUnitalStarAlgHom)
    (fun k ↦ Subtype.ext (DFunLike.congr_fun
      (ToeplitzExt.map_comp_compactEmbedding (α := StarAlgEquiv.refl ℂ A)
        (β := StarAlgEquiv.refl ℂ B) f (starAlgEquiv_refl_comm f)) k))
    (fun y ↦ Subtype.ext (ContinuousMap.ext fun t ↦ ?_)) x
  change f (crossedIdToCircle A (ToeplitzExt.quotientMap A _ y.val) (TauCeti.unitToCircle t)) =
    crossedIdToCircle B
      (ToeplitzExt.quotientMap B _
        (ToeplitzExt.map (α := StarAlgEquiv.refl ℂ A) (β := StarAlgEquiv.refl ℂ B)
          f (starAlgEquiv_refl_comm f) y.val)) (TauCeti.unitToCircle t)
  have h1 := DFunLike.congr_fun
    (ToeplitzExt.quotientMap_comp_map (α := StarAlgEquiv.refl ℂ A)
      (β := StarAlgEquiv.refl ℂ B) f (starAlgEquiv_refl_comm f)) y.val
  have h2 := DFunLike.congr_fun (circleMap_comp_crossedIdToCircle f)
    (ToeplitzExt.quotientMap A (StarAlgEquiv.refl ℂ A) y.val)
  have h3 := congrArg (fun g : C(Circle, B) ↦ g (TauCeti.unitToCircle t)) h2
  change f (crossedIdToCircle A (ToeplitzExt.quotientMap A _ y.val) (TauCeti.unitToCircle t)) =
    crossedIdToCircle B
      (IntCrossedProduct.map (α := StarAlgEquiv.refl ℂ A) (β := StarAlgEquiv.refl ℂ B)
        f (starAlgEquiv_refl_comm f) (ToeplitzExt.quotientMap A _ y.val))
      (TauCeti.unitToCircle t) at h3
  rw [h3]
  exact congrArg (fun u ↦ crossedIdToCircle B u (TauCeti.unitToCircle t)) h1.symm

end UnitalBott

/-! ### General (Non-Unital) Bott Periodicity via Unitization Split Exactness -/

section NonUnitalBott

/-- Universe-`u` copy of `ℂ` as `PUnit.{u + 1} →ᵇ ℂ`, keeping all algebras in the split
unitization sequence in the same universe `u`. -/
abbrev ScalarCStar : Type u := BoundedContinuousFunction PUnit.{u + 1} ℂ

/-- Unital scalar projection $\widetilde{A} \to \mathbb{C}_u$. -/
noncomputable def unitFstLift (A : Type u) [NonUnitalCStarAlgebra A] :
    Unitization ℂ A →⋆ₐ[ℂ] ScalarCStar.{u} where
  toFun x := BoundedContinuousFunction.const PUnit.{u + 1} x.fst
  map_one' := by ext _; rfl
  map_mul' _ _ := by ext _; rfl
  map_zero' := by ext _; rfl
  map_add' _ _ := by ext _; rfl
  commutes' _ := by ext _; simp [Algebra.algebraMap_eq_smul_one]
  map_star' _ := by ext _; rfl

/-- Unital scalar section $\mathbb{C}_u \to \widetilde{A}$. -/
def unitInlLift (A : Type u) [NonUnitalCStarAlgebra A] :
    ScalarCStar.{u} →⋆ₐ[ℂ] Unitization ℂ A where
  toFun f := Unitization.inl (f PUnit.unit)
  map_one' := rfl
  map_mul' x y := by
    change Unitization.inl (x PUnit.unit * y PUnit.unit) = _
    rw [Unitization.inl_mul]
  map_zero' := rfl
  map_add' x y := by
    change Unitization.inl (x PUnit.unit + y PUnit.unit) = _
    rw [Unitization.inl_add]
  commutes' c := by
    rw [Unitization.algebraMap_eq_inl]
    change Unitization.inl ((algebraMap ℂ ScalarCStar.{u} c) PUnit.unit) = Unitization.inl c
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  map_star' _ := Unitization.inl_star _

/-- Pointwise evaluation of the scalar projection `unitFstLift A`. -/
lemma unitFstLift_apply {A : Type u} [NonUnitalCStarAlgebra A] (x : Unitization ℂ A)
    (p : PUnit.{u + 1}) : unitFstLift A x p = x.fst := rfl

/-- Evaluation formula for the scalar section `unitInlLift A`. -/
lemma unitInlLift_apply {A : Type u} [NonUnitalCStarAlgebra A] (f : ScalarCStar.{u}) :
    unitInlLift A f = Unitization.inl (f PUnit.unit) := rfl

/-- `unitInlLift A` is a right inverse (splitting section) for `unitFstLift A`. -/
lemma unitFstLift_unitInlLift (A : Type u) [NonUnitalCStarAlgebra A] (f : ScalarCStar.{u}) :
    (unitFstLift A).toNonUnitalStarAlgHom ((unitInlLift A).toNonUnitalStarAlgHom f) = f := by
  ext x; cases x
  rw [StarAlgHom.coe_toNonUnitalStarAlgHom, StarAlgHom.coe_toNonUnitalStarAlgHom,
    unitFstLift_apply, unitInlLift_apply, Unitization.fst_inl]

/-- Exactness of the split unitization sequence
$0 \to A \to \widetilde{A} \to \mathbb{C}_u \to 0$ at $\widetilde{A}$. -/
lemma unitFstLift_exact (A : Type u) [NonUnitalCStarAlgebra A] (x : Unitization ℂ A) :
    (unitFstLift A).toNonUnitalStarAlgHom x = 0 ↔
      x ∈ Set.range (Unitization.inrNonUnitalStarAlgHom ℂ A) := by
  constructor
  · intro hx
    have hfst : x.fst = 0 := congrArg (fun f : ScalarCStar.{u} ↦ f PUnit.unit) hx
    refine ⟨x.snd, ?_⟩
    have hx' := Unitization.inl_fst_add_inr_snd_eq x
    rw [hfst, Unitization.inl_zero, zero_add] at hx'
    exact hx'
  · rintro ⟨a, rfl⟩
    ext _
    exact Unitization.fst_inr ℂ a

/-- Naturality of the scalar projection `unitFstLift` under `Unitization.starMap`. -/
lemma unitFstLift_comp_starMap {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) :
    (unitFstLift B).comp (Unitization.starMap φ) = unitFstLift A := by
  refine Unitization.starAlgHom_ext (NonUnitalStarAlgHom.ext fun a ↦ ?_)
  ext _
  change (Unitization.starMap φ (a : Unitization ℂ A)).fst = ((a : Unitization ℂ A)).fst
  rw [Unitization.starMap_inr, Unitization.fst_inr, Unitization.fst_inr]

/-- Naturality of the inclusion `Unitization.inrNonUnitalStarAlgHom` under `Unitization.starMap`. -/
lemma starMap_comp_unitizationInr {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (φ : A →⋆ₙₐ[ℂ] B) :
    (Unitization.starMap φ).toNonUnitalStarAlgHom.comp (Unitization.inrNonUnitalStarAlgHom ℂ A) =
      (Unitization.inrNonUnitalStarAlgHom ℂ B).comp φ :=
  NonUnitalStarAlgHom.ext fun a ↦ Unitization.starMap_inr φ a

/-- The unital Bott map on `Unitization ℂ A` sends the image of `K₁(SA)` into the image of
`K₀(A)` under `Unitization.inrNonUnitalStarAlgHom ℂ A`. -/
lemma bottEquivUnital_maps_suspInr_into_range (A : Type u) [NonUnitalCStarAlgebra A]
    (x : NonUnitalK1 (SuspCStar A)) :
    bottEquivUnital (Unitization ℂ A)
        (NonUnitalK1.map (SuspCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) x) ∈
      Set.range (NonUnitalK0.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) := by
  let jA := Unitization.inrNonUnitalStarAlgHom ℂ A
  let qA := (unitFstLift A).toNonUnitalStarAlgHom
  let sA := (unitInlLift A).toNonUnitalStarAlgHom
  rw [← NonUnitalK0.splitExact_ker_eq_range (j := jA) (q := qA) (s := sA)
    (Unitization.inr_injective (R := ℂ)) (unitFstLift_unitInlLift A) (unitFstLift_exact A)]
  rw [bottEquivUnital_natural (unitFstLift A)]
  have hcomp : (SuspCStar.map qA).comp (SuspCStar.map jA) = 0 := by
    rw [← SuspCStar.map_comp]
    have h0 : qA.comp jA = 0 :=
      NonUnitalStarAlgHom.ext fun a ↦ (unitFstLift_exact A _).mpr ⟨a, rfl⟩
    rw [h0]
    exact NonUnitalStarAlgHom.ext fun _ ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  rw [← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp, hcomp, NonUnitalK1.map_zero_hom,
    AddMonoidHom.zero_apply, map_zero]

/-- The inverse unital Bott map on `Unitization ℂ A` sends the image of `K₀(A)` into the image of
`K₁(SA)` under `SuspCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A)`. -/
lemma bottEquivUnital_symm_maps_inr_into_range (A : Type u) [NonUnitalCStarAlgebra A]
    (y : NonUnitalK0 A) :
    (bottEquivUnital (Unitization ℂ A)).symm
        (NonUnitalK0.map (Unitization.inrNonUnitalStarAlgHom ℂ A) y) ∈
      Set.range (NonUnitalK1.map (SuspCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A))) := by
  let jA := Unitization.inrNonUnitalStarAlgHom ℂ A
  let qA := (unitFstLift A).toNonUnitalStarAlgHom
  let sA := (unitInlLift A).toNonUnitalStarAlgHom
  have hsecS : ∀ g : SuspCStar ScalarCStar.{u},
      SuspCStar.map qA (SuspCStar.map sA g) = g := fun g ↦
    Subtype.ext (ContinuousMap.ext fun t ↦ unitFstLift_unitInlLift A (g.val t))
  rw [← NonUnitalK1.splitExact_ker_eq_range
    (j := SuspCStar.map jA) (q := SuspCStar.map qA) (s := SuspCStar.map sA)
    (SuspCStar.map_injective (Unitization.inr_injective (R := ℂ)))
    hsecS (SuspCStar.exact (Unitization.inr_injective (R := ℂ)) (unitFstLift_exact A))]
  apply (bottEquivUnital ScalarCStar.{u}).injective
  rw [map_zero, ← bottEquivUnital_natural (unitFstLift A), AddEquiv.apply_symm_apply]
  exact (NonUnitalK0.splitExact_ker_eq_range (j := jA) (q := qA) (s := sA)
    (Unitization.inr_injective (R := ℂ)) (unitFstLift_unitInlLift A)
    (unitFstLift_exact A) _).mpr ⟨y, rfl⟩

/-- Underlying function of the general Bott periodicity isomorphism `bottEquiv`. -/
noncomputable def bottEquivFun (A : Type u) [NonUnitalCStarAlgebra A]
    (x : NonUnitalK1 (SuspCStar A)) : NonUnitalK0 A :=
  Classical.choose (bottEquivUnital_maps_suspInr_into_range A x)

/-- Compatibility of `bottEquivFun A` with `bottEquivUnital (Unitization ℂ A)` along
`Unitization.inrNonUnitalStarAlgHom ℂ A`. -/
lemma unitizationInr_bottEquivFun (A : Type u) [NonUnitalCStarAlgebra A]
    (x : NonUnitalK1 (SuspCStar A)) :
    NonUnitalK0.map (Unitization.inrNonUnitalStarAlgHom ℂ A) (bottEquivFun A x) =
      bottEquivUnital (Unitization ℂ A)
        (NonUnitalK1.map (SuspCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) x) :=
  Classical.choose_spec (bottEquivUnital_maps_suspInr_into_range A x)

/-- **General Bott periodicity isomorphism** $\beta_A : K_1(SA) \simeq_+ K_0(A)$ for every
(possibly non-unital) complex $C^*$-algebra `A`. -/
noncomputable def bottEquiv (A : Type u) [NonUnitalCStarAlgebra A] :
    NonUnitalK1 (SuspCStar A) ≃+ NonUnitalK0 A := by
  let jA := Unitization.inrNonUnitalStarAlgHom ℂ A
  let qA := (unitFstLift A).toNonUnitalStarAlgHom
  let sA := (unitInlLift A).toNonUnitalStarAlgHom
  have hinj0 : Function.Injective (NonUnitalK0.map jA) :=
    NonUnitalK0.splitExact_injective (j := jA) (q := qA) (s := sA)
      (Unitization.inr_injective (R := ℂ)) (unitFstLift_unitInlLift A) (unitFstLift_exact A)
  let toFun : NonUnitalK1 (SuspCStar A) →+ NonUnitalK0 A :=
    { toFun := bottEquivFun A
      map_zero' := hinj0 (by rw [unitizationInr_bottEquivFun, map_zero, map_zero, map_zero])
      map_add' := fun x y ↦ hinj0 (by
        rw [map_add, unitizationInr_bottEquivFun, unitizationInr_bottEquivFun,
          unitizationInr_bottEquivFun, map_add, map_add]) }
  have hsecS : ∀ g : SuspCStar ScalarCStar.{u},
      SuspCStar.map qA (SuspCStar.map sA g) = g := fun g ↦
    Subtype.ext (ContinuousMap.ext fun t ↦ unitFstLift_unitInlLift A (g.val t))
  have hinj1 : Function.Injective (NonUnitalK1.map (SuspCStar.map jA)) :=
    NonUnitalK1.splitExact_injective
      (j := SuspCStar.map jA) (q := SuspCStar.map qA) (s := SuspCStar.map sA)
      (SuspCStar.map_injective (Unitization.inr_injective (R := ℂ))) hsecS
      (SuspCStar.exact (Unitization.inr_injective (R := ℂ)) (unitFstLift_exact A))
  have hbij : Function.Bijective toFun := by
    constructor
    · refine (injective_iff_map_eq_zero toFun).mpr fun x hx ↦ ?_
      have h1 : bottEquivUnital (Unitization ℂ A)
          (NonUnitalK1.map (SuspCStar.map jA) x) = 0 := by
        rw [← unitizationInr_bottEquivFun A x]
        change NonUnitalK0.map jA (toFun x) = 0
        rw [hx, map_zero]
      have h2 : NonUnitalK1.map (SuspCStar.map jA) x = 0 :=
        (bottEquivUnital (Unitization ℂ A)).injective (by rw [h1, map_zero])
      exact hinj1 (by rw [h2, map_zero])
    · intro y
      obtain ⟨x, hx⟩ := bottEquivUnital_symm_maps_inr_into_range A y
      refine ⟨x, hinj0 ?_⟩
      change NonUnitalK0.map jA (bottEquivFun A x) = NonUnitalK0.map jA y
      rw [unitizationInr_bottEquivFun, hx, AddEquiv.apply_symm_apply]
  exact AddEquiv.ofBijective toFun hbij

/-- Compatibility of the general Bott isomorphism `bottEquiv A` with
`bottEquivUnital (Unitization ℂ A)` along `Unitization.inrNonUnitalStarAlgHom ℂ A`. -/
lemma unitizationInr_bottEquiv (A : Type u) [NonUnitalCStarAlgebra A]
    (x : NonUnitalK1 (SuspCStar A)) :
    NonUnitalK0.map (Unitization.inrNonUnitalStarAlgHom ℂ A) (bottEquiv A x) =
      bottEquivUnital (Unitization ℂ A)
        (NonUnitalK1.map (SuspCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) x) :=
  unitizationInr_bottEquivFun A x

/-- **Naturality of Bott periodicity**: $K_0(\varphi) \circ \beta_A = \beta_B \circ K_1(S\varphi)$
for every non-unital $\ast$-homomorphism $\varphi : A \to⋆ₙₐ[ℂ] B$. -/
theorem bottEquiv_natural {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : A →⋆ₙₐ[ℂ] B) (x : NonUnitalK1 (SuspCStar A)) :
    NonUnitalK0.map φ (bottEquiv A x) =
      bottEquiv B (NonUnitalK1.map (SuspCStar.map φ) x) := by
  let jB := Unitization.inrNonUnitalStarAlgHom ℂ B
  let qB := (unitFstLift B).toNonUnitalStarAlgHom
  let sB := (unitInlLift B).toNonUnitalStarAlgHom
  apply NonUnitalK0.splitExact_injective (j := jB) (q := qB) (s := sB)
    (Unitization.inr_injective (R := ℂ)) (unitFstLift_unitInlLift B) (unitFstLift_exact B)
  rw [unitizationInr_bottEquiv, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
    ← starMap_comp_unitizationInr φ, NonUnitalK0.map_comp, AddMonoidHom.comp_apply,
    unitizationInr_bottEquiv, bottEquivUnital_natural (Unitization.starMap φ)]
  congr 1
  have hS : (SuspCStar.map (Unitization.starMap φ).toNonUnitalStarAlgHom).comp
      (SuspCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) =
      (SuspCStar.map (Unitization.inrNonUnitalStarAlgHom ℂ B)).comp (SuspCStar.map φ) := by
    rw [← SuspCStar.map_comp, ← SuspCStar.map_comp, starMap_comp_unitizationInr φ]
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← NonUnitalK1.map_comp, ← NonUnitalK1.map_comp, hS]

end NonUnitalBott

end CStarAlgebra

end
