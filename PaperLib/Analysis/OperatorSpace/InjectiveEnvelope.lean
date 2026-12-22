module

public import PaperLib.Analysis.OperatorSpace.ChoiEffros
public import PaperLib.Analysis.CStarAlgebra.StoneNakano
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

import PaperLib.Analysis.OperatorSpace.PointwiseWeakStar
import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
import PaperLib.Analysis.CStarAlgebra.PureState

/-!
# Hamana's Injective Envelope of a Unital C⋆-Algebra

This module formalizes under standard Lean axioms Hamana's existence and uniqueness theorem for
the injective envelope of an arbitrary unital complex C⋆-algebra, universe-polymorphic unital
completely positive extension into injective C⋆-algebras, and the Gleason-cover identification of
the injective envelope of a commutative unital C⋆-algebra:

1. **Injective unital C⋆-algebras and universe-polymorphic UCP extension**: embedding an injective
   unital C⋆-algebra $I$ faithfully into $B(H_I)$ via `unitalGelfandNaimarkRep` and composing a
   UCP retraction $B(H_I) \to_{\mathrm{CP}} I$ with Arveson's Hilbert-space extension theorem
   promotes same-universe injectivity to extension from operator subsystems across universes.
2. **Existence of Hamana's injective envelope**: embedding $A$ isometrically into $M = B(H_A)$,
   pointwise-ultraweak compactness of complete contractions and Zorn's lemma yield a
   seminorm-minimal UCP $A$-fixing endomorphism $\Phi_0$ on $M$; shifted Cesàro averaging and
   telescoping prove both idempotence $\Phi_0 \circ \Phi_0 = \Phi_0$ and rigidity of its
   Choi–Effros C⋆-algebra.
3. **Uniqueness up to unique `⋆`-isomorphism**: any two injective envelopes of $A$ admit a unique
   UCP intertwining map, upgraded via the Kadison–Choi theorem to the unique intertwining
   `⋆`-algebra isomorphism.
4. **Abelian injective envelopes and separating witnesses**: $C(X, \mathbb{C})$ is injective iff
   $X$ is extremally disconnected, $C(\widehat{X}, \mathbb{C})$ is the injective envelope of
   $C(X, \mathbb{C})$, and the injective envelope of any commutative unital C⋆-algebra $A$ is
   canonically `⋆`-isomorphic to $C(\widehat{\mathrm{Spec}(A)}, \mathbb{C})$ (hence commutative),
   witnessed positively on $\mathbb{C}$ and negatively on $C([0, 1], \mathbb{C})$.

## Main declarations

- `CStarAlgebra.IsInjectiveCStarAlgebra`, `CStarAlgebra.IsInjectiveCStarAlgebra.extend_universe`,
  `CStarAlgebra.isInjectiveCStarAlgebra_continuousLinearMap`,
  `CStarAlgebra.isInjectiveCStarAlgebra_choiEffros`: injective unital C⋆-algebras, cross-universe
  UCP extension, and injectivity of $B(H)$ and its Choi–Effros fixed-point algebras.
- `CStarAlgebra.IsInjectiveEnvelope`: Hamana's injective envelope universal predicate.
- `CStarAlgebra.exists_choiEffros_injectiveEnvelope`, `CStarAlgebra.InjectiveEnvelope`,
  `CStarAlgebra.injectiveEnvelopeHom`, `CStarAlgebra.isInjectiveEnvelope_injectiveEnvelopeHom`:
  Choi–Effros realization and canonical isometric injective envelope of any unital C⋆-algebra $A$.
- `CStarAlgebra.IsInjectiveEnvelope.existsUnique_ucp`,
  `CStarAlgebra.IsInjectiveEnvelope.starAlgEquiv`,
  `CStarAlgebra.IsInjectiveEnvelope.starAlgHom_unique`: unique UCP and `⋆`-algebra isomorphism
  between any two injective envelopes of $A$.
- `ContinuousMap.isInjectiveCStarAlgebra`,
  `ContinuousMap.isInjectiveEnvelope_gleasonCoverStarAlgHom`,
  `ContinuousMap.isInjectiveCStarAlgebra_iff`, `CStarAlgebra.commInjectiveEnvelopeEquiv`,
  `CStarAlgebra.instCommCStarAlgebraInjectiveEnvelope`: Stonean characterization and commutative
  identification of `InjectiveEnvelope A`.
- `CStarAlgebra.isInjectiveCStarAlgebra_complex`,
  `CStarAlgebra.not_isInjectiveCStarAlgebra_unitInterval`: positive and negative witnesses.

## References

* Vrej Zarikian, *A Generalization of Whyburn's Theorem, and Aperiodicity for Abelian
  C*-Inclusions*, arXiv:2011.13460 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped CStarAlgebra ComplexOrder InnerProductSpace
open WeakDual

universe u v w

namespace CStarAlgebra

/-! ### 1. Injective Unital C⋆-Algebras, Universe-Polymorphic Extension, and Envelope Predicate -/

private def cpComp {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (ψ : B →CP C) (φ : A →CP B) : A →CP C where
  toLinearMap := ψ.toLinearMap.comp φ.toLinearMap
  map_cstarMatrix_nonneg' _ X hX :=
    show 0 ≤ (X.map φ).map ψ from ψ.map_cstarMatrix_nonneg _ (φ.map_cstarMatrix_nonneg _ hX)

private lemma exists_preimage_range {A I₁ : Type*} [CStarAlgebra A] [CStarAlgebra I₁]
    (κ₁ : A →⋆ₐ[ℂ] I₁) (x : OperatorSubsystem.ofStarSubalgebra κ₁.range) :
    ∃ a : A, κ₁ a = (x : I₁) := x.property

private def pushforwardRangeLinear {A I₁ I₂ : Type*} [CStarAlgebra A] [CStarAlgebra I₁]
    [CStarAlgebra I₂] {κ₁ : A →⋆ₐ[ℂ] I₁} (hκ₁ : Function.Injective κ₁) (κ₂ : A →⋆ₐ[ℂ] I₂) :
    OperatorSubsystem.ofStarSubalgebra κ₁.range →ₗ[ℂ] (⊤ : OperatorSubsystem I₂) where
  toFun x := OperatorSubsystem.topEquiv I₂ (κ₂ (exists_preimage_range κ₁ x).choose)
  map_add' x y := by
    have heq : (exists_preimage_range κ₁ (x + y)).choose =
        (exists_preimage_range κ₁ x).choose + (exists_preimage_range κ₁ y).choose :=
      hκ₁ (by
        rw [map_add, (exists_preimage_range κ₁ x).choose_spec,
          (exists_preimage_range κ₁ y).choose_spec]
        exact (exists_preimage_range κ₁ (x + y)).choose_spec)
    simp [heq, map_add]
  map_smul' c x := by
    have heq : (exists_preimage_range κ₁ (c • x)).choose =
        c • (exists_preimage_range κ₁ x).choose :=
      hκ₁ (by
        rw [map_smul, (exists_preimage_range κ₁ x).choose_spec]
        exact (exists_preimage_range κ₁ (c • x)).choose_spec)
    simp [heq, map_smul]

private lemma pushforwardRangeLinear_apply {A I₁ I₂ : Type*} [CStarAlgebra A] [CStarAlgebra I₁]
    [CStarAlgebra I₂] {κ₁ : A →⋆ₐ[ℂ] I₁} (hκ₁ : Function.Injective κ₁) (κ₂ : A →⋆ₐ[ℂ] I₂)
    (a : A) : (pushforwardRangeLinear hκ₁ κ₂ ⟨κ₁ a, ⟨a, rfl⟩⟩ : I₂) = κ₂ a := by
  let x : OperatorSubsystem.ofStarSubalgebra κ₁.range := ⟨κ₁ a, ⟨a, rfl⟩⟩
  change κ₂ (exists_preimage_range κ₁ x).choose = κ₂ a
  rw [hκ₁ (exists_preimage_range κ₁ x).choose_spec]

private lemma isUnital_pushforwardRangeLinear {A I₁ I₂ : Type*} [CStarAlgebra A] [CStarAlgebra I₁]
    [CStarAlgebra I₂] {κ₁ : A →⋆ₐ[ℂ] I₁} (hκ₁ : Function.Injective κ₁) (κ₂ : A →⋆ₐ[ℂ] I₂) :
    OperatorSubsystem.IsUnital (pushforwardRangeLinear hκ₁ κ₂) := by
  apply Subtype.ext
  have h1 : (1 : OperatorSubsystem.ofStarSubalgebra κ₁.range) = ⟨κ₁ 1, ⟨1, rfl⟩⟩ :=
    Subtype.ext (map_one κ₁).symm
  rw [h1, pushforwardRangeLinear_apply, map_one]; rfl

private lemma isCompletelyPositive_pushforwardRangeLinear {A I₁ I₂ : Type*} [CStarAlgebra A]
    [CStarAlgebra I₁] [PartialOrder I₁] [StarOrderedRing I₁]
    [CStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂]
    {κ₁ : A →⋆ₐ[ℂ] I₁} (hκ₁ : Function.Injective κ₁) (κ₂ : A →⋆ₐ[ℂ] I₂) :
    OperatorSubsystem.IsCompletelyPositive (pushforwardRangeLinear hκ₁ κ₂) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  intro k X hX
  let Y : CStarMatrix (Fin k) (Fin k) A :=
    CStarMatrix.ofMatrix (Matrix.of fun i j ↦ (exists_preimage_range κ₁ (X i j)).choose)
  have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin k) κ₁.toNonUnitalStarAlgHom) :=
    fun M₁ M₂ h ↦ by ext i j; exact hκ₁ (CStarMatrix.ext_iff.mpr h i j)
  have hY1 : CStarMatrix.mapₙₐ κ₁.toNonUnitalStarAlgHom Y =
      X.map (OperatorSubsystem.ofStarSubalgebra κ₁.range).subtype := by
    ext i j; exact (exists_preimage_range κ₁ (X i j)).choose_spec
  have hY_nonneg : 0 ≤ Y :=
    (NonUnitalStarAlgHom.map_le_map_iff
      (CStarMatrix.mapₙₐ (n := Fin k) κ₁.toNonUnitalStarAlgHom) hinj (x := 0) (y := Y)).mp
      (by rwa [map_zero, hY1])
  have hY2 : (X.map (pushforwardRangeLinear hκ₁ κ₂)).map (⊤ : OperatorSubsystem I₂).subtype =
      CStarMatrix.mapₙₐ κ₂.toNonUnitalStarAlgHom Y := by ext; rfl
  rw [hY2]
  exact map_nonneg (CStarMatrix.mapₙₐ κ₂.toNonUnitalStarAlgHom) hY_nonneg

/-- A unital complex C⋆-algebra `I : Type u` is **injective** if every unital completely positive
`ℂ`-linear map from an operator subsystem `S : OperatorSubsystem D` of a unital C⋆-algebra
`D : Type u` into `(⊤ : OperatorSubsystem I)` extends to a unital completely positive map
`Φ : D →CP I`. -/
def IsInjectiveCStarAlgebra (I : Type u) [CStarAlgebra I] [PartialOrder I]
    [StarOrderedRing I] : Prop :=
  ∀ (D : Type u) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (S : OperatorSubsystem D) (φ : S →ₗ[ℂ] (⊤ : OperatorSubsystem I)),
    OperatorSubsystem.IsUnital φ → OperatorSubsystem.IsCompletelyPositive φ →
    ∃ Φ : D →CP I, Φ 1 = 1 ∧ ∀ x : S, Φ (x : D) = (φ x : I)

@[simp, grind =] theorem isInjectiveCStarAlgebra_iff (I : Type u) [CStarAlgebra I]
    [PartialOrder I] [StarOrderedRing I] :
    IsInjectiveCStarAlgebra I ↔
      ∀ (D : Type u) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
        (S : OperatorSubsystem D) (φ : S →ₗ[ℂ] (⊤ : OperatorSubsystem I)),
        OperatorSubsystem.IsUnital φ → OperatorSubsystem.IsCompletelyPositive φ →
        ∃ Φ : D →CP I, Φ 1 = 1 ∧ ∀ x : S, Φ (x : D) = (φ x : I) := Iff.rfl

theorem isInjectiveCStarAlgebra_def (I : Type u) [CStarAlgebra I] [PartialOrder I]
    [StarOrderedRing I] :
    IsInjectiveCStarAlgebra I =
      ∀ (D : Type u) [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
        (S : OperatorSubsystem D) (φ : S →ₗ[ℂ] (⊤ : OperatorSubsystem I)),
        OperatorSubsystem.IsUnital φ → OperatorSubsystem.IsCompletelyPositive φ →
        ∃ Φ : D →CP I, Φ 1 = 1 ∧ ∀ x : S, Φ (x : D) = (φ x : I) :=
  propext (isInjectiveCStarAlgebra_iff I)

/-- **Universe-polymorphic UCP extension for injective C⋆-algebras**: if `I : Type u` satisfies
`IsInjectiveCStarAlgebra I`, then unital completely positive maps into `I` extend from operator
subsystems `S : OperatorSubsystem D` of C⋆-algebras `D : Type v` in arbitrary universes `v`. -/
theorem IsInjectiveCStarAlgebra.extend_universe {I : Type u} [CStarAlgebra I] [PartialOrder I]
    [StarOrderedRing I] (hI : IsInjectiveCStarAlgebra I) {D : Type v} [CStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] (S : OperatorSubsystem D)
    (φ : S →ₗ[ℂ] (⊤ : OperatorSubsystem I)) (hφ1 : OperatorSubsystem.IsUnital φ)
    (hφ_cp : OperatorSubsystem.IsCompletelyPositive φ) :
    ∃ Φ : D →CP I, Φ 1 = 1 ∧ ∀ x : S, Φ (x : D) = (φ x : I) := by
  let M := UniversalGNSSpace I →L[ℂ] UniversalGNSSpace I
  let π : I →⋆ₐ[ℂ] M := unitalGelfandNaimarkRep I
  have hπ_inj : Function.Injective π := injective_unitalGelfandNaimarkRep I
  obtain ⟨R, _, hR⟩ := hI M (OperatorSubsystem.ofStarSubalgebra π.range)
    (pushforwardRangeLinear hπ_inj (StarAlgHom.id ℂ I))
    (isUnital_pushforwardRangeLinear hπ_inj _)
    (isCompletelyPositive_pushforwardRangeLinear hπ_inj _)
  have hRπ (a : I) : R (π a) = a := by
    simpa [pushforwardRangeLinear_apply hπ_inj] using hR ⟨π a, ⟨a, rfl⟩⟩
  let φ_M : S.carrier →ₗ[ℂ] M :=
    { toFun := fun x ↦ π (φ ⟨x.val, x.property⟩ : I)
      map_add' := fun x y ↦ by
        change π (φ (⟨x.val, x.property⟩ + ⟨y.val, y.property⟩) : I) =
            π (φ ⟨x.val, x.property⟩ : I) + π (φ ⟨y.val, y.property⟩ : I)
        rw [map_add]; exact map_add π _ _
      map_smul' := fun c x ↦ by
        change π (φ (c • ⟨x.val, x.property⟩) : I) = c • π (φ ⟨x.val, x.property⟩ : I)
        rw [map_smul]; exact map_smul π c _ }
  have hφ_M_cp : PaperLib.Submodule.IsCompletelyPositiveOn S.carrier φ_M := fun k X hX ↦ by
    let X' : CStarMatrix (Fin k) (Fin k) S := X.map fun x ↦ ⟨x.val, x.property⟩
    have heq : X.map φ_M =
        CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom
          ((X'.map φ).map (⊤ : OperatorSubsystem I).subtype) := by ext; rfl
    rw [heq]; exact map_nonneg (CStarMatrix.mapₙₐ π.toNonUnitalStarAlgHom) (hφ_cp k X' hX)
  obtain ⟨Ψ, hΨ⟩ :=
    PaperLib.Submodule.exists_cp_extension_hilbert S.carrier S.isOperatorSystem φ_M hφ_M_cp
  refine ⟨cpComp R Ψ, ?_, fun x ↦ ?_⟩
  · change R (Ψ ((⟨1, S.one_mem'⟩ : S.carrier) : D)) = 1
    rw [hΨ ⟨1, S.one_mem'⟩]
    change R (π (φ 1 : I)) = 1
    have h1 : (φ 1 : I) = 1 := congrArg Subtype.val hφ1
    rw [h1, hRπ 1]
  · change R (Ψ (⟨x.val, x.property⟩ : S.carrier)) = (φ x : I)
    rw [hΨ ⟨x.val, x.property⟩]; exact hRπ (φ x : I)

/-- Any injective `⋆`-homomorphism `κ₁ : A →⋆ₐ[ℂ] I₁` and arbitrary `⋆`-homomorphism
`κ₂ : A →⋆ₐ[ℂ] I₂` into an injective C⋆-algebra `I₂` admit a UCP intertwining map
`φ : I₁ →CP I₂` satisfying `φ 1 = 1` and `φ (κ₁ a) = κ₂ a`. -/
theorem IsInjectiveCStarAlgebra.exists_ucp_of_injective_starAlgHom {A : Type u} {I₁ : Type v}
    {I₂ : Type w} [CStarAlgebra A] [CStarAlgebra I₁] [PartialOrder I₁] [StarOrderedRing I₁]
    [CStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂] (hI₂ : IsInjectiveCStarAlgebra I₂)
    {κ₁ : A →⋆ₐ[ℂ] I₁} (hκ₁ : Function.Injective κ₁) (κ₂ : A →⋆ₐ[ℂ] I₂) :
    ∃ φ : I₁ →CP I₂, φ 1 = 1 ∧ ∀ a : A, φ (κ₁ a) = κ₂ a := by
  obtain ⟨φ, hφ1, hφ⟩ := hI₂.extend_universe (OperatorSubsystem.ofStarSubalgebra κ₁.range)
    (pushforwardRangeLinear hκ₁ κ₂) (isUnital_pushforwardRangeLinear hκ₁ κ₂)
    (isCompletelyPositive_pushforwardRangeLinear hκ₁ κ₂)
  exact ⟨φ, hφ1, fun a ↦ (hφ ⟨κ₁ a, ⟨a, rfl⟩⟩).trans (pushforwardRangeLinear_apply hκ₁ κ₂ a)⟩

/-- Injectivity of unital C⋆-algebras is preserved under `⋆`-algebra isomorphisms across arbitrary
universes. -/
theorem IsInjectiveCStarAlgebra.of_starAlgEquiv {I₁ : Type u} {I₂ : Type v}
    [CStarAlgebra I₁] [PartialOrder I₁] [StarOrderedRing I₁]
    [CStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂]
    (hI₁ : IsInjectiveCStarAlgebra I₁) (e : I₁ ≃⋆ₐ[ℂ] I₂) :
    IsInjectiveCStarAlgebra I₂ := by
  intro D _ _ _ S φ hφ1 hφ_cp
  let ψ : S →ₗ[ℂ] (⊤ : OperatorSubsystem I₁) :=
    (OperatorSubsystem.mapTop e.symm.toStarAlgHom.toLinearMap).comp φ
  have hψ1 : OperatorSubsystem.IsUnital ψ := Subtype.ext (by
    rw [LinearMap.comp_apply, OperatorSubsystem.coe_mapTop,
      show (φ 1 : I₂) = 1 from congrArg Subtype.val hφ1]
    exact map_one e.symm)
  have hψ_cp : OperatorSubsystem.IsCompletelyPositive ψ := fun k X hX ↦ by
    have heq : (X.map ψ).map (⊤ : OperatorSubsystem I₁).subtype =
        CStarMatrix.mapₙₐ e.symm.toStarAlgHom.toNonUnitalStarAlgHom
          ((X.map φ).map (⊤ : OperatorSubsystem I₂).subtype) := by
      ext; simp [ψ, OperatorSubsystem.coe_mapTop]
    rw [heq]
    exact map_nonneg (CStarMatrix.mapₙₐ e.symm.toStarAlgHom.toNonUnitalStarAlgHom) (hφ_cp k X hX)
  obtain ⟨Φ₁, hΦ₁_one, hΦ₁⟩ := hI₁.extend_universe S ψ hψ1 hψ_cp
  refine ⟨cpComp (CompletelyPositiveMap.ofClass e.toStarAlgHom) Φ₁, ?_, fun x ↦ ?_⟩
  · change e (Φ₁ 1) = 1; rw [hΦ₁_one, map_one]
  · change e (Φ₁ (x : D)) = (φ x : I₂)
    rw [hΦ₁ x, LinearMap.comp_apply, OperatorSubsystem.coe_mapTop]
    exact e.apply_symm_apply (φ x : I₂)

/-- By Arveson's extension theorem, `H →L[ℂ] H` is an injective unital C⋆-algebra for every
complex Hilbert space `H`. -/
theorem isInjectiveCStarAlgebra_continuousLinearMap (H : Type u) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsInjectiveCStarAlgebra (H →L[ℂ] H) := by
  intro D _ _ _ S φ hφ1 hφ_cp
  let φ_H : S.carrier →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun x ↦ (φ ⟨x.val, x.property⟩ : H →L[ℂ] H)
      map_add' := fun x y ↦ congrArg Subtype.val (map_add φ ⟨x.val, x.property⟩ ⟨y.val, y.property⟩)
      map_smul' := fun c x ↦ congrArg Subtype.val (map_smul φ c ⟨x.val, x.property⟩) }
  obtain ⟨Ψ, hΨ⟩ := PaperLib.Submodule.exists_cp_extension_hilbert S.carrier S.isOperatorSystem φ_H
    fun k X hX ↦ hφ_cp k (X.map fun x ↦ ⟨x.val, x.property⟩) hX
  exact ⟨Ψ, (hΨ ⟨1, S.one_mem'⟩).trans (congrArg Subtype.val hφ1), fun x ↦ hΨ ⟨x.val, x.property⟩⟩

/-- Every Choi–Effros C⋆-algebra `P.ChoiEffros` of a unital completely positive idempotent `P` on
`H →L[ℂ] H` is an injective C⋆-algebra. -/
theorem isInjectiveCStarAlgebra_choiEffros {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : CompletelyPositiveMap.UCPIdempotent (H →L[ℂ] H)) :
    IsInjectiveCStarAlgebra P.ChoiEffros := by
  intro D _ _ _ S φ hφ1 hφ_cp
  let φ_H : S →ₗ[ℂ] (⊤ : OperatorSubsystem (H →L[ℂ] H)) :=
    (OperatorSubsystem.mapTop P.choiEffrosSubtypeLinear).comp φ
  have hφ_H1 : OperatorSubsystem.IsUnital φ_H := Subtype.ext (by
    rw [LinearMap.comp_apply, OperatorSubsystem.coe_mapTop,
      show (φ 1 : P.ChoiEffros) = 1 from congrArg Subtype.val hφ1,
      P.choiEffrosSubtypeLinear_apply]
    exact CompletelyPositiveMap.UCPIdempotent.ChoiEffros.val_one)
  have hφ_H_cp : OperatorSubsystem.IsCompletelyPositive φ_H := fun k X hX ↦ by
    have heq : (X.map φ_H).map (⊤ : OperatorSubsystem (H →L[ℂ] H)).subtype =
        ((X.map φ).map (⊤ : OperatorSubsystem P.ChoiEffros).subtype).map P.choiEffrosSubtype := by
      ext; simp [φ_H, OperatorSubsystem.coe_mapTop]
    rw [heq]; exact P.choiEffrosSubtype.map_cstarMatrix_nonneg _ (hφ_cp k X hX)
  obtain ⟨Ψ, hΨ1, hΨ⟩ := isInjectiveCStarAlgebra_continuousLinearMap H D S φ_H hφ_H1 hφ_H_cp
  refine ⟨cpComp P.choiEffrosProj Ψ, ?_, fun x ↦ ?_⟩
  · change P.choiEffrosProj (Ψ 1) = 1; rw [hΨ1, P.choiEffrosProj_one]
  · change P.choiEffrosProj (Ψ (x : D)) = (φ x : P.ChoiEffros)
    rw [hΨ x, LinearMap.comp_apply, OperatorSubsystem.coe_mapTop, P.choiEffrosSubtypeLinear_apply]
    exact P.choiEffrosProj_val (φ x : P.ChoiEffros)

/-- **Hamana's injective envelope predicate**: a unital `⋆`-homomorphism `κ : A →⋆ₐ[ℂ] I`
exhibits `I` as an **injective envelope** of `A` if `κ` is injective, `I` is an injective unital
C⋆-algebra, and `κ` is rigid (`∀ θ : I →CP I`, if `θ 1 = 1` and `θ (κ a) = κ a` for all `a : A`,
then `θ x = x` for all `x : I`). -/
def IsInjectiveEnvelope {A : Type u} {I : Type v} [CStarAlgebra A] [CStarAlgebra I]
    [PartialOrder I] [StarOrderedRing I] (κ : A →⋆ₐ[ℂ] I) : Prop :=
  Function.Injective κ ∧ IsInjectiveCStarAlgebra I ∧
    ∀ θ : I →CP I, θ 1 = 1 → (∀ a : A, θ (κ a) = κ a) → ∀ x : I, θ x = x

@[simp, grind =] theorem isInjectiveEnvelope_iff {A : Type u} {I : Type v} [CStarAlgebra A]
    [CStarAlgebra I] [PartialOrder I] [StarOrderedRing I] (κ : A →⋆ₐ[ℂ] I) :
    IsInjectiveEnvelope κ ↔
      Function.Injective κ ∧ IsInjectiveCStarAlgebra I ∧
        ∀ θ : I →CP I, θ 1 = 1 → (∀ a : A, θ (κ a) = κ a) → ∀ x : I, θ x = x := Iff.rfl

theorem isInjectiveEnvelope_def {A : Type u} {I : Type v} [CStarAlgebra A] [CStarAlgebra I]
    [PartialOrder I] [StarOrderedRing I] (κ : A →⋆ₐ[ℂ] I) :
    IsInjectiveEnvelope κ =
      (Function.Injective κ ∧ IsInjectiveCStarAlgebra I ∧
        ∀ θ : I →CP I, θ 1 = 1 → (∀ a : A, θ (κ a) = κ a) → ∀ x : I, θ x = x) :=
  propext (isInjectiveEnvelope_iff κ)

/-- Underlying injectivity of `κ` for `IsInjectiveEnvelope κ`. -/
theorem IsInjectiveEnvelope.injective {A : Type u} {I : Type v} [CStarAlgebra A] [CStarAlgebra I]
    [PartialOrder I] [StarOrderedRing I] {κ : A →⋆ₐ[ℂ] I} (h : IsInjectiveEnvelope κ) :
    Function.Injective κ := h.1

/-- Underlying injectivity of the target C⋆-algebra `I` for `IsInjectiveEnvelope κ`. -/
theorem IsInjectiveEnvelope.isInjectiveCStarAlgebra {A : Type u} {I : Type v} [CStarAlgebra A]
    [CStarAlgebra I] [PartialOrder I] [StarOrderedRing I] {κ : A →⋆ₐ[ℂ] I}
    (h : IsInjectiveEnvelope κ) : IsInjectiveCStarAlgebra I := h.2.1

/-- Rigidity of UCP endomorphisms fixing `κ(A)` for `IsInjectiveEnvelope κ`. -/
theorem IsInjectiveEnvelope.rigid {A : Type u} {I : Type v} [CStarAlgebra A] [CStarAlgebra I]
    [PartialOrder I] [StarOrderedRing I] {κ : A →⋆ₐ[ℂ] I} (h : IsInjectiveEnvelope κ)
    (θ : I →CP I) (hθ1 : θ 1 = 1) (hfix : ∀ a : A, θ (κ a) = κ a) (x : I) : θ x = x :=
  h.2.2 θ hθ1 hfix x

/-- Every injective C⋆-algebra is its own injective envelope via `StarAlgHom.id ℂ I`. -/
theorem IsInjectiveCStarAlgebra.isInjectiveEnvelope_id {I : Type u} [CStarAlgebra I]
    [PartialOrder I] [StarOrderedRing I] (hI : IsInjectiveCStarAlgebra I) :
    IsInjectiveEnvelope (StarAlgHom.id ℂ I) :=
  ⟨Function.injective_id, hI, fun _ _ hfix x ↦ hfix x⟩

/-- Precomposing an injective envelope `κ : B →⋆ₐ[ℂ] I` with a `⋆`-algebra isomorphism
`e : A ≃⋆ₐ[ℂ] B` yields an injective envelope of `A`. -/
theorem IsInjectiveEnvelope.comp_starAlgEquiv {A : Type u} {B : Type v} {I : Type w}
    [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra I] [PartialOrder I] [StarOrderedRing I]
    {κ : B →⋆ₐ[ℂ] I} (hκ : IsInjectiveEnvelope κ) (e : A ≃⋆ₐ[ℂ] B) :
    IsInjectiveEnvelope (κ.comp e.toStarAlgHom) :=
  ⟨hκ.injective.comp e.injective, hκ.isInjectiveCStarAlgebra, fun θ hθ1 hfix ↦
    hκ.rigid θ hθ1 fun b ↦ by simpa using hfix (e.symm b)⟩

/-! ### 2. Existence of Hamana's Injective Envelope via Minimal Projections -/

section Existence

private abbrev EndPW (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type u :=
  ContinuousLinearMapPointwiseUltraweak (H →L[ℂ] H) H

section ExistenceHelpers

variable {A H : Type u} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private def aProjectionsSet (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Set (EndPW H) :=
  completeContractionsSet (H →L[ℂ] H) H ∩
    {Φ | ∀ (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)),
      0 ≤ X → 0 ≤ X.map Φ.toCLM.toLinearMap} ∩
    {Φ | ∀ x ∈ ({1} : Set (H →L[ℂ] H)), Φ.toCLM x = x} ∩
    {Φ | ∀ x ∈ Set.range π, Φ.toCLM x = x}

private lemma isClosed_aProjectionsSet (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed (aProjectionsSet π) :=
  ((isClosed_completeContractionsSet.inter isClosed_completelyPositive).inter
    (isClosed_fixingSet {1} id)).inter (isClosed_fixingSet (Set.range π) id)

private lemma isCompact_aProjectionsSet (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsCompact (aProjectionsSet π) :=
  isCompact_completeContractionsSet.of_isClosed_subset (isClosed_aProjectionsSet π)
    fun _ h ↦ h.1.1.1

private lemma one_mem_aProjectionsSet (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    (1 : EndPW H) ∈ aProjectionsSet π := by
  refine ⟨⟨⟨one_mem_completeContractionsSubsemigroup, fun k X hX ↦ ?_⟩, fun _ _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩
  have heq : X.map (1 : EndPW H).toCLM.toLinearMap = X := by ext; rfl
  rwa [heq]

private lemma mul_mem_aProjectionsSet {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Φ Ψ : EndPW H}
    (hΦ : Φ ∈ aProjectionsSet π) (hΨ : Ψ ∈ aProjectionsSet π) :
    Φ * Ψ ∈ aProjectionsSet π := by
  refine ⟨⟨⟨(completeContractionsSubsemigroup H).mul_mem hΦ.1.1.1 hΨ.1.1.1,
    fun k X hX ↦ ?_⟩, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have heq : X.map (Φ * Ψ).toCLM.toLinearMap =
        (X.map Ψ.toCLM.toLinearMap).map Φ.toCLM.toLinearMap := by ext; rfl
    rw [heq]; exact hΦ.1.1.2 k _ (hΨ.1.1.2 k X hX)
  · change Φ.toCLM (Ψ.toCLM x) = x; rw [hΨ.1.2 x hx, hΦ.1.2 x hx]
  · change Φ.toCLM (Ψ.toCLM x) = x; rw [hΨ.2 x hx, hΦ.2 x hx]

private lemma pow_mem_aProjectionsSet {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Θ : EndPW H}
    (hΘ : Θ ∈ aProjectionsSet π) (m : ℕ) : Θ ^ m ∈ aProjectionsSet π := by
  induction m with
  | zero => simpa using one_mem_aProjectionsSet π
  | succ m ih => rw [pow_succ]; exact mul_mem_aProjectionsSet ih hΘ

private lemma convex_aProjectionsSet (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    Convex ℝ (aProjectionsSet π) := by
  intro Φ hΦ Ψ hΨ a b ha hb hab
  refine ⟨⟨⟨convex_completeContractionsSet hΦ.1.1.1 hΨ.1.1.1 ha hb hab, fun k X hX ↦ ?_⟩,
    fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have heq : X.map (a • Φ + b • Ψ).toCLM.toLinearMap =
        a • X.map Φ.toCLM.toLinearMap + b • X.map Ψ.toCLM.toLinearMap := by ext; rfl
    rw [heq]
    exact add_nonneg (smul_nonneg ha (hΦ.1.1.2 k X hX)) (smul_nonneg hb (hΨ.1.1.2 k X hX))
  · change a • Φ.toCLM x + b • Ψ.toCLM x = x
    rw [hΦ.1.2 x hx, hΨ.1.2 x hx, ← add_smul, hab, one_smul]
  · change a • Φ.toCLM x + b • Ψ.toCLM x = x
    rw [hΦ.2 x hx, hΨ.2 x hx, ← add_smul, hab, one_smul]

private lemma isClosed_normLeSet (T : H →L[ℂ] H) (r : ℝ) :
    IsClosed {Ψ : EndPW H | ‖Ψ.toCLM T‖ ≤ r} := by
  by_cases hr : 0 ≤ r
  · have heq : {Ψ : EndPW H | ‖Ψ.toCLM T‖ ≤ r} =
        ⋂ (ξ : H) (η : H), {Ψ : EndPW H | ‖⟪η, Ψ.toCLM T ξ⟫_ℂ‖ ≤ r * ‖ξ‖ * ‖η‖} := by
      ext Ψ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h ξ η ↦ ?_, fun h ↦ (Ψ.toCLM T).opNorm_le_bound hr fun ξ ↦ ?_⟩
      · calc ‖⟪η, Ψ.toCLM T ξ⟫_ℂ‖ ≤ ‖η‖ * ‖Ψ.toCLM T ξ‖ := norm_inner_le_norm _ _
          _ ≤ ‖η‖ * (r * ‖ξ‖) := by gcongr; exact (Ψ.toCLM T).le_of_opNorm_le h ξ
          _ = r * ‖ξ‖ * ‖η‖ := by ring
      · have hself := h ξ (Ψ.toCLM T ξ)
        have hsq : ‖⟪Ψ.toCLM T ξ, Ψ.toCLM T ξ⟫_ℂ‖ = ‖Ψ.toCLM T ξ‖ * ‖Ψ.toCLM T ξ‖ := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp [sq]
        rw [hsq] at hself
        rcases (norm_nonneg (Ψ.toCLM T ξ)).eq_or_lt with h0 | hpos
        · rw [← h0]; positivity
        · exact le_of_mul_le_mul_right hself hpos
    rw [heq]
    exact isClosed_iInter fun ξ ↦ isClosed_iInter fun η ↦ isClosed_le
      (Continuous.norm (ContinuousLinearMapPointwiseUltraweak.continuous_eval_inner T ξ η))
      continuous_const
  · have hemp : {Ψ : EndPW H | ‖Ψ.toCLM T‖ ≤ r} = ∅ := by
      ext Ψ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hr) (norm_nonneg _)
    rw [hemp]; exact isClosed_empty

private lemma exists_minimal_aProjection (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    ∃ Φ₀ ∈ aProjectionsSet π, ∀ Ψ ∈ aProjectionsSet π,
      (∀ T : H →L[ℂ] H, ‖Ψ.toCLM T‖ ≤ ‖Φ₀.toCLM T‖) →
      ∀ T : H →L[ℂ] H, ‖Ψ.toCLM T‖ = ‖Φ₀.toCLM T‖ := by
  let P := aProjectionsSet π
  let ord : Preorder (EndPW H) :=
    { le := fun Φ₁ Φ₂ ↦ ∀ T : H →L[ℂ] H, ‖Φ₂.toCLM T‖ ≤ ‖Φ₁.toCLM T‖
      le_refl := fun _ _ ↦ le_rfl
      le_trans := fun _ _ _ h12 h23 T ↦ (h23 T).trans (h12 T) }
  have hchain : ∀ c ⊆ P, @IsChain (EndPW H) ord.le c → ∀ y ∈ c,
      ∃ ub ∈ P, ∀ z ∈ c, ord.le z ub := by
    intro c hc hch y hy
    have _ : Nonempty c := ⟨⟨y, hy⟩⟩
    let F : c → Set (EndPW H) := fun Φ ↦
      P ∩ ⋂ T : H →L[ℂ] H, {Ψ : EndPW H | ‖Ψ.toCLM T‖ ≤ ‖Φ.val.toCLM T‖}
    have hF_closed (Φ : c) : IsClosed (F Φ) :=
      (isClosed_aProjectionsSet π).inter (isClosed_iInter fun T ↦ isClosed_normLeSet T _)
    have hF_compact (Φ : c) : IsCompact (F Φ) :=
      (isCompact_aProjectionsSet π).of_isClosed_subset (hF_closed Φ) Set.inter_subset_left
    have hF_nonempty (Φ : c) : (F Φ).Nonempty :=
      ⟨Φ.val, hc Φ.property, Set.mem_iInter.mpr fun _ ↦ Set.mem_ofPred.mpr le_rfl⟩
    have hF_dir : Directed (· ⊇ ·) F := fun Φ₁ Φ₂ ↦ by
      rcases eq_or_ne Φ₁.val Φ₂.val with heq | hne
      · refine ⟨Φ₁, le_rfl, ?_⟩; rw [Subtype.ext heq]
      · rcases hch Φ₁.property Φ₂.property hne with h12 | h21
        · refine ⟨Φ₂, fun Ψ hΨ ↦ ⟨hΨ.1, Set.mem_iInter.mpr fun T ↦ ?_⟩, le_rfl⟩
          exact Set.mem_ofPred.mpr ((Set.mem_ofPred.mp (Set.mem_iInter.mp hΨ.2 T)).trans (h12 T))
        · refine ⟨Φ₁, le_rfl, fun Ψ hΨ ↦ ⟨hΨ.1, Set.mem_iInter.mpr fun T ↦ ?_⟩⟩
          exact Set.mem_ofPred.mpr ((Set.mem_ofPred.mp (Set.mem_iInter.mp hΨ.2 T)).trans (h21 T))
    obtain ⟨ub, hub⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F hF_dir hF_nonempty hF_compact hF_closed
    exact ⟨ub, (Set.mem_iInter.mp hub ⟨y, hy⟩).1, fun z hz T ↦
      Set.mem_ofPred.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hub ⟨z, hz⟩).2 T)⟩
  obtain ⟨Φ₀, -, hmax⟩ := @zorn_le_nonempty₀ (EndPW H) ord P hchain 1 (one_mem_aProjectionsSet π)
  exact ⟨Φ₀, hmax.prop, fun Ψ hΨ hle T ↦ le_antisymm (hle T) (hmax.2 hΨ hle T)⟩

private lemma toCLM_pow_endPW (Θ : EndPW H) (m : ℕ) : (Θ ^ m).toCLM = Θ.toCLM ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, pow_succ, ContinuousLinearMapPointwiseUltraweak.toCLM_mul, ih]

private lemma toCLM_sum_endPW {ι : Type*} (s : Finset ι) (f : ι → EndPW H) :
    (∑ i ∈ s, f i).toCLM = ∑ i ∈ s, (f i).toCLM := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ hnot ih => simp [Finset.sum_insert hnot, ih]

private lemma minimal_apply_mul_apply_eq {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {Φ₀ : EndPW H}
    (hΦ₀ : Φ₀ ∈ aProjectionsSet π)
    (hmin : ∀ Ψ ∈ aProjectionsSet π,
      (∀ T : H →L[ℂ] H, ‖Ψ.toCLM T‖ ≤ ‖Φ₀.toCLM T‖) →
      ∀ T : H →L[ℂ] H, ‖Ψ.toCLM T‖ = ‖Φ₀.toCLM T‖)
    {Ψ₀ : EndPW H} (hΨ₀ : Ψ₀ ∈ aProjectionsSet π) (T : H →L[ℂ] H) :
    Φ₀.toCLM (Ψ₀.toCLM (Φ₀.toCLM T)) = Φ₀.toCLM T := by
  let Θ : EndPW H := Ψ₀ * Φ₀
  have hΘ : Θ ∈ aProjectionsSet π := mul_mem_aProjectionsSet hΨ₀ hΦ₀
  have hΘ_le (X : H →L[ℂ] H) : ‖Θ.toCLM X‖ ≤ ‖Φ₀.toCLM X‖ := by
    have hnorm : ‖Ψ₀.toCLM‖ ≤ 1 := norm_le_one_of_mem_completeContractionsSet hΨ₀.1.1.1
    calc ‖Ψ₀.toCLM (Φ₀.toCLM X)‖ ≤ ‖Ψ₀.toCLM‖ * ‖Φ₀.toCLM X‖ := Ψ₀.toCLM.le_opNorm _
      _ ≤ 1 * ‖Φ₀.toCLM X‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ‖Φ₀.toCLM X‖ := one_mul _
  have hpow_le (k : ℕ) (X : H →L[ℂ] H) : ‖(Θ ^ (k + 1)).toCLM X‖ ≤ ‖Φ₀.toCLM X‖ := by
    have hnorm : ‖(Θ ^ k).toCLM‖ ≤ 1 :=
      norm_le_one_of_mem_completeContractionsSet (pow_mem_aProjectionsSet hΘ k).1.1.1
    rw [pow_succ, ContinuousLinearMapPointwiseUltraweak.toCLM_mul]
    calc ‖(Θ ^ k).toCLM (Θ.toCLM X)‖ ≤ ‖(Θ ^ k).toCLM‖ * ‖Θ.toCLM X‖ := (Θ ^ k).toCLM.le_opNorm _
      _ ≤ 1 * ‖Φ₀.toCLM X‖ := mul_le_mul hnorm (hΘ_le X) (norm_nonneg _) zero_le_one
      _ = ‖Φ₀.toCLM X‖ := one_mul _
  let S : ℕ → EndPW H := fun n ↦
    ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), Θ ^ (k + 1)
  have hS_apply (n : ℕ) (X : H →L[ℂ] H) :
      (S n).toCLM X = ((n : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (n + 1), (Θ ^ (k + 1)).toCLM X := by
    dsimp only [S]
    rw [ContinuousLinearMapPointwiseUltraweak.toCLM_smul, toCLM_sum_endPW, smul_apply, sum_apply]
  let K₀ : Set (EndPW H) :=
    aProjectionsSet π ∩ ⋂ X : H →L[ℂ] H, {Ψ : EndPW H | ‖Ψ.toCLM X‖ ≤ ‖Φ₀.toCLM X‖}
  have hK₀_closed : IsClosed K₀ :=
    (isClosed_aProjectionsSet π).inter (isClosed_iInter fun X ↦ isClosed_normLeSet X _)
  have hK₀_compact : IsCompact K₀ :=
    (isCompact_aProjectionsSet π).of_isClosed_subset hK₀_closed Set.inter_subset_left
  have hS_mem (n : ℕ) : S n ∈ K₀ := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨?_, Set.mem_iInter.mpr fun X ↦ Set.mem_ofPred.mpr ?_⟩
    · dsimp only [S]; rw [Finset.smul_sum]
      exact (convex_aProjectionsSet π).sum_mem (fun _ _ ↦ by positivity)
        (by simp [mul_inv_cancel₀ hpos.ne']) (fun k _ ↦ pow_mem_aProjectionsSet hΘ (k + 1))
    · rw [hS_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc ((n : ℝ) + 1)⁻¹ * ‖∑ k ∈ Finset.range (n + 1), (Θ ^ (k + 1)).toCLM X‖
          ≤ ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖(Θ ^ (k + 1)).toCLM X‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ _k ∈ Finset.range (n + 1), ‖Φ₀.toCLM X‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpow_le k X) (by positivity)
        _ = ‖Φ₀.toCLM X‖ := by simp [inv_mul_cancel_left₀ hpos.ne']
  let C : ℕ → Set (EndPW H) := fun N ↦ closure (S '' Set.Ici N)
  have hC_sub (N : ℕ) : C N ⊆ K₀ :=
    closure_minimal (by rintro _ ⟨n, _, rfl⟩; exact hS_mem n) hK₀_closed
  obtain ⟨L, hL_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun N ↦ closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ N))))
    (fun N ↦ ⟨S N, subset_closure ⟨N, Set.mem_Ici.mpr le_rfl, rfl⟩⟩)
    (hK₀_compact.of_isClosed_subset isClosed_closure (hC_sub 0)) (fun _ ↦ isClosed_closure)
  have hL_K₀ : L ∈ K₀ := hC_sub 0 (Set.mem_iInter.mp hL_inter 0)
  have hL_eq : ∀ X : H →L[ℂ] H, ‖L.toCLM X‖ = ‖Φ₀.toCLM X‖ :=
    hmin L hL_K₀.1 fun X ↦ Set.mem_ofPred.mp (Set.mem_iInter.mp hL_K₀.2 X)
  let B := Θ.toCLM
  have htelescope (n : ℕ) : ‖(S n).toCLM (B T - T)‖ ≤ 2 * ‖T‖ / ((n : ℝ) + 1) := by
    have hsum : (∑ k ∈ Finset.range (n + 1), (Θ ^ (k + 1)).toCLM (B T - T)) =
        (B ^ (n + 2)) T - B T := by
      have hterm (k : ℕ) : (Θ ^ (k + 1)).toCLM (B T - T) =
          (B ^ (k + 1 + 1)) T - (B ^ (k + 1)) T := by
        rw [toCLM_pow_endPW, map_sub, pow_succ B (k + 1), mul_apply_eq_comp]
      simp_rw [hterm]
      simpa [pow_one] using Finset.sum_range_sub (fun k ↦ (B ^ (k + 1)) T) (n + 1)
    have hBn2 : ‖B ^ (n + 2)‖ ≤ 1 := by
      rw [← toCLM_pow_endPW]
      exact norm_le_one_of_mem_completeContractionsSet (pow_mem_aProjectionsSet hΘ (n + 2)).1.1.1
    have hB1 : ‖B‖ ≤ 1 := norm_le_one_of_mem_completeContractionsSet hΘ.1.1.1
    rw [hS_apply, hsum, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖(B ^ (n + 2)) T - B T‖ ≤ ‖(B ^ (n + 2)) T‖ + ‖B T‖ := norm_sub_le _ _
      _ ≤ ‖B ^ (n + 2)‖ * ‖T‖ + ‖B‖ * ‖T‖ :=
          add_le_add ((B ^ (n + 2)).le_opNorm T) (B.le_opNorm T)
      _ ≤ 1 * ‖T‖ + 1 * ‖T‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hBn2 (norm_nonneg T))
            (mul_le_mul_of_nonneg_right hB1 (norm_nonneg T))
      _ = 2 * ‖T‖ := by ring
  have hL_zero : L.toCLM (B T - T) = 0 := by
    ext ξ; apply ext_inner_left ℂ; intro η
    rw [zero_apply, inner_zero_right]
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ‖T‖ * ‖ξ‖ * ‖η‖) / (ε / 2))
    let evalFn : EndPW H → ℂ := fun Ψ ↦ ⟪η, Ψ.toCLM (B T - T) ξ⟫_ℂ
    have heval_cont : Continuous evalFn :=
      ContinuousLinearMapPointwiseUltraweak.continuous_eval_inner (B T - T) ξ η
    have hopen : IsOpen {Ψ : EndPW H | ‖evalFn Ψ - evalFn L‖ < ε / 2} :=
      isOpen_lt (Continuous.norm (heval_cont.sub continuous_const)) continuous_const
    obtain ⟨_, ⟨hclose, ⟨n, hnN, rfl⟩⟩⟩ := mem_closure_iff.mp (Set.mem_iInter.mp hL_inter N) _
      hopen (by simp [sub_self, half_pos hε])
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hSn_small : ‖evalFn (S n)‖ ≤ ε / 2 := by
      calc ‖⟪η, (S n).toCLM (B T - T) ξ⟫_ℂ‖
          ≤ ‖η‖ * ‖(S n).toCLM (B T - T) ξ‖ := norm_inner_le_norm _ _
        _ ≤ ‖η‖ * (‖(S n).toCLM (B T - T)‖ * ‖ξ‖) :=
            mul_le_mul_of_nonneg_left (((S n).toCLM (B T - T)).le_opNorm ξ) (norm_nonneg _)
        _ ≤ ‖η‖ * ((2 * ‖T‖ / ((n : ℝ) + 1)) * ‖ξ‖) := by gcongr; exact htelescope n
        _ = (2 * ‖T‖ * ‖ξ‖ * ‖η‖) / ((n : ℝ) + 1) := by ring
        _ ≤ ε / 2 := by
            rw [div_le_iff₀ hpos_n]
            have hleN : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hnN
            calc 2 * ‖T‖ * ‖ξ‖ * ‖η‖ ≤ (N : ℝ) * (ε / 2) :=
                (div_lt_iff₀ (half_pos hε)).mp hN |>.le
              _ ≤ ((n : ℝ) + 1) * (ε / 2) := mul_le_mul_of_nonneg_right hleN (half_pos hε).le
              _ = ε / 2 * ((n : ℝ) + 1) := mul_comm _ _
    calc ‖evalFn L‖ = ‖(evalFn L - evalFn (S n)) + evalFn (S n)‖ := by ring_nf
      _ ≤ ‖evalFn L - evalFn (S n)‖ + ‖evalFn (S n)‖ := norm_add_le _ _
      _ = ‖evalFn (S n) - evalFn L‖ + ‖evalFn (S n)‖ := by rw [norm_sub_rev]
      _ ≤ ε / 2 + ε / 2 := add_le_add hclose.le hSn_small
      _ = ε := add_halves ε
  have hΦ₀_zero : Φ₀.toCLM (B T - T) = 0 :=
    norm_eq_zero.mp (by rw [← hL_eq (B T - T), hL_zero, norm_zero])
  exact sub_eq_zero.mp (by rwa [map_sub] at hΦ₀_zero)

private theorem exists_choiEffros_injectiveEnvelope_of_isometry
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : Isometry π) :
    ∃ (P : CompletelyPositiveMap.UCPIdempotent (H →L[ℂ] H)) (κ : A →⋆ₐ[ℂ] P.ChoiEffros),
      Isometry κ ∧ IsInjectiveEnvelope κ := by
  obtain ⟨Φ₀, hΦ₀, hmin⟩ := exists_minimal_aProjection π
  let P : CompletelyPositiveMap.UCPIdempotent (H →L[ℂ] H) :=
    { toCompletelyPositiveMap := ⟨Φ₀.toCLM.toLinearMap, hΦ₀.1.1.2⟩
      map_one' := hΦ₀.1.2 1 rfl
      idem' := fun T ↦ minimal_apply_mul_apply_eq hΦ₀ hmin (one_mem_aProjectionsSet π) T }
  have hfix_π (a : A) : P (π a) = π a := hΦ₀.2 _ ⟨a, rfl⟩
  let κ : A →⋆ₐ[ℂ] P.ChoiEffros := P.liftStarAlgHom π hfix_π
  have hκ_iso : Isometry κ := AddMonoidHomClass.isometry_of_norm κ fun a ↦ by
    rw [CompletelyPositiveMap.UCPIdempotent.ChoiEffros.norm_def, P.val_liftStarAlgHom_apply]
    exact hπ.norm_map_of_map_zero (map_zero π) a
  refine ⟨P, κ, hκ_iso, hκ_iso.injective, isInjectiveCStarAlgebra_choiEffros P,
    fun θ hθ1 hfix x ↦ ?_⟩
  let ψ : (H →L[ℂ] H) →CP (H →L[ℂ] H) :=
    cpComp P.choiEffrosSubtype (cpComp θ P.choiEffrosProj)
  have hψ1 : ψ 1 = 1 := by
    change P.choiEffrosSubtype (θ (P.choiEffrosProj 1)) = 1
    rw [P.choiEffrosProj_one, hθ1, P.choiEffrosSubtype_one]
  have hψ_rep (a : A) : ψ (π a) = π a := by
    have hproj : P.choiEffrosProj (π a) = κ a :=
      CompletelyPositiveMap.UCPIdempotent.ChoiEffros.val_injective (by
        rw [P.val_choiEffrosProj_apply, P.val_liftStarAlgHom_apply]; exact hfix_π a)
    change P.choiEffrosSubtype (θ (P.choiEffrosProj (π a))) = π a
    rw [hproj, hfix a, P.choiEffrosSubtype_apply]; exact P.val_liftStarAlgHom_apply π hfix_π a
  let Ψ₀ : EndPW H := ContinuousLinearMapPointwiseUltraweak.ofCLM
    (PaperLib.Analysis.OperatorSpace.toContinuousLinearMap ψ)
  have hΨ₀ : Ψ₀ ∈ aProjectionsSet π :=
    ⟨⟨⟨ψ.isCompleteContraction_of_map_one hψ1, ψ.map_cstarMatrix_nonneg'⟩,
      by rintro _ rfl; exact hψ1⟩, by rintro _ ⟨a, rfl⟩; exact hψ_rep a⟩
  have hrig := minimal_apply_mul_apply_eq hΦ₀ hmin hΨ₀ x.val
  have hx_fixed : Φ₀.toCLM x.val = x.val := x.map_val
  have hθ_fixed : Φ₀.toCLM (Ψ₀.toCLM x.val) = (θ x).val := by
    change Φ₀.toCLM (P.choiEffrosSubtype (θ (P.choiEffrosProj x.val))) = (θ x).val
    rw [P.choiEffrosProj_val x, P.choiEffrosSubtype_apply]; exact (θ x).map_val
  rw [hx_fixed, hθ_fixed] at hrig
  exact CompletelyPositiveMap.UCPIdempotent.ChoiEffros.val_injective hrig

end ExistenceHelpers

/-- Every unital complex C⋆-algebra `A : Type u` embeds isometrically into an injective envelope
realized in `Type u` as the Choi–Effros C⋆-algebra of a UCP idempotent on `H →L[ℂ] H`. -/
theorem exists_choiEffros_injectiveEnvelope (A : Type u) [CStarAlgebra A] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (P : CompletelyPositiveMap.UCPIdempotent (H →L[ℂ] H)) (κ : A →⋆ₐ[ℂ] P.ChoiEffros),
      Isometry κ ∧ IsInjectiveEnvelope κ := by
  obtain ⟨H, _, _, _, π, hπ⟩ := exists_unital_isometric_starAlgHom A
  obtain ⟨P, κ, hκ⟩ := exists_choiEffros_injectiveEnvelope_of_isometry π hπ
  exact ⟨H, inferInstance, inferInstance, inferInstance, P, κ, hκ⟩

/-- Every unital complex C⋆-algebra `A : Type u` embeds isometrically into an injective envelope
realized in `Type u` as the Choi–Effros C⋆-algebra of a UCP idempotent on a unital C⋆-algebra
`M : Type u`. -/
theorem exists_cstar_choiEffros_injectiveEnvelope (A : Type u) [CStarAlgebra A] :
    ∃ pkg : Σ' (M : Type u) (cs : CStarAlgebra M) (po : PartialOrder M)
      (sor : @StarOrderedRing M cs.toNonUnitalSemiring po cs.toStarRing),
      @CompletelyPositiveMap.UCPIdempotent M cs po sor,
      ∃ κ : A →⋆ₐ[ℂ]
        @CompletelyPositiveMap.UCPIdempotent.ChoiEffros pkg.1 pkg.2.1 pkg.2.2.1 pkg.2.2.2.1
          pkg.2.2.2.2,
        Isometry κ ∧ IsInjectiveEnvelope κ := by
  obtain ⟨H, _, _, _, P, κ, hκ⟩ := exists_choiEffros_injectiveEnvelope A
  exact ⟨⟨H →L[ℂ] H, inferInstance, inferInstance, inferInstance, P⟩, κ, hκ⟩

/-- **Hamana's injective envelope** $I(A)$ of a unital complex C⋆-algebra `A : Type u`, realized
in the same universe `Type u` as the Choi–Effros C⋆-algebra of a seminorm-minimal unital
completely positive $A$-projection. -/
@[expose] def InjectiveEnvelope (A : Type u) [CStarAlgebra A] : Type u :=
  let pkg := (exists_cstar_choiEffros_injectiveEnvelope A).choose
  @CompletelyPositiveMap.UCPIdempotent.ChoiEffros pkg.1 pkg.2.1 pkg.2.2.1 pkg.2.2.2.1 pkg.2.2.2.2

/-- Canonical `CStarAlgebra` structure on `InjectiveEnvelope A`. -/
instance instCStarAlgebraInjectiveEnvelope (A : Type u) [CStarAlgebra A] :
    CStarAlgebra (InjectiveEnvelope A) :=
  let pkg := (exists_cstar_choiEffros_injectiveEnvelope A).choose
  @CompletelyPositiveMap.UCPIdempotent.ChoiEffros.instCStarAlgebra
    pkg.1 pkg.2.1 pkg.2.2.1 pkg.2.2.2.1 pkg.2.2.2.2

/-- Canonical spectral `PartialOrder` on `InjectiveEnvelope A`. -/
instance instPartialOrderInjectiveEnvelope (A : Type u) [CStarAlgebra A] :
    PartialOrder (InjectiveEnvelope A) :=
  let pkg := (exists_cstar_choiEffros_injectiveEnvelope A).choose
  @CompletelyPositiveMap.UCPIdempotent.ChoiEffros.instPartialOrder
    pkg.1 pkg.2.1 pkg.2.2.1 pkg.2.2.2.1 pkg.2.2.2.2

/-- `StarOrderedRing` compatibility on `InjectiveEnvelope A`. -/
instance instStarOrderedRingInjectiveEnvelope (A : Type u) [CStarAlgebra A] :
    StarOrderedRing (InjectiveEnvelope A) :=
  let pkg := (exists_cstar_choiEffros_injectiveEnvelope A).choose
  @CompletelyPositiveMap.UCPIdempotent.ChoiEffros.instStarOrderedRing
    pkg.1 pkg.2.1 pkg.2.2.1 pkg.2.2.2.1 pkg.2.2.2.2

/-- Canonical isometric unital `⋆`-algebra embedding `A →⋆ₐ[ℂ] InjectiveEnvelope A`. -/
def injectiveEnvelopeHom (A : Type u) [CStarAlgebra A] : A →⋆ₐ[ℂ] InjectiveEnvelope A :=
  (exists_cstar_choiEffros_injectiveEnvelope A).choose_spec.choose

/-- `injectiveEnvelopeHom A` is an isometry. -/
theorem isometry_injectiveEnvelopeHom (A : Type u) [CStarAlgebra A] :
    Isometry (injectiveEnvelopeHom A) :=
  (exists_cstar_choiEffros_injectiveEnvelope A).choose_spec.choose_spec.1

/-- `injectiveEnvelopeHom A` is injective. -/
theorem injectiveEnvelopeHom_injective (A : Type u) [CStarAlgebra A] :
    Function.Injective (injectiveEnvelopeHom A) :=
  (isometry_injectiveEnvelopeHom A).injective

/-- Norm preservation `‖injectiveEnvelopeHom A a‖ = ‖a‖` for the canonical embedding into
`InjectiveEnvelope A`. -/
@[simp, grind =] theorem norm_injectiveEnvelopeHom {A : Type u} [CStarAlgebra A] (a : A) :
    ‖injectiveEnvelopeHom A a‖ = ‖a‖ :=
  (isometry_injectiveEnvelopeHom A).norm_map_of_map_zero (map_zero (injectiveEnvelopeHom A)) a

/-- **Hamana's Theorem**: for every unital complex C⋆-algebra `A`, `injectiveEnvelopeHom A :
A →⋆ₐ[ℂ] InjectiveEnvelope A` is an injective envelope of `A`. -/
theorem isInjectiveEnvelope_injectiveEnvelopeHom (A : Type u) [CStarAlgebra A] :
    IsInjectiveEnvelope (injectiveEnvelopeHom A) :=
  (exists_cstar_choiEffros_injectiveEnvelope A).choose_spec.choose_spec.2

/-- `InjectiveEnvelope A` is an injective unital C⋆-algebra. -/
theorem isInjectiveCStarAlgebra_injectiveEnvelope (A : Type u) [CStarAlgebra A] :
    IsInjectiveCStarAlgebra (InjectiveEnvelope A) :=
  (isInjectiveEnvelope_injectiveEnvelopeHom A).isInjectiveCStarAlgebra

end Existence

/-! ### 3. Uniqueness of Injective Envelopes up to Unique `⋆`-Isomorphism -/

section Uniqueness

/-- **Uniqueness of UCP intertwining maps between injective envelopes**: for any two injective
envelopes `κ₁ : A →⋆ₐ[ℂ] I₁` and `κ₂ : A →⋆ₐ[ℂ] I₂` of `A`, there exists a unique unital
completely positive map `φ : I₁ →CP I₂` satisfying `φ (κ₁ a) = κ₂ a` for all `a : A`. -/
theorem IsInjectiveEnvelope.existsUnique_ucp {A : Type u} {I₁ : Type v} {I₂ : Type w}
    [CStarAlgebra A] [CStarAlgebra I₁] [PartialOrder I₁] [StarOrderedRing I₁]
    [CStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂]
    {κ₁ : A →⋆ₐ[ℂ] I₁} {κ₂ : A →⋆ₐ[ℂ] I₂}
    (h₁ : IsInjectiveEnvelope κ₁) (h₂ : IsInjectiveEnvelope κ₂) :
    ∃! φ : I₁ →CP I₂, φ 1 = 1 ∧ ∀ a : A, φ (κ₁ a) = κ₂ a := by
  obtain ⟨φ, hφ1, hφ⟩ :=
    h₂.isInjectiveCStarAlgebra.exists_ucp_of_injective_starAlgHom h₁.injective κ₂
  obtain ⟨ψ, hψ1, hψ⟩ :=
    h₁.isInjectiveCStarAlgebra.exists_ucp_of_injective_starAlgHom h₂.injective κ₁
  have hright : ∀ y : I₂, φ (ψ y) = y :=
    h₂.rigid (cpComp φ ψ) (by change φ (ψ 1) = 1; rw [hψ1, hφ1])
      (fun a ↦ by change φ (ψ (κ₂ a)) = κ₂ a; rw [hψ a, hφ a])
  refine ⟨φ, ⟨hφ1, hφ⟩, fun φ' ⟨hφ'1, hφ'⟩ ↦ ?_⟩
  have hleft' : ∀ x : I₁, ψ (φ' x) = x :=
    h₁.rigid (cpComp ψ φ') (by change ψ (φ' 1) = 1; rw [hφ'1, hψ1])
      (fun a ↦ by change ψ (φ' (κ₁ a)) = κ₁ a; rw [hφ' a, hψ a])
  exact DFunLike.ext φ' φ fun x ↦ (hright (φ' x)).symm.trans (congrArg φ (hleft' x))

/-- **Uniqueness of injective envelopes up to `⋆`-isomorphism**: any two injective envelopes
`κ₁ : A →⋆ₐ[ℂ] I₁` and `κ₂ : A →⋆ₐ[ℂ] I₂` of `A` are canonically `⋆`-isomorphic via an
intertwining `StarAlgEquiv`. -/
def IsInjectiveEnvelope.starAlgEquiv {A : Type u} {I₁ : Type v} {I₂ : Type w}
    [CStarAlgebra A] [CStarAlgebra I₁] [PartialOrder I₁] [StarOrderedRing I₁]
    [CStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂]
    {κ₁ : A →⋆ₐ[ℂ] I₁} {κ₂ : A →⋆ₐ[ℂ] I₂}
    (h₁ : IsInjectiveEnvelope κ₁) (h₂ : IsInjectiveEnvelope κ₂) : I₁ ≃⋆ₐ[ℂ] I₂ :=
  let u₁₂ := h₁.existsUnique_ucp h₂
  let u₂₁ := h₂.existsUnique_ucp h₁
  CompletelyPositiveMap.starAlgEquivOfUCPBijective u₁₂.choose u₂₁.choose
    u₁₂.choose_spec.1.1 u₂₁.choose_spec.1.1
    (h₁.rigid (cpComp u₂₁.choose u₁₂.choose)
      (by change u₂₁.choose (u₁₂.choose 1) = 1; rw [u₁₂.choose_spec.1.1, u₂₁.choose_spec.1.1])
      fun a ↦ by
        change u₂₁.choose (u₁₂.choose (κ₁ a)) = κ₁ a
        rw [u₁₂.choose_spec.1.2 a, u₂₁.choose_spec.1.2 a])
    (h₂.rigid (cpComp u₁₂.choose u₂₁.choose)
      (by change u₁₂.choose (u₂₁.choose 1) = 1; rw [u₂₁.choose_spec.1.1, u₁₂.choose_spec.1.1])
      fun a ↦ by
        change u₁₂.choose (u₂₁.choose (κ₂ a)) = κ₂ a
        rw [u₂₁.choose_spec.1.2 a, u₁₂.choose_spec.1.2 a])

private lemma starAlgEquiv_apply_choose {A : Type u} {I₁ : Type v} {I₂ : Type w}
    [CStarAlgebra A] [CStarAlgebra I₁] [PartialOrder I₁] [StarOrderedRing I₁]
    [CStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂]
    {κ₁ : A →⋆ₐ[ℂ] I₁} {κ₂ : A →⋆ₐ[ℂ] I₂}
    (h₁ : IsInjectiveEnvelope κ₁) (h₂ : IsInjectiveEnvelope κ₂) (x : I₁) :
    h₁.starAlgEquiv h₂ x = (h₁.existsUnique_ucp h₂).choose x :=
  CompletelyPositiveMap.starAlgEquivOfUCPBijective_apply _ _ _ _ _ _ x

/-- The canonical `⋆`-isomorphism `h₁.starAlgEquiv h₂` intertwines `κ₁` and `κ₂`. -/
@[simp, grind =] theorem IsInjectiveEnvelope.starAlgEquiv_apply_hom
    {A : Type u} {I₁ : Type v} {I₂ : Type w}
    [CStarAlgebra A] [CStarAlgebra I₁] [PartialOrder I₁] [StarOrderedRing I₁]
    [CStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂]
    {κ₁ : A →⋆ₐ[ℂ] I₁} {κ₂ : A →⋆ₐ[ℂ] I₂}
    (h₁ : IsInjectiveEnvelope κ₁) (h₂ : IsInjectiveEnvelope κ₂) (a : A) :
    h₁.starAlgEquiv h₂ (κ₁ a) = κ₂ a := by
  rw [starAlgEquiv_apply_choose]; exact (h₁.existsUnique_ucp h₂).choose_spec.1.2 a

/-- Every UCP map `φ' : I₁ →CP I₂` intertwining `κ₁` and `κ₂` agrees pointwise with
`h₁.starAlgEquiv h₂`. -/
theorem IsInjectiveEnvelope.eq_starAlgEquiv_of_ucp {A : Type u} {I₁ : Type v} {I₂ : Type w}
    [CStarAlgebra A] [CStarAlgebra I₁] [PartialOrder I₁] [StarOrderedRing I₁]
    [CStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂]
    {κ₁ : A →⋆ₐ[ℂ] I₁} {κ₂ : A →⋆ₐ[ℂ] I₂}
    (h₁ : IsInjectiveEnvelope κ₁) (h₂ : IsInjectiveEnvelope κ₂)
    (φ' : I₁ →CP I₂) (hφ'1 : φ' 1 = 1) (hφ' : ∀ a : A, φ' (κ₁ a) = κ₂ a) (x : I₁) :
    φ' x = h₁.starAlgEquiv h₂ x := by
  rw [starAlgEquiv_apply_choose]
  exact DFunLike.congr_fun ((h₁.existsUnique_ucp h₂).choose_spec.2 φ' ⟨hφ'1, hφ'⟩) x

/-- `h₁.starAlgEquiv h₂` is the unique unital `⋆`-algebra homomorphism `I₁ →⋆ₐ[ℂ] I₂` intertwining
`κ₁` and `κ₂`. -/
theorem IsInjectiveEnvelope.starAlgHom_unique {A : Type u} {I₁ : Type v} {I₂ : Type w}
    [CStarAlgebra A] [CStarAlgebra I₁] [PartialOrder I₁] [StarOrderedRing I₁]
    [CStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂]
    {κ₁ : A →⋆ₐ[ℂ] I₁} {κ₂ : A →⋆ₐ[ℂ] I₂}
    (h₁ : IsInjectiveEnvelope κ₁) (h₂ : IsInjectiveEnvelope κ₂)
    (f : I₁ →⋆ₐ[ℂ] I₂) (hf : ∀ a : A, f (κ₁ a) = κ₂ a) :
    f = (h₁.starAlgEquiv h₂).toStarAlgHom := by
  ext x; exact h₁.eq_starAlgEquiv_of_ucp h₂ (CompletelyPositiveMap.ofClass f) (map_one f) hf x

/-- The inverse of `h₁.starAlgEquiv h₂` is `h₂.starAlgEquiv h₁`. -/
@[simp, grind =] theorem IsInjectiveEnvelope.starAlgEquiv_symm
    {A : Type u} {I₁ : Type v} {I₂ : Type w}
    [CStarAlgebra A] [CStarAlgebra I₁] [PartialOrder I₁] [StarOrderedRing I₁]
    [CStarAlgebra I₂] [PartialOrder I₂] [StarOrderedRing I₂]
    {κ₁ : A →⋆ₐ[ℂ] I₁} {κ₂ : A →⋆ₐ[ℂ] I₂}
    (h₁ : IsInjectiveEnvelope κ₁) (h₂ : IsInjectiveEnvelope κ₂) :
    (h₁.starAlgEquiv h₂).symm = h₂.starAlgEquiv h₁ := by
  ext y
  have hhom := h₂.starAlgHom_unique h₁ (h₁.starAlgEquiv h₂).symm.toStarAlgHom fun a ↦ by
    change (h₁.starAlgEquiv h₂).symm (κ₂ a) = κ₁ a
    rw [← h₁.starAlgEquiv_apply_hom h₂ a]; exact (h₁.starAlgEquiv h₂).symm_apply_apply (κ₁ a)
  exact DFunLike.congr_fun hhom y

end Uniqueness

end CStarAlgebra

/-! ### 4. Abelian Injective Envelopes, Stonean Characterization, and Separating Witnesses -/

namespace ContinuousMap

/-- By the Stone–Nakano and Riesz–Kantorovich extension theorems, `C(Z, ℂ)` is an injective unital
C⋆-algebra for every extremally disconnected compact Hausdorff space `Z`. -/
theorem isInjectiveCStarAlgebra (Z : Type u) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [ExtremallyDisconnected Z] : CStarAlgebra.IsInjectiveCStarAlgebra C(Z, ℂ) :=
  fun _ _ _ _ S φ hφ1 hφ_cp ↦ exists_ucp_extension_of_isCompletelyPositive S φ hφ1 hφ_cp

/-- For every compact Hausdorff space `X`, the Gleason cover pullback homomorphism
`gleasonCoverStarAlgHom X : C(X, ℂ) →⋆ₐ[ℂ] C(GleasonCover X, ℂ)` is an injective envelope of
`C(X, ℂ)`. -/
theorem isInjectiveEnvelope_gleasonCoverStarAlgHom (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    CStarAlgebra.IsInjectiveEnvelope (gleasonCoverStarAlgHom X) :=
  ⟨gleasonCoverStarAlgHom_injective X,
    isInjectiveCStarAlgebra (TopologicalSpace.GleasonCover X),
    fun θ hθ1 hfix g ↦ gleasonCoverStarAlgHom_rigid_cp θ hθ1 hfix g⟩

/-- Conversely, if `C(X, ℂ)` is an injective C⋆-algebra for a compact Hausdorff space `X`, then
`X` is extremally disconnected. -/
theorem extremallyDisconnected_of_isInjectiveCStarAlgebra {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (hX : CStarAlgebra.IsInjectiveCStarAlgebra C(X, ℂ)) :
    ExtremallyDisconnected X := by
  have heq := hX.isInjectiveEnvelope_id.starAlgHom_unique
    (isInjectiveEnvelope_gleasonCoverStarAlgHom X) (gleasonCoverStarAlgHom X) fun _ ↦ rfl
  have hsurj : Function.Surjective (gleasonCoverStarAlgHom X) := by
    rw [heq]; exact (hX.isInjectiveEnvelope_id.starAlgEquiv
      (isInjectiveEnvelope_gleasonCoverStarAlgHom X)).surjective
  have hinj : Function.Injective (TopologicalSpace.gleasonCoverMap X) := fun p q hpq ↦ by
    by_contra hne
    obtain ⟨g₀, hg₀_p, hg₀_q, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := p)) (isClosed_singleton (x := q)) (Set.disjoint_singleton.mpr hne)
    let g : C(TopologicalSpace.GleasonCover X, ℂ) :=
      ⟨fun r ↦ (g₀ r : ℂ), Complex.continuous_ofReal.comp g₀.continuous⟩
    obtain ⟨f, hf⟩ := hsurj g
    have hp : g p = 0 := by change (g₀ p : ℂ) = 0; simp [hg₀_p rfl]
    have hq : g q = 1 := by change (g₀ q : ℂ) = 1; simp [hg₀_q rfl]
    have hfpq : g p = g q := by
      rw [← hf, gleasonCoverStarAlgHom_apply, gleasonCoverStarAlgHom_apply, hpq]
    exact zero_ne_one (hp.symm.trans (hfpq.trans hq))
  let e : TopologicalSpace.GleasonCover X ≃ₜ X :=
    (TopologicalSpace.continuous_gleasonCoverMap (X := X)).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (TopologicalSpace.gleasonCoverMap X)
        ⟨hinj, TopologicalSpace.surjective_gleasonCoverMap⟩)
  refine ⟨fun U hU ↦ ?_⟩
  rw [← e.image_preimage U, ← e.image_closure]
  exact e.isOpenMap _ (ExtremallyDisconnected.open_closure _ (hU.preimage e.continuous))

/-- **Stonean characterization of injective commutative C⋆-algebras**: for a compact Hausdorff
space `X`, `C(X, ℂ)` is an injective unital C⋆-algebra if and only if `X` is extremally
disconnected. -/
theorem isInjectiveCStarAlgebra_iff (X : Type u) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] :
    CStarAlgebra.IsInjectiveCStarAlgebra C(X, ℂ) ↔ ExtremallyDisconnected X :=
  ⟨extremallyDisconnected_of_isInjectiveCStarAlgebra, fun _ ↦ isInjectiveCStarAlgebra X⟩

end ContinuousMap

namespace CStarAlgebra

/-- For every commutative unital C⋆-algebra `A`, composing `gelfandStarTransform A` with the
Gleason cover pullback on `characterSpace ℂ A` exhibits
`C(GleasonCover (characterSpace ℂ A), ℂ)` as an injective envelope of `A`. -/
theorem isInjectiveEnvelope_gleasonCover_gelfand (A : Type u) [CommCStarAlgebra A] :
    IsInjectiveEnvelope
      ((ContinuousMap.gleasonCoverStarAlgHom (characterSpace ℂ A)).comp
        (gelfandStarTransform A).toStarAlgHom) :=
  (ContinuousMap.isInjectiveEnvelope_gleasonCoverStarAlgHom
    (characterSpace ℂ A)).comp_starAlgEquiv (gelfandStarTransform A)

/-- Canonical `⋆`-algebra isomorphism identifying Hamana's `InjectiveEnvelope A` of a commutative
unital C⋆-algebra `A` with continuous functions on the Gleason cover of `characterSpace ℂ A`. -/
def commInjectiveEnvelopeEquiv (A : Type u) [CommCStarAlgebra A] :
    InjectiveEnvelope A ≃⋆ₐ[ℂ] C(TopologicalSpace.GleasonCover (characterSpace ℂ A), ℂ) :=
  (isInjectiveEnvelope_injectiveEnvelopeHom A).starAlgEquiv
    (isInjectiveEnvelope_gleasonCover_gelfand A)

/-- `commInjectiveEnvelopeEquiv A` intertwines `injectiveEnvelopeHom A` with the Gelfand–Gleason
embedding. -/
@[simp, grind =] theorem commInjectiveEnvelopeEquiv_injectiveEnvelopeHom {A : Type u}
    [CommCStarAlgebra A] (a : A) :
    commInjectiveEnvelopeEquiv A (injectiveEnvelopeHom A a) =
      ContinuousMap.gleasonCoverStarAlgHom (characterSpace ℂ A) (gelfandStarTransform A a) :=
  (isInjectiveEnvelope_injectiveEnvelopeHom A).starAlgEquiv_apply_hom
    (isInjectiveEnvelope_gleasonCover_gelfand A) a

/-- Multiplication on `InjectiveEnvelope A` is commutative whenever `A` is a commutative unital
C⋆-algebra. -/
theorem injectiveEnvelope_mul_comm (A : Type u) [CommCStarAlgebra A]
    (x y : InjectiveEnvelope A) : x * y = y * x := by
  apply (commInjectiveEnvelopeEquiv A).injective
  rw [map_mul, map_mul, mul_comm]

/-- `CommCStarAlgebra` structure on `InjectiveEnvelope A` for any commutative unital C⋆-algebra
`A`, sharing the underlying `CStarAlgebra` structure of `instCStarAlgebraInjectiveEnvelope A`. -/
instance instCommCStarAlgebraInjectiveEnvelope (A : Type u) [CommCStarAlgebra A] :
    CommCStarAlgebra (InjectiveEnvelope A) where
  toCStarAlgebra := instCStarAlgebraInjectiveEnvelope A
  mul_comm := injectiveEnvelope_mul_comm A

/-- Positive witness: `ℂ` is an injective unital C⋆-algebra. -/
theorem isInjectiveCStarAlgebra_complex : IsInjectiveCStarAlgebra ℂ := by
  have _ : ExtremallyDisconnected PUnit.{1} := ⟨fun _ _ ↦ isOpen_discrete _⟩
  let e : C(PUnit.{1}, ℂ) ≃⋆ₐ[ℂ] ℂ :=
    { toFun := fun f ↦ f PUnit.unit, invFun := fun z ↦ ContinuousMap.const PUnit.{1} z
      left_inv := fun f ↦ by ext ⟨⟩; rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  exact (ContinuousMap.isInjectiveCStarAlgebra PUnit.{1}).of_starAlgEquiv e

/-- Negative witness: `C([0, 1], ℂ)` is not an injective unital C⋆-algebra. -/
theorem not_isInjectiveCStarAlgebra_unitInterval :
    ¬ IsInjectiveCStarAlgebra C(Set.Icc (0 : ℝ) 1, ℂ) :=
  fun h ↦ ContinuousMap.not_extremallyDisconnected_unitInterval
    (ContinuousMap.extremallyDisconnected_of_isInjectiveCStarAlgebra h)

end CStarAlgebra
