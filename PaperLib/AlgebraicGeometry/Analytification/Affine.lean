module

public import PaperLib.AlgebraicGeometry.Analytification.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace

import TauCeti.AlgebraicGeometry.RationalPoint.Affine

/-!
# Affine Coordinate Characterization and Analytification of Affine Space

For an affine scheme `X` over `Spec K`, global section evaluation identifies `X.Analytification K`
bijectively with `K`-algebra homomorphisms `Γ(X, ⊤) →ₐ[K] K`. Over a `T₁` topological field `K`
with continuous ring operations and continuous nonzero inversion, the analytic topology on
`X.Analytification K` coincides with the initial topology induced by global section evaluation into
`Γ(X, ⊤) → K`, yielding a topological embedding onto `Hom_{K-Alg}(Γ(X, ⊤), K)`.

Specializing to `Spec A` for a `K`-algebra `A` embeds `(Spec A).Analytification K` into `A → K`
via character evaluation, and specializing to affine `n`-space `𝔸(n; Spec K)` produces the
canonical coordinate homeomorphism `(𝔸(n; Spec K)).Analytification K ≃ₜ (n → K)`.

## Main declarations

- `AlgebraicGeometry.Scheme.Analytification.evalTopAlgHomEquiv`: equivalence
  `X.Analytification K ≃ (Γ(X, ⊤) →ₐ[K] K)` for an affine `K`-scheme `X`.
- `AlgebraicGeometry.Scheme.Analytification.range_evalTop_of_isAffine`: for an affine `K`-scheme
  `X`, the image of `evalTop` in `Γ(X, ⊤) → K` equals the set of `K`-algebra homomorphisms
  `Γ(X, ⊤) →ₐ[K] K`.
- `AlgebraicGeometry.Scheme.Analytification.range_evalTop_eq_setOf_ringHom_of_isAffine`: intrinsic
  ring-homomorphism characterization of the image of `evalTop` for affine `X`.
- `AlgebraicGeometry.Scheme.Analytification.evalTop_injective_of_isAffine`: global section
  evaluation separates points on affine `K`-schemes.
- `AlgebraicGeometry.Scheme.Analytification.analyticTopology_eq_induced_of_isAffine`: on an affine
  scheme, the analytic topology equals the topology induced from `Γ(X, ⊤) → K`.
- `AlgebraicGeometry.Scheme.Analytification.isEmbedding_evalTop_of_isAffine`: topological embedding
  of `X.Analytification K` into `Γ(X, ⊤) → K` for affine `X`.
- `AlgebraicGeometry.Spec.analytificationEquivAlgHom`: equivalence
  `(Spec A).Analytification K ≃ (A →ₐ[K] K)` for a `K`-algebra `A`.
- `AlgebraicGeometry.Spec.range_analytificationEquivAlgHom`: character image characterization in
  `A → K` for `Spec A`.
- `AlgebraicGeometry.Spec.isEmbedding_analytificationEquivAlgHom`: topological embedding of
  `(Spec A).Analytification K` into `A → K`.
- `AlgebraicGeometry.Spec.analyticTopology_eq_induced`: character-induced topology characterization
  on `(Spec A).Analytification K`.
- `AlgebraicGeometry.AffineSpace.analytificationEquiv`: algebraic bijection
  `(𝔸(n; Spec K)).Analytification K ≃ (n → K)`.
- `AlgebraicGeometry.AffineSpace.instNontrivialAnalytification`: nontriviality of
  `(𝔸(n; Spec K)).Analytification K` over a nontrivial commutative ring `K` and nonempty `n`.
- `AlgebraicGeometry.AffineSpace.analytificationHomeomorph`: canonical homeomorphism
  `(𝔸(n; Spec K)).Analytification K ≃ₜ (n → K)`.
- `AlgebraicGeometry.AffineSpace.not_compactSpace_analytification`: non-compactness of
  `(𝔸(n; Spec K)).Analytification K` for nonempty `n` over a noncompact topological field `K`.
- `AlgebraicGeometry.nontrivial_analytification_affineLine_complex`: non-vacuity witness showing
  `(𝔸(Fin 1; Spec ℂ)).Analytification ℂ` is nontrivial.
- `AlgebraicGeometry.not_compactSpace_analytification_affineLine_complex`: witness showing
  `(𝔸(Fin 1; Spec ℂ)).Analytification ℂ` is noncompact.
- `AlgebraicGeometry.range_evalTop_affineLine_complex_witness`: witness showing the image of global
  section evaluation on `𝔸(Fin 1; Spec ℂ)` is nontrivial and equals `ℂ`-algebra characters.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

namespace Scheme.Analytification

section AffineAlgebra

variable {K : Type u} [CommRing K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsAffine X]

/-- On an affine scheme `X` over `Spec K` whose `K`-algebra structure on `Γ(X, ⊤)` agrees with
`X ↘ Spec K`, global section evaluation induces a bijection between `X.Analytification K` and
`K`-algebra homomorphisms `Γ(X, ⊤) →ₐ[K] K`. -/
noncomputable def evalTopAlgHomEquiv [Algebra K Γ(X, ⊤)]
    (halg : algebraMap K Γ(X, ⊤) =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom) :
    X.Analytification K ≃ (Γ(X, ⊤) →ₐ[K] K) where
  toFun p := p.evalTopAlgHom halg
  invFun φ := mk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.isoSpec.inv) (by
    let x := ((X ↘ Spec (.of K)).pointsEquivAlgHom halg).symm φ
    have hx : x.left = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.isoSpec.inv :=
      Scheme.Hom.pointsEquivAlgHom_symm_apply_left (X ↘ Spec (.of K)) halg φ
    have hw : x.left ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := Over.w x
    rwa [hx] at hw)
  left_inv p := by
    ext1
    let x : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk (X ↘ Spec (.of K)) :=
      Over.homMk p.hom (by simp)
    have hφ : (X ↘ Spec (.of K)).pointsEquivAlgHom halg x = p.evalTopAlgHom halg := by
      ext s
      exact (Scheme.Hom.pointsEquivAlgHom_apply (X ↘ Spec (.of K)) halg x s).trans
        (p.evalTop_apply s).symm
    have hsymm := congrArg Over.Hom.left
      (((X ↘ Spec (.of K)).pointsEquivAlgHom halg).symm_apply_apply x)
    rw [hφ, Scheme.Hom.pointsEquivAlgHom_symm_apply_left] at hsymm
    exact hsymm
  right_inv φ := by
    ext s
    let x := ((X ↘ Spec (.of K)).pointsEquivAlgHom halg).symm φ
    have hx : x.left = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.isoSpec.inv :=
      Scheme.Hom.pointsEquivAlgHom_symm_apply_left (X ↘ Spec (.of K)) halg φ
    rw [evalTopAlgHom_apply, evalTop_apply]
    change (Scheme.ΓSpecIso (.of K)).hom
      ((Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.isoSpec.inv).appTop s) = φ s
    rw [← hx, ← Scheme.Hom.pointsEquivAlgHom_apply (X ↘ Spec (.of K)) halg x s,
      Equiv.apply_symm_apply]

/-- The underlying function of `evalTopAlgHomEquiv halg` is `evalTopAlgHom halg`. -/
theorem evalTopAlgHomEquiv_def [Algebra K Γ(X, ⊤)]
    (halg : algebraMap K Γ(X, ⊤) =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom) :
    (evalTopAlgHomEquiv halg : X.Analytification K → Γ(X, ⊤) →ₐ[K] K) =
      evalTopAlgHom halg := rfl

/-- Applying `evalTopAlgHomEquiv halg` to `p` returns the `K`-algebra homomorphism
`p.evalTopAlgHom halg`. -/
@[simp, grind =]
theorem evalTopAlgHomEquiv_apply [Algebra K Γ(X, ⊤)]
    (halg : algebraMap K Γ(X, ⊤) =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom)
    (p : X.Analytification K) :
    evalTopAlgHomEquiv halg p = p.evalTopAlgHom halg := rfl

/-- The underlying scheme morphism of `(evalTopAlgHomEquiv halg).symm φ` is
`Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.isoSpec.inv`. -/
@[simp, grind =]
theorem evalTopAlgHomEquiv_symm_hom [Algebra K Γ(X, ⊤)]
    (halg : algebraMap K Γ(X, ⊤) =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom)
    (φ : Γ(X, ⊤) →ₐ[K] K) :
    ((evalTopAlgHomEquiv halg).symm φ).hom =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.isoSpec.inv := rfl

/-- Evaluating a global section `s ∈ Γ(X, ⊤)` at `(evalTopAlgHomEquiv halg).symm φ` recovers
`φ s`. -/
@[simp, grind =]
theorem evalTop_evalTopAlgHomEquiv_symm [Algebra K Γ(X, ⊤)]
    (halg : algebraMap K Γ(X, ⊤) =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom)
    (φ : Γ(X, ⊤) →ₐ[K] K) (s : Γ(X, ⊤)) :
    ((evalTopAlgHomEquiv halg).symm φ).evalTop s = φ s := by
  rw [← evalTopAlgHom_apply halg, ← evalTopAlgHomEquiv_apply halg, Equiv.apply_symm_apply]

/-- On an affine scheme `X` over `Spec K` whose `K`-algebra structure on `Γ(X, ⊤)` agrees with
`X ↘ Spec K`, the image of global section evaluation `X.Analytification K → (Γ(X, ⊤) → K)` equals
the set of `K`-algebra homomorphisms `Γ(X, ⊤) →ₐ[K] K`. -/
theorem range_evalTop_of_isAffine [Algebra K Γ(X, ⊤)]
    (halg : algebraMap K Γ(X, ⊤) =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom) :
    Set.range (fun p : X.Analytification K ↦ fun s : Γ(X, ⊤) ↦ p.evalTop s) =
      Set.range (fun φ : Γ(X, ⊤) →ₐ[K] K ↦ (φ : Γ(X, ⊤) → K)) := by
  have hcomp :
      (fun p : X.Analytification K ↦ fun s : Γ(X, ⊤) ↦ p.evalTop s) =
        (fun φ : Γ(X, ⊤) →ₐ[K] K ↦ (φ : Γ(X, ⊤) → K)) ∘ evalTopAlgHomEquiv halg := rfl
  rw [hcomp, (evalTopAlgHomEquiv halg).surjective.range_comp]

/-- On an affine scheme `X` over `Spec K`, the image of global section evaluation in `Γ(X, ⊤) → K`
consists of the ring homomorphisms `Γ(X, ⊤) →+* K` compatible with the structure morphism
`X ↘ Spec K`. -/
theorem range_evalTop_eq_setOf_ringHom_of_isAffine :
    Set.range (fun p : X.Analytification K ↦ fun s : Γ(X, ⊤) ↦ p.evalTop s) =
      { f : Γ(X, ⊤) → K | ∃ φ : Γ(X, ⊤) →+* K,
        φ.comp ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom =
          RingHom.id K ∧ (φ : Γ(X, ⊤) → K) = f } := by
  let alg : Algebra K Γ(X, ⊤) := globalSectionsAlgebra (K := K) (X := X)
  rw [@range_evalTop_of_isAffine K _ X _ _ alg
    (algebraMap_globalSectionsAlgebra (K := K) (X := X))]
  ext f
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.toRingHom, RingHom.ext fun k ↦ φ.commutes k, rfl⟩
  · rintro ⟨φ, hcomp, rfl⟩
    exact ⟨{ φ with commutes' := fun k ↦ RingHom.congr_fun hcomp k }, rfl⟩

/-- On an affine scheme `X` over `Spec K`, global section evaluation separates points of
`X.Analytification K`. -/
theorem evalTop_injective_of_isAffine :
    Function.Injective (evalTop (K := K) (X := X)) := by
  intro p q h
  ext
  apply ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso (.of K)).hom]
  apply CommRingCat.hom_ext
  rwa [← evalTop_eq_appTop, ← evalTop_eq_appTop]

end AffineAlgebra

section AffineTopology

variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [T1Space K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsAffine X]

private theorem exists_piOpen_nhd_of_mem_basicSet {U : X.Opens} {s : Γ(X, U)} {W : Set K}
    (hW : IsOpen W) {p : X.Analytification K} (hp : p ∈ basicSet U s W) :
    ∃ M : Set (Γ(X, ⊤) → K), IsOpen M ∧
      (fun r ↦ p.evalTop r) ∈ M ∧
      (fun (q : X.Analytification K) (r : Γ(X, ⊤)) ↦ q.evalTop r) ⁻¹' M ⊆ basicSet U s W := by
  obtain ⟨hpU, hsW⟩ := mem_basicSet_iff.mp hp
  have hp_mem : p.toScheme ∈ U := top_le_preimage_iff_toScheme_mem.mp hpU
  obtain ⟨_, ⟨g, rfl⟩, hpg, hgU⟩ :=
    Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen X) hp_mem
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, hloc⟩ :=
    IsLocalization.surj (Submonoid.powers g) (X.presheaf.map (homOfLE hgU).op s)
  dsimp only at hloc
  have heq_eval : ∀ (q : X.Analytification K), q.evalTop g ≠ 0 →
      ∃ hqU : ⊤ ≤ q.hom ⁻¹ᵁ U, q.evalSection U hqU s = q.evalTop a * (q.evalTop g ^ m)⁻¹ := by
    intro q hqg
    have hq_bg : ⊤ ≤ q.hom ⁻¹ᵁ X.basicOpen g :=
      top_le_preimage_iff_toScheme_mem.mpr ((toScheme_mem_basicOpen_top_iff q g).mpr hqg)
    have hqU : ⊤ ≤ q.hom ⁻¹ᵁ U := hq_bg.trans (q.hom.preimage_mono hgU)
    have hq_top : (⊤ : (Spec (.of K)).Opens) ≤ q.hom ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial
    refine ⟨hqU, ?_⟩
    have happ := congrArg (q.evalSection (X.basicOpen g) hq_bg) hloc
    rw [map_mul] at happ
    change q.evalSection (X.basicOpen g) hq_bg (X.presheaf.map (homOfLE hgU).op s) *
        q.evalSection (X.basicOpen g) hq_bg
          (X.presheaf.map (homOfLE (X.basicOpen_le g)).op (g ^ m)) =
      q.evalSection (X.basicOpen g) hq_bg
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op a) at happ
    rw [evalSection_res hgU q hq_bg hqU s,
      evalSection_res (X.basicOpen_le g) q hq_bg hq_top (g ^ m),
      evalSection_res (X.basicOpen_le g) q hq_bg hq_top a,
      evalSection_top, map_pow] at happ
    have hpow : q.evalTop g ^ m ≠ 0 := pow_ne_zero m hqg
    calc q.evalSection U hqU s
        = q.evalSection U hqU s * (q.evalTop g ^ m * (q.evalTop g ^ m)⁻¹) := by
          rw [mul_inv_cancel₀ hpow, mul_one]
      _ = q.evalTop a * (q.evalTop g ^ m)⁻¹ := by rw [← mul_assoc, happ]
  let M₀ : Set (Γ(X, ⊤) → K) := { φ | φ g ≠ 0 }
  have hM₀ : IsOpen M₀ := isOpen_compl_singleton.preimage (continuous_apply g)
  let ψ : (Γ(X, ⊤) → K) → K := fun φ ↦ φ a * (φ g ^ m)⁻¹
  have hψ : ContinuousOn ψ M₀ :=
    (continuous_apply a).continuousOn.mul
      (((continuous_apply g).pow m).continuousOn.inv₀ fun φ hφ ↦ pow_ne_zero m hφ)
  refine ⟨M₀ ∩ ψ ⁻¹' W, hψ.isOpen_inter_preimage hM₀ hW, ?_, ?_⟩
  · have hpg' : p.evalTop g ≠ 0 := (toScheme_mem_basicOpen_top_iff p g).mp hpg
    obtain ⟨hpU', heval⟩ := heq_eval p hpg'
    exact ⟨hpg', by simpa only [Set.mem_preimage, ψ, ← heval] using hsW⟩
  · intro q ⟨hqg, hqW⟩
    obtain ⟨hqU, heval⟩ := heq_eval q hqg
    dsimp only [Set.mem_preimage, ψ] at hqW
    exact mem_basicSet_iff.mpr ⟨hqU, by rwa [heval]⟩

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, the analytic topology on an affine `K`-scheme `X` equals the topology induced by global
section evaluation `X.Analytification K → (Γ(X, ⊤) → K)`. -/
theorem analyticTopology_eq_induced_of_isAffine :
    instTopologicalSpaceAnalytification (K := K) (X := X) =
      TopologicalSpace.induced (fun p s ↦ p.evalTop s) Pi.topologicalSpace := by
  refine le_antisymm ?_ ?_
  · exact continuous_iff_le_induced.mp (continuous_pi continuous_evalTop)
  · rw [instTopologicalSpaceAnalytification_def]
    refine le_generateFrom fun S hS ↦ ?_
    obtain ⟨U, s, W, hW, rfl⟩ := hS
    choose M hM_open hpM hM_sub using fun p : basicSet U s W ↦
      exists_piOpen_nhd_of_mem_basicSet hW p.property
    have heq : basicSet U s W =
        (fun (q : X.Analytification K) (r : Γ(X, ⊤)) ↦ q.evalTop r) ⁻¹' (⋃ p, M p) := by
      ext q
      constructor
      · intro hq
        exact Set.mem_preimage.mpr (Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hpM ⟨q, hq⟩⟩)
      · intro hq
        obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (Set.mem_preimage.mp hq)
        exact hM_sub p hp
    rw [heq]
    exact isOpen_induced (isOpen_iUnion hM_open)

/-- On an affine scheme `X` over a `T₁` topological field `K` with continuous ring operations and
continuous nonzero inversion, global section evaluation embeds `X.Analytification K`
topologically into `Γ(X, ⊤) → K`. -/
theorem isEmbedding_evalTop_of_isAffine :
    Topology.IsEmbedding (fun p : X.Analytification K ↦ fun s : Γ(X, ⊤) ↦ p.evalTop s) where
  eq_induced := analyticTopology_eq_induced_of_isAffine
  injective _ _ h := evalTop_injective_of_isAffine (RingHom.ext (congrFun h))

end AffineTopology

end Scheme.Analytification

namespace Spec

section CommRing

variable {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]

/-- For a `K`-algebra `A`, the `K`-points `(Spec A).Analytification K` are canonically in bijection
with `K`-algebra homomorphisms `A →ₐ[K] K`. -/
noncomputable def analytificationEquivAlgHom :
    (Spec (.of A)).Analytification K ≃ (A →ₐ[K] K) :=
  (Equiv.subtypeEquivRight fun f ↦ by
    have hK : Spec.algebraMap K K = 𝟙 (Spec (.of K)) := by simp [Spec.algebraMap]
    rw [specOverSpec_over, Spec.algebraMap, hK]).trans Spec.homEquivAlgHom

/-- Unfolding lemma for `Spec.analytificationEquivAlgHom` in terms of `Spec.homEquivAlgHom`. -/
theorem analytificationEquivAlgHom_def :
    analytificationEquivAlgHom (K := K) (A := A) =
      (Equiv.subtypeEquivRight fun f ↦ by
        have hK : Spec.algebraMap K K = 𝟙 (Spec (.of K)) := by simp [Spec.algebraMap]
        rw [specOverSpec_over, Spec.algebraMap, hK]).trans Spec.homEquivAlgHom := rfl

/-- The underlying scheme morphism of `Spec.analytificationEquivAlgHom.symm φ` is
`Spec.map (CommRingCat.ofHom φ.toRingHom)`. -/
@[simp, grind =]
theorem analytificationEquivAlgHom_symm_hom (φ : A →ₐ[K] K) :
    (analytificationEquivAlgHom.symm φ).hom = Spec.map (CommRingCat.ofHom φ.toRingHom) := rfl

/-- Character evaluation `Spec.analytificationEquivAlgHom p a` agrees with evaluating
`(Scheme.ΓSpecIso (.of A)).inv a` at `p`. -/
@[simp, grind =]
theorem analytificationEquivAlgHom_apply (p : (Spec (.of A)).Analytification K) (a : A) :
    analytificationEquivAlgHom p a = p.evalTop ((Scheme.ΓSpecIso (.of A)).inv a) := by
  obtain ⟨φ, rfl⟩ := analytificationEquivAlgHom.symm.surjective p
  rw [Equiv.apply_symm_apply, Scheme.Analytification.evalTop_apply,
    analytificationEquivAlgHom_symm_hom]
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.toRingHom)) a
  have h' := congrArg (Scheme.ΓSpecIso (.of K)).hom h
  simp only [CategoryTheory.comp_apply, CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, Iso.inv_hom_id_apply] at h'
  exact h'

/-- Global section evaluation on `Spec A` agrees with character evaluation via `Scheme.ΓSpecIso`. -/
theorem evalTop_eq_analytificationEquivAlgHom (p : (Spec (.of A)).Analytification K)
    (s : Γ(Spec (.of A), ⊤)) :
    p.evalTop s = analytificationEquivAlgHom p ((Scheme.ΓSpecIso (.of A)).hom s) := by
  rw [analytificationEquivAlgHom_apply, Iso.hom_inv_id_apply]

/-- For a `K`-algebra `A`, the image of character evaluation
`(Spec A).Analytification K → (A → K)` equals the set of `K`-algebra homomorphisms `A →ₐ[K] K`. -/
theorem range_analytificationEquivAlgHom :
    Set.range (fun (p : (Spec (.of A)).Analytification K) (a : A) ↦
      analytificationEquivAlgHom p a) =
      Set.range (fun φ : A →ₐ[K] K ↦ (φ : A → K)) := by
  have hcomp :
      (fun (p : (Spec (.of A)).Analytification K) (a : A) ↦ analytificationEquivAlgHom p a) =
        (fun φ : A →ₐ[K] K ↦ (φ : A → K)) ∘ analytificationEquivAlgHom := rfl
  rw [hcomp, analytificationEquivAlgHom.surjective.range_comp]

end CommRing

section FieldTopology

variable {K A : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]
  [T1Space K] [CommRing A] [Algebra K A]

/-- For a `K`-algebra `A` over a `T₁` topological field `K` with continuous ring operations and
continuous nonzero inversion, `(Spec A).Analytification K` embeds topologically into `A → K`. -/
theorem isEmbedding_analytificationEquivAlgHom :
    Topology.IsEmbedding
      (fun (p : (Spec (.of A)).Analytification K) (a : A) ↦ analytificationEquivAlgHom p a) := by
  let H : (Γ(Spec (.of A), ⊤) → K) ≃ₜ (A → K) :=
    { toFun := fun g a ↦ g ((Scheme.ΓSpecIso (.of A)).inv a)
      invFun := fun f s ↦ f ((Scheme.ΓSpecIso (.of A)).hom s)
      left_inv := fun g ↦ funext fun s ↦ by simp
      right_inv := fun f ↦ funext fun a ↦ by simp
      continuous_toFun := continuous_pi fun _ ↦ continuous_apply _
      continuous_invFun := continuous_pi fun _ ↦ continuous_apply _ }
  have hcomp :
      (fun (p : (Spec (.of A)).Analytification K) (a : A) ↦ analytificationEquivAlgHom p a) =
        H ∘ fun p s ↦ p.evalTop s := by
    ext p a
    exact analytificationEquivAlgHom_apply p a
  rw [hcomp]
  exact H.isEmbedding.comp Scheme.Analytification.isEmbedding_evalTop_of_isAffine

/-- For a `K`-algebra `A` over a `T₁` topological field `K` with continuous ring operations and
continuous nonzero inversion, the analytic topology on `(Spec A).Analytification K` coincides with
the topology induced by character evaluation into `A → K`. -/
theorem analyticTopology_eq_induced :
    Scheme.Analytification.instTopologicalSpaceAnalytification (K := K) (X := Spec (.of A)) =
      TopologicalSpace.induced
        (fun (p : (Spec (.of A)).Analytification K) (a : A) ↦ analytificationEquivAlgHom p a)
        Pi.topologicalSpace := isEmbedding_analytificationEquivAlgHom.eq_induced

end FieldTopology

end Spec

namespace AffineSpace

section CommRing

/-- Over any commutative ring `K`, the `K`-points of `𝔸(n; Spec K)` are canonically in bijection
with coordinate tuples `n → K`. -/
noncomputable def analytificationEquiv (K : Type u) [CommRing K] (n : Type u) :
    (𝔸(n; Spec (.of K))).Analytification K ≃ (n → K) where
  toFun p i := p.evalTop (coord (Spec (.of K)) i)
  invFun v := Scheme.Analytification.mk
    (homOfVector (𝟙 (Spec (.of K))) (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (v i)))
    (homOfVector_over _ _)
  left_inv p := by
    ext1
    dsimp only [Scheme.Analytification.mk_hom]
    refine hom_ext ((homOfVector_over _ _).trans p.over.symm) fun i ↦ ?_
    rw [homOfVector_appTop_coord, Scheme.Analytification.evalTop_apply, Iso.hom_inv_id_apply]
  right_inv v := by
    ext i
    simp [Scheme.Analytification.evalTop_apply]

/-- The `i`-th coordinate of `analytificationEquiv K n p` is `p.evalTop (coord (Spec K) i)`. -/
@[simp, grind =]
theorem analytificationEquiv_apply {K : Type u} [CommRing K] {n : Type u}
    (p : (𝔸(n; Spec (.of K))).Analytification K) (i : n) :
    analytificationEquiv K n p i = p.evalTop (coord (Spec (.of K)) i) := rfl

/-- The underlying scheme morphism of `(analytificationEquiv K n).symm v` is `homOfVector` applied
to the coordinates `(Scheme.ΓSpecIso (.of K)).inv (v i)`. -/
@[simp, grind =]
theorem analytificationEquiv_symm_hom {K : Type u} [CommRing K] {n : Type u} (v : n → K) :
    ((analytificationEquiv K n).symm v).hom =
      homOfVector (𝟙 (Spec (.of K))) (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (v i)) := rfl

/-- Evaluating the `i`-th coordinate function at `(analytificationEquiv K n).symm v` recovers
`v i`. -/
@[simp, grind =]
theorem evalTop_analytificationEquiv_symm_coord {K : Type u} [CommRing K] {n : Type u}
    (v : n → K) (i : n) :
    ((analytificationEquiv K n).symm v).evalTop (coord (Spec (.of K)) i) = v i := by
  rw [← analytificationEquiv_apply, Equiv.apply_symm_apply]

/-- Over any nontrivial commutative ring `K` and nonempty index type `n`, the analytification of
affine space `𝔸(n; Spec K)` is nontrivial. -/
instance instNontrivialAnalytification {K : Type u} [CommRing K] [Nontrivial K]
    {n : Type u} [Nonempty n] :
    Nontrivial ((𝔸(n; Spec (.of K))).Analytification K) :=
  (analytificationEquiv K n).symm.injective.nontrivial

end CommRing

section FieldTopology

/-- Over a `T₁` topological field `K` with continuous ring operations and continuous nonzero
inversion, the analytification of `𝔸(n; Spec K)` is canonically homeomorphic to `n → K` with the
product topology. -/
noncomputable def analytificationHomeomorph (K : Type u) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] (n : Type u) :
    (𝔸(n; Spec (.of K))).Analytification K ≃ₜ (n → K) where
  toEquiv := analytificationEquiv K n
  continuous_toFun :=
    continuous_pi fun i ↦ Scheme.Analytification.continuous_evalTop (coord (Spec (.of K)) i)
  continuous_invFun := by
    change Continuous fun v : n → K ↦ (analytificationEquiv K n).symm v
    rw [Scheme.Analytification.isEmbedding_evalTop_of_isAffine.continuous_iff, continuous_pi_iff]
    intro s
    change Continuous fun v : n → K ↦ ((analytificationEquiv K n).symm v).evalTop s
    let e := isoOfIsAffine n (Spec (.of K))
    let P : MvPolynomial n Γ(Spec (.of K), ⊤) := (Scheme.ΓSpecIso _).hom (e.inv.appTop s)
    have hs : MvPolynomial.eval₂Hom ((𝔸(n; Spec (.of K)) ↘ Spec (.of K)).appTop).hom
        (coord (Spec (.of K))) P = s := by
      have hcomp :
          e.inv.appTop ≫ (Scheme.ΓSpecIso _).hom ≫
            CommRingCat.ofHom (MvPolynomial.eval₂Hom
              ((𝔸(n; Spec (.of K)) ↘ Spec (.of K)).appTop).hom (coord (Spec (.of K)))) =
          𝟙 Γ(𝔸(n; Spec (.of K)), ⊤) := by
        rw [← isoOfIsAffine_hom_appTop, ← Scheme.Hom.comp_appTop, e.hom_inv_id,
          Scheme.Hom.id_appTop]
      exact congrArg (fun f : Γ(𝔸(n; Spec (.of K)), ⊤) ⟶ Γ(𝔸(n; Spec (.of K)), ⊤) ↦ f s) hcomp
    rw [← hs]
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval₂Hom_C, Scheme.Analytification.evalTop_appTop_over]
      exact continuous_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval₂Hom_X', evalTop_analytificationEquiv_symm_coord]
      exact hp.mul (continuous_apply i)

/-- The underlying bijection of `analytificationHomeomorph` is `analytificationEquiv`. -/
theorem analytificationHomeomorph_toEquiv {K : Type u} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : Type u} :
    (analytificationHomeomorph K n).toEquiv = analytificationEquiv K n := rfl

/-- The `i`-th coordinate of `analytificationHomeomorph K n p` is
`p.evalTop (coord (Spec K) i)`. -/
@[simp, grind =]
theorem analytificationHomeomorph_apply {K : Type u} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : Type u}
    (p : (𝔸(n; Spec (.of K))).Analytification K) (i : n) :
    analytificationHomeomorph K n p i = p.evalTop (coord (Spec (.of K)) i) := rfl

/-- The underlying scheme morphism of `(analytificationHomeomorph K n).symm v` is `homOfVector`
applied to the coordinates `(Scheme.ΓSpecIso (.of K)).inv (v i)`. -/
@[simp, grind =]
theorem analytificationHomeomorph_symm_apply {K : Type u} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : Type u} (v : n → K) :
    ((analytificationHomeomorph K n).symm v).hom =
      homOfVector (𝟙 (Spec (.of K))) (fun i ↦ (Scheme.ΓSpecIso (.of K)).inv (v i)) := rfl

/-- Evaluating the `i`-th coordinate function at `(analytificationHomeomorph K n).symm v` recovers
`v i`. -/
@[simp, grind =]
theorem evalTop_analytificationHomeomorph_symm_coord {K : Type u} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] {n : Type u} (v : n → K) (i : n) :
    ((analytificationHomeomorph K n).symm v).evalTop (coord (Spec (.of K)) i) = v i :=
  evalTop_analytificationEquiv_symm_coord v i

/-- Over a noncompact `T₁` topological field `K` with continuous ring operations and continuous
nonzero inversion, the analytification of `𝔸(n; Spec K)` for nonempty `n` is noncompact. -/
theorem not_compactSpace_analytification {K : Type u} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] [NoncompactSpace K]
    {n : Type u} [Nonempty n] :
    ¬ CompactSpace ((𝔸(n; Spec (.of K))).Analytification K) := by
  intro hcomp
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hK_pi : CompactSpace (n → K) := (analytificationHomeomorph K n).compactSpace
  have hsurj : Function.Surjective (fun v : n → K ↦ v i₀) :=
    fun x ↦ ⟨fun _ ↦ x, rfl⟩
  have hK : CompactSpace K :=
    ⟨by rw [← Set.range_eq_univ.mpr hsurj, ← Set.image_univ];
        exact isCompact_univ.image (continuous_apply i₀)⟩
  exact not_compactSpace_iff.mpr inferInstance hK

end FieldTopology

end AffineSpace

section Witnesses

/-- Non-vacuity witness: the complex analytification of the affine line `𝔸(Fin 1; Spec ℂ)` is
nontrivial. -/
theorem nontrivial_analytification_affineLine_complex :
    Nontrivial ((𝔸(Fin 1; Spec (.of ℂ))).Analytification ℂ) := inferInstance

/-- Non-compactness witness: the complex analytification of the affine line `𝔸(Fin 1; Spec ℂ)` is
not compact. -/
theorem not_compactSpace_analytification_affineLine_complex :
    ¬ CompactSpace ((𝔸(Fin 1; Spec (.of ℂ))).Analytification ℂ) :=
  AffineSpace.not_compactSpace_analytification

/-- Non-vacuity witness on the complex affine line `𝔸(Fin 1; Spec ℂ)`: the image of global section
evaluation in `Γ(X, ⊤) → ℂ` is nontrivial and coincides with the set of `ℂ`-algebra homomorphisms
`Γ(X, ⊤) →ₐ[ℂ] ℂ`. -/
theorem range_evalTop_affineLine_complex_witness :
    let X := 𝔸(Fin 1; Spec (.of ℂ))
    let _ : Algebra ℂ Γ(X, ⊤) := Scheme.Analytification.globalSectionsAlgebra
    (Set.range (fun p : X.Analytification ℂ ↦ fun s : Γ(X, ⊤) ↦ p.evalTop s)).Nontrivial ∧
      Set.range (fun p : X.Analytification ℂ ↦ fun s : Γ(X, ⊤) ↦ p.evalTop s) =
        Set.range (fun φ : Γ(X, ⊤) →ₐ[ℂ] ℂ ↦ (φ : Γ(X, ⊤) → ℂ)) := by
  let X := 𝔸(Fin 1; Spec (.of ℂ))
  let _ : Algebra ℂ Γ(X, ⊤) := Scheme.Analytification.globalSectionsAlgebra
  refine ⟨?_, Scheme.Analytification.range_evalTop_of_isAffine
    (Scheme.Analytification.algebraMap_globalSectionsAlgebra (K := ℂ) (X := X))⟩
  let p₀ : X.Analytification ℂ := (AffineSpace.analytificationEquiv ℂ (Fin 1)).symm (fun _ ↦ 0)
  let p₁ : X.Analytification ℂ := (AffineSpace.analytificationEquiv ℂ (Fin 1)).symm (fun _ ↦ 1)
  refine ⟨fun s ↦ p₀.evalTop s, ⟨p₀, rfl⟩, fun s ↦ p₁.evalTop s, ⟨p₁, rfl⟩, ?_⟩
  intro h
  have h01 := congrFun h (AffineSpace.coord (Spec (.of ℂ)) 0)
  dsimp only [p₀, p₁] at h01
  rw [AffineSpace.evalTop_analytificationEquiv_symm_coord,
    AffineSpace.evalTop_analytificationEquiv_symm_coord] at h01
  exact zero_ne_one h01

end Witnesses

end AlgebraicGeometry

end
