module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.FrobeniusEndomorphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.GeneralLinear
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Translation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Power
public import TauCeti.AlgebraicGeometry.Quotient.Affine
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Invariant Semistable Loci, Weight Polytopes, and the Hilbert–Mumford Numerical Criterion

In Mumford's Geometric Invariant Theory (GIT), the semistable locus of a polarized projective
scheme acted upon linearly by a group $G$ is covered by affine nonvanishing loci of positive-degree
homogeneous invariants, while for torus and reductive group actions membership in the semistable or
stable locus is governed numerically by cocharacters and weight polytopes.

1. **Graded GIT Nullcone, Projective Semistable Locus, and Affine Contraction**:
   `AlgebraicGeometry.IsGradedMulSemiringAction`, `AlgebraicGeometry.posHomogeneousInvariants`,
   `AlgebraicGeometry.gitNullconeIdeal`, `AlgebraicGeometry.gitSemistableOpens` on `Proj 𝒜`, chart
   closure, group-action invariance via `AlgebraicGeometry.projectiveSpectrumActionHomeomorph` and
   `AlgebraicGeometry.projActionIso`, and fiber contraction on `TauCeti.AffineInvariantQuotient`.
2. **Hilbert–Mumford Weight and Weight Polytope Convex-Hull Criterion**:
   `AlgebraicGeometry.hilbertMumfordWeightBot` (`WithBot R`, `⊥` on `∅`),
   `AlgebraicGeometry.hilbertMumfordWeight`, `AlgebraicGeometry.IsHilbertMumfordSemistable`,
   `AlgebraicGeometry.IsHilbertMumfordStable`, and Hahn–Banach criteria $0 \in \mathrm{conv}(S)$ and
   $0 \in \mathrm{int}(\mathrm{conv}(S))$.
3. **Torus Semi-Invariant Monomials, Binary Forms, and Authentic Witnesses**:
   `AlgebraicGeometry.torusSemiInvariant_tfae`, `AlgebraicGeometry.binaryFormWeight` root-support
   criteria, and witnesses in `EuclideanSpace ℝ (Fin 2)` and on $\mathbb{P}^1_{\mathbb{Q}}$.

## Main declarations

* `AlgebraicGeometry.IsGradedMulSemiringAction`, `AlgebraicGeometry.posHomogeneousInvariants`,
  `AlgebraicGeometry.gitNullconeIdeal`, `AlgebraicGeometry.gitSemistableOpens`.
* `AlgebraicGeometry.projectiveSpectrumActionHomeomorph`, `AlgebraicGeometry.projActionIso`,
  `AlgebraicGeometry.affineInvariantQuotient_projection_base_eq_iff`.
* `AlgebraicGeometry.hilbertMumfordWeightBot`, `AlgebraicGeometry.hilbertMumfordWeight`,
  `AlgebraicGeometry.IsHilbertMumfordSemistable`, `AlgebraicGeometry.IsHilbertMumfordStable`.
* `AlgebraicGeometry.isHilbertMumfordSemistable_iff_zero_mem_convexHull`,
  `AlgebraicGeometry.isHilbertMumfordStable_iff_zero_mem_interior_convexHull`.
* `AlgebraicGeometry.torusSemiInvariant_tfae`, `AlgebraicGeometry.binaryFormWeight`,
  `AlgebraicGeometry.isHilbertMumfordSemistable_binaryForm_iff`,
  `AlgebraicGeometry.isHilbertMumfordStable_binaryForm_iff`.
-/

public section

open CategoryTheory AlgebraicGeometry Set Finset Polynomial
open scoped Pointwise

namespace AlgebraicGeometry

/-! ### 1. Graded GIT Nullcone, Semistable Open Locus on `Proj`, and Affine Contraction -/

/-- A multiplicative semiring action of a monoid `G` on a semiring `A` is **graded** with respect
to `𝒜 : ℕ → σ` if every monoid element preserves each homogeneous component `𝒜 n`. -/
class IsGradedMulSemiringAction (G : Type*) {A σ : Type*} [Monoid G] [Semiring A]
    [MulSemiringAction G A] [SetLike σ A] (𝒜 : ℕ → σ) : Prop where
  /-- Each homogeneous piece `𝒜 n` is stable under the action of `G`. -/
  smul_mem : ∀ (g : G) (n : ℕ) ⦃x : A⦄, x ∈ 𝒜 n → g • x ∈ 𝒜 n

/-- Any trivial monoid action on a graded semiring is automatically degree-preserving. -/
theorem isGradedMulSemiringAction_of_trivial {G A σ : Type*} [Monoid G] [Semiring A]
    [MulSemiringAction G A] [SetLike σ A] (𝒜 : ℕ → σ) (htriv : ∀ (g : G) (a : A), g • a = a) :
    IsGradedMulSemiringAction G 𝒜 where
  smul_mem g _ x hx := (htriv g x).symm ▸ hx

section PosHomogeneousInvariants

variable {A σ : Type*} [Semiring A] [SetLike σ A]
  (G : Type*) [Monoid G] [MulSemiringAction G A] (𝒜 : ℕ → σ)

/-- Positive-degree homogeneous `G`-invariants $I_+^G(\mathcal{A})$ of a graded semiring `A`. -/
def posHomogeneousInvariants : Set A := { f : A | ∃ d > 0, f ∈ 𝒜 d ∧ ∀ g : G, g • f = f }

/-- Definitional unfolding of `posHomogeneousInvariants`. -/
theorem posHomogeneousInvariants_def :
    posHomogeneousInvariants G 𝒜 = { f : A | ∃ d > 0, f ∈ 𝒜 d ∧ ∀ g : G, g • f = f } := (rfl)

/-- Membership characterization for positive-degree homogeneous `G`-invariants. -/
@[grind =] theorem mem_posHomogeneousInvariants_iff {f : A} :
    f ∈ posHomogeneousInvariants G 𝒜 ↔ ∃ d > 0, f ∈ 𝒜 d ∧ ∀ g : G, g • f = f := Iff.rfl

variable {G 𝒜} [AddSubmonoidClass σ A] [GradedRing 𝒜]

/-- Positive-degree homogeneous `G`-invariants are closed under multiplication. -/
theorem mul_mem_posHomogeneousInvariants {f₁ f₂ : A}
    (hf₁ : f₁ ∈ posHomogeneousInvariants G 𝒜) (hf₂ : f₂ ∈ posHomogeneousInvariants G 𝒜) :
    f₁ * f₂ ∈ posHomogeneousInvariants G 𝒜 := by
  rcases hf₁ with ⟨d₁, hd₁, h₁, inv₁⟩; rcases hf₂ with ⟨d₂, -, h₂, inv₂⟩
  exact ⟨d₁ + d₂, Nat.add_pos_left hd₁ d₂, SetLike.mul_mem_graded h₁ h₂,
    fun g ↦ by rw [smul_mul', inv₁ g, inv₂ g]⟩

/-- Positive-degree homogeneous `G`-invariants are closed under positive powers (`0 < m`). -/
theorem pow_mem_posHomogeneousInvariants {f : A}
    (hf : f ∈ posHomogeneousInvariants G 𝒜) {m : ℕ} (hm : 0 < m) :
    f ^ m ∈ posHomogeneousInvariants G 𝒜 := by
  rcases hf with ⟨d, hd, hfd, inv⟩
  exact ⟨m * d, Nat.mul_pos hm hd, by simpa using SetLike.pow_mem_graded m hfd,
    fun g ↦ by rw [smul_pow', inv g]⟩

end PosHomogeneousInvariants

section NullconeAndSemistable

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : Type*) [Monoid G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Homogeneous GIT nullcone ideal $\mathfrak{N}_G(\mathcal{A}) \subseteq A$ generated by
`posHomogeneousInvariants G 𝒜`. -/
def gitNullconeIdeal : HomogeneousIdeal 𝒜 :=
  ⟨Ideal.span (posHomogeneousInvariants G 𝒜),
    Ideal.homogeneous_span 𝒜 _ fun _ ⟨d, _, hd, _⟩ ↦ ⟨d, hd⟩⟩

/-- Underlying ideal of `gitNullconeIdeal G 𝒜`. -/
@[simp, grind =] theorem toIdeal_gitNullconeIdeal :
    (gitNullconeIdeal G 𝒜).toIdeal = Ideal.span (posHomogeneousInvariants G 𝒜) := (rfl)

/-- The homogeneous GIT nullcone ideal is contained in the irrelevant ideal `𝒜₊`. -/
theorem gitNullconeIdeal_le_irrelevant :
    gitNullconeIdeal G 𝒜 ≤ HomogeneousIdeal.irrelevant 𝒜 := by
  rw [← toIdeal_le_toIdeal_iff, toIdeal_gitNullconeIdeal, Ideal.span_le]
  rintro f ⟨d, hd, hfd, -⟩; exact HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hfd

/-- Projective GIT semistable open locus $(\mathrm{Proj}\,\mathcal{A})^{\mathrm{ss}} =
\bigcup_{f \in I_+^G(\mathcal{A})} D_+(f)$. -/
noncomputable def gitSemistableOpens : (Proj 𝒜).Opens :=
  ⨆ f ∈ posHomogeneousInvariants G 𝒜, Proj.basicOpen 𝒜 f

/-- Definitional unfolding of `gitSemistableOpens`. -/
theorem gitSemistableOpens_def :
    gitSemistableOpens G 𝒜 = ⨆ f ∈ posHomogeneousInvariants G 𝒜, Proj.basicOpen 𝒜 f := (rfl)

variable {G 𝒜}

/-- Every invariant basic open chart `Proj.basicOpen 𝒜 f` lies in `gitSemistableOpens G 𝒜`. -/
theorem basicOpen_le_gitSemistableOpens {f : A} (hf : f ∈ posHomogeneousInvariants G 𝒜) :
    Proj.basicOpen 𝒜 f ≤ gitSemistableOpens G 𝒜 :=
  le_iSup₂_of_le f hf le_rfl

/-- Existential chart characterization of membership in `gitSemistableOpens G 𝒜`. -/
theorem mem_gitSemistableOpens_iff_exists {x : Proj 𝒜} :
    x ∈ gitSemistableOpens G 𝒜 ↔ ∃ f ∈ posHomogeneousInvariants G 𝒜, x ∈ Proj.basicOpen 𝒜 f := by
  rw [gitSemistableOpens_def, TopologicalSpace.Opens.mem_iSup]
  simp only [TopologicalSpace.Opens.mem_iSup, exists_prop]

/-- Nullcone characterization of membership in `gitSemistableOpens G 𝒜`. -/
@[simp, grind =] theorem mem_gitSemistableOpens_iff {x : Proj 𝒜} :
    x ∈ gitSemistableOpens G 𝒜 ↔
      ¬ (gitNullconeIdeal G 𝒜).toIdeal ≤ x.asHomogeneousIdeal.toIdeal := by
  rw [mem_gitSemistableOpens_iff_exists, toIdeal_gitNullconeIdeal, Ideal.span_le, Set.not_subset]
  rfl

/-- Chart power identity `D_+(f ^ m) = D_+(f)` (`0 < m`) inside `gitSemistableOpens G 𝒜`. -/
theorem basicOpen_pow_eq {f : A} (hf : f ∈ posHomogeneousInvariants G 𝒜) {m : ℕ} (hm : 0 < m) :
    Proj.basicOpen 𝒜 (f ^ m) = Proj.basicOpen 𝒜 f ∧
      Proj.basicOpen 𝒜 (f ^ m) ≤ gitSemistableOpens G 𝒜 :=
  ⟨Proj.basicOpen_pow 𝒜 f m hm,
    basicOpen_le_gitSemistableOpens (pow_mem_posHomogeneousInvariants hf hm)⟩

/-- Chart intersection identity `D_+(f₁ * f₂) = D_+(f₁) ⊓ D_+(f₂)` in `gitSemistableOpens G 𝒜`. -/
theorem basicOpen_mul_eq {f₁ f₂ : A}
    (hf₁ : f₁ ∈ posHomogeneousInvariants G 𝒜) (hf₂ : f₂ ∈ posHomogeneousInvariants G 𝒜) :
    Proj.basicOpen 𝒜 (f₁ * f₂) = Proj.basicOpen 𝒜 f₁ ⊓ Proj.basicOpen 𝒜 f₂ ∧
      Proj.basicOpen 𝒜 (f₁ * f₂) ≤ gitSemistableOpens G 𝒜 :=
  ⟨Proj.basicOpen_mul 𝒜 f₁ f₂,
    basicOpen_le_gitSemistableOpens (mul_mem_posHomogeneousInvariants hf₁ hf₂)⟩

/-- Under a trivial `G`-action, `gitNullconeIdeal G 𝒜` equals the irrelevant ideal `𝒜₊`. -/
theorem gitNullconeIdeal_eq_irrelevant_of_trivial (htriv : ∀ (g : G) (a : A), g • a = a) :
    gitNullconeIdeal G 𝒜 = HomogeneousIdeal.irrelevant 𝒜 :=
  le_antisymm (gitNullconeIdeal_le_irrelevant G 𝒜) <|
    (HomogeneousIdeal.irrelevant_le _).mpr fun d hd a ha ↦
      Ideal.subset_span ⟨d, hd, ha, fun g ↦ htriv g a⟩

/-- Under a trivial `G`-action, the GIT semistable locus is all of `Proj 𝒜`. -/
theorem gitSemistableOpens_eq_top_of_trivial (htriv : ∀ (g : G) (a : A), g • a = a) :
    gitSemistableOpens G 𝒜 = ⊤ := by
  ext x
  simp only [SetLike.mem_coe, mem_gitSemistableOpens_iff, TopologicalSpace.Opens.mem_top, iff_true]
  rw [gitNullconeIdeal_eq_irrelevant_of_trivial htriv, toIdeal_le_toIdeal_iff]
  exact x.not_irrelevant_le

end NullconeAndSemistable

section GradedActionHom
variable {A σ : Type*} [Semiring A] [SetLike σ A]
  {G : Type*} [Monoid G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [IsGradedMulSemiringAction G 𝒜]

/-- Graded ring endomorphism `a ↦ g • a` induced by `g : G`. -/
def gradedActionHom (g : G) : 𝒜 →+*ᵍ 𝒜 :=
  ⟨MulSemiringAction.toRingHom G A g, fun hx ↦ IsGradedMulSemiringAction.smul_mem g _ hx⟩

/-- Evaluation of `gradedActionHom 𝒜 g` on an element `a : A`. -/
@[simp, grind =]
theorem gradedActionHom_apply (g : G) (a : A) : gradedActionHom 𝒜 g a = g • a := (rfl)
end GradedActionHom

section GroupActionOnProjectiveSpectrum

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  {G : Type*} [Group G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [IsGradedMulSemiringAction G 𝒜]

/-- Surjectivity of `g • ·` yields `𝒜₊ ≤ 𝒜₊.map (gradedActionHom 𝒜 g)`. -/
theorem irrelevant_le_map_gradedActionHom (g : G) :
    HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map (gradedActionHom 𝒜 g) :=
  HomogeneousIdeal.irrelevant_le_map_of_surjective _ (MulAction.bijective g).surjective

/-- Zariski homeomorphism of `Proj 𝒜` induced contravariantly by `g⁻¹`. -/
def projectiveSpectrumActionHomeomorph (g : G) : Proj 𝒜 ≃ₜ Proj 𝒜 where
  toFun x := ProjectiveSpectrum.comap (gradedActionHom 𝒜 g⁻¹)
    (irrelevant_le_map_gradedActionHom 𝒜 g⁻¹) x
  invFun x := ProjectiveSpectrum.comap (gradedActionHom 𝒜 g)
    (irrelevant_le_map_gradedActionHom 𝒜 g) x
  left_inv _ := ProjectiveSpectrum.ext <| HomogeneousIdeal.ext <| Ideal.ext fun _ ↦ by
    simp [ProjectiveSpectrum.comap, ProjectiveSpectrum.comapFun]
  right_inv _ := ProjectiveSpectrum.ext <| HomogeneousIdeal.ext <| Ideal.ext fun _ ↦ by
    simp [ProjectiveSpectrum.comap, ProjectiveSpectrum.comapFun]
  continuous_toFun := (ProjectiveSpectrum.comap _ _).continuous
  continuous_invFun := (ProjectiveSpectrum.comap _ _).continuous

/-- Underlying homogeneous ideal of `projectiveSpectrumActionHomeomorph 𝒜 g x`. -/
theorem projectiveSpectrumActionHomeomorph_def (g : G) (x : Proj 𝒜) :
    (projectiveSpectrumActionHomeomorph 𝒜 g x).asHomogeneousIdeal =
      x.asHomogeneousIdeal.comap (gradedActionHom 𝒜 g⁻¹) := (rfl)

/-- Membership in the homogeneous ideal of `projectiveSpectrumActionHomeomorph 𝒜 g x`. -/
@[simp, grind =] theorem mem_projectiveSpectrumActionHomeomorph_iff (g : G) (x : Proj 𝒜) (a : A) :
    a ∈ (projectiveSpectrumActionHomeomorph 𝒜 g x).asHomogeneousIdeal ↔
      g⁻¹ • a ∈ x.asHomogeneousIdeal := Iff.rfl

/-- Membership in the homogeneous ideal of `(projectiveSpectrumActionHomeomorph 𝒜 g).symm x`. -/
@[grind =] theorem mem_projectiveSpectrumActionHomeomorph_symm_iff (g : G) (x : Proj 𝒜)
    (a : A) : a ∈ ((projectiveSpectrumActionHomeomorph 𝒜 g).symm x).asHomogeneousIdeal ↔
      g • a ∈ x.asHomogeneousIdeal := Iff.rfl

/-- The identity element acts as the identity homeomorphism on `Proj 𝒜`. -/
@[simp] theorem projectiveSpectrumActionHomeomorph_one :
    projectiveSpectrumActionHomeomorph (G := G) 𝒜 1 = Homeomorph.refl (Proj 𝒜) :=
  Homeomorph.ext fun _ ↦ ProjectiveSpectrum.ext <| HomogeneousIdeal.ext <| Ideal.ext fun _ ↦ by simp

/-- The inverse homeomorphism of `g` is the action of `g⁻¹`. -/
@[simp] theorem projectiveSpectrumActionHomeomorph_symm (g : G) :
    (projectiveSpectrumActionHomeomorph 𝒜 g).symm = projectiveSpectrumActionHomeomorph 𝒜 g⁻¹ :=
  Homeomorph.ext fun _ ↦ ProjectiveSpectrum.ext <| HomogeneousIdeal.ext <| Ideal.ext fun _ ↦ by
    simp [mem_projectiveSpectrumActionHomeomorph_symm_iff]

/-- Multiplicativity of the group action homeomorphism on `Proj 𝒜`. -/
@[simp] theorem projectiveSpectrumActionHomeomorph_mul (g h : G) :
    projectiveSpectrumActionHomeomorph 𝒜 (g * h) =
      (projectiveSpectrumActionHomeomorph 𝒜 h).trans (projectiveSpectrumActionHomeomorph 𝒜 g) :=
  Homeomorph.ext fun _ ↦ ProjectiveSpectrum.ext <| HomogeneousIdeal.ext <| Ideal.ext fun _ ↦ by
    simp [mul_inv_rev, mul_smul]

/-- `projectiveSpectrumActionHomeomorph` preserves membership in `gitSemistableOpens G 𝒜`. -/
theorem mem_gitSemistableOpens_projectiveSpectrumActionHomeomorph_iff (g : G) (x : Proj 𝒜) :
    projectiveSpectrumActionHomeomorph 𝒜 g x ∈ gitSemistableOpens G 𝒜 ↔
      x ∈ gitSemistableOpens G 𝒜 := by
  simp only [mem_gitSemistableOpens_iff_exists, Proj.mem_basicOpen,
    mem_projectiveSpectrumActionHomeomorph_iff]
  exact exists_congr fun f ↦ and_congr_right fun ⟨_, _, _, hinv⟩ ↦ by rw [hinv g⁻¹]

/-- Preimage invariance of `gitSemistableOpens G 𝒜` under `projectiveSpectrumActionHomeomorph`. -/
@[simp] theorem preimage_projectiveSpectrumActionHomeomorph_gitSemistableOpens (g : G) :
    projectiveSpectrumActionHomeomorph 𝒜 g ⁻¹' (gitSemistableOpens G 𝒜 : Set (Proj 𝒜)) =
      (gitSemistableOpens G 𝒜 : Set (Proj 𝒜)) :=
  Set.ext (mem_gitSemistableOpens_projectiveSpectrumActionHomeomorph_iff 𝒜 g)

/-- Image invariance of `gitSemistableOpens G 𝒜` under `projectiveSpectrumActionHomeomorph`. -/
@[simp] theorem image_projectiveSpectrumActionHomeomorph_gitSemistableOpens (g : G) :
    projectiveSpectrumActionHomeomorph 𝒜 g '' (gitSemistableOpens G 𝒜 : Set (Proj 𝒜)) =
      (gitSemistableOpens G 𝒜 : Set (Proj 𝒜)) := by
  rw [(projectiveSpectrumActionHomeomorph 𝒜 g).image_eq_preimage_symm,
    projectiveSpectrumActionHomeomorph_symm,
    preimage_projectiveSpectrumActionHomeomorph_gitSemistableOpens]

end GroupActionOnProjectiveSpectrum

section GroupActionOnProjScheme

universe u v

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : Type v) [Group G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [IsGradedMulSemiringAction G 𝒜]

/-- Scheme automorphism of `Proj 𝒜` induced by `g : G` via `Proj.mapIso` along `g⁻¹` and `g`. -/
noncomputable def projActionIso (g : G) : Proj 𝒜 ≅ Proj 𝒜 :=
  Proj.mapIso (gradedActionHom 𝒜 g⁻¹) (gradedActionHom 𝒜 g) (fun a ↦ by simp) (fun a ↦ by simp)

/-- Underlying morphism of `projActionIso G 𝒜 g`. -/
theorem projActionIso_hom_def (g : G) :
    (projActionIso G 𝒜 g).hom =
      Proj.map (gradedActionHom 𝒜 g⁻¹) (irrelevant_le_map_gradedActionHom 𝒜 g⁻¹) := by
  rw [projActionIso, Proj.mapIso_hom]

/-- The inverse scheme isomorphism of `projActionIso G 𝒜 g` is `projActionIso G 𝒜 g⁻¹`. -/
@[simp] theorem projActionIso_symm (g : G) :
    (projActionIso G 𝒜 g).symm = projActionIso G 𝒜 g⁻¹ := by ext1; simp [projActionIso]

/-- Every scheme automorphism `projActionIso G 𝒜 g` stabilizes `gitSemistableOpens G 𝒜`. -/
@[simp] theorem projActionIso_hom_preimage_gitSemistableOpens (g : G) :
    (projActionIso G 𝒜 g).hom ⁻¹ᵁ gitSemistableOpens G 𝒜 = gitSemistableOpens G 𝒜 := by
  ext x; simp only [SetLike.mem_coe]
  rw [Scheme.Hom.mem_preimage, mem_gitSemistableOpens_iff_exists, mem_gitSemistableOpens_iff_exists]
  refine exists_congr fun f ↦ and_congr_right fun ⟨_, _, _, hinv⟩ ↦ ?_
  rw [← Scheme.Hom.mem_preimage, projActionIso_hom_def, Proj.map_preimage_basicOpen,
    gradedActionHom_apply, hinv g⁻¹]

end GroupActionOnProjScheme

/-- Two prime ideals `p, q ∈ Spec B` have the same image under
`TauCeti.AffineInvariantQuotient.projection B G` iff `p ∩ B^G = q ∩ B^G`. -/
theorem affineInvariantQuotient_projection_base_eq_iff {B G : Type*} [CommRing B]
    [Monoid G] [MulSemiringAction G B] (p q : PrimeSpectrum B) :
    (TauCeti.AffineInvariantQuotient.projection B G).base p =
      (TauCeti.AffineInvariantQuotient.projection B G).base q ↔
        ∀ b : B, (∀ g : G, g • b = b) → (b ∈ p.asIdeal ↔ b ∈ q.asIdeal) := by
  have heq : ((TauCeti.AffineInvariantQuotient.projection B G).base p =
      (TauCeti.AffineInvariantQuotient.projection B G).base q) ↔
      (PrimeSpectrum.comap (algebraMap (FixedPoints.subring B G) B) p =
        PrimeSpectrum.comap (algebraMap (FixedPoints.subring B G) B) q) := by
    rw [TauCeti.AffineInvariantQuotient.projection_base_apply,
      TauCeti.AffineInvariantQuotient.projection_base_apply]
    exact Iff.rfl
  rw [heq, PrimeSpectrum.ext_iff, Ideal.ext_iff]
  exact ⟨fun h b hb ↦ h ⟨b, hb⟩, fun h ⟨b, hb⟩ ↦ h b hb⟩

/-! ### 2. Hilbert–Mumford Numerical Weight and Weight Polytope Convex-Hull Criterion -/

section HilbertMumfordOrderedRing

variable {R M N : Type*} [CommRing R] [LinearOrder R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Extended **Hilbert–Mumford numerical weight**
$\mu_\bot(S, \lambda) = \sup_{m \in S} (-\langle m, \lambda \rangle) \in R \cup \{\bot\}$,
returning `⊥` on `∅`. -/
def hilbertMumfordWeightBot (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M) (l : N) : WithBot R :=
  S.sup fun m ↦ ((-B m l : R) : WithBot R)

/-- Definitional unfolding of `hilbertMumfordWeightBot`. -/
theorem hilbertMumfordWeightBot_def (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M) (l : N) :
    hilbertMumfordWeightBot B S l = S.sup fun m ↦ ((-B m l : R) : WithBot R) := (rfl)

/-- The extended Hilbert–Mumford weight of the empty support is `⊥`. -/
@[simp] theorem hilbertMumfordWeightBot_empty (B : M →ₗ[R] N →ₗ[R] R) (l : N) :
    hilbertMumfordWeightBot B ∅ l = ⊥ := Finset.sup_empty

/-- The extended Hilbert–Mumford weight of a singleton `{m}` is `-B m l`. -/
@[simp] theorem hilbertMumfordWeightBot_singleton (B : M →ₗ[R] N →ₗ[R] R) (m : M) (l : N) :
    hilbertMumfordWeightBot B {m} l = ((-B m l : R) : WithBot R) := Finset.sup_singleton

/-- Monotonicity of `hilbertMumfordWeightBot` in `S`. -/
theorem hilbertMumfordWeightBot_mono (B : M →ₗ[R] N →ₗ[R] R) {S T : Finset M} (hST : S ⊆ T)
    (l : N) : hilbertMumfordWeightBot B S l ≤ hilbertMumfordWeightBot B T l := Finset.sup_mono hST

/-- Unextended **Hilbert–Mumford numerical weight**
$\mu(S, \lambda) = \max_{m \in S} (-\langle m, \lambda \rangle) \in R$ for nonempty `S`. -/
def hilbertMumfordWeight (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M) (hS : S.Nonempty) (l : N) : R :=
  S.sup' hS fun m ↦ -B m l

/-- Definitional unfolding of `hilbertMumfordWeight`. -/
theorem hilbertMumfordWeight_def (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M) (hS : S.Nonempty)
    (l : N) : hilbertMumfordWeight B S hS l = S.sup' hS fun m ↦ -B m l := (rfl)

/-- Coercion of `hilbertMumfordWeight` into `WithBot R` equals `hilbertMumfordWeightBot`. -/
@[simp, grind =] theorem coe_hilbertMumfordWeight (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M)
    (hS : S.Nonempty) (l : N) :
    ((hilbertMumfordWeight B S hS l : R) : WithBot R) = hilbertMumfordWeightBot B S l := by
  rw [hilbertMumfordWeight_def, hilbertMumfordWeightBot_def]
  obtain ⟨m₀, hm₀, hmax⟩ := S.exists_mem_eq_sup' hS (fun m ↦ -B m l)
  refine le_antisymm (hmax ▸ Finset.le_sup (f := fun m ↦ ((-B m l : R) : WithBot R)) hm₀) ?_
  exact Finset.sup_le fun m hm ↦ WithBot.coe_le_coe.mpr (Finset.le_sup' (fun x ↦ -B x l) hm)

/-- The Hilbert–Mumford weight of a singleton `{m}` is `-B m l`. -/
@[simp] theorem hilbertMumfordWeight_singleton (B : M →ₗ[R] N →ₗ[R] R) (m : M) (l : N) :
    hilbertMumfordWeight B {m} (Finset.singleton_nonempty m) l = -B m l := Finset.sup'_singleton _

/-- The Hilbert–Mumford weight at the zero cocharacter is `0`. -/
@[simp] theorem hilbertMumfordWeight_zero (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M) (hS : S.Nonempty) :
    hilbertMumfordWeight B S hS 0 = 0 := by simp [hilbertMumfordWeight_def]

/-- Monotonicity of `hilbertMumfordWeight` in `S`. -/
theorem hilbertMumfordWeight_mono (B : M →ₗ[R] N →ₗ[R] R) {S T : Finset M}
    (hS : S.Nonempty) (hST : S ⊆ T) (l : N) :
    hilbertMumfordWeight B S hS l ≤ hilbertMumfordWeight B T (hS.mono hST) l :=
  Finset.sup'_mono _ hST hS

/-- **Hilbert–Mumford semistability** of a finite weight support `S`: `S.Nonempty` and
$\mu_\bot(S, \lambda) \ge 0$ for all $\lambda \in N$. -/
def IsHilbertMumfordSemistable (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M) : Prop :=
  S.Nonempty ∧ ∀ l : N, (0 : WithBot R) ≤ hilbertMumfordWeightBot B S l

/-- Definitional unfolding of `IsHilbertMumfordSemistable`. -/
theorem isHilbertMumfordSemistable_def (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M) :
    IsHilbertMumfordSemistable B S =
      (S.Nonempty ∧ ∀ l : N, (0 : WithBot R) ≤ hilbertMumfordWeightBot B S l) := (rfl)

/-- **Hilbert–Mumford stability** of a finite weight support `S`: `S.Nonempty` and
$\mu_\bot(S, \lambda) > 0$ for all $\lambda \in N \setminus \{0\}$. -/
def IsHilbertMumfordStable (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M) : Prop :=
  S.Nonempty ∧ ∀ l : N, l ≠ 0 → (0 : WithBot R) < hilbertMumfordWeightBot B S l

/-- Definitional unfolding of `IsHilbertMumfordStable`. -/
theorem isHilbertMumfordStable_def (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M) :
    IsHilbertMumfordStable B S =
      (S.Nonempty ∧ ∀ l : N, l ≠ 0 → (0 : WithBot R) < hilbertMumfordWeightBot B S l) := (rfl)

/-- The empty weight support is not Hilbert–Mumford semistable. -/
@[simp] theorem not_isHilbertMumfordSemistable_empty (B : M →ₗ[R] N →ₗ[R] R) :
    ¬ IsHilbertMumfordSemistable B ∅ := fun h ↦ Finset.not_nonempty_empty h.1

/-- The empty weight support is not Hilbert–Mumford stable. -/
@[simp] theorem not_isHilbertMumfordStable_empty (B : M →ₗ[R] N →ₗ[R] R) :
    ¬ IsHilbertMumfordStable B ∅ := fun h ↦ Finset.not_nonempty_empty h.1

/-- Monotonicity of `IsHilbertMumfordSemistable` under `S ⊆ T`. -/
theorem IsHilbertMumfordSemistable.mono {B : M →ₗ[R] N →ₗ[R] R} {S T : Finset M}
    (hST : S ⊆ T) (hS : IsHilbertMumfordSemistable B S) : IsHilbertMumfordSemistable B T :=
  ⟨hS.1.mono hST, fun l ↦ (hS.2 l).trans (hilbertMumfordWeightBot_mono B hST l)⟩

/-- Monotonicity of `IsHilbertMumfordStable` under `S ⊆ T`. -/
theorem IsHilbertMumfordStable.mono {B : M →ₗ[R] N →ₗ[R] R} {S T : Finset M}
    (hST : S ⊆ T) (hS : IsHilbertMumfordStable B S) : IsHilbertMumfordStable B T :=
  ⟨hS.1.mono hST, fun l hl ↦ (hS.2 l hl).trans_le (hilbertMumfordWeightBot_mono B hST l)⟩

end HilbertMumfordOrderedRing

section HilbertMumfordStrictOrderedRing

variable {R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Duality $\mu(S, \lambda) = -\min_{m \in S} \langle m, \lambda \rangle$. -/
theorem hilbertMumfordWeight_eq_neg_inf' (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M) (hS : S.Nonempty)
    (l : N) : hilbertMumfordWeight B S hS l = -S.inf' hS fun m ↦ B m l := by
  rw [hilbertMumfordWeight_def]
  refine le_antisymm (Finset.sup'_le _ _ fun m hm ↦ neg_le_neg (Finset.inf'_le _ hm)) ?_
  rw [neg_le, Finset.le_inf'_iff]
  exact fun m hm ↦ neg_le.mp (Finset.le_sup' (fun x ↦ -B x l) hm)

/-- Nonnegative scalar homogeneity $\mu(S, c \cdot \lambda) = c \cdot \mu(S, \lambda)$ (`0 ≤ c`). -/
theorem hilbertMumfordWeight_smul_of_nonneg (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M)
    (hS : S.Nonempty) (l : N) {c : R} (hc : 0 ≤ c) :
    hilbertMumfordWeight B S hS (c • l) = c * hilbertMumfordWeight B S hS l := by
  rw [hilbertMumfordWeight_def, hilbertMumfordWeight_def]
  refine le_antisymm (Finset.sup'_le _ _ fun m hm ↦ ?_) ?_
  · rw [map_smul, smul_eq_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun x ↦ -B x l) hm) hc
  · obtain ⟨m, hm, hmax⟩ := S.exists_mem_eq_sup' hS (fun x ↦ -B x l)
    rw [hmax, show c * -B m l = -B m (c • l) by rw [map_smul, smul_eq_mul, mul_neg]]
    exact Finset.le_sup' (fun x ↦ -B x (c • l)) hm

/-- Nonnegative scalar homogeneity of `hilbertMumfordWeightBot` (`0 ≤ c`). -/
theorem hilbertMumfordWeightBot_smul_of_nonneg (B : M →ₗ[R] N →ₗ[R] R) (S : Finset M)
    (l : N) {c : R} (hc : 0 ≤ c) :
    hilbertMumfordWeightBot B S (c • l) = (hilbertMumfordWeightBot B S l).map (c * ·) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [← coe_hilbertMumfordWeight B S hS (c • l), ← coe_hilbertMumfordWeight B S hS l,
      WithBot.map_coe, hilbertMumfordWeight_smul_of_nonneg B S hS l hc]

/-- Characterization of `IsHilbertMumfordSemistable` via existence of a nonpositive pairing. -/
@[grind =] theorem isHilbertMumfordSemistable_iff {B : M →ₗ[R] N →ₗ[R] R} {S : Finset M} :
    IsHilbertMumfordSemistable B S ↔ S.Nonempty ∧ ∀ l : N, ∃ m ∈ S, B m l ≤ 0 := by
  rw [isHilbertMumfordSemistable_def]
  refine and_congr_right fun hS ↦ forall_congr' fun l ↦ ?_
  rw [← coe_hilbertMumfordWeight B S hS l, ← WithBot.coe_zero, WithBot.coe_le_coe,
    hilbertMumfordWeight_def, Finset.le_sup'_iff]
  exact exists_congr fun m ↦ and_congr_right fun _ ↦ neg_nonneg

/-- Characterization of `IsHilbertMumfordStable` via existence of a negative pairing. -/
@[grind =] theorem isHilbertMumfordStable_iff {B : M →ₗ[R] N →ₗ[R] R} {S : Finset M} :
    IsHilbertMumfordStable B S ↔ S.Nonempty ∧ ∀ l : N, l ≠ 0 → ∃ m ∈ S, B m l < 0 := by
  rw [isHilbertMumfordStable_def]
  refine and_congr_right fun hS ↦ forall_congr' fun l ↦ imp_congr_right fun _ ↦ ?_
  rw [← coe_hilbertMumfordWeight B S hS l, ← WithBot.coe_zero, WithBot.coe_lt_coe,
    hilbertMumfordWeight_def, Finset.lt_sup'_iff]
  exact exists_congr fun m ↦ and_congr_right fun _ ↦ neg_pos

/-- Every Hilbert–Mumford stable finite weight support is Hilbert–Mumford semistable
(unconditionally, including when $N = \{0\}$ since $\langle m, 0 \rangle = 0 \le 0$). -/
theorem IsHilbertMumfordStable.isHilbertMumfordSemistable {B : M →ₗ[R] N →ₗ[R] R} {S : Finset M}
    (h : IsHilbertMumfordStable B S) : IsHilbertMumfordSemistable B S := by
  rw [isHilbertMumfordStable_iff] at h; rw [isHilbertMumfordSemistable_iff]
  refine ⟨h.1, fun l ↦ ?_⟩
  by_cases hl : l = 0
  · obtain ⟨m, hm⟩ := h.1; exact ⟨m, hm, by simp [hl]⟩
  · obtain ⟨m, hm, hml⟩ := h.2 l hl; exact ⟨m, hm, hml.le⟩

end HilbertMumfordStrictOrderedRing

/-- **Weight Polytope Criterion for Hilbert–Mumford Semistability**: in a real normed vector space
$E$, a finite subset $S \subseteq E$ is Hilbert–Mumford semistable under dual evaluation iff
$0 \in \mathrm{conv}_{\mathbb{R}}(S)$. -/
theorem isHilbertMumfordSemistable_iff_zero_mem_convexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Finset E) :
    IsHilbertMumfordSemistable (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) S ↔
      (0 : E) ∈ convexHull ℝ (S : Set E) := by
  rw [isHilbertMumfordSemistable_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra h0
    obtain ⟨f, u, hf0, hfu⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ (S : Set E)) (S.finite_toSet.isClosed_convexHull ℝ) h0
    rw [map_zero] at hf0; obtain ⟨m, hm, hmf⟩ := h f.toLinearMap
    exact (hf0.trans (hfu m (subset_convexHull ℝ (S : Set E) hm))).not_ge hmf
  · refine ⟨by by_contra he; simp [Finset.not_nonempty_iff_eq_empty.mp he] at h0, fun l ↦ ?_⟩
    obtain ⟨w, hw0, hw1, hsum⟩ := Finset.mem_convexHull'.mp h0
    by_contra! hpos
    obtain ⟨m₀, hm₀S, hm₀pos⟩ : ∃ m ∈ S, 0 < w m := by
      by_contra! hall0
      linarith [Finset.sum_eq_zero fun m hm ↦ le_antisymm (hall0 m hm) (hw0 m hm)]
    have hsum_pos : 0 < ∑ m ∈ S, w m * l m :=
      Finset.sum_pos' (fun m hm ↦ mul_nonneg (hw0 m hm) (hpos m hm).le)
        ⟨m₀, hm₀S, mul_pos hm₀pos (hpos m₀ hm₀S)⟩
    linarith [show ∑ m ∈ S, w m * l m = 0 by
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg l hsum]

/-- **Weight Polytope Criterion for Hilbert–Mumford Stability**: in a finite-dimensional real
normed space $E$, a finite subset $S \subseteq E$ is Hilbert–Mumford stable under dual evaluation
iff $0 \in \mathrm{int}(\mathrm{conv}_{\mathbb{R}}(S))$. -/
theorem isHilbertMumfordStable_iff_zero_mem_interior_convexHull {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : Finset E) :
    IsHilbertMumfordStable (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) S ↔
      (0 : E) ∈ interior (convexHull ℝ (S : Set E)) := by
  refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
  · have h0_mem : (0 : E) ∈ convexHull ℝ (S : Set E) :=
      (isHilbertMumfordSemistable_iff_zero_mem_convexHull S).mp h.isHilbertMumfordSemistable
    rcases isHilbertMumfordStable_iff.mp h with ⟨-, hstab⟩
    by_contra h0_int
    let K : Set E := convexHull ℝ (S : Set E)
    by_cases hspan : Submodule.span ℝ (S : Set E) = ⊤
    · have haffS : affineSpan ℝ (S : Set E) = ⊤ := by
        rw [← affineSpan_convexHull]
        refine AffineSubspace.ext_of_direction_eq ?_ ⟨0, subset_affineSpan ℝ K h0_mem, trivial⟩
        rw [direction_affineSpan, AffineSubspace.direction_top,
          vectorSpan_eq_span_vsub_set_right ℝ h0_mem]
        exact top_unique (hspan ▸ Submodule.span_le.mpr fun m hm ↦
          (sub_zero m) ▸ Submodule.subset_span (Set.mem_image_of_mem _ (subset_convexHull ℝ _ hm)))
      obtain ⟨f, hf_ne, hf_le⟩ := geometric_hahn_banach_of_nonempty_interior_point
        (convex_convexHull ℝ (S : Set E)) h0_int
        (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr haffS)
      have hf_lin_ne : (-f.toLinearMap) ≠ 0 := fun hzero ↦
        hf_ne (ContinuousLinearMap.ext fun x ↦ by simpa using LinearMap.congr_fun hzero x)
      obtain ⟨m, hm, hmf⟩ := hstab (-f.toLinearMap) hf_lin_ne
      linarith [show f m ≤ 0 by simpa using hf_le m (subset_convexHull ℝ (S : Set E) hm),
        show 0 < f m by simpa using hmf]
    · obtain ⟨x, -, hx_not⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr hspan)
      have hx_q : (Submodule.span ℝ (S : Set E)).mkQ x ≠ 0 :=
        fun hzero ↦ hx_not ((Submodule.Quotient.mk_eq_zero _).mp hzero)
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℝ hx_q
      let l : Module.Dual ℝ E := φ.comp (Submodule.span ℝ (S : Set E)).mkQ
      have hl_ne : l ≠ 0 := fun hl0 ↦ by
        have hval := LinearMap.congr_fun hl0 x
        simp only [l, LinearMap.comp_apply, LinearMap.zero_apply, hφ, one_ne_zero] at hval
      obtain ⟨m, hm, hml⟩ := hstab l hl_ne
      have hm_mk : (Submodule.span ℝ (S : Set E)).mkQ m = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span hm)
      exact (show l m < 0 from hml).ne (by simp only [l, LinearMap.comp_apply, hm_mk, map_zero])
  · rw [isHilbertMumfordStable_iff]
    have h0_mem : (0 : E) ∈ convexHull ℝ (S : Set E) := interior_subset h0
    refine ⟨by by_contra he; simp [Finset.not_nonempty_iff_eq_empty.mp he] at h0_mem, fun l hl ↦ ?_⟩
    obtain ⟨v, hv⟩ : ∃ v : E, l v ≠ 0 := by by_contra! hall; exact hl (LinearMap.ext hall)
    obtain ⟨u, hu⟩ : ∃ u : E, 0 < l u :=
      (lt_or_gt_of_ne hv).elim (fun hlt ↦ ⟨-v, by simp [hlt]⟩) (fun hgt ↦ ⟨v, hgt⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    let t : ℝ := ε / (2 * (‖u‖ + 1))
    have ht : 0 < t := div_pos hε (by positivity)
    have htu_mem : -(t • u) ∈ convexHull ℝ (S : Set E) := hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg u]
    obtain ⟨w, hw0, -, hsum⟩ := Finset.mem_convexHull'.mp htu_mem
    by_contra! hnonneg
    have hlin := congrArg l hsum
    simp only [map_sum, map_smul, smul_eq_mul, map_neg] at hlin
    have hsum_nn : 0 ≤ ∑ m ∈ S, w m * l m :=
      Finset.sum_nonneg fun m hm ↦ mul_nonneg (hw0 m hm) (hnonneg m hm)
    linarith [hlin, mul_pos ht hu]

/-! ### 3. Torus Semi-Invariant Monomials and Binary Forms on $\mathbb{P}^1$ -/

section TorusAndBinaryForms

/-- Equivalence between existence of a positive-degree torus semi-invariant monomial supported on
`supp` and membership of `χ` in the rational convex hull of `w '' supp`. -/
theorem torusSemiInvariant_monomial_iff_mem_convexHull {n r : ℕ}
    (w : Fin n → (Fin r → ℤ)) (χ : Fin r → ℤ) (supp : Finset (Fin n)) :
    (∃ d : ℕ, 0 < d ∧ ∃ a : Fin n → ℕ, (∀ i, i ∉ supp → a i = 0) ∧
      ∑ i, a i = d ∧ ∑ i, (a i : ℤ) • w i = (d : ℤ) • χ) ↔
    (fun j ↦ (χ j : ℚ)) ∈ convexHull ℚ ((fun i j ↦ (w i j : ℚ)) '' (supp : Set (Fin n))) := by
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro ⟨d, hd, a, ha_supp, ha_sum, ha_wt⟩
    have hd_q : (0 : ℚ) < d := Nat.cast_pos.mpr hd
    have hsum_supp : ∑ i ∈ supp, a i = d :=
      (Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ ha_supp i hi).trans ha_sum
    have hwt_supp : ∑ i ∈ supp, (a i : ℤ) • w i = (d : ℤ) • χ :=
      (Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ by simp [ha_supp i hi]).trans ha_wt
    let q : Fin n → ℚ := fun i ↦ (a i : ℚ) * (d : ℚ)⁻¹
    have hq_nonneg : ∀ i ∈ supp, 0 ≤ q i :=
      fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hd_q.le)
    have hq_sum : ∑ i ∈ supp, q i = 1 := by
      simp only [q, ← Finset.sum_mul]
      rw [show (∑ i ∈ supp, (a i : ℚ)) = d by exact_mod_cast hsum_supp, mul_inv_cancel₀ hd_q.ne']
    have hcm : supp.centerMass q (fun i j ↦ (w i j : ℚ)) = fun j ↦ (χ j : ℚ) := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hq_sum]; ext j
      have hj_q : (∑ i ∈ supp, (a i : ℚ) * (w i j : ℚ)) = (d : ℚ) * (χ j : ℚ) := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
          Int.cast_natCast] using congrArg (fun v : Fin r → ℤ ↦ (v j : ℚ)) hwt_supp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, q]
      rw [show ∑ x ∈ supp, (a x : ℚ) * (d : ℚ)⁻¹ * (w x j : ℚ) =
          (∑ x ∈ supp, (a x : ℚ) * (w x j : ℚ)) * (d : ℚ)⁻¹ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hj_q, mul_right_comm, mul_inv_cancel₀ hd_q.ne', one_mul]
    exact hcm ▸ supp.centerMass_mem_convexHull hq_nonneg (hq_sum ▸ zero_lt_one)
      fun i hi ↦ Set.mem_image_of_mem _ hi
  · let img : Finset (Fin r → ℚ) := supp.image (fun i j ↦ (w i j : ℚ))
    rw [← (Finset.coe_image : (img : Set (Fin r → ℚ)) = _), Finset.mem_convexHull'] at hmem
    obtain ⟨c, hc_nonneg, hc_sum, hc_eq⟩ := hmem
    choose idx hidx_mem hidx_eq using fun v : img ↦ Finset.mem_image.mp v.property
    let u : Fin n → ℚ := fun i ↦ ∑ v : img, if idx v = i then c v.val else 0
    have hu_supp (i : Fin n) (hi : i ∉ supp) : u i = 0 :=
      Finset.sum_eq_zero fun v _ ↦ ite_eq_right (fun h : idx v = i ↦ hi (h ▸ hidx_mem v))
    have hu_nonneg (i : Fin n) : 0 ≤ u i :=
      Finset.sum_nonneg fun v _ ↦ by split_ifs; exacts [hc_nonneg v.val v.property, le_rfl]
    have hu_sum : ∑ i, u i = 1 := by
      simp only [u]; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rwa [Finset.univ_eq_attach, Finset.sum_attach img]
    have hu_wt : ∑ i, u i • (fun j ↦ (w i j : ℚ)) = fun j ↦ (χ j : ℚ) := by
      simp only [u, Finset.sum_smul]; rw [Finset.sum_comm]
      have hstep (v : img) :
          (∑ x : Fin n, (if idx v = x then c v.val else 0) • (fun j ↦ (w x j : ℚ))) =
            c v.val • v.val := by
        simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hidx_eq v]
      simp_rw [hstep, Finset.univ_eq_attach]; rwa [Finset.sum_attach img (fun y ↦ c y • y)]
    obtain ⟨⟨D, hD⟩, hDu⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) u
    choose z hz using hDu; simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at hz
    have hD_pos : (0 : ℚ) < D := by exact_mod_cast hD
    let a : Fin n → ℕ := fun i ↦ (z i).toNat
    have ha_q (i : Fin n) : (a i : ℚ) = (D : ℚ) * u i := by
      have hz_nonneg : (0 : ℚ) ≤ z i := hz i ▸ mul_nonneg hD_pos.le (hu_nonneg i)
      rw [← hz i]; exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast hz_nonneg)
    have ha_supp (i : Fin n) (hi : i ∉ supp) : a i = 0 :=
      Nat.cast_eq_zero.mp (by rw [ha_q i, hu_supp i hi, mul_zero])
    let d : ℕ := D.toNat
    have hd_q : (d : ℚ) = (D : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ D from hD.le)
    have ha_sum : ∑ i, a i = d := by
      exact_mod_cast (show ((∑ i, a i : ℕ) : ℚ) = d by
        rw [Nat.cast_sum, hd_q]; simp_rw [ha_q, ← Finset.mul_sum, hu_sum, mul_one])
    have ha_wt : ∑ i, (a i : ℤ) • w i = (d : ℤ) • χ := by
      ext j; have hj := congr_fun hu_wt j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      exact_mod_cast (show ((∑ i, (a i : ℤ) * w i j : ℤ) : ℚ) = ((d : ℤ) * χ j : ℚ) by
        push_cast; rw [hd_q]
        have hmul := congrArg ((D : ℚ) * ·) hj; rw [Finset.mul_sum] at hmul
        exact (Finset.sum_congr rfl fun i _ ↦ by rw [ha_q i, mul_assoc]).trans hmul)
    exact ⟨d, Nat.cast_pos.mp (hd_q ▸ hD_pos), a, ha_supp, ha_sum, ha_wt⟩

/-- Rational Farkas/Gordan equivalence between rational convex-hull membership of `χ` and the
cocharacter inequality over `l : Fin r → ℤ`. -/
theorem torusSemiInvariant_mem_convexHull_iff_cocharacter {n r : ℕ}
    (w : Fin n → (Fin r → ℤ)) (χ : Fin r → ℤ) (supp : Finset (Fin n)) :
    (fun j ↦ (χ j : ℚ)) ∈ convexHull ℚ ((fun i j ↦ (w i j : ℚ)) '' (supp : Set (Fin n))) ↔
      supp.Nonempty ∧ ∀ l : Fin r → ℤ, ∃ i ∈ supp, ∑ j, (w i j - χ j) * l j ≤ 0 := by
  refine ⟨fun hmem ↦ ?_, fun ⟨_, hco⟩ ↦ ?_⟩
  · refine ⟨by by_contra he; simp [Finset.not_nonempty_iff_eq_empty.mp he] at hmem, fun l ↦ ?_⟩
    obtain ⟨d, hd, a, ha_supp, ha_sum, ha_wt⟩ :=
      (torusSemiInvariant_monomial_iff_mem_convexHull w χ supp).mpr hmem
    by_contra! hpos
    have hsum_supp : ∑ i ∈ supp, a i = d :=
      (Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ ha_supp i hi).trans ha_sum
    obtain ⟨i₀, hi₀, hai₀⟩ : ∃ i ∈ supp, 0 < a i := by
      by_contra! hall0
      have := Finset.sum_eq_zero (s := supp) fun i hi ↦ Nat.eq_zero_of_le_zero (hall0 i hi)
      omega
    have hpos_sum : (0 : ℤ) < ∑ i ∈ supp, (a i : ℤ) * ∑ j, (w i j - χ j) * l j :=
      Finset.sum_pos' (fun i hi ↦ mul_nonneg (Nat.cast_nonneg _) (hpos i hi).le)
        ⟨i₀, hi₀, mul_pos (Nat.cast_pos.mpr hai₀) (hpos i₀ hi₀)⟩
    have hwt_supp : ∑ i ∈ supp, (a i : ℤ) • w i = (d : ℤ) • χ :=
      (Finset.sum_subset (Finset.subset_univ supp) fun i _ hi ↦ by simp [ha_supp i hi]).trans ha_wt
    have hzero_sum : (∑ i ∈ supp, (a i : ℤ) * ∑ j, (w i j - χ j) * l j) = 0 := by
      calc ∑ i ∈ supp, (a i : ℤ) * ∑ j, (w i j - χ j) * l j
          = ∑ j, (∑ i ∈ supp, (a i : ℤ) * w i j - (∑ i ∈ supp, (a i : ℤ)) * χ j) * l j := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
            have hj := congr_fun hwt_supp j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
            have hz : (∑ i ∈ supp, (a i : ℤ)) = d := by exact_mod_cast hsum_supp
            rw [hj, hz, sub_self, zero_mul]
    omega
  · by_contra hnot
    let shift : Fin n → (Fin r → ℚ) := fun i j ↦ (w i j : ℚ) - (χ j : ℚ)
    have htriv (c : supp → ℚ) (hc : 0 ≤ c) (hsum : ∑ i : supp, c i • shift i.val = 0) : c = 0 := by
      by_contra hc_ne
      obtain ⟨i₀, hi₀⟩ : ∃ i : supp, 0 < c i := by
        by_contra! hall; exact hc_ne (funext fun i ↦ le_antisymm (hall i) (hc i))
      have hpos_sum : 0 < ∑ i : supp, c i :=
        Finset.sum_pos' (fun i _ ↦ hc i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
      have hcm : (Finset.univ : Finset supp).centerMass c (fun i j ↦ (w i.val j : ℚ)) =
          fun j ↦ (χ j : ℚ) := by
        ext j; have hj := congr_fun hsum j
        simp only [Finset.centerMass, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, shift,
          mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_eq_zero] at hj
        rw [hj, inv_mul_cancel_left₀ hpos_sum.ne']
      exact hnot (hcm ▸ Finset.univ.centerMass_mem_convexHull (fun i _ ↦ hc i) hpos_sum
        fun i _ ↦ Set.mem_image_of_mem _ i.property)
    obtain ⟨y, hy⟩ :=
      (TauCeti.exists_forall_dual_pos_iff (K := ℚ) (fun i : supp ↦ shift i.val)).mpr htriv
    obtain ⟨⟨E, hE⟩, hEy⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ)
      (fun j : Fin r ↦ y (Pi.single j 1))
    choose l hl using hEy; simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at hl
    have hE_pos : (0 : ℚ) < E := by exact_mod_cast hE
    obtain ⟨i, hi_supp, hi_le⟩ := hco l
    have hval : ((∑ j, (w i j - χ j) * l j : ℤ) : ℚ) = (E : ℚ) * y (shift i) := by
      conv_rhs => rw [pi_eq_sum_univ' (shift i)]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
        Int.cast_sub]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hl j]; dsimp [shift]; ring
    linarith [hval ▸ mul_pos hE_pos (hy ⟨i, hi_supp⟩),
      show ((∑ j, (w i j - χ j) * l j : ℤ) : ℚ) ≤ 0 by exact_mod_cast hi_le]

/-- Pairwise equivalence between existence of a positive-degree semi-invariant monomial supported
on `supp` and the integral cocharacter numerical criterion. -/
theorem torusSemiInvariant_monomial_iff_cocharacter {n r : ℕ}
    (w : Fin n → (Fin r → ℤ)) (χ : Fin r → ℤ) (supp : Finset (Fin n)) :
    (∃ d : ℕ, 0 < d ∧ ∃ a : Fin n → ℕ, (∀ i, i ∉ supp → a i = 0) ∧
      ∑ i, a i = d ∧ ∑ i, (a i : ℤ) • w i = (d : ℤ) • χ) ↔
    (supp.Nonempty ∧ ∀ l : Fin r → ℤ, ∃ i ∈ supp, ∑ j, (w i j - χ j) * l j ≤ 0) :=
  (torusSemiInvariant_monomial_iff_mem_convexHull w χ supp).trans
    (torusSemiInvariant_mem_convexHull_iff_cocharacter w χ supp)

/-- **Torus Semi-Invariant Monomial Criterion (`List.TFAE`)**: equivalence of semi-invariant
monomial existence, rational weight-polytope membership, and the cocharacter inequality. -/
theorem torusSemiInvariant_tfae {n r : ℕ}
    (w : Fin n → (Fin r → ℤ)) (χ : Fin r → ℤ) (supp : Finset (Fin n)) :
    List.TFAE [
      ∃ d : ℕ, 0 < d ∧ ∃ a : Fin n → ℕ, (∀ i, i ∉ supp → a i = 0) ∧
        ∑ i, a i = d ∧ ∑ i, (a i : ℤ) • w i = (d : ℤ) • χ,
      (fun j ↦ (χ j : ℚ)) ∈ convexHull ℚ ((fun i j ↦ (w i j : ℚ)) '' (supp : Set (Fin n))),
      supp.Nonempty ∧ ∀ l : Fin r → ℤ, ∃ i ∈ supp, ∑ j, (w i j - χ j) * l j ≤ 0] := by
  tfae_have 1 ↔ 2 := torusSemiInvariant_monomial_iff_mem_convexHull w χ supp
  tfae_have 2 ↔ 3 := torusSemiInvariant_mem_convexHull_iff_cocharacter w χ supp
  tfae_finish

/-- The $\mathrm{SL}_2$-torus weight $\beta_d(j) = d - 2j \in \mathbb{Z}$ of the $j$-th monomial
$X_0^{d - j} X_1^j$ (`j : Fin (d + 1)`) of a degree-$d$ binary form. -/
def binaryFormWeight (d : ℕ) (j : Fin (d + 1)) : ℤ := (d : ℤ) - 2 * (j : ℤ)

/-- Definitional unfolding of `binaryFormWeight`. -/
theorem binaryFormWeight_def (d : ℕ) (j : Fin (d + 1)) :
    binaryFormWeight d j = (d : ℤ) - 2 * (j : ℤ) := (rfl)

/-- Evaluation formula for `binaryFormWeight d j`. -/
@[simp, grind =]
theorem binaryFormWeight_apply (d : ℕ) (j : Fin (d + 1)) : binaryFormWeight d j = d - 2 * j := (rfl)

/-- **Hilbert–Mumford Semistability for Binary Forms**: `supp.image (binaryFormWeight d)` is
Hilbert–Mumford semistable under multiplication on `ℤ` iff `∃ j_- ∈ supp, 2 * j_- ≤ d` and
`∃ j_+ ∈ supp, d ≤ 2 * j_+`. -/
theorem isHilbertMumfordSemistable_binaryForm_iff {d : ℕ} (supp : Finset (Fin (d + 1))) :
    IsHilbertMumfordSemistable (LinearMap.mul ℤ ℤ) (supp.image (binaryFormWeight d)) ↔
      (∃ j ∈ supp, 2 * (j : ℕ) ≤ d) ∧ (∃ j ∈ supp, d ≤ 2 * (j : ℕ)) := by
  rw [isHilbertMumfordSemistable_iff]
  simp only [Finset.image_nonempty, Finset.mem_image, LinearMap.mul_apply',
    binaryFormWeight_apply, exists_exists_and_eq_and]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨⟨j_neg, hj_neg, hle_neg⟩, ⟨j_pos, hj_pos, hle_pos⟩⟩ ↦ ?_⟩
  · obtain ⟨j_neg, hj_neg, hle_neg⟩ := h (-1); obtain ⟨j_pos, hj_pos, hle_pos⟩ := h 1
    exact ⟨⟨j_neg, hj_neg, by omega⟩, ⟨j_pos, hj_pos, by omega⟩⟩
  · refine ⟨⟨j_neg, hj_neg⟩, fun l ↦ (le_or_gt 0 l).elim
      (fun hl ↦ ⟨j_pos, hj_pos, mul_nonpos_of_nonpos_of_nonneg (by omega) hl⟩)
      (fun hl ↦ ⟨j_neg, hj_neg, mul_nonpos_of_nonneg_of_nonpos (by omega) hl.le⟩)⟩

/-- **Hilbert–Mumford Stability for Binary Forms**: `supp.image (binaryFormWeight d)` is
Hilbert–Mumford stable under multiplication on `ℤ` iff `∃ j_- ∈ supp, 2 * j_- < d` and
`∃ j_+ ∈ supp, d < 2 * j_+`. -/
theorem isHilbertMumfordStable_binaryForm_iff {d : ℕ} (supp : Finset (Fin (d + 1))) :
    IsHilbertMumfordStable (LinearMap.mul ℤ ℤ) (supp.image (binaryFormWeight d)) ↔
      (∃ j ∈ supp, 2 * (j : ℕ) < d) ∧ (∃ j ∈ supp, d < 2 * (j : ℕ)) := by
  rw [isHilbertMumfordStable_iff]
  simp only [Finset.image_nonempty, Finset.mem_image, LinearMap.mul_apply',
    binaryFormWeight_apply, exists_exists_and_eq_and]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨⟨j_neg, hj_neg, hlt_neg⟩, ⟨j_pos, hj_pos, hlt_pos⟩⟩ ↦ ?_⟩
  · obtain ⟨j_neg, hj_neg, hlt_neg⟩ := h (-1) (by decide)
    obtain ⟨j_pos, hj_pos, hlt_pos⟩ := h 1 (by decide)
    exact ⟨⟨j_neg, hj_neg, by omega⟩, ⟨j_pos, hj_pos, by omega⟩⟩
  · refine ⟨⟨j_neg, hj_neg⟩, fun l hl ↦ (lt_or_gt_of_ne hl).elim
      (fun hlt ↦ ⟨j_neg, hj_neg, mul_neg_of_pos_of_neg (by omega) hlt⟩)
      (fun hgt ↦ ⟨j_pos, hj_pos, mul_neg_of_neg_of_pos (by omega) hgt⟩)⟩

end TorusAndBinaryForms

/-! ### 4. Authentic `[Nontrivial]` Witnesses in `EuclideanSpace ℝ (Fin 2)` and on `Proj` -/

section Witnesses

/-- Three-vertex simplex `{(1, 0), (0, 1), (-1, -1)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanSimplexFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let := Classical.decEq (EuclideanSpace ℝ (Fin 2)); { !₂[1, 0], !₂[0, 1], !₂[-1, -1] }

/-- Symmetric segment `{(1, 0), (-1, 0)}` in `EuclideanSpace ℝ (Fin 2)` (strictly semistable). -/
noncomputable def euclideanSegmentFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  let := Classical.decEq (EuclideanSpace ℝ (Fin 2)); { !₂[1, 0], !₂[-1, 0] }

/-- Unstable singleton `{(1, 1)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanUnstableFinset : Finset (EuclideanSpace ℝ (Fin 2)) := { !₂[1, 1] }

/-- Authentic stability witness: `euclideanSimplexFinset` is Hilbert–Mumford stable and `0` lies in
the interior of its convex hull. -/
theorem isHilbertMumfordStable_euclideanSimplexFinset :
    IsHilbertMumfordStable (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ)) euclideanSimplexFinset ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        interior (convexHull ℝ (euclideanSimplexFinset : Set _)) := by
  refine (and_iff_left_of_imp
    (isHilbertMumfordStable_iff_zero_mem_interior_convexHull _).mp).mpr ?_
  classical
  rw [isHilbertMumfordStable_iff]
  refine ⟨⟨!₂[1, 0], by simp [euclideanSimplexFinset]⟩, fun l hl ↦ ?_⟩
  have hsum : l !₂[1, 0] + l !₂[0, 1] + l !₂[-1, -1] = 0 := by
    rw [← map_add, ← map_add,
      show (!₂[(1 : ℝ), 0] + !₂[0, 1] + !₂[-1, -1] : EuclideanSpace ℝ (Fin 2)) = 0 by
        ext i; fin_cases i <;> norm_num, map_zero]
  by_contra! hnonneg
  have h0 : 0 ≤ l !₂[1, 0] := hnonneg !₂[1, 0] (by simp [euclideanSimplexFinset])
  have h1 : 0 ≤ l !₂[0, 1] := hnonneg !₂[0, 1] (by simp [euclideanSimplexFinset])
  have h2 : 0 ≤ l !₂[-1, -1] := hnonneg !₂[-1, -1] (by simp [euclideanSimplexFinset])
  refine hl (LinearMap.ext fun x ↦ ?_)
  have hx : x = x 0 • !₂[(1 : ℝ), 0] + x 1 • !₂[(0 : ℝ), 1] := by ext i; fin_cases i <;> simp
  rw [hx, map_add, map_smul, map_smul, show l !₂[1, 0] = 0 by linarith,
    show l !₂[0, 1] = 0 by linarith]
  simp

/-- Authentic strict semistability witness: `euclideanSegmentFinset` is Hilbert–Mumford semistable,
but not Hilbert–Mumford stable. -/
theorem isHilbertMumfordSemistable_not_stable_euclideanSegmentFinset :
    IsHilbertMumfordSemistable (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ)) euclideanSegmentFinset ∧
      ¬ IsHilbertMumfordStable (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ)) euclideanSegmentFinset := by
  classical
  have hpos : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ euclideanSegmentFinset := by
    simp [euclideanSegmentFinset]
  refine ⟨isHilbertMumfordSemistable_iff.mpr ⟨⟨!₂[1, 0], hpos⟩, fun l ↦ ?_⟩, fun h ↦ ?_⟩
  · rcases le_or_gt (l !₂[1, 0]) 0 with hle | hgt
    · exact ⟨!₂[1, 0], hpos, hle⟩
    · refine ⟨!₂[-1, 0], by simp [euclideanSegmentFinset], ?_⟩
      change l !₂[-1, 0] ≤ 0
      rw [show (!₂[(-1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = -!₂[1, 0] by
        ext i; fin_cases i <;> simp, map_neg]
      linarith
  · rcases isHilbertMumfordStable_iff.mp h with ⟨-, hstab⟩
    let l₂ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.projₗ 1
    have hl₂ : l₂ ≠ 0 := fun h0 ↦ by
      have hval := LinearMap.congr_fun h0 (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)); simp [l₂] at hval
    obtain ⟨m, hm, hml⟩ := hstab l₂ hl₂
    rcases (by simpa [euclideanSegmentFinset] using hm : m = !₂[1, 0] ∨ m = !₂[-1, 0]) with
      rfl | rfl <;> simp [l₂] at hml

/-- Authentic instability witness: `euclideanUnstableFinset` is not Hilbert–Mumford semistable. -/
theorem not_isHilbertMumfordSemistable_euclideanUnstableFinset :
    ¬ IsHilbertMumfordSemistable (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ)) euclideanUnstableFinset := by
  rw [isHilbertMumfordSemistable_iff]; rintro ⟨-, hss⟩
  obtain ⟨m, hm, hml⟩ := hss (EuclideanSpace.projₗ 0)
  obtain rfl : m = !₂[1, 1] := by simpa [euclideanUnstableFinset] using hm
  linarith [show (EuclideanSpace.projₗ (𝕜 := ℝ) 0) !₂[1, 1] = 1 by simp,
    show (EuclideanSpace.projₗ (𝕜 := ℝ) 0) !₂[1, 1] ≤ 0 from hml]

/-- Every linear monoid representation `ρ : Representation R G M` acts on `SymmetricAlgebra R M` by
graded ring endomorphisms (`IsGradedMulSemiringAction`). -/
theorem symmetricAlgebra_isGradedMulSemiringAction {R G M : Type*} [CommSemiring R]
    [Monoid G] [AddCommMonoid M] [Module R M] (ρ : Representation R G M) :
    let := Representation.symmetricAlgebraMulSemiringAction ρ
    IsGradedMulSemiringAction G (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) := by
  let := Representation.symmetricAlgebraMulSemiringAction ρ
  exact ⟨fun g _ _ hx ↦ ρ.symmetricAlgebra_mem_homogeneousSubmodule g hx⟩

/-- Torus representation of `ℚˣ` on `Fin 2 → ℚ` scaling `(v₀, v₁) ↦ (v₀, u v₁)`. -/
def secondCoordRatLinearRep : ℚˣ →* Module.End ℚ (Fin 2 → ℚ) where
  toFun u :=
    { toFun := fun v i ↦ if i = 0 then v 0 else (u : ℚ) * v 1
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  map_one' := by ext v i; fin_cases i <;> simp
  map_mul' _ _ := by ext v i; fin_cases i <;> simp [mul_assoc]

open TauCeti.AlgebraicGeometry in
/-- Authentic positive and negative GIT semistability witnesses on $\mathbb{P}^1_{\mathbb{Q}}$
under `ℚˣ`-scaling `(v₀, v₁) ↦ (v₀, u v₁)`: the affine-chart origin lies in
`gitSemistableOpens ℚˣ 𝒜` via $X_0$, whereas `infinity ℚ = [0 : 1]` lies outside it. -/
theorem exists_mem_and_notMem_gitSemistableOpens_projectiveLine_rat :
    let := Representation.symmetricAlgebraMulSemiringAction secondCoordRatLinearRep
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
    IsGradedMulSemiringAction ℚˣ 𝒜 ∧
      (∃ x : Proj 𝒜, x ∈ gitSemistableOpens ℚˣ 𝒜) ∧
      (∃ y : Proj 𝒜, y ∉ gitSemistableOpens ℚˣ 𝒜) := by
  let := Representation.symmetricAlgebraMulSemiringAction secondCoordRatLinearRep
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
  refine ⟨symmetricAlgebra_isGradedMulSemiringAction secondCoordRatLinearRep, ?_⟩
  have hcoord0_inv : projectiveLine.coord ℚ 0 ∈ posHomogeneousInvariants ℚˣ 𝒜 := by
    refine ⟨1, one_pos, projectiveLine.coord_mem ℚ 0, fun u ↦ ?_⟩
    have h0 : secondCoordRatLinearRep u (Pi.single 0 1) = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [secondCoordRatLinearRep]
    have hdef : projectiveLine.coord ℚ 0 = SymmetricAlgebra.ι ℚ (Fin 2 → ℚ) (Pi.single 0 1) := by
      simpa using (projectiveLine.ι_eq_smul_coord_add_smul_coord ℚ 0 (Pi.single 0 1)).symm
    rw [Representation.symmetricAlgebraMulSemiringAction_smul, hdef,
      Representation.symmetricAlgebra_ι, h0]
  let q₀ : PrimeSpectrum ℚ[X] := ⟨⊥, Ideal.isPrime_bot⟩
  have hx₀_ss : projectiveLine.polynomialChartι ℚ 0 q₀ ∈ gitSemistableOpens ℚˣ 𝒜 :=
    mem_gitSemistableOpens_iff_exists.mpr
      ⟨_, hcoord0_inv, (projectiveLine.opensRange_polynomialChartι ℚ 0) ▸ ⟨q₀, rfl⟩⟩
  let π₁ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 1
  have hker : RingHom.ker
      (SymmetricAlgebra.map ℚ π₁ : SymmetricAlgebra ℚ (Fin 2 → ℚ) →+* SymmetricAlgebra ℚ ℚ) =
      Ideal.span {projectiveLine.coord ℚ 0} := by
    rw [SymmetricAlgebra.ker_map_of_surjective π₁ (fun c ↦ ⟨Pi.single 1 c, by simp [π₁]⟩)]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rintro _ ⟨v, hv : v 1 = 0, rfl⟩
      rw [projectiveLine.ι_eq_smul_coord_add_smul_coord ℚ 0 v,
        show (0 : Fin 2).rev = 1 from rfl, hv, zero_smul, add_zero, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · refine Ideal.subset_span ⟨Pi.single 0 1, by simp [π₁], ?_⟩
      simpa using projectiveLine.ι_eq_smul_coord_add_smul_coord ℚ 0 (Pi.single 0 1)
  have hmap_scale (u : ℚˣ) {d : ℕ} {f : SymmetricAlgebra ℚ (Fin 2 → ℚ)} (hf : f ∈ 𝒜 d) :
      SymmetricAlgebra.map ℚ π₁ (SymmetricAlgebra.map ℚ (secondCoordRatLinearRep u) f) =
        (u : ℚ) ^ d • SymmetricAlgebra.map ℚ π₁ f := by
    induction hf using Submodule.pow_induction_on_left' with
    | algebraMap r => simp
    | add x y _ _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
    | mem_mul m hm _ x _ ih =>
      obtain ⟨v, rfl⟩ := hm
      have hv1 : secondCoordRatLinearRep u v 1 = (u : ℚ) • v 1 := by simp [secondCoordRatLinearRep]
      have hv : SymmetricAlgebra.map ℚ π₁
          (SymmetricAlgebra.map ℚ (secondCoordRatLinearRep u) (SymmetricAlgebra.ι ℚ _ v)) =
            (u : ℚ) • SymmetricAlgebra.map ℚ π₁ (SymmetricAlgebra.ι ℚ _ v) := by
        simp only [SymmetricAlgebra.map_apply_ι, π₁, LinearMap.proj_apply, hv1, LinearMap.map_smul]
      rw [Nat.succ_eq_add_one, map_mul, map_mul, hv, ih, smul_mul_smul_comm, pow_succ', map_mul]
  have hcoord0_inf : projectiveLine.coord ℚ 0 ∈
      (projectiveLine.infinity ℚ).asHomogeneousIdeal := by
    refine Classical.not_not.mp (show projectiveLine.infinity ℚ ∉ Proj.basicOpen 𝒜 _ from ?_)
    rw [← projectiveLine.opensRange_polynomialChartι ℚ 0, ← SetLike.mem_coe,
      Scheme.Hom.coe_opensRange]
    exact projectiveLine.infinity_notMem_range_polynomialChartι ℚ
  refine ⟨⟨_, hx₀_ss⟩, ⟨projectiveLine.infinity ℚ, ?_⟩⟩
  rw [mem_gitSemistableOpens_iff_exists]; rintro ⟨f, ⟨d, hd, hfd, hfinv⟩, hnotmem⟩
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  have hinv2 : SymmetricAlgebra.map ℚ (secondCoordRatLinearRep u2) f = f := by
    simpa only [Representation.symmetricAlgebraMulSemiringAction_smul,
      Representation.symmetricAlgebra_apply] using hfinv u2
  have heq : SymmetricAlgebra.map ℚ π₁ f = (u2 : ℚ) ^ d • SymmetricAlgebra.map ℚ π₁ f := by
    simpa only [hinv2] using hmap_scale u2 hfd
  have hu2_pow : (u2 : ℚ) ^ d ≠ 1 := (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hd.ne').ne'
  have hker_f : f ∈ RingHom.ker
      (SymmetricAlgebra.map ℚ π₁ : SymmetricAlgebra ℚ (Fin 2 → ℚ) →+* SymmetricAlgebra ℚ ℚ) := by
    rw [RingHom.mem_ker, RingHom.coe_coe]; by_contra hne
    have hsub : ((u2 : ℚ) ^ d - 1) • SymmetricAlgebra.map ℚ π₁ f = 0 := by
      rw [sub_smul, one_smul, ← heq, sub_self]
    exact (smul_eq_zero.mp hsub).elim (fun h0 ↦ hu2_pow (sub_eq_zero.mp h0)) hne
  rw [hker] at hker_f; rw [← HomogeneousIdeal.mem_iff] at hcoord0_inf
  exact hnotmem (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hcoord0_inf) hker_f)

end Witnesses

end AlgebraicGeometry
