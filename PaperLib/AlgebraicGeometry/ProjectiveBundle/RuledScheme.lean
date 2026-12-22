module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Hom
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Relative
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Splitting

import PaperLib.AlgebraicGeometry.Picard.Affine
import PaperLib.AlgebraicGeometry.Picard.Ample
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# Picard Splittings along Sections and the Untwisted Product Ruled Scheme $\mathbb{F}_{0, R}$

This module establishes contravariant Picard group splittings along scheme sections, vanishing of
iterated Picard pullbacks along morphisms factoring through schemes with trivial Picard group, and
the geometric and Picard-group structure of the untwisted product ruled scheme
$\mathbb{F}_{0, R} = \mathbb{P}^1_R \times_{\mathrm{Spec}\,R} \mathbb{P}^1_R$.

## Main declarations

* `TauCeti.AlgebraicGeometry.LineBundleClass.leftInverse_pullbackHom_of_comp_eq_id`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.injective_pullbackHom_of_comp_eq_id`: section
  splitting of Picard pullback homomorphisms.
* `TauCeti.AlgebraicGeometry.LineBundleClass.subsingleton_of_subsingleton`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pullback_eq_one_of_comp_eq_comp`: triviality
  of iterated Picard pullbacks factoring through a Picard-trivial scheme $S$ (including
  subsingleton schemes and spectra of local rings, GCD domains, normalized GCD domains, and
  fields).
* `AlgebraicGeometry.projectiveLineOriginSection`,
  `AlgebraicGeometry.disjoint_range_projectiveLineOriginSection_infinitySection`: the origin
  section $q_0 \colon \mathrm{Spec}\,R \to \mathbb{P}^1_R$ (`[1 : 0]`) and its disjointness from
  the infinity section `[0 : 1]`.
* `AlgebraicGeometry.hirzebruchZero`, `AlgebraicGeometry.hirzebruchZeroFst`,
  `AlgebraicGeometry.hirzebruchZeroSnd`, `AlgebraicGeometry.hirzebruchZeroDiag`,
  `AlgebraicGeometry.hirzebruchZeroSection`, `AlgebraicGeometry.hirzebruchZeroFibre`,
  `AlgebraicGeometry.disjoint_range_hirzebruchZeroFibre`: the untwisted product ruled scheme
  $\mathbb{F}_{0, R}$, its projections, diagonal section, horizontal sections $\sigma_q$, and
  vertical ruling fibres $\iota_q$.
* `AlgebraicGeometry.hirzebruchZeroExtPicHom`, `AlgebraicGeometry.hirzebruchZeroPicRetractHom`,
  `AlgebraicGeometry.injective_hirzebruchZeroExtPicHom`,
  `AlgebraicGeometry.instNontrivialLineBundleClassHirzebruchZero`: the external Picard product
  homomorphism $(M, L) \mapsto \pi_1^* M \cdot \pi_2^* L$, its left-inverse retraction over
  Picard-trivial affine bases, and nontriviality of $\mathrm{Pic}(\mathbb{F}_{0, K})$ over fields.
-/

public section

open CategoryTheory Limits

universe u

/-! ### Picard group splittings along sections and trivial-Picard factorizations -/

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

section SectionSplitting

variable {P B F S : Scheme.{u}}

/-- If `σ : B ⟶ P` is a section of `π : P ⟶ B` (`σ ≫ π = 𝟙 B`), then `pullbackHom σ` is a left
inverse to `pullbackHom π`. -/
theorem leftInverse_pullbackHom_of_comp_eq_id {σ : B ⟶ P} {π : P ⟶ B} (hσ : σ ≫ π = 𝟙 B) :
    Function.LeftInverse (pullbackHom σ) (pullbackHom π) := fun L ↦ by
  simpa only [pullbackHom_apply] using pullback_pullback_of_comp_eq_id hσ L

/-- Every morphism `π : P ⟶ B` admitting a section `σ : B ⟶ P` (`σ ≫ π = 𝟙 B`) induces an
injective Picard pullback homomorphism `π^* : Pic(B) →* Pic(P)`. -/
theorem injective_pullbackHom_of_comp_eq_id {σ : B ⟶ P} {π : P ⟶ B} (hσ : σ ≫ π = 𝟙 B) :
    Function.Injective (pullbackHom π) :=
  (leftInverse_pullbackHom_of_comp_eq_id hσ).injective

/-- Any scheme with at most one underlying point has trivial Picard group. -/
instance subsingleton_of_subsingleton (X : Scheme.{u}) [Subsingleton X] :
    Subsingleton (LineBundleClass X) := by
  have : DiscreteTopology X := Subsingleton.discreteTopology
  infer_instance

/-- If `ι ≫ π = p ≫ q` factors through a scheme `S` with trivial Picard group
`Subsingleton (LineBundleClass S)`, then `ι^*(π^* L) = 1` in `Pic(F)` for every `L ∈ Pic(B)`. -/
theorem pullback_pullback_eq_one_of_comp_eq_comp [Subsingleton (LineBundleClass S)]
    {ι : F ⟶ P} {π : P ⟶ B} {p : F ⟶ S} {q : S ⟶ B} (h : ι ≫ π = p ≫ q)
    (L : LineBundleClass B) :
    pullback ι (pullback π L) = 1 := by
  rw [pullback_comp, h, ← pullback_comp, Subsingleton.elim (pullback q L) 1, pullback_one]

/-- Specialization of `pullback_pullback_eq_one_of_comp_eq_comp` when `S` has at most one point. -/
theorem pullback_pullback_eq_one_of_subsingleton [Subsingleton S]
    {ι : F ⟶ P} {π : P ⟶ B} {p : F ⟶ S} {q : S ⟶ B} (h : ι ≫ π = p ≫ q)
    (L : LineBundleClass B) :
    pullback ι (pullback π L) = 1 :=
  pullback_pullback_eq_one_of_comp_eq_comp h L

/-- Specialization of `pullback_pullback_eq_one_of_comp_eq_comp` when `S = Spec R` for a local
ring `R`. -/
theorem pullback_pullback_eq_one_of_isLocalRing {R : Type u} [CommRing R] [IsLocalRing R]
    {ι : F ⟶ P} {π : P ⟶ B} {p : F ⟶ Spec (.of R)} {q : Spec (.of R) ⟶ B}
    (h : ι ≫ π = p ≫ q) (L : LineBundleClass B) :
    pullback ι (pullback π L) = 1 :=
  pullback_pullback_eq_one_of_comp_eq_comp h L

/-- Specialization of `pullback_pullback_eq_one_of_comp_eq_comp` when `S = Spec R` for an integral
domain `R` with greatest common divisors (`IsGCDMonoid R`). -/
theorem pullback_pullback_eq_one_of_isGCDMonoid {R : Type u} [CommRing R] [IsDomain R]
    [IsGCDMonoid R] {ι : F ⟶ P} {π : P ⟶ B} {p : F ⟶ Spec (.of R)} {q : Spec (.of R) ⟶ B}
    (h : ι ≫ π = p ≫ q) (L : LineBundleClass B) :
    pullback ι (pullback π L) = 1 :=
  pullback_pullback_eq_one_of_comp_eq_comp h L

/-- Specialization of `pullback_pullback_eq_one_of_comp_eq_comp` when `S = Spec R` for a
normalized GCD domain `R`. -/
theorem pullback_pullback_eq_one_of_normalizedGCDMonoid {R : Type u} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] {ι : F ⟶ P} {π : P ⟶ B} {p : F ⟶ Spec (.of R)}
    {q : Spec (.of R) ⟶ B} (h : ι ≫ π = p ≫ q) (L : LineBundleClass B) :
    pullback ι (pullback π L) = 1 :=
  pullback_pullback_eq_one_of_comp_eq_comp h L

/-- Specialization of `pullback_pullback_eq_one_of_comp_eq_comp` when `S = Spec K` for a field
`K`. -/
theorem pullback_pullback_eq_one_of_field {K : Type u} [Field K]
    {ι : F ⟶ P} {π : P ⟶ B} {p : F ⟶ Spec (.of K)} {q : Spec (.of K) ⟶ B}
    (h : ι ≫ π = p ≫ q) (L : LineBundleClass B) :
    pullback ι (pullback π L) = 1 :=
  pullback_pullback_eq_one_of_comp_eq_comp h L

end SectionSplitting

end TauCeti.AlgebraicGeometry.LineBundleClass

/-! ### Untwisted product ruled scheme $\mathbb{F}_{0, R}$ -/

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry

section OriginSectionAndProductRuled

variable (R : Type u) [CommRing R]

/-- The origin section $q_0 \colon \mathrm{Spec}\,R \to \mathbb{P}^1_R$ (`[1 : 0]`), given by
evaluation at `0` on the zeroth standard affine-line chart `polynomialChartι R 0`. -/
noncomputable def projectiveLineOriginSection : Spec (.of R) ⟶ projectiveLine R :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) ≫
    projectiveLine.polynomialChartι R 0

/-- Definitional expansion of `projectiveLineOriginSection`. -/
theorem projectiveLineOriginSection_def :
    projectiveLineOriginSection R =
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) ≫
        projectiveLine.polynomialChartι R 0 := by
  rfl

/-- `projectiveLineOriginSection R` is a section of the structure morphism
`projectiveLine R ↘ Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem projectiveLineOriginSection_over :
    projectiveLineOriginSection R ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _ := by
  rw [projectiveLineOriginSection_def, Category.assoc, projectiveLine.polynomialChartι_over,
    ← Spec.map_comp, ← Spec.map_id (.of R)]
  congr 1; ext c; simp

/-- `projectiveLineOriginSection R` is a closed immersion. -/
instance isClosedImmersion_projectiveLineOriginSection :
    IsClosedImmersion (projectiveLineOriginSection R) :=
  (projectiveLineOriginSection R).isClosedImmersion_of_comp_eq_id
    (projectiveLineOriginSection_over R)

/-- Every point in the image of `projectiveLineOriginSection R` lies in the zeroth polynomial
chart `polynomialChartι R 0`. -/
theorem projectiveLineOriginSection_mem_range_polynomialChartι (x : Spec (.of R)) :
    projectiveLineOriginSection R x ∈ Set.range (projectiveLine.polynomialChartι R 0) :=
  ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) x, rfl⟩

/-- Over any commutative ring `R`, the origin section `[1 : 0]` and the infinity section `[0 : 1]`
of `ℙ¹_R` have disjoint set-theoretic images. -/
theorem disjoint_range_projectiveLineOriginSection_infinitySection :
    Disjoint (Set.range (projectiveLineOriginSection R))
      (Set.range (projectiveLine.infinitySection R)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hmem := projectiveLineOriginSection_mem_range_polynomialChartι R x
  rw [← hy] at hmem
  exact projectiveLine.infinitySection_notMem_range_polynomialChartι R y hmem

/-- The untwisted product ruled scheme
$\mathbb{F}_{0, R} := \mathbb{P}^1_R \times_{\mathrm{Spec}\,R} \mathbb{P}^1_R$ over a commutative
ring `R`. -/
@[expose]
noncomputable def hirzebruchZero : Scheme.{u} :=
  pullback (projectiveLine R ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R))

/-- Definitional expansion of `hirzebruchZero`. -/
theorem hirzebruchZero_def :
    hirzebruchZero R =
      pullback (projectiveLine R ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R)) := by
  rfl

/-- The first ruling projection $\pi_1 \colon \mathbb{F}_{0, R} \to \mathbb{P}^1_R$. -/
noncomputable def hirzebruchZeroFst : hirzebruchZero R ⟶ projectiveLine R :=
  pullback.fst (projectiveLine R ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R))

/-- Definitional expansion of `hirzebruchZeroFst`. -/
theorem hirzebruchZeroFst_def :
    hirzebruchZeroFst R =
      pullback.fst (projectiveLine R ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R)) := by
  rfl

/-- The second ruling projection $\pi_2 \colon \mathbb{F}_{0, R} \to \mathbb{P}^1_R$. -/
noncomputable def hirzebruchZeroSnd : hirzebruchZero R ⟶ projectiveLine R :=
  pullback.snd (projectiveLine R ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R))

/-- Definitional expansion of `hirzebruchZeroSnd`. -/
theorem hirzebruchZeroSnd_def :
    hirzebruchZeroSnd R =
      pullback.snd (projectiveLine R ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R)) := by
  rfl

/-- Commutativity of the fibre-product square defining $\mathbb{F}_{0, R}$ over `Spec R`. -/
@[reassoc]
theorem hirzebruchZero_condition :
    hirzebruchZeroFst R ≫ (projectiveLine R ↘ Spec (.of R)) =
      hirzebruchZeroSnd R ≫ (projectiveLine R ↘ Spec (.of R)) :=
  pullback.condition

/-- Cartesian square witnessing $\mathbb{F}_{0, R}$ as the fibre product of $\mathbb{P}^1_R$ with
itself over `Spec R`. -/
theorem isPullback_hirzebruchZero :
    IsPullback (hirzebruchZeroFst R) (hirzebruchZeroSnd R)
      (projectiveLine R ↘ Spec (.of R)) (projectiveLine R ↘ Spec (.of R)) :=
  IsPullback.of_hasPullback _ _

/-- The diagonal section $\Delta = (\mathrm{id}, \mathrm{id}) \colon \mathbb{P}^1_R \to
\mathbb{F}_{0, R}$. -/
noncomputable def hirzebruchZeroDiag : projectiveLine R ⟶ hirzebruchZero R :=
  pullback.lift (𝟙 _) (𝟙 _) rfl

/-- Definitional expansion of `hirzebruchZeroDiag`. -/
theorem hirzebruchZeroDiag_def :
    hirzebruchZeroDiag R = pullback.lift (𝟙 _) (𝟙 _) rfl := by
  rfl

/-- Composing `hirzebruchZeroDiag R` with the first projection gives the identity of `ℙ¹_R`. -/
@[reassoc (attr := simp)]
theorem hirzebruchZeroDiag_fst :
    hirzebruchZeroDiag R ≫ hirzebruchZeroFst R = 𝟙 (projectiveLine R) :=
  pullback.lift_fst _ _ _

/-- Composing `hirzebruchZeroDiag R` with the second projection gives the identity of `ℙ¹_R`. -/
@[reassoc (attr := simp)]
theorem hirzebruchZeroDiag_snd :
    hirzebruchZeroDiag R ≫ hirzebruchZeroSnd R = 𝟙 (projectiveLine R) :=
  pullback.lift_snd _ _ _

/-- Pullback along the diagonal section `hirzebruchZeroDiag R` is a left inverse to Picard pullback
along `hirzebruchZeroFst R`. -/
theorem leftInverse_pullbackHom_hirzebruchZeroDiag_fst :
    Function.LeftInverse (LineBundleClass.pullbackHom (hirzebruchZeroDiag R))
      (LineBundleClass.pullbackHom (hirzebruchZeroFst R)) :=
  LineBundleClass.leftInverse_pullbackHom_of_comp_eq_id (hirzebruchZeroDiag_fst R)

/-- Pullback along the diagonal section `hirzebruchZeroDiag R` is a left inverse to Picard pullback
along `hirzebruchZeroSnd R`. -/
theorem leftInverse_pullbackHom_hirzebruchZeroDiag_snd :
    Function.LeftInverse (LineBundleClass.pullbackHom (hirzebruchZeroDiag R))
      (LineBundleClass.pullbackHom (hirzebruchZeroSnd R)) :=
  LineBundleClass.leftInverse_pullbackHom_of_comp_eq_id (hirzebruchZeroDiag_snd R)

/-- Over any commutative ring `R`, Picard pullback along $\pi_1 \colon \mathbb{F}_{0, R} \to
\mathbb{P}^1_R$ is injective. -/
theorem injective_pullbackHom_hirzebruchZeroFst :
    Function.Injective (LineBundleClass.pullbackHom (hirzebruchZeroFst R)) :=
  LineBundleClass.injective_pullbackHom_of_comp_eq_id (hirzebruchZeroDiag_fst R)

/-- Over any commutative ring `R`, Picard pullback along $\pi_2 \colon \mathbb{F}_{0, R} \to
\mathbb{P}^1_R$ is injective. -/
theorem injective_pullbackHom_hirzebruchZeroSnd :
    Function.Injective (LineBundleClass.pullbackHom (hirzebruchZeroSnd R)) :=
  LineBundleClass.injective_pullbackHom_of_comp_eq_id (hirzebruchZeroDiag_snd R)

variable {R}

/-- The horizontal section $\sigma_q = (\mathrm{id}_{\mathbb{P}^1_R}, q \circ p_{\mathbb{P}^1})
\colon \mathbb{P}^1_R \to \mathbb{F}_{0, R}$ of $\pi_1$ induced by a section
$q \colon \mathrm{Spec}\,R \to \mathbb{P}^1_R$. -/
noncomputable def hirzebruchZeroSection (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _) :
    projectiveLine R ⟶ hirzebruchZero R :=
  pullback.lift (𝟙 _) ((projectiveLine R ↘ Spec (.of R)) ≫ q)
    (by rw [Category.id_comp, Category.assoc, hq, Category.comp_id])

/-- Definitional expansion of `hirzebruchZeroSection`. -/
theorem hirzebruchZeroSection_def (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _) :
    hirzebruchZeroSection q hq =
      pullback.lift (𝟙 _) ((projectiveLine R ↘ Spec (.of R)) ≫ q)
        (by rw [Category.id_comp, Category.assoc, hq, Category.comp_id]) := by
  rfl

/-- `hirzebruchZeroSection q hq` is a section of `hirzebruchZeroFst R`. -/
@[reassoc (attr := simp)]
theorem hirzebruchZeroSection_fst (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _) :
    hirzebruchZeroSection q hq ≫ hirzebruchZeroFst R = 𝟙 (projectiveLine R) :=
  pullback.lift_fst _ _ _

/-- Composing `hirzebruchZeroSection q hq` with `hirzebruchZeroSnd R` factors through `Spec R` via
`(projectiveLine R ↘ Spec (.of R)) ≫ q`. -/
@[reassoc (attr := simp)]
theorem hirzebruchZeroSection_snd (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _) :
    hirzebruchZeroSection q hq ≫ hirzebruchZeroSnd R =
      (projectiveLine R ↘ Spec (.of R)) ≫ q :=
  pullback.lift_snd _ _ _

/-- The vertical ruling fibre $\iota_q = (q \circ p_{\mathbb{P}^1}, \mathrm{id}_{\mathbb{P}^1_R})
\colon \mathbb{P}^1_R \to \mathbb{F}_{0, R}$ of $\pi_2$ induced by a section
$q \colon \mathrm{Spec}\,R \to \mathbb{P}^1_R$. -/
noncomputable def hirzebruchZeroFibre (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _) :
    projectiveLine R ⟶ hirzebruchZero R :=
  pullback.lift ((projectiveLine R ↘ Spec (.of R)) ≫ q) (𝟙 _)
    (by rw [Category.assoc, hq, Category.comp_id, Category.id_comp])

/-- Definitional expansion of `hirzebruchZeroFibre`. -/
theorem hirzebruchZeroFibre_def (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _) :
    hirzebruchZeroFibre q hq =
      pullback.lift ((projectiveLine R ↘ Spec (.of R)) ≫ q) (𝟙 _)
        (by rw [Category.assoc, hq, Category.comp_id, Category.id_comp]) := by
  rfl

/-- Composing `hirzebruchZeroFibre q hq` with `hirzebruchZeroFst R` factors through `Spec R` via
`(projectiveLine R ↘ Spec (.of R)) ≫ q`. -/
@[reassoc (attr := simp)]
theorem hirzebruchZeroFibre_fst (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _) :
    hirzebruchZeroFibre q hq ≫ hirzebruchZeroFst R =
      (projectiveLine R ↘ Spec (.of R)) ≫ q :=
  pullback.lift_fst _ _ _

/-- `hirzebruchZeroFibre q hq` is a section of `hirzebruchZeroSnd R`. -/
@[reassoc (attr := simp)]
theorem hirzebruchZeroFibre_snd (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _) :
    hirzebruchZeroFibre q hq ≫ hirzebruchZeroSnd R = 𝟙 (projectiveLine R) :=
  pullback.lift_snd _ _ _

/-- Whenever two sections $q_1, q_2 \colon \mathrm{Spec}\,R \to \mathbb{P}^1_R$ have disjoint
set-theoretic images, the induced vertical ruling fibres $\iota_{q_1}, \iota_{q_2} \colon
\mathbb{P}^1_R \to \mathbb{F}_{0, R}$ have disjoint set-theoretic images. -/
theorem disjoint_range_hirzebruchZeroFibre {q₁ q₂ : Spec (.of R) ⟶ projectiveLine R}
    (hq₁ : q₁ ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _)
    (hq₂ : q₂ ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _)
    (hdisj : Disjoint (Set.range q₁) (Set.range q₂)) :
    Disjoint (Set.range (hirzebruchZeroFibre q₁ hq₁))
      (Set.range (hirzebruchZeroFibre q₂ hq₂)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨y₁, rfl⟩ ⟨y₂, hy⟩
  have h1 : (hirzebruchZeroFibre q₁ hq₁ ≫ hirzebruchZeroFst R) y₁ =
      (hirzebruchZeroFibre q₂ hq₂ ≫ hirzebruchZeroFst R) y₂ := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hy]
  rw [hirzebruchZeroFibre_fst, hirzebruchZeroFibre_fst, Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply] at h1
  exact Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, h1.symm⟩

/-- Whenever two sections $q_1, q_2 \colon \mathrm{Spec}\,R \to \mathbb{P}^1_R$ have disjoint
set-theoretic images, the induced horizontal sections $\sigma_{q_1}, \sigma_{q_2} \colon
\mathbb{P}^1_R \to \mathbb{F}_{0, R}$ also have disjoint set-theoretic images. -/
theorem disjoint_range_hirzebruchZeroSection {q₁ q₂ : Spec (.of R) ⟶ projectiveLine R}
    (hq₁ : q₁ ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _)
    (hq₂ : q₂ ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _)
    (hdisj : Disjoint (Set.range q₁) (Set.range q₂)) :
    Disjoint (Set.range (hirzebruchZeroSection q₁ hq₁))
      (Set.range (hirzebruchZeroSection q₂ hq₂)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨y₁, rfl⟩ ⟨y₂, hy⟩
  have h2 : (hirzebruchZeroSection q₁ hq₁ ≫ hirzebruchZeroSnd R) y₁ =
      (hirzebruchZeroSection q₂ hq₂ ≫ hirzebruchZeroSnd R) y₂ := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hy]
  rw [hirzebruchZeroSection_snd, hirzebruchZeroSection_snd, Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply] at h2
  exact Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, h2.symm⟩

variable (R)

/-- Concrete disjoint ruling fibres on $\mathbb{F}_{0, R}$: the vertical ruling fibres over the
origin section `[1 : 0]` and the infinity section `[0 : 1]` have disjoint images over every
commutative ring `R`. -/
theorem disjoint_range_hirzebruchZeroFibre_origin_infinity :
    Disjoint
      (Set.range (hirzebruchZeroFibre (projectiveLineOriginSection R)
        (projectiveLineOriginSection_over R)))
      (Set.range (hirzebruchZeroFibre (projectiveLine.infinitySection R)
        (projectiveLine.infinitySection_over R))) :=
  disjoint_range_hirzebruchZeroFibre (projectiveLineOriginSection_over R)
    (projectiveLine.infinitySection_over R)
    (disjoint_range_projectiveLineOriginSection_infinitySection R)

/-- The external Picard product homomorphism
$\mathrm{Pic}(\mathbb{P}^1_R) \times \mathrm{Pic}(\mathbb{P}^1_R) \to
\mathrm{Pic}(\mathbb{F}_{0, R})$ sending $(M, L)$ to $\pi_1^* M \cdot \pi_2^* L$. -/
noncomputable def hirzebruchZeroExtPicHom :
    LineBundleClass (projectiveLine R) × LineBundleClass (projectiveLine R) →*
      LineBundleClass (hirzebruchZero R) where
  toFun p :=
    LineBundleClass.pullback (hirzebruchZeroFst R) p.1 *
      LineBundleClass.pullback (hirzebruchZeroSnd R) p.2
  map_one' := by simp
  map_mul' p₁ p₂ := by
    simp only [Prod.fst_mul, Prod.snd_mul, LineBundleClass.pullback_mul]
    exact mul_mul_mul_comm _ _ _ _

/-- Definitional expansion of `hirzebruchZeroExtPicHom`. -/
theorem hirzebruchZeroExtPicHom_def (p : LineBundleClass (projectiveLine R) ×
    LineBundleClass (projectiveLine R)) :
    hirzebruchZeroExtPicHom R p =
      LineBundleClass.pullback (hirzebruchZeroFst R) p.1 *
        LineBundleClass.pullback (hirzebruchZeroSnd R) p.2 := by
  rfl

/-- Evaluation of `hirzebruchZeroExtPicHom` on a pair `(M, L)`. -/
@[simp, grind =]
theorem hirzebruchZeroExtPicHom_apply (M L : LineBundleClass (projectiveLine R)) :
    hirzebruchZeroExtPicHom R (M, L) =
      LineBundleClass.pullback (hirzebruchZeroFst R) M *
        LineBundleClass.pullback (hirzebruchZeroSnd R) L := by
  rfl

end OriginSectionAndProductRuled

section TrivialBasePicard

variable {R : Type u} [CommRing R] [Subsingleton (LineBundleClass (Spec (.of R)))]

/-- When `Pic(Spec R)` is trivial, restricting $\pi_2^* L$ along any horizontal section $\sigma_q$
gives `1`. -/
theorem pullback_hirzebruchZeroSection_snd (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _)
    (L : LineBundleClass (projectiveLine R)) :
    LineBundleClass.pullback (hirzebruchZeroSection q hq)
      (LineBundleClass.pullback (hirzebruchZeroSnd R) L) = 1 :=
  LineBundleClass.pullback_pullback_eq_one_of_comp_eq_comp (hirzebruchZeroSection_snd q hq) L

/-- When `Pic(Spec R)` is trivial, restricting $\pi_1^* M$ along any vertical ruling fibre
$\iota_q$ gives `1`. -/
theorem pullback_hirzebruchZeroFibre_fst (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _)
    (M : LineBundleClass (projectiveLine R)) :
    LineBundleClass.pullback (hirzebruchZeroFibre q hq)
      (LineBundleClass.pullback (hirzebruchZeroFst R) M) = 1 :=
  LineBundleClass.pullback_pullback_eq_one_of_comp_eq_comp (hirzebruchZeroFibre_fst q hq) M

/-- When `Pic(Spec R)` is trivial, restricting $\pi_1^* M \cdot \pi_2^* L$ along $\sigma_q$
recovers $M$. -/
theorem pullback_hirzebruchZeroSection_mul (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _)
    (M L : LineBundleClass (projectiveLine R)) :
    LineBundleClass.pullback (hirzebruchZeroSection q hq)
      (LineBundleClass.pullback (hirzebruchZeroFst R) M *
        LineBundleClass.pullback (hirzebruchZeroSnd R) L) = M := by
  rw [LineBundleClass.pullback_mul,
    LineBundleClass.pullback_pullback_of_comp_eq_id (hirzebruchZeroSection_fst q hq),
    pullback_hirzebruchZeroSection_snd q hq L, mul_one]

/-- When `Pic(Spec R)` is trivial, restricting $\pi_1^* M \cdot \pi_2^* L$ along $\iota_q$
recovers $L$. -/
theorem pullback_hirzebruchZeroFibre_mul (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _)
    (M L : LineBundleClass (projectiveLine R)) :
    LineBundleClass.pullback (hirzebruchZeroFibre q hq)
      (LineBundleClass.pullback (hirzebruchZeroFst R) M *
        LineBundleClass.pullback (hirzebruchZeroSnd R) L) = L := by
  rw [LineBundleClass.pullback_mul, pullback_hirzebruchZeroFibre_fst q hq M,
    LineBundleClass.pullback_pullback_of_comp_eq_id (hirzebruchZeroFibre_snd q hq), one_mul]

/-- Restriction of `hirzebruchZeroExtPicHom R (M, L)` along a horizontal section $\sigma_q$
recovers $M$ when `Pic(Spec R)` is trivial. -/
theorem pullback_hirzebruchZeroSection_extPicHom (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _)
    (M L : LineBundleClass (projectiveLine R)) :
    LineBundleClass.pullback (hirzebruchZeroSection q hq)
      (hirzebruchZeroExtPicHom R (M, L)) = M :=
  pullback_hirzebruchZeroSection_mul q hq M L

/-- Restriction of `hirzebruchZeroExtPicHom R (M, L)` along a vertical ruling fibre $\iota_q$
recovers $L$ when `Pic(Spec R)` is trivial. -/
theorem pullback_hirzebruchZeroFibre_extPicHom (q : Spec (.of R) ⟶ projectiveLine R)
    (hq : q ≫ (projectiveLine R ↘ Spec (.of R)) = 𝟙 _)
    (M L : LineBundleClass (projectiveLine R)) :
    LineBundleClass.pullback (hirzebruchZeroFibre q hq)
      (hirzebruchZeroExtPicHom R (M, L)) = L :=
  pullback_hirzebruchZeroFibre_mul q hq M L

end TrivialBasePicard

section RetractionAndCorollaries

/-- The canonical Picard retraction homomorphism
$\mathrm{Pic}(\mathbb{F}_{0, R}) \to \mathrm{Pic}(\mathbb{P}^1_R) \times
\mathrm{Pic}(\mathbb{P}^1_R)$ given by restricting along the horizontal section and vertical ruling
fibre attached to the origin section $q_0$ of $\mathbb{P}^1_R$. -/
noncomputable def hirzebruchZeroPicRetractHom (R : Type u) [CommRing R] :
    LineBundleClass (hirzebruchZero R) →*
      LineBundleClass (projectiveLine R) × LineBundleClass (projectiveLine R) :=
  MonoidHom.prod
    (LineBundleClass.pullbackHom
      (hirzebruchZeroSection (projectiveLineOriginSection R) (projectiveLineOriginSection_over R)))
    (LineBundleClass.pullbackHom
      (hirzebruchZeroFibre (projectiveLineOriginSection R) (projectiveLineOriginSection_over R)))

/-- Definitional expansion of `hirzebruchZeroPicRetractHom`. -/
theorem hirzebruchZeroPicRetractHom_def (R : Type u) [CommRing R] :
    hirzebruchZeroPicRetractHom R =
      MonoidHom.prod
        (LineBundleClass.pullbackHom (hirzebruchZeroSection (projectiveLineOriginSection R)
          (projectiveLineOriginSection_over R)))
        (LineBundleClass.pullbackHom (hirzebruchZeroFibre (projectiveLineOriginSection R)
          (projectiveLineOriginSection_over R))) := by
  rfl

/-- Evaluation of `hirzebruchZeroPicRetractHom R` on `N ∈ Pic(𝔽_{0, R})`. -/
@[simp, grind =]
theorem hirzebruchZeroPicRetractHom_apply (R : Type u) [CommRing R]
    (N : LineBundleClass (hirzebruchZero R)) :
    hirzebruchZeroPicRetractHom R N =
      (LineBundleClass.pullback
        (hirzebruchZeroSection (projectiveLineOriginSection R)
          (projectiveLineOriginSection_over R)) N,
       LineBundleClass.pullback
        (hirzebruchZeroFibre (projectiveLineOriginSection R)
          (projectiveLineOriginSection_over R)) N) := by
  simp [hirzebruchZeroPicRetractHom_def]

/-- Whenever `Pic(Spec R)` is trivial, `hirzebruchZeroPicRetractHom R` is a left inverse to the
external product homomorphism `hirzebruchZeroExtPicHom R`. -/
theorem leftInverse_hirzebruchZeroPicRetractHom (R : Type u) [CommRing R]
    [Subsingleton (LineBundleClass (Spec (.of R)))] :
    Function.LeftInverse (hirzebruchZeroPicRetractHom R) (hirzebruchZeroExtPicHom R) := by
  rintro ⟨M, L⟩
  simp only [hirzebruchZeroExtPicHom_apply, hirzebruchZeroPicRetractHom_apply,
    pullback_hirzebruchZeroSection_mul, pullback_hirzebruchZeroFibre_mul]

/-- Whenever `Pic(Spec R)` is trivial, the external Picard product homomorphism
$\mathrm{Pic}(\mathbb{P}^1_R) \times \mathrm{Pic}(\mathbb{P}^1_R) \to
\mathrm{Pic}(\mathbb{F}_{0, R})$ is injective. -/
theorem injective_hirzebruchZeroExtPicHom (R : Type u) [CommRing R]
    [Subsingleton (LineBundleClass (Spec (.of R)))] :
    Function.Injective (hirzebruchZeroExtPicHom R) :=
  (leftInverse_hirzebruchZeroPicRetractHom R).injective

/-- Over any local ring `R`, the external Picard product homomorphism `hirzebruchZeroExtPicHom R`
is injective. -/
theorem injective_hirzebruchZeroExtPicHom_of_isLocalRing (R : Type u) [CommRing R]
    [IsLocalRing R] :
    Function.Injective (hirzebruchZeroExtPicHom R) :=
  injective_hirzebruchZeroExtPicHom R

/-- Over any integral domain `R` with greatest common divisors (`IsGCDMonoid R`), the external
Picard product homomorphism `hirzebruchZeroExtPicHom R` is injective. -/
theorem injective_hirzebruchZeroExtPicHom_of_isGCDMonoid (R : Type u) [CommRing R] [IsDomain R]
    [IsGCDMonoid R] :
    Function.Injective (hirzebruchZeroExtPicHom R) :=
  injective_hirzebruchZeroExtPicHom R

/-- Over any normalized GCD domain `R`, the external Picard product homomorphism
`hirzebruchZeroExtPicHom R` is injective. -/
theorem injective_hirzebruchZeroExtPicHom_of_normalizedGCDMonoid (R : Type u) [CommRing R]
    [IsDomain R] [NormalizedGCDMonoid R] :
    Function.Injective (hirzebruchZeroExtPicHom R) :=
  injective_hirzebruchZeroExtPicHom R

/-- Over any field `K`, the external Picard product homomorphism `hirzebruchZeroExtPicHom K` is
injective. -/
theorem injective_hirzebruchZeroExtPicHom_of_field (K : Type u) [Field K] :
    Function.Injective (hirzebruchZeroExtPicHom K) :=
  injective_hirzebruchZeroExtPicHom K

/-- Over any field `K`, the Picard group $\mathrm{Pic}(\mathbb{F}_{0, K})$ of the untwisted product
ruled surface $\mathbb{F}_{0, K} = \mathbb{P}^1_K \times_{\mathrm{Spec}\,K} \mathbb{P}^1_K$ is
nontrivial. -/
instance instNontrivialLineBundleClassHirzebruchZero (K : Type u) [Field K] :
    Nontrivial (LineBundleClass (hirzebruchZero K)) :=
  (injective_pullbackHom_hirzebruchZeroFst K).nontrivial

end RetractionAndCorollaries

end AlgebraicGeometry
