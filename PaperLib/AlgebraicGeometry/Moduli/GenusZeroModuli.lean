module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.AlgebraicTopology.ConfigurationSpace.MoebiusStructure
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Basic
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Scalar

/-!
# Genus-Zero Pointed Moduli Spaces, Cross-Ratio Charts, and Affine Zariski Openness

This module develops the genus-zero pointed moduli space
$M_{0, I}(K) = \mathrm{Conf}_I(\mathbb{P}^1(K)) / \mathrm{PGL}_2(K)$ on canonical upstream
carriers (`PaperLib.Topology.OrbitConfigurationSpace PGL(2, K) (_root_.OnePoint K) I` and
TauCeti's `OnePoint.crossRatio`), together with contravariant forgetful and reindexing maps,
base-field functoriality, punctured affine configuration charts via $(0, 1, \infty)$-normalization,
three-overlap factorization, $4$-point cross-ratio charts with uniform integer-polynomial
rational representations, and affine Zariski openness in `AlgebraicGeometry.affineZariskiTopology`.

## Main definitions

- `PaperLib.OnePoint.mapRingHom`: base-change map `_root_.OnePoint K → _root_.OnePoint L` along a
  ring homomorphism.
- `PaperLib.AlgebraicGeometry.GenusZeroModuli`, `toOrbitEquiv`, `mk`, `lift`, `forget`, `reindex`,
  `forgetFinset`, `forgetProd`, `mapField`: the moduli space $M_{0, I}(K)$, contravariant
  forgetful/reindexing maps, product forgetful maps, and base-field change.
- `PaperLib.AlgebraicGeometry.PuncturedConfigSpace`, `restrict`, `reindex`, `mapField`, `discPoly`:
  the punctured affine configuration space of injective tuples in $K \setminus \{0, 1\}$ and its
  integral discriminant polynomial.
- `PaperLib.AlgebraicGeometry.GenusZeroModuli.gaugeConfig`, `gaugeChartEquiv`, `fourPointConfig`,
  `fourPointEquiv`, `det2`, `gaugeHomCoord`, `crossRatioNumPoly`, `crossRatioDenPoly`:
  $(0, 1, \infty)$-gauge and $4$-point cross-ratio charts and integer cross-ratio polynomials.
- `PaperLib.AlgebraicGeometry.GenusZeroModuli.instUniqueFinThree`: uniqueness of
  `GenusZeroModuli K (Fin 3)`.

## Main results

- `PaperLib.OnePoint.mapRingHom_injective`, `PaperLib.OnePoint.mapRingHom_pgl_smul`,
  `PaperLib.OnePoint.mapRingHom_crossRatio`: injectivity, `PGL(2, ·)`-equivariance, and
  cross-ratio preservation along field homomorphisms.
- `PaperLib.AlgebraicGeometry.GenusZeroModuli.mk_eq_mk_iff`, `forget_id`, `forget_comp`,
  `reindex_refl`, `reindex_trans`, `reindex_symm`, `mapField_id`, `mapField_comp`,
  `mapField_injective`, `forget_mapField`, `reindex_mapField`, `forgetFinset_mapField`,
  `forgetProd_mapField`: contravariant functoriality and injective base-field change.
- `PaperLib.AlgebraicGeometry.PuncturedConfigSpace.aeval_discPoly_ne_zero_iff`,
  `map_discPoly_ne_zero`, `discPoly_ne_zero`, `range_val_eq_basicOpen_discPoly`: discriminant
  characterization of punctured configurations.
- `PaperLib.AlgebraicGeometry.GenusZeroModuli.gaugeChartEquiv_forget`,
  `forgetFinset_pair_gaugeChart`, `forgetFinset_pair_injective`,
  `mem_range_forgetFinset_pair_iff`: gauge-chart compatibility and three-overlap factorization for
  $A \cup B = \mathrm{univ}$ with $A \cap B = \{i_0, i_1, i_2\}$.
- `PaperLib.AlgebraicGeometry.GenusZeroModuli.det2_plucker`,
  `aeval_crossRatioNumPoly_div_denPoly_eq_crossRatio`,
  `fourPointEquiv_forgetFinset_gaugeChartEquiv_symm`: Plücker identity and uniform
  integer-polynomial rational representation of cross ratios.
- `PaperLib.AlgebraicGeometry.isOpen_affineZariski_range_puncturedConfigSpace`,
  `PaperLib.AlgebraicGeometry.nonempty_puncturedConfigSpace_of_infinite`,
  `PaperLib.AlgebraicGeometry.GenusZeroModuli.nontrivial_finFour`: Zariski openness, nonemptiness
  over infinite fields, and nontriviality of $4$-point moduli.

## References

- Finn F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  $M_{g,n}$*, Mathematica Scandinavica (1983), doi:10.7146/math.scand.a-12001.
- Sean Keel, *Intersection theory of moduli space of stable $n$-pointed curves of genus zero*,
  Transactions of the American Mathematical Society (1992),
  doi:10.1090/s0002-9947-1992-1034665-0.
- Mikhail M. Kapranov, *Chow quotients of Grassmannians. I*, I. M. Gelfand Seminar, American
  Mathematical Society (1993), doi:10.1090/advsov/016.2/02.
* Rob Silversmith, *Cross-ratio degrees and triangulations*, arXiv:2310.07377 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped MatrixGroups
universe u v w

namespace PaperLib

/-! ### 1. Base-field functoriality of `OnePoint` -/

namespace OnePoint
open _root_.OnePoint

section Semiring
variable {K : Type u} {L : Type v} {M : Type w} [Semiring K] [Semiring L] [Semiring M]

/-- Extension of a ring homomorphism `φ : K →+* L` to `_root_.OnePoint K → _root_.OnePoint L`
fixing `∞` and applying `φ` on affine points. -/
@[expose] def mapRingHom (φ : K →+* L) : _root_.OnePoint K → _root_.OnePoint L :=
  _root_.OnePoint.map φ

lemma mapRingHom_def (φ : K →+* L) : mapRingHom φ = _root_.OnePoint.map φ := rfl

@[simp, grind =] lemma mapRingHom_infty (φ : K →+* L) : mapRingHom φ ∞ = ∞ := rfl

@[simp, grind =] lemma mapRingHom_coe (φ : K →+* L) (a : K) :
    mapRingHom φ (a : _root_.OnePoint K) = (φ a : _root_.OnePoint L) := rfl

@[simp, grind =] theorem mapRingHom_id : mapRingHom (RingHom.id K) = id := _root_.OnePoint.map_id

theorem mapRingHom_comp (ψ : L →+* M) (φ : K →+* L) :
    mapRingHom (ψ.comp φ) = mapRingHom ψ ∘ mapRingHom φ := _root_.OnePoint.map_comp ψ φ
end Semiring

section Field
variable {K : Type u} {L : Type v} [Field K] [Field L]

/-- Every field homomorphism induces an injective map `_root_.OnePoint K → _root_.OnePoint L`. -/
theorem mapRingHom_injective (φ : K →+* L) : Function.Injective (mapRingHom φ) := by
  intro x y h
  cases x with
  | infty => cases y with
    | infty => rfl
    | coe b => exact absurd h (infty_ne_coe (φ b))
  | coe a => cases y with
    | infty => exact absurd h (coe_ne_infty (φ a))
    | coe b =>
      simp only [mapRingHom_coe, coe_eq_coe] at h
      exact congrArg ((↑) : K → _root_.OnePoint K) (φ.injective h)

/-- Equivariance of `PaperLib.OnePoint.mapRingHom φ` with respect to
`Matrix.ProjGenLinGroup.map φ`. -/
theorem mapRingHom_pgl_smul [DecidableEq K] [DecidableEq L] (φ : K →+* L)
    (g : PGL(2, K)) (x : _root_.OnePoint K) :
    mapRingHom φ (g • x) = Matrix.ProjGenLinGroup.map φ g • mapRingHom φ x := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [Matrix.ProjGenLinGroup.map_mk, pglMk_smul, pglMk_smul, mapRingHom_def]
  exact _root_.OnePoint.map_smul φ g x

/-- Every field homomorphism commutes with `OnePoint.crossRatio`. -/
theorem mapRingHom_crossRatio [DecidableEq K] [DecidableEq L] (φ : K →+* L)
    (a b c d : _root_.OnePoint K) :
    mapRingHom φ (crossRatio a b c d) =
      crossRatio (mapRingHom φ a) (mapRingHom φ b) (mapRingHom φ c) (mapRingHom φ d) := by
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨g, ha, hb, hc⟩ := exists_pgl_smul_eq_zero_one_infty h.1 h.2.1 h.2.2
    rw [crossRatio_eq_smul d ha hb hc, mapRingHom_pgl_smul]
    symm
    refine crossRatio_eq_smul (g := Matrix.ProjGenLinGroup.map φ g) (mapRingHom φ d) ?_ ?_ ?_
    · rw [← mapRingHom_pgl_smul, ha, mapRingHom_coe, map_zero]
    · rw [← mapRingHom_pgl_smul, hb, mapRingHom_coe, map_one]
    · rw [← mapRingHom_pgl_smul, hc, mapRingHom_infty]
  · have h' : ¬(mapRingHom φ a ≠ mapRingHom φ b ∧ mapRingHom φ a ≠ mapRingHom φ c ∧
        mapRingHom φ b ≠ mapRingHom φ c) := fun hne ↦
      h ⟨fun hab ↦ hne.1 (congrArg _ hab), fun hac ↦ hne.2.1 (congrArg _ hac),
        fun hbc ↦ hne.2.2 (congrArg _ hbc)⟩
    rw [crossRatio_of_not_pairwise_ne d h, crossRatio_of_not_pairwise_ne _ h', mapRingHom_infty]
end Field
end OnePoint

/-! ### 2. Genus-zero pointed moduli space `GenusZeroModuli` -/

namespace AlgebraicGeometry
open _root_.AlgebraicGeometry _root_.Topology
open PaperLib.Topology (OrbitConfigurationSpace OrderedConfigurationSpace)
open PaperLib.Topology.OrderedConfigurationSpace (diagSMul diagSMul_apply)

/-- The moduli space $M_{0, I}(K) = \mathrm{Conf}_I(\mathbb{P}^1(K)) / \mathrm{PGL}_2(K)$ of
`I`-marked pairwise distinct points on `_root_.OnePoint K` modulo Möbius transformations. -/
@[expose] def GenusZeroModuli (K : Type u) (I : Type v) [Field K] [DecidableEq K] :
    Type (max u v) :=
  OrbitConfigurationSpace PGL(2, K) (_root_.OnePoint K) I

namespace GenusZeroModuli

section Core
variable {K : Type u} [Field K] [DecidableEq K] {I : Type v} {J : Type w}

/-- Canonical definitional equivalence identifying `GenusZeroModuli K I` with
`PaperLib.Topology.OrbitConfigurationSpace PGL(2, K) (_root_.OnePoint K) I`. -/
@[expose] def toOrbitEquiv :
    GenusZeroModuli K I ≃ OrbitConfigurationSpace PGL(2, K) (_root_.OnePoint K) I :=
  Equiv.refl _

lemma toOrbitEquiv_def : toOrbitEquiv (K := K) (I := I) = Equiv.refl _ := rfl

/-- Canonical quotient projection from ordered configurations on `_root_.OnePoint K` to
`GenusZeroModuli K I`. -/
@[expose] def mk (p : OrderedConfigurationSpace (_root_.OnePoint K) I) : GenusZeroModuli K I :=
  OrbitConfigurationSpace.mk p

lemma mk_def (p : OrderedConfigurationSpace (_root_.OnePoint K) I) :
    mk p = OrbitConfigurationSpace.mk p := rfl

@[simp, grind =] lemma toOrbitEquiv_mk (p : OrderedConfigurationSpace (_root_.OnePoint K) I) :
    toOrbitEquiv (mk p) = OrbitConfigurationSpace.mk p := rfl

/-- Two ordered configurations on `_root_.OnePoint K` define the same point of `GenusZeroModuli K I`
if and only if they lie in the same diagonal `PGL(2, K)`-orbit. -/
theorem mk_eq_mk_iff {p q : OrderedConfigurationSpace (_root_.OnePoint K) I} :
    mk p = mk q ↔ ∃ g : PGL(2, K), diagSMul g q = p := OrbitConfigurationSpace.mk_eq_mk_iff

@[simp, grind =] theorem mk_diagSMul (g : PGL(2, K))
    (p : OrderedConfigurationSpace (_root_.OnePoint K) I) : mk (diagSMul g p) = mk p :=
  OrbitConfigurationSpace.mk_diagSMul g p

theorem mk_surjective : Function.Surjective (mk (K := K) (I := I)) :=
  OrbitConfigurationSpace.mk_surjective

/-- Quotient induction principle for `GenusZeroModuli K I`. -/
protected theorem inductionOn {motive : GenusZeroModuli K I → Prop}
    (c : GenusZeroModuli K I)
    (h : ∀ p : OrderedConfigurationSpace (_root_.OnePoint K) I, motive (mk p)) : motive c :=
  OrbitConfigurationSpace.inductionOn c h

/-- Universal descent of a `PGL(2, K)`-invariant function out of
`OrderedConfigurationSpace (_root_.OnePoint K) I`. -/
@[expose] protected def lift {α : Sort*}
    (f : OrderedConfigurationSpace (_root_.OnePoint K) I → α)
    (h : ∀ (g : PGL(2, K)) (p : OrderedConfigurationSpace (_root_.OnePoint K) I),
      f (diagSMul g p) = f p) : GenusZeroModuli K I → α :=
  OrbitConfigurationSpace.lift f h

@[simp, grind =] protected theorem lift_mk {α : Sort*}
    (f : OrderedConfigurationSpace (_root_.OnePoint K) I → α)
    (h : ∀ (g : PGL(2, K)) (p : OrderedConfigurationSpace (_root_.OnePoint K) I),
      f (diagSMul g p) = f p)
    (p : OrderedConfigurationSpace (_root_.OnePoint K) I) :
    GenusZeroModuli.lift f h (mk p) = f p := OrbitConfigurationSpace.lift_mk f h p

/-- Contravariant forgetful map `GenusZeroModuli K I → GenusZeroModuli K J` induced by an
injection `f : J → I`. -/
@[expose] def forget (f : J → I) (hf : Function.Injective f) :
    GenusZeroModuli K I → GenusZeroModuli K J :=
  GenusZeroModuli.lift (fun p ↦ mk ⟨p ∘ f, p.injective.comp hf⟩) fun g p ↦ by
    have hcomm : (⟨(diagSMul g p) ∘ f, (diagSMul g p).injective.comp hf⟩ :
        OrderedConfigurationSpace (_root_.OnePoint K) J) =
        diagSMul g (⟨p ∘ f, p.injective.comp hf⟩ :
          OrderedConfigurationSpace (_root_.OnePoint K) J) := by
      ext j; rfl
    rw [hcomm, mk_diagSMul]

@[simp, grind =] theorem forget_mk (f : J → I) (hf : Function.Injective f)
    (p : OrderedConfigurationSpace (_root_.OnePoint K) I) :
    forget f hf (mk p) = mk ⟨p ∘ f, p.injective.comp hf⟩ := rfl

@[simp, grind =] theorem forget_id (c : GenusZeroModuli K I) :
    forget id Function.injective_id c = c := by
  induction c using GenusZeroModuli.inductionOn with | h p => rw [forget_mk]; congr 1

theorem forget_comp {I₁ I₂ I₃ : Type*} (f : I₁ → I₂) (hf : Function.Injective f)
    (g : I₂ → I₃) (hg : Function.Injective g) (c : GenusZeroModuli K I₃) :
    forget (g ∘ f) (hg.comp hf) c = forget f hf (forget g hg c) := by
  induction c using GenusZeroModuli.inductionOn with | h p => rfl

/-- Contravariant reindexing bijection `GenusZeroModuli K I ≃ GenusZeroModuli K J` induced by a
bijection `e : J ≃ I`. -/
@[expose] def reindex (e : J ≃ I) : GenusZeroModuli K I ≃ GenusZeroModuli K J where
  toFun := forget e e.injective
  invFun := forget e.symm e.symm.injective
  left_inv c := by
    induction c using GenusZeroModuli.inductionOn with | h p =>
    rw [forget_mk, forget_mk]; congr 1; ext i; simp
  right_inv c := by
    induction c using GenusZeroModuli.inductionOn with | h p =>
    rw [forget_mk, forget_mk]; congr 1; ext j; simp

lemma reindex_def (e : J ≃ I) (c : GenusZeroModuli K I) :
    reindex e c = forget e e.injective c := rfl

@[simp, grind =] theorem reindex_mk (e : J ≃ I)
    (p : OrderedConfigurationSpace (_root_.OnePoint K) I) :
    reindex e (mk p) = mk (p.reindex e) := by
  rw [reindex_def, forget_mk]; congr 1; ext j; simp

@[simp, grind =] theorem reindex_refl :
    reindex (K := K) (Equiv.refl I) = Equiv.refl _ := by ext c; exact forget_id c

theorem reindex_trans {I₁ I₂ I₃ : Type*} (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃) :
    reindex (K := K) (e₁.trans e₂) = (reindex e₂).trans (reindex e₁) := by
  ext c; exact forget_comp e₁ e₁.injective e₂ e₂.injective c

@[simp, grind =] theorem reindex_symm (e : J ≃ I) :
    (reindex (K := K) e).symm = reindex e.symm := rfl

/-- Subset forgetful map `GenusZeroModuli K I → GenusZeroModuli K S` for `S : Finset I`. -/
@[expose] def forgetFinset (S : Finset I) : GenusZeroModuli K I → GenusZeroModuli K S :=
  forget Subtype.val Subtype.val_injective

lemma forgetFinset_def (S : Finset I) :
    forgetFinset (K := K) S = forget Subtype.val Subtype.val_injective := rfl

@[simp, grind =] theorem forgetFinset_mk (S : Finset I)
    (p : OrderedConfigurationSpace (_root_.OnePoint K) I) :
    forgetFinset S (mk p) = mk ⟨fun s : S ↦ p s.val, p.injective.comp Subtype.val_injective⟩ := rfl

/-- Product forgetful map `GenusZeroModuli K I → ∀ j, GenusZeroModuli K (S j)` for a family of
finite subsets `S : ι → Finset I`. -/
@[expose] def forgetProd {ι : Type*} (S : ι → Finset I) :
    GenusZeroModuli K I → ∀ j, GenusZeroModuli K (S j) :=
  fun c j ↦ forgetFinset (S j) c

lemma forgetProd_def {ι : Type*} (S : ι → Finset I) (c : GenusZeroModuli K I) :
    forgetProd S c = fun j ↦ forgetFinset (S j) c := rfl

@[simp, grind =] lemma forgetProd_apply {ι : Type*} (S : ι → Finset I)
    (c : GenusZeroModuli K I) (j : ι) : forgetProd S c j = forgetFinset (S j) c := rfl
end Core

private lemma exists_ne_pair {F : Type*} [Field F] (x y : _root_.OnePoint F) :
    ∃ z : _root_.OnePoint F, z ≠ x ∧ z ≠ y := by
  by_cases h0 : ((0 : F) : _root_.OnePoint F) ≠ x ∧ ((0 : F) : _root_.OnePoint F) ≠ y
  · exact ⟨((0 : F) : _root_.OnePoint F), h0⟩
  · by_cases h1 : ((1 : F) : _root_.OnePoint F) ≠ x ∧ ((1 : F) : _root_.OnePoint F) ≠ y
    · exact ⟨((1 : F) : _root_.OnePoint F), h1⟩
    · refine ⟨_root_.OnePoint.infty, ?_, ?_⟩
      · rintro rfl; push Not at h0 h1
        exact one_ne_zero (_root_.OnePoint.coe_injective
          ((h1 (_root_.OnePoint.coe_ne_infty (1 : F))).trans
            (h0 (_root_.OnePoint.coe_ne_infty (0 : F))).symm))
      · rintro rfl; push Not at h0 h1
        have hx0 : ((0 : F) : _root_.OnePoint F) = x := by
          by_contra hx0; exact _root_.OnePoint.coe_ne_infty (0 : F) (h0 hx0)
        have hx1 : ((1 : F) : _root_.OnePoint F) = x := by
          by_contra hx1; exact _root_.OnePoint.coe_ne_infty (1 : F) (h1 hx1)
        exact one_ne_zero (_root_.OnePoint.coe_injective (hx1.trans hx0.symm))

section BaseField
variable {K L M : Type*} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  [Field M] [DecidableEq M] {I J : Type*}

/-- Base-field functoriality map `GenusZeroModuli K I → GenusZeroModuli L I` induced by a field
homomorphism `φ : K →+* L`. -/
@[expose] def mapField (φ : K →+* L) : GenusZeroModuli K I → GenusZeroModuli L I :=
  GenusZeroModuli.lift
    (fun p ↦ mk ⟨PaperLib.OnePoint.mapRingHom φ ∘ p,
      (PaperLib.OnePoint.mapRingHom_injective φ).comp p.injective⟩)
    fun g p ↦ by
      have hcomm : (⟨PaperLib.OnePoint.mapRingHom φ ∘ (diagSMul g p),
          (PaperLib.OnePoint.mapRingHom_injective φ).comp (diagSMul g p).injective⟩ :
          OrderedConfigurationSpace (_root_.OnePoint L) I) =
          diagSMul (Matrix.ProjGenLinGroup.map φ g)
            (⟨PaperLib.OnePoint.mapRingHom φ ∘ p,
              (PaperLib.OnePoint.mapRingHom_injective φ).comp p.injective⟩ :
              OrderedConfigurationSpace (_root_.OnePoint L) I) := by
        ext i; exact PaperLib.OnePoint.mapRingHom_pgl_smul φ g (p i)
      rw [hcomm, mk_diagSMul]

@[simp, grind =] theorem mapField_mk (φ : K →+* L)
    (p : OrderedConfigurationSpace (_root_.OnePoint K) I) :
    mapField φ (mk p) =
      mk ⟨PaperLib.OnePoint.mapRingHom φ ∘ p,
        (PaperLib.OnePoint.mapRingHom_injective φ).comp p.injective⟩ := rfl

@[simp, grind =] theorem mapField_id (c : GenusZeroModuli K I) :
    mapField (RingHom.id K) c = c := by
  induction c using GenusZeroModuli.inductionOn with | h p =>
  rw [mapField_mk]; congr 1; ext i; simp [PaperLib.OnePoint.mapRingHom_id]

theorem mapField_comp (ψ : L →+* M) (φ : K →+* L) (c : GenusZeroModuli K I) :
    mapField (ψ.comp φ) c = mapField ψ (mapField φ c) := by
  induction c using GenusZeroModuli.inductionOn with | h p =>
  rw [mapField_mk, mapField_mk, mapField_mk]; congr 1; ext i
  exact congrFun (PaperLib.OnePoint.mapRingHom_comp ψ φ) (p i)

/-- Base-field functoriality `GenusZeroModuli.mapField φ` is unconditionally injective for every
field homomorphism `φ : K →+* L` and every marking type `I`. -/
theorem mapField_injective (φ : K →+* L) : Function.Injective (mapField (I := I) φ) := by
  intro c₁ c₂ hEq
  induction c₁ using GenusZeroModuli.inductionOn with | h p =>
  induction c₂ using GenusZeroModuli.inductionOn with | h q =>
  rw [mapField_mk, mapField_mk, mk_eq_mk_iff] at hEq
  obtain ⟨hL, hhL⟩ := hEq
  by_cases h3 : ∃ i₀ i₁ i₂ : I, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂
  · obtain ⟨i₀, i₁, i₂, h01, h02, h12⟩ := h3
    obtain ⟨gp, hp0, hp1, hp2⟩ := _root_.OnePoint.exists_pgl_smul_eq_zero_one_infty
      (p.apply_ne h01) (p.apply_ne h02) (p.apply_ne h12)
    obtain ⟨gq, hq0, hq1, hq2⟩ := _root_.OnePoint.exists_pgl_smul_eq_zero_one_infty
      (q.apply_ne h01) (q.apply_ne h02) (q.apply_ne h12)
    have hL0 (r : OrderedConfigurationSpace (_root_.OnePoint K) I) (gr : PGL(2, K))
        (h0 : gr • r i₀ = (0 : K)) (h1 : gr • r i₁ = (1 : K))
        (h2 : gr • r i₂ = _root_.OnePoint.infty) :
        Matrix.ProjGenLinGroup.map φ gr • PaperLib.OnePoint.mapRingHom φ (r i₀) = (0 : L) ∧
        Matrix.ProjGenLinGroup.map φ gr • PaperLib.OnePoint.mapRingHom φ (r i₁) = (1 : L) ∧
        Matrix.ProjGenLinGroup.map φ gr • PaperLib.OnePoint.mapRingHom φ (r i₂) =
          _root_.OnePoint.infty :=
      ⟨by rw [← PaperLib.OnePoint.mapRingHom_pgl_smul, h0, PaperLib.OnePoint.mapRingHom_coe,
            map_zero],
       by rw [← PaperLib.OnePoint.mapRingHom_pgl_smul, h1, PaperLib.OnePoint.mapRingHom_coe,
            map_one],
       by rw [← PaperLib.OnePoint.mapRingHom_pgl_smul, h2, PaperLib.OnePoint.mapRingHom_infty]⟩
    obtain ⟨hpL0, hpL1, hpL2⟩ := hL0 p gp hp0 hp1 hp2
    obtain ⟨hqL0, hqL1, hqL2⟩ := hL0 q gq hq0 hq1 hq2
    have huniq := (_root_.OnePoint.existsUnique_pgl_smul_zero_one_infty_eq
      ((PaperLib.OnePoint.mapRingHom_injective φ).ne (p.apply_ne h01))
      ((PaperLib.OnePoint.mapRingHom_injective φ).ne (p.apply_ne h02))
      ((PaperLib.OnePoint.mapRingHom_injective φ).ne (p.apply_ne h12))).unique
      (y₁ := hL * (Matrix.ProjGenLinGroup.map φ gq)⁻¹)
      (y₂ := (Matrix.ProjGenLinGroup.map φ gp)⁻¹)
      ⟨by rw [mul_smul, inv_smul_eq_iff.mpr hqL0.symm]; exact DFunLike.congr_fun hhL i₀,
       by rw [mul_smul, inv_smul_eq_iff.mpr hqL1.symm]; exact DFunLike.congr_fun hhL i₁,
       by rw [mul_smul, inv_smul_eq_iff.mpr hqL2.symm]; exact DFunLike.congr_fun hhL i₂⟩
      ⟨inv_smul_eq_iff.mpr hpL0.symm, inv_smul_eq_iff.mpr hpL1.symm, inv_smul_eq_iff.mpr hpL2.symm⟩
    have hhL_eq : hL = Matrix.ProjGenLinGroup.map φ (gp⁻¹ * gq) := by
      simpa [map_mul, map_inv, mul_assoc] using
        congrArg (· * Matrix.ProjGenLinGroup.map φ gq) huniq
    rw [mk_eq_mk_iff]
    refine ⟨gp⁻¹ * gq,
      OrderedConfigurationSpace.ext fun i ↦ PaperLib.OnePoint.mapRingHom_injective φ ?_⟩
    rw [diagSMul_apply, PaperLib.OnePoint.mapRingHom_pgl_smul, ← hhL_eq]
    exact DFunLike.congr_fun hhL i
  · push Not at h3
    by_cases h2 : ∃ i₀ i₁ : I, i₀ ≠ i₁
    · obtain ⟨i₀, i₁, h01⟩ := h2
      obtain ⟨zp, hzp0, hzp1⟩ := exists_ne_pair (p i₀) (p i₁)
      obtain ⟨zq, hzq0, hzq1⟩ := exists_ne_pair (q i₀) (q i₁)
      obtain ⟨gp, hp0, hp1, _⟩ := _root_.OnePoint.exists_pgl_smul_eq_zero_one_infty
        (p.apply_ne h01) hzp0.symm hzp1.symm
      obtain ⟨gq, hq0, hq1, _⟩ := _root_.OnePoint.exists_pgl_smul_eq_zero_one_infty
        (q.apply_ne h01) hzq0.symm hzq1.symm
      rw [mk_eq_mk_iff]; refine ⟨gp⁻¹ * gq, OrderedConfigurationSpace.ext fun i ↦ ?_⟩
      have hi : i = i₀ ∨ i = i₁ := by
        by_contra hni; push Not at hni; exact hni.2 (h3 i₀ i₁ i h01 hni.1.symm).symm
      rcases hi with rfl | rfl <;> simp [mul_smul, inv_smul_eq_iff, hp0, hq0, hp1, hq1]
    · push Not at h2
      by_cases h1 : Nonempty I
      · obtain ⟨i₀⟩ := h1
        obtain ⟨yp, hyp⟩ := exists_ne_pair (p i₀) (p i₀)
        obtain ⟨zp, hzp0, hzp1⟩ := exists_ne_pair (p i₀) yp
        obtain ⟨yq, hyq⟩ := exists_ne_pair (q i₀) (q i₀)
        obtain ⟨zq, hzq0, hzq1⟩ := exists_ne_pair (q i₀) yq
        obtain ⟨gp, hp0, _, _⟩ := _root_.OnePoint.exists_pgl_smul_eq_zero_one_infty
          hyp.1.symm hzp0.symm hzp1.symm
        obtain ⟨gq, hq0, _, _⟩ := _root_.OnePoint.exists_pgl_smul_eq_zero_one_infty
          hyq.1.symm hzq0.symm hzq1.symm
        rw [mk_eq_mk_iff]; refine ⟨gp⁻¹ * gq, OrderedConfigurationSpace.ext fun i ↦ ?_⟩
        rw [h2 i i₀]; simp [mul_smul, hq0, inv_smul_eq_iff, hp0]
      · rw [not_nonempty_iff] at h1
        exact mk_eq_mk_iff.mpr ⟨1, OrderedConfigurationSpace.ext fun i ↦ isEmptyElim i⟩

theorem forget_mapField (φ : K →+* L) (f : J → I) (hf : Function.Injective f)
    (c : GenusZeroModuli K I) :
    forget f hf (mapField φ c) = mapField φ (forget f hf c) := by
  induction c using GenusZeroModuli.inductionOn with | h p => rfl

theorem reindex_mapField (φ : K →+* L) (e : J ≃ I) (c : GenusZeroModuli K I) :
    reindex e (mapField φ c) = mapField φ (reindex e c) := forget_mapField φ e e.injective c

theorem forgetFinset_mapField (φ : K →+* L) (S : Finset I) (c : GenusZeroModuli K I) :
    forgetFinset S (mapField φ c) = mapField φ (forgetFinset S c) :=
  forget_mapField φ Subtype.val Subtype.val_injective c

theorem forgetProd_mapField {ι : Type*} (φ : K →+* L) (S : ι → Finset I)
    (c : GenusZeroModuli K I) (j : ι) :
    forgetProd S (mapField φ c) j = mapField φ (forgetProd S c j) :=
  forgetFinset_mapField φ (S j) c
end BaseField
end GenusZeroModuli

/-! ### 3. Punctured affine configuration space and its discriminant polynomial -/

/-- The punctured affine configuration space of injective `J`-tuples in `K \ {0, 1}`. -/
@[expose] def PuncturedConfigSpace (K : Type u) (J : Type v) [Field K] : Type (max u v) :=
  {x : J → K // Function.Injective x ∧ ∀ j, x j ≠ 0 ∧ x j ≠ 1}

namespace PuncturedConfigSpace

section Basic
variable {K : Type u} [Field K] {J : Type v} {J' : Type w}

@[ext] theorem ext {x y : PuncturedConfigSpace K J} (h : ∀ j, x.val j = y.val j) : x = y :=
  Subtype.ext (funext h)

theorem coe_injective :
    Function.Injective (Subtype.val : PuncturedConfigSpace K J → (J → K)) := Subtype.val_injective

theorem injective (x : PuncturedConfigSpace K J) : Function.Injective x.val := x.property.1

theorem ne_zero (x : PuncturedConfigSpace K J) (j : J) : x.val j ≠ 0 := (x.property.2 j).1

theorem ne_one (x : PuncturedConfigSpace K J) (j : J) : x.val j ≠ 1 := (x.property.2 j).2

/-- Contravariant restriction of a punctured configuration along an injection `f : J' → J`. -/
@[expose] def restrict (f : J' → J) (hf : Function.Injective f) (x : PuncturedConfigSpace K J) :
    PuncturedConfigSpace K J' :=
  ⟨x.val ∘ f, x.injective.comp hf, fun j' ↦ x.property.2 (f j')⟩

@[simp, grind =] lemma restrict_apply_val (f : J' → J) (hf : Function.Injective f)
    (x : PuncturedConfigSpace K J) (j' : J') : (restrict f hf x).val j' = x.val (f j') := rfl

/-- Contravariant reindexing bijection `PuncturedConfigSpace K J ≃ PuncturedConfigSpace K J'`
induced by `e : J' ≃ J`. -/
@[expose] def reindex (e : J' ≃ J) : PuncturedConfigSpace K J ≃ PuncturedConfigSpace K J' where
  toFun := restrict e e.injective
  invFun := restrict e.symm e.symm.injective
  left_inv x := ext fun j ↦ by simp
  right_inv x := ext fun j' ↦ by simp

@[simp, grind =] lemma reindex_apply_val (e : J' ≃ J) (x : PuncturedConfigSpace K J) (j' : J') :
    (reindex e x).val j' = x.val (e j') := rfl

@[simp, grind =] theorem reindex_refl :
    reindex (K := K) (Equiv.refl J) = Equiv.refl _ := by ext x j; rfl

theorem reindex_trans {J₁ J₂ J₃ : Type*} (e₁ : J₁ ≃ J₂) (e₂ : J₂ ≃ J₃) :
    reindex (K := K) (e₁.trans e₂) = (reindex e₂).trans (reindex e₁) := by ext x j; rfl

@[simp, grind =] theorem reindex_symm (e : J' ≃ J) :
    (reindex (K := K) e).symm = reindex e.symm := rfl

/-- Base-field change `PuncturedConfigSpace K J → PuncturedConfigSpace L J` induced by a field
homomorphism `φ : K →+* L`. -/
@[expose] def mapField {L : Type*} [Field L] (φ : K →+* L) (x : PuncturedConfigSpace K J) :
    PuncturedConfigSpace L J :=
  ⟨φ ∘ x.val, φ.injective.comp x.injective, fun j ↦
    ⟨by simpa using φ.injective.ne (x.ne_zero j), by simpa using φ.injective.ne (x.ne_one j)⟩⟩

@[simp, grind =] lemma mapField_apply_val {L : Type*} [Field L] (φ : K →+* L)
    (x : PuncturedConfigSpace K J) (j : J) : (mapField φ x).val j = φ (x.val j) := rfl

@[simp, grind =] theorem mapField_id (x : PuncturedConfigSpace K J) :
    mapField (RingHom.id K) x = x := ext fun _ ↦ rfl

theorem mapField_comp {L M : Type*} [Field L] [Field M] (ψ : L →+* M) (φ : K →+* L)
    (x : PuncturedConfigSpace K J) :
    mapField (ψ.comp φ) x = mapField ψ (mapField φ x) := ext fun _ ↦ rfl

theorem mapField_injective {L : Type*} [Field L] (φ : K →+* L) :
    Function.Injective (mapField (J := J) φ) :=
  fun _ _ h ↦ ext fun j ↦ φ.injective (congrArg (fun z : PuncturedConfigSpace L J ↦ z.val j) h)

theorem reindex_mapField {L : Type*} [Field L] (φ : K →+* L) (e : J' ≃ J)
    (x : PuncturedConfigSpace K J) :
    reindex e (mapField φ x) = mapField φ (reindex e x) := ext fun _ ↦ rfl
end Basic

section DiscPoly

/-- The integral discriminant polynomial of the punctured affine configuration space on a finite
linearly ordered index set `J`: its nonvanishing locus in `J → K` is precisely
`PuncturedConfigSpace K J`. -/
@[expose] noncomputable def discPoly (J : Type v) [Fintype J] [LinearOrder J] :
    MvPolynomial J ℤ :=
  (∏ j : J, MvPolynomial.X j * (MvPolynomial.X j - 1)) *
    ∏ p ∈ Finset.univ.filter (fun p : J × J ↦ p.1 < p.2),
      (MvPolynomial.X p.1 - MvPolynomial.X p.2)

lemma discPoly_def (J : Type v) [Fintype J] [LinearOrder J] :
    discPoly J = (∏ j : J, MvPolynomial.X j * (MvPolynomial.X j - 1)) *
      ∏ p ∈ Finset.univ.filter (fun p : J × J ↦ p.1 < p.2),
        (MvPolynomial.X p.1 - MvPolynomial.X p.2) := rfl

/-- Over any integral domain `R`, `aeval x (discPoly J) ≠ 0` holds if and only if `x` is
injective and avoids both `0` and `1`. -/
theorem aeval_discPoly_ne_zero_iff {R : Type u} [CommRing R] [IsDomain R]
    {J : Type v} [Fintype J] [LinearOrder J] (x : J → R) :
    MvPolynomial.aeval x (discPoly J) ≠ 0 ↔ Function.Injective x ∧ ∀ j, x j ≠ 0 ∧ x j ≠ 1 := by
  rw [discPoly_def, map_mul, mul_ne_zero_iff, map_prod, map_prod,
    Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨h01, hpair⟩
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · exfalso; have hne := hpair (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        simp [hij] at hne
      · rfl
      · exfalso; have hne := hpair (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        simp [hij] at hne
    · simpa [mul_ne_zero_iff, sub_ne_zero] using h01 j (Finset.mem_univ j)
  · rintro ⟨hinj, h01⟩
    refine ⟨fun j _ ↦ by simpa [mul_ne_zero_iff, sub_ne_zero] using h01 j, fun p hp ↦ ?_⟩
    simpa [sub_ne_zero] using hinj.ne (ne_of_lt (Finset.mem_filter.mp hp).2)

/-- The image of `discPoly J` in `MvPolynomial J R` is nonzero over every integral domain `R`. -/
theorem map_discPoly_ne_zero {R : Type u} [CommRing R] [IsDomain R]
    (J : Type v) [Fintype J] [LinearOrder J] :
    MvPolynomial.map (Int.castRingHom R) (discPoly J) ≠ 0 := by
  rw [discPoly_def, map_mul, mul_ne_zero_iff, map_prod, map_prod,
    Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff]
  refine ⟨fun j _ ↦ ?_, fun p hp ↦ ?_⟩
  · rw [map_mul, map_sub, MvPolynomial.map_X, map_one, mul_ne_zero_iff]
    refine ⟨MvPolynomial.X_ne_zero j, fun h ↦ ?_⟩
    have hv := congrArg (MvPolynomial.eval (0 : J → R)) h; simp at hv
  · rw [map_sub, MvPolynomial.map_X, MvPolynomial.map_X]
    intro h
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hv := congrArg (MvPolynomial.eval (fun j : J ↦ if j = p.1 then (1 : R) else 0)) h
    simp [ne_of_gt hlt] at hv

/-- The integral discriminant polynomial `discPoly J` is nonzero in `MvPolynomial J ℤ`. -/
theorem discPoly_ne_zero (J : Type v) [Fintype J] [LinearOrder J] : discPoly J ≠ 0 := by
  have h := map_discPoly_ne_zero (R := ℤ) J
  rwa [Int.castRingHom_int, MvPolynomial.map_id] at h

/-- The image of `PuncturedConfigSpace K J` inside affine space `J → K` is the nonvanishing locus
of `discPoly J`. -/
theorem range_val_eq_basicOpen_discPoly {K : Type u} [Field K]
    {J : Type v} [Fintype J] [LinearOrder J] :
    Set.range (Subtype.val : PuncturedConfigSpace K J → (J → K)) =
      {x : J → K | MvPolynomial.aeval x (discPoly J) ≠ 0} := by
  ext x
  rw [Set.mem_range, Set.mem_ofPred_eq, aeval_discPoly_ne_zero_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
end DiscPoly
end PuncturedConfigSpace

/-! ### 4. `(0, 1, ∞)`-gauge chart and three-overlap factorization -/

namespace GenusZeroModuli

section GaugeChart
variable {K : Type u} [Field K] {I : Type v}

/-- The `(0, 1, ∞)`-normalized ordered configuration on `_root_.OnePoint K` associated to a point
`x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}`. -/
@[expose] noncomputable def gaugeConfig (i₀ i₁ i₂ : I)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) :
    OrderedConfigurationSpace (_root_.OnePoint K) I :=
  let _ := Classical.decEq I
  ⟨fun i ↦
    if h0 : i = i₀ then ((0 : K) : _root_.OnePoint K)
    else if h1 : i = i₁ then ((1 : K) : _root_.OnePoint K)
    else if h2 : i = i₂ then _root_.OnePoint.infty
    else (x.val ⟨i, h0, h1, h2⟩ : _root_.OnePoint K), by
    intro a b hab
    by_cases ha0 : a = i₀ <;> by_cases hb0 : b = i₀
    · exact ha0.trans hb0.symm
    · simp only [ha0, hb0, ↓reduceDIte] at hab
      by_cases hb1 : b = i₁
      · simp only [hb1, ↓reduceDIte, _root_.OnePoint.coe_eq_coe] at hab
        exact absurd hab zero_ne_one
      · simp only [hb1, ↓reduceDIte] at hab; by_cases hb2 : b = i₂
        · simp only [hb2, ↓reduceDIte] at hab
          exact absurd hab (_root_.OnePoint.coe_ne_infty (0 : K))
        · simp only [hb2, ↓reduceDIte, _root_.OnePoint.coe_eq_coe] at hab
          exact absurd hab.symm (x.ne_zero ⟨b, hb0, hb1, hb2⟩)
    · simp only [ha0, hb0, ↓reduceDIte] at hab
      by_cases ha1 : a = i₁
      · simp only [ha1, ↓reduceDIte, _root_.OnePoint.coe_eq_coe] at hab
        exact absurd hab one_ne_zero
      · simp only [ha1, ↓reduceDIte] at hab; by_cases ha2 : a = i₂
        · simp only [ha2, ↓reduceDIte] at hab
          exact absurd hab (_root_.OnePoint.infty_ne_coe (0 : K))
        · simp only [ha2, ↓reduceDIte, _root_.OnePoint.coe_eq_coe] at hab
          exact absurd hab (x.ne_zero ⟨a, ha0, ha1, ha2⟩)
    · simp only [ha0, hb0, ↓reduceDIte] at hab
      by_cases ha1 : a = i₁ <;> by_cases hb1 : b = i₁
      · exact ha1.trans hb1.symm
      · simp only [ha1, hb1, ↓reduceDIte] at hab; by_cases hb2 : b = i₂
        · simp only [hb2, ↓reduceDIte] at hab
          exact absurd hab (_root_.OnePoint.coe_ne_infty (1 : K))
        · simp only [hb2, ↓reduceDIte, _root_.OnePoint.coe_eq_coe] at hab
          exact absurd hab.symm (x.ne_one ⟨b, hb0, hb1, hb2⟩)
      · simp only [ha1, hb1, ↓reduceDIte] at hab; by_cases ha2 : a = i₂
        · simp only [ha2, ↓reduceDIte] at hab
          exact absurd hab (_root_.OnePoint.infty_ne_coe (1 : K))
        · simp only [ha2, ↓reduceDIte, _root_.OnePoint.coe_eq_coe] at hab
          exact absurd hab (x.ne_one ⟨a, ha0, ha1, ha2⟩)
      · simp only [ha1, hb1, ↓reduceDIte] at hab
        by_cases ha2 : a = i₂ <;> by_cases hb2 : b = i₂
        · exact ha2.trans hb2.symm
        · simp only [ha2, hb2, ↓reduceDIte] at hab
          exact absurd hab (_root_.OnePoint.infty_ne_coe _)
        · simp only [ha2, hb2, ↓reduceDIte] at hab
          exact absurd hab (_root_.OnePoint.coe_ne_infty _)
        · simp only [ha2, hb2, ↓reduceDIte, _root_.OnePoint.coe_eq_coe] at hab
          exact congrArg Subtype.val (x.injective hab)⟩

@[simp, grind =] theorem gaugeConfig_apply_zero (i₀ i₁ i₂ : I)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) :
    gaugeConfig i₀ i₁ i₂ x i₀ = ((0 : K) : _root_.OnePoint K) := by classical simp [gaugeConfig]

@[simp, grind =] theorem gaugeConfig_apply_one {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) :
    gaugeConfig i₀ i₁ i₂ x i₁ = ((1 : K) : _root_.OnePoint K) := by
  classical simp [gaugeConfig, h01.symm]

@[simp, grind =] theorem gaugeConfig_apply_two {i₀ i₁ i₂ : I} (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) :
    gaugeConfig i₀ i₁ i₂ x i₂ = _root_.OnePoint.infty := by
  classical simp [gaugeConfig, h02.symm, h12.symm]

@[simp, grind =] theorem gaugeConfig_apply_rest (i₀ i₁ i₂ : I)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂})
    (j : {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) :
    gaugeConfig i₀ i₁ i₂ x j.val = (x.val j : _root_.OnePoint K) := by
  classical
  have h0 : j.val ≠ i₀ := j.property.1; have h1 : j.val ≠ i₁ :=
      j.property.2.1; have h2 : j.val ≠ i₂ := j.property.2.2
  simp [gaugeConfig, h0, h1, h2]

private lemma coe_elim_of_ne_infty {z : _root_.OnePoint K} (hz : z ≠ _root_.OnePoint.infty) :
    ((z.elim (0 : K) id : K) : _root_.OnePoint K) = z := by
  cases z with
  | infty => exact absurd rfl hz
  | coe t => rfl

variable [DecidableEq K]

private lemma crossRatio_ne_infty_of_config (p : OrderedConfigurationSpace (_root_.OnePoint K) I)
    {i₀ i₁ i₂ j : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) (hj2 : j ≠ i₂) :
    _root_.OnePoint.crossRatio (p i₀) (p i₁) (p i₂) (p j) ≠ _root_.OnePoint.infty := by
  rw [ne_eq, _root_.OnePoint.crossRatio_eq_infty_iff, not_or, not_not]
  exact ⟨⟨p.apply_ne h01, p.apply_ne h02, p.apply_ne h12⟩, p.apply_ne hj2⟩

private lemma crossRatio_elim_ne_zero_one (p : OrderedConfigurationSpace (_root_.OnePoint K) I)
    {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    (_root_.OnePoint.crossRatio (p a) (p b) (p c) (p d)).elim (0 : K) id ≠ 0 ∧
      (_root_.OnePoint.crossRatio (p a) (p b) (p c) (p d)).elim (0 : K) id ≠ 1 := by
  have hcr : (((_root_.OnePoint.crossRatio (p a) (p b) (p c) (p d)).elim (0 : K) id : K) :
      _root_.OnePoint K) = _root_.OnePoint.crossRatio (p a) (p b) (p c) (p d) :=
    coe_elim_of_ne_infty (crossRatio_ne_infty_of_config p hab hac hbc hdc)
  refine ⟨fun h0 ↦ hda (p.injective ?_), fun h1 ↦ hdb (p.injective ?_)⟩
  · exact (_root_.OnePoint.crossRatio_eq_zero_iff.mp (by rw [← hcr, h0])).2
  · exact (_root_.OnePoint.crossRatio_eq_one_iff.mp (by rw [← hcr, h1])).2

/-- The `(0, 1, ∞)`-gauge chart bijection
`GenusZeroModuli K I ≃ PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}` normalizing
three pairwise distinct markings `i₀, i₁, i₂` to `0, 1, ∞`. -/
@[expose] noncomputable def gaugeChartEquiv {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    GenusZeroModuli K I ≃ PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂} where
  toFun := GenusZeroModuli.lift
    (fun p ↦
      ⟨fun j ↦ (_root_.OnePoint.crossRatio (p i₀) (p i₁) (p i₂) (p j.val)).elim (0 : K) id, by
        have hcr (j : {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) :
            (((_root_.OnePoint.crossRatio (p i₀) (p i₁) (p i₂) (p j.val)).elim (0 : K) id : K) :
              _root_.OnePoint K) = _root_.OnePoint.crossRatio (p i₀) (p i₁) (p i₂) (p j.val) :=
          coe_elim_of_ne_infty (crossRatio_ne_infty_of_config p h01 h02 h12 j.property.2.2)
        refine ⟨fun j₁ j₂ hEq ↦ Subtype.ext (p.injective ?_), fun j ↦
          crossRatio_elim_ne_zero_one p h01 h02 h12 j.property.1 j.property.2.1 j.property.2.2⟩
        have hbi := _root_.OnePoint.crossRatio_bijective
          ⟨p.apply_ne h01, p.apply_ne h02, p.apply_ne h12⟩
        exact hbi.1 ((hcr j₁).symm.trans
          ((congrArg ((↑) : K → _root_.OnePoint K) hEq).trans (hcr j₂)))⟩)
    fun g p ↦ PuncturedConfigSpace.ext fun j ↦ by
      simp only [diagSMul_apply, _root_.OnePoint.crossRatio_smul]
  invFun x := mk (gaugeConfig i₀ i₁ i₂ x)
  left_inv c := by
    induction c using GenusZeroModuli.inductionOn with | h p =>
    obtain ⟨g, hg0, hg1, hg2⟩ := _root_.OnePoint.exists_pgl_smul_eq_zero_one_infty
      (p.apply_ne h01) (p.apply_ne h02) (p.apply_ne h12)
    rw [mk_eq_mk_iff]
    refine ⟨g, OrderedConfigurationSpace.ext fun i ↦ ?_⟩
    rw [diagSMul_apply]
    by_cases hi0 : i = i₀
    · subst hi0; rw [hg0, gaugeConfig_apply_zero]
    · by_cases hi1 : i = i₁
      · subst hi1; rw [hg1, gaugeConfig_apply_one h01]
      · by_cases hi2 : i = i₂
        · subst hi2; rw [hg2, gaugeConfig_apply_two h02 h12]
        · let j : {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂} := ⟨i, hi0, hi1, hi2⟩
          change g • p j.val = gaugeConfig i₀ i₁ i₂ _ j.val
          rw [gaugeConfig_apply_rest]
          exact (_root_.OnePoint.crossRatio_eq_smul (p j.val) hg0 hg1 hg2).symm.trans
            (coe_elim_of_ne_infty (crossRatio_ne_infty_of_config p h01 h02 h12 hi2)).symm
  right_inv x := PuncturedConfigSpace.ext fun j ↦ by
    change (_root_.OnePoint.crossRatio (gaugeConfig i₀ i₁ i₂ x i₀) (gaugeConfig i₀ i₁ i₂ x i₁)
      (gaugeConfig i₀ i₁ i₂ x i₂) (gaugeConfig i₀ i₁ i₂ x j.val)).elim (0 : K) id = x.val j
    rw [gaugeConfig_apply_zero, gaugeConfig_apply_one h01, gaugeConfig_apply_two h02 h12,
      gaugeConfig_apply_rest, _root_.OnePoint.crossRatio_zero_one_infty]; rfl

/-- Evaluating the `(i₀, i₁, i₂)`-gauge chart on `mk p` recovers the cross ratio
`_root_.OnePoint.crossRatio (p i₀) (p i₁) (p i₂) (p j)`. -/
theorem gaugeChartEquiv_mk_val {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (p : OrderedConfigurationSpace (_root_.OnePoint K) I)
    (j : {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) :
    (((gaugeChartEquiv h01 h02 h12 (mk p)).val j : K) : _root_.OnePoint K) =
      _root_.OnePoint.crossRatio (p i₀) (p i₁) (p i₂) (p j.val) :=
  coe_elim_of_ne_infty (crossRatio_ne_infty_of_config p h01 h02 h12 j.property.2.2)

@[simp, grind =] theorem gaugeChartEquiv_symm_apply {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) :
    (gaugeChartEquiv h01 h02 h12).symm x = mk (gaugeConfig i₀ i₁ i₂ x) := rfl

/-- The `(0, 1, ∞)`-gauge chart commutes with base-field change `mapField φ`. -/
theorem gaugeChartEquiv_mapField {L : Type*} [Field L] [DecidableEq L] (φ : K →+* L)
    {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (c : GenusZeroModuli K I) :
    gaugeChartEquiv h01 h02 h12 (mapField φ c) =
      PuncturedConfigSpace.mapField φ (gaugeChartEquiv h01 h02 h12 c) := by
  induction c using GenusZeroModuli.inductionOn with | h p =>
  refine PuncturedConfigSpace.ext fun j ↦ _root_.OnePoint.coe_injective ?_
  rw [mapField_mk, gaugeChartEquiv_mk_val, PuncturedConfigSpace.mapField_apply_val,
    ← PaperLib.OnePoint.mapRingHom_coe, gaugeChartEquiv_mk_val]
  exact (PaperLib.OnePoint.mapRingHom_crossRatio φ (p i₀) (p i₁) (p i₂) (p j.val)).symm

/-- For any injective `f : J → I`, forgetting along `f` corresponds in `(j₀, j₁, j₂)`-gauge to
coordinate restriction on `PuncturedConfigSpace`. -/
theorem gaugeChartEquiv_forget {J : Type*} (f : J → I) (hf : Function.Injective f)
    {j₀ j₁ j₂ : J} (h01 : j₀ ≠ j₁) (h02 : j₀ ≠ j₂) (h12 : j₁ ≠ j₂)
    (c : GenusZeroModuli K I) :
    gaugeChartEquiv h01 h02 h12 (forget f hf c) =
      PuncturedConfigSpace.restrict
        (fun j : {j : J // j ≠ j₀ ∧ j ≠ j₁ ∧ j ≠ j₂} ↦
          ⟨f j.val, hf.ne j.property.1, hf.ne j.property.2.1, hf.ne j.property.2.2⟩)
        (fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h)))
        (gaugeChartEquiv (hf.ne h01) (hf.ne h02) (hf.ne h12) c) := by
  induction c using GenusZeroModuli.inductionOn with | h p =>
  refine PuncturedConfigSpace.ext fun j ↦ _root_.OnePoint.coe_injective ?_
  rw [forget_mk, gaugeChartEquiv_mk_val]
  exact (gaugeChartEquiv_mk_val (hf.ne h01) (hf.ne h02) (hf.ne h12) p
    ⟨f j.val, hf.ne j.property.1, hf.ne j.property.2.1, hf.ne j.property.2.2⟩).symm

/-! #### Three-overlap factorization -/

/-- In `(i₀, i₁, i₂)`-gauge, the pair of forgetful maps `c ↦ (forgetFinset A c, forgetFinset B c)`
for `A, B : Finset I` containing `{i₀, i₁, i₂}` acts as coordinate restriction onto
`A \ {i₀, i₁, i₂}` and `B \ {i₀, i₁, i₂}`. -/
theorem forgetFinset_pair_gaugeChart {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {A B : Finset I} (hA0 : i₀ ∈ A) (hA1 : i₁ ∈ A) (hA2 : i₂ ∈ A)
    (hB0 : i₀ ∈ B) (hB1 : i₁ ∈ B) (hB2 : i₂ ∈ B) (c : GenusZeroModuli K I) :
    (gaugeChartEquiv (i₀ := (⟨i₀, hA0⟩ : A)) (i₁ := ⟨i₁, hA1⟩) (i₂ := ⟨i₂, hA2⟩)
        (by simpa using h01) (by simpa using h02) (by simpa using h12) (forgetFinset A c),
      gaugeChartEquiv (i₀ := (⟨i₀, hB0⟩ : B)) (i₁ := ⟨i₁, hB1⟩) (i₂ := ⟨i₂, hB2⟩)
        (by simpa using h01) (by simpa using h02) (by simpa using h12) (forgetFinset B c)) =
      (PuncturedConfigSpace.restrict
          (fun a : {a : A // a ≠ ⟨i₀, hA0⟩ ∧ a ≠ ⟨i₁, hA1⟩ ∧ a ≠ ⟨i₂, hA2⟩} ↦
            (⟨a.val.val, by simpa [Subtype.ext_iff] using a.property.1,
              by simpa [Subtype.ext_iff] using a.property.2.1,
              by simpa [Subtype.ext_iff] using a.property.2.2⟩ :
                {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}))
          (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg
            (Subtype.val : {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂} → I) h)))
          (gaugeChartEquiv h01 h02 h12 c),
        PuncturedConfigSpace.restrict
          (fun b : {b : B // b ≠ ⟨i₀, hB0⟩ ∧ b ≠ ⟨i₁, hB1⟩ ∧ b ≠ ⟨i₂, hB2⟩} ↦
            (⟨b.val.val, by simpa [Subtype.ext_iff] using b.property.1,
              by simpa [Subtype.ext_iff] using b.property.2.1,
              by simpa [Subtype.ext_iff] using b.property.2.2⟩ :
                {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}))
          (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg
            (Subtype.val : {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂} → I) h)))
          (gaugeChartEquiv h01 h02 h12 c)) :=
  Prod.ext
    (gaugeChartEquiv_forget (Subtype.val : A → I) Subtype.val_injective
      (j₀ := ⟨i₀, hA0⟩) (j₁ := ⟨i₁, hA1⟩) (j₂ := ⟨i₂, hA2⟩)
      (by simpa using h01) (by simpa using h02) (by simpa using h12) c)
    (gaugeChartEquiv_forget (Subtype.val : B → I) Subtype.val_injective
      (j₀ := ⟨i₀, hB0⟩) (j₁ := ⟨i₁, hB1⟩) (j₂ := ⟨i₂, hB2⟩)
      (by simpa using h01) (by simpa using h02) (by simpa using h12) c)

/-- Three-overlap injectivity: if `A, B : Finset I` satisfy `A ∩ B = {i₀, i₁, i₂}` and
`A ∪ B = Finset.univ`, then `c ↦ (forgetFinset A c, forgetFinset B c)` is injective. -/
theorem forgetFinset_pair_injective [Fintype I] [DecidableEq I] {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {A B : Finset I} (hinter : A ∩ B = {i₀, i₁, i₂}) (hunion : A ∪ B = Finset.univ) :
    Function.Injective (fun c : GenusZeroModuli K I ↦ (forgetFinset A c, forgetFinset B c)) := by
  intro c₁ c₂ hEq
  have h0 : i₀ ∈ A ∩ B := hinter ▸ by simp
  have h1 : i₁ ∈ A ∩ B := hinter ▸ by simp
  have h2 : i₂ ∈ A ∩ B := hinter ▸ by simp
  have hA0 := (Finset.mem_inter.mp h0).1; have hA1 := (Finset.mem_inter.mp h1).1
  have hA2 := (Finset.mem_inter.mp h2).1; have hB0 := (Finset.mem_inter.mp h0).2
  have hB1 := (Finset.mem_inter.mp h1).2; have hB2 := (Finset.mem_inter.mp h2).2
  apply (gaugeChartEquiv h01 h02 h12).injective
  refine PuncturedConfigSpace.ext fun j ↦ ?_
  have hfg₁ := forgetFinset_pair_gaugeChart (K := K) h01 h02 h12 hA0 hA1 hA2 hB0 hB1 hB2 c₁
  have hfg₂ := forgetFinset_pair_gaugeChart (K := K) h01 h02 h12 hA0 hA1 hA2 hB0 hB1 hB2 c₂
  rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ j.val) with hjA | hjB
  · let a : {a : A // a ≠ ⟨i₀, hA0⟩ ∧ a ≠ ⟨i₁, hA1⟩ ∧ a ≠ ⟨i₂, hA2⟩} :=
      ⟨⟨j.val, hjA⟩, by simp [Subtype.ext_iff, j.property.1], by simp [Subtype.ext_iff,
          j.property.2.1],
        by simp [Subtype.ext_iff, j.property.2.2]⟩
    have h1' := congrArg (fun p ↦ p.1.val a) hfg₁
    have h2' := congrArg (fun p ↦ p.1.val a) hfg₂
    have hAeq : forgetFinset A c₁ = forgetFinset A c₂ := congrArg Prod.fst hEq
    dsimp only [PuncturedConfigSpace.restrict_apply_val] at h1' h2'
    rw [hAeq] at h1'; exact h1'.symm.trans h2'
  · let b : {b : B // b ≠ ⟨i₀, hB0⟩ ∧ b ≠ ⟨i₁, hB1⟩ ∧ b ≠ ⟨i₂, hB2⟩} :=
      ⟨⟨j.val, hjB⟩, by simp [Subtype.ext_iff, j.property.1], by simp [Subtype.ext_iff,
          j.property.2.1],
        by simp [Subtype.ext_iff, j.property.2.2]⟩
    have h1' := congrArg (fun p ↦ p.2.val b) hfg₁
    have h2' := congrArg (fun p ↦ p.2.val b) hfg₂
    have hBeq : forgetFinset B c₁ = forgetFinset B c₂ := congrArg Prod.snd hEq
    dsimp only [PuncturedConfigSpace.restrict_apply_val] at h1' h2'
    rw [hBeq] at h1'; exact h1'.symm.trans h2'

/-- Three-overlap image characterization: for `A ∩ B = {i₀, i₁, i₂}` and `A ∪ B = Finset.univ`,
a pair `(cA, cB)` lies in the range of `c ↦ (forgetFinset A c, forgetFinset B c)` if and only if
their `(i₀, i₁, i₂)`-gauge coordinates on `A \ {i₀, i₁, i₂}` and `B \ {i₀, i₁, i₂}` are disjoint. -/
theorem mem_range_forgetFinset_pair_iff [Fintype I] [DecidableEq I] {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    {A B : Finset I} (hinter : A ∩ B = {i₀, i₁, i₂}) (hunion : A ∪ B = Finset.univ)
    (hA0 : i₀ ∈ A) (hA1 : i₁ ∈ A) (hA2 : i₂ ∈ A)
    (hB0 : i₀ ∈ B) (hB1 : i₁ ∈ B) (hB2 : i₂ ∈ B)
    (cA : GenusZeroModuli K A) (cB : GenusZeroModuli K B) :
    (cA, cB) ∈ Set.range (fun c : GenusZeroModuli K I ↦ (forgetFinset A c, forgetFinset B c)) ↔
      ∀ (a : {a : A // a ≠ ⟨i₀, hA0⟩ ∧ a ≠ ⟨i₁, hA1⟩ ∧ a ≠ ⟨i₂, hA2⟩})
        (b : {b : B // b ≠ ⟨i₀, hB0⟩ ∧ b ≠ ⟨i₁, hB1⟩ ∧ b ≠ ⟨i₂, hB2⟩}),
        (gaugeChartEquiv (i₀ := (⟨i₀, hA0⟩ : A)) (i₁ := ⟨i₁, hA1⟩) (i₂ := ⟨i₂, hA2⟩)
          (by simpa using h01) (by simpa using h02) (by simpa using h12) cA).val a ≠
        (gaugeChartEquiv (i₀ := (⟨i₀, hB0⟩ : B)) (i₁ := ⟨i₁, hB1⟩) (i₂ := ⟨i₂, hB2⟩)
          (by simpa using h01) (by simpa using h02) (by simpa using h12) cB).val b := by
  let eA := gaugeChartEquiv (K := K) (i₀ := (⟨i₀, hA0⟩ : A)) (i₁ := ⟨i₁, hA1⟩) (i₂ := ⟨i₂, hA2⟩)
    (by simpa using h01) (by simpa using h02) (by simpa using h12)
  let eB := gaugeChartEquiv (K := K) (i₀ := (⟨i₀, hB0⟩ : B)) (i₁ := ⟨i₁, hB1⟩) (i₂ := ⟨i₂, hB2⟩)
    (by simpa using h01) (by simpa using h02) (by simpa using h12)
  have hnotA (b : {b : B // b ≠ ⟨i₀, hB0⟩ ∧ b ≠ ⟨i₁, hB1⟩ ∧ b ≠ ⟨i₂, hB2⟩}) : b.val.val ∉ A := by
    intro hbA
    have hmem : b.val.val ∈ A ∩ B := Finset.mem_inter.mpr ⟨hbA, b.val.property⟩
    rw [hinter] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | h1 | h2
    · exact b.property.1 (Subtype.ext h0)
    · exact b.property.2.1 (Subtype.ext h1)
    · exact b.property.2.2 (Subtype.ext h2)
  constructor
  · rintro ⟨c, hc⟩ a b
    have hfg := forgetFinset_pair_gaugeChart (K := K) h01 h02 h12 hA0 hA1 hA2 hB0 hB1 hB2 c
    have hAeq : (eA cA).val a = (gaugeChartEquiv h01 h02 h12 c).val
        ⟨a.val.val, by simpa [Subtype.ext_iff] using a.property.1,
          by simpa [Subtype.ext_iff] using a.property.2.1, by simpa [Subtype.ext_iff] using
              a.property.2.2⟩ := by
      have h1 := congrArg (fun p ↦ p.1.val a) hfg
      have hcA : forgetFinset A c = cA := congrArg Prod.fst hc
      dsimp only at h1; rwa [hcA] at h1
    have hBeq : (eB cB).val b = (gaugeChartEquiv h01 h02 h12 c).val
        ⟨b.val.val, by simpa [Subtype.ext_iff] using b.property.1,
          by simpa [Subtype.ext_iff] using b.property.2.1, by simpa [Subtype.ext_iff] using
              b.property.2.2⟩ := by
      have h2 := congrArg (fun p ↦ p.2.val b) hfg
      have hcB : forgetFinset B c = cB := congrArg Prod.snd hc
      dsimp only at h2; rwa [hcB] at h2
    change (eA cA).val a ≠ (eB cB).val b; rw [hAeq, hBeq]
    exact (gaugeChartEquiv h01 h02 h12 c).injective.ne fun hsub ↦
      hnotA b (congrArg Subtype.val hsub ▸ a.val.property)
  · intro hdisj
    let xA := eA cA; let xB := eB cB
    let xFun : {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂} → K := fun j ↦
      if hjA : j.val ∈ A then
        xA.val ⟨⟨j.val, hjA⟩, by simp [Subtype.ext_iff, j.property.1],
          by simp [Subtype.ext_iff, j.property.2.1], by simp [Subtype.ext_iff, j.property.2.2]⟩
      else
        xB.val ⟨⟨j.val, (Finset.mem_union.mp (hunion ▸ Finset.mem_univ j.val)).resolve_left hjA⟩,
          by simp [Subtype.ext_iff, j.property.1], by simp [Subtype.ext_iff, j.property.2.1],
          by simp [Subtype.ext_iff, j.property.2.2]⟩
    have hx : Function.Injective xFun ∧ ∀ j, xFun j ≠ 0 ∧ xFun j ≠ 1 := by
      refine ⟨fun j₁ j₂ hEq ↦ ?_, fun j ↦ ?_⟩
      · dsimp only [xFun] at hEq
        by_cases h1 : j₁.val ∈ A <;> by_cases h2 : j₂.val ∈ A
        · simp only [h1, h2, ↓reduceDIte] at hEq
          exact Subtype.ext (congrArg (fun u ↦ u.val.val) (xA.injective hEq))
        · simp only [h1, h2, ↓reduceDIte] at hEq; exact absurd hEq (hdisj _ _)
        · simp only [h1, h2, ↓reduceDIte] at hEq; exact absurd hEq.symm (hdisj _ _)
        · simp only [h1, h2, ↓reduceDIte] at hEq
          exact Subtype.ext (congrArg (fun u ↦ u.val.val) (xB.injective hEq))
      · dsimp only [xFun]; split_ifs with h1
        · exact xA.property.2 _
        · exact xB.property.2 _
    let x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂} := ⟨xFun, hx⟩
    refine ⟨(gaugeChartEquiv h01 h02 h12).symm x, Prod.ext ?_ ?_⟩
    · apply eA.injective; refine PuncturedConfigSpace.ext fun a ↦ ?_
      have hfg := congrArg (fun p ↦ p.1.val a) (forgetFinset_pair_gaugeChart (K := K) h01 h02 h12
        hA0 hA1 hA2 hB0 hB1 hB2 ((gaugeChartEquiv h01 h02 h12).symm x))
      rw [Equiv.apply_symm_apply] at hfg; dsimp only at hfg
      exact hfg.trans (by
        change xFun ⟨a.val.val, _⟩ = xA.val a
        simp [xFun, a.val.property])
    · apply eB.injective; refine PuncturedConfigSpace.ext fun b ↦ ?_
      have hfg := congrArg (fun p ↦ p.2.val b) (forgetFinset_pair_gaugeChart (K := K) h01 h02 h12
        hA0 hA1 hA2 hB0 hB1 hB2 ((gaugeChartEquiv h01 h02 h12).symm x))
      rw [Equiv.apply_symm_apply] at hfg; dsimp only at hfg
      exact hfg.trans (by
        change xFun ⟨b.val.val, _⟩ = xB.val b
        simp [xFun, hnotA b])
end GaugeChart

/-! ### 5. Four-point cross-ratio chart and integer-polynomial rational representation -/

section FourPoint
variable {K : Type u} [Field K] [DecidableEq K] {J : Type w}

/-- Canonical ordered configuration `(0, 1, ∞, t)` indexed by `J` via `e : Fin 4 ≃ J`. -/
@[expose] def fourPointConfig (e : Fin 4 ≃ J) (t : {t : K // t ≠ 0 ∧ t ≠ 1}) :
    OrderedConfigurationSpace (_root_.OnePoint K) J :=
  ⟨fun j ↦ match e.symm j with
    | ⟨0, _⟩ => ((0 : K) : _root_.OnePoint K)
    | ⟨1, _⟩ => ((1 : K) : _root_.OnePoint K)
    | ⟨2, _⟩ => _root_.OnePoint.infty
    | ⟨3, _⟩ => (t.val : _root_.OnePoint K), by
    intro j₁ j₂ hEq; apply e.symm.injective
    dsimp only at hEq
    have h0 := t.property.1; have h1 := t.property.2
    rcases hk₁ : e.symm j₁ with ⟨n₁, hn₁⟩
    rcases hk₂ : e.symm j₂ with ⟨n₂, hn₂⟩
    rw [hk₁, hk₂] at hEq
    interval_cases n₁ <;> interval_cases n₂ <;> simp_all [eq_comm]⟩

/-- Canonical four-point cross-ratio bijection `GenusZeroModuli K J ≃ {t : K // t ≠ 0 ∧ t ≠ 1}`
along a marking equivalence `e : Fin 4 ≃ J`. -/
@[expose] noncomputable def fourPointEquiv (e : Fin 4 ≃ J) :
    GenusZeroModuli K J ≃ {t : K // t ≠ 0 ∧ t ≠ 1} where
  toFun := GenusZeroModuli.lift
    (fun p ↦
      ⟨(_root_.OnePoint.crossRatio (p (e 0)) (p (e 1)) (p (e 2)) (p (e 3))).elim (0 : K) id, by
        exact crossRatio_elim_ne_zero_one p
          (e.injective.ne (by decide : (0 : Fin 4) ≠ 1))
          (e.injective.ne (by decide : (0 : Fin 4) ≠ 2))
          (e.injective.ne (by decide : (1 : Fin 4) ≠ 2))
          (e.injective.ne (by decide : (3 : Fin 4) ≠ 0))
          (e.injective.ne (by decide : (3 : Fin 4) ≠ 1))
          (e.injective.ne (by decide : (3 : Fin 4) ≠ 2))⟩)
    fun g p ↦ Subtype.ext (by simp [diagSMul_apply])
  invFun t := mk (fourPointConfig e t)
  left_inv c := by
    induction c using GenusZeroModuli.inductionOn with | h p =>
    have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
    have h02 : e 0 ≠ e 2 := e.injective.ne (by decide)
    have h12 : e 1 ≠ e 2 := e.injective.ne (by decide)
    have h32 : e 3 ≠ e 2 := e.injective.ne (by decide)
    obtain ⟨g, hg0, hg1, hg2⟩ := _root_.OnePoint.exists_pgl_smul_eq_zero_one_infty
      (p.apply_ne h01) (p.apply_ne h02) (p.apply_ne h12)
    rw [mk_eq_mk_iff]
    refine ⟨g, OrderedConfigurationSpace.ext fun j ↦ ?_⟩
    rw [diagSMul_apply]
    change g • p j = fourPointConfig e _ j
    have hj : j = e (e.symm j) := (e.apply_symm_apply j).symm
    rcases hk : e.symm j with ⟨n, hn⟩
    have hj' : j = e ⟨n, hn⟩ := hj.trans (congrArg e hk)
    interval_cases n
    · rw [hj']; simpa [fourPointConfig] using hg0
    · rw [hj']; simpa [fourPointConfig] using hg1
    · rw [hj']; simpa [fourPointConfig] using hg2
    · rw [hj']; simp only [fourPointConfig, OrderedConfigurationSpace.mk_apply,
        Equiv.symm_apply_apply, GenusZeroModuli.lift_mk]
      exact (_root_.OnePoint.crossRatio_eq_smul (p (e 3)) hg0 hg1 hg2).symm.trans
        (coe_elim_of_ne_infty (crossRatio_ne_infty_of_config p h01 h02 h12 h32)).symm
  right_inv t := Subtype.ext <| by
    change (_root_.OnePoint.crossRatio (fourPointConfig e t (e 0)) (fourPointConfig e t (e 1))
      (fourPointConfig e t (e 2)) (fourPointConfig e t (e 3))).elim (0 : K) id = t.val
    have h0 : fourPointConfig e t (e 0) = ((0 : K) : _root_.OnePoint K) := by
      simp [fourPointConfig]
    have h1 : fourPointConfig e t (e 1) = ((1 : K) : _root_.OnePoint K) := by
      simp [fourPointConfig]
    have h2 : fourPointConfig e t (e 2) = _root_.OnePoint.infty := by simp [fourPointConfig]
    have h3 : fourPointConfig e t (e 3) = (t.val : _root_.OnePoint K) := by simp [fourPointConfig]
    rw [h0, h1, h2, h3, _root_.OnePoint.crossRatio_zero_one_infty]; rfl

/-- Evaluating `fourPointEquiv e` on `mk p` recovers the cross ratio of the four marked points. -/
theorem fourPointEquiv_mk (e : Fin 4 ≃ J) (p : OrderedConfigurationSpace (_root_.OnePoint K) J) :
    (((fourPointEquiv e (mk p)).val : K) : _root_.OnePoint K) =
      _root_.OnePoint.crossRatio (p (e 0)) (p (e 1)) (p (e 2)) (p (e 3)) :=
  coe_elim_of_ne_infty (crossRatio_ne_infty_of_config p
    (e.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (e.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (e.injective.ne (by decide : (1 : Fin 4) ≠ 2))
    (e.injective.ne (by decide : (3 : Fin 4) ≠ 2)))

@[simp, grind =] theorem fourPointEquiv_symm_apply (e : Fin 4 ≃ J)
    (t : {t : K // t ≠ 0 ∧ t ≠ 1}) :
    (fourPointEquiv e).symm t = mk (fourPointConfig e t) := rfl

/-- `fourPointEquiv e` commutes with base-field change `mapField φ`. -/
theorem fourPointEquiv_mapField {L : Type*} [Field L] [DecidableEq L] (φ : K →+* L)
    (e : Fin 4 ≃ J) (c : GenusZeroModuli K J) :
    (fourPointEquiv e (mapField φ c)).val = φ (fourPointEquiv e c).val := by
  induction c using GenusZeroModuli.inductionOn with | h p =>
  apply _root_.OnePoint.coe_injective
  rw [mapField_mk, fourPointEquiv_mk, ← PaperLib.OnePoint.mapRingHom_coe, fourPointEquiv_mk]
  exact (PaperLib.OnePoint.mapRingHom_crossRatio φ (p (e 0)) (p (e 1)) (p (e 2)) (p (e 3))).symm
end FourPoint

section RationalPoly
variable {I : Type v}

/-- Two-by-two determinant bracket `u 0 * v 1 - u 1 * v 0` on `Fin 2 → R`. -/
@[expose] def det2 {R : Type*} [CommRing R] (u v : Fin 2 → R) : R := u 0 * v 1 - u 1 * v 0

lemma det2_def {R : Type*} [CommRing R] (u v : Fin 2 → R) :
    det2 u v = u 0 * v 1 - u 1 * v 0 := rfl

/-- Three-term Plücker identity for `det2`. -/
theorem det2_plucker {R : Type*} [CommRing R] (u_a u_b u_c u_d : Fin 2 → R) :
    det2 u_d u_a * det2 u_b u_c - det2 u_d u_c * det2 u_b u_a =
      det2 u_d u_b * det2 u_a u_c := by simp only [det2_def]; ring

/-- Homogeneous coordinates in `Fin 2 → MvPolynomial {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂} ℤ` for
the `(0, 1, ∞)`-gauge normalization: `i₀ ↦ ![0, 1]`, `i₁ ↦ ![1, 1]`, `i₂ ↦ ![1, 0]`, and
`j ↦ ![X j, 1]`. -/
@[expose] noncomputable def gaugeHomCoord (i₀ i₁ i₂ : I) (i : I) :
    Fin 2 → MvPolynomial {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂} ℤ :=
  let _ := Classical.decEq I
  if h0 : i = i₀ then ![0, 1]
  else if h1 : i = i₁ then ![1, 1]
  else if h2 : i = i₂ then ![1, 0]
  else ![MvPolynomial.X ⟨i, h0, h1, h2⟩, 1]

@[simp, grind =] theorem gaugeHomCoord_zero (i₀ i₁ i₂ : I) :
    gaugeHomCoord i₀ i₁ i₂ i₀ = ![0, 1] := by classical simp [gaugeHomCoord]

@[simp, grind =] theorem gaugeHomCoord_one {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) :
    gaugeHomCoord i₀ i₁ i₂ i₁ = ![1, 1] := by classical simp [gaugeHomCoord, h01.symm]

@[simp, grind =] theorem gaugeHomCoord_two {i₀ i₁ i₂ : I} (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    gaugeHomCoord i₀ i₁ i₂ i₂ = ![1, 0] := by classical simp [gaugeHomCoord, h02.symm, h12.symm]

@[simp, grind =] theorem gaugeHomCoord_rest (i₀ i₁ i₂ : I)
    (j : {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) :
    gaugeHomCoord i₀ i₁ i₂ j.val = ![MvPolynomial.X j, 1] := by
  classical
  have h0 : j.val ≠ i₀ := j.property.1; have h1 : j.val ≠ i₁ :=
      j.property.2.1; have h2 : j.val ≠ i₂ := j.property.2.2
  simp [gaugeHomCoord, h0, h1, h2]

/-- Integral numerator polynomial for the cross ratio of `(a, b, c, d)` in `(i₀, i₁, i₂)`-gauge. -/
@[expose] noncomputable def crossRatioNumPoly (i₀ i₁ i₂ a b c d : I) :
    MvPolynomial {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂} ℤ :=
  det2 (gaugeHomCoord i₀ i₁ i₂ d) (gaugeHomCoord i₀ i₁ i₂ a) *
    det2 (gaugeHomCoord i₀ i₁ i₂ b) (gaugeHomCoord i₀ i₁ i₂ c)

lemma crossRatioNumPoly_def (i₀ i₁ i₂ a b c d : I) :
    crossRatioNumPoly i₀ i₁ i₂ a b c d =
      det2 (gaugeHomCoord i₀ i₁ i₂ d) (gaugeHomCoord i₀ i₁ i₂ a) *
        det2 (gaugeHomCoord i₀ i₁ i₂ b) (gaugeHomCoord i₀ i₁ i₂ c) := rfl

/-- Integral denominator polynomial for the cross ratio of `(a, b, c, d)` in
`(i₀, i₁, i₂)`-gauge. -/
@[expose] noncomputable def crossRatioDenPoly (i₀ i₁ i₂ a b c d : I) :
    MvPolynomial {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂} ℤ :=
  det2 (gaugeHomCoord i₀ i₁ i₂ d) (gaugeHomCoord i₀ i₁ i₂ c) *
    det2 (gaugeHomCoord i₀ i₁ i₂ b) (gaugeHomCoord i₀ i₁ i₂ a)

lemma crossRatioDenPoly_def (i₀ i₁ i₂ a b c d : I) :
    crossRatioDenPoly i₀ i₁ i₂ a b c d =
      det2 (gaugeHomCoord i₀ i₁ i₂ d) (gaugeHomCoord i₀ i₁ i₂ c) *
        det2 (gaugeHomCoord i₀ i₁ i₂ b) (gaugeHomCoord i₀ i₁ i₂ a) := rfl

variable {K : Type u} [Field K]

private noncomputable def evalGaugeVec (i₀ i₁ i₂ : I)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) (i : I) : Fin 2 → K :=
  fun k ↦ MvPolynomial.aeval x.val (gaugeHomCoord i₀ i₁ i₂ i k)

private lemma evalGaugeVec_ne_zero {i₀ i₁ i₂ : I} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) (i : I) :
    evalGaugeVec i₀ i₁ i₂ x i ≠ 0 := by
  intro h; by_cases h0 : i = i₀
  · subst h0; have := congrFun h 1; simp [evalGaugeVec] at this
  · by_cases h1 : i = i₁
    · subst h1; have := congrFun h 1; simp [evalGaugeVec, gaugeHomCoord_one h01] at this
    · by_cases h2 : i = i₂
      · subst h2; have := congrFun h 0; simp [evalGaugeVec, gaugeHomCoord_two h02 h12] at this
      · have := congrFun h 1
        simp [evalGaugeVec, gaugeHomCoord_rest i₀ i₁ i₂ ⟨i, h0, h1, h2⟩] at this

private lemma equivProjectivization_evalGaugeVec [DecidableEq K] {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) (i : I) :
    (_root_.OnePoint.equivProjectivization K).symm
      (Projectivization.mk K (evalGaugeVec i₀ i₁ i₂ x i)
        (evalGaugeVec_ne_zero h01 h02 h12 x i)) = gaugeConfig i₀ i₁ i₂ x i := by
  rw [_root_.OnePoint.equivProjectivization_symm_apply_mk]; by_cases h0 : i = i₀
  · subst h0; simp [evalGaugeVec]
  · by_cases h1 : i = i₁
    · subst h1; simp [evalGaugeVec, gaugeHomCoord_one h01, gaugeConfig_apply_one h01]
    · by_cases h2 : i = i₂
      · subst h2; simp [evalGaugeVec, gaugeHomCoord_two h02 h12, gaugeConfig_apply_two h02 h12]
      · let j : {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂} := ⟨i, h0, h1, h2⟩
        have hv0 : evalGaugeVec i₀ i₁ i₂ x j.val 0 = x.val j := by
          simp [evalGaugeVec, gaugeHomCoord_rest]
        have hv1 : evalGaugeVec i₀ i₁ i₂ x j.val 1 = 1 := by simp [evalGaugeVec, gaugeHomCoord_rest]
        change (if evalGaugeVec i₀ i₁ i₂ x j.val 1 = 0 then _root_.OnePoint.infty
          else ((evalGaugeVec i₀ i₁ i₂ x j.val 1)⁻¹ * evalGaugeVec i₀ i₁ i₂ x j.val 0 : K)) =
          gaugeConfig i₀ i₁ i₂ x j.val
        rw [hv1, hv0, gaugeConfig_apply_rest]; simp

private lemma det2_evalGaugeVec_ne_zero {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) {a b : I} (hab : a ≠ b) :
    det2 (evalGaugeVec i₀ i₁ i₂ x a) (evalGaugeVec i₀ i₁ i₂ x b) ≠ 0 := by
  classical
  intro hdet
  have hneq : gaugeConfig i₀ i₁ i₂ x a ≠ gaugeConfig i₀ i₁ i₂ x b :=
    (gaugeConfig i₀ i₁ i₂ x).apply_ne hab
  rw [← equivProjectivization_evalGaugeVec h01 h02 h12 x a,
    ← equivProjectivization_evalGaugeVec h01 h02 h12 x b] at hneq
  apply hneq; congr 1; rw [Projectivization.mk_eq_mk_iff']
  set va := evalGaugeVec i₀ i₁ i₂ x a; set vb := evalGaugeVec i₀ i₁ i₂ x b
  have hvb : vb ≠ 0 := evalGaugeVec_ne_zero h01 h02 h12 x b
  have hlin : va 0 * vb 1 = va 1 * vb 0 := sub_eq_zero.mp hdet
  by_cases h1 : vb 1 = 0
  · have h0 : vb 0 ≠ 0 := fun hb0 ↦ hvb (funext fun k ↦ by fin_cases k <;> assumption)
    have ha1 : va 1 = 0 := (mul_eq_zero.mp (by simpa [h1] using hlin.symm)).resolve_right h0
    refine ⟨va 0 / vb 0, funext fun k ↦ ?_⟩; fin_cases k
    · simp [div_mul_cancel₀ _ h0]
    · simp [h1, ha1]
  · refine ⟨va 1 / vb 1, funext fun k ↦ ?_⟩; fin_cases k
    · change (va 1 / vb 1) * vb 0 = va 0
      rw [div_mul_eq_mul_div, ← hlin, mul_div_cancel_right₀ _ h1]
    · simp [div_mul_cancel₀ _ h1]

private lemma aeval_det2_gaugeHomCoord (i₀ i₁ i₂ : I)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) (a b : I) :
    MvPolynomial.aeval x.val (det2 (gaugeHomCoord i₀ i₁ i₂ a) (gaugeHomCoord i₀ i₁ i₂ b)) =
      det2 (evalGaugeVec i₀ i₁ i₂ x a) (evalGaugeVec i₀ i₁ i₂ x b) := by
  simp [det2_def, evalGaugeVec]

/-- On every point `x : PuncturedConfigSpace K Rest` and `a ≠ b`, `c ≠ d`, the cross-ratio
denominator polynomial does not vanish. -/
theorem aeval_crossRatioDenPoly_ne_zero {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂})
    {a b c d : I} (hab : a ≠ b) (hcd : c ≠ d) :
    MvPolynomial.aeval x.val (crossRatioDenPoly i₀ i₁ i₂ a b c d) ≠ 0 := by
  rw [crossRatioDenPoly_def, map_mul, aeval_det2_gaugeHomCoord, aeval_det2_gaugeHomCoord]
  exact mul_ne_zero (det2_evalGaugeVec_ne_zero h01 h02 h12 x hcd.symm)
    (det2_evalGaugeVec_ne_zero h01 h02 h12 x hab.symm)

/-- On every point `x : PuncturedConfigSpace K Rest` and `a ≠ d`, `b ≠ c`, the cross-ratio
numerator polynomial does not vanish. -/
theorem aeval_crossRatioNumPoly_ne_zero {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂})
    {a b c d : I} (had : a ≠ d) (hbc : b ≠ c) :
    MvPolynomial.aeval x.val (crossRatioNumPoly i₀ i₁ i₂ a b c d) ≠ 0 := by
  rw [crossRatioNumPoly_def, map_mul, aeval_det2_gaugeHomCoord, aeval_det2_gaugeHomCoord]
  exact mul_ne_zero (det2_evalGaugeVec_ne_zero h01 h02 h12 x had.symm)
    (det2_evalGaugeVec_ne_zero h01 h02 h12 x hbc)

/-- On every point `x : PuncturedConfigSpace K Rest` and `a ≠ c`, `b ≠ d`, the cross-ratio
numerator and denominator polynomials take distinct values. -/
theorem aeval_crossRatioNumPoly_ne_denPoly {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂})
    {a b c d : I} (hac : a ≠ c) (hbd : b ≠ d) :
    MvPolynomial.aeval x.val (crossRatioNumPoly i₀ i₁ i₂ a b c d) ≠
      MvPolynomial.aeval x.val (crossRatioDenPoly i₀ i₁ i₂ a b c d) := by
  rw [ne_eq, ← sub_eq_zero, crossRatioNumPoly_def, crossRatioDenPoly_def, map_mul, map_mul,
    aeval_det2_gaugeHomCoord, aeval_det2_gaugeHomCoord, aeval_det2_gaugeHomCoord,
    aeval_det2_gaugeHomCoord, det2_plucker]
  exact mul_ne_zero (det2_evalGaugeVec_ne_zero h01 h02 h12 x hbd.symm)
    (det2_evalGaugeVec_ne_zero h01 h02 h12 x hac)

private theorem crossRatio_eq_det2_div [DecidableEq K] {va vb vc vd : Fin 2 → K}
    (hva : va ≠ 0) (hvb : vb ≠ 0) (hvc : vc ≠ 0) (hvd : vd ≠ 0)
    (hab : det2 vb va ≠ 0) (hac : det2 va vc ≠ 0) (hbc : det2 vb vc ≠ 0) (hdc : det2 vd vc ≠ 0) :
    _root_.OnePoint.crossRatio
      ((_root_.OnePoint.equivProjectivization K).symm (Projectivization.mk K va hva))
      ((_root_.OnePoint.equivProjectivization K).symm (Projectivization.mk K vb hvb))
      ((_root_.OnePoint.equivProjectivization K).symm (Projectivization.mk K vc hvc))
      ((_root_.OnePoint.equivProjectivization K).symm (Projectivization.mk K vd hvd)) =
      ((det2 vd va * det2 vb vc / (det2 vd vc * det2 vb va) : K) : _root_.OnePoint K) := by
  let M : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => va 1 * det2 vb vc | 0, 1 => -(va 0 * det2 vb vc)
    | 1, 0 => vc 1 * det2 vb va | 1, 1 => -(vc 0 * det2 vb va)
  have hMdet : M.det ≠ 0 := by
    have hcalc : M.det = det2 vb vc * det2 vb va * det2 va vc := by
      simp only [Matrix.det_fin_two, M, Matrix.of_apply, det2_def]; ring
    rw [hcalc]; exact mul_ne_zero (mul_ne_zero hbc hab) hac
  let g : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero M hMdet
  have hvec (w : Fin 2 → K) :
      g • w = ![det2 w va * det2 vb vc, det2 w vc * det2 vb va] := by
    rw [Matrix.GeneralLinearGroup.fin_two_smul]
    ext i; fin_cases i
    · change (g : Matrix (Fin 2) (Fin 2) K) 0 0 * w 0 +
          (g : Matrix (Fin 2) (Fin 2) K) 0 1 * w 1 = det2 w va * det2 vb vc
      simp only [g, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, M, Matrix.of_apply, det2_def]; ring
    · change (g : Matrix (Fin 2) (Fin 2) K) 1 0 * w 0 +
          (g : Matrix (Fin 2) (Fin 2) K) 1 1 * w 1 = det2 w vc * det2 vb va
      simp only [g, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, M, Matrix.of_apply, det2_def]; ring
  have hsmul (w : Fin 2 → K) (hw : w ≠ 0) :
      g • (_root_.OnePoint.equivProjectivization K).symm (Projectivization.mk K w hw) =
        if det2 w vc * det2 vb va = 0 then _root_.OnePoint.infty
        else ((det2 w va * det2 vb vc / (det2 w vc * det2 vb va) : K) : _root_.OnePoint K) := by
    have hgw_ne : g • w ≠ 0 := fun h0 ↦ hw (by
      have := congrArg (g⁻¹ • ·) h0; rwa [inv_smul_smul, smul_zero] at this)
    have h1 : _root_.OnePoint.equivProjectivization K
        (g • (_root_.OnePoint.equivProjectivization K).symm (Projectivization.mk K w hw)) =
        Projectivization.mk K (g • w) hgw_ne := by
      rw [_root_.OnePoint.equivProjectivization_smul, Equiv.apply_symm_apply]; rfl
    have h2 : g • (_root_.OnePoint.equivProjectivization K).symm (Projectivization.mk K w hw) =
        (_root_.OnePoint.equivProjectivization K).symm (Projectivization.mk K (g • w) hgw_ne) := by
      simpa using congrArg (_root_.OnePoint.equivProjectivization K).symm h1
    rw [h2, _root_.OnePoint.equivProjectivization_symm_apply_mk, hvec w]
    simp [div_eq_inv_mul]
  have ha0 : g • (_root_.OnePoint.equivProjectivization K).symm (Projectivization.mk K va hva) =
      ((0 : K) : _root_.OnePoint K) := by
    rw [hsmul va hva]
    have h1 : det2 va vc * det2 vb va ≠ 0 := mul_ne_zero hac hab
    have h0 : det2 va va = 0 := by simp [det2_def]; ring
    simp [h1, h0]
  have hb1 : g • (_root_.OnePoint.equivProjectivization K).symm (Projectivization.mk K vb hvb) =
      ((1 : K) : _root_.OnePoint K) := by
    rw [hsmul vb hvb]
    have h1 : det2 vb vc * det2 vb va ≠ 0 := mul_ne_zero hbc hab
    rw [ite_eq_right h1, mul_comm (det2 vb va), div_self h1]
  have hcinf : g • (_root_.OnePoint.equivProjectivization K).symm (Projectivization.mk K vc hvc) =
      _root_.OnePoint.infty := by
    rw [hsmul vc hvc]
    have h0 : det2 vc vc = 0 := by simp [det2_def]; ring
    simp [h0]
  rw [_root_.OnePoint.crossRatio_eq_gl_smul _ ha0 hb1 hcinf, hsmul vd hvd]
  simp [mul_ne_zero hdc hab]

/-- Uniform integer-polynomial rational representation of any cross ratio in `(i₀, i₁, i₂)`-gauge:
for every `x : PuncturedConfigSpace K Rest` and pairwise distinct `a, b, c, d : I`, the quotient
`aeval x.1 (crossRatioNumPoly ...) / aeval x.1 (crossRatioDenPoly ...)` equals the cross ratio of
`gaugeConfig i₀ i₁ i₂ x` at `(a, b, c, d)`. -/
theorem aeval_crossRatioNumPoly_div_denPoly_eq_crossRatio [DecidableEq K] {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂})
    {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d) :
    ((MvPolynomial.aeval x.val (crossRatioNumPoly i₀ i₁ i₂ a b c d) /
      MvPolynomial.aeval x.val (crossRatioDenPoly i₀ i₁ i₂ a b c d) : K) : _root_.OnePoint K) =
      _root_.OnePoint.crossRatio (gaugeConfig i₀ i₁ i₂ x a) (gaugeConfig i₀ i₁ i₂ x b)
        (gaugeConfig i₀ i₁ i₂ x c) (gaugeConfig i₀ i₁ i₂ x d) := by
  rw [crossRatioNumPoly_def, crossRatioDenPoly_def, map_mul, map_mul,
    aeval_det2_gaugeHomCoord, aeval_det2_gaugeHomCoord, aeval_det2_gaugeHomCoord,
    aeval_det2_gaugeHomCoord,
    ← equivProjectivization_evalGaugeVec h01 h02 h12 x a,
    ← equivProjectivization_evalGaugeVec h01 h02 h12 x b,
    ← equivProjectivization_evalGaugeVec h01 h02 h12 x c,
    ← equivProjectivization_evalGaugeVec h01 h02 h12 x d]
  exact (crossRatio_eq_det2_div
    (evalGaugeVec_ne_zero h01 h02 h12 x a) (evalGaugeVec_ne_zero h01 h02 h12 x b)
    (evalGaugeVec_ne_zero h01 h02 h12 x c) (evalGaugeVec_ne_zero h01 h02 h12 x d)
    (det2_evalGaugeVec_ne_zero h01 h02 h12 x hab.symm)
    (det2_evalGaugeVec_ne_zero h01 h02 h12 x hac)
    (det2_evalGaugeVec_ne_zero h01 h02 h12 x hbc)
    (det2_evalGaugeVec_ne_zero h01 h02 h12 x hcd.symm)).symm

/-- Composition of `fourPointEquiv e ∘ forgetFinset S ∘ (gaugeChartEquiv ...).symm` is explicitly
given by the rational function `crossRatioNumPoly / crossRatioDenPoly`. -/
theorem fourPointEquiv_forgetFinset_gaugeChartEquiv_symm [DecidableEq K] {i₀ i₁ i₂ : I}
    (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (S : Finset I) (e : Fin 4 ≃ S)
    (x : PuncturedConfigSpace K {i : I // i ≠ i₀ ∧ i ≠ i₁ ∧ i ≠ i₂}) :
    (fourPointEquiv e (forgetFinset S ((gaugeChartEquiv h01 h02 h12).symm x))).val =
      MvPolynomial.aeval x.val (crossRatioNumPoly i₀ i₁ i₂ (e 0).val (e 1).val (e 2).val
          (e 3).val) /
      MvPolynomial.aeval x.val (crossRatioDenPoly i₀ i₁ i₂ (e 0).val (e 1).val (e 2).val
          (e 3).val) := by
  apply _root_.OnePoint.coe_injective
  rw [gaugeChartEquiv_symm_apply, forgetFinset_mk, fourPointEquiv_mk]
  have hne (m n : Fin 4) (h : m ≠ n) : (e m).val ≠ (e n).val :=
    fun heq ↦ h (e.injective (Subtype.ext heq))
  exact (aeval_crossRatioNumPoly_div_denPoly_eq_crossRatio h01 h02 h12 x
    (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide)) (hne 2 3 (by decide))).symm
end RationalPoly
end GenusZeroModuli

/-! ### 6. Affine Zariski openness and small-pointed moduli structure -/

section ZariskiOpenness
variable {K : Type u} [Field K] {J : Type v}

/-- The punctured affine configuration space embeds as an open subset of `J → K` in the
canonical affine Zariski topology `affineZariskiTopology K J` for every finite linearly
ordered `J`. -/
theorem isOpen_affineZariski_range_puncturedConfigSpace [Finite J] [LinearOrder J] :
    @IsOpen (J → K) (affineZariskiTopology K J)
      (Set.range (Subtype.val : PuncturedConfigSpace K J → (J → K))) := by
  have _ : Fintype J := Fintype.ofFinite J
  rw [PuncturedConfigSpace.range_val_eq_basicOpen_discPoly, isOpen_affineZariski_iff]
  refine ⟨Ideal.span {MvPolynomial.map (Int.castRingHom K) (PuncturedConfigSpace.discPoly J)}, ?_⟩
  ext x
  simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def]

/-- Over an infinite field `K`, `PuncturedConfigSpace K J` is nonempty for every finite linearly
ordered `J`. -/
theorem nonempty_puncturedConfigSpace_of_infinite [Infinite K] [Finite J] [LinearOrder J] :
    Nonempty (PuncturedConfigSpace K J) := by
  have _ : Fintype J := Fintype.ofFinite J
  have hP := PuncturedConfigSpace.map_discPoly_ne_zero (R := K) J
  have hnot : MvPolynomial.map (Int.castRingHom K) (PuncturedConfigSpace.discPoly J) ∉
      MvPolynomial.vanishingIdeal K (Set.univ : Set (J → K)) := by
    rw [MvPolynomial.vanishingIdeal_univ]; exact Ideal.mem_bot.not.mpr hP
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot; push Not at hnot
  obtain ⟨x, -, hx⟩ := hnot
  have hx' : MvPolynomial.aeval x (PuncturedConfigSpace.discPoly J) ≠ 0 := by
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] using hx
  exact ⟨⟨x, (PuncturedConfigSpace.aeval_discPoly_ne_zero_iff x).mp hx'⟩⟩

end ZariskiOpenness

namespace GenusZeroModuli

/-- Over any field `K`, the three-point moduli space `GenusZeroModuli K (Fin 3)` has a unique
element, represented by the ordered triple `(0, 1, ∞)`. -/
instance instUniqueFinThree {K : Type u} [Field K] [DecidableEq K] :
    Unique (GenusZeroModuli K (Fin 3)) where
  default :=
    mk ⟨(_root_.OnePoint.zeroOneInftyTriple K).val, (_root_.OnePoint.zeroOneInftyTriple K).property⟩
  uniq c := by
    induction c using GenusZeroModuli.inductionOn with | h p =>
    obtain ⟨g, hg0, hg1, hg2⟩ := _root_.OnePoint.exists_pgl_smul_eq_zero_one_infty
      (p.apply_ne (by decide : (0 : Fin 3) ≠ 1)) (p.apply_ne (by decide : (0 : Fin 3) ≠ 2))
      (p.apply_ne (by decide : (1 : Fin 3) ≠ 2))
    rw [eq_comm, mk_eq_mk_iff]; refine ⟨g, OrderedConfigurationSpace.ext fun i ↦ ?_⟩
    fin_cases i
    · simpa using hg0
    · simpa using hg1
    · simpa using hg2

/-- Over any field `K` containing two distinct elements `a, b ∉ {0, 1}`, the four-point
moduli space `GenusZeroModuli K (Fin 4)` is nontrivial. -/
theorem nontrivial_finFour {K : Type u} [Field K] [DecidableEq K]
    (hK : ∃ a b : K, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b) :
    Nontrivial (GenusZeroModuli K (Fin 4)) := by
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hab⟩ := hK
  let e : Fin 4 ≃ Fin 4 := Equiv.refl (Fin 4)
  refine ⟨(fourPointEquiv e).symm ⟨a, ha0, ha1⟩,
    (fourPointEquiv e).symm ⟨b, hb0, hb1⟩, fun hEq ↦ hab ?_⟩
  exact congrArg (fun x : {t : K // t ≠ 0 ∧ t ≠ 1} ↦ x.val)
    ((fourPointEquiv e).symm.injective hEq)

end GenusZeroModuli
end AlgebraicGeometry
end PaperLib
