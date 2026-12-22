module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.KatokCoverEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.MeanDimVariational
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.MisiurewiczFixedScale
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliCoverEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliNaturalExtension
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShapiraCoverEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShapiraTower
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.UltrametricGroup
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HomogeneousOrbit
public import Mathlib.Dynamics.Ergodic.Action.Basic
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.Topology.Algebra.Group.Matrix

import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Projective Linear Groups, Right-Coset Entropy Transport, and $S$-Arithmetic Subgroups

Foundations (under standard Lean axioms) for projective general linear groups $\mathrm{PGL}_n(R)$
over topological
rings and local completions of number fields, right-coset to left-coset topological and
Kolmogorov–Sinai entropy transport, maximal split tori, regular torus elements, reductive
subgroups, algebraic unipotent one-parameter subgroups, $S$-arithmetic projective linear groups
$\mathrm{PGL}_n(F_S)$, $S$-arithmetic congruence lattices, unconditional base cases, sharpness
counterexamples, and the open Furstenberg–Katok–Spatzier–Margulis conjecture.

## Main declarations

- `Matrix.ProjGenLinGroup.instTopologicalSpace`, `Matrix.ProjGenLinGroup.instIsTopologicalGroup`,
  `Matrix.ProjGenLinGroup.instT2Space`, `Matrix.ProjGenLinGroup.instLocallyCompactSpace`,
  `Matrix.ProjGenLinGroup.instSecondCountableTopology`: quotient topological group, Hausdorff,
  locally compact, and second-countable instances on $\mathrm{PGL}_n(R)$.
- `Dynamics.continuous_specialLinearGroup_toPGL`, `Dynamics.continuous_projGenLinGroup_map`:
  continuity of $\mathrm{SL}_n(R) \to \mathrm{PGL}_n(R)$ and $\mathrm{PGL}_n(f)$.
- `Dynamics.rightCosetMul`, `Dynamics.rightCosetHomeomorphQuotient`,
  `Dynamics.map_smul_map_rightCosetHomeomorphQuotient_eq_iff`,
  `Dynamics.kolmogorovSinaiEntropy_rightCosetMul_eq`, `Dynamics.map_bind_eq_self_of_ae_map_eq`:
  right-coset action, inversion homeomorphism $\Gamma \backslash G \simeq_{\mathrm{top}} G /
  \Gamma$, Kolmogorov–Sinai entropy transport, and direct-integral invariance transfer.
- `Dynamics.pglDiagonalTorus`, `Dynamics.pglIntSubgroup`, `Dynamics.pglSpecialLinearSubgroup`,
  `Dynamics.IsMaximalSplitTorusPGL`, `Dynamics.IsRegularSplitTorusElement`,
  `Dynamics.IsReductivePGLSubgroup`: split tori, regular elements, complete reducibility, odd-$n$
  surjectivity and even-$n$ sharpness of $\mathrm{SL}_n(\mathbb{R}) \to \mathrm{PGL}_n(\mathbb{R})$.
- `Dynamics.unipotentExpMatrix`, `Dynamics.glUnipotentExp`, `Dynamics.pglUnipotentOneParamHom`,
  `Dynamics.IsAlgebraicUnipotentOneParamPGL`: algebraic unipotent one-parameter subgroups,
  conjugation closure, elementary root witnesses, and non-triviality sharpness.
- `Dynamics.NumberFieldPlace`, `Dynamics.NumberFieldCompletion`, `Dynamics.SArithmeticPGL`,
  `Dynamics.sArithmeticSinglePlaceHom`, `Dynamics.sArithmeticSpecialLinearPlaceSubgroup`,
  `Dynamics.sIntegralPGLSubgroup`, `Dynamics.IsSArithmeticLatticePGL`: number-field completions,
  $S$-arithmetic $\mathrm{PGL}_n(F_S)$, $S$-integral subgroups, and $S$-arithmetic lattices.
- `Dynamics.subsingleton_pgl_one`, `Dynamics.nontrivial_projGenLinGroup`,
  `Dynamics.HigherRankDiagonalRigidityConjecture`: base cases and the open FKSM conjecture.
-/

@[expose] public section

open Function MeasureTheory Set Topology
open scoped ENNReal MatrixGroups

/-! ### 1. Canonical topological group instances on `PGL(n, R)` -/

namespace Matrix.ProjGenLinGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]

/- `Matrix.ProjGenLinGroup n R` is `GL n R ⧸ Subgroup.center (GL n R)` without a prior
`TopologicalSpace` instance, so equipping it with the quotient group topology has zero diamonds. -/

/-- Quotient topology on `PGL(n, R)` inherited from `GL n R ⧸ Subgroup.center (GL n R)`. -/
instance instTopologicalSpace : TopologicalSpace PGL(n, R) :=
  QuotientGroup.instTopologicalSpace (Subgroup.center (GL n R))

/-- Topological group structure on `PGL(n, R)` over a topological commutative semiring `R`. -/
instance instIsTopologicalGroup [IsTopologicalSemiring R] : IsTopologicalGroup PGL(n, R) :=
  QuotientGroup.instIsTopologicalGroup (Subgroup.center (GL n R))

private lemma isClosed_center_gl [IsTopologicalSemiring R] [T2Space R] :
    IsClosed (Subgroup.center (GL n R) : Set (GL n R)) := by
  have hcenter : (Subgroup.center (GL n R) : Set (GL n R)) =
      ⋂ g : GL n R, {x : GL n R | g * x = x * g} := by ext x; simp [Subgroup.mem_center_iff]
  rw [hcenter]
  exact isClosed_iInter fun g ↦
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

/-- Hausdorff separation on `PGL(n, R)` over a Hausdorff topological commutative semiring `R`. -/
instance instT2Space [IsTopologicalSemiring R] [T2Space R] : T2Space PGL(n, R) := by
  have : IsClosed (Subgroup.center (GL n R) : Set (GL n R)) := isClosed_center_gl
  have : T3Space (GL n R ⧸ Subgroup.center (GL n R)) :=
    QuotientGroup.instT3Space (Subgroup.center (GL n R))
  exact inferInstanceAs (T2Space (GL n R ⧸ Subgroup.center (GL n R)))

/-- Local compactness of `PGL(n, R)` over a $T_1$ locally compact topological commutative semiring
`R`. -/
instance instLocallyCompactSpace [IsTopologicalSemiring R] [T1Space R] [LocallyCompactSpace R] :
    LocallyCompactSpace PGL(n, R) := by
  have : T1Space (Matrix n n R) := inferInstanceAs (T1Space (n → n → R))
  have : LocallyCompactSpace (Matrix n n R) := inferInstanceAs (LocallyCompactSpace (n → n → R))
  have : LocallyCompactSpace (GL n R) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  exact QuotientGroup.instLocallyCompactSpace (Subgroup.center (GL n R))

/-- Second countability of `PGL(n, R)` over a second-countable topological commutative semiring
`R`. -/
instance instSecondCountableTopology [IsTopologicalSemiring R] [SecondCountableTopology R] :
    SecondCountableTopology PGL(n, R) := by
  have : SecondCountableTopology (Matrix n n R) :=
    inferInstanceAs (SecondCountableTopology (n → n → R))
  have : SecondCountableTopology (Matrix n n R)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  have : SecondCountableTopology (GL n R) := Units.isInducing_embedProduct.secondCountableTopology
  exact QuotientGroup.instSecondCountableTopology (Subgroup.center (GL n R))

end Matrix.ProjGenLinGroup

namespace Dynamics

/-! ### 2. Continuity of projective matrix maps and right-coset ↔ left-coset transport -/

section ProjectiveTopologyAndRightCosets

/-- Continuity of $\mathrm{SL}_n(R) \to \mathrm{PGL}_n(R)$ over any topological commutative ring. -/
theorem continuous_specialLinearGroup_toPGL {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (Matrix.SpecialLinearGroup.toPGL : Matrix.SpecialLinearGroup n R → PGL(n, R)) :=
  QuotientGroup.continuous_mk.comp Matrix.SpecialLinearGroup.continuous_toGL

/-- Continuity of base change $\mathrm{PGL}_n(R) \to \mathrm{PGL}_n(S)$ along continuous $f$. -/
theorem continuous_projGenLinGroup_map {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [TopologicalSpace R] [IsTopologicalSemiring R]
    [CommRing S] [TopologicalSpace S] {f : R →+* S} (hf : Continuous f) :
    Continuous (Matrix.ProjGenLinGroup.map (n := n) f) :=
  (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center (GL n R))).isQuotientMap
    |>.continuous_iff.mpr (QuotientGroup.continuous_mk.comp hf.generalLinearGroup_map)

section RightCosets
variable {G : Type*} [Group G]

/-- Right-multiplication action $\Gamma x \mapsto \Gamma (x g)$ on $\Gamma \backslash G$. -/
def rightCosetMul (Γ : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel Γ) → Quotient (QuotientGroup.rightRel Γ) :=
  Quotient.map' (fun x : G ↦ x * g) fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    rwa [show (b * g) * (a * g)⁻¹ = b * a⁻¹ by group]

lemma rightCosetMul_def (Γ : Subgroup G) (g : G) :
    rightCosetMul Γ g = Quotient.map' (fun x : G ↦ x * g) fun a b hab ↦ by
      rw [QuotientGroup.rightRel_apply] at hab ⊢
      rwa [show (b * g) * (a * g)⁻¹ = b * a⁻¹ by group] := rfl

@[simp, grind =] lemma rightCosetMul_mk (Γ : Subgroup G) (g x : G) :
    rightCosetMul Γ g (Quotient.mk (QuotientGroup.rightRel Γ) x) =
      Quotient.mk (QuotientGroup.rightRel Γ) (x * g) := rfl

@[simp, grind =] lemma rightCosetMul_one (Γ : Subgroup G)
    (z : Quotient (QuotientGroup.rightRel Γ)) :
    rightCosetMul Γ 1 z = z := by
  induction z using Quotient.inductionOn with | h x => rw [rightCosetMul_mk, mul_one]

lemma rightCosetMul_mul (Γ : Subgroup G) (g₁ g₂ : G) (z : Quotient (QuotientGroup.rightRel Γ)) :
    rightCosetMul Γ (g₁ * g₂) z = rightCosetMul Γ g₂ (rightCosetMul Γ g₁ z) := by
  induction z using Quotient.inductionOn with | h x =>
    rw [rightCosetMul_mk, rightCosetMul_mk, rightCosetMul_mk, mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Right multiplication by $g \in G$ on $\Gamma \backslash G$ is continuous. -/
theorem continuous_rightCosetMul (Γ : Subgroup G) (g : G) : Continuous (rightCosetMul Γ g) :=
  Continuous.quotient_map' (continuous_mul_const g) _

/-- Inversion homeomorphism $\Gamma \backslash G \simeq_{\mathrm{top}} G / \Gamma$ upgrading
`QuotientGroup.quotientRightRelEquivQuotientLeftRel`. -/
def rightCosetHomeomorphQuotient (Γ : Subgroup G) :
    Quotient (QuotientGroup.rightRel Γ) ≃ₜ G ⧸ Γ where
  toEquiv := QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ
  continuous_toFun :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr (QuotientGroup.continuous_mk.comp continuous_inv)
  continuous_invFun :=
    (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr (continuous_quot_mk.comp continuous_inv)

lemma rightCosetHomeomorphQuotient_def (Γ : Subgroup G) :
    (rightCosetHomeomorphQuotient Γ).toEquiv =
      QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ := rfl

@[simp, grind =] lemma rightCosetHomeomorphQuotient_apply (Γ : Subgroup G)
    (z : Quotient (QuotientGroup.rightRel Γ)) :
    rightCosetHomeomorphQuotient Γ z =
      QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ z := rfl

@[simp, grind =] lemma rightCosetHomeomorphQuotient_symm_apply (Γ : Subgroup G) (q : G ⧸ Γ) :
    (rightCosetHomeomorphQuotient Γ).symm q =
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ).symm q := rfl

lemma rightCosetHomeomorphQuotient_mk (Γ : Subgroup G) (x : G) :
    rightCosetHomeomorphQuotient Γ (Quotient.mk (QuotientGroup.rightRel Γ) x) =
      QuotientGroup.mk x⁻¹ := rfl

lemma rightCosetHomeomorphQuotient_symm_mk (Γ : Subgroup G) (y : G) :
    (rightCosetHomeomorphQuotient Γ).symm (QuotientGroup.mk y) =
      Quotient.mk (QuotientGroup.rightRel Γ) y⁻¹ := rfl

lemma rightCosetHomeomorphQuotient_rightCosetMul (Γ : Subgroup G) (g : G)
    (z : Quotient (QuotientGroup.rightRel Γ)) :
    rightCosetHomeomorphQuotient Γ (rightCosetMul Γ g z) =
      g⁻¹ • rightCosetHomeomorphQuotient Γ z := by
  induction z using Quotient.inductionOn with | h x =>
  change (QuotientGroup.mk (x * g)⁻¹ : G ⧸ Γ) = QuotientGroup.mk (g⁻¹ * x⁻¹)
  rw [mul_inv_rev]

lemma rightCosetHomeomorphQuotient_symm_smul (Γ : Subgroup G) (g : G) (y : G ⧸ Γ) :
    (rightCosetHomeomorphQuotient Γ).symm (g • y) =
      rightCosetMul Γ g⁻¹ ((rightCosetHomeomorphQuotient Γ).symm y) := by
  apply (rightCosetHomeomorphQuotient Γ).injective
  rw [Homeomorph.apply_symm_apply, rightCosetHomeomorphQuotient_rightCosetMul,
    Homeomorph.apply_symm_apply, inv_inv]

/-- Equivalence between left-$g^{-1}$-invariance of the pushforward along
`rightCosetHomeomorphQuotient` on $G / \Gamma$ and right-$g$-invariance on $\Gamma \backslash G$. -/
theorem map_smul_map_rightCosetHomeomorphQuotient_eq_iff (Γ : Subgroup G)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel Γ))]
    [BorelSpace (Quotient (QuotientGroup.rightRel Γ))]
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (g : G) (μ : Measure (Quotient (QuotientGroup.rightRel Γ))) :
    Measure.map (fun y : G ⧸ Γ ↦ g⁻¹ • y) (Measure.map (rightCosetHomeomorphQuotient Γ) μ) =
      Measure.map (rightCosetHomeomorphQuotient Γ) μ ↔
      Measure.map (rightCosetMul Γ g) μ = μ := by
  let e := rightCosetHomeomorphQuotient Γ
  have he : Measurable e := e.continuous.measurable
  have he_symm : Measurable e.symm := e.symm.continuous.measurable
  have hrmul : Measurable (rightCosetMul Γ g) := (continuous_rightCosetMul Γ g).measurable
  have hlsmul : Measurable (fun y : G ⧸ Γ ↦ g⁻¹ • y) := (continuous_const_smul g⁻¹).measurable
  have hcomp : ((fun y : G ⧸ Γ ↦ g⁻¹ • y) ∘ e) = e ∘ rightCosetMul Γ g :=
    funext fun z ↦ (rightCosetHomeomorphQuotient_rightCosetMul Γ g z).symm
  rw [Measure.map_map hlsmul he, hcomp, ← Measure.map_map he hrmul]
  refine ⟨fun h ↦ ?_, congrArg (Measure.map e)⟩
  have hsymm := congrArg (Measure.map e.symm) h
  rwa [Measure.map_map he_symm he, Measure.map_map he_symm he,
    (funext e.left_inv : e.symm ∘ e = id), Measure.map_id, Measure.map_id] at hsymm

/-- Kolmogorov–Sinai metric entropy of right multiplication by $g$ on $\Gamma \backslash G$ equals
that of left multiplication by $g^{-1}$ on $G / \Gamma$ under pushforward along
`rightCosetHomeomorphQuotient`, for any right-$g$-invariant Borel measure $\mu$. -/
theorem kolmogorovSinaiEntropy_rightCosetMul_eq (Γ : Subgroup G)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel Γ))]
    [BorelSpace (Quotient (QuotientGroup.rightRel Γ))]
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    (g : G) (μ : Measure (Quotient (QuotientGroup.rightRel Γ)))
    (hinv : Measure.map (rightCosetMul Γ g) μ = μ) :
    kolmogorovSinaiEntropy (fun y : G ⧸ Γ ↦ g⁻¹ • y)
      (Measure.map (rightCosetHomeomorphQuotient Γ) μ) =
      kolmogorovSinaiEntropy (rightCosetMul Γ g) μ := by
  let e := (rightCosetHomeomorphQuotient Γ).toMeasurableEquiv
  have hT : MeasurePreserving (rightCosetMul Γ g) μ μ :=
    ⟨(continuous_rightCosetMul Γ g).measurable, hinv⟩
  have he : MeasurePreserving e μ (Measure.map (rightCosetHomeomorphQuotient Γ) μ) :=
    ⟨(rightCosetHomeomorphQuotient Γ).continuous.measurable, rfl⟩
  have hS : MeasurePreserving (fun y : G ⧸ Γ ↦ g⁻¹ • y)
      (Measure.map (rightCosetHomeomorphQuotient Γ) μ)
      (Measure.map (rightCosetHomeomorphQuotient Γ) μ) :=
    ⟨(continuous_const_smul g⁻¹).measurable,
      (map_smul_map_rightCosetHomeomorphQuotient_eq_iff Γ g μ).mpr hinv⟩
  exact (hT.kolmogorovSinaiEntropy_congr_equiv hS he
    (fun z ↦ rightCosetHomeomorphQuotient_rightCosetMul Γ g z)).symm

end RightCosets

/-- Direct-integral invariance transfer: if $P.\mathrm{bind}(\mathrm{comp})$ integrates an
a.e.-measurable family of almost surely $T$-invariant measures, then it is $T$-invariant. -/
theorem map_bind_eq_self_of_ae_map_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {comp : Ω → Measure X} (hcomp : AEMeasurable comp P)
    {T : X → X} (hT : Measurable T) (hinv : ∀ᵐ ω ∂P, Measure.map T (comp ω) = comp ω) :
    Measure.map T (P.bind comp) = P.bind comp := by
  ext E hE
  rw [Measure.map_apply hT hE, Measure.bind_apply (hT hE) hcomp, Measure.bind_apply hE hcomp]
  exact lintegral_congr_ae (hinv.mono fun ω hω ↦ by dsimp only; rw [← Measure.map_apply hT hE, hω])

end ProjectiveTopologyAndRightCosets

/-! ### 3. Split tori, regular elements, reductive subgroups, and $\mathrm{SL}_n$ images -/

section ProjectiveLinearSubgroups

section CommRingDefs
variable (n : ℕ) (R : Type*) [CommRing R]

/-- Diagonal matrix group homomorphism $(\mathrm{Fin}\, n \to R^\times) \to^* \mathrm{GL}_n(R)$. -/
def glDiagHom : (Fin n → Rˣ) →* GL (Fin n) R where
  toFun d :=
    { val := Matrix.diagonal fun i ↦ (d i : R)
      inv := Matrix.diagonal fun i ↦ (((d i)⁻¹ : Rˣ) : R)
      val_inv := by simp [Matrix.diagonal_mul_diagonal]
      inv_val := by simp [Matrix.diagonal_mul_diagonal] }
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [Matrix.diagonal_mul_diagonal])

lemma glDiagHom_def (d : Fin n → Rˣ) :
    (glDiagHom n R d : Matrix (Fin n) (Fin n) R) = Matrix.diagonal fun i ↦ (d i : R) := rfl

/-- Projective diagonal homomorphism $(\mathrm{Fin}\, n \to R^\times) \to^* \mathrm{PGL}_n(R)$. -/
def pglDiagHom : (Fin n → Rˣ) →* PGL(n, R) := Matrix.ProjGenLinGroup.mk.comp (glDiagHom n R)

lemma pglDiagHom_def : pglDiagHom n R = Matrix.ProjGenLinGroup.mk.comp (glDiagHom n R) := rfl

/-- Full diagonal subgroup of $\mathrm{PGL}_n(R)$, defined as the image of `pglDiagHom n R`. -/
def pglDiagonalTorus : Subgroup PGL(n, R) := (pglDiagHom n R).range

lemma pglDiagonalTorus_def : pglDiagonalTorus n R = (pglDiagHom n R).range := rfl

/-- Image subgroup of $\mathrm{SL}_n(R) \to \mathrm{PGL}_n(R)$ inside $\mathrm{PGL}_n(R)$. -/
def pglSpecialLinearSubgroup : Subgroup PGL(n, R) :=
  (Matrix.SpecialLinearGroup.toPGL (n := Fin n) (R := R)).range

lemma pglSpecialLinearSubgroup_def :
    pglSpecialLinearSubgroup n R =
      (Matrix.SpecialLinearGroup.toPGL (n := Fin n) (R := R)).range := rfl

end CommRingDefs

section CommRingLemmas
variable {n : ℕ} {R : Type*} [CommRing R]

@[simp, grind =] lemma coe_glDiagHom_apply (d : Fin n → Rˣ) :
    ((glDiagHom n R d : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun i ↦ (d i : R) := rfl

@[simp, grind =] lemma pglDiagHom_apply (d : Fin n → Rˣ) :
    pglDiagHom n R d = Matrix.ProjGenLinGroup.mk (glDiagHom n R d) := rfl

@[simp, grind =] lemma mem_pglDiagonalTorus_iff {x : PGL(n, R)} :
    x ∈ pglDiagonalTorus n R ↔ ∃ d : Fin n → Rˣ, pglDiagHom n R d = x := Iff.rfl

lemma mul_comm_of_mem_pglDiagonalTorus {x y : PGL(n, R)}
    (hx : x ∈ pglDiagonalTorus n R) (hy : y ∈ pglDiagonalTorus n R) : x * y = y * x := by
  rcases hx with ⟨d₁, rfl⟩; rcases hy with ⟨d₂, rfl⟩; rw [← map_mul, ← map_mul, mul_comm]

@[simp, grind =] lemma mem_pglSpecialLinearSubgroup_iff {g : PGL(n, R)} :
    g ∈ pglSpecialLinearSubgroup n R ↔
      ∃ s : Matrix.SpecialLinearGroup (Fin n) R, Matrix.SpecialLinearGroup.toPGL s = g := Iff.rfl

end CommRingLemmas

/-- Arithmetic lattice subgroup $\mathrm{PGL}_n(\mathbb{Z}) \le \mathrm{PGL}_n(\mathbb{R})$. -/
def pglIntSubgroup (n : ℕ) : Subgroup PGL(n, ℝ) :=
  (Matrix.ProjGenLinGroup.map (Int.castRingHom ℝ)).range

lemma pglIntSubgroup_def (n : ℕ) :
    pglIntSubgroup n = (Matrix.ProjGenLinGroup.map (Int.castRingHom ℝ)).range := rfl

@[simp, grind =] lemma mem_pglIntSubgroup_iff {n : ℕ} {g : PGL(n, ℝ)} :
    g ∈ pglIntSubgroup n ↔
      ∃ γ : PGL(n, ℤ), Matrix.ProjGenLinGroup.map (Int.castRingHom ℝ) γ = g := Iff.rfl

private lemma exists_real_unit_pow_of_odd {n : ℕ} (hn : Odd n) (r : ℝˣ) :
    ∃ k : ℝˣ, k ^ n = r := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rcases lt_trichotomy (r : ℝ) 0 with hneg | hzero | hpos
  · have hpos' : 0 < -(r : ℝ) := neg_pos.mpr hneg
    refine ⟨Units.mk0 (-((-(r : ℝ)) ^ (n : ℝ)⁻¹))
      (neg_ne_zero.mpr (Real.rpow_pos_of_pos hpos' _).ne'), Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [hn.neg_pow, ← Real.rpow_natCast _ n, ← Real.rpow_mul hpos'.le,
      inv_mul_cancel₀ hn_ne, Real.rpow_one, neg_neg]
  · exact absurd hzero r.ne_zero
  · refine ⟨Units.mk0 ((r : ℝ) ^ (n : ℝ)⁻¹) (Real.rpow_pos_of_pos hpos _).ne', Units.ext ?_⟩
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hpos.le, inv_mul_cancel₀ hn_ne, Real.rpow_one]

/-- When $n$ is odd, $\mathrm{SL}_n(\mathbb{R}) \to \mathrm{PGL}_n(\mathbb{R})$ is surjective. -/
theorem pglSpecialLinearSubgroup_real_eq_top_of_odd {n : ℕ} (hn : Odd n) :
    pglSpecialLinearSubgroup n ℝ = ⊤ := by
  have hsurj : Surjective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := ℝ)) :=
    Matrix.ProjectiveSpecialLinearGroup.toPGL_surj_of_roots fun r ↦ by
      simpa [Fintype.card_fin] using exists_real_unit_pow_of_odd hn r
  rw [eq_top_iff]; intro x _
  rcases hsurj x with ⟨q, rfl⟩
  induction q using QuotientGroup.induction_on with | H s => exact ⟨s, rfl⟩

/-- For every prime $n \ge 3$, `pglSpecialLinearSubgroup n ℝ = ⊤`. -/
theorem pglSpecialLinearSubgroup_real_eq_top_of_prime {n : ℕ} (hn3 : 3 ≤ n) (hp : Nat.Prime n) :
    pglSpecialLinearSubgroup n ℝ = ⊤ :=
  pglSpecialLinearSubgroup_real_eq_top_of_odd (hp.odd_of_ne_two (by omega))

/-- Sharpness of the oddness hypothesis: for $n = 2$, $\mathrm{diag}(-1, 1)$ has negative
determinant sign in $\mathrm{PGL}_2(\mathbb{R})$, so `pglSpecialLinearSubgroup 2 ℝ ≠ ⊤`. -/
theorem pglSpecialLinearSubgroup_two_real_ne_top : pglSpecialLinearSubgroup 2 ℝ ≠ ⊤ := by
  have : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩
  let d : Fin 2 → ℝˣ := fun i ↦ if i = 0 then -1 else 1
  intro htop
  rcases (htop.symm ▸ Subgroup.mem_top (pglDiagHom 2 ℝ d)) with ⟨s, hs⟩
  have hsign := congrArg (fun x : PGL(2, ℝ) ↦ (Matrix.ProjGenLinGroup.signDet x : SignType)) hs
  simp only [pglDiagHom_apply, Matrix.SpecialLinearGroup.toPGL, MonoidHom.comp_apply,
    Matrix.ProjGenLinGroup.val_signDet_mk] at hsign
  have hdet_s : (Matrix.SpecialLinearGroup.toGL s).det.val = 1 := s.prop
  have hdet_d : (glDiagHom 2 ℝ d).det.val = -1 := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, Fin.prod_univ_two, d]
  rw [hdet_s, hdet_d] at hsign
  simp only [sign_pos (zero_lt_one' ℝ), sign_neg (neg_lt_zero.mpr (zero_lt_one' ℝ))] at hsign
  exact absurd hsign (by decide)

/-- Base case: $\mathrm{PGL}_1(R)$ is a subsingleton over any commutative ring $R$. -/
theorem subsingleton_pgl_one (R : Type*) [CommRing R] : Subsingleton PGL(1, R) := by
  refine ⟨fun x y ↦ ?_⟩
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  induction y using Matrix.ProjGenLinGroup.induction_on with | mk h =>
  have hmk1 : ∀ a : GL (Fin 1) R, Matrix.ProjGenLinGroup.mk a = 1 := fun a ↦ by
    let u : Rˣ :=
      ⟨a.val 0 0, a⁻¹.val 0 0,
        by simpa [Matrix.mul_apply, Fin.sum_univ_one] using congrFun (congrFun a.val_inv 0) 0,
        by simpa [Matrix.mul_apply, Fin.sum_univ_one] using congrFun (congrFun a.inv_val 0) 0⟩
    have ha : a = Matrix.GeneralLinearGroup.scalar (Fin 1) u :=
      Units.ext <| Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp [u]
    rw [ha, Matrix.ProjGenLinGroup.mk_scalar]
  rw [hmk1 g, hmk1 h]

private lemma single_sq_eq_zero {n : ℕ} {R : Type*} [Semiring R] {i j : Fin n} (hne : i ≠ j)
    (a b : R) : Matrix.single i j a * Matrix.single i j b = 0 := by simp [hne.symm]

private def shearGL {n : ℕ} {R : Type*} [Ring R] {i j : Fin n} (hne : i ≠ j) : GL (Fin n) R :=
  ⟨1 + Matrix.single i j 1, 1 - Matrix.single i j 1,
    by rw [(by noncomm_ring : (1 + Matrix.single i j (1 : R)) * (1 - Matrix.single i j 1) =
         1 - Matrix.single i j 1 * Matrix.single i j 1), single_sq_eq_zero hne 1 1, sub_zero],
    by rw [(by noncomm_ring : (1 - Matrix.single i j (1 : R)) * (1 + Matrix.single i j 1) =
         1 - Matrix.single i j 1 * Matrix.single i j 1), single_sq_eq_zero hne 1 1, sub_zero]⟩

/-- Nontriviality of $\mathrm{PGL}_n(R)$ for $n \ge 2$ over any nontrivial commutative ring $R$. -/
theorem nontrivial_projGenLinGroup {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial PGL(n, R) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  refine ⟨1, Matrix.ProjGenLinGroup.mk (shearGL hne), fun h ↦ ?_⟩
  rcases Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h.symm with ⟨c, hc⟩
  have hent := congrArg (fun g : GL (Fin n) R ↦ (g : Matrix (Fin n) (Fin n) R) i₀ i₁) hc
  have hlhs : ((shearGL hne * Matrix.GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R) i₀ i₁ = (c : R) := by
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mul_diagonal]; simp [shearGL, hne]
  rw [hlhs, Units.val_one, Matrix.one_apply_ne hne] at hent
  exact c.ne_zero hent

private lemma exists_mul_ne_comm_pgl {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R]
    [Nontrivial R] : ∃ a b : PGL(n, R), a * b ≠ b * a := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let E₀₁ : Matrix (Fin n) (Fin n) R := Matrix.single i₀ i₁ 1
  let E₁₀ : Matrix (Fin n) (Fin n) R := Matrix.single i₁ i₀ 1
  let g₁ : GL (Fin n) R := shearGL hne; let g₂ : GL (Fin n) R := shearGL hne.symm
  refine ⟨Matrix.ProjGenLinGroup.mk g₁, Matrix.ProjGenLinGroup.mk g₂, fun hcomm ↦ ?_⟩
  rw [← map_mul, ← map_mul, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hcomm
  rcases hcomm with ⟨u, hu⟩
  have hprod₁ : E₀₁ * E₁₀ = Matrix.single i₀ i₀ (1 : R) := by
    rw [Matrix.single_mul_single_same, one_mul]
  have hprod₂ : E₁₀ * E₀₁ = Matrix.single i₁ i₁ (1 : R) := by
    rw [Matrix.single_mul_single_same, one_mul]
  have hexp₁ : ((1 : Matrix (Fin n) (Fin n) R) + E₀₁) * (1 + E₁₀) =
      1 + E₀₁ + E₁₀ + E₀₁ * E₁₀ := by noncomm_ring
  have hexp₂ : ((1 : Matrix (Fin n) (Fin n) R) + E₁₀) * (1 + E₀₁) =
      1 + E₁₀ + E₀₁ + E₁₀ * E₀₁ := by noncomm_ring
  have h01 := congrArg (fun g : GL (Fin n) R ↦ (g : Matrix (Fin n) (Fin n) R) i₀ i₁) hu
  have hu1 : (u : R) = 1 := by
    simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mul_diagonal] at h01
    dsimp only [g₁, g₂, shearGL] at h01; rw [hexp₁, hprod₁, hexp₂, hprod₂] at h01
    simpa [E₀₁, E₁₀, hne, hne.symm] using h01
  have h00 := congrArg (fun g : GL (Fin n) R ↦ (g : Matrix (Fin n) (Fin n) R) i₀ i₀) hu
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.mul_diagonal, hu1, mul_one] at h00
  dsimp only [g₁, g₂, shearGL] at h00; rw [hexp₁, hprod₁, hexp₂, hprod₂] at h00
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply, E₀₁, E₁₀,
    hne.symm, and_false, false_and, and_self, ↓reduceIte, add_zero] at h00
  exact (one_ne_zero (α := R)) (add_left_cancel (a := (1 : R)) (by rw [h00, add_zero]))

/-- A subgroup $H \le \mathrm{PGL}_n(K)$ is a maximal $K$-split torus if $H$ is conjugate in
$\mathrm{PGL}_n(K)$ to the full diagonal subgroup `pglDiagonalTorus n K`. -/
def IsMaximalSplitTorusPGL (n : ℕ) (K : Type*) [Field K] (H : Subgroup PGL(n, K)) : Prop :=
  ∃ g : PGL(n, K), H = Subgroup.map (MulAut.conj g).toMonoidHom (pglDiagonalTorus n K)

lemma isMaximalSplitTorusPGL_def (n : ℕ) (K : Type*) [Field K] (H : Subgroup PGL(n, K)) :
    IsMaximalSplitTorusPGL n K H =
      (∃ g : PGL(n, K), H = Subgroup.map (MulAut.conj g).toMonoidHom (pglDiagonalTorus n K)) :=
  rfl

/-- The standard diagonal subgroup `pglDiagonalTorus n K` is a maximal $K$-split torus. -/
theorem isMaximalSplitTorusPGL_pglDiagonalTorus (n : ℕ) (K : Type*) [Field K] :
    IsMaximalSplitTorusPGL n K (pglDiagonalTorus n K) :=
  ⟨1, by ext x; simp⟩

/-- A subgroup $L \le \mathrm{PGL}_n(K)$ over a field $K$ is reductive (in the linear
complete-reducibility sense) if every $K$-linear subspace of $K^n$ invariant under all matrix
lifts of elements of $L$ admits an invariant complementary $K$-linear subspace. -/
def IsReductivePGLSubgroup (n : ℕ) (K : Type*) [Field K] (L : Subgroup PGL(n, K)) : Prop :=
  ∀ W : Submodule K (Fin n → K),
    (∀ g : GL (Fin n) K, Matrix.ProjGenLinGroup.mk g ∈ L → ∀ v ∈ W, g.val.mulVec v ∈ W) →
    ∃ W' : Submodule K (Fin n → K), IsCompl W W' ∧
      ∀ g : GL (Fin n) K, Matrix.ProjGenLinGroup.mk g ∈ L → ∀ v ∈ W', g.val.mulVec v ∈ W'

lemma isReductivePGLSubgroup_def (n : ℕ) (K : Type*) [Field K] (L : Subgroup PGL(n, K)) :
    IsReductivePGLSubgroup n K L =
      (∀ W : Submodule K (Fin n → K),
        (∀ g : GL (Fin n) K, Matrix.ProjGenLinGroup.mk g ∈ L → ∀ v ∈ W, g.val.mulVec v ∈ W) →
        ∃ W' : Submodule K (Fin n → K), IsCompl W W' ∧
          ∀ g : GL (Fin n) K, Matrix.ProjGenLinGroup.mk g ∈ L → ∀ v ∈ W', g.val.mulVec v ∈ W') :=
  rfl

section FieldToriAndReductivity
variable {n : ℕ} {K : Type*} [Field K]

@[simp, grind =] lemma isMaximalSplitTorusPGL_iff {H : Subgroup PGL(n, K)} :
    IsMaximalSplitTorusPGL n K H ↔
      ∃ g : PGL(n, K), H = Subgroup.map (MulAut.conj g).toMonoidHom (pglDiagonalTorus n K) :=
  Iff.rfl

/-- Every maximal $K$-split torus in $\mathrm{PGL}_n(K)$ is commutative. -/
theorem mul_comm_of_isMaximalSplitTorusPGL {H : Subgroup PGL(n, K)}
    (hH : IsMaximalSplitTorusPGL n K H) {a b : PGL(n, K)} (ha : a ∈ H) (hb : b ∈ H) :
    a * b = b * a := by
  rcases hH with ⟨g, rfl⟩; rcases ha with ⟨x, hx, rfl⟩; rcases hb with ⟨y, hy, rfl⟩
  rw [← map_mul, ← map_mul, mul_comm_of_mem_pglDiagonalTorus hx hy]

/-- An element $a \in \mathrm{PGL}_n(K)$ is a regular element of a maximal $K$-split torus $H$
if $H = g D_n(K) g^{-1}$ and $a = g \, \mathrm{pglDiagHom}(d) \, g^{-1}$ for injective $d$. -/
def IsRegularSplitTorusElement (H : Subgroup PGL(n, K)) (a : PGL(n, K)) : Prop :=
  ∃ (g : PGL(n, K)) (d : Fin n → Kˣ),
    H = Subgroup.map (MulAut.conj g).toMonoidHom (pglDiagonalTorus n K) ∧
    Injective d ∧ a = g * pglDiagHom n K d * g⁻¹

lemma isRegularSplitTorusElement_def (H : Subgroup PGL(n, K)) (a : PGL(n, K)) :
    IsRegularSplitTorusElement H a =
      (∃ (g : PGL(n, K)) (d : Fin n → Kˣ),
        H = Subgroup.map (MulAut.conj g).toMonoidHom (pglDiagonalTorus n K) ∧
        Injective d ∧ a = g * pglDiagHom n K d * g⁻¹) := rfl

@[simp, grind =] lemma isRegularSplitTorusElement_iff {H : Subgroup PGL(n, K)} {a : PGL(n, K)} :
    IsRegularSplitTorusElement H a ↔
      ∃ (g : PGL(n, K)) (d : Fin n → Kˣ),
        H = Subgroup.map (MulAut.conj g).toMonoidHom (pglDiagonalTorus n K) ∧
        Injective d ∧ a = g * pglDiagHom n K d * g⁻¹ := Iff.rfl

theorem IsRegularSplitTorusElement.mem {H : Subgroup PGL(n, K)} {a : PGL(n, K)}
    (ha : IsRegularSplitTorusElement H a) : a ∈ H := by
  rcases ha with ⟨g, d, rfl, -, rfl⟩; exact ⟨pglDiagHom n K d, ⟨d, rfl⟩, rfl⟩

theorem IsRegularSplitTorusElement.isMaximalSplitTorusPGL {H : Subgroup PGL(n, K)} {a : PGL(n, K)}
    (ha : IsRegularSplitTorusElement H a) : IsMaximalSplitTorusPGL n K H := by
  rcases ha with ⟨g, -, hH, -, -⟩; exact ⟨g, hH⟩

/-- The inverse of a regular element of a maximal $K$-split torus is again regular. -/
theorem IsRegularSplitTorusElement.inv {H : Subgroup PGL(n, K)} {a : PGL(n, K)}
    (ha : IsRegularSplitTorusElement H a) : IsRegularSplitTorusElement H a⁻¹ := by
  rcases ha with ⟨g, d, hH, hd, rfl⟩
  refine ⟨g, d⁻¹, hH, inv_injective.comp hd, ?_⟩; rw [map_inv]; group

lemma isRegularSplitTorusElement_inv_iff {H : Subgroup PGL(n, K)} {a : PGL(n, K)} :
    IsRegularSplitTorusElement H a⁻¹ ↔ IsRegularSplitTorusElement H a :=
  ⟨fun h ↦ inv_inv a ▸ h.inv, IsRegularSplitTorusElement.inv⟩

/-- Any injective diagonal tuple $d : \mathrm{Fin}\, n \to K^\times$ defines a regular element of
`pglDiagonalTorus n K`. -/
theorem isRegularSplitTorusElement_pglDiagonalTorus_of_injective {d : Fin n → Kˣ}
    (hd : Injective d) : IsRegularSplitTorusElement (pglDiagonalTorus n K) (pglDiagHom n K d) :=
  ⟨1, d, by ext x; simp, hd, by simp⟩

@[simp, grind =] lemma isReductivePGLSubgroup_iff {L : Subgroup PGL(n, K)} :
    IsReductivePGLSubgroup n K L ↔
      ∀ W : Submodule K (Fin n → K),
        (∀ g : GL (Fin n) K, Matrix.ProjGenLinGroup.mk g ∈ L → ∀ v ∈ W, g.val.mulVec v ∈ W) →
        ∃ W' : Submodule K (Fin n → K), IsCompl W W' ∧
          ∀ g : GL (Fin n) K, Matrix.ProjGenLinGroup.mk g ∈ L → ∀ v ∈ W', g.val.mulVec v ∈ W' :=
  Iff.rfl

end FieldToriAndReductivity

/-- For $n \ge 2$, the full group $\top \le \mathrm{PGL}_n(K)$ is non-abelian and therefore not a
maximal $K$-split torus. -/
theorem not_isMaximalSplitTorusPGL_top {n : ℕ} (hn : 2 ≤ n) (K : Type*) [Field K] :
    ¬ IsMaximalSplitTorusPGL n K ⊤ := fun htop ↦ by
  rcases exists_mul_ne_comm_pgl hn K with ⟨a, b, hne⟩
  exact hne (mul_comm_of_isMaximalSplitTorusPGL htop (Subgroup.mem_top a) (Subgroup.mem_top b))

/-- For $n \ge 2$, the identity $1 \in \mathrm{PGL}_n(K)$ is never a regular element of any
maximal $K$-split torus. -/
theorem not_isRegularSplitTorusElement_one {n : ℕ} (hn : 2 ≤ n) (K : Type*) [Field K]
    (H : Subgroup PGL(n, K)) : ¬ IsRegularSplitTorusElement H 1 := by
  rintro ⟨g, d, -, hd_inj, ha⟩
  have hdiag1 : pglDiagHom n K d = 1 := by
    simpa [mul_assoc] using congrArg (fun x ↦ g⁻¹ * x * g) ha.symm
  rcases Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hdiag1.symm with ⟨u, hu⟩
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have h0 := congrArg (fun m : GL (Fin n) K ↦ (m : Matrix (Fin n) (Fin n) K) i₀ i₀) hu
  have h1 := congrArg (fun m : GL (Fin n) K ↦ (m : Matrix (Fin n) (Fin n) K) i₁ i₁) hu
  simp only [Units.val_mul, Units.val_one, Matrix.one_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.diagonal_apply_eq, coe_glDiagHom_apply] at h0 h1
  exact (by simp [i₀, i₁] : i₀ ≠ i₁) (hd_inj (Units.ext (h0.symm.trans h1)))

/-- Over any field $K$ admitting a unit $c \in K^\times$ with $c \ne 1$, `pglDiagonalTorus n K`
acts completely reducibly on $K^n$. -/
theorem isReductivePGLSubgroup_pglDiagonalTorus (n : ℕ) {K : Type*} [Field K]
    (hc : ∃ c : Kˣ, c ≠ 1) : IsReductivePGLSubgroup n K (pglDiagonalTorus n K) := by
  rcases hc with ⟨c, hc1⟩
  have hc_sub : (c : K) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hc1 (Units.ext h)
  let b := Pi.basisFun K (Fin n)
  intro W hW
  have hcoord : ∀ v ∈ W, ∀ j : Fin n, v j ≠ 0 → b j ∈ W := by
    intro v hv j hvj
    let d : Fin n → Kˣ := fun i ↦ if i = j then c else 1
    have hdiff_W : (glDiagHom n K d).val.mulVec v - v ∈ W :=
      Submodule.sub_mem W (hW (glDiagHom n K d) ⟨d, rfl⟩ v hv) hv
    have hdiff_eq : (glDiagHom n K d).val.mulVec v - v = (((c : K) - 1) * v j) • b j := by
      ext i; dsimp only [b]
      rw [Pi.sub_apply, coe_glDiagHom_apply, Matrix.mulVec_diagonal, Pi.smul_apply,
        Pi.basisFun_apply, Pi.single_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [d, ↓reduceIte]; ring
      · simp [d, hij]
    rw [hdiff_eq] at hdiff_W
    have hsmul := Submodule.smul_mem W (((c : K) - 1) * v j)⁻¹ hdiff_W
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc_sub hvj), one_smul] at hsmul
  let S : Set (Fin n) := {j : Fin n | b j ∉ W}
  let W' : Submodule K (Fin n → K) := Submodule.span K ((fun j : Fin n ↦ b j) '' S)
  have hproj_zero : ∀ j : Fin n, b j ∈ W → ∀ u ∈ W', u j = 0 := fun j hbj u hu ↦
    (Submodule.span_le.mpr <| by
      rintro _ ⟨k, hkS, rfl⟩
      have hkj : k ≠ j := fun h ↦ hkS (h ▸ hbj)
      simp [LinearMap.mem_ker, b, Pi.basisFun_apply, Pi.single_eq_of_ne hkj.symm]
      : W' ≤ LinearMap.ker (LinearMap.proj j)) hu
  refine ⟨W', ⟨Submodule.disjoint_def.mpr fun u huW huW' ↦
    funext fun j ↦ by_contra fun hj ↦ hj (hproj_zero j (hcoord u huW j hj) u huW'), ?_⟩, ?_⟩
  · rw [codisjoint_iff, eq_top_iff]; intro u _; rw [← b.sum_repr u]
    refine Submodule.sum_mem (W ⊔ W') fun j _ ↦ Submodule.smul_mem (W ⊔ W') _ ?_
    by_cases hbj : b j ∈ W
    · exact Submodule.mem_sup_left hbj
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, hbj, rfl⟩)
  · intro g hg u hu
    rcases hg with ⟨d, hd⟩; rcases Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hd with ⟨z, rfl⟩
    let L : (Fin n → K) →ₗ[K] (Fin n → K) := Matrix.mulVecLin
      ((glDiagHom n K d * Matrix.GeneralLinearGroup.scalar (Fin n) z : GL (Fin n) K).val)
    have hmap : W'.map L ≤ W' := by
      rw [Submodule.map_span_le]; rintro _ ⟨j, hjS, rfl⟩
      have hLbj : L (b j) = ((d j : K) * (z : K)) • b j := by
        ext i; dsimp only [L, b]
        simp only [Matrix.mulVecLin_apply, Units.val_mul, coe_glDiagHom_apply,
          Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal,
          Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, Pi.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hLbj]; exact Submodule.smul_mem W' _ (Submodule.subset_span ⟨j, hjS, rfl⟩)
    exact hmap ⟨u, hu, rfl⟩

/-- Nontrivial witness for `IsRegularSplitTorusElement` in $\mathrm{PGL}_3(\mathbb{R})$ given by
$\mathrm{diag}(1, 2, 3) \ne 1$. -/
theorem exists_nontrivial_isRegularSplitTorusElement :
    ∃ a : PGL(3, ℝ), a ≠ 1 ∧ IsRegularSplitTorusElement (pglDiagonalTorus 3 ℝ) a := by
  let a : PGL(3, ℝ) := pglDiagHom 3 ℝ fun i : Fin 3 ↦ Units.mk0 ((i.val : ℝ) + 1) (by positivity)
  have ha : IsRegularSplitTorusElement (pglDiagonalTorus 3 ℝ) a :=
    isRegularSplitTorusElement_pglDiagonalTorus_of_injective fun i j hij ↦ by
      have hval := congrArg (fun u : ℝˣ ↦ (u : ℝ)) hij
      dsimp only [Units.val_mk0] at hval
      exact Fin.ext (by exact_mod_cast add_right_cancel hval)
  exact ⟨a, fun h ↦ not_isRegularSplitTorusElement_one (by norm_num) ℝ _ (h ▸ ha), ha⟩

/-- Nontrivial non-reductive witness in $\mathrm{PGL}_3(\mathbb{R})$: the cyclic unipotent shear
subgroup generated by $I_3 + E_{0, 1}$ is nontrivial and stabilizes $\mathbb{R} e_0$ without an
invariant complement. -/
theorem exists_nontrivial_not_isReductivePGLSubgroup :
    ∃ (L : Subgroup PGL(3, ℝ)), L ≠ ⊥ ∧ ¬ IsReductivePGLSubgroup 3 ℝ L := by
  let u : GL (Fin 3) ℝ := shearGL (i := (0 : Fin 3)) (j := 1) (by decide)
  have hu_ne_one : Matrix.ProjGenLinGroup.mk u ≠ 1 := fun h ↦ by
    rcases Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h with ⟨c, hc⟩
    have h01 := congrArg (fun g : GL (Fin 3) ℝ ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) 0 1) hc
    simp only [Units.val_mul, Units.val_one, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.mul_diagonal] at h01
    simp [u, shearGL] at h01
  refine ⟨Subgroup.zpowers (Matrix.ProjGenLinGroup.mk u), fun hbot ↦ hu_ne_one ?_, fun hred ↦ ?_⟩
  · exact Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers (Matrix.ProjGenLinGroup.mk u))
  let e₀ : Fin 3 → ℝ := Pi.single 0 1; let e₁ : Fin 3 → ℝ := Pi.single 1 1
  let W : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {e₀}
  have hu_e₀ : u.val.mulVec e₀ = e₀ := by
    ext i; fin_cases i <;> simp [u, shearGL, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hu_inv_e₀ : (u⁻¹ : GL (Fin 3) ℝ).val.mulVec e₀ = e₀ := by
    ext i; fin_cases i <;> simp [u, shearGL, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hpow : ∀ k : ℤ, ((u ^ k : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).mulVec e₀ = e₀ := fun k ↦
    Int.induction_on k (by simp)
      (fun m ih ↦ by rw [zpow_add_one, Units.val_mul, ← Matrix.mulVec_mulVec, hu_e₀, ih])
      (fun m ih ↦ by rw [zpow_sub_one, Units.val_mul, ← Matrix.mulVec_mulVec, hu_inv_e₀, ih])
  have hW_inv : ∀ g : GL (Fin 3) ℝ,
      Matrix.ProjGenLinGroup.mk g ∈ Subgroup.zpowers (Matrix.ProjGenLinGroup.mk u) →
      ∀ v ∈ W, g.val.mulVec v ∈ W := by
    intro g hg v hv
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨k, hk⟩; rw [← map_zpow] at hk
    rcases Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hk with ⟨c, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
    have hce₀ : (Matrix.diagonal fun _ : Fin 3 ↦ (c : ℝ)).mulVec e₀ = (c : ℝ) • e₀ := by
      ext i; fin_cases i <;> simp [e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [Matrix.mulVec_smul, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, ← Matrix.mulVec_mulVec, hce₀, Matrix.mulVec_smul, hpow k, smul_smul]
    exact Submodule.smul_mem W _ (Submodule.subset_span rfl)
  rcases hred W hW_inv with ⟨W', hcompl, hW'_inv⟩
  rcases Submodule.mem_sup.mp (hcompl.sup_eq_top.symm ▸ Submodule.mem_top : e₁ ∈ W ⊔ W') with
    ⟨w, hwW, w', hw'W', hsum⟩
  rcases Submodule.mem_span_singleton.mp hwW with ⟨r, rfl⟩
  have hu_e₁ : u.val.mulVec e₁ = e₀ + e₁ := by
    ext i; fin_cases i <;> simp [u, shearGL, e₀, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdiff : e₀ = u.val.mulVec w' - w' := by
    have heq : r • e₀ + u.val.mulVec w' = e₀ + (r • e₀ + w') := by
      calc r • e₀ + u.val.mulVec w' = u.val.mulVec (r • e₀ + w') := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu_e₀]
        _ = u.val.mulVec e₁ := congrArg u.val.mulVec hsum
        _ = e₀ + e₁ := hu_e₁
        _ = e₀ + (r • e₀ + w') := congrArg (e₀ + ·) hsum.symm
    ext i; have hi := congrFun heq i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
  have he₀_bot : e₀ ∈ W ⊓ W' :=
    ⟨Submodule.subset_span rfl, hdiff ▸ Submodule.sub_mem W'
      (hW'_inv u (Subgroup.mem_zpowers _) w' hw'W') hw'W'⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at he₀_bot
  exact (one_ne_zero (α := ℝ)) (by simpa [e₀] using (congrFun he₀_bot 0).symm)

end ProjectiveLinearSubgroups

/-! ### 4. Algebraic unipotent one-parameter subgroups of $\mathrm{PGL}_n(K)$ -/

section AlgebraicUnipotentOneParamSubgroups

section UnipotentExp
variable {n : ℕ} {K : Type*} [Field K]

/-- Truncated polynomial exponential $\sum_{k = 0}^{n - 1} (k!)^{-1} t^k X^k$ of $X \in M_n(K)$. -/
noncomputable def unipotentExpMatrix (X : Matrix (Fin n) (Fin n) K) (t : K) :
    Matrix (Fin n) (Fin n) K :=
  ∑ k ∈ Finset.range n, ((k.factorial : K)⁻¹ * t ^ k) • X ^ k

lemma unipotentExpMatrix_def (X : Matrix (Fin n) (Fin n) K) (t : K) :
    unipotentExpMatrix X t = ∑ k ∈ Finset.range n, ((k.factorial : K)⁻¹ * t ^ k) • X ^ k := rfl

@[simp, grind =] lemma unipotentExpMatrix_zero_right [NeZero n] (X : Matrix (Fin n) (Fin n) K) :
    unipotentExpMatrix X 0 = 1 := by
  rw [unipotentExpMatrix_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; rw [zero_pow hk0, mul_zero, zero_smul]
  · intro hmem; exact absurd (Finset.mem_range.mpr (NeZero.pos n)) hmem

private lemma unipotentExpMatrix_mul_of_pow_eq_zero [CharZero K]
    {X : Matrix (Fin n) (Fin n) K} (hX : X ^ n = 0) (s t : K) :
    unipotentExpMatrix X s * unipotentExpMatrix X t = unipotentExpMatrix X (s + t) := by
  rw [unipotentExpMatrix_def, unipotentExpMatrix_def, unipotentExpMatrix_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
  let f : ℕ × ℕ → Matrix (Fin n) (Fin n) K := fun p ↦
    (((p.1.factorial : K)⁻¹ * s ^ p.1) * ((p.2.factorial : K)⁻¹ * t ^ p.2)) • X ^ (p.1 + p.2)
  rw [← Finset.sum_product (Finset.range n) (Finset.range n) f]
  let Tset := (Finset.range n ×ˢ Finset.range n).filter fun p : ℕ × ℕ ↦ p.1 + p.2 < n
  have hdrop : ∑ p ∈ Finset.range n ×ˢ Finset.range n, f p = ∑ p ∈ Tset, f p :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ by
      rw [Finset.mem_filter, not_and] at hnot
      dsimp only [f]; rw [pow_eq_zero_of_le (not_lt.mp (hnot hp)) hX, smul_zero]).symm
  rw [hdrop]
  have hbij : ∑ p ∈ Tset, f p = ∑ m ∈ Finset.range n, ∑ p ∈ Finset.antidiagonal m, f p := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ⟨i, j⟩
      simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_antidiagonal]
      exact ⟨fun ⟨⟨_, _⟩, hij⟩ ↦ ⟨i + j, hij, rfl⟩,
        fun ⟨m, hm, hij⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
    · intro m₁ _ m₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
        hne ((Finset.mem_antidiagonal.mp hp₁).symm.trans (Finset.mem_antidiagonal.mp hp₂))
  rw [hbij]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hbinom : ((m.factorial : K)⁻¹ * (s + t) ^ m) =
      ∑ p ∈ Finset.antidiagonal m,
        ((p.1.factorial : K)⁻¹ * s ^ p.1) * ((p.2.factorial : K)⁻¹ * t ^ p.2) := by
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : (Nat.choose m i : K) * (i.factorial : K) * ((m - i).factorial : K) =
        (m.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial him
    have hi_ne : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hmi_ne : ((m - i).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - i))
    have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hchoose : (Nat.choose m i : K) =
        (m.factorial : K) * (i.factorial : K)⁻¹ * ((m - i).factorial : K)⁻¹ := by
      calc (Nat.choose m i : K)
          = (Nat.choose m i : K) * (i.factorial : K) * ((m - i).factorial : K) *
              ((m - i).factorial : K)⁻¹ * (i.factorial : K)⁻¹ := by field_simp [hi_ne, hmi_ne]
        _ = (m.factorial : K) * (i.factorial : K)⁻¹ * ((m - i).factorial : K)⁻¹ := by
              rw [hcast]; ring
    rw [hchoose]; field_simp [hm_ne]
  rw [hbinom, Finset.sum_smul]
  exact Finset.sum_congr rfl fun p hp ↦ by dsimp only [f]; rw [Finset.mem_antidiagonal.mp hp]

lemma single_pow_eq_zero_of_ne (hn : 2 ≤ n) {i j : Fin n} (hne : i ≠ j) :
    (Matrix.single i j (1 : K)) ^ n = 0 :=
  pow_eq_zero_of_le hn (by rw [sq]; exact single_sq_eq_zero hne 1 1)

variable [NeZero n] [CharZero K]

/-- Invertible matrix $\exp(t X) \in \mathrm{GL}_n(K)$ for nilpotent $X$ ($X^n = 0$). -/
noncomputable def glUnipotentExp (X : Matrix (Fin n) (Fin n) K) (hX : X ^ n = 0) (t : K) :
    GL (Fin n) K where
  val := unipotentExpMatrix X t
  inv := unipotentExpMatrix X (-t)
  val_inv := by
    rw [unipotentExpMatrix_mul_of_pow_eq_zero hX, add_neg_cancel, unipotentExpMatrix_zero_right]
  inv_val := by
    rw [unipotentExpMatrix_mul_of_pow_eq_zero hX, neg_add_cancel, unipotentExpMatrix_zero_right]

lemma glUnipotentExp_def (X : Matrix (Fin n) (Fin n) K) (hX : X ^ n = 0) (t : K) :
    (glUnipotentExp X hX t : Matrix (Fin n) (Fin n) K) = unipotentExpMatrix X t := rfl

@[simp, grind =] lemma coe_glUnipotentExp (X : Matrix (Fin n) (Fin n) K) (hX : X ^ n = 0) (t : K) :
    ((glUnipotentExp X hX t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      unipotentExpMatrix X t := rfl

@[simp, grind =] lemma glUnipotentExp_zero (X : Matrix (Fin n) (Fin n) K) (hX : X ^ n = 0) :
    glUnipotentExp X hX 0 = 1 := Units.ext (unipotentExpMatrix_zero_right X)

/-- Multiplicative exponential law $\exp((s + t) X) = \exp(s X) \exp(t X)$ in $\mathrm{GL}_n(K)$. -/
theorem glUnipotentExp_add (X : Matrix (Fin n) (Fin n) K) (hX : X ^ n = 0) (s t : K) :
    glUnipotentExp X hX (s + t) = glUnipotentExp X hX s * glUnipotentExp X hX t :=
  Units.ext (unipotentExpMatrix_mul_of_pow_eq_zero hX s t).symm

/-- Algebraic unipotent one-parameter homomorphism `Multiplicative K →* PGL(n, K)`. -/
noncomputable def pglUnipotentOneParamHom (X : Matrix (Fin n) (Fin n) K) (hX : X ^ n = 0) :
    Multiplicative K →* PGL(n, K) where
  toFun t := Matrix.ProjGenLinGroup.mk (glUnipotentExp X hX (Multiplicative.toAdd t))
  map_one' := by simp [toAdd_one]
  map_mul' s t := by rw [toAdd_mul, glUnipotentExp_add, map_mul]

lemma pglUnipotentOneParamHom_def (X : Matrix (Fin n) (Fin n) K) (hX : X ^ n = 0)
    (t : Multiplicative K) :
    pglUnipotentOneParamHom X hX t =
      Matrix.ProjGenLinGroup.mk (glUnipotentExp X hX (Multiplicative.toAdd t)) := rfl

@[simp, grind =] lemma pglUnipotentOneParamHom_ofAdd (X : Matrix (Fin n) (Fin n) K)
    (hX : X ^ n = 0) (t : K) :
    pglUnipotentOneParamHom X hX (Multiplicative.ofAdd t) =
      Matrix.ProjGenLinGroup.mk (glUnipotentExp X hX t) := rfl

end UnipotentExp

/-- A subgroup $U \le \mathrm{PGL}_n(K)$ over a characteristic-zero field $K$ is a nontrivial
algebraic $K$-unipotent one-parameter subgroup if $U \ne \bot$ and $U$ is the range of
`pglUnipotentOneParamHom X hX` for some $X \in M_n(K)$ with $X^n = 0$. -/
def IsAlgebraicUnipotentOneParamPGL (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (U : Subgroup PGL(n, K)) : Prop :=
  U ≠ ⊥ ∧ ∃ (X : Matrix (Fin n) (Fin n) K) (hX : X ^ n = 0),
    U = (pglUnipotentOneParamHom X hX).range

lemma isAlgebraicUnipotentOneParamPGL_def (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (U : Subgroup PGL(n, K)) :
    IsAlgebraicUnipotentOneParamPGL n K U =
      (U ≠ ⊥ ∧ ∃ (X : Matrix (Fin n) (Fin n) K) (hX : X ^ n = 0),
        U = (pglUnipotentOneParamHom X hX).range) := rfl

@[simp, grind =] lemma isAlgebraicUnipotentOneParamPGL_iff {n : ℕ} [NeZero n] {K : Type*} [Field K]
    [CharZero K] {U : Subgroup PGL(n, K)} :
    IsAlgebraicUnipotentOneParamPGL n K U ↔
      U ≠ ⊥ ∧ ∃ (X : Matrix (Fin n) (Fin n) K) (hX : X ^ n = 0),
        U = (pglUnipotentOneParamHom X hX).range := Iff.rfl

/-- Conjugation by any $g \in \mathrm{PGL}_n(K)$ preserves `IsAlgebraicUnipotentOneParamPGL`. -/
theorem IsAlgebraicUnipotentOneParamPGL.map_conj {n : ℕ} [NeZero n] {K : Type*} [Field K]
    [CharZero K] {U : Subgroup PGL(n, K)} (hU : IsAlgebraicUnipotentOneParamPGL n K U)
    (g : PGL(n, K)) :
    IsAlgebraicUnipotentOneParamPGL n K (Subgroup.map (MulAut.conj g).toMonoidHom U) := by
  rw [isAlgebraicUnipotentOneParamPGL_iff] at hU ⊢
  rcases hU with ⟨hne_bot, X, hX, rfl⟩
  obtain ⟨G, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  have hconj_pow : ∀ k : ℕ, (G.val * X * (G⁻¹ : GL (Fin n) K).val) ^ k =
      G.val * X ^ k * (G⁻¹ : GL (Fin n) K).val := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc G.val * X ^ m * (G⁻¹ : GL (Fin n) K).val * (G.val * X * (G⁻¹ : GL (Fin n) K).val)
          = G.val * X ^ m * ((G⁻¹ : GL (Fin n) K).val * G.val) * X * (G⁻¹ : GL (Fin n) K).val := by
              simp only [Matrix.mul_assoc]
        _ = G.val * (X ^ m * X) * (G⁻¹ : GL (Fin n) K).val := by
              rw [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc G.val]
  have hGX : (G.val * X * (G⁻¹ : GL (Fin n) K).val) ^ n = 0 := by
    rw [hconj_pow n, hX, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨fun hbot ↦ hne_bot (eq_bot_iff.mpr fun x hx ↦ ?_),
    G.val * X * (G⁻¹ : GL (Fin n) K).val, hGX, ?_⟩
  · have hmem : (MulAut.conj (Matrix.ProjGenLinGroup.mk G)) x ∈
        Subgroup.map (MulAut.conj (Matrix.ProjGenLinGroup.mk G)).toMonoidHom
          (pglUnipotentOneParamHom X hX).range := ⟨x, hx, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr ((MulAut.conj _).injective (hmem.trans (map_one _).symm))
  · have hconj_hom : ∀ t : Multiplicative K,
        Matrix.ProjGenLinGroup.mk G * pglUnipotentOneParamHom X hX t *
          (Matrix.ProjGenLinGroup.mk G)⁻¹ =
        pglUnipotentOneParamHom (G.val * X * (G⁻¹ : GL (Fin n) K).val) hGX t := fun t ↦ by
      rw [pglUnipotentOneParamHom_def, pglUnipotentOneParamHom_def, ← map_inv, ← map_mul,
        ← map_mul]
      refine congrArg Matrix.ProjGenLinGroup.mk (Units.ext ?_)
      simp only [Units.val_mul, coe_glUnipotentExp, unipotentExpMatrix_def,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hconj_pow k, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    ext y
    simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (hconj_hom t).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨pglUnipotentOneParamHom X hX t, ⟨t, rfl⟩, hconj_hom t⟩

/-- For $n \ge 2$, characteristic-zero field $K$, and distinct $i \ne j$, the elementary root
subgroup generated by $E_{i, j}$ satisfies `IsAlgebraicUnipotentOneParamPGL`. -/
theorem isAlgebraicUnipotentOneParamPGL_single_of_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (K : Type*) [Field K] [CharZero K] {i j : Fin n} (hne : i ≠ j) :
    IsAlgebraicUnipotentOneParamPGL n K
      (pglUnipotentOneParamHom (Matrix.single i j (1 : K))
        (single_pow_eq_zero_of_ne hn hne)).range := by
  let E : Matrix (Fin n) (Fin n) K := Matrix.single i j 1
  have hsq : E ^ 2 = 0 := by rw [sq]; exact single_sq_eq_zero hne 1 1
  refine ⟨fun hbot ↦ ?_, E, single_pow_eq_zero_of_ne hn hne, rfl⟩
  have hmem : pglUnipotentOneParamHom E (single_pow_eq_zero_of_ne hn hne)
      (Multiplicative.ofAdd (1 : K)) ∈ (⊥ : Subgroup PGL(n, K)) :=
    hbot ▸ ⟨Multiplicative.ofAdd 1, rfl⟩
  rw [Subgroup.mem_bot, pglUnipotentOneParamHom_ofAdd] at hmem
  rcases Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hmem.symm with ⟨c, hc⟩
  have hij := congrArg (fun g : GL (Fin n) K ↦ (g : Matrix (Fin n) (Fin n) K) i j) hc
  have hexp1 : unipotentExpMatrix E 1 = 1 + E := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    rw [unipotentExpMatrix_def]
    have hsplit : Finset.range (m + 2) = insert 0 (insert 1 (Finset.Ico 2 (m + 2))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_eq_zero fun k hk ↦ by
        rw [pow_eq_zero_of_le (Finset.mem_Ico.mp hk).1 hsq, smul_zero],
      add_zero]
    simp
  have hlhs : ((1 * Matrix.GeneralLinearGroup.scalar (Fin n) c : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) i j = 0 := by
    rw [one_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    exact Matrix.diagonal_apply_ne _ hne
  have hrhs : (glUnipotentExp E (single_pow_eq_zero_of_ne hn hne) 1 :
      Matrix (Fin n) (Fin n) K) i j = 1 := by
    rw [coe_glUnipotentExp, hexp1]; simp [E, hne]
  rw [hlhs, hrhs] at hij; exact zero_ne_one hij

/-- For every $n \ge 1$, the trivial subgroup $\bot$ is not an algebraic unipotent subgroup. -/
theorem not_isAlgebraicUnipotentOneParamPGL_bot (n : ℕ) [NeZero n] (K : Type*) [Field K]
    [CharZero K] : ¬ IsAlgebraicUnipotentOneParamPGL n K ⊥ := fun h ↦ h.1 rfl

end AlgebraicUnipotentOneParamSubgroups

/-! ### 5. Number-field places, $S$-arithmetic $\mathrm{PGL}_n(F_S)$, and lattices -/

section SArithmeticProjectiveLinearGroups

open NumberField IsDedekindDomain

/-- Place of a number field $F$: either an archimedean place or a height-one prime ideal. -/
def NumberFieldPlace (F : Type*) [Field F] : Type _ :=
  InfinitePlace F ⊕ HeightOneSpectrum (RingOfIntegers F)

lemma numberFieldPlace_def (F : Type*) [Field F] :
    NumberFieldPlace F = (InfinitePlace F ⊕ HeightOneSpectrum (RingOfIntegers F)) := rfl

/-- Subset of finite places `HeightOneSpectrum (RingOfIntegers F)` lying inside $S$. -/
def finitePlacesOf {F : Type*} [Field F] (S : Set (NumberFieldPlace F)) :
    Set (HeightOneSpectrum (RingOfIntegers F)) := {p | Sum.inr p ∈ S}

lemma finitePlacesOf_def {F : Type*} [Field F] (S : Set (NumberFieldPlace F)) :
    finitePlacesOf S = {p | Sum.inr p ∈ S} := rfl

@[simp, grind =] lemma mem_finitePlacesOf_iff {F : Type*} [Field F]
    {S : Set (NumberFieldPlace F)} {p : HeightOneSpectrum (RingOfIntegers F)} :
    p ∈ finitePlacesOf S ↔ Sum.inr p ∈ S := Iff.rfl

section LocalCompletions
variable (F : Type*) [Field F] [NumberField F]

/-- Local completion $F_v$ of a number field $F$ at a place $v$. -/
def NumberFieldCompletion : NumberFieldPlace F → Type _
  | .inl w => w.Completion
  | .inr p => p.adicCompletion F

lemma numberFieldCompletion_def (v : NumberFieldPlace F) :
    NumberFieldCompletion F v =
      match v with | .inl w => w.Completion | .inr p => p.adicCompletion F := rfl

@[simp, grind =] lemma numberFieldCompletion_inl (w : InfinitePlace F) :
    NumberFieldCompletion F (.inl w) = w.Completion := rfl

@[simp, grind =] lemma numberFieldCompletion_inr (p : HeightOneSpectrum (RingOfIntegers F)) :
    NumberFieldCompletion F (.inr p) = p.adicCompletion F := rfl

/-- Field structure on `NumberFieldCompletion F v`. -/
noncomputable instance instFieldNumberFieldCompletion (v : NumberFieldPlace F) :
    Field (NumberFieldCompletion F v) := by
  cases v with
  | inl w => exact inferInstanceAs (Field w.Completion)
  | inr p => exact inferInstanceAs (Field (p.adicCompletion F))

/-- Topology on `NumberFieldCompletion F v`. -/
noncomputable instance instTopologicalSpaceNumberFieldCompletion (v : NumberFieldPlace F) :
    TopologicalSpace (NumberFieldCompletion F v) := by
  cases v with
  | inl w => exact inferInstanceAs (TopologicalSpace w.Completion)
  | inr p => exact inferInstanceAs (TopologicalSpace (p.adicCompletion F))

/-- Topological ring structure on `NumberFieldCompletion F v`. -/
instance instIsTopologicalRingNumberFieldCompletion (v : NumberFieldPlace F) :
    IsTopologicalRing (NumberFieldCompletion F v) := by
  cases v with
  | inl w => exact inferInstanceAs (IsTopologicalRing w.Completion)
  | inr p => exact inferInstanceAs (IsTopologicalRing (p.adicCompletion F))

/-- Hausdorff separation on `NumberFieldCompletion F v`. -/
instance instT2SpaceNumberFieldCompletion (v : NumberFieldPlace F) :
    T2Space (NumberFieldCompletion F v) := by
  cases v with
  | inl w => exact inferInstanceAs (T2Space w.Completion)
  | inr p => exact inferInstanceAs (T2Space (p.adicCompletion F))

/-- Local compactness of `NumberFieldCompletion F v`. -/
instance instLocallyCompactSpaceNumberFieldCompletion (v : NumberFieldPlace F) :
    LocallyCompactSpace (NumberFieldCompletion F v) := by
  cases v with
  | inl w => exact inferInstanceAs (LocallyCompactSpace w.Completion)
  | inr p =>
    have : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
      Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    exact inferInstanceAs (LocallyCompactSpace (p.adicCompletion F))

/-- Second countability of `NumberFieldCompletion F v`. -/
instance instSecondCountableTopologyNumberFieldCompletion (v : NumberFieldPlace F) :
    SecondCountableTopology (NumberFieldCompletion F v) := by
  cases v with
  | inl w =>
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w).isUniformInducing.isInducing
      |>.secondCountableTopology
  | inr p =>
    have : Finite (RingOfIntegers F ⧸ p.asIdeal) :=
      Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
    exact inferInstanceAs (SecondCountableTopology (p.adicCompletion F))

/-- Diagonal field embedding $F \to+* F_v$ into the local completion at $v$. -/
noncomputable def toNumberFieldCompletion :
    (v : NumberFieldPlace F) → F →+* NumberFieldCompletion F v
  | .inl w => algebraMap F w.Completion
  | .inr p => algebraMap F (p.adicCompletion F)

lemma toNumberFieldCompletion_def (v : NumberFieldPlace F) :
    toNumberFieldCompletion F v =
      match v with
      | .inl w => algebraMap F w.Completion
      | .inr p => algebraMap F (p.adicCompletion F) := rfl

@[simp, grind =] lemma toNumberFieldCompletion_inl (w : InfinitePlace F) :
    toNumberFieldCompletion F (.inl w) = algebraMap F w.Completion := rfl

@[simp, grind =] lemma toNumberFieldCompletion_inr (p : HeightOneSpectrum (RingOfIntegers F)) :
    toNumberFieldCompletion F (.inr p) = algebraMap F (p.adicCompletion F) := rfl

/-- Every local completion $F_v$ of a number field $F$ has characteristic zero. -/
instance instCharZeroNumberFieldCompletion (v : NumberFieldPlace F) :
    CharZero (NumberFieldCompletion F v) :=
  ⟨fun _ _ hm ↦ Nat.cast_injective (R := F) <| (toNumberFieldCompletion F v).injective <| by
    simpa only [map_natCast] using hm⟩

end LocalCompletions

section SArithmeticGroup
variable (n : ℕ) (F : Type*) [Field F] [NumberField F] (S : Finset (NumberFieldPlace F))

/-- Finite-product $S$-arithmetic projective general linear group $\mathrm{PGL}_n(F_S)$. -/
def SArithmeticPGL : Type _ := ∀ v : S, PGL(n, NumberFieldCompletion F v.val)

lemma sArithmeticPGL_def :
    SArithmeticPGL n F S = ∀ v : S, PGL(n, NumberFieldCompletion F v.val) := rfl

/-- Pointwise group structure on `SArithmeticPGL n F S`. -/
noncomputable instance instGroupSArithmeticPGL : Group (SArithmeticPGL n F S) :=
  inferInstanceAs (Group (∀ v : S, PGL(n, NumberFieldCompletion F v.val)))

/-- Product topology on `SArithmeticPGL n F S`. -/
noncomputable instance instTopologicalSpaceSArithmeticPGL :
    TopologicalSpace (SArithmeticPGL n F S) :=
  inferInstanceAs (TopologicalSpace (∀ v : S, PGL(n, NumberFieldCompletion F v.val)))

/-- Topological group structure on `SArithmeticPGL n F S`. -/
instance instIsTopologicalGroupSArithmeticPGL : IsTopologicalGroup (SArithmeticPGL n F S) :=
  inferInstanceAs (IsTopologicalGroup (∀ v : S, PGL(n, NumberFieldCompletion F v.val)))

/-- Hausdorff separation on `SArithmeticPGL n F S`. -/
instance instT2SpaceSArithmeticPGL : T2Space (SArithmeticPGL n F S) :=
  inferInstanceAs (T2Space (∀ v : S, PGL(n, NumberFieldCompletion F v.val)))

/-- Local compactness of `SArithmeticPGL n F S`. -/
instance instLocallyCompactSpaceSArithmeticPGL : LocallyCompactSpace (SArithmeticPGL n F S) :=
  inferInstanceAs (LocallyCompactSpace (∀ v : S, PGL(n, NumberFieldCompletion F v.val)))

/-- Second countability of `SArithmeticPGL n F S`. -/
instance instSecondCountableTopologySArithmeticPGL :
    SecondCountableTopology (SArithmeticPGL n F S) :=
  inferInstanceAs (SecondCountableTopology (∀ v : S, PGL(n, NumberFieldCompletion F v.val)))

/-- Diagonal homomorphism $\mathrm{PGL}_n(F) \to^* \mathrm{PGL}_n(F_S)$. -/
noncomputable def globalToSArithmeticPGLHom : PGL(n, F) →* SArithmeticPGL n F S :=
  MonoidHom.pi fun v : S ↦ Matrix.ProjGenLinGroup.map (n := Fin n) (toNumberFieldCompletion F v.val)

lemma globalToSArithmeticPGLHom_def :
    globalToSArithmeticPGLHom n F S =
      MonoidHom.pi fun v : S ↦
        Matrix.ProjGenLinGroup.map (n := Fin n) (toNumberFieldCompletion F v.val) := rfl

@[simp, grind =] lemma globalToSArithmeticPGLHom_apply (g : PGL(n, F)) (v : S) :
    globalToSArithmeticPGLHom n F S g v =
      Matrix.ProjGenLinGroup.map (n := Fin n) (toNumberFieldCompletion F v.val) g := rfl

/-- Canonical diagonal embedding $\mathrm{PGL}_n(\mathcal{O}_{F, S}) \to^* \mathrm{PGL}_n(F_S)$. -/
noncomputable def sIntegralPGLToSArithmeticHom :
    PGL(n, (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F) →* SArithmeticPGL n F S :=
  (globalToSArithmeticPGLHom n F S).comp
    (Matrix.ProjGenLinGroup.map (n := Fin n)
      ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype)

lemma sIntegralPGLToSArithmeticHom_def :
    sIntegralPGLToSArithmeticHom n F S =
      (globalToSArithmeticPGLHom n F S).comp
        (Matrix.ProjGenLinGroup.map (n := Fin n)
          ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype) := rfl

@[simp, grind =] lemma sIntegralPGLToSArithmeticHom_apply
    (γ : PGL(n, (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F)) :
    sIntegralPGLToSArithmeticHom n F S γ =
      globalToSArithmeticPGLHom n F S
        (Matrix.ProjGenLinGroup.map (n := Fin n)
          ((finitePlacesOf (S : Set (NumberFieldPlace F))).integer F).subtype γ) := rfl

/-- Canonical $S$-integral subgroup $\mathrm{PGL}_n(\mathcal{O}_{F, S}) \le \mathrm{PGL}_n(F_S)$. -/
noncomputable def sIntegralPGLSubgroup : Subgroup (SArithmeticPGL n F S) :=
  (sIntegralPGLToSArithmeticHom n F S).range

lemma sIntegralPGLSubgroup_def :
    sIntegralPGLSubgroup n F S = (sIntegralPGLToSArithmeticHom n F S).range := rfl

end SArithmeticGroup

section SArithmeticMaps
variable {n : ℕ} {F : Type*} [Field F] [NumberField F] {S : Finset (NumberFieldPlace F)}

@[simp, grind =] lemma mem_sIntegralPGLSubgroup_iff {g : SArithmeticPGL n F S} :
    g ∈ sIntegralPGLSubgroup n F S ↔
      ∃ γ : PGL(n, (finitePlacesOf (S : Set (NumberFieldPlace F))).integer F),
        sIntegralPGLToSArithmeticHom n F S γ = g := Iff.rfl

/-- Coordinate evaluation $g \mapsto g_v$ on `SArithmeticPGL n F S`. -/
noncomputable def sArithmeticCoordHom (v : S) :
    SArithmeticPGL n F S →* PGL(n, NumberFieldCompletion F v.val) :=
  Pi.evalMonoidHom (fun w : S ↦ PGL(n, NumberFieldCompletion F w.val)) v

lemma sArithmeticCoordHom_def (v : S) (g : SArithmeticPGL n F S) :
    sArithmeticCoordHom v g = g v := rfl

@[simp, grind =] lemma sArithmeticCoordHom_apply (v : S) (g : SArithmeticPGL n F S) :
    sArithmeticCoordHom v g = g v := rfl

@[ext] lemma SArithmeticPGL.ext {g₁ g₂ : SArithmeticPGL n F S}
    (h : ∀ v : S, sArithmeticCoordHom v g₁ = sArithmeticCoordHom v g₂) : g₁ = g₂ := funext h

/-- Continuity of coordinate projection `sArithmeticCoordHom v`. -/
theorem continuous_sArithmeticCoordHom (v : S) :
    Continuous (sArithmeticCoordHom (n := n) v) := continuous_apply v

/-- Single-place factor inclusion $\mathrm{PGL}_n(F_v) \hookrightarrow \mathrm{PGL}_n(F_S)$. -/
noncomputable def sArithmeticSinglePlaceHom (v : S) :
    PGL(n, NumberFieldCompletion F v.val) →* SArithmeticPGL n F S := by
  classical exact MonoidHom.pi fun w : S ↦ if h : w = v then h ▸ MonoidHom.id _ else 1

lemma sArithmeticSinglePlaceHom_def (v : S) :
    sArithmeticSinglePlaceHom (n := n) v =
      by classical exact MonoidHom.pi fun w : S ↦ if h : w = v then h ▸ MonoidHom.id _ else 1 := rfl

private lemma sArithmeticCoordHom_singlePlace_eq (v w : S)
    (x : PGL(n, NumberFieldCompletion F v.val)) :
    sArithmeticCoordHom w (sArithmeticSinglePlaceHom v x) =
      ((by classical exact if h : w = v then h ▸ MonoidHom.id _ else 1 :
        PGL(n, NumberFieldCompletion F v.val) →* PGL(n, NumberFieldCompletion F w.val)) x) := rfl

lemma sArithmeticCoordHom_singlePlace_same (v : S) (x : PGL(n, NumberFieldCompletion F v.val)) :
    sArithmeticCoordHom v (sArithmeticSinglePlaceHom v x) = x := by
  rw [sArithmeticCoordHom_singlePlace_eq]; simp

@[simp, grind =] lemma sArithmeticSinglePlaceHom_apply_same (v : S)
    (x : PGL(n, NumberFieldCompletion F v.val)) :
    sArithmeticSinglePlaceHom v x v = x := sArithmeticCoordHom_singlePlace_same v x

lemma sArithmeticCoordHom_singlePlace_of_ne {v w : S} (hvw : w ≠ v)
    (x : PGL(n, NumberFieldCompletion F v.val)) :
    sArithmeticCoordHom w (sArithmeticSinglePlaceHom v x) = 1 := by
  rw [sArithmeticCoordHom_singlePlace_eq]; simp [hvw]

/-- Continuity of the single-place factor inclusion `sArithmeticSinglePlaceHom v`. -/
theorem continuous_sArithmeticSinglePlaceHom (v : S) :
    Continuous (sArithmeticSinglePlaceHom (n := n) v) := by
  refine continuous_pi fun w ↦ ?_
  by_cases hw : w = v
  · subst hw; exact continuous_id.congr fun x ↦ (sArithmeticCoordHom_singlePlace_same w x).symm
  · exact continuous_const.congr fun x ↦ (sArithmeticCoordHom_singlePlace_of_ne hw x).symm

/-- Single-place special linear homomorphism $\mathrm{SL}_n(F_v) \to^* \mathrm{PGL}_n(F_S)$. -/
noncomputable def sArithmeticSpecialLinearPlaceHom (v : S) :
    Matrix.SpecialLinearGroup (Fin n) (NumberFieldCompletion F v.val) →* SArithmeticPGL n F S :=
  (sArithmeticSinglePlaceHom v).comp Matrix.SpecialLinearGroup.toPGL

lemma sArithmeticSpecialLinearPlaceHom_def (v : S) :
    sArithmeticSpecialLinearPlaceHom (n := n) v =
      (sArithmeticSinglePlaceHom v).comp Matrix.SpecialLinearGroup.toPGL := rfl

@[simp, grind =] lemma sArithmeticSpecialLinearPlaceHom_apply (v : S)
    (g : Matrix.SpecialLinearGroup (Fin n) (NumberFieldCompletion F v.val)) :
    sArithmeticSpecialLinearPlaceHom v g =
      sArithmeticSinglePlaceHom v (Matrix.SpecialLinearGroup.toPGL g) := rfl

/-- Continuity of `sArithmeticSpecialLinearPlaceHom v`. -/
theorem continuous_sArithmeticSpecialLinearPlaceHom (v : S) :
    Continuous (sArithmeticSpecialLinearPlaceHom (n := n) v) :=
  (continuous_sArithmeticSinglePlaceHom v).comp continuous_specialLinearGroup_toPGL

/-- Nontriviality of `SArithmeticPGL n F S` for $n \ge 2$ over any nonempty place set $S$. -/
theorem nontrivial_sArithmeticPGL (hn : 2 ≤ n) (hS : S.Nonempty) :
    Nontrivial (SArithmeticPGL n F S) := by
  rcases hS with ⟨v, hv⟩
  obtain ⟨x, y, hxy⟩ := nontrivial_projGenLinGroup hn (NumberFieldCompletion F v)
  refine ⟨sArithmeticSinglePlaceHom ⟨v, hv⟩ x, sArithmeticSinglePlaceHom ⟨v, hv⟩ y, fun h ↦ hxy ?_⟩
  have hc := congrArg (sArithmeticCoordHom ⟨v, hv⟩) h
  rwa [sArithmeticCoordHom_singlePlace_same, sArithmeticCoordHom_singlePlace_same] at hc

end SArithmeticMaps

/-- Image subgroup of $\mathrm{SL}_n(F_v)$ inside $\mathrm{PGL}_n(F_S)$ at a place $v \in S$. -/
noncomputable def sArithmeticSpecialLinearPlaceSubgroup (n : ℕ) {F : Type*} [Field F]
    [NumberField F] {S : Finset (NumberFieldPlace F)} (v : S) :
    Subgroup (SArithmeticPGL n F S) :=
  (sArithmeticSpecialLinearPlaceHom (n := n) v).range

lemma sArithmeticSpecialLinearPlaceSubgroup_def (n : ℕ) {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)} (v : S) :
    sArithmeticSpecialLinearPlaceSubgroup n v =
      (sArithmeticSpecialLinearPlaceHom (n := n) v).range := rfl

@[simp, grind =] lemma mem_sArithmeticSpecialLinearPlaceSubgroup_iff {n : ℕ} {F : Type*} [Field F]
    [NumberField F] {S : Finset (NumberFieldPlace F)} {v : S} {g : SArithmeticPGL n F S} :
    g ∈ sArithmeticSpecialLinearPlaceSubgroup n v ↔
      ∃ s : Matrix.SpecialLinearGroup (Fin n) (NumberFieldCompletion F v.val),
        sArithmeticSpecialLinearPlaceHom v s = g := Iff.rfl

/-- Predicate asserting that $\Gamma_S \le \mathrm{PGL}_n(F_S)$ is an $S$-arithmetic congruence
lattice: $S$ contains all archimedean places of $F$, $\Gamma_S$ is a finite-covolume measure
lattice with respect to a Borel Haar measure on $\mathrm{PGL}_n(F_S)$, and $\Gamma_S$ is
commensurable with `sIntegralPGLSubgroup n F S`. -/
def IsSArithmeticLatticePGL (n : ℕ) {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)} (Γ_S : Subgroup (SArithmeticPGL n F S)) : Prop :=
  (∀ w : InfinitePlace F, Sum.inl w ∈ S) ∧
  (∃ (μ : @Measure (SArithmeticPGL n F S) (borel (SArithmeticPGL n F S))),
    @Measure.IsHaarMeasure _ _ _ (borel _) μ ∧
    @Subgroup.IsMeasureLattice _ _ _ (borel _) Γ_S μ) ∧
  Subgroup.Commensurable Γ_S (sIntegralPGLSubgroup n F S)

lemma isSArithmeticLatticePGL_def (n : ℕ) {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)} (Γ_S : Subgroup (SArithmeticPGL n F S)) :
    IsSArithmeticLatticePGL n Γ_S =
      ((∀ w : InfinitePlace F, Sum.inl w ∈ S) ∧
      (∃ (μ : @Measure (SArithmeticPGL n F S) (borel (SArithmeticPGL n F S))),
        @Measure.IsHaarMeasure _ _ _ (borel _) μ ∧
        @Subgroup.IsMeasureLattice _ _ _ (borel _) Γ_S μ) ∧
      Subgroup.Commensurable Γ_S (sIntegralPGLSubgroup n F S)) := rfl

@[simp, grind =] lemma isSArithmeticLatticePGL_iff {n : ℕ} {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)} {Γ_S : Subgroup (SArithmeticPGL n F S)} :
    IsSArithmeticLatticePGL n Γ_S ↔
      (∀ w : InfinitePlace F, Sum.inl w ∈ S) ∧
      (∃ (μ : @Measure (SArithmeticPGL n F S) (borel (SArithmeticPGL n F S))),
        @Measure.IsHaarMeasure _ _ _ (borel _) μ ∧
        @Subgroup.IsMeasureLattice _ _ _ (borel _) Γ_S μ) ∧
      Subgroup.Commensurable Γ_S (sIntegralPGLSubgroup n F S) := Iff.rfl

theorem IsSArithmeticLatticePGL.discreteTopology {n : ℕ} {F : Type*} [Field F] [NumberField F]
    {S : Finset (NumberFieldPlace F)} {Γ_S : Subgroup (SArithmeticPGL n F S)}
    (hΓ : IsSArithmeticLatticePGL n Γ_S) : DiscreteTopology Γ_S := by
  let _ : MeasurableSpace (SArithmeticPGL n F S) := borel _
  rcases hΓ.2.1 with ⟨_, _, hlat⟩; exact hlat.discreteTopology

/-- Whenever $S$ contains all archimedean places of $F$ and `sIntegralPGLSubgroup n F S` is a
finite-covolume measure lattice with respect to a Borel Haar measure on `SArithmeticPGL n F S`,
it satisfies `IsSArithmeticLatticePGL`. -/
theorem isSArithmeticLatticePGL_sIntegralPGLSubgroup_of_isMeasureLattice {n : ℕ} {F : Type*}
    [Field F] [NumberField F] {S : Finset (NumberFieldPlace F)}
    [MeasurableSpace (SArithmeticPGL n F S)] [BorelSpace (SArithmeticPGL n F S)]
    {μ : Measure (SArithmeticPGL n F S)} [μ.IsHaarMeasure]
    (hS : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    (hlat : (sIntegralPGLSubgroup n F S).IsMeasureLattice μ) :
    IsSArithmeticLatticePGL n (sIntegralPGLSubgroup n F S) := by
  refine ⟨hS, ?_, Subgroup.Commensurable.refl _⟩
  cases BorelSpace.measurable_eq (α := SArithmeticPGL n F S)
  exact ⟨μ, inferInstance, hlat⟩

/-- Non-tautology witness: for $S = \emptyset$ over $\mathbb{Q}$, $S$ omits the real archimedean
place of $\mathbb{Q}$, so no subgroup of `SArithmeticPGL 3 ℚ ∅` satisfies
`IsSArithmeticLatticePGL`. -/
theorem not_isSArithmeticLatticePGL_empty (Γ₀ : Subgroup (SArithmeticPGL 3 ℚ ∅)) :
    ¬ IsSArithmeticLatticePGL 3 Γ₀ := fun h ↦ by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
  exact Finset.notMem_empty _ (h.1 w)

end SArithmeticProjectiveLinearGroups

/-! ### 6. Open Furstenberg–Katok–Spatzier–Margulis conjecture ((under standard Lean axioms) `Prop`)
-/

section OpenConjecture

/-- The **Furstenberg–Katok–Spatzier–Margulis higher-rank diagonal measure rigidity conjecture**
(open in general): for every $n \ge 3$, every maximal $\mathbb{R}$-split torus
$H \le \mathrm{PGL}_n(\mathbb{R})$, and every $H$-ergodic (in particular $H$-invariant) Borel
probability measure $\mu$ on $\mathrm{PGL}_n(\mathbb{R}) / \mathrm{PGL}_n(\mathbb{Z})$ (without
requiring positive Kolmogorov–Sinai entropy), $\mu$ is a homogeneous probability measure.

This is an open conjecture and is stated strictly as a (under standard Lean axioms) `Prop`
predicate.
-/
def HigherRankDiagonalRigidityConjecture : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (H : Subgroup PGL(n, ℝ)), IsMaximalSplitTorusPGL n ℝ H →
      ∀ (instM : MeasurableSpace (PGL(n, ℝ) ⧸ pglIntSubgroup n)),
        @BorelSpace (PGL(n, ℝ) ⧸ pglIntSubgroup n) _ instM →
        ∀ (μ : @Measure (PGL(n, ℝ) ⧸ pglIntSubgroup n) instM),
          @IsProbabilityMeasure _ instM μ →
          @ErgodicSMul H (PGL(n, ℝ) ⧸ pglIntSubgroup n) _ instM μ →
          @IsHomogeneousProbabilityMeasure PGL(n, ℝ) _ _ (pglIntSubgroup n) instM μ

lemma higherRankDiagonalRigidityConjecture_def :
    HigherRankDiagonalRigidityConjecture =
      (∀ (n : ℕ), 3 ≤ n →
        ∀ (H : Subgroup PGL(n, ℝ)), IsMaximalSplitTorusPGL n ℝ H →
          ∀ (instM : MeasurableSpace (PGL(n, ℝ) ⧸ pglIntSubgroup n)),
            @BorelSpace (PGL(n, ℝ) ⧸ pglIntSubgroup n) _ instM →
            ∀ (μ : @Measure (PGL(n, ℝ) ⧸ pglIntSubgroup n) instM),
              @IsProbabilityMeasure _ instM μ →
              @ErgodicSMul H (PGL(n, ℝ) ⧸ pglIntSubgroup n) _ instM μ →
              @IsHomogeneousProbabilityMeasure PGL(n, ℝ) _ _ (pglIntSubgroup n) instM μ) := rfl

@[simp, grind =] lemma higherRankDiagonalRigidityConjecture_iff :
    HigherRankDiagonalRigidityConjecture ↔
      ∀ (n : ℕ), 3 ≤ n →
        ∀ (H : Subgroup PGL(n, ℝ)), IsMaximalSplitTorusPGL n ℝ H →
          ∀ (instM : MeasurableSpace (PGL(n, ℝ) ⧸ pglIntSubgroup n)),
            @BorelSpace (PGL(n, ℝ) ⧸ pglIntSubgroup n) _ instM →
            ∀ (μ : @Measure (PGL(n, ℝ) ⧸ pglIntSubgroup n) instM),
              @IsProbabilityMeasure _ instM μ →
              @ErgodicSMul H (PGL(n, ℝ) ⧸ pglIntSubgroup n) _ instM μ →
              @IsHomogeneousProbabilityMeasure PGL(n, ℝ) _ _ (pglIntSubgroup n) instM μ := Iff.rfl

/-- Conditional specialization of `HigherRankDiagonalRigidityConjecture` to `pglDiagonalTorus n ℝ`
for any $n \ge 3$. -/
theorem isHomogeneous_pglDiagonalTorus_of_higherRankDiagonalRigidityConjecture
    (hFKSM : HigherRankDiagonalRigidityConjecture) {n : ℕ} (hn3 : 3 ≤ n)
    [MeasurableSpace (PGL(n, ℝ) ⧸ pglIntSubgroup n)]
    [BorelSpace (PGL(n, ℝ) ⧸ pglIntSubgroup n)]
    (μ : Measure (PGL(n, ℝ) ⧸ pglIntSubgroup n)) [IsProbabilityMeasure μ]
    [ErgodicSMul (pglDiagonalTorus n ℝ) (PGL(n, ℝ) ⧸ pglIntSubgroup n) μ] :
    IsHomogeneousProbabilityMeasure (pglIntSubgroup n) μ :=
  hFKSM n hn3 (pglDiagonalTorus n ℝ) (isMaximalSplitTorusPGL_pglDiagonalTorus n ℝ)
    inferInstance inferInstance μ inferInstance inferInstance

end OpenConjecture

end Dynamics
