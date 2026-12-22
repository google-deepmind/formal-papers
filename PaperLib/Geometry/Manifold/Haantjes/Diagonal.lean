module

public import PaperLib.Geometry.Manifold.Haantjes.Torsion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Diagonal Haantjes Operators and Integrable Frames

This module develops coordinate, natural, and integrable frames on smooth manifolds, establishes
that operator fields diagonalizable in commuting or integrable frames with smooth eigenvalues are
Haantjes operators, defines global diagonal operators on model spaces, and exhibits a sharpness
witness on `ℝ²` that is Haantjes without being Nijenhuis under standard Lean axioms.

## Main declarations

* `Haantjes.AreEquivalentFramesOn`, `Haantjes.IsNaturalFrameOn`, `Haantjes.IsIntegrableFrameOn`:
  frame equivalence, coordinate frames induced by partial diffeomorphisms, and integrable frames.
* `Haantjes.isHaantjesOperatorOn_of_diagonal_commutingFrame`,
  `Haantjes.isHaantjesOperatorOn_of_diagonal_integrableFrame`: vanishing of Haantjes torsion for
  diagonalizable operators in commuting or integrable frames.
* `Haantjes.coordVectorField`, `Haantjes.isNaturalFrameOn_univ_coordVectorField`,
  `Haantjes.diagonalOperator`, `Haantjes.isHaantjesOperator_diagonalOperator`: global coordinate
  frames and diagonal operator fields on model vector spaces.
* `Haantjes.exists_isHaantjesOperator_not_isNijenhuisOperator`: diagonal `diag(x₁, 0)` witness on
  `ℝ²` proving that Haantjes operators strictly generalize Nijenhuis operators.

## Source correspondence

* Nijenhuis, A. (1951), "$X_{n-1}$-forming sets of eigenvectors", *Indagationes Mathematicae*
  **13**, 200–212; Haantjes, J. (1955), "On $X_m$-forming sets of eigenvectors",
  *Indagationes Mathematicae* **17**, 158–162: `thm:haantjes-diagonal-commuting`,
  `thm:haantjes-diagonal-sharpness`.
* Tempesta, P. and Tondo, G. (2021), "Haantjes algebras and diagonalization", *Journal of
  Geometry and Physics* **160**, 103968: `def:haantjes-diagonal-frames`.

## References

* Ondřej Kubů, Piergiulio Tempesta, *Stäckel and Eisenhart lifts, Haantjes geometry and
  Gravitation*, arXiv:2509.19950 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff

namespace Haantjes

section FramesAndDiagonal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem contMDiff_cutoff_mul {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hsupp : tsupport ρ ⊆ U) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ρ y * f y) := by
  refine contMDiff_of_contMDiffOn_union_of_isOpen (hρ.contMDiffOn.mul hf) ?_ ?_ hU
    (isOpen_compl_iff.mpr (isClosed_tsupport ρ))
  · refine (contMDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport hy]
  · exact compl_subset_iff_union.mp (compl_subset_compl.mpr hsupp)

private theorem sub_scalarOperator_applyVectorField (K : OperatorField I M) (f : C^∞⟮I, M; ℝ⟯)
    (X : VectorField I M) :
    (K - scalarOperator f).applyVectorField X = K.applyVectorField X - f • X := by
  rw [OperatorField.sub_applyVectorField, scalarOperator_applyVectorField]

private theorem commute_sub_scalarOperator (K : OperatorField I M) (f g : C^∞⟮I, M; ℝ⟯) :
    Commute (K - scalarOperator f) (K - scalarOperator g) :=
  ((Commute.refl K).sub_right (commute_scalarOperator g K).symm).sub_left
    (commute_scalarOperator f _)

private theorem vectorFieldDerivation_smul (f g : C^∞⟮I, M; ℝ⟯) (X : VectorField I M) :
    TauCeti.vectorFieldDerivation (f • X) g = f * TauCeti.vectorFieldDerivation X g := by
  ext x
  simp only [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffSection.smul_apply,
    map_smul, ContMDiffMap.coe_mul, Pi.mul_apply]
  exact smul_eq_mul (f x) _

/-- Two indexed families of smooth vector fields `X` and `Y` are equivalent frames on `U ⊆ M` if
there exist smooth nonvanishing functions `f_i` on `U` such that `X_i = f_i • Y_i` on `U`. -/
def AreEquivalentFramesOn {ι : Type*} (U : Set M) (X Y : ι → VectorField I M) : Prop :=
  ∃ f : ι → M → ℝ, (∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (f i) U) ∧
    (∀ i, ∀ x ∈ U, f i x ≠ 0) ∧ ∀ i, ∀ x ∈ U, X i x = f i x • Y i x

@[simp]
theorem areEquivalentFramesOn_iff {ι : Type*} (U : Set M) (X Y : ι → VectorField I M) :
    AreEquivalentFramesOn U X Y ↔
      ∃ f : ι → M → ℝ, (∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (f i) U) ∧
        (∀ i, ∀ x ∈ U, f i x ≠ 0) ∧ ∀ i, ∀ x ∈ U, X i x = f i x • Y i x := by rfl

/-- Reflexivity of frame equivalence on `U`. -/
theorem AreEquivalentFramesOn.refl {ι : Type*} (U : Set M) (X : ι → VectorField I M) :
    AreEquivalentFramesOn U X X :=
  ⟨fun _ _ ↦ 1, fun _ ↦ contMDiffOn_const, fun _ _ _ ↦ one_ne_zero,
    fun _ _ _ ↦ (one_smul _ _).symm⟩

/-- Symmetry of frame equivalence on `U`. -/
theorem AreEquivalentFramesOn.symm {ι : Type*} {U : Set M} {X Y : ι → VectorField I M}
    (h : AreEquivalentFramesOn U X Y) : AreEquivalentFramesOn U Y X := by
  rcases h with ⟨f, hf, hne, hXY⟩
  refine ⟨fun i x ↦ (f i x)⁻¹, fun i ↦ (hf i).inv₀ (hne i),
    fun i x hx ↦ inv_ne_zero (hne i x hx), fun i x hx ↦ ?_⟩
  rw [hXY i x hx, inv_smul_smul₀ (hne i x hx)]

/-- Transitivity of frame equivalence on `U`. -/
theorem AreEquivalentFramesOn.trans {ι : Type*} {U : Set M} {X Y Z : ι → VectorField I M}
    (hXY : AreEquivalentFramesOn U X Y) (hYZ : AreEquivalentFramesOn U Y Z) :
    AreEquivalentFramesOn U X Z := by
  rcases hXY with ⟨f, hf, hnef, hXY⟩
  rcases hYZ with ⟨g, hg, hneg, hYZ⟩
  exact ⟨fun i x ↦ f i x * g i x, fun i ↦ (hf i).mul (hg i),
    fun i x hx ↦ mul_ne_zero (hnef i x hx) (hneg i x hx),
    fun i x hx ↦ by rw [hXY i x hx, hYZ i x hx, mul_smul]⟩

/-- A family `Y` of smooth vector fields is a natural (coordinate) frame on an open set `U ⊆ M`
with respect to a basis `b` of `E` if it agrees on `U` with the pullback of the constant basis
fields along a smooth partial diffeomorphism `Φ : M → E` defined on `U`. -/
def IsNaturalFrameOn {ι : Type*} (b : Module.Basis ι ℝ E) (U : Set M)
    (Y : ι → VectorField I M) : Prop :=
  IsOpen U ∧ ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞, U ⊆ Φ.source ∧
    ∀ i, ∀ x ∈ U, Y i x = _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ (fun _ : E ↦ b i) x

/-- Unfolding characterization of `IsNaturalFrameOn`. -/
theorem isNaturalFrameOn_iff {ι : Type*} (b : Module.Basis ι ℝ E) (U : Set M)
    (Y : ι → VectorField I M) :
    IsNaturalFrameOn b U Y ↔
      IsOpen U ∧ ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞, U ⊆ Φ.source ∧
        ∀ i, ∀ x ∈ U, Y i x = _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ (fun _ : E ↦ b i) x :=
  Iff.rfl

/-- Vector fields of a natural frame pairwise commute on `U`. -/
theorem IsNaturalFrameOn.lieBracket_eq_zero [CompleteSpace E] {ι : Type*}
    {b : Module.Basis ι ℝ E} {U : Set M} {Y : ι → VectorField I M}
    (hY : IsNaturalFrameOn b U Y) (i j : ι) {x : M} (hx : x ∈ U) :
    lieBracket (Y i) (Y j) x = 0 := by
  rcases hY with ⟨hU, Φ, hUΦ, hYeq⟩
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let c (k : ι) : VectorField 𝓘(ℝ, E) E :=
    ⟨fun _ ↦ b k, contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, E) (b k) ∞⟩
  have hYi : (Y i : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
      _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ (c i) :=
    eventually_of_mem (hU.mem_nhds hx) (hYeq i)
  have hYj : (Y j : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
      _root_.VectorField.mpullback I 𝓘(ℝ, E) Φ (c j) :=
    eventually_of_mem (hU.mem_nhds hx) (hYeq j)
  have hΦ : CMDiffAt ∞ Φ x :=
    Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hUΦ hx))
  have hc (k : ι) : MDiffAt (T% (c k : ∀ y : E, TangentSpace 𝓘(ℝ, E) y)) (Φ x) :=
    (c k).contMDiff.mdifferentiableAt (by simp)
  rw [lieBracket_apply, hYi.mlieBracket_vectorField_eq hYj,
    ← _root_.VectorField.mpullback_mlieBracket (hc i) (hc j) hΦ (by simp)]
  have h0 : _root_.VectorField.mlieBracket 𝓘(ℝ, E) (c i) (c j) (Φ x) = 0 := by
    change _root_.VectorField.mlieBracket 𝓘(ℝ, E) (fun _ : E ↦ b i) (fun _ : E ↦ b j) (Φ x) = 0
    exact _root_.VectorField.mlieBracket_const_model_space (b i) (b j) (Φ x)
  rw [VectorField.mpullback_apply, h0, map_zero]

/-- Vector fields of a natural frame span every tangent space over `U`. -/
theorem IsNaturalFrameOn.span_eq_top {ι : Type*} {b : Module.Basis ι ℝ E} {U : Set M}
    {Y : ι → VectorField I M} (hY : IsNaturalFrameOn b U Y) {x : M} (hx : x ∈ U) :
    Submodule.span ℝ (Set.range fun i ↦ Y i x) = ⊤ := by
  rcases hY with ⟨_, Φ, hUΦ, hYeq⟩
  rw [eq_top_iff]
  intro v _
  let hloc := Φ.isLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ (hUΦ hx)
  let e : TangentSpace I x ≃L[ℝ] E := hloc.mfderivToContinuousLinearEquiv (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hmf : mfderiv I 𝓘(ℝ, E) Φ x = (e : TangentSpace I x →L[ℝ] E) :=
    (hloc.mfderivToContinuousLinearEquiv_coe (by simp : (∞ : ℕ∞ω) ≠ 0)).symm
  have hinv : (mfderiv I 𝓘(ℝ, E) Φ x).inverse = (e.symm : E →L[ℝ] TangentSpace I x) := by
    rw [hmf]
    exact ContinuousLinearMap.inverse_eq
      (by ext w; exact e.apply_symm_apply w) (by ext w; exact e.symm_apply_apply w)
  have hmem : e v ∈ Submodule.span ℝ (Set.range b) := by
    rw [b.span_eq]; trivial
  have hLv : e.symm (e v) = v := e.symm_apply_apply v
  rw [← hLv]
  refine Submodule.span_induction (fun w hw ↦ ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun w₁ w₂ _ _ hw₁ hw₂ ↦ by rw [map_add]; exact Submodule.add_mem _ hw₁ hw₂)
    (fun c w _ hw ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hw) hmem
  rcases hw with ⟨i, rfl⟩
  refine Submodule.subset_span ⟨i, ?_⟩
  dsimp only
  rw [hYeq i x hx]
  exact congrArg (fun f : E →L[ℝ] TangentSpace I x ↦ f (b i)) hinv

/-- A family `X` of smooth vector fields is an integrable frame on `U` if it is equivalent on `U`
to a natural coordinate frame. -/
def IsIntegrableFrameOn {ι : Type*} (b : Module.Basis ι ℝ E) (U : Set M)
    (X : ι → VectorField I M) : Prop :=
  ∃ Y : ι → VectorField I M, IsNaturalFrameOn b U Y ∧ AreEquivalentFramesOn U X Y

/-- Unfolding characterization of `IsIntegrableFrameOn`. -/
theorem isIntegrableFrameOn_iff {ι : Type*} (b : Module.Basis ι ℝ E) (U : Set M)
    (X : ι → VectorField I M) :
    IsIntegrableFrameOn b U X ↔
      ∃ Y : ι → VectorField I M, IsNaturalFrameOn b U Y ∧ AreEquivalentFramesOn U X Y :=
  Iff.rfl

/-- Any operator field diagonalizable in a spanning, pairwise commuting frame on an open set `U`
with smooth eigenfunctions is a Haantjes operator on `U`. -/
theorem isHaantjesOperatorOn_of_diagonal_commutingFrame [FiniteDimensional ℝ E] [T2Space M]
    {ι : Type*} {K : OperatorField I M} {U : Set M} (hU : IsOpen U) {X : ι → VectorField I M}
    (hspan : ∀ x ∈ U, ⊤ ≤ Submodule.span ℝ (Set.range fun i ↦ X i x))
    (hcomm : ∀ i j, ∀ x ∈ U, lieBracket (X i) (X j) x = 0)
    {lam : ι → M → ℝ} (hlam : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (lam i) U)
    (hdiag : ∀ i, ∀ x ∈ U, K x (X i x) = lam i x • X i x) :
    IsHaantjesOperatorOn K U := by
  rw [isHaantjesOperatorOn_iff]
  intro V W x hx
  have hframe : ∀ i j : ι, haantjesTorsion K (X i) (X j) x = 0 := fun i j ↦ by
    obtain ⟨ρ, -, hρ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU.mem_nhds hx)
    let μi : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun y ↦ ρ y * lam i y, contMDiff_cutoff_mul hU (hlam i) ρ.contMDiff hρ⟩
    let μj : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun y ↦ ρ y * lam j y, contMDiff_cutoff_mul hU (hlam j) ρ.contMDiff hρ⟩
    set A := K - scalarOperator μi
    set B := K - scalarOperator μj
    have hKXi : (K.applyVectorField (X i) : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
        ((μi • X i : VectorField I M) : ∀ y, TangentSpace I y) := by
      filter_upwards [hU.mem_nhds hx, ρ.eventuallyEq_one] with y hyU hρy
      rw [OperatorField.applyVectorField_apply, ContMDiffSection.smul_apply, hdiag i y hyU]
      have h1 : μi y = lam i y := by change ρ y * lam i y = lam i y; rw [hρy, Pi.one_apply, one_mul]
      rw [h1]
    have hKXj : (K.applyVectorField (X j) : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
        ((μj • X j : VectorField I M) : ∀ y, TangentSpace I y) := by
      filter_upwards [hU.mem_nhds hx, ρ.eventuallyEq_one] with y hyU hρy
      rw [OperatorField.applyVectorField_apply, ContMDiffSection.smul_apply, hdiag j y hyU]
      have h1 : μj y = lam j y := by change ρ y * lam j y = lam j y; rw [hρy, Pi.one_apply, one_mul]
      rw [h1]
    have hAXi : (A.applyVectorField (X i) : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
        ((0 : VectorField I M) : ∀ y, TangentSpace I y) := by
      filter_upwards [hKXi] with y hy
      rw [sub_scalarOperator_applyVectorField, ContMDiffSection.coe_sub, Pi.sub_apply, hy,
        ContMDiffSection.coe_zero, Pi.zero_apply, sub_self]
    have hBXj : (B.applyVectorField (X j) : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
        ((0 : VectorField I M) : ∀ y, TangentSpace I y) := by
      filter_upwards [hKXj] with y hy
      rw [sub_scalarOperator_applyVectorField, ContMDiffSection.coe_sub, Pi.sub_apply, hy,
        ContMDiffSection.coe_zero, Pi.zero_apply, sub_self]
    have hbr0 : (lieBracket (X i) (X j) : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
        ((0 : VectorField I M) : ∀ y, TangentSpace I y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [ContMDiffSection.coe_zero, Pi.zero_apply, hcomm i j y hy]
    have hτ2 : nijenhuisTorsion K (X i) (B.applyVectorField (X j)) x = 0 := by
      rw [nijenhuisTorsion_congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        EventuallyEq.rfl hBXj, nijenhuisTorsion_zero_right]; rfl
    have hτ3 : nijenhuisTorsion K (A.applyVectorField (X i)) (X j) x = 0 := by
      rw [nijenhuisTorsion_congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        hAXi EventuallyEq.rfl, nijenhuisTorsion_zero_left]; rfl
    have hτ4 : nijenhuisTorsion K (A.applyVectorField (X i)) (B.applyVectorField (X j)) x = 0 := by
      rw [nijenhuisTorsion_congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) hAXi hBXj,
        nijenhuisTorsion_zero_left]; rfl
    have hτ1 : nijenhuisTorsion K (X i) (X j) x =
        ((μi x - μj x) * TauCeti.vectorFieldDerivation (X i) μj x) • X j x +
          ((μi x - μj x) * TauCeti.vectorFieldDerivation (X j) μi x) • X i x := by
      have hb1 : lieBracket (K.applyVectorField (X i)) (K.applyVectorField (X j)) x =
          (μi x * TauCeti.vectorFieldDerivation (X i) μj x) • X j x -
            (μj x * TauCeti.vectorFieldDerivation (X j) μi x) • X i x := by
        rw [lieBracket_congr_of_eventuallyEq hKXi hKXj, lieBracket_smul_left,
          lieBracket_smul_right, vectorFieldDerivation_smul]
        simp [hcomm i j x hx, ContMDiffSection.smul_apply, smul_smul]
      have hb2 : lieBracket (X i) (K.applyVectorField (X j)) x =
          TauCeti.vectorFieldDerivation (X i) μj x • X j x := by
        rw [lieBracket_congr_of_eventuallyEq EventuallyEq.rfl hKXj, lieBracket_smul_right]
        simp [hcomm i j x hx, ContMDiffSection.smul_apply]
      have hb3 : lieBracket (K.applyVectorField (X i)) (X j) x =
          -(TauCeti.vectorFieldDerivation (X j) μi x • X i x) := by
        rw [lieBracket_congr_of_eventuallyEq hKXi EventuallyEq.rfl, lieBracket_smul_left]
        simp [hcomm i j x hx, ContMDiffSection.smul_apply]
      have hμix : μi x = lam i x := by simp [μi]
      have hμjx : μj x = lam j x := by simp [μj]
      rw [nijenhuisTorsion_apply, hcomm i j x hx, hb1, hb2, hb3]
      simp only [map_zero, zero_add, map_add, map_neg, map_smul, hdiag i x hx, hdiag j x hx,
        ← hμix, ← hμjx]
      module
    have hAB_Xi : (A * B) x (X i x) = 0 := by
      rw [(commute_sub_scalarOperator K μi μj).eq, OperatorField.mul_apply,
        ContinuousLinearMap.comp_apply]
      have h0 : A x (X i x) = 0 := calc
        A x (X i x) = A.applyVectorField (X i) x :=
          (OperatorField.applyVectorField_apply _ _ _).symm
        _ = (0 : VectorField I M) x := hAXi.self_of_nhds
        _ = 0 := by simp [ContMDiffSection.coe_zero]
      rw [h0, map_zero]
    have hAB_Xj : (A * B) x (X j x) = 0 := by
      rw [OperatorField.mul_apply, ContinuousLinearMap.comp_apply]
      have h0 : B x (X j x) = 0 := calc
        B x (X j x) = B.applyVectorField (X j) x :=
          (OperatorField.applyVectorField_apply _ _ _).symm
        _ = (0 : VectorField I M) x := hBXj.self_of_nhds
        _ = 0 := by simp [ContMDiffSection.coe_zero]
      rw [h0, map_zero]
    have hmain := congrArg (fun Z ↦ Z x) (haantjesTorsion_eq_shifted K μi μj (X i) (X j))
    rw [hmain]
    change ((A * B).applyVectorField (nijenhuisTorsion K (X i) (X j)) -
        A.applyVectorField (nijenhuisTorsion K (X i) (B.applyVectorField (X j))) -
        B.applyVectorField (nijenhuisTorsion K (A.applyVectorField (X i)) (X j)) +
        nijenhuisTorsion K (A.applyVectorField (X i)) (B.applyVectorField (X j))) x = 0
    simp only [ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
      OperatorField.applyVectorField_apply, hτ1, hτ2, hτ3, hτ4, map_zero, map_add, map_smul,
      hAB_Xi, hAB_Xj, smul_zero, add_zero, sub_zero]
  have hleft : ∀ j : ι, ∀ V' : VectorField I M, haantjesTorsion K V' (X j) x = 0 := fun j V' ↦ by
    have hv : V' x ∈ Submodule.span ℝ (Set.range fun i ↦ X i x) := hspan x hx trivial
    refine Submodule.span_induction
      (p := fun v _ ↦ ∀ V'' : VectorField I M, V'' x = v → haantjesTorsion K V'' (X j) x = 0)
      (fun v hv V'' hV'' ↦ ?_)
      (fun V'' hV'' ↦ by
        rw [haantjesTorsion_congr_pointwise K (X' := 0) hV'' rfl, haantjesTorsion_zero_left]; rfl)
      (fun v₁ v₂ _ _ ih₁ ih₂ V'' hV'' ↦ ?_)
      (fun c v₁ _ ih₁ V'' hV'' ↦ ?_) hv V' rfl
    · rcases hv with ⟨i, rfl⟩
      rw [haantjesTorsion_congr_pointwise K hV'' rfl]
      exact hframe i j
    · obtain ⟨s₁, hs₁, hV₁⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v₁
      obtain ⟨s₂, hs₂, hV₂⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v₂
      let V₁ : VectorField I M := ⟨s₁, hs₁⟩
      let V₂ : VectorField I M := ⟨s₂, hs₂⟩
      have heq : V'' x = (V₁ + V₂) x := by
        rw [ContMDiffSection.coe_add, Pi.add_apply]
        exact hV''.trans (congrArg₂ (· + ·) hV₁.symm hV₂.symm)
      rw [haantjesTorsion_congr_pointwise K heq rfl, haantjesTorsion_add_left,
        ContMDiffSection.coe_add, Pi.add_apply, ih₁ V₁ hV₁, ih₂ V₂ hV₂, add_zero]
    · obtain ⟨s₁, hs₁, hV₁⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v₁
      let V₁ : VectorField I M := ⟨s₁, hs₁⟩
      let fc : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const c
      have heq : V'' x = (fc • V₁) x := by
        rw [ContMDiffSection.smul_apply]
        exact hV''.trans (congrArg (c • ·) hV₁.symm)
      rw [haantjesTorsion_congr_pointwise K heq rfl, haantjesTorsion_smul_left,
        ContMDiffSection.smul_apply, ih₁ V₁ hV₁, smul_zero]
  have hw : W x ∈ Submodule.span ℝ (Set.range fun j ↦ X j x) := hspan x hx trivial
  refine Submodule.span_induction
    (p := fun w _ ↦ ∀ W' : VectorField I M, W' x = w → haantjesTorsion K V W' x = 0)
    (fun w hw W' hW' ↦ ?_)
    (fun W' hW' ↦ by
      rw [haantjesTorsion_congr_pointwise K (Y' := 0) rfl hW', haantjesTorsion_zero_right]; rfl)
    (fun w₁ w₂ _ _ ih₁ ih₂ W' hW' ↦ ?_)
    (fun c w₁ _ ih₁ W' hW' ↦ ?_) hw W rfl
  · rcases hw with ⟨j, rfl⟩
    rw [haantjesTorsion_congr_pointwise K rfl hW']
    exact hleft j V
  · obtain ⟨s₁, hs₁, hW₁⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₁
    obtain ⟨s₂, hs₂, hW₂⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₂
    let W₁ : VectorField I M := ⟨s₁, hs₁⟩
    let W₂ : VectorField I M := ⟨s₂, hs₂⟩
    have heq : W' x = (W₁ + W₂) x := by
      rw [ContMDiffSection.coe_add, Pi.add_apply]
      exact hW'.trans (congrArg₂ (· + ·) hW₁.symm hW₂.symm)
    rw [haantjesTorsion_congr_pointwise K rfl heq, haantjesTorsion_add_right,
      ContMDiffSection.coe_add, Pi.add_apply, ih₁ W₁ hW₁, ih₂ W₂ hW₂, add_zero]
  · obtain ⟨s₁, hs₁, hW₁⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w₁
    let W₁ : VectorField I M := ⟨s₁, hs₁⟩
    let fc : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const c
    have heq : W' x = (fc • W₁) x := by
      rw [ContMDiffSection.smul_apply]
      exact hW'.trans (congrArg (c • ·) hW₁.symm)
    rw [haantjesTorsion_congr_pointwise K rfl heq, haantjesTorsion_smul_right,
      ContMDiffSection.smul_apply, ih₁ W₁ hW₁, smul_zero]

/-- Any operator field diagonalizable in an integrable frame on `U` is a Haantjes operator on
`U`. -/
theorem isHaantjesOperatorOn_of_diagonal_integrableFrame [FiniteDimensional ℝ E] [T2Space M]
    {ι : Type*} {b : Module.Basis ι ℝ E} {K : OperatorField I M} {U : Set M}
    {X : ι → VectorField I M} (hX : IsIntegrableFrameOn b U X) {lam : ι → M → ℝ}
    (hlam : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (lam i) U)
    (hdiag : ∀ i, ∀ x ∈ U, K x (X i x) = lam i x • X i x) :
    IsHaantjesOperatorOn K U := by
  rcases hX with ⟨Y, hYnat, f, _, hne, hXY⟩
  refine isHaantjesOperatorOn_of_diagonal_commutingFrame hYnat.1
    (fun x hx ↦ (hYnat.span_eq_top hx).ge) (fun i j x hx ↦ hYnat.lieBracket_eq_zero i j hx) hlam
    fun i x hx ↦ ?_
  have h1 : f i x • K x (Y i x) = f i x • (lam i x • Y i x) := by
    rw [← map_smul, ← hXY i x hx, hdiag i x hx, hXY i x hx, smul_comm]
  exact smul_right_inj (hne i x hx) |>.mp h1

/-- Constant coordinate vector fields on the model space `E` associated with a basis `b`. -/
def coordVectorField {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) : VectorField 𝓘(ℝ, E) E :=
  ⟨fun _ ↦ b i, contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const 𝓘(ℝ, E) (b i) ∞⟩

@[simp]
theorem coordVectorField_apply {ι : Type*} (b : Module.Basis ι ℝ E) (i : ι) (x : E) :
    coordVectorField b i x = (b i : TangentSpace 𝓘(ℝ, E) x) := by rfl

/-- The global coordinate vector fields of a basis `b` form a natural frame on `E`. -/
theorem isNaturalFrameOn_univ_coordVectorField {ι : Type*} (b : Module.Basis ι ℝ E) :
    IsNaturalFrameOn b univ (coordVectorField b) := by
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toPartialEquiv := PartialEquiv.refl E
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := contMDiffOn_id
      contMDiffOn_invFun := contMDiffOn_id }
  refine ⟨isOpen_univ, Φ, subset_rfl, fun i x _ ↦ ?_⟩
  change (coordVectorField b i) x =
    _root_.VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) id (coordVectorField b i) x
  rw [_root_.VectorField.mpullback_id]

private def basisProjOperator [FiniteDimensional ℝ E] {ι : Type*} (b : Module.Basis ι ℝ E)
    (i : ι) : OperatorField 𝓘(ℝ, E) E :=
  ⟨{ toFun := fun _ ↦ (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (b i)
     contMDiff_toFun := by
       refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
         (V := TangentSpace 𝓘(ℝ, E)) (W := TangentSpace 𝓘(ℝ, E))
         (c := fun _ ↦ (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (b i))
         fun a x hx₁ _ ↦ ?_
       ext v
       simp [ContinuousLinearMap.inCoordinates, Module.Basis.coord_apply]
       rfl }⟩

@[simp]
private theorem basisProjOperator_apply [FiniteDimensional ℝ E] {ι : Type*}
    (b : Module.Basis ι ℝ E) (i : ι) (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    basisProjOperator b i x v = b.coord i v • (b i : TangentSpace 𝓘(ℝ, E) x) := by rfl

/-- Global diagonal operator field on `E` scaling each basis vector `b i` by `lam i x`. -/
def diagonalOperator [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (lam : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) : OperatorField 𝓘(ℝ, E) E :=
  ∑ i, lam i • basisProjOperator b i

@[simp]
theorem diagonalOperator_apply_basis [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (lam : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (x : E) (i : ι) :
    diagonalOperator b lam x (b i : TangentSpace 𝓘(ℝ, E) x) =
      lam i x • (b i : TangentSpace 𝓘(ℝ, E) x) := by
  classical
  have hsum : ∀ (s : Finset ι) (v : TangentSpace 𝓘(ℝ, E) x),
      (∑ j ∈ s, lam j • basisProjOperator b j : OperatorField 𝓘(ℝ, E) E) x v =
      ∑ j ∈ s, lam j x • (b.coord j v • (b j : TangentSpace 𝓘(ℝ, E) x)) := by
    intro s v
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, OperatorField.zero_apply, zero_apply, Finset.sum_empty]; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, OperatorField.add_apply, add_apply,
        OperatorField.smul_contMDiffMap_apply, smul_apply,
        basisProjOperator_apply, ih, Finset.sum_insert ha]; rfl
  rw [diagonalOperator, hsum _ (b i : TangentSpace 𝓘(ℝ, E) x)]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp; rfl
  · intro j _ hji
    simp [hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every operator field globally diagonal in a coordinate basis on `E` is a Haantjes operator. -/
theorem isHaantjesOperator_diagonalOperator [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (lam : ι → C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
    IsHaantjesOperator (diagonalOperator b lam) := by
  rw [← isHaantjesOperatorOn_univ_iff]
  exact isHaantjesOperatorOn_of_diagonal_integrableFrame
    ⟨coordVectorField b, isNaturalFrameOn_univ_coordVectorField b,
      AreEquivalentFramesOn.refl univ _⟩
    (fun i ↦ (lam i).contMDiff.contMDiffOn)
    fun i x _ ↦ diagonalOperator_apply_basis b lam x i

/-- Sharpness witness on `ℝ²`: the diagonal operator field `K(x₀, x₁) = diag(x₁, 0)` is a
Haantjes operator whose Nijenhuis torsion is nonzero, showing that the class of Haantjes
operators strictly contains the class of Nijenhuis operators. -/
theorem exists_isHaantjesOperator_not_isNijenhuisOperator :
    ∃ K : OperatorField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      IsHaantjesOperator K ∧ ¬ IsNijenhuisOperator K := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let lam : Fin 2 → C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
    ![b.smoothCoord 1, 0]
  let K := diagonalOperator b lam
  refine ⟨K, isHaantjesOperator_diagonalOperator b lam, fun hN ↦ ?_⟩
  rw [isNijenhuisOperator_iff] at hN
  have hK0 :
      K.applyVectorField (coordVectorField b 0) = b.smoothCoord 1 • coordVectorField b 0 := by
    ext x
    rw [OperatorField.applyVectorField_apply, ContMDiffSection.smul_apply, coordVectorField_apply,
      diagonalOperator_apply_basis]
    rfl
  have hK1 : K.applyVectorField (coordVectorField b 1) = 0 := by
    ext x
    rw [OperatorField.applyVectorField_apply, coordVectorField_apply, diagonalOperator_apply_basis]
    simp [lam, ContMDiffSection.coe_zero]
    rfl
  have hbr : lieBracket (coordVectorField b 0) (coordVectorField b 1) = 0 := by
    ext x
    exact (isNaturalFrameOn_univ_coordVectorField b).lieBracket_eq_zero 0 1 trivial
  have hder : TauCeti.vectorFieldDerivation (coordVectorField b 1) (b.smoothCoord 1) = 1 := by
    ext x
    have heq : TauCeti.vectorFieldDerivation (coordVectorField b 1) (b.smoothCoord 1) x =
        TauCeti.lineDerivation ℝ (b 1) (b.smoothCoord 1) x := by
      rw [ContMDiffSection.vectorFieldDerivation_apply_apply, coordVectorField_apply,
        TauCeti.lineDerivation_apply_apply]
      exact TauCeti.mvfderiv_eq_fderiv_apply (b.smoothCoord 1) x (b 1)
    rw [heq, b.lineDerivation_smoothCoord 1 1]
    simp
  have hτ : nijenhuisTorsion K (coordVectorField b 0) (coordVectorField b 1) =
      b.smoothCoord 1 • coordVectorField b 0 := by
    rw [nijenhuisTorsion_def, hbr, hK0, hK1, OperatorField.applyVectorField_zero, zero_add,
      lieBracket_zero_right, zero_sub, lieBracket_zero_right, zero_add, lieBracket_smul_left,
      hbr, smul_zero, zero_sub, hder, one_smul, OperatorField.applyVectorField_neg, neg_neg, hK0]
  have hval := congrArg (fun Z ↦ Z (b 1)) (hN (coordVectorField b 0) (coordVectorField b 1))
  rw [hτ] at hval
  simp only [ContMDiffSection.smul_apply, Module.Basis.smoothCoord_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    coordVectorField_apply, ContMDiffSection.coe_zero, Pi.zero_apply] at hval
  change (1 : ℝ) • b 0 = 0 at hval
  rw [one_smul] at hval
  exact b.ne_zero 0 hval

end FramesAndDiagonal

end Haantjes
