module

public import PaperLib.Geometry.Symplectic.BiLagrangian
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Para-Kähler Manifolds and Equivalence with Bi-Lagrangian Foliations

Under standard Lean axioms, this module develops pointwise split-complex structures
(`SymplecticGeometry.SplitComplexStructure`), para-Hermitian linear algebra
(`SymplecticGeometry.IsParaHermitian`,
`SymplecticGeometry.SplitComplexStructure.ofIsComplLagrangian`), smooth split-complex
structures (`SymplecticGeometry.SmoothSplitComplexStructure`), the para-complex Nijenhuis tensor
(`SymplecticGeometry.SmoothSplitComplexStructure.splitNijenhuis`), para-Kähler manifolds
(`SymplecticGeometry.IsParaKahler`) and their equivalence with bi-Lagrangian foliations
(`SymplecticGeometry.IsParaKahler.isBiLagrangian`,
`SymplecticGeometry.IsBiLagrangian.toSmoothSplitComplexStructure`), and concrete positive and
negative witnesses on `ℝ × ℝ` and `(ℝ × ℝ) × (ℝ × ℝ)`.

## Main declarations

* `SymplecticGeometry.SplitComplexStructure`, `SymplecticGeometry.IsParaHermitian`
* `SymplecticGeometry.SplitComplexStructure.ofIsComplLagrangian`
* `SymplecticGeometry.SmoothSplitComplexStructure`
* `SymplecticGeometry.SmoothSplitComplexStructure.splitNijenhuis`
* `SymplecticGeometry.SmoothSplitComplexStructure.splitNijenhuis_eq_zero_iff_isInvolutive`
* `SymplecticGeometry.isParaHermitianForm`, `SymplecticGeometry.IsParaKahler`
* `SymplecticGeometry.IsParaKahler.isBiLagrangian`
* `SymplecticGeometry.IsBiLagrangian.toSmoothSplitComplexStructure`
* `SymplecticGeometry.IsBiLagrangian.isParaKahler_toSmoothSplitComplexStructure`
* `SymplecticGeometry.prodSplitComplex`
* `SymplecticGeometry.isParaKahler_stdSymplecticForm_prodSplitComplex`
* `SymplecticGeometry.isBiLagrangian_of_prodSplitComplex`
* `SymplecticGeometry.not_isParaKahler_stdSymplecticForm_id`
* `SymplecticGeometry.nonIntegrableProdSplitComplex`
* `SymplecticGeometry.not_isParaKahler_nonIntegrableProdSplitComplex`

## References

* V. Cruceanu, P. Fortuny, P. M. Gadea, *A survey on paracomplex geometry*, Rocky Mountain J.
  Math. 26 (1996), 83–115.
* P. Libermann, *Sur les structures presque paracomplexes*, C. R. Acad. Sci. Paris 234 (1952),
  2517–2519.
* P. Libermann, C.-M. Marle, *Symplectic Geometry and Analytical Mechanics*, Reidel, 1987, Ch.
  III.
* Prosper Rosaire Mama Assandje, Frédéric Barbaresco, Romain Nimpa Pefoukeu, Michel Bertrand
  Djiadeu Ngaha, Nozah Mba Frankel, *Geometric Dissipation Structures and the Koszul Form*,
  arXiv:2609.30976 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function Module Set TauCeti TauCeti.SmoothTwoForm VectorField
open scoped Manifold Topology

namespace SymplecticGeometry

/-! ### 1. Pointwise split-complex structures and para-Hermitian linear algebra -/

section Linear

/-- A pointwise **split-complex** structure on a real module `V` (`K² = id`). -/
structure SplitComplexStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The underlying real-linear endomorphism `K`. -/
  toLinearMap : V →ₗ[ℝ] V
  /-- The defining identity `K ∘ K = id`. -/
  square_eq_one : toLinearMap.comp toLinearMap = LinearMap.id

namespace SplitComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The underlying linear map determines a split-complex structure. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : SplitComplexStructure V → (V →ₗ[ℝ] V)) := by
  rintro ⟨L, hL⟩ ⟨L', hL'⟩ h; subst h; rfl

instance : CoeFun (SplitComplexStructure V) fun _ ↦ V → V := ⟨fun K ↦ K.toLinearMap⟩

/-- Two split-complex structures agreeing on every vector are equal. -/
@[ext] theorem ext {K K' : SplitComplexStructure V} (h : ∀ v, K v = K' v) : K = K' :=
  toLinearMap_injective (LinearMap.ext h)
/-- A split-complex structure preserves addition. -/
@[simp] theorem apply_add (K : SplitComplexStructure V) (v w : V) : K (v + w) = K v + K w :=
  K.toLinearMap.map_add v w
/-- A split-complex structure preserves subtraction. -/
@[simp] theorem apply_sub (K : SplitComplexStructure V) (v w : V) : K (v - w) = K v - K w :=
  K.toLinearMap.map_sub v w
/-- A split-complex structure preserves scalar multiplication. -/
theorem apply_smul (K : SplitComplexStructure V) (c : ℝ) (v : V) : K (c • v) = c • K v :=
  K.toLinearMap.map_smul c v
/-- A split-complex structure preserves zero. -/
@[simp] theorem apply_zero (K : SplitComplexStructure V) : K 0 = 0 := K.toLinearMap.map_zero
/-- A split-complex structure preserves negation. -/
@[simp] theorem apply_neg (K : SplitComplexStructure V) (v : V) : K (-v) = -K v :=
  K.toLinearMap.map_neg v
/-- Applying a split-complex structure twice returns the original vector. -/
@[simp] theorem apply_apply (K : SplitComplexStructure V) (v : V) : K (K v) = v :=
  LinearMap.congr_fun K.square_eq_one v
/-- A split-complex structure is injective. -/
theorem injective (K : SplitComplexStructure V) : Function.Injective K :=
  fun _ _ h ↦ by simpa using congrArg K h
/-- A split-complex structure is surjective. -/
theorem surjective (K : SplitComplexStructure V) : Function.Surjective K :=
  fun v ↦ ⟨K v, K.apply_apply v⟩

/-- The negation `-K` of a split-complex structure. -/
def neg (K : SplitComplexStructure V) : SplitComplexStructure V where
  toLinearMap := -K.toLinearMap
  square_eq_one := by ext v; simp

instance : Neg (SplitComplexStructure V) := ⟨neg⟩
/-- Definitional unfolding of negation on `SplitComplexStructure`. -/
theorem neg_def (K : SplitComplexStructure V) : -K = K.neg := by rfl
/-- The linear map of `-K` is `-K.toLinearMap`. -/
@[simp] theorem neg_toLinearMap (K : SplitComplexStructure V) :
    (-K).toLinearMap = -K.toLinearMap := by rfl
/-- Evaluating `-K` negates the value of `K`. -/
theorem neg_apply (K : SplitComplexStructure V) (v : V) : (-K) v = -K v := by rfl
/-- Double negation returns the original split-complex structure. -/
@[simp] theorem neg_neg (K : SplitComplexStructure V) : -(-K) = K := by ext v; simp

/-- The `+1`-eigenspace of `K`. -/
def plusEigenspace (K : SplitComplexStructure V) : Submodule ℝ V :=
  Module.End.eigenspace K.toLinearMap 1
/-- The `-1`-eigenspace of `K`. -/
def minusEigenspace (K : SplitComplexStructure V) : Submodule ℝ V :=
  Module.End.eigenspace K.toLinearMap (-1)
/-- Definitional unfolding of `plusEigenspace`. -/
theorem plusEigenspace_def (K : SplitComplexStructure V) :
    K.plusEigenspace = Module.End.eigenspace K.toLinearMap 1 := by rfl
/-- Definitional unfolding of `minusEigenspace`. -/
theorem minusEigenspace_def (K : SplitComplexStructure V) :
    K.minusEigenspace = Module.End.eigenspace K.toLinearMap (-1) := by rfl
/-- `v ∈ K.plusEigenspace` if and only if `K v = v`. -/
@[simp] theorem mem_plusEigenspace_iff (K : SplitComplexStructure V) {v : V} :
    v ∈ K.plusEigenspace ↔ K v = v := by
  rw [plusEigenspace_def, Module.End.mem_eigenspace_iff, one_smul]
/-- `v ∈ K.minusEigenspace` if and only if `K v = -v`. -/
@[simp] theorem mem_minusEigenspace_iff (K : SplitComplexStructure V) {v : V} :
    v ∈ K.minusEigenspace ↔ K v = -v := by
  rw [minusEigenspace_def, Module.End.mem_eigenspace_iff, neg_one_smul]
/-- `v + K v` lies in `K.plusEigenspace`. -/
theorem add_apply_mem_plusEigenspace (K : SplitComplexStructure V) (v : V) :
    v + K v ∈ K.plusEigenspace := by rw [mem_plusEigenspace_iff, apply_add, apply_apply, add_comm]
/-- `v - K v` lies in `K.minusEigenspace`. -/
theorem sub_apply_mem_minusEigenspace (K : SplitComplexStructure V) (v : V) :
    v - K v ∈ K.minusEigenspace := by
  rw [mem_minusEigenspace_iff, apply_sub, apply_apply, neg_sub]
/-- Negating `K` swaps its `+1`- and `-1`-eigenspaces. -/
@[simp] theorem plusEigenspace_neg (K : SplitComplexStructure V) :
    (-K).plusEigenspace = K.minusEigenspace := by ext v; simp [neg_eq_iff_eq_neg]
/-- Negating `K` swaps its `-1`- and `+1`-eigenspaces. -/
@[simp] theorem minusEigenspace_neg (K : SplitComplexStructure V) :
    (-K).minusEigenspace = K.plusEigenspace := by ext v; simp

/-- The `+1`- and `-1`-eigenspaces of `K` split `V` as a direct sum. -/
theorem isCompl_plusEigenspace_minusEigenspace (K : SplitComplexStructure V) :
    IsCompl K.plusEigenspace K.minusEigenspace := by
  refine isCompl_iff.2 ⟨Submodule.disjoint_def.2 fun v h1 h2 ↦ ?_,
      codisjoint_iff.2 (eq_top_iff.2 fun v _ ↦ ?_)⟩
  · rw [mem_plusEigenspace_iff] at h1; rw [mem_minusEigenspace_iff] at h2
    have hsum : (2 : ℝ) • v = 0 := by
      rw [two_smul]; exact (congrArg (v + ·) (h1.symm.trans h2)).trans (add_neg_cancel v)
    exact (smul_eq_zero.1 hsum).resolve_left (by norm_num)
  · rw [show v = (2⁻¹ : ℝ) • (v + K v) + (2⁻¹ : ℝ) • (v - K v) by module]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (K.plusEigenspace.smul_mem _ (K.add_apply_mem_plusEigenspace v)))
      (Submodule.mem_sup_right (K.minusEigenspace.smul_mem _ (K.sub_apply_mem_minusEigenspace v)))

end SplitComplexStructure

section ParaHermitian
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `(ω, K)` is **para-Hermitian** when `ω (K v) (K w) = -ω v w` for all `v, w : V`. -/
def IsParaHermitian (ω : SymplecticForm V) (K : SplitComplexStructure V) : Prop :=
  ∀ v w, ω (K v) (K w) = -ω v w
/-- Definitional unfolding of `SymplecticGeometry.IsParaHermitian`. -/
theorem isParaHermitian_def (ω : SymplecticForm V) (K : SplitComplexStructure V) :
    IsParaHermitian ω K = ∀ v w, ω (K v) (K w) = -ω v w := by rfl
/-- Para-Hermitian compatibility is equivalent to `ω (K v) w + ω v (K w) = 0`. -/
theorem isParaHermitian_iff_add_eq_zero (ω : SymplecticForm V) (K : SplitComplexStructure V) :
    IsParaHermitian ω K ↔ ∀ v w, ω (K v) w + ω v (K w) = 0 := by
  constructor <;> intro h v w <;>
    · have h1 := h v (K w); rw [K.apply_apply] at h1; linarith
/-- Moving `K` across `ω` flips its sign: `ω (K v) w = -ω v (K w)`. -/
theorem IsParaHermitian.apply_apply {ω : SymplecticForm V} {K : SplitComplexStructure V}
    (h : IsParaHermitian ω K) (v w : V) : ω (K v) w = -ω v (K w) := by
  have hadd := (isParaHermitian_iff_add_eq_zero ω K).1 h v w; linarith
/-- Negating a para-Hermitian split-complex structure preserves para-Hermitianness. -/
theorem IsParaHermitian.neg {ω : SymplecticForm V} {K : SplitComplexStructure V}
    (h : IsParaHermitian ω K) : IsParaHermitian ω (-K) := fun v w ↦ by simp [h v w]

/-- The `+1`-eigenspace of a para-Hermitian split-complex structure is isotropic. -/
theorem IsParaHermitian.isIsotropic_plusEigenspace {ω : SymplecticForm V}
    {K : SplitComplexStructure V} (h : IsParaHermitian ω K) :
    ω.IsIsotropic K.plusEigenspace := by
  rw [SymplecticForm.isIsotropic_iff]; intro v hv w hw
  rw [SplitComplexStructure.mem_plusEigenspace_iff] at hv hw
  have h1 := h v w; rw [hv, hw] at h1; linarith

/-- The `-1`-eigenspace of a para-Hermitian split-complex structure is isotropic. -/
theorem IsParaHermitian.isIsotropic_minusEigenspace {ω : SymplecticForm V}
    {K : SplitComplexStructure V} (h : IsParaHermitian ω K) :
    ω.IsIsotropic K.minusEigenspace := by
  rw [SymplecticForm.isIsotropic_iff]; intro v hv w hw
  rw [SplitComplexStructure.mem_minusEigenspace_iff] at hv hw
  have h1 := h v w; rw [hv, hw] at h1
  have hneg : ω (-v) (-w) = ω v w := by
    change (ω.toBilinForm (-v)) (-w) = (ω.toBilinForm v) w; simp
  linarith

section FiniteDimensional
variable [FiniteDimensional ℝ V]

/-- In finite dimensions, the `+1`-eigenspace of a para-Hermitian `K` is Lagrangian. -/
theorem IsParaHermitian.isLagrangian_plusEigenspace {ω : SymplecticForm V}
    {K : SplitComplexStructure V} (h : IsParaHermitian ω K) :
    ω.IsLagrangian K.plusEigenspace := by
  have hsum := Submodule.finrank_add_eq_of_isCompl K.isCompl_plusEigenspace_minusEigenspace
  have hle1 := h.isIsotropic_plusEigenspace.two_mul_finrank_le
  have hle2 := h.isIsotropic_minusEigenspace.two_mul_finrank_le
  exact h.isIsotropic_plusEigenspace.isLagrangian_of_finrank (by omega)
/-- In finite dimensions, the `-1`-eigenspace of a para-Hermitian `K` is Lagrangian. -/
theorem IsParaHermitian.isLagrangian_minusEigenspace {ω : SymplecticForm V}
    {K : SplitComplexStructure V} (h : IsParaHermitian ω K) :
    ω.IsLagrangian K.minusEigenspace := by
  have hsum := Submodule.finrank_add_eq_of_isCompl K.isCompl_plusEigenspace_minusEigenspace
  have hle1 := h.isIsotropic_plusEigenspace.two_mul_finrank_le
  have hle2 := h.isIsotropic_minusEigenspace.two_mul_finrank_le
  exact h.isIsotropic_minusEigenspace.isLagrangian_of_finrank (by omega)
/-- In a finite-dimensional para-Hermitian space, `2 * dim V⁺ = dim V`. -/
theorem IsParaHermitian.two_mul_finrank_plusEigenspace {ω : SymplecticForm V}
    {K : SplitComplexStructure V} (h : IsParaHermitian ω K) :
    2 * Module.finrank ℝ K.plusEigenspace = Module.finrank ℝ V :=
  h.isLagrangian_plusEigenspace.two_mul_finrank
/-- In a finite-dimensional para-Hermitian space, `2 * dim V⁻ = dim V`. -/
theorem IsParaHermitian.two_mul_finrank_minusEigenspace {ω : SymplecticForm V}
    {K : SplitComplexStructure V} (h : IsParaHermitian ω K) :
    2 * Module.finrank ℝ K.minusEigenspace = Module.finrank ℝ V :=
  h.isLagrangian_minusEigenspace.two_mul_finrank
/-- In a finite-dimensional para-Hermitian space, `dim V⁺ = dim V⁻`. -/
theorem IsParaHermitian.finrank_plusEigenspace_eq_minusEigenspace {ω : SymplecticForm V}
    {K : SplitComplexStructure V} (h : IsParaHermitian ω K) :
    Module.finrank ℝ K.plusEigenspace = Module.finrank ℝ K.minusEigenspace := by
  have h1 := h.two_mul_finrank_plusEigenspace
  have h2 := h.two_mul_finrank_minusEigenspace; omega

end FiniteDimensional
end ParaHermitian

namespace SplitComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A complementary pair `(L₁, L₂)` induces `K = 2 • P - id` acting as `+1` on `L₁` and `-1`
on `L₂`. -/
def ofIsCompl {L₁ L₂ : Submodule ℝ V} (hc : IsCompl L₁ L₂) : SplitComplexStructure V where
  toLinearMap := (2 : ℝ) • L₁.projection L₂ hc - LinearMap.id
  square_eq_one := by
    ext v; have hP := L₁.projection_apply_of_mem_left hc (L₁.projection_apply_mem hc v)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_smul, hP]; module

/-- Definitional unfolding of `SplitComplexStructure.ofIsCompl`. -/
theorem ofIsCompl_def {L₁ L₂ : Submodule ℝ V} (hc : IsCompl L₁ L₂) :
    (ofIsCompl hc).toLinearMap = (2 : ℝ) • L₁.projection L₂ hc - LinearMap.id := by rfl
/-- Evaluation formula for `SplitComplexStructure.ofIsCompl`. -/
@[simp] theorem ofIsCompl_apply {L₁ L₂ : Submodule ℝ V} (hc : IsCompl L₁ L₂) (v : V) :
    ofIsCompl hc v = (2 : ℝ) • L₁.projection L₂ hc v - v := by rfl

/-- The `+1`-eigenspace of `ofIsCompl hc` is `L₁`. -/
@[simp] theorem plusEigenspace_ofIsCompl {L₁ L₂ : Submodule ℝ V} (hc : IsCompl L₁ L₂) :
    (ofIsCompl hc).plusEigenspace = L₁ := by
  ext v; rw [mem_plusEigenspace_iff, ofIsCompl_apply]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [L₁.projection_apply_of_mem_left hc hv]; module⟩
  have h2 : (2 : ℝ) • L₁.projection L₂ hc v = (2 : ℝ) • v := by
    rw [sub_eq_iff_eq_add] at hv; rw [hv]; module
  rw [← smul_right_injective V (by norm_num : (2 : ℝ) ≠ 0) h2]
  exact L₁.projection_apply_mem hc v

/-- The `-1`-eigenspace of `ofIsCompl hc` is `L₂`. -/
@[simp] theorem minusEigenspace_ofIsCompl {L₁ L₂ : Submodule ℝ V} (hc : IsCompl L₁ L₂) :
    (ofIsCompl hc).minusEigenspace = L₂ := by
  ext v; rw [mem_minusEigenspace_iff, ofIsCompl_apply]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · have h2 : (2 : ℝ) • L₁.projection L₂ hc v = 0 := by rw [eq_add_of_sub_eq hv, neg_add_cancel]
    exact (L₁.projection_apply_eq_zero_iff hc).1 ((smul_eq_zero.1 h2).resolve_left (by norm_num))
  · rw [L₁.projection_apply_of_mem_right hc hv, smul_zero, zero_sub]

/-- Complementary isotropic subspaces `(L₁, L₂)` induce a para-Hermitian `ofIsCompl hc`. -/
theorem isParaHermitian_ofIsCompl {ω : SymplecticForm V} {L₁ L₂ : Submodule ℝ V}
    (h₁ : ω.IsIsotropic L₁) (h₂ : ω.IsIsotropic L₂) (hc : IsCompl L₁ L₂) :
    IsParaHermitian ω (ofIsCompl hc) := by
  intro v w; set v₁ := L₁.projection L₂ hc v; set v₂ := v - v₁
  set w₁ := L₁.projection L₂ hc w; set w₂ := w - w₁
  have h11 : ω v₁ w₁ = 0 := (SymplecticForm.isIsotropic_iff.1 h₁) v₁
    (L₁.projection_apply_mem hc v) w₁ (L₁.projection_apply_mem hc w)
  have h22 : ω v₂ w₂ = 0 := (SymplecticForm.isIsotropic_iff.1 h₂) v₂
    (L₁.sub_projection_mem hc v) w₂ (L₁.sub_projection_mem hc w)
  rw [show ofIsCompl hc v = v₁ - v₂ by rw [ofIsCompl_apply]; dsimp [v₁, v₂]; module,
    show ofIsCompl hc w = w₁ - w₂ by rw [ofIsCompl_apply]; dsimp [w₁, w₂]; module]
  conv_rhs => rw [← add_sub_cancel v₁ v, ← add_sub_cancel w₁ w]
  change ω (v₁ - v₂) (w₁ - w₂) = -ω (v₁ + v₂) (w₁ + w₂)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, h11, h22]; ring

/-- Converse construction: a complementary pair `(L₁, L₂)` of Lagrangian subspaces for `ω` induces
a split-complex structure acting as `+1` on `L₁` and `-1` on `L₂`. -/
def ofIsComplLagrangian (ω : SymplecticForm V) {L₁ L₂ : Submodule ℝ V}
    (_h₁ : ω.IsLagrangian L₁) (_h₂ : ω.IsLagrangian L₂) (hc : IsCompl L₁ L₂) :
    SplitComplexStructure V := ofIsCompl hc
/-- Definitional unfolding of `SplitComplexStructure.ofIsComplLagrangian`. -/
theorem ofIsComplLagrangian_def (ω : SymplecticForm V) {L₁ L₂ : Submodule ℝ V}
    (h₁ : ω.IsLagrangian L₁) (h₂ : ω.IsLagrangian L₂) (hc : IsCompl L₁ L₂) :
    ofIsComplLagrangian ω h₁ h₂ hc = ofIsCompl hc := by rfl
/-- The split-complex structure induced by a complementary Lagrangian pair is para-Hermitian. -/
theorem isParaHermitian_ofIsComplLagrangian (ω : SymplecticForm V) {L₁ L₂ : Submodule ℝ V}
    (h₁ : ω.IsLagrangian L₁) (h₂ : ω.IsLagrangian L₂) (hc : IsCompl L₁ L₂) :
    IsParaHermitian ω (ofIsComplLagrangian ω h₁ h₂ hc) :=
  isParaHermitian_ofIsCompl h₁.isIsotropic h₂.isIsotropic hc
/-- The `+1`-eigenspace of `ofIsComplLagrangian` is `L₁`. -/
@[simp] theorem plusEigenspace_ofIsComplLagrangian (ω : SymplecticForm V) {L₁ L₂ : Submodule ℝ V}
    (h₁ : ω.IsLagrangian L₁) (h₂ : ω.IsLagrangian L₂) (hc : IsCompl L₁ L₂) :
    (ofIsComplLagrangian ω h₁ h₂ hc).plusEigenspace = L₁ := plusEigenspace_ofIsCompl hc
/-- The `-1`-eigenspace of `ofIsComplLagrangian` is `L₂`. -/
@[simp] theorem minusEigenspace_ofIsComplLagrangian (ω : SymplecticForm V) {L₁ L₂ : Submodule ℝ V}
    (h₁ : ω.IsLagrangian L₁) (h₂ : ω.IsLagrangian L₂) (hc : IsCompl L₁ L₂) :
    (ofIsComplLagrangian ω h₁ h₂ hc).minusEigenspace = L₂ := minusEigenspace_ofIsCompl hc

end SplitComplexStructure
end Linear

open scoped ContDiff

/-! ### 2. Smooth split-complex structures and the para-complex Nijenhuis tensor -/

section Smooth

/-- A smooth **split-complex** structure on a manifold `M` (`K² = id` fiberwise). -/
structure SmoothSplitComplexStructure {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying smooth section of the tangent endomorphism bundle. -/
  toEndomorphism :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
  /-- The defining identity `K² = id` on every tangent fiber. -/
  square_eq_one : ∀ x, (toEndomorphism x).comp (toEndomorphism x) = ContinuousLinearMap.id ℝ _

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace SmoothSplitComplexStructure

variable {K K' : SmoothSplitComplexStructure I M}

/-- The underlying smooth endomorphism section determines a smooth split-complex structure. -/
theorem toEndomorphism_injective :
    Function.Injective (toEndomorphism : SmoothSplitComplexStructure I M → _) := by
  rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩ h; subst h; rfl
/-- A smooth split-complex structure acts pointwise on tangent vectors as `K x v`. -/
instance : CoeFun (SmoothSplitComplexStructure I M) fun _ ↦
    (x : M) → TangentSpace I x → TangentSpace I x := ⟨fun K x ↦ K.toEndomorphism x⟩
/-- Two smooth split-complex structures agreeing on every tangent vector are equal. -/
@[ext] theorem ext (h : ∀ (x : M) (v : TangentSpace I x), K x v = K' x v) : K = K' := by
  apply toEndomorphism_injective; ext x v; exact h x v

/-- The pointwise `SplitComplexStructure` induced by `K` on `TangentSpace I x`. -/
def splitComplexStructureAt (K : SmoothSplitComplexStructure I M) (x : M) :
    SplitComplexStructure (TangentSpace I x) where
  toLinearMap := (K.toEndomorphism x).toLinearMap
  square_eq_one := by
    ext v; simpa using congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦ A v)
      (K.square_eq_one x)
/-- The underlying linear map of `K.splitComplexStructureAt x` is `K.toEndomorphism x`. -/
@[simp] theorem splitComplexStructureAt_toLinearMap (K : SmoothSplitComplexStructure I M)
    (x : M) : (K.splitComplexStructureAt x).toLinearMap = (K.toEndomorphism x).toLinearMap := by
  rfl
/-- Evaluating the pointwise split-complex structure agrees with evaluating `K`. -/
theorem splitComplexStructureAt_apply (K : SmoothSplitComplexStructure I M) (x : M)
    (v : TangentSpace I x) : K.splitComplexStructureAt x v = K x v := by rfl
/-- Applying a smooth split-complex structure twice returns the original tangent vector. -/
@[simp] theorem apply_apply (K : SmoothSplitComplexStructure I M) (x : M)
    (v : TangentSpace I x) : K x (K x v) = v := (K.splitComplexStructureAt x).apply_apply v
/-- A smooth split-complex structure is fiberwise injective. -/
theorem injective (K : SmoothSplitComplexStructure I M) (x : M) : Function.Injective (K x) :=
  (K.splitComplexStructureAt x).injective
/-- A smooth split-complex structure is fiberwise surjective. -/
theorem surjective (K : SmoothSplitComplexStructure I M) (x : M) : Function.Surjective (K x) :=
  (K.splitComplexStructureAt x).surjective

/-- The `+1`-eigendistribution of `K` on `M`. -/
def plusDistribution (K : SmoothSplitComplexStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) := (K.splitComplexStructureAt x).plusEigenspace
/-- The `-1`-eigendistribution of `K` on `M`. -/
def minusDistribution (K : SmoothSplitComplexStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) := (K.splitComplexStructureAt x).minusEigenspace
/-- Definitional unfolding of `plusDistribution`. -/
theorem plusDistribution_def (K : SmoothSplitComplexStructure I M) (x : M) :
    K.plusDistribution x = (K.splitComplexStructureAt x).plusEigenspace := by rfl
/-- Definitional unfolding of `minusDistribution`. -/
theorem minusDistribution_def (K : SmoothSplitComplexStructure I M) (x : M) :
    K.minusDistribution x = (K.splitComplexStructureAt x).minusEigenspace := by rfl
/-- `v ∈ K.plusDistribution x` iff `K x v = v`. -/
@[simp] theorem mem_plusDistribution_iff (K : SmoothSplitComplexStructure I M) {x : M}
    {v : TangentSpace I x} : v ∈ K.plusDistribution x ↔ K x v = v :=
  (K.splitComplexStructureAt x).mem_plusEigenspace_iff
/-- `v ∈ K.minusDistribution x` iff `K x v = -v`. -/
@[simp] theorem mem_minusDistribution_iff (K : SmoothSplitComplexStructure I M) {x : M}
    {v : TangentSpace I x} : v ∈ K.minusDistribution x ↔ K x v = -v :=
  (K.splitComplexStructureAt x).mem_minusEigenspace_iff
/-- The `+1`- and `-1`-eigendistributions split every tangent space. -/
theorem isCompl_plusDistribution_minusDistribution (K : SmoothSplitComplexStructure I M)
    (x : M) : IsCompl (K.plusDistribution x) (K.minusDistribution x) :=
  (K.splitComplexStructureAt x).isCompl_plusEigenspace_minusEigenspace

section Regularity

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Applying `K` preserves `C^n` vector fields. -/
theorem contMDiff_apply {n : ℕ∞ω} [ENat.LEInfty n] (K : SmoothSplitComplexStructure I M)
    {b : N → M} {V : ∀ y : N, TangentSpace I (b y)}
    (hV : ContMDiff I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (V y))) :
    ContMDiff I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (K (b y) (V y))) :=
  ((K.toEndomorphism.contMDiff.of_le ENat.LEInfty.out).comp
    ((contMDiff_proj (TangentSpace I)).comp hV)).clm_bundle_apply hV
/-- Applying `K` on a set `s` preserves `C^n` vector fields. -/
theorem contMDiffOn_apply {n : ℕ∞ω} [ENat.LEInfty n] (K : SmoothSplitComplexStructure I M)
    {s : Set N} {b : N → M} {V : ∀ y : N, TangentSpace I (b y)}
    (hV : ContMDiffOn I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (V y)) s) :
    ContMDiffOn I' I.tangent n (fun y ↦ TotalSpace.mk' E (b y) (K (b y) (V y))) s :=
  ((K.toEndomorphism.contMDiff.of_le ENat.LEInfty.out).comp_contMDiffOn
    (((contMDiff_proj (TangentSpace I)).of_le ENat.LEInfty.out).comp_contMDiffOn
      hV)).clm_bundle_apply hV
/-- Applying `K` preserves differentiability at a point. -/
theorem mdifferentiableAt_apply (K : SmoothSplitComplexStructure I M) {b : N → M} {y₀ : N}
    {V : ∀ y : N, TangentSpace I (b y)}
    (hV : MDifferentiableAt I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (V y)) y₀) :
    MDifferentiableAt I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (K (b y) (V y))) y₀ :=
  ((K.toEndomorphism.contMDiff.mdifferentiableAt (by simp)).comp y₀
    ((mdifferentiableAt_totalSpace_iff _ _).1 hV).1).clm_bundle_apply hV
/-- Applying `K` preserves differentiability on a set `s`. -/
theorem mdifferentiableOn_apply (K : SmoothSplitComplexStructure I M) {s : Set N} {b : N → M}
    {V : ∀ y : N, TangentSpace I (b y)}
    (hV : MDifferentiableOn I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (V y)) s) :
    MDifferentiableOn I' I.tangent (fun y ↦ TotalSpace.mk' E (b y) (K (b y) (V y))) s :=
  ((K.toEndomorphism.contMDiff.mdifferentiable (by simp)).comp_mdifferentiableOn
    (((contMDiff_proj (TangentSpace I) (n := ∞)).mdifferentiable
      (by simp)).comp_mdifferentiableOn hV)).clm_bundle_apply hV

end Regularity

/-- Negating a smooth split-complex structure gives another smooth split-complex structure. -/
def neg (K : SmoothSplitComplexStructure I M) : SmoothSplitComplexStructure I M where
  toEndomorphism := -K.toEndomorphism
  square_eq_one x := by ext v; simp

instance : Neg (SmoothSplitComplexStructure I M) := ⟨neg⟩
/-- Definitional unfolding of negation on `SmoothSplitComplexStructure`. -/
theorem neg_def (K : SmoothSplitComplexStructure I M) : -K = K.neg := by rfl
/-- The endomorphism section of `-K` is `-K.toEndomorphism`. -/
@[simp] theorem neg_toEndomorphism (K : SmoothSplitComplexStructure I M) :
    (-K).toEndomorphism = -K.toEndomorphism := by rfl
/-- Evaluating `-K` negates the value of `K`. -/
theorem neg_apply (K : SmoothSplitComplexStructure I M) (x : M) (v : TangentSpace I x) :
    (-K) x v = -K x v := by rfl
/-- Double negation returns the original smooth split-complex structure. -/
@[simp] theorem neg_neg (K : SmoothSplitComplexStructure I M) : -(-K) = K := by ext x v; simp
/-- Negating `K` swaps its `+1`- and `-1`-eigendistributions. -/
@[simp] theorem plusDistribution_neg (K : SmoothSplitComplexStructure I M) :
    (-K).plusDistribution = K.minusDistribution := by funext x; ext v; simp [neg_eq_iff_eq_neg]
/-- Negating `K` swaps its `-1`- and `+1`-eigendistributions. -/
@[simp] theorem minusDistribution_neg (K : SmoothSplitComplexStructure I M) :
    (-K).minusDistribution = K.plusDistribution := by funext x; ext v; simp

/-- A continuous endomorphism `Kc` with `Kc² = id` defines a constant smooth split-complex
structure on a normed space `V`. -/
def const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Kc : V →L[ℝ] V) (hKc : ∀ v, Kc (Kc v) = v) :
    SmoothSplitComplexStructure (modelWithCornersSelf ℝ V) V where
  toEndomorphism :=
    ⟨fun _ ↦ Kc, fun x ↦ by
      rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
      simpa [inCoordinates_tangent_bundle_core_model_space] using
        (contMDiffAt_const (x := x) (c := Kc))⟩
  square_eq_one x := by ext v; exact hKc v
/-- The endomorphism section of a constant smooth split-complex structure has value `Kc`. -/
@[simp] theorem const_toEndomorphism_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Kc : V →L[ℝ] V) (hKc : ∀ v, Kc (Kc v) = v) (x : V) :
    (const Kc hKc).toEndomorphism x = Kc := by rfl
/-- Evaluating a constant smooth split-complex structure applies `Kc`. -/
theorem const_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Kc : V →L[ℝ] V) (hKc : ∀ v, Kc (Kc v) = v) (x v : V) :
    const Kc hKc x v = Kc v :=
  congrArg (fun A : V →L[ℝ] V ↦ A v) (const_toEndomorphism_apply Kc hKc x)

section Nijenhuis

private def splitNijenhuisAux (K : SmoothSplitComplexStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I (fun y ↦ K y (X y)) (fun y ↦ K y (Y y)) x + mlieBracket I X Y x -
    K x (mlieBracket I (fun y ↦ K y (X y)) Y x) -
    K x (mlieBracket I X (fun y ↦ K y (Y y)) x)

private lemma splitNijenhuisAux_swap (K : SmoothSplitComplexStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    K.splitNijenhuisAux X Y x = -K.splitNijenhuisAux Y X x := by
  simp only [splitNijenhuisAux]
  rw [mlieBracket_swap_apply (V := fun y ↦ K y (X y)), mlieBracket_swap_apply (V := X),
    mlieBracket_swap_apply (V := fun y ↦ K y (X y)) (W := Y),
    mlieBracket_swap_apply (V := X) (W := fun y ↦ K y (Y y)), map_neg, map_neg]; abel

private lemma splitNijenhuisAux_apply_left (K : SmoothSplitComplexStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    K.splitNijenhuisAux (fun y ↦ K y (X y)) Y x = -K x (K.splitNijenhuisAux X Y x) := by
  simp only [splitNijenhuisAux, apply_apply, map_sub, map_add]; abel

section Complete

variable [CompleteSpace E]

private theorem splitNijenhuisAux_tensorial₁ (K : SmoothSplitComplexStructure I M)
    (Y : Π x : M, TangentSpace I x) (x : M) :
    TensorialAt I E (K.splitNijenhuisAux · Y x) x where
  smul {f X} hf hX := by
    have hKX := K.mdifferentiableAt_apply hX
    have hKfX : (fun y ↦ K y ((f • X) y)) = f • fun y ↦ K y (X y) := by ext y; simp
    simp only [splitNijenhuisAux, hKfX, mlieBracket_smul_left hf hX, mlieBracket_smul_left hf hKX,
      map_add, map_smul, apply_apply]; module
  add {X X'} hX hX' := by
    have hKX := K.mdifferentiableAt_apply hX; have hKX' := K.mdifferentiableAt_apply hX'
    have hKXX' : (fun y ↦ K y ((X + X') y)) = (fun y ↦ K y (X y)) + fun y ↦ K y (X' y) := by
      ext y; simp
    simp only [splitNijenhuisAux, hKXX', mlieBracket_add_left hX hX',
      mlieBracket_add_left hKX hKX', map_add]; abel

private theorem splitNijenhuisAux_tensorial₂ (K : SmoothSplitComplexStructure I M)
    (X : Π x : M, TangentSpace I x) (x : M) :
    TensorialAt I E (K.splitNijenhuisAux X · x) x where
  smul {f Y} hf hY := by
    rw [K.splitNijenhuisAux_swap X, (K.splitNijenhuisAux_tensorial₁ X x).smul hf hY,
      K.splitNijenhuisAux_swap Y X]; simp
  add {Y Y'} hY hY' := by
    rw [K.splitNijenhuisAux_swap X, (K.splitNijenhuisAux_tensorial₁ X x).add hY hY',
      K.splitNijenhuisAux_swap Y X, K.splitNijenhuisAux_swap Y' X]; abel

end Complete

variable [FiniteDimensional ℝ E]

/-- The **para-complex Nijenhuis tensor** of `K` at `x`:
`N_K(X, Y) = [KX, KY] + [X, Y] - K[KX, Y] - K[X, KY]`. -/
def splitNijenhuis (K : SmoothSplitComplexStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  have := FiniteDimensional.completeSpace ℝ E
  TensorialAt.mkHom₂ (K.splitNijenhuisAux · · x) x
    (fun Y _ ↦ K.splitNijenhuisAux_tensorial₁ Y x)
    (fun X _ ↦ K.splitNijenhuisAux_tensorial₂ X x)

private lemma splitNijenhuis_apply_eq_aux (K : SmoothSplitComplexStructure I M) {x : M}
    {X Y : Π x : M, TangentSpace I x} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    K.splitNijenhuis x (X x) (Y x) = K.splitNijenhuisAux X Y x :=
  TensorialAt.mkHom₂_apply _ _ hX hY

/-- On vector fields differentiable at `x`, `splitNijenhuis` evaluates to
`[KX, KY] + [X, Y] - K[KX, Y] - K[X, KY]`. -/
theorem splitNijenhuis_apply (K : SmoothSplitComplexStructure I M) {x : M}
    {X Y : Π x : M, TangentSpace I x} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    K.splitNijenhuis x (X x) (Y x) =
      mlieBracket I (fun y ↦ K y (X y)) (fun y ↦ K y (Y y)) x + mlieBracket I X Y x -
        K x (mlieBracket I (fun y ↦ K y (X y)) Y x) -
        K x (mlieBracket I X (fun y ↦ K y (Y y)) x) :=
  K.splitNijenhuis_apply_eq_aux hX hY

private lemma splitNijenhuis_apply_extend (K : SmoothSplitComplexStructure I M) {x : M}
    (v w : TangentSpace I x) :
    K.splitNijenhuis x v w = K.splitNijenhuisAux (extend E v) (extend E w) x := by
  conv_lhs => rw [← extend_apply_self E v, ← extend_apply_self E w]
  exact K.splitNijenhuis_apply_eq_aux (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..)

/-- The para-complex Nijenhuis tensor is skew-symmetric. -/
theorem splitNijenhuis_antisymm (K : SmoothSplitComplexStructure I M) {x : M}
    (v w : TangentSpace I x) : K.splitNijenhuis x v w = -K.splitNijenhuis x w v := by
  rw [splitNijenhuis_apply_extend, splitNijenhuis_apply_extend, splitNijenhuisAux_swap]
/-- The para-complex Nijenhuis tensor vanishes on the diagonal. -/
@[simp] theorem splitNijenhuis_self (K : SmoothSplitComplexStructure I M) {x : M}
    (v : TangentSpace I x) : K.splitNijenhuis x v v = 0 := by
  linear_combination (norm := module) (2⁻¹ : ℝ) • K.splitNijenhuis_antisymm v v
/-- The para-complex Nijenhuis tensor anti-commutes with `K` in its first argument. -/
@[simp] theorem splitNijenhuis_apply_left (K : SmoothSplitComplexStructure I M) {x : M}
    (v w : TangentSpace I x) :
    K.splitNijenhuis x (K x v) w = -K x (K.splitNijenhuis x v w) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hKX := K.mdifferentiableAt_apply (mdifferentiableAt_extend I E v)
  conv_lhs => rw [← extend_apply_self E v, ← extend_apply_self E w]
  rw [K.splitNijenhuis_apply_eq_aux hKX (mdifferentiableAt_extend ..),
    splitNijenhuisAux_apply_left, splitNijenhuis_apply_extend]
/-- The para-complex Nijenhuis tensor anti-commutes with `K` in its second argument. -/
@[simp] theorem splitNijenhuis_apply_right (K : SmoothSplitComplexStructure I M) {x : M}
    (v w : TangentSpace I x) :
    K.splitNijenhuis x v (K x w) = -K x (K.splitNijenhuis x v w) := by
  rw [K.splitNijenhuis_antisymm, K.splitNijenhuis_apply_left, K.splitNijenhuis_antisymm w v]; simp
/-- Applying `K` to both arguments leaves the para-complex Nijenhuis tensor invariant. -/
theorem splitNijenhuis_apply_both (K : SmoothSplitComplexStructure I M) {x : M}
    (v w : TangentSpace I x) : K.splitNijenhuis x (K x v) (K x w) = K.splitNijenhuis x v w := by
  rw [K.splitNijenhuis_apply_left, K.splitNijenhuis_apply_right]; simp
/-- The para-complex Nijenhuis tensor vanishes on `K.plusDistribution x` and
`K.minusDistribution x`. -/
theorem splitNijenhuis_eq_zero_of_mem_plus_of_mem_minus (K : SmoothSplitComplexStructure I M)
    {x : M} {v w : TangentSpace I x} (hv : v ∈ K.plusDistribution x)
    (hw : w ∈ K.minusDistribution x) : K.splitNijenhuis x v w = 0 := by
  rw [mem_plusDistribution_iff] at hv; rw [mem_minusDistribution_iff] at hw
  have h1 := K.splitNijenhuis_apply_left v w; have h2 := K.splitNijenhuis_apply_right v w
  rw [hv] at h1; rw [hw, map_neg] at h2
  have h2v : (2 : ℝ) • K.splitNijenhuis x v w = 0 := by
    rw [two_smul, ← add_eq_zero_iff_eq_neg.2 (h1.trans h2.symm)]
  exact (smul_eq_zero.1 h2v).resolve_left (by norm_num)
/-- The para-complex Nijenhuis tensor vanishes on `K.minusDistribution x` and
`K.plusDistribution x`. -/
theorem splitNijenhuis_eq_zero_of_mem_minus_of_mem_plus (K : SmoothSplitComplexStructure I M)
    {x : M} {v w : TangentSpace I x} (hv : v ∈ K.minusDistribution x)
    (hw : w ∈ K.plusDistribution x) : K.splitNijenhuis x v w = 0 := by
  rw [K.splitNijenhuis_antisymm,
    K.splitNijenhuis_eq_zero_of_mem_plus_of_mem_minus hw hv, neg_zero]
/-- `K` and `-K` have the same para-complex Nijenhuis tensor. -/
@[simp] theorem splitNijenhuis_neg (K : SmoothSplitComplexStructure I M) (x : M) :
    (-K).splitNijenhuis x = K.splitNijenhuis x := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [splitNijenhuis_apply_extend, splitNijenhuis_apply_extend]
  simp only [splitNijenhuisAux, neg_apply, ← Pi.neg_def, mlieBracket_neg_left,
    mlieBracket_neg_right, map_neg]; abel

/-- The para-complex Nijenhuis tensor vanishes everywhere iff
`[KX, KY] + [X, Y] = K[KX, Y] + K[X, KY]` for all differentiable vector fields. -/
theorem splitNijenhuis_eq_zero_iff (K : SmoothSplitComplexStructure I M) :
    K.splitNijenhuis = 0 ↔ ∀ {X Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
        mlieBracket I (fun y ↦ K y (X y)) (fun y ↦ K y (Y y)) x + mlieBracket I X Y x =
          K x (mlieBracket I (fun y ↦ K y (X y)) Y x) +
            K x (mlieBracket I X (fun y ↦ K y (Y y)) x) := by
  refine ⟨fun h X Y x hX hY ↦ ?_, fun h ↦ funext fun x ↦ ContinuousLinearMap.ext fun v ↦
      ContinuousLinearMap.ext fun w ↦ ?_⟩
  · have h' := K.splitNijenhuis_apply hX hY; rw [h, Pi.zero_apply, zero_apply, zero_apply] at h'
    exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans h'.symm)
  · rw [splitNijenhuis_apply_extend, splitNijenhuisAux,
      h (mdifferentiableAt_extend ..) (mdifferentiableAt_extend ..)]
    simp only [Pi.zero_apply, zero_apply]; abel

/-- A constant smooth split-complex structure on a finite-dimensional real normed space has
vanishing para-complex Nijenhuis tensor. -/
@[simp] theorem splitNijenhuis_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Kc : V →L[ℝ] V) (hKc : ∀ v, Kc (Kc v) = v) (x : V) :
    (const Kc hKc).splitNijenhuis x = 0 := by
  have hconst (u : V) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (V := fun _ ↦ u) (x := x) (n := 1)).mpr
      contDiffAt_const).mdifferentiableAt one_ne_zero
  have hK (u : V) : (fun y ↦ const Kc hKc y ((fun _ : V ↦ u) y)) = fun _ : V ↦ Kc u :=
    funext fun y ↦ const_apply Kc hKc y u
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  let v' : V := v; let w' : V := w
  change (const Kc hKc).splitNijenhuis x ((fun _ : V ↦ v') x) ((fun _ : V ↦ w') x) = 0
  rw [(const Kc hKc).splitNijenhuis_apply (hconst v') (hconst w'), hK v', hK w']
  simp only [mlieBracket_const_model_space, add_zero]
  change (0 : TangentSpace 𝓘(ℝ, V) x) - const Kc hKc x (0 : V) - const Kc hKc x (0 : V) = 0
  have h0 : const Kc hKc x (0 : V) = (0 : TangentSpace 𝓘(ℝ, V) x) := by
    rw [const_apply, map_zero]; rfl
  rw [h0, sub_zero, sub_zero]

/-- **Integrability of `K` via its eigendistributions.** On a finite-dimensional manifold,
`K.splitNijenhuis = 0` iff both `K.plusDistribution` and `K.minusDistribution` are involutive. -/
theorem splitNijenhuis_eq_zero_iff_isInvolutive (K : SmoothSplitComplexStructure I M) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    K.splitNijenhuis = 0 ↔
      IsInvolutiveDistribution I K.plusDistribution ∧
        IsInvolutiveDistribution I K.minusDistribution := by
  dsimp only; let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hplus_of : ∀ K' : SmoothSplitComplexStructure I M,
      K'.splitNijenhuis = 0 → IsInvolutiveDistribution I K'.plusDistribution := by
    intro K' hN; rw [isInvolutiveDistribution_iff]; intro U hU V W hV hW hVD hWD x hx
    have hUx := hU.mem_nhds hx
    have hKV : (fun y ↦ K' y (V y)) =ᶠ[𝓝 x] V :=
      eventually_of_mem hUx fun y hy ↦ (K'.mem_plusDistribution_iff).1 (hVD y hy)
    have hKW : (fun y ↦ K' y (W y)) =ᶠ[𝓝 x] W :=
      eventually_of_mem hUx fun y hy ↦ (K'.mem_plusDistribution_iff).1 (hWD y hy)
    have h0 := K'.splitNijenhuis_apply (hV.mdifferentiableAt hUx) (hW.mdifferentiableAt hUx)
    rw [hN, Pi.zero_apply, zero_apply, zero_apply, hKV.mlieBracket_vectorField_eq hKW,
      hKV.mlieBracket_vectorField_eq (EventuallyEq.refl _ W),
      (EventuallyEq.refl _ V).mlieBracket_vectorField_eq hKW] at h0
    have hKbr : (2 : ℝ) • K' x (mlieBracket I V W x) = (2 : ℝ) • mlieBracket I V W x := by
      rw [two_smul, two_smul, ← sub_eq_zero]
      exact (by abel : K' x (mlieBracket I V W x) + K' x (mlieBracket I V W x) -
        (mlieBracket I V W x + mlieBracket I V W x) =
        -(mlieBracket I V W x + mlieBracket I V W x - K' x (mlieBracket I V W x) -
          K' x (mlieBracket I V W x))).trans (neg_eq_zero.2 h0.symm)
    rw [mem_plusDistribution_iff]
    exact smul_right_injective (TangentSpace I x) (by norm_num : (2 : ℝ) ≠ 0) hKbr
  refine ⟨fun hN ↦ ⟨hplus_of K hN, ?_⟩, fun ⟨hplus, hminus⟩ ↦ ?_⟩
  · have hNneg : (-K).splitNijenhuis = 0 := funext fun y ↦ by rw [splitNijenhuis_neg, hN]
    simpa [plusDistribution_neg] using hplus_of (-K) hNneg
  · refine funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
    let e := trivializationAt E (TangentSpace I) x; let U := e.baseSet
    have hU : IsOpen U := e.open_baseSet; have hxU : x ∈ U := mem_baseSet_trivializationAt' x
    have hU_nhds := hU.mem_nhds hxU
    let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
    let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    let uE (u : TangentSpace I x) : E := e.continuousLinearMapAt ℝ x u
    let pPart (u : TangentSpace I x) (y : M) : TangentSpace I y :=
      (2⁻¹ : ℝ) • (e.symm y (uE u) + K y (e.symm y (uE u)))
    let mPart (u : TangentSpace I x) (y : M) : TangentSpace I y :=
      (2⁻¹ : ℝ) • (e.symm y (uE u) - K y (e.symm y (uE u)))
    have hpCont (u : TangentSpace I x) : MDiff[U] (T% (pPart u)) :=
      let hs := TauCeti.Manifold.contMDiffOn_symm_baseSet (n := ∞) (e := e) (I := I) (uE u)
      ((hs.add_section (K.contMDiffOn_apply hs)).const_smul_section).mdifferentiableOn (by simp)
    have hmCont (u : TangentSpace I x) : MDiff[U] (T% (mPart u)) :=
      let hs := TauCeti.Manifold.contMDiffOn_symm_baseSet (n := ∞) (e := e) (I := I) (uE u)
      ((hs.sub_section (K.contMDiffOn_apply hs)).const_smul_section).mdifferentiableOn (by simp)
    have hpMem (u : TangentSpace I x) : ∀ y ∈ U, pPart u y ∈ K.plusDistribution y := fun y _ ↦
      (K.plusDistribution y).smul_mem _
        ((K.splitComplexStructureAt y).add_apply_mem_plusEigenspace _)
    have hmMem (u : TangentSpace I x) : ∀ y ∈ U, mPart u y ∈ K.minusDistribution y := fun y _ ↦
      (K.minusDistribution y).smul_mem _
        ((K.splitComplexStructureAt y).sub_apply_mem_minusEigenspace _)
    have hN11 : K.splitNijenhuis x (pPart v x) (pPart w x) = 0 := by
      rw [K.splitNijenhuis_apply ((hpCont v).mdifferentiableAt hU_nhds)
        ((hpCont w).mdifferentiableAt hU_nhds)]
      have hKpV : (fun y ↦ K y (pPart v y)) =ᶠ[𝓝 x] pPart v :=
        eventually_of_mem hU_nhds fun y hy ↦ (K.mem_plusDistribution_iff).1 (hpMem v y hy)
      have hKpW : (fun y ↦ K y (pPart w y)) =ᶠ[𝓝 x] pPart w :=
        eventually_of_mem hU_nhds fun y hy ↦ (K.mem_plusDistribution_iff).1 (hpMem w y hy)
      rw [hKpV.mlieBracket_vectorField_eq hKpW,
        hKpV.mlieBracket_vectorField_eq (EventuallyEq.refl _ (pPart w)),
        (EventuallyEq.refl _ (pPart v)).mlieBracket_vectorField_eq hKpW,
        (K.mem_plusDistribution_iff).1 (hplus.mlieBracket_mem hU (hpCont v) (hpCont w)
          (hpMem v) (hpMem w) hxU)]; abel
    have hN22 : K.splitNijenhuis x (mPart v x) (mPart w x) = 0 := by
      rw [K.splitNijenhuis_apply ((hmCont v).mdifferentiableAt hU_nhds)
        ((hmCont w).mdifferentiableAt hU_nhds)]
      have hKmV : (fun y ↦ K y (mPart v y)) =ᶠ[𝓝 x] -mPart v :=
        eventually_of_mem hU_nhds fun y hy ↦ (K.mem_minusDistribution_iff).1 (hmMem v y hy)
      have hKmW : (fun y ↦ K y (mPart w y)) =ᶠ[𝓝 x] -mPart w :=
        eventually_of_mem hU_nhds fun y hy ↦ (K.mem_minusDistribution_iff).1 (hmMem w y hy)
      rw [hKmV.mlieBracket_vectorField_eq hKmW,
        hKmV.mlieBracket_vectorField_eq (EventuallyEq.refl _ (mPart w)),
        (EventuallyEq.refl _ (mPart v)).mlieBracket_vectorField_eq hKmW, mlieBracket_neg_left,
        mlieBracket_neg_right, mlieBracket_neg_left]
      have hbr_m : K x (mlieBracket I (mPart v) (mPart w) x) =
          -mlieBracket I (mPart v) (mPart w) x :=
        (K.mem_minusDistribution_iff).1 (hminus.mlieBracket_mem hU (hmCont v)
          (hmCont w) (hmMem v) (hmMem w) hxU)
      simp only [(K.toEndomorphism x).map_neg]
      rw [show (K.toEndomorphism x) (mlieBracket I (mPart v) (mPart w) x) =
        K x (mlieBracket I (mPart v) (mPart w) x) from rfl, hbr_m]; abel
    have hdec (u : TangentSpace I x) : u = pPart u x + mPart u x := by
      have hs : e.symm x (uE u) = u := by
        rw [TangentBundle.trivializationAt_symm_apply_self]
        exact TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self x u
      dsimp only [pPart, mPart]
      rw [hs]; module
    rw [hdec v, hdec w]
    simp only [map_add, add_apply, hN11, hN22,
      K.splitNijenhuis_eq_zero_of_mem_plus_of_mem_minus (hpMem v x hxU) (hmMem w x hxU),
      K.splitNijenhuis_eq_zero_of_mem_minus_of_mem_plus (hmMem v x hxU) (hpMem w x hxU),
      add_zero, Pi.zero_apply, zero_apply]

end Nijenhuis
end SmoothSplitComplexStructure
end Smooth

/-! ### 3. Para-Kähler manifolds and equivalence with bi-Lagrangian foliations -/

section ParaKahler

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth two-form `σ` and a smooth split-complex structure `K` are **para-Hermitian**
when `σ_x(K_x v, K_x w) = -σ_x(v, w)` on every tangent space. -/
def isParaHermitianForm (σ : SmoothTwoForm I M) (K : SmoothSplitComplexStructure I M) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    SmoothBundleForm.eval₂ σ x (K x v) (K x w) = -SmoothBundleForm.eval₂ σ x v w
/-- Definitional unfolding of `SymplecticGeometry.isParaHermitianForm`. -/
theorem isParaHermitianForm_def (σ : SmoothTwoForm I M) (K : SmoothSplitComplexStructure I M) :
    isParaHermitianForm σ K =
      ∀ (x : M) (v w : TangentSpace I x),
        SmoothBundleForm.eval₂ σ x (K x v) (K x w) = -SmoothBundleForm.eval₂ σ x v w := by rfl
/-- Characterization of `SymplecticGeometry.isParaHermitianForm`. -/
theorem isParaHermitianForm_iff (σ : SmoothTwoForm I M) (K : SmoothSplitComplexStructure I M) :
    isParaHermitianForm σ K ↔
      ∀ (x : M) (v w : TangentSpace I x), σ.eval₂ x (K x v) (K x w) = -σ.eval₂ x v w := Iff.rfl
/-- Para-Hermitian compatibility of `σ` and `K` is equivalent to skew-adjointness of `K`. -/
theorem isParaHermitianForm_iff_add_eq_zero (σ : SmoothTwoForm I M)
    (K : SmoothSplitComplexStructure I M) :
    isParaHermitianForm σ K ↔
      ∀ (x : M) (v w : TangentSpace I x), σ.eval₂ x (K x v) w + σ.eval₂ x v (K x w) = 0 := by
  constructor <;> intro h x v w <;>
    · have h1 := h x v (K x w); rw [K.apply_apply] at h1; linarith
/-- For fiberwise nondegenerate `σ`, `isParaHermitianForm σ K` is fiberwise `IsParaHermitian`. -/
theorem isParaHermitianForm_iff_forall_isParaHermitian {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate) (K : SmoothSplitComplexStructure I M) :
    isParaHermitianForm σ K ↔
      ∀ x : M, IsParaHermitian (hσ.symplecticFormAt x) (K.splitComplexStructureAt x) := by
  constructor <;> intro h x v w <;>
    simpa only [IsNondegenerate.symplecticFormAt_apply,
      SmoothSplitComplexStructure.splitComplexStructureAt_apply] using h x v w

section FiniteDimensional
variable [FiniteDimensional ℝ E]

/-- A **para-Kähler structure** on `(M, σ, K)` consists of a symplectic two-form `σ`, a smooth
split-complex structure `K` that is para-Hermitian for `σ`, and `K.splitNijenhuis = 0`. -/
structure IsParaKahler (σ : SmoothTwoForm I M) (K : SmoothSplitComplexStructure I M) : Prop where
  /-- The two-form `σ` is symplectic (closed and fiberwise nondegenerate). -/
  isSymplectic : σ.IsSymplectic
  /-- The split-complex structure `K` is para-Hermitian with respect to `σ`. -/
  isParaHermitian : isParaHermitianForm σ K
  /-- The para-complex Nijenhuis tensor of `K` vanishes identically. -/
  nijenhuis_eq_zero : K.splitNijenhuis = 0
/-- Characterization of `SymplecticGeometry.IsParaKahler`. -/
theorem isParaKahler_iff (σ : SmoothTwoForm I M) (K : SmoothSplitComplexStructure I M) :
    IsParaKahler σ K ↔ σ.IsSymplectic ∧ isParaHermitianForm σ K ∧ K.splitNijenhuis = 0 :=
  ⟨fun h ↦ ⟨h.isSymplectic, h.isParaHermitian, h.nijenhuis_eq_zero⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩
/-- Every para-Kähler structure has an involutive `+1`-eigendistribution. -/
theorem IsParaKahler.isInvolutiveDistribution_plusDistribution {σ : SmoothTwoForm I M}
    {K : SmoothSplitComplexStructure I M} (h : IsParaKahler σ K) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    IsInvolutiveDistribution I K.plusDistribution :=
  (K.splitNijenhuis_eq_zero_iff_isInvolutive.1 h.nijenhuis_eq_zero).1
/-- Every para-Kähler structure has an involutive `-1`-eigendistribution. -/
theorem IsParaKahler.isInvolutiveDistribution_minusDistribution {σ : SmoothTwoForm I M}
    {K : SmoothSplitComplexStructure I M} (h : IsParaKahler σ K) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    IsInvolutiveDistribution I K.minusDistribution :=
  (K.splitNijenhuis_eq_zero_iff_isInvolutive.1 h.nijenhuis_eq_zero).2

/-- **Para-Kähler implies bi-Lagrangian.** Given a para-Kähler structure `(σ, K)` and two
foliations `(F₁, F₂)` matching `K.plusDistribution` and `K.minusDistribution`, `(F₁, F₂)` is a
bi-Lagrangian structure on `(M, σ)`. -/
theorem IsParaKahler.isBiLagrangian {σ : SmoothTwoForm I M}
    {K : SmoothSplitComplexStructure I M} (h : IsParaKahler σ K)
    {n₁ n₂ : ℕ∞ω} [IsManifold I (n₁ + 1) M] [IsManifold I (n₂ + 1) M] {k₁ k₂ : ℕ}
    (F₁ : Foliation I n₁ M k₁) (F₂ : Foliation I n₂ M k₂)
    (hF₁ : F₁.distribution = K.plusDistribution)
    (hF₂ : F₂.distribution = K.minusDistribution) :
    IsBiLagrangian h.isSymplectic.isNondegenerate F₁ F₂ := by
  have hph := (isParaHermitianForm_iff_forall_isParaHermitian
    h.isSymplectic.isNondegenerate K).1 h.isParaHermitian
  refine ⟨(isLagrangianFoliation_def _ _).mpr fun x ↦ ?_,
    (isLagrangianFoliation_def _ _).mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hF₁]; exact (hph x).isLagrangian_plusEigenspace
  · rw [hF₂]; exact (hph x).isLagrangian_minusEigenspace
  · rw [hF₁, hF₂]; exact K.isCompl_plusDistribution_minusDistribution x

private theorem isContMDiffDistribution_plusDistribution_of_isParaHermitian
    [IsManifold I (∞ + 1) M] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {K : SmoothSplitComplexStructure I M} (hph : isParaHermitianForm σ K) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
    IsContMDiffDistribution I ∞ (finrank ℝ E / 2) K.plusDistribution := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hph_at := (isParaHermitianForm_iff_forall_isParaHermitian hσ K).1 hph
  have hrank_p : ∀ x : M, finrank ℝ (K.plusDistribution x) = finrank ℝ E / 2 := fun x ↦ by
    have h2 := (hph_at x).two_mul_finrank_plusEigenspace
    rw [← K.plusDistribution_def x, finrank_tangentSpace] at h2; omega
  have hrank_m : ∀ x : M, finrank ℝ (K.minusDistribution x) = finrank ℝ E / 2 := fun x ↦ by
    have h2 := (hph_at x).two_mul_finrank_minusEigenspace
    rw [← K.minusDistribution_def x, finrank_tangentSpace] at h2; omega
  rw [isContMDiffDistribution_iff]; intro x₀
  let r := finrank ℝ E / 2; let e := trivializationAt E (TangentSpace I) x₀
  have hx₀e : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let b₁ : Basis (Fin r) ℝ (K.plusDistribution x₀) :=
    (Module.finBasis ℝ (K.plusDistribution x₀)).reindex (finCongr (hrank_p x₀))
  let b₂ : Basis (Fin r) ℝ (K.minusDistribution x₀) :=
    (Module.finBasis ℝ (K.minusDistribution x₀)).reindex (finCongr (hrank_m x₀))
  let u₁ : Fin r → E := fun i ↦ e.continuousLinearMapAt ℝ x₀ (b₁ i : TangentSpace I x₀)
  let u₂ : Fin r → E := fun j ↦ e.continuousLinearMapAt ℝ x₀ (b₂ j : TangentSpace I x₀)
  let X : Fin r → Π y : M, TangentSpace I y := fun i y ↦
    (2⁻¹ : ℝ) • (e.symm y (u₁ i) + K y (e.symm y (u₁ i)))
  let Y : Fin r → Π y : M, TangentSpace I y := fun j y ↦
    (2⁻¹ : ℝ) • (e.symm y (u₂ j) - K y (e.symm y (u₂ j)))
  have hX_cont : ∀ i, CMDiff[e.baseSet] ∞ (T% (X i)) := fun i ↦ by
    have hs := TauCeti.Manifold.contMDiffOn_symm_baseSet (n := ∞) (e := e) (I := I) (u₁ i)
    exact (hs.add_section (K.contMDiffOn_apply hs)).const_smul_section
  have hY_cont : ∀ j, CMDiff[e.baseSet] ∞ (T% (Y j)) := fun j ↦ by
    have hs := TauCeti.Manifold.contMDiffOn_symm_baseSet (n := ∞) (e := e) (I := I) (u₂ j)
    exact (hs.sub_section (K.contMDiffOn_apply hs)).const_smul_section
  let Z : (Fin r ⊕ Fin r) → Π y : M, TangentSpace I y := Sum.elim X Y
  let A : M → ((Fin r ⊕ Fin r) → ℝ) →L[ℝ] E := fun y ↦
    ∑ s, ContinuousLinearMap.smulRight (ContinuousLinearMap.proj s) (e ⟨y, Z s y⟩).2
  have hA_cont : ContMDiffOn I 𝓘(ℝ, ((Fin r ⊕ Fin r) → ℝ) →L[ℝ] E) ∞ A e.baseSet :=
    contMDiffOn_finsetSum fun s _ ↦
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ((Fin r ⊕ Fin r) → ℝ) E
        (ContinuousLinearMap.proj s)).contDiff (n := ∞)).contMDiff.comp_contMDiffOn
          (contMDiff_snd.comp_contMDiffOn (e.contMDiffOn.comp
            (Sum.rec hX_cont hY_cont s) fun y hy ↦ e.mem_source.mpr hy))
  have hA_apply (y : M) (hy : y ∈ e.baseSet) (c : (Fin r ⊕ Fin r) → ℝ) :
      A y c = e.continuousLinearMapAt ℝ y (∑ s, c s • Z s y) := by
    have h := e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy
    simp only [A, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, ← h, map_sum, map_smul]
  have hX₀ : ∀ i, X i x₀ = (b₁ i : TangentSpace I x₀) := fun i ↦ by
    have hmem := (K.mem_plusDistribution_iff).1 (b₁ i).property
    dsimp only [X]; rw [TangentBundle.trivializationAt_symm_apply_self]
    dsimp only [u₁]; rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
    change (2⁻¹ : ℝ) • ((b₁ i : TangentSpace I x₀) + K x₀ (b₁ i : TangentSpace I x₀)) = _
    rw [hmem]; module
  have hY₀ : ∀ j, Y j x₀ = (b₂ j : TangentSpace I x₀) := fun j ↦ by
    have hmem := (K.mem_minusDistribution_iff).1 (b₂ j).property
    dsimp only [Y]; rw [TangentBundle.trivializationAt_symm_apply_self]
    dsimp only [u₂]; rw [TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self]
    change (2⁻¹ : ℝ) • ((b₂ j : TangentSpace I x₀) - K x₀ (b₂ j : TangentSpace I x₀)) = _
    rw [hmem]; module
  have hZ₀_lin : LinearIndependent ℝ (Z · x₀) := by
    rw [Fintype.linearIndependent_iff]; intro c hc s
    have hsum : ∑ i : Fin r, c (Sum.inl i) • (b₁ i : TangentSpace I x₀) +
        ∑ j : Fin r, c (Sum.inr j) • (b₂ j : TangentSpace I x₀) = 0 := by
      simpa [Z, Fintype.sum_sum_type, hX₀, hY₀] using hc
    have hz1 : ∑ i : Fin r, c (Sum.inl i) • (b₁ i : TangentSpace I x₀) = 0 :=
      Submodule.disjoint_def.1 (K.isCompl_plusDistribution_minusDistribution x₀).disjoint _
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₁ i).property)
        ((eq_neg_of_add_eq_zero_left hsum) ▸ (K.minusDistribution x₀).neg_mem
          (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b₂ j).property))
    have hz2 : ∑ j : Fin r, c (Sum.inr j) • (b₂ j : TangentSpace I x₀) = 0 := by
      rwa [hz1, zero_add] at hsum
    rcases s with i | j
    · exact Fintype.linearIndependent_iff.1 (b₁.linearIndependent.map' _
        (K.plusDistribution x₀).ker_subtype) (fun i ↦ c (Sum.inl i)) hz1 i
    · exact Fintype.linearIndependent_iff.1 (b₂.linearIndependent.map' _
        (K.minusDistribution x₀).ker_subtype) (fun j ↦ c (Sum.inr j)) hz2 j
  have hA₀_inj : Function.Injective (A x₀) := fun c c' hcc' ↦ by
    have h1 : ∑ s, c s • Z s x₀ = ∑ s, c' s • Z s x₀ := by
      have hL := congrArg (e.symmL ℝ x₀) hcc'
      rwa [hA_apply x₀ hx₀e, hA_apply x₀ hx₀e,
        e.symmL_continuousLinearMapAt hx₀e, e.symmL_continuousLinearMapAt hx₀e] at hL
    have hsum : ∑ s, (c s - c' s) • Z s x₀ = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact h1
    ext s
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hZ₀_lin (fun s ↦ c s - c' s) hsum s)
  have hA₀_surj : Function.Surjective (A x₀ : ((Fin r ⊕ Fin r) → ℝ) →ₗ[ℝ] E) := by
    have hdim : finrank ℝ ((Fin r ⊕ Fin r) → ℝ) = finrank ℝ E := by
      have h2r := (hph_at x₀).two_mul_finrank_plusEigenspace; rw [finrank_tangentSpace] at h2r
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]; omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hA₀_inj
  let E₀ : ((Fin r ⊕ Fin r) → ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (A x₀ : ((Fin r ⊕ Fin r) → ℝ) →ₗ[ℝ] E)
      ⟨hA₀_inj, hA₀_surj⟩).toContinuousLinearEquiv
  let U := {y ∈ e.baseSet | A y ∈ range ((↑) : (((Fin r ⊕ Fin r) → ℝ) ≃L[ℝ] E) → _)}
  have hX_lin : ∀ {y}, y ∈ U → LinearIndependent ℝ (X · y) := fun {y} ⟨hy1, Ey, hEy⟩ ↦
    Fintype.linearIndependent_iff.2 fun c hc i ↦ by
      have hc' : ∑ s, Sum.elim c 0 s • Z s y = 0 := by
        simpa [Z, Fintype.sum_sum_type] using hc
      have he0 : Ey (Sum.elim c 0) = 0 := by
        rw [← ContinuousLinearEquiv.coe_coe, hEy, hA_apply y hy1, hc', map_zero]
      exact congrFun (Ey.injective (he0.trans (map_zero _).symm)) (Sum.inl i)
  refine ⟨U, hA_cont.continuousOn.isOpen_inter_preimage e.open_baseSet
      ContinuousLinearEquiv.isOpen, ⟨hx₀e, E₀, rfl⟩, X,
      ⟨fun i ↦ (hX_cont i).mono (sep_subset _ _), fun hy ↦ hX_lin hy, fun {y} hy ↦ ?_⟩⟩
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact (K.plusDistribution y).smul_mem _
      ((K.splitComplexStructureAt y).add_apply_mem_plusEigenspace _)
  · rw [finrank_span_eq_card (hX_lin hy), Fintype.card_fin, hrank_p y]

/-- Given a para-Kähler structure `(σ, K)` on `M`, `K.plusDistribution` is a smooth foliation
of rank `finrank ℝ E / 2`. -/
def IsParaKahler.plusFoliation [IsManifold I (∞ + 1) M] {σ : SmoothTwoForm I M}
    {K : SmoothSplitComplexStructure I M} (h : IsParaKahler σ K) :
    Foliation I ∞ M (finrank ℝ E / 2) where
  one_le := by simp
  distribution := K.plusDistribution
  isContMDiffDistribution :=
    isContMDiffDistribution_plusDistribution_of_isParaHermitian
      h.isSymplectic.isNondegenerate h.isParaHermitian
  isInvolutiveDistribution := h.isInvolutiveDistribution_plusDistribution

/-- Given a para-Kähler structure `(σ, K)` on `M`, `K.minusDistribution` is a smooth foliation
of rank `finrank ℝ E / 2`. -/
def IsParaKahler.minusFoliation [IsManifold I (∞ + 1) M] {σ : SmoothTwoForm I M}
    {K : SmoothSplitComplexStructure I M} (h : IsParaKahler σ K) :
    Foliation I ∞ M (finrank ℝ E / 2) where
  one_le := by simp
  distribution := K.minusDistribution
  isContMDiffDistribution := by
    have hph : isParaHermitianForm σ (-K) := fun x v w ↦ by
      change σ.eval₂ x ((-K) x v) ((-K) x w) = -σ.eval₂ x v w
      rw [SmoothSplitComplexStructure.neg_apply, SmoothSplitComplexStructure.neg_apply,
        SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_neg_right, neg_neg]
      exact h.isParaHermitian x v w
    simpa [SmoothSplitComplexStructure.plusDistribution_neg] using
      isContMDiffDistribution_plusDistribution_of_isParaHermitian
        h.isSymplectic.isNondegenerate hph
  isInvolutiveDistribution := h.isInvolutiveDistribution_minusDistribution

/-- The `+1`- and `-1`-eigenfoliations of a para-Kähler structure form a bi-Lagrangian pair. -/
theorem IsParaKahler.isBiLagrangian_foliations [IsManifold I (∞ + 1) M] {σ : SmoothTwoForm I M}
    {K : SmoothSplitComplexStructure I M} (h : IsParaKahler σ K) :
    IsBiLagrangian h.isSymplectic.isNondegenerate h.plusFoliation h.minusFoliation :=
  h.isBiLagrangian h.plusFoliation h.minusFoliation rfl rfl

section Converse

variable [IsManifold I (∞ + 1) M]

private def pointwiseSplitEndomorphism {k₁ k₂ : ℕ}
    (F₁ : Foliation I ∞ M k₁) (F₂ : Foliation I ∞ M k₂)
    (hc : ∀ x, IsCompl (F₁.distribution x) (F₂.distribution x)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  have : T2Space (TangentSpace I x) := FiberBundle.t2Space E (TangentSpace I) x
  have : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  LinearMap.toContinuousLinearMap (SplitComplexStructure.ofIsCompl (hc x)).toLinearMap

private lemma contMDiff_pointwiseSplitEndomorphism {k₁ k₂ : ℕ}
    (F₁ : Foliation I ∞ M k₁) (F₂ : Foliation I ∞ M k₂)
    (hc : ∀ x, IsCompl (F₁.distribution x) (F₂.distribution x)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (pointwiseSplitEndomorphism F₁ F₂ hc x)) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro x₀
  obtain ⟨U₁, hU₁, hx₀U₁, X, hX⟩ := isContMDiffDistribution_iff.1 F₁.isContMDiffDistribution x₀
  obtain ⟨U₂, hU₂, hx₀U₂, Y, hY⟩ := isContMDiffDistribution_iff.1 F₂.isContMDiffDistribution x₀
  let e := trivializationAt E (TangentSpace I) x₀; let U := U₁ ∩ U₂ ∩ e.baseSet
  have hU : IsOpen U := (hU₁.inter hU₂).inter e.open_baseSet
  have hx₀U : x₀ ∈ U := ⟨⟨hx₀U₁, hx₀U₂⟩, FiberBundle.mem_baseSet_trivializationAt' x₀⟩
  let A₁ : M → (Fin k₁ → ℝ) →L[ℝ] E := IsSubbundleFrameOn.trivOperator ℝ E X x₀
  let A₂ : M → (Fin k₂ → ℝ) →L[ℝ] E := IsSubbundleFrameOn.trivOperator ℝ E Y x₀
  let A : M → ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) →L[ℝ] E := fun y ↦
    (A₁ y).comp (ContinuousLinearMap.fst ℝ _ _) + (A₂ y).comp (ContinuousLinearMap.snd ℝ _ _)
  have hA_cont : ContMDiffOn I 𝓘(ℝ, ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) →L[ℝ] E) ∞ A U :=
    (((hX.contMDiffOn_trivOperator x₀).mono fun _ (hy : _ ∈ U) ↦ ⟨hy.1.1, hy.2⟩).clm_comp
      contMDiffOn_const).add
      (((hY.contMDiffOn_trivOperator x₀).mono fun _ (hy : _ ∈ U) ↦ ⟨hy.1.2, hy.2⟩).clm_comp
        contMDiffOn_const)
  have hA_apply (y : M) (hy : y ∈ e.baseSet) (c₁ : Fin k₁ → ℝ) (c₂ : Fin k₂ → ℝ) :
      A y (c₁, c₂) =
        e.continuousLinearMapAt ℝ y (∑ i, c₁ i • X i y + ∑ j, c₂ j • Y j y) := by
    dsimp only [A, A₁, A₂]
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      IsSubbundleFrameOn.trivOperator_apply hy, IsSubbundleFrameOn.trivOperator_apply hy,
      ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy,
      ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy, ← map_add]
  have hcoord : ∀ {y}, y ∈ U → ∀ w : E, ∃ c : (Fin k₁ → ℝ) × (Fin k₂ → ℝ),
      A y c = w ∧
      pointwiseSplitEndomorphism F₁ F₂ hc y (e.symmL ℝ y w) =
        ∑ i, c.1 i • X i y + ∑ j, (-c.2 j) • Y j y := by
    intro y hy w
    let v : TangentSpace I y := e.symmL ℝ y w
    let v₁ := (F₁.distribution y).projection (F₂.distribution y) (hc y) v
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 (by
      rw [hX.span_eq hy.1.1]; exact (F₁.distribution y).projection_apply_mem (hc y) v)
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 (by
      rw [hY.span_eq hy.1.2]; exact (F₁.distribution y).sub_projection_mem (hc y) v)
    refine ⟨(c₁, c₂), ?_, ?_⟩
    · rw [hA_apply y hy.2, hc₁, hc₂, add_sub_cancel]; exact e.continuousLinearMapAt_symmL hy.2 w
    · change (SplitComplexStructure.ofIsCompl (hc y)) v = _
      rw [SplitComplexStructure.ofIsCompl_apply]
      rw [show (2 : ℝ) • v₁ - v = v₁ - (v - v₁) by module]; dsimp only [v₁]
      rw [← hc₂, ← hc₁, sub_eq_add_neg]; simp [Finset.sum_neg_distrib]
  have hA_inv : ∀ y ∈ U, (A y).IsInvertible := by
    intro y hy
    have hinj : Function.Injective (A y) :=
        (injective_iff_map_eq_zero (A y)).2 fun ⟨c₁, c₂⟩ hc₁₂ ↦ by
      have hsum0 : ∑ i, c₁ i • X i y + ∑ j, c₂ j • Y j y = 0 := by
        have hL := congrArg (e.symmL ℝ y) hc₁₂
        rwa [hA_apply y hy.2, e.symmL_continuousLinearMapAt hy.2, map_zero] at hL
      have hv₁ : ∑ i, c₁ i • X i y ∈ F₁.distribution y := Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (hX.isSubbundleFrameOn.apply_mem i hy.1.1)
      have hv₂ : ∑ j, c₂ j • Y j y ∈ F₂.distribution y := Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (hY.isSubbundleFrameOn.apply_mem j hy.1.2)
      have h10 : ∑ i, c₁ i • X i y = 0 := Submodule.disjoint_def.1 (hc y).disjoint _ hv₁
        ((eq_neg_of_add_eq_zero_left hsum0) ▸ (F₂.distribution y).neg_mem hv₂)
      have h20 : ∑ j, c₂ j • Y j y = 0 := by rwa [h10, zero_add] at hsum0
      exact Prod.ext
        (funext (Fintype.linearIndependent_iff.1 (hX.linearIndependent hy.1.1) c₁ h10))
        (funext (Fintype.linearIndependent_iff.1 (hY.linearIndependent hy.1.2) c₂ h20))
    exact ⟨(LinearEquiv.ofBijective (A y : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) →ₗ[ℝ] E)
      ⟨hinj, fun w ↦ let ⟨c, hcw, _⟩ := hcoord hy w; ⟨c, hcw⟩⟩).toContinuousLinearEquiv, rfl⟩
  let D_diag : ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) →L[ℝ] ((Fin k₁ → ℝ) × (Fin k₂ → ℝ)) :=
    (ContinuousLinearMap.id ℝ (Fin k₁ → ℝ)).prodMap (-ContinuousLinearMap.id ℝ (Fin k₂ → ℝ))
  have hA_at := (hA_cont x₀ hx₀U).contMDiffAt (hU.mem_nhds hx₀U)
  have hAinv_at : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ((Fin k₁ → ℝ) × (Fin k₂ → ℝ))) ∞
      (fun y ↦ (A y).inverse) x₀ :=
    ((hA_inv x₀ hx₀U).contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp x₀ hA_at
  rw [contMDiffAt_hom_bundle]; dsimp only
  refine ⟨contMDiffAt_id,
    (hA_at.clm_comp ((contMDiffAt_const (c := D_diag)).clm_comp
      hAinv_at)).congr_of_eventuallyEq ?_⟩
  filter_upwards [hU.mem_nhds hx₀U] with y hy
  ext w; obtain ⟨⟨c₁, c₂⟩, hAy_eq, hK_sum⟩ := hcoord hy w
  have hAinv_eq : (A y).inverse w = (c₁, c₂) :=
    hAy_eq ▸ (hA_inv y hy).inverse_apply_self (c₁, c₂)
  change e.continuousLinearMapAt ℝ y
      (pointwiseSplitEndomorphism F₁ F₂ hc y (e.symmL ℝ y w)) =
    A y (D_diag ((A y).inverse w))
  rw [hAinv_eq]; change _ = A y (c₁, -c₂)
  rw [hA_apply y hy.2 c₁ (-c₂)]; simp only [Pi.neg_apply]; rw [← hK_sum]

/-- Complementary smooth foliations `(F₁, F₂)` induce a smooth split-complex structure with
`+1`-eigenbundle `F₁.distribution` and `-1`-eigenbundle `F₂.distribution`. -/
def smoothSplitComplexOfIsCompl {k₁ k₂ : ℕ} (F₁ : Foliation I ∞ M k₁) (F₂ : Foliation I ∞ M k₂)
    (hc : ∀ x, IsCompl (F₁.distribution x) (F₂.distribution x)) :
    SmoothSplitComplexStructure I M where
  toEndomorphism :=
    ⟨pointwiseSplitEndomorphism F₁ F₂ hc, contMDiff_pointwiseSplitEndomorphism F₁ F₂ hc⟩
  square_eq_one x := by
    ext v; change (SplitComplexStructure.ofIsCompl (hc x))
      ((SplitComplexStructure.ofIsCompl (hc x)) v) = v
    exact (SplitComplexStructure.ofIsCompl (hc x)).apply_apply v

/-- Evaluating `smoothSplitComplexOfIsCompl` at `x` recovers `SplitComplexStructure.ofIsCompl`. -/
@[simp] theorem smoothSplitComplexOfIsCompl_splitComplexStructureAt {k₁ k₂ : ℕ}
    (F₁ : Foliation I ∞ M k₁) (F₂ : Foliation I ∞ M k₂)
    (hc : ∀ x, IsCompl (F₁.distribution x) (F₂.distribution x)) (x : M) :
    (smoothSplitComplexOfIsCompl F₁ F₂ hc).splitComplexStructureAt x =
      SplitComplexStructure.ofIsCompl (hc x) := by ext v; rfl
/-- The `+1`-eigendistribution of `smoothSplitComplexOfIsCompl` is `F₁.distribution`. -/
@[simp] theorem smoothSplitComplexOfIsCompl_plusDistribution {k₁ k₂ : ℕ}
    (F₁ : Foliation I ∞ M k₁) (F₂ : Foliation I ∞ M k₂)
    (hc : ∀ x, IsCompl (F₁.distribution x) (F₂.distribution x)) :
    (smoothSplitComplexOfIsCompl F₁ F₂ hc).plusDistribution = F₁.distribution := by
  funext x; rw [SmoothSplitComplexStructure.plusDistribution_def,
    smoothSplitComplexOfIsCompl_splitComplexStructureAt,
    SplitComplexStructure.plusEigenspace_ofIsCompl]
/-- The `-1`-eigendistribution of `smoothSplitComplexOfIsCompl` is `F₂.distribution`. -/
@[simp] theorem smoothSplitComplexOfIsCompl_minusDistribution {k₁ k₂ : ℕ}
    (F₁ : Foliation I ∞ M k₁) (F₂ : Foliation I ∞ M k₂)
    (hc : ∀ x, IsCompl (F₁.distribution x) (F₂.distribution x)) :
    (smoothSplitComplexOfIsCompl F₁ F₂ hc).minusDistribution = F₂.distribution := by
  funext x; rw [SmoothSplitComplexStructure.minusDistribution_def,
    smoothSplitComplexOfIsCompl_splitComplexStructureAt,
    SplitComplexStructure.minusEigenspace_ofIsCompl]

/-- **Converse: Bi-Lagrangian structure induces a smooth split-complex structure.** -/
def IsBiLagrangian.toSmoothSplitComplexStructure {k₁ k₂ : ℕ} {σ : SmoothTwoForm I M}
    {hσ : σ.IsNondegenerate} {F₁ : Foliation I ∞ M k₁} {F₂ : Foliation I ∞ M k₂}
    (h : IsBiLagrangian hσ F₁ F₂) : SmoothSplitComplexStructure I M :=
  smoothSplitComplexOfIsCompl F₁ F₂ h.isCompl
/-- Definitional unfolding of `IsBiLagrangian.toSmoothSplitComplexStructure`. -/
theorem IsBiLagrangian.toSmoothSplitComplexStructure_def {k₁ k₂ : ℕ} {σ : SmoothTwoForm I M}
    {hσ : σ.IsNondegenerate} {F₁ : Foliation I ∞ M k₁} {F₂ : Foliation I ∞ M k₂}
    (h : IsBiLagrangian hσ F₁ F₂) :
    h.toSmoothSplitComplexStructure = smoothSplitComplexOfIsCompl F₁ F₂ h.isCompl := by rfl
/-- The `+1`-eigendistribution of `h.toSmoothSplitComplexStructure` is `F₁.distribution`. -/
@[simp] theorem IsBiLagrangian.toSmoothSplitComplexStructure_plusDistribution {k₁ k₂ : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F₁ : Foliation I ∞ M k₁}
    {F₂ : Foliation I ∞ M k₂} (h : IsBiLagrangian hσ F₁ F₂) :
    h.toSmoothSplitComplexStructure.plusDistribution = F₁.distribution :=
  smoothSplitComplexOfIsCompl_plusDistribution F₁ F₂ h.isCompl
/-- The `-1`-eigendistribution of `h.toSmoothSplitComplexStructure` is `F₂.distribution`. -/
@[simp] theorem IsBiLagrangian.toSmoothSplitComplexStructure_minusDistribution {k₁ k₂ : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F₁ : Foliation I ∞ M k₁}
    {F₂ : Foliation I ∞ M k₂} (h : IsBiLagrangian hσ F₁ F₂) :
    h.toSmoothSplitComplexStructure.minusDistribution = F₂.distribution :=
  smoothSplitComplexOfIsCompl_minusDistribution F₁ F₂ h.isCompl

/-- The smooth split-complex structure induced by a bi-Lagrangian pair is para-Hermitian. -/
theorem IsBiLagrangian.isParaHermitianForm_toSmoothSplitComplexStructure {k₁ k₂ : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F₁ : Foliation I ∞ M k₁}
    {F₂ : Foliation I ∞ M k₂} (h : IsBiLagrangian hσ F₁ F₂) :
    isParaHermitianForm σ h.toSmoothSplitComplexStructure := by
  rw [isParaHermitianForm_iff_forall_isParaHermitian hσ]; intro x
  rw [IsBiLagrangian.toSmoothSplitComplexStructure_def,
    smoothSplitComplexOfIsCompl_splitComplexStructureAt]
  exact SplitComplexStructure.isParaHermitian_ofIsCompl
    (h.isLagrangian₁.isIsotropic x) (h.isLagrangian₂.isIsotropic x) (h.isCompl x)

/-- The split-complex structure induced by a bi-Lagrangian pair has vanishing Nijenhuis tensor. -/
theorem IsBiLagrangian.splitNijenhuis_toSmoothSplitComplexStructure {k₁ k₂ : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F₁ : Foliation I ∞ M k₁}
    {F₂ : Foliation I ∞ M k₂} (h : IsBiLagrangian hσ F₁ F₂) :
    h.toSmoothSplitComplexStructure.splitNijenhuis = 0 := by
  refine (SmoothSplitComplexStructure.splitNijenhuis_eq_zero_iff_isInvolutive _).2 ⟨?_, ?_⟩
  · rw [h.toSmoothSplitComplexStructure_plusDistribution]; exact F₁.isInvolutiveDistribution
  · rw [h.toSmoothSplitComplexStructure_minusDistribution]; exact F₂.isInvolutiveDistribution

/-- **Bi-Lagrangian implies para-Kähler.** -/
theorem IsBiLagrangian.isParaKahler_toSmoothSplitComplexStructure {k₁ k₂ : ℕ}
    {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {F₁ : Foliation I ∞ M k₁}
    {F₂ : Foliation I ∞ M k₂} (h : IsBiLagrangian hσ F₁ F₂) (hclosed : σ.IsClosed) :
    IsParaKahler σ h.toSmoothSplitComplexStructure :=
  ⟨⟨hclosed, hσ⟩, h.isParaHermitianForm_toSmoothSplitComplexStructure,
    h.splitNijenhuis_toSmoothSplitComplexStructure⟩

end Converse
end FiniteDimensional
end ParaKahler

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

/-- The standard split-complex structure on `ℝ × ℝ`, acting on `(u, v)` as `(-u, v)`. -/
def prodSplitComplex : SmoothSplitComplexStructure 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  SmoothSplitComplexStructure.const
    ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    fun ⟨_, _⟩ ↦ by ext <;> simp
/-- Definitional unfolding of `SymplecticGeometry.prodSplitComplex`. -/
theorem prodSplitComplex_def :
    prodSplitComplex = SmoothSplitComplexStructure.const
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      fun ⟨_, _⟩ ↦ by ext <;> simp := by rfl
/-- `prodSplitComplex` acts on tangent vectors `(u, v)` to `ℝ × ℝ` by `(-u, v)`. -/
@[simp] theorem prodSplitComplex_apply (x v : ℝ × ℝ) : prodSplitComplex x v = (-v.1, v.2) :=
  SmoothSplitComplexStructure.const_apply _ _ x v

/-- The `+1`-eigendistribution of `prodSplitComplex` is the vertical subspace `{0} × ℝ`. -/
@[simp] theorem prodSplitComplex_plusDistribution (x : ℝ × ℝ) :
    prodSplitComplex.plusDistribution x = (⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ) := by
  refine Submodule.ext fun v ↦ ?_; rw [SmoothSplitComplexStructure.mem_plusDistribution_iff]
  let v' : ℝ × ℝ := v
  change prodSplitComplex x v' = v' ↔ v' ∈ (⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)
  simp only [prodSplitComplex_apply, Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top,
    and_true]
  exact ⟨fun h ↦ by linarith [congrArg Prod.fst h], fun h ↦ Prod.ext (by simp [h]) rfl⟩

/-- The `-1`-eigendistribution of `prodSplitComplex` is the horizontal subspace `ℝ × {0}`. -/
@[simp] theorem prodSplitComplex_minusDistribution (x : ℝ × ℝ) :
    prodSplitComplex.minusDistribution x = (⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ) := by
  refine Submodule.ext fun v ↦ ?_; rw [SmoothSplitComplexStructure.mem_minusDistribution_iff]
  let v' : ℝ × ℝ := v
  change prodSplitComplex x v' = -v' ↔ v' ∈ (⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)
  simp only [prodSplitComplex_apply, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
    true_and]
  exact ⟨fun h ↦ by have hsnd : v'.2 = -v'.2 := congrArg Prod.snd h; linarith,
    fun h ↦ Prod.ext rfl (by simp [h])⟩

/-- The `-1`-eigendistribution of `prodSplitComplex` equals `horizontalProdFoliation.distribution`.
-/
theorem prodSplitComplex_minusDistribution_eq_horizontalProdFoliation (x : ℝ × ℝ) :
    prodSplitComplex.minusDistribution x = horizontalProdFoliation.distribution x := by
  refine (Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_) ?_).symm
  · rw [prodSplitComplex_minusDistribution]
    have hc := isLeafwiseConstant_snd_horizontalProdFoliation
    rw [TauCeti.Foliation.isLeafwiseConstant_def] at hc
    have hv0 : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) x v = 0 :=
      (mvfderiv_eq_fderiv_apply (Prod.snd : ℝ × ℝ → ℝ) x v).symm.trans (hc x v hv)
    rw [fderiv_snd] at hv0
    let v' : ℝ × ℝ := v
    change v' ∈ (⊤ : Submodule ℝ ℝ).prod (⊥ : Submodule ℝ ℝ)
    exact ⟨trivial, hv0⟩
  · rw [prodSplitComplex_minusDistribution]
    exact horizontalProdFoliation.finrank_distribution x

/-- **Positive witness:** `(ℝ × ℝ, stdSymplecticForm.constSmooth, prodSplitComplex)` is
para-Kähler. -/
theorem isParaKahler_stdSymplecticForm_prodSplitComplex :
    IsParaKahler (stdSymplecticForm (V := ℝ)).constSmooth prodSplitComplex where
  isSymplectic := SymplecticForm.isSymplectic_constSmooth _
  isParaHermitian x v w := by
    let v' : ℝ × ℝ := v; let w' : ℝ × ℝ := w
    change (stdSymplecticForm (V := ℝ)).constSmooth.eval₂ x
        (prodSplitComplex x v') (prodSplitComplex x w') =
      -((stdSymplecticForm (V := ℝ)).constSmooth.eval₂ x v' w')
    simp only [SymplecticForm.constSmooth_apply, stdSymplecticForm_apply,
      prodSplitComplex_apply, RCLike.inner_apply, conj_trivial]; ring
  nijenhuis_eq_zero := funext fun x ↦ by
    rw [prodSplitComplex_def, SmoothSplitComplexStructure.splitNijenhuis_const]; rfl

/-- The vertical and horizontal foliations on `ℝ × ℝ` form a bi-Lagrangian pair. -/
theorem isBiLagrangian_of_prodSplitComplex :
    IsBiLagrangian
      (SymplecticForm.isSymplectic_constSmooth (stdSymplecticForm (V := ℝ))).isNondegenerate
      (Foliation.ofSubmodule ((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)) (n := ∞) (by simp))
      horizontalProdFoliation :=
  isParaKahler_stdSymplecticForm_prodSplitComplex.isBiLagrangian
    (Foliation.ofSubmodule ((⊥ : Submodule ℝ ℝ).prod (⊤ : Submodule ℝ ℝ)) (n := ∞) (by simp))
    horizontalProdFoliation
    (funext fun x ↦ by rw [Foliation.ofSubmodule_distribution, prodSplitComplex_plusDistribution])
    (funext fun x ↦ (prodSplitComplex_minusDistribution_eq_horizontalProdFoliation x).symm)

/-- The identity endomorphism as a constant smooth split-complex structure on `V`. -/
def idSplitComplex (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SmoothSplitComplexStructure (modelWithCornersSelf ℝ V) V :=
  SmoothSplitComplexStructure.const (ContinuousLinearMap.id ℝ V) fun _ ↦ rfl
/-- Evaluating `idSplitComplex` fixes every tangent vector. -/
@[simp] theorem idSplitComplex_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x v : V) : idSplitComplex V x v = v := SmoothSplitComplexStructure.const_apply _ _ x v
/-- **Negative witness:** `idSplitComplex (ℝ × ℝ)` fails to be para-Hermitian. -/
theorem not_isParaHermitianForm_stdSymplecticForm_id :
    ¬ isParaHermitianForm (stdSymplecticForm (V := ℝ)).constSmooth (idSplitComplex (ℝ × ℝ)) := by
  intro h; have h0 := h (0 : ℝ × ℝ) ((1, 0) : ℝ × ℝ) ((0, 1) : ℝ × ℝ)
  simp only [idSplitComplex_apply, SymplecticForm.constSmooth_apply, stdSymplecticForm_apply,
    RCLike.inner_apply, conj_trivial] at h0; norm_num at h0
/-- `idSplitComplex (ℝ × ℝ)` is not para-Kähler for `stdSymplecticForm.constSmooth`. -/
theorem not_isParaKahler_stdSymplecticForm_id :
    ¬ IsParaKahler (stdSymplecticForm (V := ℝ)).constSmooth (idSplitComplex (ℝ × ℝ)) :=
  fun h ↦ not_isParaHermitianForm_stdSymplecticForm_id h.isParaHermitian

private def nonIntegrableEndo₀ : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun v := ((v.1.1, -v.1.2), (v.2.1, -v.2.2))
      map_add' _ _ := by ext <;> simp <;> ring
      map_smul' _ _ := by ext <;> simp }
private def nonIntegrableEndo₁ : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun v := ((0, 2 * v.2.1), (0, 2 * v.1.1))
      map_add' _ _ := by ext <;> simp <;> ring
      map_smul' _ _ := by ext <;> simp <;> ring }
private def nonIntegrableEndo (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  nonIntegrableEndo₀ + p.1.1 • nonIntegrableEndo₁
@[simp] private lemma nonIntegrableEndo_apply (p v : (ℝ × ℝ) × (ℝ × ℝ)) :
    nonIntegrableEndo p v =
      ((v.1.1, 2 * p.1.1 * v.2.1 - v.1.2), (v.2.1, 2 * p.1.1 * v.1.1 - v.2.2)) := by
  simp only [nonIntegrableEndo, add_apply, smul_apply, nonIntegrableEndo₀, nonIntegrableEndo₁,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_mk,
    smul_eq_mul]; ext <;> simp <;> ring
private lemma contDiff_nonIntegrableEndo : ContDiff ℝ ∞ nonIntegrableEndo :=
  contDiff_const.add ((contDiff_fst.comp contDiff_fst).smul contDiff_const)

/-- A para-Hermitian yet non-integrable smooth split-complex structure on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
def nonIntegrableProdSplitComplex :
    SmoothSplitComplexStructure 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)) where
  toEndomorphism :=
    ⟨fun p ↦ nonIntegrableEndo p, fun x ↦ by
      rw [contMDiffAt_hom_bundle]; refine ⟨contMDiffAt_id, ?_⟩
      simpa [inCoordinates_tangent_bundle_core_model_space] using
        contDiff_nonIntegrableEndo.contMDiff.contMDiffAt (x := x)⟩
  square_eq_one p := ContinuousLinearMap.ext fun v ↦ by
    let v' : (ℝ × ℝ) × (ℝ × ℝ) := v
    change nonIntegrableEndo p (nonIntegrableEndo p v') = v'
    ext <;> simp [nonIntegrableEndo_apply]
/-- Evaluating `nonIntegrableProdSplitComplex` at `p` and `v`. -/
@[simp] theorem nonIntegrableProdSplitComplex_apply (p v : (ℝ × ℝ) × (ℝ × ℝ)) :
    nonIntegrableProdSplitComplex p v =
      ((v.1.1, 2 * p.1.1 * v.2.1 - v.1.2), (v.2.1, 2 * p.1.1 * v.1.1 - v.2.2)) := by
  let v' : (ℝ × ℝ) × (ℝ × ℝ) := v
  change nonIntegrableEndo p v' = _; exact nonIntegrableEndo_apply p v'
/-- `nonIntegrableProdSplitComplex` is para-Hermitian for the product symplectic form. -/
theorem isParaHermitianForm_nonIntegrableProdSplitComplex :
    let omegaProd := (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))
    isParaHermitianForm omegaProd.constSmooth nonIntegrableProdSplitComplex := by
  intro omegaProd p v w; let v' : (ℝ × ℝ) × (ℝ × ℝ) := v; let w' : (ℝ × ℝ) × (ℝ × ℝ) := w
  change omegaProd.constSmooth.eval₂ p
      (nonIntegrableProdSplitComplex p v') (nonIntegrableProdSplitComplex p w') =
    -omegaProd.constSmooth.eval₂ p v' w'
  simp only [omegaProd, SymplecticForm.constSmooth_apply, SymplecticForm.prod_apply,
    stdSymplecticForm_apply, nonIntegrableProdSplitComplex_apply, RCLike.inner_apply,
    conj_trivial]; ring
/-- `nonIntegrableProdSplitComplex` has nonzero para-complex Nijenhuis tensor at `0`. -/
theorem splitNijenhuis_nonIntegrableProdSplitComplex_ne_zero :
    nonIntegrableProdSplitComplex.splitNijenhuis ≠ 0 := by
  let z0 : (ℝ × ℝ) × (ℝ × ℝ) := 0
  let toP (q : TangentSpace 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) z0) : (ℝ × ℝ) × (ℝ × ℝ) := q
  let cV : (ℝ × ℝ) × (ℝ × ℝ) := ((1, 0), (0, 0)); let eV : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (0, 2))
  let cW : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 0), (1, 0)); let eW : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 2), (0, 0))
  let V : Π q : (ℝ × ℝ) × (ℝ × ℝ), TangentSpace 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) q := fun _ ↦ cV
  let W : Π q : (ℝ × ℝ) × (ℝ × ℝ), TangentSpace 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) q := fun _ ↦ cW
  have hconst (c : (ℝ × ℝ) × (ℝ × ℝ)) :=
    ((contMDiffAt_vectorSpace_iff_contDiffAt (𝕜 := ℝ) (V := fun _ ↦ c)
      (x := z0) (n := 1)).mpr contDiffAt_const).mdifferentiableAt one_ne_zero
  have hN := nonIntegrableProdSplitComplex.splitNijenhuis_apply (hconst cV) (hconst cW)
  let d1 : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hdK (c e : (ℝ × ℝ) × (ℝ × ℝ))
      (heq : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), nonIntegrableProdSplitComplex p c = c + d1 p • e) :
      HasFDerivAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ nonIntegrableProdSplitComplex p c)
        (d1.smulRight e) z0 := by
    rw [funext heq]; exact (d1.hasFDerivAt.smul_const e).const_add c
  have hdKV := hdK cV eV fun p ↦ by
    change @Eq ((ℝ × ℝ) × (ℝ × ℝ)) (nonIntegrableProdSplitComplex p cV) (cV + d1 p • eV)
    ext <;> simp [d1, cV, eV]; ring
  have hdKW := hdK cW eW fun p ↦ by
    change @Eq ((ℝ × ℝ) × (ℝ × ℝ)) (nonIntegrableProdSplitComplex p cW) (cW + d1 p • eW)
    ext <;> simp [d1, cW, eW]; ring
  have hbr1 : mlieBracket 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))
      (fun p ↦ nonIntegrableProdSplitComplex p (V p))
      (fun p ↦ nonIntegrableProdSplitComplex p (W p)) z0 = eW := by
    rw [mlieBracket_eq_lieBracket]
    change fderiv ℝ (fun p ↦ nonIntegrableProdSplitComplex p cW) z0
          (nonIntegrableProdSplitComplex z0 cV) -
        fderiv ℝ (fun p ↦ nonIntegrableProdSplitComplex p cV) z0
          (nonIntegrableProdSplitComplex z0 cW) = eW
    rw [hdKW.fderiv, hdKV.fderiv]; ext <;> simp [z0, d1, cV, cW, eV, eW]
  have hbr3 : mlieBracket 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))
      (fun p ↦ nonIntegrableProdSplitComplex p (V p)) W z0 = 0 := by
    dsimp only [W]; rw [mlieBracket_const_right_model_space, hdKV.fderiv]
    change @Eq ((ℝ × ℝ) × (ℝ × ℝ)) (-(d1.smulRight eV cW)) 0
    ext <;> simp [d1, cW, eV]
  have hbr4 : mlieBracket 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ))
      V (fun p ↦ nonIntegrableProdSplitComplex p (W p)) z0 = eW := by
    dsimp only [V]; rw [mlieBracket_const_left_model_space, hdKW.fderiv]
    change @Eq ((ℝ × ℝ) × (ℝ × ℝ)) (d1.smulRight eW cV) eW
    ext <;> simp [d1, cV, eW]
  rw [hbr1, mlieBracket_const_model_space, hbr3, hbr4] at hN; intro hzero
  have hval : toP (nonIntegrableProdSplitComplex.splitNijenhuis z0 (V z0) (W z0)) =
      ((0, 4), (0, 0)) := by
    rw [hN]
    change eW + z0 - toP (nonIntegrableProdSplitComplex z0 z0) -
        toP (nonIntegrableProdSplitComplex z0 eW) = ((0, 4), (0, 0))
    dsimp only [toP]; ext <;> simp [z0, eW]; ring
  rw [hzero] at hval
  have h0 : (0 : ℝ) = 4 := congrArg (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1.2) hval
  norm_num at h0
/-- **Negative witness:** `nonIntegrableProdSplitComplex` is para-Hermitian yet not
para-Kähler. -/
theorem not_isParaKahler_nonIntegrableProdSplitComplex :
    let omegaProd := (stdSymplecticForm (V := ℝ)).prod (stdSymplecticForm (V := ℝ))
    ¬ IsParaKahler omegaProd.constSmooth nonIntegrableProdSplitComplex :=
  fun hPK ↦ splitNijenhuis_nonIntegrableProdSplitComplex_ne_zero hPK.nijenhuis_eq_zero

end Witnesses
end SymplecticGeometry
