module

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Faces, Dimensions, and Coarsening of Real Affine Hyperplane Arrangements

Foundational affine-geometric and combinatorial theory of real affine hyperplane arrangements
modeled directly as indexed families `A : ι → (V →ₗ[ℝ] ℝ) × ℝ` on an `ℝ`-module `V`, where each
pair `(f, c)` represents the affine hyperplane `{x : V | f x = c}` with signed evaluation
`eval (f, c) x = f x - c`.

## Main declarations

- `HyperplaneArrangement.eval`, `HyperplaneArrangement.signVector`,
  `HyperplaneArrangement.faceOfSign`, `HyperplaneArrangement.faceOfPoint`,
  `HyperplaneArrangement.IsFace`, `HyperplaneArrangement.Face`, `HyperplaneArrangement.faceAt`,
  `HyperplaneArrangement.signOfFace`, `HyperplaneArrangement.faceDim`,
  `HyperplaneArrangement.FaceOfDim`: evaluations, sign vectors, faces, finite instances, and
  affine face dimensions.
- `HyperplaneArrangement.isFace_iff_exists_point`, `HyperplaneArrangement.convex_faceOfSign`,
  `HyperplaneArrangement.faceOfPoint_eq_iff`, `HyperplaneArrangement.disjoint_faceOfSign`,
  `HyperplaneArrangement.eq_faceOfPoint_of_mem`: convexity, disjointness, and point
  characterization of faces.
- `HyperplaneArrangement.exists_pos_add_smul_mem_faceOfSign`,
  `HyperplaneArrangement.exists_pos_add_smul_mem_face`: relative openness in affine spans.
- `HyperplaneArrangement.faceDim_le_finrank_of_injOn_linearMap`,
  `HyperplaneArrangement.faceDim_le_of_injOn_linearMap`,
  `HyperplaneArrangement.le_faceDim_of_basis_dirs`,
  `HyperplaneArrangement.le_faceDim_of_translate_openBox`,
  `HyperplaneArrangement.le_faceDim_of_openBox`: upper and lower affine dimension bounds.
- `HyperplaneArrangement.coarsenFace`, `HyperplaneArrangement.face_eq_biUnion_subfaces`,
  `HyperplaneArrangement.exists_subface_faceDim_eq`,
  `HyperplaneArrangement.faceDim_eq_of_subface_max`: sub-arrangement coarsening and existence of
  a full-dimensional subface.
- `HyperplaneArrangement.braidArrangement`, `HyperplaneArrangement.braidFaceOfDimEquivSurjection`,
  `HyperplaneArrangement.card_braidFaceOfDim`: the canonical real braid arrangement in
  `Fin n → ℝ`, nontrivial witnesses for `IsFace (braidArrangement 2)`, bijection between
  $k$-dimensional faces and surjections `Fin n → Fin k`, and enumeration `k! * S(n, k)`.
-/

@[expose] public section

open scoped Finset

namespace HyperplaneArrangement

section Basic

variable {ι ι' : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Signed evaluation of an affine hyperplane `(f, c)` at `x : V`, given by `f x - c`. -/
def eval (h : (V →ₗ[ℝ] ℝ) × ℝ) (x : V) : ℝ := h.1 x - h.2

lemma eval_def (h : (V →ₗ[ℝ] ℝ) × ℝ) (x : V) : eval h x = h.1 x - h.2 := rfl

@[simp, grind =] lemma eval_mk (f : V →ₗ[ℝ] ℝ) (c : ℝ) (x : V) : eval (f, c) x = f x - c := rfl

lemma eval_add_smul (h : (V →ₗ[ℝ] ℝ) × ℝ) (x v : V) (t : ℝ) :
    eval h (x + t • v) = eval h x + t * h.1 v := by
  simp only [eval_def, map_add, map_smul, smul_eq_mul]; ring

lemma eval_sub_eq (h : (V →ₗ[ℝ] ℝ) × ℝ) (x y : V) : eval h y - eval h x = h.1 (y - x) := by
  simp only [eval_def, map_sub]; ring

lemma eval_convex_combo (h : (V →ₗ[ℝ] ℝ) × ℝ) {a b : ℝ} (hab : a + b = 1) (x y : V) :
    eval h (a • x + b • y) = a * eval h x + b * eval h y := by
  simp only [eval_def, map_add, map_smul, smul_eq_mul]
  calc a * h.1 x + b * h.1 y - h.2 = a * h.1 x + b * h.1 y - (a + b) * h.2 := by rw [hab, one_mul]
    _ = a * (h.1 x - h.2) + b * (h.1 y - h.2) := by ring

/-- The sign vector of `x : V` relative to the affine hyperplane arrangement `A`. -/
noncomputable def signVector (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) : ι → SignType :=
  fun i ↦ SignType.sign (eval (A i) x)

lemma signVector_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) :
    signVector A x = fun i ↦ SignType.sign (eval (A i) x) := rfl

@[simp, grind =]
lemma signVector_apply (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) (i : ι) :
    signVector A x i = SignType.sign (eval (A i) x) := rfl

lemma signVector_comp (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ι' → ι) (x : V) :
    signVector (A ∘ f) x = signVector A x ∘ f := rfl

/-- The set of points in `V` realizing a prescribed sign vector `σ` relative to `A`. -/
def faceOfSign (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType) : Set V := {x | signVector A x = σ}

lemma faceOfSign_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType) :
    faceOfSign A σ = {x | signVector A x = σ} := rfl

@[simp, grind =]
lemma mem_faceOfSign_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType) (x : V) :
    x ∈ faceOfSign A σ ↔ signVector A x = σ := Iff.rfl

/-- Distinct sign vectors define disjoint subsets of `V`. -/
theorem disjoint_faceOfSign (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) {σ₁ σ₂ : ι → SignType} (h : σ₁ ≠ σ₂) :
    Disjoint (faceOfSign A σ₁) (faceOfSign A σ₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ h (hx₁.symm.trans hx₂)

/-- Every sign-vector stratum `faceOfSign A σ` is a convex subset of `V`. -/
theorem convex_faceOfSign (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType) :
    Convex ℝ (faceOfSign A σ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_faceOfSign_iff] at hx hy ⊢; funext i
  have hxi : SignType.sign (eval (A i) x) = σ i := congrFun hx i
  have hyi : SignType.sign (eval (A i) y) = σ i := congrFun hy i
  rw [signVector_apply, eval_convex_combo (A i) hab]
  cases hσ : σ i
  · rw [hσ, SignType.zero_eq_zero, sign_eq_zero_iff] at hxi hyi; simp [hxi, hyi]
  · rw [hσ, SignType.neg_eq_neg_one, sign_eq_neg_one_iff] at hxi hyi
    rw [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha' hxi)
        (mul_nonpos_of_nonneg_of_nonpos hb hyi.le)
    · rw [zero_add] at hab; subst hab; simpa using hyi
  · rw [hσ, SignType.pos_eq_one, sign_eq_one_iff] at hxi hyi
    rw [SignType.pos_eq_one, sign_eq_one_iff]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hxi) (mul_nonneg hb hyi.le)
    · rw [zero_add] at hab; subst hab; simpa using hyi

/-- The face of `A` containing a point `x : V`. -/
noncomputable def faceOfPoint (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) : Set V :=
  faceOfSign A (signVector A x)

lemma faceOfPoint_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) :
    faceOfPoint A x = faceOfSign A (signVector A x) := rfl

@[simp, grind =]
lemma mem_faceOfPoint_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x y : V) :
    y ∈ faceOfPoint A x ↔ signVector A y = signVector A x := Iff.rfl

lemma self_mem_faceOfPoint (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) : x ∈ faceOfPoint A x := rfl

lemma faceOfPoint_nonempty (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) : (faceOfPoint A x).Nonempty :=
  ⟨x, self_mem_faceOfPoint A x⟩

/-- Two points determine the same face of `A` if and only if they have the same sign vector. -/
theorem faceOfPoint_eq_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x y : V) :
    faceOfPoint A x = faceOfPoint A y ↔ signVector A x = signVector A y :=
  ⟨fun h ↦ (mem_faceOfPoint_iff A y x).mp (h ▸ self_mem_faceOfPoint A x),
    fun h ↦ by simp only [faceOfPoint_def, h]⟩

/-- Any point `x` in `faceOfSign A σ` identifies `faceOfSign A σ` with `faceOfPoint A x`. -/
theorem eq_faceOfPoint_of_mem {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {σ : ι → SignType} {x : V}
    (hx : x ∈ faceOfSign A σ) : faceOfSign A σ = faceOfPoint A x := by
  rw [faceOfPoint_def, (mem_faceOfSign_iff A σ x).mp hx]

/-- A subset `F ⊆ V` is a face of `A` if it is nonempty and equals `faceOfSign A σ` for some
sign vector `σ : ι → SignType`. -/
def IsFace (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Set V) : Prop :=
  F.Nonempty ∧ ∃ σ, F = faceOfSign A σ

lemma isFace_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Set V) :
    IsFace A F ↔ F.Nonempty ∧ ∃ σ, F = faceOfSign A σ := Iff.rfl

/-- A subset `F ⊆ V` is a face of `A` if and only if it equals `faceOfPoint A x` for some
`x : V`. -/
theorem isFace_iff_exists_point (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Set V) :
    IsFace A F ↔ ∃ x, F = faceOfPoint A x := by
  refine ⟨fun ⟨⟨x, hx⟩, σ, hσ⟩ ↦ ⟨x, ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨hx ▸ faceOfPoint_nonempty A x, signVector A x, hx⟩⟩
  rw [hσ] at hx ⊢; exact eq_faceOfPoint_of_mem hx

/-- Every point-face `faceOfPoint A x` satisfies `IsFace A`. -/
theorem isFace_faceOfPoint (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) : IsFace A (faceOfPoint A x) :=
  (isFace_iff_exists_point A _).mpr ⟨x, rfl⟩

/-- Every face of an affine hyperplane arrangement is convex. -/
theorem IsFace.convex {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {F : Set V} (hF : IsFace A F) : Convex ℝ F := by
  obtain ⟨_, σ, rfl⟩ := hF; exact convex_faceOfSign A σ

/-- Distinct faces of an affine hyperplane arrangement are disjoint. -/
theorem IsFace.disjoint_of_ne {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {F₁ F₂ : Set V}
    (hF₁ : IsFace A F₁) (hF₂ : IsFace A F₂) (hne : F₁ ≠ F₂) : Disjoint F₁ F₂ := by
  obtain ⟨_, σ₁, rfl⟩ := hF₁; obtain ⟨_, σ₂, rfl⟩ := hF₂
  exact disjoint_faceOfSign A (fun h ↦ hne (congrArg (faceOfSign A) h))

/-- The type of faces of a real affine hyperplane arrangement `A`. -/
def Face (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : Type _ := {F : Set V // IsFace A F}

@[ext]
theorem Face.ext {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {F₁ F₂ : Face A} (h : F₁.val = F₂.val) : F₁ = F₂ :=
  Subtype.ext h

/-- The face of `A` containing a point `x : V`, bundled as an element of `Face A`. -/
noncomputable def faceAt (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) : Face A :=
  ⟨faceOfPoint A x, isFace_faceOfPoint A x⟩

lemma faceAt_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) :
    faceAt A x = ⟨faceOfPoint A x, isFace_faceOfPoint A x⟩ := rfl

@[simp, grind =]
lemma coe_faceAt (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) : (faceAt A x).val = faceOfPoint A x := rfl

lemma faceAt_eq_iff (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x y : V) :
    faceAt A x = faceAt A y ↔ signVector A x = signVector A y := by
  rw [Face.ext_iff, coe_faceAt, coe_faceAt, faceOfPoint_eq_iff]

lemma faceAt_eq_of_mem {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {F : Face A} {x : V} (hx : x ∈ F.val) :
    faceAt A x = F := by
  obtain ⟨_, σ, hσ⟩ := F.property
  exact Face.ext (by rw [coe_faceAt, hσ]; exact (eq_faceOfPoint_of_mem (hσ ▸ hx)).symm)

/-- The unique sign vector associated with a face `F : Face A`. -/
noncomputable def signOfFace (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) : ι → SignType :=
  signVector A F.property.1.choose

lemma signOfFace_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) :
    signOfFace A F = signVector A F.property.1.choose := rfl

lemma signOfFace_eq_signVector {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {F : Face A} {x : V} (hx : x ∈ F.val) :
    signOfFace A F = signVector A x :=
  (faceAt_eq_iff A _ _).mp ((faceAt_eq_of_mem F.property.1.choose_spec).trans
      (faceAt_eq_of_mem hx).symm)

lemma faceOfSign_signOfFace (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (F : Face A) :
    faceOfSign A (signOfFace A F) = F.val := by
  rw [signOfFace_def, ← faceOfPoint_def, ← coe_faceAt, faceAt_eq_of_mem F.property.1.choose_spec]

@[simp, grind =]
lemma signOfFace_faceAt (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (x : V) :
    signOfFace A (faceAt A x) = signVector A x :=
  signOfFace_eq_signVector (self_mem_faceOfPoint A x)

lemma signOfFace_injective (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : Function.Injective (signOfFace A) :=
  fun F₁ F₂ h ↦ Face.ext (by rw [← faceOfSign_signOfFace A F₁, ← faceOfSign_signOfFace A F₂, h])

/-- A finite hyperplane arrangement has finitely many faces. -/
noncomputable instance instFintypeFace [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) : Fintype (Face A) :=
  @Fintype.ofFinite _ (Finite.of_injective (signOfFace A) (signOfFace_injective A))

/-- The affine dimension of a subset `F ⊆ V`, defined as the `ℝ`-finrank of its `vectorSpan`. -/
noncomputable def faceDim (F : Set V) : ℕ := Module.finrank ℝ (vectorSpan ℝ F)

lemma faceDim_def (F : Set V) : faceDim F = Module.finrank ℝ (vectorSpan ℝ F) := rfl

lemma faceDim_mono [FiniteDimensional ℝ V] {F₁ F₂ : Set V} (h : F₁ ⊆ F₂) :
    faceDim F₁ ≤ faceDim F₂ :=
  Submodule.finrank_mono (vectorSpan_mono ℝ h)

lemma faceDim_le_finrank [FiniteDimensional ℝ V] (F : Set V) :
    faceDim F ≤ Module.finrank ℝ V :=
  Submodule.finrank_le (vectorSpan ℝ F)

/-- The type of `k`-dimensional faces of an affine hyperplane arrangement `A`. -/
def FaceOfDim (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (k : ℕ) : Type _ := {F : Face A // faceDim F.val = k}

@[ext]
theorem FaceOfDim.ext {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} {k : ℕ} {F₁ F₂ : FaceOfDim A k}
    (h : F₁.val = F₂.val) : F₁ = F₂ :=
  Subtype.ext h

/-- A finite hyperplane arrangement has finitely many `k`-dimensional faces. -/
noncomputable instance instFintypeFaceOfDim [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (k : ℕ) :
    Fintype (FaceOfDim A k) :=
  @Fintype.ofFinite _ Subtype.finite

end Basic

/-! ### Relative openness and affine dimension bounds -/

section Dimension

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every hyperplane vanishing on `faceOfSign A σ` has linear part vanishing on its
`vectorSpan`. -/
theorem map_eq_zero_of_mem_vectorSpan_faceOfSign (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (σ : ι → SignType)
    {i : ι} (hσ : σ i = 0) {v : V} (hv : v ∈ vectorSpan ℝ (faceOfSign A σ)) :
    (A i).1 v = 0 := by
  have hle : vectorSpan ℝ (faceOfSign A σ) ≤ LinearMap.ker (A i).1 := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro w ⟨y, hy, x, hx, rfl⟩; dsimp only
    rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, ← eval_sub_eq,
      sign_eq_zero_iff.mp ((congrFun hy i).trans hσ),
      sign_eq_zero_iff.mp ((congrFun hx i).trans hσ), sub_self]
  exact hle hv

/-- Relative openness of faces in their affine spans: for a finite arrangement `A`, any point
`x ∈ faceOfSign A σ` and direction `v ∈ vectorSpan ℝ (faceOfSign A σ)` admit `ε > 0` such that
`x + t • v ∈ faceOfSign A σ` for all `|t| < ε`. -/
theorem exists_pos_add_smul_mem_faceOfSign [Finite ι] (A : ι → (V →ₗ[ℝ] ℝ) × ℝ)
    (σ : ι → SignType) {x : V} (hx : x ∈ faceOfSign A σ)
    {v : V} (hv : v ∈ vectorSpan ℝ (faceOfSign A σ)) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → x + t • v ∈ faceOfSign A σ := by
  classical
  have := Fintype.ofFinite ι
  let rad : ι → ℝ := fun i ↦ match σ i with
    | 0 => 1
    | 1 => eval (A i) x / (|(A i).1 v| + 1)
    | -1 => (-eval (A i) x) / (|(A i).1 v| + 1)
  let S : Finset ℝ := insert 1 (Finset.univ.image rad)
  refine ⟨S.min' (Finset.insert_nonempty 1 _), ?_, fun t ht ↦ ?_⟩
  · rw [gt_iff_lt, Finset.lt_min'_iff]
    rintro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact zero_lt_one
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr'
      have hxi : SignType.sign (eval (A i) x) = σ i := congrFun hx i
      have hden : 0 < |(A i).1 v| + 1 := by positivity
      cases hσ : σ i with
      | zero => simp [rad, hσ]
      | pos =>
        rw [hσ, SignType.pos_eq_one, sign_eq_one_iff] at hxi
        simpa [rad, hσ] using div_pos hxi hden
      | neg =>
        rw [hσ, SignType.neg_eq_neg_one, sign_eq_neg_one_iff] at hxi
        simpa [rad, hσ] using div_pos (neg_pos.mpr hxi) hden
  · rw [mem_faceOfSign_iff]; funext i
    have hti : |t| < rad i := lt_of_lt_of_le ht <| Finset.min'_le S (rad i)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rad (Finset.mem_univ i)))
    have hxi : SignType.sign (eval (A i) x) = σ i := congrFun hx i
    have hden : 0 < |(A i).1 v| + 1 := by positivity
    have hmul_le : |t * (A i).1 v| ≤ |t| * (|(A i).1 v| + 1) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
    rw [signVector_apply, eval_add_smul]
    cases hσ : σ i with
    | zero =>
      simp [sign_eq_zero_iff.mp (hxi.trans hσ),
        map_eq_zero_of_mem_vectorSpan_faceOfSign A σ hσ hv]
    | pos =>
      have hbd : |t * (A i).1 v| < eval (A i) x :=
        lt_of_le_of_lt hmul_le ((lt_div_iff₀ hden).mp (by simpa [rad, hσ] using hti))
      rw [SignType.pos_eq_one, sign_eq_one_iff]; linarith [(abs_lt.mp hbd).1]
    | neg =>
      have hbd : |t * (A i).1 v| < -eval (A i) x :=
        lt_of_le_of_lt hmul_le ((lt_div_iff₀ hden).mp (by simpa [rad, hσ] using hti))
      rw [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]; linarith [(abs_lt.mp hbd).2]

/-- Relative openness stated for a bundled face `F : Face A` of a finite arrangement `A`. -/
theorem exists_pos_add_smul_mem_face [Finite ι] {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (F : Face A)
    {x : V} (hx : x ∈ F.val) {v : V} (hv : v ∈ vectorSpan ℝ F.val) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → x + t • v ∈ F.val := by
  have hF : F.val = faceOfSign A (signOfFace A F) := (faceOfSign_signOfFace A F).symm
  rw [hF] at hx hv ⊢
  exact exists_pos_add_smul_mem_faceOfSign A (signOfFace A F) hx hv

/-- Upper dimension bound: if `π : V →ₗ[ℝ] W` into a finite-dimensional real vector space `W` is
injective on a face `F` of a finite arrangement `A`, then `faceDim F.1 ≤ Module.finrank ℝ W`. -/
theorem faceDim_le_finrank_of_injOn_linearMap [Finite ι]
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (F : Face A) {π : V →ₗ[ℝ] W} (hπ : Set.InjOn π F.val) :
    faceDim F.val ≤ Module.finrank ℝ W := by
  obtain ⟨x, hx⟩ := F.property.1
  refine LinearMap.finrank_le_finrank_of_injective (f := π.comp (vectorSpan ℝ F.val).subtype) ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨ε, hε, hmem⟩ := exists_pos_add_smul_mem_face F hx v.property
  have hpt : x + (ε / 2) • v.val ∈ F.val :=
    hmem (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
  have heq : x + (ε / 2) • v.val = x :=
    hπ hpt hx (by have hv0 : π v.val = 0 := hv; simp [map_add, map_smul, hv0])
  have hsmul : (ε / 2) • v.val = 0 := by simpa using congrArg (· - x) heq
  exact Subtype.ext ((smul_eq_zero.mp hsmul).resolve_left (ne_of_gt (half_pos hε)))

/-- Coordinate upper dimension bound: if `π : V →ₗ[ℝ] (Fin k → ℝ)` is injective on a face `F` of
a finite arrangement `A`, then `faceDim F.1 ≤ k`. -/
theorem faceDim_le_of_injOn_linearMap [Finite ι]
    {A : ι → (V →ₗ[ℝ] ℝ) × ℝ} (F : Face A) {k : ℕ}
    {π : V →ₗ[ℝ] (Fin k → ℝ)} (hπ : Set.InjOn π F.val) :
    faceDim F.val ≤ k := by
  simpa [Module.finrank_fin_fun] using faceDim_le_finrank_of_injOn_linearMap F hπ

/-- Lower dimension bound from independent step directions: if `L : (Fin k → ℝ) →ₗ[ℝ] V` is
injective, `v₀ ∈ F`, and `F` contains a positive step from `v₀` along every basis image
`L (Pi.single i 1)`, then `k ≤ faceDim F`. -/
theorem le_faceDim_of_basis_dirs [FiniteDimensional ℝ V] {k : ℕ}
    {L : (Fin k → ℝ) →ₗ[ℝ] V} (hL : Function.Injective L) {F : Set V} {v₀ : V} (hv₀ : v₀ ∈ F)
    (hstep : ∀ i : Fin k, ∃ ε : ℝ, 0 < ε ∧ v₀ + ε • L (Pi.single i 1) ∈ F) :
    k ≤ faceDim F := by
  have hle : LinearMap.range L ≤ vectorSpan ℝ F := by
    rintro _ ⟨w, rfl⟩
    have hcoord : ∀ i : Fin k, L (Pi.single i 1) ∈ vectorSpan ℝ F := fun i ↦ by
      obtain ⟨ε, hε, hmem⟩ := hstep i
      have hsub : ε • L (Pi.single i 1) ∈ vectorSpan ℝ F := by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hmem hv₀
      simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hε)] using (vectorSpan ℝ F).smul_mem ε⁻¹ hsub
    have hw : w = ∑ i : Fin k, w i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_smul]; exact (vectorSpan ℝ F).smul_mem (w i) (hcoord i)
  calc k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
    _ = Module.finrank ℝ (LinearMap.range L) := (LinearMap.finrank_range_of_inj hL).symm
    _ ≤ faceDim F := Submodule.finrank_mono hle

/-- Lower dimension bound from an affinely embedded open box: if `L : (Fin k → ℝ) →ₗ[ℝ] V` is
injective and `fun w ↦ x₀ + L w` maps a nonempty open box into `F`, then `k ≤ faceDim F`. -/
theorem le_faceDim_of_translate_openBox [FiniteDimensional ℝ V] {k : ℕ}
    {L : (Fin k → ℝ) →ₗ[ℝ] V} (hL : Function.Injective L) (x₀ : V) {a b : Fin k → ℝ}
    (hab : ∀ i, a i < b i) {F : Set V}
    (hsub : (fun w ↦ x₀ + L w) '' Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) ⊆ F) :
    k ≤ faceDim F := by
  let m : Fin k → ℝ := fun i ↦ (a i + b i) / 2
  have hm : m ∈ Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) := fun i _ ↦ by
    dsimp only [m]; exact ⟨by linarith [hab i], by linarith [hab i]⟩
  refine le_faceDim_of_basis_dirs hL (hsub ⟨m, hm, rfl⟩) fun i ↦
    ⟨(b i - a i) / 4, by linarith [hab i], ?_⟩
  have hmem : m + ((b i - a i) / 4) • Pi.single i (1 : ℝ) ∈
      Set.pi Set.univ (fun j ↦ Set.Ioo (a j) (b j)) := fun j _ ↦ by
    by_cases hji : j = i
    · subst hji
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Set.mem_Ioo, m]
      constructor <;> linarith [hab j]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero,
        add_zero]
      exact hm j (Set.mem_univ j)
  simpa [map_add, map_smul, add_assoc] using hsub ⟨_, hmem, rfl⟩

/-- Lower dimension bound from a linearly embedded open box: if `L : (Fin k → ℝ) →ₗ[ℝ] V` is
injective and maps a nonempty open box into `F`, then `k ≤ faceDim F`. -/
theorem le_faceDim_of_openBox [FiniteDimensional ℝ V] {k : ℕ}
    {L : (Fin k → ℝ) →ₗ[ℝ] V} (hL : Function.Injective L) {a b : Fin k → ℝ}
    (hab : ∀ i, a i < b i) {F : Set V}
    (hsub : L '' Set.pi Set.univ (fun i ↦ Set.Ioo (a i) (b i)) ⊆ F) :
    k ≤ faceDim F :=
  le_faceDim_of_translate_openBox hL 0 hab (by simpa using hsub)

end Dimension

/-! ### Sub-arrangement coarsening and maximal subface dimension -/

section Coarsening

variable {ι ι' : Type*} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The unique face of the sub-arrangement `A ∘ f` containing a face `F : Face A`. -/
noncomputable def coarsenFace (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ι' → ι) (F : Face A) :
    Face (A ∘ f) := faceAt (A ∘ f) F.property.1.choose

lemma coarsenFace_def (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ι' → ι) (F : Face A) :
    coarsenFace A f F = faceAt (A ∘ f) F.property.1.choose := rfl

/-- Every face `F` of `A` is contained in its coarsening `coarsenFace A f F`. -/
theorem subset_coarsenFace (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ι' → ι) (F : Face A) :
    F.val ⊆ (coarsenFace A f F).val := fun y hy ↦ by
  rw [coarsenFace_def, coe_faceAt, mem_faceOfPoint_iff, signVector_comp, signVector_comp,
    ← signOfFace_eq_signVector hy, signOfFace_def]

@[simp, grind =]
lemma coarsenFace_faceAt (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ι' → ι) (x : V) :
    coarsenFace A f (faceAt A x) = faceAt (A ∘ f) x :=
  (faceAt_eq_of_mem (subset_coarsenFace A f (faceAt A x) (self_mem_faceOfPoint A x))).symm

/-- Coarsening sends `F` to `G` if and only if `F.1 ⊆ G.1`. -/
theorem coarsenFace_eq_iff_subset (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ι' → ι)
    (F : Face A) (G : Face (A ∘ f)) : coarsenFace A f F = G ↔ F.val ⊆ G.val := by
  refine ⟨fun h ↦ h ▸ subset_coarsenFace A f F, fun hsub ↦ ?_⟩
  obtain ⟨x, hx⟩ := F.property.1
  exact (faceAt_eq_of_mem (subset_coarsenFace A f F hx)).symm.trans (faceAt_eq_of_mem (hsub hx))

/-- Every face `F` of `A` is either contained in or disjoint from a face `G` of `A ∘ f`. -/
theorem subset_or_disjoint_of_comp (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ι' → ι)
    (F : Face A) (G : Face (A ∘ f)) : F.val ⊆ G.val ∨ Disjoint F.val G.val := by
  by_cases h : coarsenFace A f F = G
  · exact Or.inl ((coarsenFace_eq_iff_subset A f F G).mp h)
  · exact Or.inr (((coarsenFace A f F).property.disjoint_of_ne G.property
      (fun heq ↦ h (Face.ext heq))).mono_left (subset_coarsenFace A f F))

/-- Every face `G` of `A ∘ f` is the union of all faces of `A` contained in `G`. -/
theorem face_eq_biUnion_subfaces (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ι' → ι) (G : Face (A ∘ f)) :
    G.val = ⋃ (F : Face A) (_ : F.val ⊆ G.val), F.val := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun _ h ↦ h)
  refine Set.mem_iUnion₂.mpr ⟨faceAt A x, ?_, self_mem_faceOfPoint A x⟩
  rw [← coarsenFace_eq_iff_subset, coarsenFace_faceAt]
  exact faceAt_eq_of_mem hx

/-- Distinct faces of `A` are pairwise disjoint. -/
theorem pairwiseDisjoint_subfaces (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) :
    Set.PairwiseDisjoint (Set.univ : Set (Face A)) (fun F ↦ F.val) :=
  fun F₁ _ F₂ _ hne ↦ F₁.property.disjoint_of_ne F₂.property (fun h ↦ hne (Face.ext h))

private lemma exists_forall_ne_zero_of_finite_linearMap {S : Type*} [AddCommGroup S] [Module ℝ S]
    {α : Type*} (s : Finset α) (φ : α → (S →ₗ[ℝ] ℝ)) (hφ : ∀ a ∈ s, φ a ≠ 0) :
    ∃ v : S, ∀ a ∈ s, φ a v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  | @insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih (fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))
    obtain ⟨w, hw⟩ : ∃ w : S, φ a w ≠ 0 := by
      by_contra h; push Not at h
      exact hφ a (Finset.mem_insert_self a s) (LinearMap.ext h)
    let bad : Finset ℝ := (insert a s).image (fun b ↦ -(φ b v) / (φ b w))
    obtain ⟨t, -, ht⟩ := Set.Infinite.exists_notMem_finset Set.infinite_univ bad
    refine ⟨v + t • w, fun b hb ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hbw : φ b w = 0
    · rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact (hw hbw).elim
      · rw [hbw, mul_zero, add_zero]; exact hv b hbs
    · intro hzero
      exact ht (Finset.mem_image.mpr ⟨b, hb, ((eq_div_iff hbw).mpr (by linarith)).symm⟩)

/-- For a finite arrangement `A` in a real vector space `V` and any sub-arrangement `A ∘ f`,
every face `G` of `A ∘ f` contains a subface `F` of `A` of the exact same affine dimension. -/
theorem exists_subface_faceDim_eq [Finite ι]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ι' → ι) (G : Face (A ∘ f)) :
    ∃ F : Face A, F.val ⊆ G.val ∧ faceDim F.val = faceDim G.val := by
  classical
  by_contra hno; push Not at hno
  obtain ⟨x₀, hx₀⟩ := G.property.1
  let S := vectorSpan ℝ G.val
  have hsub : ∀ {y}, y ∈ G.val → y - x₀ ∈ S := fun hy ↦ by
    simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hy hx₀
  let subfaces : Finset (Face A) := Finset.univ.filter (fun F : Face A ↦ F.val ⊆ G.val)
  have hex_fun : ∀ F (hF : F ∈ subfaces),
      ∃ (φ : S →ₗ[ℝ] ℝ) (c : ℝ), φ ≠ 0 ∧
        ∀ (y : V) (hy : y ∈ F.val), φ ⟨y - x₀, hsub ((Finset.mem_filter.mp hF).2 hy)⟩ = c := by
    intro F hF
    have hFG : F.val ⊆ G.val := (Finset.mem_filter.mp hF).2
    have hlt : (vectorSpan ℝ F.val).comap S.subtype < (⊤ : Submodule ℝ S) := by
      rw [lt_top_iff_ne_top]; intro htop
      have heq : vectorSpan ℝ F.val = S := le_antisymm (vectorSpan_mono ℝ hFG) fun v hv ↦ by
        have hv' : (⟨v, hv⟩ : S) ∈ (⊤ : Submodule ℝ S) := trivial
        rw [← htop, Submodule.mem_comap] at hv'; exact hv'
      exact hno F hFG (by rw [faceDim_def, faceDim_def, heq])
    obtain ⟨φ, hφ_ne, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    obtain ⟨y₀, hy₀⟩ := F.property.1
    refine ⟨φ, φ ⟨y₀ - x₀, hsub (hFG hy₀)⟩, hφ_ne, fun y hy ↦ ?_⟩
    have hdiff : y - y₀ ∈ vectorSpan ℝ F.val := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hy hy₀
    have hsum : (⟨y - x₀, hsub (hFG hy)⟩ : S) =
        ⟨y - y₀, vectorSpan_mono ℝ hFG hdiff⟩ + ⟨y₀ - x₀, hsub (hFG hy₀)⟩ := by
      ext; simp [sub_add_sub_cancel]
    rw [hsum, map_add, hker hdiff, zero_add]
  let φ : Face A → (S →ₗ[ℝ] ℝ) := fun F ↦ if hF : F ∈ subfaces then (hex_fun F hF).choose else 0
  let c : Face A → ℝ := fun F ↦
    if hF : F ∈ subfaces then (hex_fun F hF).choose_spec.choose else 0
  have hφ_ne : ∀ F ∈ subfaces, φ F ≠ 0 := fun F hF ↦ by
    simp only [φ, hF, ↓reduceDIte]; exact (hex_fun F hF).choose_spec.choose_spec.1
  obtain ⟨v, hv⟩ := exists_forall_ne_zero_of_finite_linearMap subfaces φ hφ_ne
  let B : Set.range f → (V →ₗ[ℝ] ℝ) × ℝ := fun i ↦ A i.val
  have hG_eq : G.val = faceOfPoint B x₀ := by
    rw [show G.val = faceOfPoint (A ∘ f) x₀ by rw [← coe_faceAt, faceAt_eq_of_mem hx₀]]
    ext y
    simp only [mem_faceOfPoint_iff, funext_iff, signVector_apply, Function.comp_apply, B,
      Subtype.forall, Set.mem_range]
    exact ⟨fun h _ ⟨i', hi'⟩ ↦ hi' ▸ h i', fun h i' ↦ h (f i') ⟨i', rfl⟩⟩
  have hv_mem : v.val ∈ vectorSpan ℝ (faceOfSign B (signVector B x₀)) := by
    rw [← faceOfPoint_def, ← hG_eq]; exact v.property
  obtain ⟨ε, hε, hrel⟩ := exists_pos_add_smul_mem_faceOfSign B (signVector B x₀)
    (self_mem_faceOfPoint B x₀) hv_mem
  let roots : Finset ℝ := subfaces.image (fun F ↦ c F / φ F v)
  have hIoo_sub : Set.Ioo (-ε) ε ⊆ (roots : Set ℝ) := fun t ht ↦ by
    have hxt : x₀ + t • v.val ∈ G.val := by rw [hG_eq]; exact hrel t (abs_lt.mpr ht)
    rw [face_eq_biUnion_subfaces A f G, Set.mem_iUnion₂] at hxt
    obtain ⟨F, hFG, hmemF⟩ := hxt
    have hF_in : F ∈ subfaces := Finset.mem_filter.mpr ⟨Finset.mem_univ F, hFG⟩
    have heq : φ F (t • v) = c F := by
      have hvec : (⟨(x₀ + t • v.val) - x₀, hsub (hFG hmemF)⟩ : S) = t • v := by ext; simp
      rw [← hvec]; simp only [φ, c, hF_in, ↓reduceDIte]
      exact (hex_fun F hF_in).choose_spec.choose_spec.2 (x₀ + t • v.val) hmemF
    rw [map_smul, smul_eq_mul] at heq; rw [Finset.mem_coe]
    exact Finset.mem_image.mpr ⟨F, hF_in, ((eq_div_iff (hv F hF_in)).mpr heq).symm⟩
  exact (Set.Ioo_infinite (by linarith)) (roots.finite_toSet.subset hIoo_sub)

/-- If a subface `F₀` of `A` inside `G : Face (A ∘ f)` achieves the maximum affine dimension among
all subfaces of `A` contained in `G`, then `faceDim G.1 = faceDim F₀.1`. -/
theorem faceDim_eq_of_subface_max [Finite ι] [FiniteDimensional ℝ V]
    (A : ι → (V →ₗ[ℝ] ℝ) × ℝ) (f : ι' → ι) (G : Face (A ∘ f)) (F₀ : Face A)
    (hF₀ : F₀.val ⊆ G.val) (hmax : ∀ F : Face A, F.val ⊆ G.val → faceDim F.val ≤ faceDim F₀.val) :
    faceDim G.val = faceDim F₀.val := by
  obtain ⟨F, hFG, hdim⟩ := exists_subface_faceDim_eq A f G
  exact le_antisymm (hdim ▸ hmax F hFG) (faceDim_mono hF₀)

end Coarsening

/-! ### The canonical real braid arrangement -/

section Braid

/-- The canonical real braid arrangement in `Fin n → ℝ`, consisting of the hyperplanes
`x_i - x_j = 0` indexed by pairs `(i, j)` with `i < j`. -/
def braidArrangement (n : ℕ) :
    {p : Fin n × Fin n // p.1 < p.2} → ((Fin n → ℝ) →ₗ[ℝ] ℝ) × ℝ :=
  fun p ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) p.val.1 -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) p.val.2, 0)

lemma braidArrangement_def (n : ℕ) :
    braidArrangement n = fun p ↦ (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) p.val.1 -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) p.val.2, 0) := rfl

@[simp, grind =]
lemma eval_braidArrangement (n : ℕ) (p : {p : Fin n × Fin n // p.1 < p.2}) (x : Fin n → ℝ) :
    eval (braidArrangement n p) x = x p.val.1 - x p.val.2 := by
        simp [braidArrangement_def, eval_def]

/-- Two points in `Fin n → ℝ` have the same braid-arrangement sign vector if and only if they
induce the same strict coordinate order on `Fin n`. -/
theorem signVector_braidArrangement_eq_iff (n : ℕ) (x y : Fin n → ℝ) :
    signVector (braidArrangement n) x = signVector (braidArrangement n) y ↔
      ∀ i j : Fin n, (x i < x j ↔ y i < y j) := by
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hp := congrFun h ⟨(i, j), hij⟩
      simp only [signVector_apply, eval_braidArrangement] at hp
      rw [← sub_neg, ← sign_eq_neg_one_iff, hp, sign_eq_neg_one_iff, sub_neg]
    · simp only [lt_self_iff_false]
    · have hp := congrFun h ⟨(j, i), hji⟩
      simp only [signVector_apply, eval_braidArrangement] at hp
      rw [← sub_pos, ← sign_eq_one_iff, hp, sign_eq_one_iff, sub_pos]
  · intro h; funext ⟨⟨i, j⟩, _⟩
    simp only [signVector_apply, eval_braidArrangement, sign_apply, sub_pos, sub_neg,
      h i j, h j i]

/-- Positive nontrivial witness: the diagonal line `{x | x 0 = x 1}` is a face of
`braidArrangement 2`. -/
theorem isFace_braidArrangement_two_diag :
    IsFace (braidArrangement 2) {x : Fin 2 → ℝ | x 0 = x 1} := by
  rw [isFace_iff_exists_point]; refine ⟨0, Set.ext fun y ↦ ?_⟩
  rw [mem_faceOfPoint_iff, signVector_braidArrangement_eq_iff]
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, lt_self_iff_false, iff_false, not_lt]
  refine ⟨fun h i j ↦ ?_, fun h ↦ le_antisymm (h 1 0) (h 0 1)⟩
  fin_cases i <;> fin_cases j <;> simp [h]

/-- Positive nontrivial witness: the open half-plane `{x | x 0 < x 1}` is a face of
`braidArrangement 2`. -/
theorem isFace_braidArrangement_two_lt :
    IsFace (braidArrangement 2) {x : Fin 2 → ℝ | x 0 < x 1} := by
  rw [isFace_iff_exists_point]; refine ⟨fun i ↦ (i : ℝ), Set.ext fun y ↦ ?_⟩
  rw [mem_faceOfPoint_iff, signVector_braidArrangement_eq_iff]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h i j ↦ ?_, fun h ↦ (h 0 1).mpr (by norm_num)⟩
  fin_cases i <;> fin_cases j <;> simp [h, h.not_gt]

/-- Negative nontrivial witness: the whole plane `Set.univ` is not a face of
`braidArrangement 2`. -/
theorem not_isFace_braidArrangement_two_univ :
    ¬ IsFace (braidArrangement 2) (Set.univ : Set (Fin 2 → ℝ)) := by
  rw [isFace_iff_exists_point]; rintro ⟨x, hx⟩
  have heq : signVector (braidArrangement 2) 0 =
      signVector (braidArrangement 2) (fun i : Fin 2 ↦ (i : ℝ)) :=
    ((mem_faceOfPoint_iff _ _ _).mp (hx ▸ Set.mem_univ _)).trans
      ((mem_faceOfPoint_iff _ _ _).mp (hx ▸ Set.mem_univ _)).symm
  have hlt := ((signVector_braidArrangement_eq_iff 2 _ _).mp heq) 0 1
  norm_num at hlt

/-- For a surjective map `f : Fin n → Fin k`, the braid-arrangement face of `fun i ↦ (f i : ℝ)`
consists precisely of all compositions `w ∘ f` with `w : Fin k → ℝ` strictly monotone. -/
theorem faceOfPoint_braidArrangement_surj_eq {n k : ℕ} {f : Fin n → Fin k}
    (hf : Function.Surjective f) :
    faceOfPoint (braidArrangement n) (fun i ↦ (f i : ℝ)) =
      {y : Fin n → ℝ | ∃ w : Fin k → ℝ, StrictMono w ∧ y = w ∘ f} := by
  ext y
  rw [mem_faceOfPoint_iff, signVector_braidArrangement_eq_iff]
  simp only [Set.mem_ofPred_eq, Nat.cast_lt, Fin.val_fin_lt]
  refine ⟨fun hy ↦ ?_, fun ⟨w, hw, hy⟩ _ _ ↦ by subst hy; exact hw.lt_iff_lt⟩
  let s : Fin k → Fin n := fun j ↦ (hf j).choose
  have hs : ∀ j : Fin k, f (s j) = j := fun j ↦ (hf j).choose_spec
  refine ⟨fun j ↦ y (s j), fun a b hab ↦ (hy (s a) (s b)).mpr (by rw [hs, hs]; exact hab),
    funext fun i ↦ le_antisymm ?_ ?_⟩
  · exact not_lt.mp fun h ↦ lt_irrefl (f i) (by simpa [hs] using (hy (s (f i)) i).mp h)
  · exact not_lt.mp fun h ↦ lt_irrefl (f i) (by simpa [hs] using (hy i (s (f i))).mp h)

/-- The braid-arrangement face determined by a surjection `f : Fin n → Fin k` has affine
dimension `k`. -/
theorem faceDim_faceOfPoint_braidArrangement_surj {n k : ℕ} {f : Fin n → Fin k}
    (hf : Function.Surjective f) :
    faceDim (faceOfPoint (braidArrangement n) (fun i ↦ (f i : ℝ))) = k := by
  have hF_eq := faceOfPoint_braidArrangement_surj_eq hf
  let s : Fin k → Fin n := fun j ↦ (hf j).choose
  have hs : ∀ j : Fin k, f (s j) = j := fun j ↦ (hf j).choose_spec
  have hle : faceDim (faceOfPoint (braidArrangement n) (fun i ↦ (f i : ℝ))) ≤ k := by
    let π : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun y j ↦ y (s j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine faceDim_le_of_injOn_linearMap (faceAt (braidArrangement n) (fun i ↦ (f i : ℝ)))
      (π := π) ?_
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [coe_faceAt, hF_eq] at hy₁ hy₂
    obtain ⟨w₁, -, rfl⟩ := hy₁; obtain ⟨w₂, -, rfl⟩ := hy₂
    exact congrArg (· ∘ f) (funext fun j ↦ by simpa [π, hs j] using congrFun hEq j)
  have hge : k ≤ faceDim (faceOfPoint (braidArrangement n) (fun i ↦ (f i : ℝ))) := by
    let L : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun w i ↦ w (f i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hL_inj : Function.Injective L := fun w₁ w₂ hEq ↦ funext fun j ↦ by
      simpa [L, hs j] using congrFun hEq (s j)
    refine le_faceDim_of_openBox hL_inj (a := fun j : Fin k ↦ (j : ℝ))
      (b := fun j : Fin k ↦ (j : ℝ) + 1) (fun j ↦ by linarith) ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [hF_eq]
    refine ⟨w, fun a b hab ↦ ?_, rfl⟩
    have ha := (hw a (Set.mem_univ a)).2; have hb := (hw b (Set.mem_univ b)).1
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith
  exact le_antisymm hle hge

end Braid

end HyperplaneArrangement

end

public section

open scoped Finset

namespace HyperplaneArrangement

private lemma card_filter_lt_lt_card {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    #{v ∈ Finset.univ.image x | v < x i} < #(Finset.univ.image x) := by
  refine Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h ↦ ?_⟩)
  have hmem : x i ∈ Finset.univ.image x := Finset.mem_image_of_mem x (Finset.mem_univ i)
  rw [← h, Finset.mem_filter] at hmem; exact lt_irrefl (x i) hmem.2

private noncomputable def coordRank {n : ℕ} (x : Fin n → ℝ) :
    Fin n → Fin #(Finset.univ.image x) :=
  fun i ↦ ⟨#{v ∈ Finset.univ.image x | v < x i}, card_filter_lt_lt_card x i⟩

private lemma coordRank_lt_iff {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    coordRank x i < coordRank x j ↔ x i < x j := by
  have hmono : ∀ a b : Fin n, x a < x b → coordRank x a < coordRank x b := fun a b hab ↦ by
    change #{v ∈ Finset.univ.image x | v < x a} < #{v ∈ Finset.univ.image x | v < x b}
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩)
    · rw [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, lt_trans hv.2 hab⟩
    · have hmem : x a ∈ {v ∈ Finset.univ.image x | v < x b} :=
        Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x (Finset.mem_univ a), hab⟩
      rw [← heq, Finset.mem_filter] at hmem; exact lt_irrefl (x a) hmem.2
  refine ⟨fun h ↦ ?_, hmono i j⟩
  by_contra hnot
  rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
  · exact lt_irrefl (coordRank x i) (by simp only [coordRank, heq] at h; exact h)
  · exact lt_asymm h (hmono j i hlt)

private lemma coordRank_surjective {n : ℕ} (x : Fin n → ℝ) :
    Function.Surjective (coordRank x) := by
  let S := Finset.univ.image x
  let rk : S → Fin #S := fun a ↦
    ⟨#{v ∈ S | v < a.val}, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun h ↦
        lt_irrefl a.val (Finset.mem_filter.mp
            (by rw [h]; exact a.property : a.val ∈ {v ∈ S | v < a.val})).2⟩)⟩
  have hrk_inj : Function.Injective rk := fun a b hab ↦ by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp a.property; obtain ⟨j, -, hj⟩ :=
        Finset.mem_image.mp b.property
    have hcr : coordRank x i = coordRank x j :=
      Fin.ext (by simpa [coordRank, rk, S, hi, hj] using congrArg Fin.val hab)
    have h1 : ¬ x i < x j := fun h ↦ lt_irrefl _ (hcr ▸ (coordRank_lt_iff x i j).mpr h)
    have h2 : ¬ x j < x i := fun h ↦ lt_irrefl _ (hcr ▸ (coordRank_lt_iff x j i).mpr h)
    exact Subtype.ext (hi.symm.trans ((le_antisymm (not_lt.mp h2) (not_lt.mp h1)).trans hj))
  intro r
  obtain ⟨⟨v, hv⟩, hr⟩ :=
    ((Fintype.bijective_iff_injective_and_card rk).mpr ⟨hrk_inj, by simp⟩).2 r
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨i, hr⟩

private lemma card_image_eq_faceDim_braid {n : ℕ} (x : Fin n → ℝ) :
    #(Finset.univ.image x) = faceDim (faceOfPoint (braidArrangement n) x) := by
  have hsame : faceOfPoint (braidArrangement n) x =
      faceOfPoint (braidArrangement n) (fun i ↦ (coordRank x i : ℝ)) := by
    rw [faceOfPoint_eq_iff, signVector_braidArrangement_eq_iff]
    intro i j; simpa [Nat.cast_lt, Fin.val_fin_lt] using (coordRank_lt_iff x i j).symm
  rw [hsame, faceDim_faceOfPoint_braidArrangement_surj (coordRank_surjective x)]

/-- Canonical bijection between `k`-dimensional faces of the `n`-dimensional real braid arrangement
and surjective functions `Fin n → Fin k`. -/
noncomputable def braidFaceOfDimEquivSurjection (n k : ℕ) :
    FaceOfDim (braidArrangement n) k ≃ {f : Fin n → Fin k // Function.Surjective f} where
  toFun F :=
    let x := F.val.property.1.choose
    have hcard : #(Finset.univ.image x) = k := by
      rw [card_image_eq_faceDim_braid x, ← coe_faceAt, faceAt_eq_of_mem
          F.val.property.1.choose_spec, F.property]
    ⟨fun i ↦ Fin.cast hcard (coordRank x i),
      (finCongr hcard).surjective.comp (coordRank_surjective x)⟩
  invFun f :=
    ⟨faceAt (braidArrangement n) (fun i ↦ (f.val i : ℝ)),
      faceDim_faceOfPoint_braidArrangement_surj f.property⟩
  left_inv F := by
    apply FaceOfDim.ext; dsimp only
    refine Eq.trans ?_ (faceAt_eq_of_mem F.val.property.1.choose_spec)
    rw [faceAt_eq_iff, signVector_braidArrangement_eq_iff]
    intro i j
    simp only [Fin.val_cast, Nat.cast_lt, Fin.val_fin_lt]
    exact coordRank_lt_iff F.val.property.1.choose i j
  right_inv f := by
    apply Subtype.ext; funext i; apply Fin.ext; dsimp only [Fin.val_cast]
    let x : Fin n → ℝ := (faceAt (braidArrangement n) (fun j ↦ (f.val j : ℝ))).property.1.choose
    have hx : x ∈ faceOfPoint (braidArrangement n) (fun j ↦ (f.val j : ℝ)) :=
      (faceAt (braidArrangement n) (fun j ↦ (f.val j : ℝ))).property.1.choose_spec
    rw [faceOfPoint_braidArrangement_surj_eq f.property] at hx
    obtain ⟨w, hw, hx_eq⟩ := hx
    have himg : Finset.univ.image x = Finset.univ.image w := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, hx_eq, Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨f.val a, ha⟩, fun ⟨j, hj⟩ ↦ let ⟨a, ha⟩ := f.property j; ⟨a, ha ▸ hj⟩⟩
    change #{v ∈ Finset.univ.image x | v < x i} = (f.val i : ℕ)
    rw [himg, hx_eq, Function.comp_apply, Finset.filter_image,
      Finset.card_image_of_injective _ hw.injective]
    simp_rw [hw.lt_iff_lt]
    rw [← Finset.card_range (f.val i : ℕ)]
    refine Finset.card_bij (fun j _ ↦ (j : ℕ))
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm)
          (f.val i).isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)

@[simp]
lemma braidFaceOfDimEquivSurjection_symm_apply (n k : ℕ)
    (f : {f : Fin n → Fin k // Function.Surjective f}) :
    ((braidFaceOfDimEquivSurjection n k).symm f).val =
      faceAt (braidArrangement n) (fun i ↦ (f.val i : ℝ)) := by rfl

/-- The surjection associated with a `k`-dimensional braid face `F` preserves the strict
coordinate order of every point `x ∈ F.1.1`. -/
theorem braidFaceOfDimEquivSurjection_lt_iff {n k : ℕ} (F : FaceOfDim (braidArrangement n) k)
    {x : Fin n → ℝ} (hx : x ∈ F.val.val) (i j : Fin n) :
    (braidFaceOfDimEquivSurjection n k F).val i < (braidFaceOfDimEquivSurjection n k F).val j ↔
      x i < x j := by
  have hEq : faceAt (braidArrangement n) (fun m ↦
      ((braidFaceOfDimEquivSurjection n k F).val m : ℝ)) =
      faceAt (braidArrangement n) x := by
    have h1 := congrArg Subtype.val ((braidFaceOfDimEquivSurjection n k).symm_apply_apply F)
    rw [braidFaceOfDimEquivSurjection_symm_apply] at h1
    exact h1.trans (faceAt_eq_of_mem hx).symm
  have hord := ((signVector_braidArrangement_eq_iff n _ _).mp ((faceAt_eq_iff _ _ _).mp hEq)) i j
  simpa [Nat.cast_lt, Fin.val_fin_lt] using hord

/-- The number of `k`-dimensional faces of the `n`-dimensional real braid arrangement equals
`k! * S(n, k)` (the number of ordered set partitions of `Fin n` into `k` nonempty blocks). -/
theorem card_braidFaceOfDim (n k : ℕ) :
    Fintype.card (FaceOfDim (braidArrangement n) k) =
      k.factorial * Nat.stirlingSecond n k := by
  classical
  rw [Fintype.card_congr (braidFaceOfDimEquivSurjection n k), Fintype.card_surjective,
    Fintype.card_fin, Fintype.card_fin]

end HyperplaneArrangement

end
