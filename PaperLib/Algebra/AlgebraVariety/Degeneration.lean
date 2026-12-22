module

public import PaperLib.Algebra.AlgebraVariety.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Degenerations, Irreducible Components, Rigidity, and Parametrized Bases

Foundational Layer 3 theory of geometric degenerations, irreducible-component decompositions,
rigid algebras, and parametrized-basis limit criteria on finite-dimensional algebra varieties
`AlgStruct K n`:

1. Degenerations `DegeneratesTo` (`c₂ ∈ MvPolynomial.zariskiClosure K (orbit c₁)`), proper
   degenerations `ProperlyDegeneratesTo`, preorder and `GL_n`-invariance properties, closure under
   `GL_n`-invariant Zariski-closed varieties, and universal degeneration to the abelian algebra `0`.
2. Rigidity `IsRigidIn` (openness of `orbit c` in `V`), finite unique irredundant decomposition
   `irreducibleComponentsIn V`, irreducibility of orbits and orbit closures over infinite fields,
   `GL_n`-invariance of irreducible components, and the rigidity-component equivalence for locally
   closed orbits.
3. Algebraic polynomial-family degeneration criterion over any infinite field and the complex
   parametrized-basis limit criterion `paramBasisStruct` / `IsParametrizedBasis`, with direct
   basis-multiplication verification lemma `isParametrizedBasis_of_basisMul_tendsto`.
4. Concrete non-vacuity and separation witnesses on `heisenbergStruct` and `AlgStruct K 1`.

## Main declarations

- `AlgebraVariety.DegeneratesTo`, `AlgebraVariety.degeneratesTo_iff_zariskiClosure_orbit_subset`,
  `AlgebraVariety.DegeneratesTo.mem_of_isZariskiClosed`, `AlgebraVariety.degeneratesTo_zero`,
  `AlgebraVariety.ProperlyDegeneratesTo`
- `AlgebraVariety.IsRigidIn`, `AlgebraVariety.isRigidIn_iff_isOpen_subtype`,
  `AlgebraVariety.not_isRigidIn_of_properlyDegeneratesTo`, `AlgebraVariety.irreducibleComponentsIn`,
  `AlgebraVariety.finite_irreducibleComponentsIn`,
  `AlgebraVariety.sUnion_irreducibleComponentsIn_eq`,
  `AlgebraVariety.eq_irreducibleComponentsIn_of_finite_cover`, `AlgebraVariety.isIrreducible_orbit`,
  `AlgebraVariety.isIrreducible_zariskiClosure_orbit`,
  `AlgebraVariety.isInvariant_of_mem_irreducibleComponentsIn`,
  `AlgebraVariety.IsRigidIn.zariskiClosure_orbit_mem_irreducibleComponentsIn`,
  `AlgebraVariety.isRigidIn_iff_zariskiClosure_orbit_mem_irreducibleComponentsIn_of_isLocallyClosed`
- `AlgebraVariety.degeneratesTo_of_polynomial_family`, `AlgebraVariety.paramBasisStruct`,
  `AlgebraVariety.IsParametrizedBasis`, `AlgebraVariety.IsParametrizedBasis.degeneratesTo`,
  `AlgebraVariety.isParametrizedBasis_of_basisMul_tendsto`
- `AlgebraVariety.heisenbergStruct_properlyDegeneratesTo_zero`,
  `AlgebraVariety.not_degeneratesTo_zero_heisenbergStruct`,
  `AlgebraVariety.isRigidIn_witness_one`, `AlgebraVariety.isParametrizedBasis_heisenberg_zero`
-/

@[expose] public section

open scoped Matrix

namespace AlgebraVariety

/-! ### 1. Degenerations and Proper Degenerations -/

section OrbitBasic
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Isomorphic structure constant tensors have identical `GL_n(R)`-orbits. -/
theorem orbit_eq_of_isomorphic {c₁ c₂ : AlgStruct R n} (h : Isomorphic c₁ c₂) :
    orbit c₁ = orbit c₂ := by
  ext c; exact ⟨fun hc ↦ h.symm.trans hc, fun hc ↦ h.trans hc⟩

/-- The `GL_n(R)` conjugation action fixes the zero structure constant tensor. -/
@[simp, grind =] theorem conjAction_zero (g : Matrix.GeneralLinearGroup (Fin n) R) :
    conjAction g (0 : AlgStruct R n) = 0 := by
  simpa using (conjActionLinearEquiv g).map_zero

/-- The `GL_n(R)`-orbit of the zero structure constant tensor is `{0}`. -/
@[simp] theorem orbit_zero : orbit (0 : AlgStruct R n) = {(0 : AlgStruct R n)} := by
  ext c; simp only [mem_orbit_iff, conjAction_zero, exists_const, Set.mem_singleton_iff]
  exact eq_comm

/-- Left multiplication by `g ∈ GL_n(R)` maps `orbit c` onto itself. -/
theorem conjAction_image_orbit (g : Matrix.GeneralLinearGroup (Fin n) R) (c : AlgStruct R n) :
    conjAction g '' orbit c = orbit c := by
  ext d; simp only [Set.mem_image, mem_orbit_iff]
  exact ⟨fun ⟨_, ⟨h, rfl⟩, hd⟩ ↦ ⟨g * h, by rw [conjAction_mul, hd]⟩,
    fun ⟨h, hd⟩ ↦ ⟨conjAction (g⁻¹ * h) c, ⟨g⁻¹ * h, rfl⟩, by
      rw [← conjAction_mul, mul_inv_cancel_left, hd]⟩⟩
end OrbitBasic

section Degeneration
variable {K : Type*} [Field K] {n : ℕ}

/-- The Zariski closure of a `GL_n(K)`-orbit is `GL_n(K)`-invariant. -/
theorem conjAction_mem_zariskiClosure_orbit (g : Matrix.GeneralLinearGroup (Fin n) K)
    {c₁ c₂ : AlgStruct K n} (h : c₂ ∈ MvPolynomial.zariskiClosure K (orbit c₁)) :
    conjAction g c₂ ∈ MvPolynomial.zariskiClosure K (orbit c₁) := by
  rw [← conjAction_image_orbit g c₁, zariskiClosure_image_conjAction]; exact ⟨c₂, h, rfl⟩

/-- Structure constant tensor `c₁` degenerates to `c₂` if `c₂` lies in the Zariski closure of
`orbit c₁`. -/
def DegeneratesTo (c₁ c₂ : AlgStruct K n) : Prop :=
  c₂ ∈ MvPolynomial.zariskiClosure K (orbit c₁)

theorem degeneratesTo_def {c₁ c₂ : AlgStruct K n} :
    DegeneratesTo c₁ c₂ ↔ c₂ ∈ MvPolynomial.zariskiClosure K (orbit c₁) := Iff.rfl

/-- Polynomial characterization of degeneration: every polynomial vanishing on `orbit c₁` vanishes
at `c₂`. -/
theorem degeneratesTo_iff {c₁ c₂ : AlgStruct K n} :
    DegeneratesTo c₁ c₂ ↔
      ∀ p : MvPolynomial (Fin n × Fin n × Fin n) K,
        (∀ g : Matrix.GeneralLinearGroup (Fin n) K, MvPolynomial.aeval (conjAction g c₁) p = 0) →
          MvPolynomial.aeval c₂ p = 0 := by
  rw [degeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff]
  exact ⟨fun h p hp ↦ h p fun c ⟨g, hg⟩ ↦ hg ▸ hp g, fun h p hp ↦ h p fun g ↦ hp _ ⟨g, rfl⟩⟩

/-- Every structure constant tensor degenerates to itself. -/
@[simp] theorem DegeneratesTo.refl (c : AlgStruct K n) : DegeneratesTo c c :=
  (MvPolynomial.zariskiClosure K).le_closure (orbit c) (self_mem_orbit c)

/-- Isomorphic structure constant tensors degenerate to each other. -/
theorem DegeneratesTo.of_isomorphic {c₁ c₂ : AlgStruct K n} (h : Isomorphic c₁ c₂) :
    DegeneratesTo c₁ c₂ :=
  (MvPolynomial.zariskiClosure K).le_closure (orbit c₁) h

/-- `c₁` degenerates to `c₂` if and only if the Zariski closure of `orbit c₂` is contained in the
Zariski closure of `orbit c₁`. -/
theorem degeneratesTo_iff_zariskiClosure_orbit_subset {c₁ c₂ : AlgStruct K n} :
    DegeneratesTo c₁ c₂ ↔
      MvPolynomial.zariskiClosure K (orbit c₂) ⊆ MvPolynomial.zariskiClosure K (orbit c₁) := by
  refine ⟨fun h ↦ ((MvPolynomial.zariskiClosure K).isClosed_closure (orbit c₁)).closure_le_iff.mpr
      ?_, fun h ↦ h ((MvPolynomial.zariskiClosure K).le_closure _ (self_mem_orbit c₂))⟩
  rintro _ ⟨g, rfl⟩; exact conjAction_mem_zariskiClosure_orbit g h

/-- Degeneration is transitive. -/
theorem DegeneratesTo.trans {c₁ c₂ c₃ : AlgStruct K n}
    (h₁₂ : DegeneratesTo c₁ c₂) (h₂₃ : DegeneratesTo c₂ c₃) : DegeneratesTo c₁ c₃ :=
  (degeneratesTo_iff_zariskiClosure_orbit_subset.mp h₁₂) h₂₃

/-- Degeneration depends only on the `GL_n(K)`-isomorphism classes of its arguments. -/
theorem degeneratesTo_congr {c₁ c₁' c₂ c₂' : AlgStruct K n}
    (h₁ : Isomorphic c₁ c₁') (h₂ : Isomorphic c₂ c₂') :
    DegeneratesTo c₁ c₂ ↔ DegeneratesTo c₁' c₂' :=
  ⟨fun h ↦ (DegeneratesTo.of_isomorphic h₁.symm).trans (h.trans (DegeneratesTo.of_isomorphic h₂)),
   fun h ↦ (DegeneratesTo.of_isomorphic h₁).trans (h.trans (DegeneratesTo.of_isomorphic h₂.symm))⟩

/-- Every `GL_n(K)`-invariant Zariski-closed subset of `AlgStruct K n` is closed under
degenerations. -/
theorem DegeneratesTo.mem_of_isZariskiClosed {V : Set (AlgStruct K n)} (hV : IsZariskiClosed V)
    (hinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∀ c ∈ V, conjAction g c ∈ V)
    {c₁ c₂ : AlgStruct K n} (h₁ : c₁ ∈ V) (hdeg : DegeneratesTo c₁ c₂) : c₂ ∈ V := by
  have horb : orbit c₁ ⊆ V := by rintro _ ⟨g, rfl⟩; exact hinv g c₁ h₁
  exact (hV.closure_le_iff.mpr horb) hdeg

/-- The zero structure constant tensor degenerates only to itself. -/
@[simp] theorem zero_degeneratesTo_iff {c : AlgStruct K n} :
    DegeneratesTo (0 : AlgStruct K n) c ↔ c = 0 := by
  refine ⟨fun h ↦ funext fun p ↦ ?_, by rintro rfl; exact DegeneratesTo.refl 0⟩
  rw [degeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff] at h
  have hp := h (MvPolynomial.X p) (by
    rintro _ ⟨g, rfl⟩; simp only [conjAction_zero, MvPolynomial.aeval_X, Pi.zero_apply])
  simpa only [MvPolynomial.aeval_X, Pi.zero_apply] using hp

/-- Over an infinite field `K`, every structure constant tensor degenerates to the zero (abelian)
structure constant tensor. -/
theorem degeneratesTo_zero [Infinite K] (c : AlgStruct K n) : DegeneratesTo c 0 := by
  rw [degeneratesTo_def, MvPolynomial.zariskiClosure_apply]
  refine MvPolynomial.mem_zeroLocus_vanishingIdeal_of_forall_add_smul_mem (v := c) fun t ht ↦ ?_
  rw [zero_add]
  let g : Matrix.GeneralLinearGroup (Fin n) K :=
    ⟨t⁻¹ • (1 : Matrix (Fin n) (Fin n) K), t • (1 : Matrix (Fin n) (Fin n) K),
      by simp [ht], by simp [ht]⟩
  refine ⟨g, ?_⟩
  rw [← AlgStruct.toBilinMap_ext_iff]; refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  have hgv : g.val = t⁻¹ • (1 : Matrix (Fin n) (Fin n) K) := rfl
  have hgiv : (g⁻¹).val = t • (1 : Matrix (Fin n) (Fin n) K) := rfl
  rw [conjAction_toBilinMap, hgv, hgiv]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, map_smul, LinearMap.smul_apply, smul_smul,
    inv_mul_cancel_left₀ ht]
  ext k; simp only [Pi.smul_apply, smul_eq_mul, AlgStruct.toBilinMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Structure constant tensor `c₁` properly degenerates to `c₂` if `c₁` degenerates to `c₂` and
`c₁` is not isomorphic to `c₂`. -/
def ProperlyDegeneratesTo (c₁ c₂ : AlgStruct K n) : Prop :=
  DegeneratesTo c₁ c₂ ∧ ¬ Isomorphic c₁ c₂

theorem properlyDegeneratesTo_def {c₁ c₂ : AlgStruct K n} :
    ProperlyDegeneratesTo c₁ c₂ ↔ DegeneratesTo c₁ c₂ ∧ ¬ Isomorphic c₁ c₂ := Iff.rfl

theorem properlyDegeneratesTo_iff {c₁ c₂ : AlgStruct K n} :
    ProperlyDegeneratesTo c₁ c₂ ↔ DegeneratesTo c₁ c₂ ∧ ¬ Isomorphic c₁ c₂ := Iff.rfl

theorem ProperlyDegeneratesTo.degeneratesTo {c₁ c₂ : AlgStruct K n}
    (h : ProperlyDegeneratesTo c₁ c₂) : DegeneratesTo c₁ c₂ := h.1

theorem ProperlyDegeneratesTo.not_isomorphic {c₁ c₂ : AlgStruct K n}
    (h : ProperlyDegeneratesTo c₁ c₂) : ¬ Isomorphic c₁ c₂ := h.2

/-- Proper degeneration is irreflexive. -/
@[simp] theorem ProperlyDegeneratesTo.irrefl (c : AlgStruct K n) : ¬ ProperlyDegeneratesTo c c :=
  fun h ↦ h.2 (Isomorphic.refl c)

/-- Proper degeneration depends only on the `GL_n(K)`-isomorphism classes of its arguments. -/
theorem properlyDegeneratesTo_congr {c₁ c₁' c₂ c₂' : AlgStruct K n}
    (h₁ : Isomorphic c₁ c₁') (h₂ : Isomorphic c₂ c₂') :
    ProperlyDegeneratesTo c₁ c₂ ↔ ProperlyDegeneratesTo c₁' c₂' :=
  and_congr (degeneratesTo_congr h₁ h₂) (not_congr
    ⟨fun h ↦ h₁.symm.trans (h.trans h₂), fun h ↦ h₁.trans (h.trans h₂.symm)⟩)

/-- A chain of degenerations between non-isomorphic tensors is a proper degeneration. -/
theorem ProperlyDegeneratesTo.trans_of_not_isomorphic {c₁ c₂ c₃ : AlgStruct K n}
    (h₁₂ : DegeneratesTo c₁ c₂) (h₂₃ : DegeneratesTo c₂ c₃) (hne : ¬ Isomorphic c₁ c₃) :
    ProperlyDegeneratesTo c₁ c₃ := ⟨h₁₂.trans h₂₃, hne⟩
end Degeneration

/-! ### 2. Rigidity and Irreducible-Component Decomposition -/

section RigidityAndComponents
variable {K : Type*} [Field K] {n : ℕ}

/-- A structure constant tensor `c ∈ V` is rigid in `V` if its `GL_n(K)`-orbit is open in `V`
with respect to the subspace Zariski topology. -/
def IsRigidIn (V : Set (AlgStruct K n)) (c : AlgStruct K n) : Prop :=
  c ∈ V ∧ ∃ U : Set (AlgStruct K n), (zariskiTopology K n).IsOpen U ∧ V ∩ U = orbit c

theorem isRigidIn_def {V : Set (AlgStruct K n)} {c : AlgStruct K n} :
    IsRigidIn V c ↔
      c ∈ V ∧ ∃ U : Set (AlgStruct K n), (zariskiTopology K n).IsOpen U ∧ V ∩ U = orbit c := Iff.rfl

theorem isRigidIn_iff {V : Set (AlgStruct K n)} {c : AlgStruct K n} :
    IsRigidIn V c ↔
      c ∈ V ∧ ∃ U : Set (AlgStruct K n), (zariskiTopology K n).IsOpen U ∧ V ∩ U = orbit c := Iff.rfl

/-- Characterization of rigidity via openness of `Subtype.val ⁻¹' orbit c` in `↥V`. -/
theorem isRigidIn_iff_isOpen_subtype {V : Set (AlgStruct K n)} {c : AlgStruct K n} :
    IsRigidIn V c ↔
      orbit c ⊆ V ∧
        @IsOpen (↥V) (@instTopologicalSpaceSubtype _ _ (zariskiTopology K n))
          ((Subtype.val : ↥V → AlgStruct K n) ⁻¹' orbit c) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  refine ⟨fun ⟨_, U, hU, hVU⟩ ↦ ⟨hVU ▸ Set.inter_subset_left, isOpen_induced_iff.mpr ⟨U, hU,
      Set.ext fun ⟨x, hx⟩ ↦ ⟨fun hxU ↦ hVU ▸ ⟨hx, hxU⟩, fun hxo ↦ (hVU.symm ▸ hxo).2⟩⟩⟩,
    fun ⟨horb, hopen⟩ ↦ ?_⟩
  rcases isOpen_induced_iff.mp hopen with ⟨U, hU, hpre⟩
  refine ⟨horb (self_mem_orbit c), U, hU, Set.ext fun x ↦ ⟨fun ⟨hxV, hxU⟩ ↦ ?_, fun hxo ↦ ?_⟩⟩
  · have : (⟨x, hxV⟩ : ↥V) ∈ Subtype.val ⁻¹' U := hxU; rwa [hpre] at this
  · refine ⟨horb hxo, ?_⟩
    have : (⟨x, horb hxo⟩ : ↥V) ∈ Subtype.val ⁻¹' orbit c := hxo; rwa [← hpre] at this

/-- Rigidity in a `GL_n(K)`-invariant subset `V` depends only on the isomorphism class of `c`. -/
theorem isRigidIn_congr {V : Set (AlgStruct K n)}
    (hinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∀ x ∈ V, conjAction g x ∈ V)
    {c₁ c₂ : AlgStruct K n} (h : Isomorphic c₁ c₂) : IsRigidIn V c₁ ↔ IsRigidIn V c₂ := by
  have horb := orbit_eq_of_isomorphic h
  have hmem : c₁ ∈ V ↔ c₂ ∈ V :=
    ⟨fun h1 ↦ by rcases h with ⟨g, rfl⟩; exact hinv g c₁ h1,
     fun h2 ↦ by rcases h.symm with ⟨g, rfl⟩; exact hinv g c₂ h2⟩
  simp only [isRigidIn_def, horb, hmem]

/-- If `c₁ ∈ V` properly degenerates to `c₂` inside a `GL_n(K)`-invariant `V`, then `c₂` is not
rigid in `V`. -/
theorem not_isRigidIn_of_properlyDegeneratesTo {V : Set (AlgStruct K n)}
    (hinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∀ x ∈ V, conjAction g x ∈ V)
    {c₁ c₂ : AlgStruct K n} (h₁ : c₁ ∈ V) (hdeg : ProperlyDegeneratesTo c₁ c₂) :
    ¬ IsRigidIn V c₂ := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  rintro ⟨_, U, hU, hVU⟩
  have hc₂cl : c₂ ∈ closure (orbit c₁) := by rw [closure_zariskiTopology_eq]; exact hdeg.1
  rcases mem_closure_iff.mp hc₂cl U hU (hVU.symm ▸ self_mem_orbit c₂).2 with ⟨y, hyU, hyo₁⟩
  have hyV : y ∈ V := by rcases hyo₁ with ⟨g, rfl⟩; exact hinv g c₁ h₁
  have hyo₂ : y ∈ orbit c₂ := hVU ▸ ⟨hyV, hyU⟩
  exact hdeg.2 (Isomorphic.trans hyo₁ (Isomorphic.symm hyo₂))

/-- The set of irreducible components of `V ⊆ AlgStruct K n` (with the subspace Zariski topology),
represented as subsets of `AlgStruct K n`. -/
def irreducibleComponentsIn (V : Set (AlgStruct K n)) : Set (Set (AlgStruct K n)) :=
  (fun S : Set ↥V ↦ (Subtype.val : ↥V → AlgStruct K n) '' S) ''
    (@irreducibleComponents ↥V (@instTopologicalSpaceSubtype _ _ (zariskiTopology K n)))

theorem irreducibleComponentsIn_def (V : Set (AlgStruct K n)) :
    irreducibleComponentsIn V =
      (fun S : Set ↥V ↦ (Subtype.val : ↥V → AlgStruct K n) '' S) ''
        (@irreducibleComponents ↥V (@instTopologicalSpaceSubtype _ _ (zariskiTopology K n))) := rfl

/-- Every subset `V ⊆ AlgStruct K n` has only finitely many Zariski irreducible components. -/
theorem finite_irreducibleComponentsIn (V : Set (AlgStruct K n)) :
    (irreducibleComponentsIn V).Finite := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  have : TopologicalSpace.NoetherianSpace (AlgStruct K n) := noetherianSpace_zariskiTopology
  exact Set.Finite.image _ TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

/-- Every subset `V ⊆ AlgStruct K n` equals the union of its irreducible components. -/
theorem sUnion_irreducibleComponentsIn_eq (V : Set (AlgStruct K n)) :
    ⋃₀ irreducibleComponentsIn V = V := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  ext x; simp only [irreducibleComponentsIn, Set.sUnion_image, Set.mem_iUnion, Set.mem_image,
    Subtype.exists, exists_and_right, exists_eq_right]
  refine ⟨fun ⟨_, _, hxV, _⟩ ↦ hxV, fun hxV ↦ ?_⟩
  rcases Set.mem_sUnion.mp (sUnion_irreducibleComponents (X := ↥V) ▸ Set.mem_univ (⟨x, hxV⟩ : ↥V))
    with ⟨S, hS, hxS⟩
  exact ⟨S, hS, hxV, hxS⟩

private lemma isIrreducible_preimage_subtype {V W : Set (AlgStruct K n)} (hWV : W ⊆ V)
    (hW : @IsIrreducible _ (zariskiTopology K n) W) :
    @IsIrreducible ↥V (@instTopologicalSpaceSubtype _ _ (zariskiTopology K n))
      ((Subtype.val : ↥V → AlgStruct K n) ⁻¹' W) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  refine ⟨by rcases hW.1 with ⟨x, hx⟩; exact ⟨⟨x, hWV hx⟩, hx⟩, fun U₁ U₂ hU₁ hU₂ h₁ h₂ ↦ ?_⟩
  rcases isOpen_induced_iff.mp hU₁ with ⟨O₁, hO₁, rfl⟩
  rcases isOpen_induced_iff.mp hU₂ with ⟨O₂, hO₂, rfl⟩
  rcases hW.2 O₁ O₂ hO₁ hO₂ (by rcases h₁ with ⟨x, hx⟩; exact ⟨x.val, hx⟩)
    (by rcases h₂ with ⟨x, hx⟩; exact ⟨x.val, hx⟩) with ⟨x, hxW, hxO⟩
  exact ⟨⟨x, hWV hxW⟩, hxW, hxO⟩

/-- Characterization of `irreducibleComponentsIn V` as the maximal irreducible subsets of `V`. -/
theorem mem_irreducibleComponentsIn_iff {V Z : Set (AlgStruct K n)} :
    Z ∈ irreducibleComponentsIn V ↔
      Maximal (fun W ↦ W ⊆ V ∧ @IsIrreducible _ (zariskiTopology K n) W) Z := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨⟨Subtype.coe_image_subset V S, hS.1.image _ continuous_subtypeVal.continuousOn⟩, ?_⟩
    rintro W ⟨hWV, hWirr⟩ hSW
    exact fun x hxW ↦ ⟨⟨x, hWV hxW⟩,
      hS.2 (isIrreducible_preimage_subtype hWV hWirr) (fun y hy ↦ hSW ⟨y, hy, rfl⟩) hxW, rfl⟩
  · rintro ⟨⟨hZV, hZirr⟩, hmax⟩
    refine ⟨Subtype.val ⁻¹' Z, ⟨isIrreducible_preimage_subtype hZV hZirr, ?_⟩, ?_⟩
    · intro S hSirr hpreS
      have himZ : Subtype.val '' S ⊆ Z :=
        hmax ⟨Subtype.coe_image_subset V S, hSirr.image _ continuous_subtypeVal.continuousOn⟩
          fun x hxZ ↦ ⟨⟨x, hZV hxZ⟩, hpreS hxZ, rfl⟩
      exact fun x hxS ↦ himZ ⟨x, hxS, rfl⟩
    · change Subtype.val '' (Subtype.val ⁻¹' Z) = Z
      rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hZV]

/-- Every irreducible component of a Zariski-closed set `V` is Zariski-closed. -/
theorem isZariskiClosed_of_mem_irreducibleComponentsIn {V Z : Set (AlgStruct K n)}
    (hV : IsZariskiClosed V) (hZ : Z ∈ irreducibleComponentsIn V) : IsZariskiClosed Z := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  rcases hZ with ⟨S, hS, rfl⟩
  rcases isClosed_induced_iff.mp (isClosed_of_mem_irreducibleComponents S hS) with ⟨C, hC, rfl⟩
  change IsZariskiClosed (Subtype.val '' (Subtype.val ⁻¹' C))
  rw [Subtype.image_preimage_coe, ← isClosed_zariskiTopology_iff]
  exact (isClosed_zariskiTopology_iff.mpr hV).inter hC

private lemma isIrreducible_subset_of_finite_closed_sUnion {Z : Set (AlgStruct K n)}
    (hZ : @IsIrreducible _ (zariskiTopology K n) Z) {ℱ : Set (Set (AlgStruct K n))}
    (hℱ : ℱ.Finite) (hcl : ∀ W ∈ ℱ, IsZariskiClosed W) (hsub : Z ⊆ ⋃₀ ℱ) :
    ∃ W ∈ ℱ, Z ⊆ W := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  rcases isIrreducible_iff_sUnion_isClosed.mp hZ hℱ.toFinset
      (fun W hW ↦ isClosed_zariskiTopology_iff.mpr (hcl W (hℱ.mem_toFinset.mp hW)))
      (by simpa [Set.Finite.coe_toFinset] using hsub) with ⟨W, hW, hZW⟩
  exact ⟨W, hℱ.mem_toFinset.mp hW, hZW⟩

/-- Uniqueness of finite irredundant decomposition of a Zariski-closed set into irreducible
Zariski-closed subsets. -/
theorem eq_irreducibleComponentsIn_of_finite_cover {V : Set (AlgStruct K n)}
    {ℱ : Set (Set (AlgStruct K n))} (hℱ : ℱ.Finite) (hcl : ∀ Z ∈ ℱ, IsZariskiClosed Z)
    (hirr : ∀ Z ∈ ℱ, @IsIrreducible _ (zariskiTopology K n) Z) (hcov : ⋃₀ ℱ = V)
    (hirred : ∀ Z₁ ∈ ℱ, ∀ Z₂ ∈ ℱ, Z₁ ⊆ Z₂ → Z₁ = Z₂) : ℱ = irreducibleComponentsIn V := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  ext Z; constructor
  · intro hZ; rw [mem_irreducibleComponentsIn_iff]
    refine ⟨⟨hcov ▸ Set.subset_sUnion_of_mem hZ, hirr Z hZ⟩, ?_⟩
    rintro W ⟨hWV, hWirr⟩ hZW
    rcases isIrreducible_subset_of_finite_closed_sUnion hWirr hℱ hcl (hcov.symm ▸ hWV) with
      ⟨U, hU, hWU⟩
    exact (hirred Z hZ U hU (hZW.trans hWU)) ▸ hWU
  · intro hZ; rcases mem_irreducibleComponentsIn_iff.mp hZ with ⟨⟨hZV, hZirr⟩, hmax⟩
    rcases isIrreducible_subset_of_finite_closed_sUnion hZirr hℱ hcl (hcov.symm ▸ hZV) with
      ⟨U, hU, hZU⟩
    exact (subset_antisymm hZU (hmax ⟨hcov ▸ Set.subset_sUnion_of_mem hU, hirr U hU⟩ hZU)) ▸ hU

private def mkGL {A : Matrix (Fin n) (Fin n) K} (hdet : A.det ≠ 0) :
    Matrix.GeneralLinearGroup (Fin n) K :=
  ⟨A, A.det⁻¹ • A.adjugate,
    by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul],
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]⟩

variable (K n) in
private noncomputable def genericMat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) K) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

private noncomputable def clearDenomPoly (c : AlgStruct K n)
    (q : MvPolynomial (Fin n × Fin n × Fin n) K) : MvPolynomial (Fin n × Fin n) K :=
  let M := genericMat K n
  let N (p : Fin n × Fin n × Fin n) : MvPolynomial (Fin n × Fin n) K :=
    ∑ a, ∑ b, ∑ r, M p.2.2 r * M.adjugate a p.1 * M.adjugate b p.2.1 * MvPolynomial.C (c (a, b, r))
  ∑ m ∈ q.support, MvPolynomial.C (q.coeff m) *
    M.det ^ (2 * (q.totalDegree - m.sum fun _ e ↦ e)) * ∏ p ∈ m.support, (N p) ^ (m p)

private lemma eval_genericDet (A : Matrix (Fin n) (Fin n) K) :
    MvPolynomial.aeval (R := K) (fun ij : Fin n × Fin n ↦ A ij.1 ij.2)
      (genericMat K n).det = A.det := by
  let ev := MvPolynomial.aeval (R := K) (fun ij : Fin n × Fin n ↦ A ij.1 ij.2)
  change ev (genericMat K n).det = A.det; rw [AlgHom.map_det]
  congr 1; ext i j; simp [genericMat, ev, AlgHom.mapMatrix_apply]

private lemma clearDenom_eval_conjAction {c : AlgStruct K n}
    (q : MvPolynomial (Fin n × Fin n × Fin n) K) (A : Matrix (Fin n) (Fin n) K)
    (hdet : A.det ≠ 0) :
    MvPolynomial.aeval (fun ij : Fin n × Fin n ↦ A ij.1 ij.2) (clearDenomPoly c q) =
      A.det ^ (2 * q.totalDegree) * MvPolynomial.aeval (conjAction (mkGL hdet) c) q := by
  let ev := MvPolynomial.aeval (R := K) (fun ij : Fin n × Fin n ↦ A ij.1 ij.2)
  have hM : ev.mapMatrix (genericMat K n) = A := by
    ext i j; simp [genericMat, ev, AlgHom.mapMatrix_apply]
  have hD : ev (genericMat K n).det = A.det := eval_genericDet A
  have hAdj : ev.mapMatrix (genericMat K n).adjugate = A.adjugate := by
    rw [AlgHom.map_adjugate, hM]
  have hN (p : Fin n × Fin n × Fin n) :
      ev (∑ a, ∑ b, ∑ r, genericMat K n p.2.2 r * (genericMat K n).adjugate a p.1 *
        (genericMat K n).adjugate b p.2.1 * MvPolynomial.C (c (a, b, r))) =
        A.det ^ 2 * conjAction (mkGL hdet) c p := by
    rcases p with ⟨i, j, k⟩
    simp only [map_sum, map_mul, ev, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [conjAction_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hAdj_entry (p q : Fin n) : ev ((genericMat K n).adjugate p q) = A.adjugate p q :=
      congrFun (congrFun hAdj p) q
    change ev (genericMat K n k r) * ev ((genericMat K n).adjugate a i) *
      ev ((genericMat K n).adjugate b j) * c (a, b, r) =
      A.det ^ 2 * (A k r * (A.det⁻¹ * A.adjugate a i) * (A.det⁻¹ * A.adjugate b j) * c (a, b, r))
    rw [show ev (genericMat K n k r) = A k r by simp [genericMat, ev],
      hAdj_entry a i, hAdj_entry b j]; field_simp [hdet]
  change ev (clearDenomPoly c q) =
    A.det ^ (2 * q.totalDegree) * MvPolynomial.aeval (conjAction (mkGL hdet) c) q
  rw [clearDenomPoly, map_sum]
  conv_rhs => rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : (m.sum fun _ e ↦ e) ≤ q.totalDegree :=
    Finset.le_sup (f := fun s ↦ s.sum fun _ e ↦ e) hm
  simp only [map_mul, map_pow, map_prod, hD, hN, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  rw [show ev (MvPolynomial.C (q.coeff m)) = q.coeff m by simp [ev],
    show ∑ x ∈ m.support, 2 * m x = 2 * m.sum fun _ e ↦ e by rw [Finsupp.sum, Finset.mul_sum],
    Finset.prod_subset (Finset.subset_univ _) fun x _ hx ↦ by
      simp [Finsupp.notMem_support_iff.mp hx],
    mul_assoc (q.coeff m), ← mul_assoc (A.det ^ _), ← pow_add, ← mul_add,
    Nat.sub_add_cancel hdeg]
  ring

/-- Over an infinite field `K`, every `GL_n(K)`-orbit in `AlgStruct K n` is Zariski-irreducible. -/
theorem isIrreducible_orbit [Infinite K] (c : AlgStruct K n) :
    @IsIrreducible _ (zariskiTopology K n) (orbit c) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  refine ⟨⟨c, self_mem_orbit c⟩,
    isPreirreducible_iff_isClosed_union_isClosed.mpr fun Z₁ Z₂ hZ₁ hZ₂ hsub ↦ ?_⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hnot₁, hnot₂⟩
  rcases isZariskiClosed_iff_exists_ideal.mp (isClosed_zariskiTopology_iff.mp hZ₁) with ⟨I₁, rfl⟩
  rcases isZariskiClosed_iff_exists_ideal.mp (isClosed_zariskiTopology_iff.mp hZ₂) with ⟨I₂, rfl⟩
  rw [Set.not_subset] at hnot₁ hnot₂
  rcases hnot₁ with ⟨_, ⟨g₁, rfl⟩, hg₁⟩; rcases hnot₂ with ⟨_, ⟨g₂, rfl⟩, hg₂⟩
  rw [MvPolynomial.mem_zeroLocus_iff] at hg₁ hg₂; push Not at hg₁ hg₂
  rcases hg₁ with ⟨p₁, hp₁I, hp₁ne⟩; rcases hg₂ with ⟨p₂, hp₂I, hp₂ne⟩
  have hvan : (genericMat K n).det * clearDenomPoly c p₁ * clearDenomPoly c p₂ ∈
      MvPolynomial.vanishingIdeal K (Set.univ.pi fun _ : Fin n × Fin n ↦ (Set.univ : Set K)) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]; intro f _
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ f (i, j)
    rw [show f = fun ij : Fin n × Fin n ↦ A ij.1 ij.2 from funext fun ⟨_, _⟩ ↦ rfl,
      map_mul, map_mul]
    by_cases hdet : A.det = 0
    · rw [eval_genericDet A, hdet, zero_mul, zero_mul]
    · rcases hsub ⟨mkGL hdet, rfl⟩ with hmem₁ | hmem₂
      · rw [clearDenom_eval_conjAction (c := c) p₁ A hdet,
          (MvPolynomial.mem_zeroLocus_iff.mp hmem₁) p₁ hp₁I, mul_zero, mul_zero, zero_mul]
      · rw [clearDenom_eval_conjAction (c := c) p₂ A hdet,
          (MvPolynomial.mem_zeroLocus_iff.mp hmem₂) p₂ hp₂I, mul_zero, mul_zero]
  rw [MvPolynomial.vanishingIdeal_pi_eq_bot (fun _ ↦ Set.infinite_univ), Ideal.mem_bot] at hvan
  have hDne : (genericMat K n).det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (MvPolynomial.aeval (R := K)
      (fun ij : Fin n × Fin n ↦ (1 : Matrix (Fin n) (Fin n) K) ij.1 ij.2)) h0
    rw [eval_genericDet (1 : Matrix (Fin n) (Fin n) K), Matrix.det_one, map_zero] at h1
    exact one_ne_zero h1
  have hQne (g : Matrix.GeneralLinearGroup (Fin n) K)
      (q : MvPolynomial (Fin n × Fin n × Fin n) K)
      (hq : MvPolynomial.aeval (conjAction g c) q ≠ 0) : clearDenomPoly c q ≠ 0 := fun h0 ↦ by
    have hdet : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit |>.ne_zero
    have hev := clearDenom_eval_conjAction (c := c) q g.val hdet
    rw [show mkGL hdet = g from Units.ext rfl, h0, map_zero] at hev
    exact mul_ne_zero (pow_ne_zero _ hdet) hq hev.symm
  exact mul_ne_zero (mul_ne_zero hDne (hQne g₁ p₁ hp₁ne)) (hQne g₂ p₂ hp₂ne) hvan

/-- Over an infinite field `K`, the Zariski closure of every `GL_n(K)`-orbit is irreducible. -/
theorem isIrreducible_zariskiClosure_orbit [Infinite K] (c : AlgStruct K n) :
    @IsIrreducible _ (zariskiTopology K n) (MvPolynomial.zariskiClosure K (orbit c)) := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  rw [← closure_zariskiTopology_eq]; exact (isIrreducible_orbit c).closure

/-- A finite irredundant cover of `V` by orbit closures over an infinite field consists precisely
of the irreducible components of `V`. -/
theorem irreducibleComponentsIn_eq_range_zariskiClosure_orbit [Infinite K]
    {ι : Type*} [Finite ι] {V : Set (AlgStruct K n)} (c : ι → AlgStruct K n)
    (hcov : ⋃ i, MvPolynomial.zariskiClosure K (orbit (c i)) = V)
    (hndeg : ∀ i j, i ≠ j → ¬ DegeneratesTo (c i) (c j)) :
    irreducibleComponentsIn V =
      Set.range (fun i ↦ MvPolynomial.zariskiClosure K (orbit (c i))) := by
  symm; refine eq_irreducibleComponentsIn_of_finite_cover (Set.finite_range _)
    (by rintro _ ⟨i, rfl⟩; exact (MvPolynomial.zariskiClosure K).isClosed_closure _)
    (by rintro _ ⟨i, rfl⟩; exact isIrreducible_zariskiClosure_orbit (c i))
    (by rw [Set.sUnion_range, hcov]) ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hsub
  by_cases hij : i = j
  · exact hij ▸ rfl
  · exact False.elim (hndeg j i (Ne.symm hij)
      (degeneratesTo_iff_zariskiClosure_orbit_subset.mpr hsub))

/-- Over an infinite field `K`, every irreducible component of a `GL_n(K)`-invariant Zariski-closed
subset `V` is itself `GL_n(K)`-invariant. -/
theorem isInvariant_of_mem_irreducibleComponentsIn [Infinite K] {V W : Set (AlgStruct K n)}
    (hV : IsZariskiClosed V)
    (hinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∀ c ∈ V, conjAction g c ∈ V)
    (hW : W ∈ irreducibleComponentsIn V) (g : Matrix.GeneralLinearGroup (Fin n) K) :
    conjAction g '' W = W := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  have hWmax := mem_irreducibleComponentsIn_iff.mp hW
  have hfin := finite_irreducibleComponentsIn V
  have hnot_sub : ¬ W ⊆ ⋃₀ (irreducibleComponentsIn V \ {W}) := fun hsub ↦ by
    rcases isIrreducible_subset_of_finite_closed_sUnion hWmax.1.2 hfin.sdiff
        (fun U hU ↦ isZariskiClosed_of_mem_irreducibleComponentsIn hV hU.1) hsub with
      ⟨U, hU, hWU⟩
    exact hU.2 (subset_antisymm (hWmax.2 (mem_irreducibleComponentsIn_iff.mp hU.1).1 hWU) hWU)
  rcases Set.not_subset.mp hnot_sub with ⟨x, hxW, hxnot⟩
  have hx_uniq : ∀ U ∈ irreducibleComponentsIn V, x ∈ U → U = W := fun U hU hxU ↦ by
    by_contra hne; exact hxnot (Set.mem_sUnion.mpr ⟨U, ⟨hU, hne⟩, hxU⟩)
  rcases isIrreducible_subset_of_finite_closed_sUnion (isIrreducible_orbit x) hfin
      (fun U hU ↦ isZariskiClosed_of_mem_irreducibleComponentsIn hV hU)
      ((sUnion_irreducibleComponentsIn_eq V).symm ▸ fun _ ⟨h, hh⟩ ↦
        hh ▸ hinv h x (hWmax.1.1 hxW)) with ⟨U, hU, horbU⟩
  have horbW : orbit x ⊆ W := (hx_uniq U hU (horbU (self_mem_orbit x))) ▸ horbU
  have hgW_mem : conjAction g '' W ∈ irreducibleComponentsIn V := by
    rw [mem_irreducibleComponentsIn_iff]
    refine ⟨⟨by rintro _ ⟨y, hy, rfl⟩; exact hinv g y (hWmax.1.1 hy),
      hWmax.1.2.image _ (continuous_conjAction g).continuousOn⟩, fun T ⟨hTV, hTirr⟩ hgWT ↦ ?_⟩
    have hpreW : conjAction g⁻¹ '' T ⊆ W := hWmax.2
      ⟨by rintro _ ⟨y, hy, rfl⟩; exact hinv g⁻¹ y (hTV hy),
        hTirr.image _ (continuous_conjAction g⁻¹).continuousOn⟩
      fun y hy ↦ ⟨conjAction g y, hgWT ⟨y, hy, rfl⟩, conjAction_inv_conjAction g y⟩
    exact fun y hyT ↦ ⟨conjAction g⁻¹ y, hpreW ⟨y, hyT, rfl⟩, conjAction_conjAction_inv g y⟩
  exact hx_uniq _ hgW_mem ⟨conjAction g⁻¹ x, horbW ⟨g⁻¹, rfl⟩, conjAction_conjAction_inv g x⟩

/-- Over an infinite field `K`, if `c` is rigid in a `GL_n(K)`-invariant Zariski-closed set `V`,
then the Zariski closure of `orbit c` is an irreducible component of `V`. -/
theorem IsRigidIn.zariskiClosure_orbit_mem_irreducibleComponentsIn [Infinite K]
    {V : Set (AlgStruct K n)} (hV : IsZariskiClosed V)
    (hinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∀ x ∈ V, conjAction g x ∈ V)
    {c : AlgStruct K n} (hrig : IsRigidIn V c) :
    MvPolynomial.zariskiClosure K (orbit c) ∈ irreducibleComponentsIn V := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  rcases hrig with ⟨hcV, U, hU, hVU⟩; rw [mem_irreducibleComponentsIn_iff]
  refine ⟨⟨hV.closure_le_iff.mpr fun _ ⟨g, hg⟩ ↦ hg ▸ hinv g c hcV,
    isIrreducible_zariskiClosure_orbit c⟩, fun W ⟨hWV, hWirr⟩ hZsub ↦ ?_⟩
  have hU' : IsOpen U := hU
  have hWcov : W ⊆ MvPolynomial.zariskiClosure K (orbit c) ∪ Uᶜ := fun x hxW ↦
    (Classical.em (x ∈ U)).imp
      (fun hxU ↦ (MvPolynomial.zariskiClosure K).le_closure _ (hVU ▸ ⟨hWV hxW, hxU⟩)) id
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp hWirr.2 _ _
      (isClosed_zariskiTopology_iff.mpr ((MvPolynomial.zariskiClosure K).isClosed_closure _))
      hU'.isClosed_compl hWcov with h1 | h2
  · exact h1
  · exact False.elim (h2 (hZsub ((MvPolynomial.zariskiClosure K).le_closure _ (self_mem_orbit c)))
      (hVU.symm ▸ self_mem_orbit c).2)

/-- Over an infinite field `K`, for a `GL_n(K)`-invariant Zariski-closed set `V` and `c ∈ V` with
Zariski locally closed orbit, `c` is rigid in `V` if and only if the Zariski closure of `orbit c`
is an irreducible component of `V`. -/
theorem isRigidIn_iff_zariskiClosure_orbit_mem_irreducibleComponentsIn_of_isLocallyClosed
    [Infinite K] {V : Set (AlgStruct K n)} (hV : IsZariskiClosed V)
    (hinv : ∀ g : Matrix.GeneralLinearGroup (Fin n) K, ∀ x ∈ V, conjAction g x ∈ V)
    {c : AlgStruct K n} (hcV : c ∈ V)
    (hlc : @IsLocallyClosed _ (zariskiTopology K n) (orbit c)) :
    IsRigidIn V c ↔ MvPolynomial.zariskiClosure K (orbit c) ∈ irreducibleComponentsIn V := by
  let _ : TopologicalSpace (AlgStruct K n) := zariskiTopology K n
  refine ⟨fun h ↦ h.zariskiClosure_orbit_mem_irreducibleComponentsIn hV hinv, fun hcomp ↦ ?_⟩
  rcases hlc with ⟨U₀, C₀, hU₀, hC₀, hUC⟩
  have hcl_sub : MvPolynomial.zariskiClosure K (orbit c) ⊆ C₀ := by
    rw [← closure_zariskiTopology_eq]; exact closure_minimal (hUC ▸ Set.inter_subset_right) hC₀
  have horb_eq : MvPolynomial.zariskiClosure K (orbit c) ∩ U₀ = orbit c :=
    subset_antisymm (fun _ ⟨hxcl, hxU₀⟩ ↦ hUC ▸ ⟨hxU₀, hcl_sub hxcl⟩)
      fun _ hxo ↦ ⟨(MvPolynomial.zariskiClosure K).le_closure _ hxo, (hUC.symm ▸ hxo).1⟩
  let ℱ : Set (Set (AlgStruct K n)) :=
    irreducibleComponentsIn V \ {MvPolynomial.zariskiClosure K (orbit c)}
  have hFcl : IsClosed (⋃₀ ℱ) := by
    rw [Set.sUnion_eq_biUnion]
    exact (finite_irreducibleComponentsIn V).sdiff.isClosed_biUnion fun W hW ↦
      isClosed_zariskiTopology_iff.mpr (isZariskiClosed_of_mem_irreducibleComponentsIn hV hW.1)
  refine ⟨hcV, U₀ ∩ (⋃₀ ℱ)ᶜ, hU₀.inter hFcl.isOpen_compl, ?_⟩
  ext x; constructor
  · rintro ⟨hxV, hxU₀, hxnotF⟩
    rcases Set.mem_sUnion.mp ((sUnion_irreducibleComponentsIn_eq V).symm ▸ hxV) with ⟨W, hW, hxW⟩
    have hWeq : W = MvPolynomial.zariskiClosure K (orbit c) := by
      by_contra hne; exact hxnotF (Set.mem_sUnion.mpr ⟨W, ⟨hW, hne⟩, hxW⟩)
    exact horb_eq ▸ ⟨hWeq ▸ hxW, hxU₀⟩
  · intro hxo
    refine ⟨by rcases hxo with ⟨g, rfl⟩; exact hinv g c hcV, (horb_eq.symm ▸ hxo).2, fun hxF ↦ ?_⟩
    rcases Set.mem_sUnion.mp hxF with ⟨W, ⟨hW, hWne⟩, hxW⟩
    have hcl_sub_W : MvPolynomial.zariskiClosure K (orbit c) ⊆ W :=
      (isZariskiClosed_of_mem_irreducibleComponentsIn hV hW).closure_le_iff.mpr fun y hyo ↦ by
        rcases (Isomorphic.symm hxo).trans hyo with ⟨g, rfl⟩
        rw [← isInvariant_of_mem_irreducibleComponentsIn hV hinv hW g]; exact ⟨x, hxW, rfl⟩
    exact hWne (subset_antisymm ((mem_irreducibleComponentsIn_iff.mp hcomp).2
      (mem_irreducibleComponentsIn_iff.mp hW).1 hcl_sub_W) hcl_sub_W)
end RigidityAndComponents

/-! ### 3. Parametrized-Basis Limit Criterion -/

section PolynomialCriterion
variable {K : Type*} [Field K] {n : ℕ}

/-- Algebraic parametrized-family criterion over any infinite field `K`: if a polynomial curve
`t ↦ (p_{i,j}^k(t))` lies in `orbit c₁` for every `t ≠ 0` and evaluates to `c₂` at `t = 0`, then
`c₁` degenerates to `c₂`. -/
theorem degeneratesTo_of_polynomial_family [Infinite K] {c₁ c₂ : AlgStruct K n}
    (g : {t : K // t ≠ 0} → Matrix.GeneralLinearGroup (Fin n) K)
    (P : (Fin n × Fin n × Fin n) → Polynomial K)
    (hcurve : ∀ (t : K) (ht : t ≠ 0) (p : Fin n × Fin n × Fin n),
      conjAction (g ⟨t, ht⟩) c₁ p = (P p).eval t)
    (hzero : ∀ p : Fin n × Fin n × Fin n, (P p).eval 0 = c₂ p) : DegeneratesTo c₁ c₂ := by
  rw [degeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff]; intro f hf
  let Q : Polynomial K := MvPolynomial.aeval P f
  have hQ (t : K) : Q.eval t = MvPolynomial.aeval (fun p ↦ (P p).eval t) f := by
    have hcomp := congrArg (· f) (MvPolynomial.comp_aeval (R := K) P (Polynomial.aeval t))
    simpa [Q, Polynomial.coe_aeval_eq_eval] using hcomp
  have hQ0 : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q
      ((Set.finite_singleton (0 : K)).infinite_compl.mono fun t ht ↦ ?_)
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ,
      show (fun p ↦ (P p).eval t) = conjAction (g ⟨t, ht⟩) c₁ from
        funext fun p ↦ (hcurve t ht p).symm]
    exact hf _ ⟨g ⟨t, ht⟩, rfl⟩
  have h0 := hQ 0
  rw [hQ0, Polynomial.eval_zero, show (fun p ↦ (P p).eval 0) = c₂ from funext hzero] at h0
  exact h0.symm
end PolynomialCriterion

section ParametrizedBasis
variable {n : ℕ}

/-- The structure constant tensor of `c₁ : AlgStruct ℂ n` in the parametrized basis
`E_i^t = ∑ j, a t i j • e_j` (rows `a t i` of `a t`). Equals `conjAction (g t)⁻¹ c₁` when
`(a t).det ≠ 0`, where `g t ∈ GL_n(ℂ)` has matrix `(a t)ᵀ`. -/
noncomputable def paramBasisStruct (c₁ : AlgStruct ℂ n) (a : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℂ) : AlgStruct ℂ n :=
  fun p ↦ ((a t)ᵀ⁻¹.mulVec (c₁.toBilinMap (a t p.1) (a t p.2.1))) p.2.2

theorem paramBasisStruct_def (c₁ : AlgStruct ℂ n) (a : ℂ → Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    paramBasisStruct c₁ a t =
      fun p ↦ ((a t)ᵀ⁻¹.mulVec (c₁.toBilinMap (a t p.1) (a t p.2.1))) p.2.2 := rfl

@[simp, grind =] theorem paramBasisStruct_apply (c₁ : AlgStruct ℂ n)
    (a : ℂ → Matrix (Fin n) (Fin n) ℂ) (t : ℂ) (i j k : Fin n) :
    paramBasisStruct c₁ a t (i, j, k) = ((a t)ᵀ⁻¹.mulVec (c₁.toBilinMap (a t i) (a t j))) k := rfl

private lemma transpose_mulVec_eq_sum (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    Mᵀ.mulVec v = ∑ k, v k • M k := by
  ext m; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma transpose_mulVec_single (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    Mᵀ.mulVec (Pi.single i 1) = M i := by
  ext m; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- When `(a t).det ≠ 0`, `paramBasisStruct c₁ a t = conjAction g⁻¹ c₁` for `g ∈ GL_n(ℂ)` with
matrix `(a t)ᵀ`. -/
theorem paramBasisStruct_eq_conjAction {c₁ : AlgStruct ℂ n} {a : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {t : ℂ} (hdet : (a t).det ≠ 0) :
    let hunit : IsUnit (a t)ᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
    let g : Matrix.GeneralLinearGroup (Fin n) ℂ :=
      ⟨(a t)ᵀ, (a t)ᵀ⁻¹, Matrix.mul_nonsing_inv _ hunit, Matrix.nonsing_inv_mul _ hunit⟩
    paramBasisStruct c₁ a t = conjAction g⁻¹ c₁ := by
  intro hunit g; ext ⟨i, j, k⟩
  rw [← AlgStruct.toBilinMap_single_single (conjAction g⁻¹ c₁) i j k, conjAction_toBilinMap,
    show (g⁻¹⁻¹).val = (a t)ᵀ by simp [g], show (g⁻¹).val = (a t)ᵀ⁻¹ from rfl,
    transpose_mulVec_single, transpose_mulVec_single]; rfl

/-- Whenever `(a t).det ≠ 0`, `paramBasisStruct c₁ a t` lies in `orbit c₁`. -/
theorem paramBasisStruct_mem_orbit {c₁ : AlgStruct ℂ n} {a : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {t : ℂ} (hdet : (a t).det ≠ 0) : paramBasisStruct c₁ a t ∈ orbit c₁ :=
  have hunit : IsUnit (a t)ᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
  ⟨(⟨(a t)ᵀ, (a t)ᵀ⁻¹, Matrix.mul_nonsing_inv _ hunit, Matrix.nonsing_inv_mul _ hunit⟩ :
    Matrix.GeneralLinearGroup (Fin n) ℂ)⁻¹, (paramBasisStruct_eq_conjAction (c₁ := c₁) hdet).symm⟩

/-- Characterization of `paramBasisStruct c₁ a t` via `E_i^t * E_j^t = ∑ k, d (i,j,k) • E_k^t`
whenever `(a t).det ≠ 0`. -/
theorem paramBasisStruct_eq_iff {c₁ d : AlgStruct ℂ n} {a : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {t : ℂ} (hdet : (a t).det ≠ 0) :
    paramBasisStruct c₁ a t = d ↔
      ∀ i j : Fin n, c₁.toBilinMap (a t i) (a t j) = ∑ k, d (i, j, k) • a t k := by
  have hunit : IsUnit (a t)ᵀ.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose])
  refine ⟨by rintro rfl i j; rw [← transpose_mulVec_eq_sum]; exact
      (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] :
        (a t)ᵀ.mulVec ((a t)ᵀ⁻¹.mulVec (c₁.toBilinMap (a t i) (a t j))) = _).symm,
    fun hmul ↦ funext fun ⟨i, j, k⟩ ↦ by
      rw [paramBasisStruct_apply, hmul i j, ← transpose_mulVec_eq_sum, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]⟩

/-- Whenever `(a t).det ≠ 0`, `paramBasisStruct c₁ a t` gives the structure constants of `c₁` in
the basis `E_i^t = a t i`. -/
theorem toBilinMap_paramBasis {c₁ : AlgStruct ℂ n} {a : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {t : ℂ} (hdet : (a t).det ≠ 0) (i j : Fin n) :
    c₁.toBilinMap (a t i) (a t j) = ∑ k, paramBasisStruct c₁ a t (i, j, k) • a t k :=
  (paramBasisStruct_eq_iff hdet).mp rfl i j

/-- A matrix family `a : ℂ → Matrix (Fin n) (Fin n) ℂ` is a parametrized basis for `c₁ → c₂` if
`(a t).det ≠ 0` for `t ≠ 0` and `paramBasisStruct c₁ a t → c₂` as `t → 0` (`t ≠ 0`). -/
def IsParametrizedBasis (c₁ c₂ : AlgStruct ℂ n) (a : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ t : ℂ, t ≠ 0 → (a t).det ≠ 0) ∧
    Filter.Tendsto (paramBasisStruct c₁ a) (nhdsWithin 0 {0}ᶜ) (nhds c₂)

theorem isParametrizedBasis_def {c₁ c₂ : AlgStruct ℂ n} {a : ℂ → Matrix (Fin n) (Fin n) ℂ} :
    IsParametrizedBasis c₁ c₂ a ↔
      (∀ t : ℂ, t ≠ 0 → (a t).det ≠ 0) ∧
        Filter.Tendsto (paramBasisStruct c₁ a) (nhdsWithin 0 {0}ᶜ) (nhds c₂) := Iff.rfl

/-- Coordinatewise characterization of `IsParametrizedBasis`. -/
theorem isParametrizedBasis_iff {c₁ c₂ : AlgStruct ℂ n} {a : ℂ → Matrix (Fin n) (Fin n) ℂ} :
    IsParametrizedBasis c₁ c₂ a ↔
      (∀ t : ℂ, t ≠ 0 → (a t).det ≠ 0) ∧
        ∀ i j k : Fin n,
          Filter.Tendsto (fun t ↦ paramBasisStruct c₁ a t (i, j, k))
            (nhdsWithin 0 {0}ᶜ) (nhds (c₂ (i, j, k))) := by
  rw [isParametrizedBasis_def, tendsto_pi_nhds]
  exact and_congr_right fun _ ↦ ⟨fun h i j k ↦ h (i, j, k), fun h ⟨i, j, k⟩ ↦ h i j k⟩

/-- Parametrized-basis degeneration criterion over `ℂ`: `IsParametrizedBasis c₁ c₂ a` implies
`DegeneratesTo c₁ c₂`. -/
theorem IsParametrizedBasis.degeneratesTo {c₁ c₂ : AlgStruct ℂ n}
    {a : ℂ → Matrix (Fin n) (Fin n) ℂ} (h : IsParametrizedBasis c₁ c₂ a) :
    DegeneratesTo c₁ c₂ := by
  rw [degeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff]; intro p hp
  have hcont : Continuous (fun c : AlgStruct ℂ n ↦ MvPolynomial.aeval c p) := by
    simpa only [MvPolynomial.aeval_eq_eval] using MvPolynomial.continuous_eval (p := p)
  exact tendsto_nhds_unique ((hcont.tendsto c₂).comp h.2) (tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hp _ (paramBasisStruct_mem_orbit (h.1 t ht))).symm)

/-- Direct certificate for `IsParametrizedBasis` from explicit basis multiplication relations
`E_i^t * E_j^t = ∑ k, cₜ t (i, j, k) • E_k^t` and coordinatewise limits `cₜ t → c₂`. -/
theorem isParametrizedBasis_of_basisMul_tendsto {c₁ c₂ : AlgStruct ℂ n}
    {a : ℂ → Matrix (Fin n) (Fin n) ℂ} (hdet : ∀ t : ℂ, t ≠ 0 → (a t).det ≠ 0)
    (cₜ : ℂ → AlgStruct ℂ n)
    (hmul : ∀ t : ℂ, t ≠ 0 → ∀ i j : Fin n,
      c₁.toBilinMap (a t i) (a t j) = ∑ k, cₜ t (i, j, k) • a t k)
    (htend : ∀ i j k : Fin n,
      Filter.Tendsto (fun t ↦ cₜ t (i, j, k)) (nhdsWithin 0 {0}ᶜ) (nhds (c₂ (i, j, k)))) :
    IsParametrizedBasis c₁ c₂ a :=
  isParametrizedBasis_iff.mpr ⟨hdet, fun i j k ↦ (htend i j k).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact congrFun ((paramBasisStruct_eq_iff (hdet t ht)).mpr (hmul t ht)).symm (i, j, k)⟩

/-- Direct degeneration certificate over `ℂ` from a nonsingular parametrized basis and its
coordinatewise multiplication-table limits. -/
theorem degeneratesTo_of_basisMul_tendsto {c₁ c₂ : AlgStruct ℂ n}
    {a : ℂ → Matrix (Fin n) (Fin n) ℂ} (hdet : ∀ t : ℂ, t ≠ 0 → (a t).det ≠ 0)
    (cₜ : ℂ → AlgStruct ℂ n)
    (hmul : ∀ t : ℂ, t ≠ 0 → ∀ i j : Fin n,
      c₁.toBilinMap (a t i) (a t j) = ∑ k, cₜ t (i, j, k) • a t k)
    (htend : ∀ i j k : Fin n,
      Filter.Tendsto (fun t ↦ cₜ t (i, j, k)) (nhdsWithin 0 {0}ᶜ) (nhds (c₂ (i, j, k)))) :
    DegeneratesTo c₁ c₂ :=
  (isParametrizedBasis_of_basisMul_tendsto hdet cₜ hmul htend).degeneratesTo
end ParametrizedBasis

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Over any infinite field `K`, `heisenbergStruct K` properly degenerates to `0`. -/
theorem heisenbergStruct_properlyDegeneratesTo_zero (K : Type*) [Field K] [Infinite K] :
    ProperlyDegeneratesTo (heisenbergStruct K) (0 : AlgStruct K 3) :=
  ⟨degeneratesTo_zero (heisenbergStruct K), (heisenbergStruct_not_mem_nilpotent_one K).2⟩

/-- Over any field `K`, the zero algebra does not degenerate to the Heisenberg algebra. -/
theorem not_degeneratesTo_zero_heisenbergStruct (K : Type*) [Field K] :
    ¬ DegeneratesTo (0 : AlgStruct K 3) (heisenbergStruct K) := fun hdeg ↦
  (heisenbergStruct_not_mem_nilpotent_one K).2
    ((zero_degeneratesTo_iff.mp hdeg).symm ▸ Isomorphic.refl (0 : AlgStruct K 3))

/-- Over an infinite field `K`, in `AlgStruct K 1`, `e₀ * e₀ = e₀` is rigid in `Set.univ` while
`0` is not rigid in `Set.univ`. -/
theorem isRigidIn_witness_one (K : Type*) [Field K] [Infinite K] :
    IsRigidIn (Set.univ : Set (AlgStruct K 1)) (fun _ ↦ (1 : K)) ∧
      ¬ IsRigidIn (Set.univ : Set (AlgStruct K 1)) (0 : AlgStruct K 1) := by
  let e : AlgStruct K 1 := fun _ ↦ 1
  have horb : orbit e = {c : AlgStruct K 1 | c ≠ 0} := by
    ext c; simp only [mem_orbit_iff, Set.mem_ofPred_eq]; constructor
    · rintro ⟨g, rfl⟩ h0
      have hg00 : g.val 0 0 ≠ 0 := by
        simpa [Matrix.det_fin_one] using (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit |>.ne_zero
      have hc := congrFun h0 (0, 0, 0); rw [conjAction_apply] at hc
      exact hg00 (by simpa [e] using hc)
    · intro hne
      have hc0 : c (0, 0, 0) ≠ 0 := fun h0 ↦
        hne (funext fun ⟨i, j, k⟩ ↦ by fin_cases i; fin_cases j; fin_cases k; exact h0)
      let g : Matrix.GeneralLinearGroup (Fin 1) K :=
        ⟨(c (0, 0, 0))⁻¹ • (1 : Matrix (Fin 1) (Fin 1) K),
          c (0, 0, 0) • (1 : Matrix (Fin 1) (Fin 1) K), by simp [hc0], by simp [hc0]⟩
      refine ⟨g, funext fun ⟨i, j, k⟩ ↦ ?_⟩
      fin_cases i; fin_cases j; fin_cases k; rw [conjAction_apply]
      have hgv : g.val 0 0 = (c (0, 0, 0))⁻¹ := by simp [g]
      simp [hgv, e]
  have hne_iso : ¬ Isomorphic e (0 : AlgStruct K 1) := fun h ↦ by
    have hmem : (0 : AlgStruct K 1) ∈ orbit e := h; rw [horb] at hmem; exact hmem rfl
  refine ⟨⟨Set.mem_univ _, {c : AlgStruct K 1 | c ≠ 0}, ?_, by rw [Set.univ_inter, horb]⟩,
    not_isRigidIn_of_properlyDegeneratesTo (fun _ _ _ ↦ Set.mem_univ _) (Set.mem_univ e)
      ⟨degeneratesTo_zero e, hne_iso⟩⟩
  let _ : TopologicalSpace (AlgStruct K 1) := zariskiTopology K 1
  change IsOpen ({(0 : AlgStruct K 1)} : Set (AlgStruct K 1))ᶜ
  rw [isOpen_compl_iff, isClosed_zariskiTopology_iff]; exact (zariskiClosed_witness_one (K := K)).1

/-- Concrete parametrized-basis witness: `a t = t • 1` realizes `heisenbergStruct ℂ → 0`, whereas
no parametrized basis realizes `0 → heisenbergStruct ℂ`. -/
theorem isParametrizedBasis_heisenberg_zero :
    IsParametrizedBasis (heisenbergStruct ℂ) (0 : AlgStruct ℂ 3)
        (fun t ↦ t • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
      ∀ a : ℂ → Matrix (Fin 3) (Fin 3) ℂ,
        ¬ IsParametrizedBasis (0 : AlgStruct ℂ 3) (heisenbergStruct ℂ) a := by
  refine ⟨?_, fun a ha ↦ not_degeneratesTo_zero_heisenbergStruct ℂ ha.degeneratesTo⟩
  refine isParametrizedBasis_of_basisMul_tendsto (fun t ht ↦ by simp [pow_ne_zero 3 ht])
    (fun t ↦ t • heisenbergStruct ℂ) (fun t _ i j ↦ ?_) (fun i j k ↦ ?_)
  · ext m
    simp only [AlgStruct.toBilinMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', ite_mul, zero_mul]
    ring
  · simpa [Pi.smul_apply, smul_eq_mul] using
      (tendsto_nhdsWithin_of_tendsto_nhds (Filter.tendsto_id (x := nhds (0 : ℂ)))).mul_const
        (heisenbergStruct ℂ (i, j, k))
end Witnesses
end AlgebraVariety
