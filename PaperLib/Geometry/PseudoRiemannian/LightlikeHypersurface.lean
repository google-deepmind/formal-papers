module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Lightlike Hyperplanes, Screen Subspaces, Transversal Bundles, and Lightlike Hypersurfaces

This module develops the linear-algebraic and smooth-manifold foundations of Duggal--Bejancu
lightlike hypersurface geometry in semi-Riemannian manifolds:

* **Pointwise lightlike hyperplanes (`LinearMap.BilinForm.IsLightlikeHyperplane`)**: codimension-one
  subspaces `H` of a finite-dimensional real vector space `(V, g)` satisfying `g.orthogonal H ≤ H`,
  with one-dimensional null normal radical `g.orthogonal H`, double-orthogonal recovery
  `g.orthogonal (g.orthogonal H) = H`, self-orthogonality on `g.orthogonal H`, and degeneracy of the
  restricted form `g.restrict H`.
* **Screen subspaces (`LinearMap.BilinForm.IsScreenSubspace`)**: complementary subspaces `S ≤ H`
  splitting `H = S ⊕ g.orthogonal H`, existence of screen subspaces for every lightlike hyperplane,
  nondegeneracy of `g.restrict S`, orthogonal splitting `V = S ⊕ g.orthogonal S` with
  two-dimensional `g.orthogonal S`, and the Duggal--Bejancu existence and uniqueness theorem for the
  normalized lightlike transversal vector `N` (`g ξ N = 1`, `g N N = 0`, `N ⊥ S`).
* **Lightlike transversal subspace, ambient decomposition, and inertia-index shifts**: the
  one-dimensional transversal line `lightlikeTransversalSubspace` (`V = H ⊕ tr(H)` and
  `g.orthogonal S = g.orthogonal H ⊕ tr(H)`), the canonical ambient screen projection
  `ambientScreenProj`, unique decomposition `v = w + (g v N) • ξ + (g v ξ) • N` with quadratic
  identity `g v v = g w w + 2 (g v N) (g v ξ)`, and the Sylvester inertia-index shift formulas
  `sigPos g = sigPos (g|_S) + 1` and `sigNeg g = sigNeg (g|_S) + 1`.
* **Smooth lightlike hypersurfaces (`PseudoRiemannian.LightlikeHypersurface`)**: smooth
  codimension-one immersions into a smooth semi-Riemannian manifold `(M', g')` equipped with a
  smooth screen distribution `S(TM)`, smooth induced degenerate metric tensor `inducedMetric`,
  pointwise lightlike-hyperplane and screen-subspace structures, transversal line and transversal
  vector accessors, ambient signature shift formulas, and the canonical linear null-hyperplane
  constructor `LightlikeHypersurface.ofHyperplane`.

## Main declarations

* `LinearMap.BilinForm.IsLightlikeHyperplane`,
  `LinearMap.BilinForm.IsLightlikeHyperplane.finrank_orthogonal_eq_one`,
  `LinearMap.BilinForm.IsLightlikeHyperplane.orthogonal_orthogonal_eq`,
  `LinearMap.BilinForm.IsLightlikeHyperplane.exists_ne_zero_mem_orthogonal`,
  `LinearMap.BilinForm.IsLightlikeHyperplane.apply_self_eq_zero_of_mem_orthogonal`,
  `LinearMap.BilinForm.IsLightlikeHyperplane.not_nondegenerate_restrict`,
  `LinearMap.BilinForm.IsLightlikeHyperplane.exists_isScreenSubspace`
* `LinearMap.BilinForm.IsScreenSubspace`,
  `LinearMap.BilinForm.IsScreenSubspace.apply_eq_zero_of_mem_screen_of_mem_orthogonal`,
  `LinearMap.BilinForm.IsScreenSubspace.nondegenerate_restrict_screen`,
  `LinearMap.BilinForm.IsScreenSubspace.isCompl_screen_orthogonal`,
  `LinearMap.BilinForm.IsScreenSubspace.finrank_orthogonal_screen`
* `LinearMap.BilinForm.IsScreenSubspace.existsUnique_lightlikeTransversalVec`,
  `LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec`,
  `LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec_spec`,
  `LinearMap.BilinForm.IsScreenSubspace.eq_lightlikeTransversalVec_of_spec`,
  `LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec_ne_zero`,
  `LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalVec_smul`
* `LinearMap.BilinForm.lightlikeTransversalSubspace`,
  `LinearMap.BilinForm.IsScreenSubspace.lightlikeTransversalSubspace_eq_span`,
  `LinearMap.BilinForm.IsScreenSubspace.finrank_lightlikeTransversalSubspace`,
  `LinearMap.BilinForm.IsScreenSubspace.disjoint_normal_transversal`,
  `LinearMap.BilinForm.IsScreenSubspace.sup_normal_transversal_eq_orthogonal_screen`,
  `LinearMap.BilinForm.IsScreenSubspace.isCompl_hyperplane_transversal`
* `LinearMap.BilinForm.IsScreenSubspace.ambientScreenProj`,
  `LinearMap.BilinForm.IsScreenSubspace.ambientScreenProj_mem_screen`,
  `LinearMap.BilinForm.IsScreenSubspace.eq_ambientScreenProj_add`,
  `LinearMap.BilinForm.IsScreenSubspace.eq_ambientScreenProj_and_coeff_of_eq`,
  `LinearMap.BilinForm.IsScreenSubspace.apply_self_eq_ambientScreenProj`,
  `LinearMap.BilinForm.IsScreenSubspace.sigPos_toQuadraticMap`,
  `LinearMap.BilinForm.IsScreenSubspace.sigNeg_toQuadraticMap`
* `PseudoRiemannian.LightlikeHypersurface`,
  `PseudoRiemannian.LightlikeHypersurface.inducedMetric`,
  `PseudoRiemannian.LightlikeHypersurface.tangentSubspace`,
  `PseudoRiemannian.LightlikeHypersurface.normalSubspace`,
  `PseudoRiemannian.LightlikeHypersurface.radicalSubspace`,
  `PseudoRiemannian.LightlikeHypersurface.ambientScreenSubspace`,
  `PseudoRiemannian.LightlikeHypersurface.transversalSubspace`,
  `PseudoRiemannian.LightlikeHypersurface.transversalVec`,
  `PseudoRiemannian.LightlikeHypersurface.signature_fst_eq`,
  `PseudoRiemannian.LightlikeHypersurface.signature_snd_eq`,
  `PseudoRiemannian.LightlikeHypersurface.pos_signature_fst_and_snd`,
  `PseudoRiemannian.LightlikeHypersurface.ofHyperplane`

## References

* Samuel Ssekajja, *On the structure vector field in lightlike hypersurfaces*, arXiv:2404.00037
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle FiberBundle Filter Function Module Set Topology
open scoped ContDiff Manifold

/-! ### 1. Pointwise Lightlike Hyperplanes and Screen Subspaces -/

namespace LinearMap.BilinForm

section LightlikeHyperplane

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **Duggal--Bejancu lightlike transversal subspace** $\mathrm{tr}(H)$ associated to a
subspace `H` and screen candidate `S` under `g`, spanned by all null vectors `N` orthogonal to `S`
pairing to `1` against some nonzero vector `ξ ∈ g.orthogonal H`. -/
def lightlikeTransversalSubspace (g : LinearMap.BilinForm ℝ V) (H S : Submodule ℝ V) :
    Submodule ℝ V :=
  Submodule.span ℝ {N : V | ∃ ξ ∈ g.orthogonal H, ξ ≠ 0 ∧
    g ξ N = 1 ∧ g N N = 0 ∧ ∀ z ∈ S, g N z = 0}

/-- Defining formula for `lightlikeTransversalSubspace`. -/
theorem lightlikeTransversalSubspace_def (g : LinearMap.BilinForm ℝ V) (H S : Submodule ℝ V) :
    g.lightlikeTransversalSubspace H S =
      Submodule.span ℝ {N : V | ∃ ξ ∈ g.orthogonal H, ξ ≠ 0 ∧
        g ξ N = 1 ∧ g N N = 0 ∧ ∀ z ∈ S, g N z = 0} := by
  rfl

/-- A submodule `H` of a finite-dimensional real vector space `V` is a **lightlike hyperplane**
with respect to a bilinear form `g` if `g` is symmetric and nondegenerate, `H` has codimension one
(`finrank ℝ H + 1 = finrank ℝ V`), and `g.orthogonal H` is contained in `H`. -/
def IsLightlikeHyperplane (g : LinearMap.BilinForm ℝ V) (H : Submodule ℝ V) : Prop :=
  g.IsSymm ∧ g.Nondegenerate ∧ Module.finrank ℝ H + 1 = Module.finrank ℝ V ∧ g.orthogonal H ≤ H

/-- Defining conjunction for `IsLightlikeHyperplane`. -/
theorem isLightlikeHyperplane_def (g : LinearMap.BilinForm ℝ V) (H : Submodule ℝ V) :
    g.IsLightlikeHyperplane H ↔
      g.IsSymm ∧ g.Nondegenerate ∧
        Module.finrank ℝ H + 1 = Module.finrank ℝ V ∧ g.orthogonal H ≤ H :=
  Iff.rfl

@[simp, grind =]
theorem isLightlikeHyperplane_iff (g : LinearMap.BilinForm ℝ V) (H : Submodule ℝ V) :
    g.IsLightlikeHyperplane H ↔
      g.IsSymm ∧ g.Nondegenerate ∧
        Module.finrank ℝ H + 1 = Module.finrank ℝ V ∧ g.orthogonal H ≤ H :=
  Iff.rfl

/-- A submodule `S` of `V` is a **screen subspace** for a lightlike hyperplane `H` under `g` if
`H` is a lightlike hyperplane, `S ≤ H`, and `H` is the internal direct sum `S ⊕ g.orthogonal H`. -/
def IsScreenSubspace (g : LinearMap.BilinForm ℝ V) (H S : Submodule ℝ V) : Prop :=
  g.IsLightlikeHyperplane H ∧ S ≤ H ∧ Disjoint S (g.orthogonal H) ∧ S ⊔ g.orthogonal H = H

/-- Defining conjunction for `IsScreenSubspace`. -/
theorem isScreenSubspace_def (g : LinearMap.BilinForm ℝ V) (H S : Submodule ℝ V) :
    g.IsScreenSubspace H S ↔
      g.IsLightlikeHyperplane H ∧ S ≤ H ∧ Disjoint S (g.orthogonal H) ∧ S ⊔ g.orthogonal H = H :=
  Iff.rfl

@[simp, grind =]
theorem isScreenSubspace_iff (g : LinearMap.BilinForm ℝ V) (H S : Submodule ℝ V) :
    g.IsScreenSubspace H S ↔
      g.IsLightlikeHyperplane H ∧ S ≤ H ∧ Disjoint S (g.orthogonal H) ∧ S ⊔ g.orthogonal H = H :=
  Iff.rfl

namespace IsLightlikeHyperplane

variable {g : LinearMap.BilinForm ℝ V} {H : Submodule ℝ V}

/-- The ambient bilinear form of a lightlike hyperplane is symmetric. -/
theorem isSymm (hH : g.IsLightlikeHyperplane H) : g.IsSymm := hH.1

/-- The ambient bilinear form of a lightlike hyperplane is nondegenerate. -/
theorem nondegenerate (hH : g.IsLightlikeHyperplane H) : g.Nondegenerate := hH.2.1

/-- A lightlike hyperplane has codimension one in the ambient vector space. -/
theorem finrank_add_one (hH : g.IsLightlikeHyperplane H) :
    Module.finrank ℝ H + 1 = Module.finrank ℝ V := hH.2.2.1

/-- The orthogonal complement of a lightlike hyperplane lies inside the hyperplane itself. -/
theorem orthogonal_le (hH : g.IsLightlikeHyperplane H) : g.orthogonal H ≤ H := hH.2.2.2

/-- Every vector `ξ` in the normal radical `g.orthogonal H` of a lightlike hyperplane is isotropic
(`g ξ ξ = 0`). -/
theorem apply_self_eq_zero_of_mem_orthogonal (hH : g.IsLightlikeHyperplane H) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) : g ξ ξ = 0 :=
  mem_orthogonal_iff.mp hξ ξ (hH.orthogonal_le hξ)

/-- Under the inclusion `H.subtype`, the kernel of the restricted form `g.restrict H` coincides
with `g.orthogonal H`. -/
theorem map_ker_restrict_eq_orthogonal (hH : g.IsLightlikeHyperplane H) :
    (LinearMap.ker (g.restrict H)).map H.subtype = g.orthogonal H := by
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_ker, Subtype.exists, Submodule.coe_subtype,
    mem_orthogonal_iff]
  refine ⟨fun ⟨_, _, hx, rfl⟩ y hy ↦
      hH.isSymm.isRefl.eq_zero (by simpa [restrict_apply] using congr($hx ⟨y, hy⟩)),
    fun hx ↦ ⟨x, hH.orthogonal_le hx, ?_, rfl⟩⟩
  ext ⟨y, hy⟩
  simpa [restrict_apply] using hH.isSymm.isRefl.eq_zero (hx y hy)

/-- Every lightlike hyperplane `H` admits at least one complementary screen subspace `S`. -/
theorem exists_isScreenSubspace (hH : g.IsLightlikeHyperplane H) :
    ∃ S : Submodule ℝ V, g.IsScreenSubspace H S := by
  let R₀ : Submodule ℝ H := (g.orthogonal H).comap H.subtype
  obtain ⟨S₀, hCompl⟩ := R₀.exists_isCompl
  refine ⟨S₀.map H.subtype, hH, Submodule.map_subtype_le H S₀, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨u, hu, rfl⟩ hx
    have huR : u ∈ R₀ := hx
    have hu0 : u = 0 := Submodule.disjoint_def.mp hCompl.symm.disjoint u hu huR
    simp [hu0]
  · have hmapR : R₀.map H.subtype = g.orthogonal H := by
      apply Submodule.map_comap_eq_self
      rw [H.range_subtype]
      exact hH.orthogonal_le
    calc
      S₀.map H.subtype ⊔ g.orthogonal H = (S₀ ⊔ R₀).map H.subtype := by
        rw [Submodule.map_sup, hmapR]
      _ = (⊤ : Submodule ℝ H).map H.subtype := by rw [hCompl.symm.sup_eq_top]
      _ = H := Submodule.map_subtype_top H

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- The normal (radical) subspace `g.orthogonal H` of a lightlike hyperplane is one-dimensional. -/
theorem finrank_orthogonal_eq_one (hH : g.IsLightlikeHyperplane H) :
    Module.finrank ℝ (g.orthogonal H) = 1 := by
  rw [g.finrank_orthogonal hH.nondegenerate]
  have hcodim := hH.finrank_add_one
  omega

/-- A lightlike hyperplane has dimension at least one (hence the ambient space has dimension at
least two). -/
theorem one_le_finrank (hH : g.IsLightlikeHyperplane H) : 1 ≤ Module.finrank ℝ H := by
  rw [← hH.finrank_orthogonal_eq_one]
  exact Submodule.finrank_mono hH.orthogonal_le

/-- Double-orthogonal identity `(H⊥)⊥ = H` for a lightlike hyperplane. -/
theorem orthogonal_orthogonal_eq (hH : g.IsLightlikeHyperplane H) :
    g.orthogonal (g.orthogonal H) = H :=
  g.orthogonal_orthogonal hH.nondegenerate hH.isSymm.isRefl H

/-- A vector belongs to a lightlike hyperplane `H` if and only if it is `g`-orthogonal to every
normal vector `ξ ∈ g.orthogonal H`. -/
theorem mem_iff_forall_mem_orthogonal (hH : g.IsLightlikeHyperplane H) {v : V} :
    v ∈ H ↔ ∀ ξ ∈ g.orthogonal H, g v ξ = 0 := by
  conv_lhs => rw [← hH.orthogonal_orthogonal_eq]
  rw [mem_orthogonal_iff]
  exact forall₂_congr fun ξ _ ↦ hH.isSymm.eq_iff

/-- Every nonzero vector `ξ ∈ g.orthogonal H` spans the one-dimensional normal line
`g.orthogonal H`. -/
theorem orthogonal_eq_span_singleton (hH : g.IsLightlikeHyperplane H) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) :
    g.orthogonal H = ℝ ∙ ξ := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hξ)) ?_
  rw [finrank_span_singleton hξ0, hH.finrank_orthogonal_eq_one]

/-- For any nonzero normal generator `ξ ∈ g.orthogonal H`, `H` is the kernel of `v ↦ g v ξ`. -/
theorem mem_iff_apply_eq_zero (hH : g.IsLightlikeHyperplane H) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) {v : V} :
    v ∈ H ↔ g v ξ = 0 := by
  rw [hH.mem_iff_forall_mem_orthogonal, hH.orthogonal_eq_span_singleton hξ hξ0]
  refine ⟨fun h ↦ h ξ (Submodule.mem_span_singleton_self ξ), fun hv η hη ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hη
  rw [map_smul, smul_eq_mul, hv, mul_zero]

/-- The normal line `g.orthogonal H` of a lightlike hyperplane contains a nonzero vector. -/
theorem exists_ne_zero_mem_orthogonal (hH : g.IsLightlikeHyperplane H) :
    ∃ ξ ∈ g.orthogonal H, ξ ≠ 0 := by
  have hpos : 0 < Module.finrank ℝ (g.orthogonal H) := by
    rw [hH.finrank_orthogonal_eq_one]
    exact Nat.zero_lt_one
  obtain ⟨⟨ξ, hξ⟩, hne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hpos
  exact ⟨ξ, hξ, fun h0 ↦ hne (Subtype.ext h0)⟩

/-- The restriction of `g` to a lightlike hyperplane `H` is degenerate. -/
theorem not_nondegenerate_restrict (hH : g.IsLightlikeHyperplane H) :
    ¬ (g.restrict H).Nondegenerate := by
  rw [g.restrict_nondegenerate_iff_disjoint_orthogonal hH.isSymm.isRefl]
  intro hdisj
  obtain ⟨ξ, hξ, hξ0⟩ := hH.exists_ne_zero_mem_orthogonal
  exact hξ0 (Submodule.disjoint_def.mp hdisj ξ (hH.orthogonal_le hξ) hξ)

end FiniteDimensional

end IsLightlikeHyperplane

namespace IsScreenSubspace

variable {g : LinearMap.BilinForm ℝ V} {H S : Submodule ℝ V}

/-- The underlying lightlike-hyperplane structure of a screen subspace. -/
theorem isLightlikeHyperplane (hS : g.IsScreenSubspace H S) : g.IsLightlikeHyperplane H := hS.1

/-- A screen subspace is contained in its lightlike hyperplane. -/
theorem le (hS : g.IsScreenSubspace H S) : S ≤ H := hS.2.1

/-- A screen subspace meets the normal radical `g.orthogonal H` trivially. -/
theorem disjoint (hS : g.IsScreenSubspace H S) : Disjoint S (g.orthogonal H) := hS.2.2.1

/-- A screen subspace and `g.orthogonal H` span the lightlike hyperplane `H`. -/
theorem sup_eq (hS : g.IsScreenSubspace H S) : S ⊔ g.orthogonal H = H := hS.2.2.2

/-- Every screen vector is orthogonal to every normal radical vector (`H = S ⊥ H⊥`). -/
theorem apply_eq_zero_of_mem_screen_of_mem_orthogonal (hS : g.IsScreenSubspace H S) :
    ∀ z ∈ S, ∀ ξ ∈ g.orthogonal H, g z ξ = 0 :=
  fun z hz _ hξ ↦ mem_orthogonal_iff.mp hξ z (hS.le hz)

/-- Symmetric form of orthogonality between `g.orthogonal H` and `S`. -/
theorem apply_eq_zero_of_mem_orthogonal_of_mem_screen (hS : g.IsScreenSubspace H S)
    {ξ z : V} (hξ : ξ ∈ g.orthogonal H) (hz : z ∈ S) : g ξ z = 0 :=
  hS.isLightlikeHyperplane.isSymm.isRefl.eq_zero
    (hS.apply_eq_zero_of_mem_screen_of_mem_orthogonal z hz ξ hξ)

/-- The restriction of `g` to any screen subspace `S` is nondegenerate. -/
theorem nondegenerate_restrict_screen (hS : g.IsScreenSubspace H S) :
    (g.restrict S).Nondegenerate := by
  apply g.nondegenerate_restrict_of_disjoint_orthogonal hS.isLightlikeHyperplane.isSymm.isRefl
  rw [Submodule.disjoint_def]
  intro x hxS hxO
  have hxH : x ∈ g.orthogonal H := by
    rw [mem_orthogonal_iff]
    intro y hy
    rw [← hS.sup_eq] at hy
    obtain ⟨z, hz, ξ, hξ, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, LinearMap.add_apply, mem_orthogonal_iff.mp hxO z hz,
      hS.apply_eq_zero_of_mem_orthogonal_of_mem_screen hξ hxS, add_zero]
  exact Submodule.disjoint_def.mp hS.disjoint x hxS hxH

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- A screen subspace has codimension one in `H`. -/
theorem finrank_add_one_eq_hyperplane (hS : g.IsScreenSubspace H S) :
    Module.finrank ℝ S + 1 = Module.finrank ℝ H := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq S (g.orthogonal H)
  rw [hS.sup_eq, hS.disjoint.eq_bot, finrank_bot, add_zero,
    hS.isLightlikeHyperplane.finrank_orthogonal_eq_one] at hsup
  exact hsup.symm

/-- A screen subspace has codimension two in the ambient vector space `V`. -/
theorem finrank_add_two (hS : g.IsScreenSubspace H S) :
    Module.finrank ℝ S + 2 = Module.finrank ℝ V := by
  have h1 := hS.finrank_add_one_eq_hyperplane
  have h2 := hS.isLightlikeHyperplane.finrank_add_one
  omega

/-- The screen subspace `S` and its orthogonal complement `g.orthogonal S` form an orthogonal
direct-sum decomposition `V = S ⊕ S⊥`. -/
theorem isCompl_screen_orthogonal (hS : g.IsScreenSubspace H S) :
    IsCompl S (g.orthogonal S) :=
  g.isCompl_orthogonal_of_restrict_nondegenerate hS.isLightlikeHyperplane.isSymm.isRefl
    hS.nondegenerate_restrict_screen

/-- The orthogonal complement `g.orthogonal S` of a screen subspace has dimension `2`. -/
theorem finrank_orthogonal_screen (hS : g.IsScreenSubspace H S) :
    Module.finrank ℝ (g.orthogonal S) = 2 := by
  rw [g.finrank_orthogonal hS.isLightlikeHyperplane.nondegenerate]
  have h2 := hS.finrank_add_two
  omega

/-! ### 2. Duggal--Bejancu Lightlike Transversal Vector and Subspace -/

/-- **Duggal--Bejancu Lightlike Transversal Existence and Uniqueness Theorem.**
For any screen subspace `S` of a lightlike hyperplane `H` and any nonzero normal generator
`ξ ∈ g.orthogonal H`, there exists a unique vector `N ∈ V` such that `g ξ N = 1`, `g N N = 0`,
and `g N z = 0` for every `z ∈ S`. -/
theorem existsUnique_lightlikeTransversalVec (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) :
    ∃! N : V, g ξ N = 1 ∧ g N N = 0 ∧ ∀ z ∈ S, g N z = 0 := by
  have hSymm := hS.isLightlikeHyperplane.isSymm
  have hNd := hS.isLightlikeHyperplane.nondegenerate
  let W := g.orthogonal S
  have hξW : ξ ∈ W := orthogonal_le hS.le hξ
  have hWNd : (g.restrict W).Nondegenerate :=
    g.nondegenerate_restrict_orthogonal_of_sup_eq_top hSymm.isRefl hNd.2
      hS.isCompl_screen_orthogonal.sup_eq_top
  have hξW0 : (⟨ξ, hξW⟩ : W) ≠ 0 := fun h0 ↦ hξ0 (congrArg Subtype.val h0)
  have hex : ∃ w₀ : W, g ξ w₀ ≠ 0 := by
    by_contra! hall
    exact hξW0 (hWNd.1 ⟨ξ, hξW⟩ fun w ↦ hall w)
  obtain ⟨⟨w₀, hw₀W⟩, hw₀⟩ := hex
  let v₀ : V := (g ξ w₀)⁻¹ • w₀
  have hv₀W : v₀ ∈ W := W.smul_mem _ hw₀W
  have hξv₀ : g ξ v₀ = 1 := by
    simp only [v₀, map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]
  have hv₀ξ : g v₀ ξ = 1 := (hSymm.eq v₀ ξ).trans hξv₀
  have hξξ : g ξ ξ = 0 := hS.isLightlikeHyperplane.apply_self_eq_zero_of_mem_orthogonal hξ
  let N : V := v₀ - (g v₀ v₀ / 2) • ξ
  have hN_spec : g ξ N = 1 ∧ g N N = 0 ∧ ∀ z ∈ S, g N z = 0 := by
    refine ⟨?_, ?_, fun z hz ↦ ?_⟩
    · simp only [N, map_sub, map_smul, smul_eq_mul, hξv₀, hξξ, mul_zero, sub_zero]
    · simp only [N, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hξv₀, hv₀ξ, hξξ]
      ring
    · have hv₀z : g v₀ z = 0 := hSymm.isRefl.eq_zero (mem_orthogonal_iff.mp hv₀W z hz)
      have hξz : g ξ z = 0 := hS.apply_eq_zero_of_mem_orthogonal_of_mem_screen hξ hz
      simp only [N, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hv₀z, hξz, mul_zero, sub_zero]
  refine ⟨N, hN_spec, fun N' ⟨h1', h2', h3'⟩ ↦ ?_⟩
  have hdiff : N - N' ∈ g.orthogonal H := by
    rw [mem_orthogonal_iff]
    intro y hy
    rw [← hS.sup_eq] at hy
    obtain ⟨z, hz, η, hη, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a, rfl⟩ :=
      Submodule.mem_span_singleton.mp
        ((hS.isLightlikeHyperplane.orthogonal_eq_span_singleton hξ hξ0) ▸ hη)
    have hzN : g z N = 0 := hSymm.isRefl.eq_zero (hN_spec.2.2 z hz)
    have hzN' : g z N' = 0 := hSymm.isRefl.eq_zero (h3' z hz)
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hzN, hzN', hN_spec.1, h1']
    ring
  obtain ⟨c, hc⟩ :=
    Submodule.mem_span_singleton.mp
      ((hS.isLightlikeHyperplane.orthogonal_eq_span_singleton hξ hξ0) ▸ hdiff)
  have hN'_eq : N' = N - c • ξ := by
    calc
      N' = N - (N - N') := (sub_sub_cancel N N').symm
      _ = N - c • ξ := by rw [hc]
  have hc0 : c = 0 := by
    have hsq := h2'
    rw [hN'_eq] at hsq
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hN_spec.2.1, hN_spec.1, (hSymm.eq N ξ).trans hN_spec.1, hξξ] at hsq
    linarith
  rw [hN'_eq, hc0, zero_smul, sub_zero]

/-- Given screen data `hS : g.IsScreenSubspace H S` and a vector `ξ : V`, the canonical
**Duggal--Bejancu lightlike transversal vector** `N` satisfying `g ξ N = 1`, `g N N = 0`, and
`∀ z ∈ S, g N z = 0` when `ξ ∈ g.orthogonal H` and `ξ ≠ 0` (and `0` outside that domain). -/
noncomputable def lightlikeTransversalVec (hS : g.IsScreenSubspace H S) (ξ : V) : V :=
  @dite V (ξ ∈ g.orthogonal H ∧ ξ ≠ 0) (Classical.dec _)
    (fun h ↦ (hS.existsUnique_lightlikeTransversalVec h.1 h.2).choose) (fun _ ↦ 0)

/-- Defining guarded choice formula for `lightlikeTransversalVec`. -/
theorem lightlikeTransversalVec_def (hS : g.IsScreenSubspace H S) (ξ : V) :
    hS.lightlikeTransversalVec ξ =
      @dite V (ξ ∈ g.orthogonal H ∧ ξ ≠ 0) (Classical.dec _)
        (fun h ↦ (hS.existsUnique_lightlikeTransversalVec h.1 h.2).choose) (fun _ ↦ 0) := by
  rfl

/-- Defining normalization and orthogonality properties of `hS.lightlikeTransversalVec ξ` for a
nonzero normal vector `ξ ∈ g.orthogonal H`. -/
theorem lightlikeTransversalVec_spec (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) :
    g ξ (hS.lightlikeTransversalVec ξ) = 1 ∧
      g (hS.lightlikeTransversalVec ξ) (hS.lightlikeTransversalVec ξ) = 0 ∧
      ∀ z ∈ S, g (hS.lightlikeTransversalVec ξ) z = 0 := by
  have hcond : ξ ∈ g.orthogonal H ∧ ξ ≠ 0 := ⟨hξ, hξ0⟩
  rw [lightlikeTransversalVec_def, dite_eq_left hcond]
  exact (hS.existsUnique_lightlikeTransversalVec hξ hξ0).choose_spec.1

/-- Pairing of `ξ` with `hS.lightlikeTransversalVec ξ` equals `1`. -/
theorem apply_lightlikeTransversalVec (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) :
    g ξ (hS.lightlikeTransversalVec ξ) = 1 :=
  (hS.lightlikeTransversalVec_spec hξ hξ0).1

/-- Pairing of `hS.lightlikeTransversalVec ξ` with `ξ` equals `1`. -/
theorem lightlikeTransversalVec_apply_rad (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) :
    g (hS.lightlikeTransversalVec ξ) ξ = 1 :=
  (hS.isLightlikeHyperplane.isSymm.eq _ _).trans (hS.apply_lightlikeTransversalVec hξ hξ0)

/-- The lightlike transversal vector `hS.lightlikeTransversalVec ξ` is isotropic (`g N N = 0`). -/
theorem apply_self_lightlikeTransversalVec (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) :
    g (hS.lightlikeTransversalVec ξ) (hS.lightlikeTransversalVec ξ) = 0 :=
  (hS.lightlikeTransversalVec_spec hξ hξ0).2.1

/-- The lightlike transversal vector `hS.lightlikeTransversalVec ξ` is orthogonal to `S`. -/
theorem lightlikeTransversalVec_mem_orthogonal_screen (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) :
    hS.lightlikeTransversalVec ξ ∈ g.orthogonal S :=
  mem_orthogonal_iff.mpr fun z hz ↦
    hS.isLightlikeHyperplane.isSymm.isRefl.eq_zero
      ((hS.lightlikeTransversalVec_spec hξ hξ0).2.2 z hz)

/-- Uniqueness characterization: any vector `N'` satisfying `g ξ N' = 1`, `g N' N' = 0`, and
`∀ z ∈ S, g N' z = 0` coincides with `hS.lightlikeTransversalVec ξ`. -/
theorem eq_lightlikeTransversalVec_of_spec (hS : g.IsScreenSubspace H S) {ξ N' : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0)
    (h1 : g ξ N' = 1) (h2 : g N' N' = 0) (h3 : ∀ z ∈ S, g N' z = 0) :
    N' = hS.lightlikeTransversalVec ξ :=
  (hS.existsUnique_lightlikeTransversalVec hξ hξ0).unique
    ⟨h1, h2, h3⟩ (hS.lightlikeTransversalVec_spec hξ hξ0)

/-- For any nonzero `ξ ∈ g.orthogonal H`, `hS.lightlikeTransversalVec ξ` is nonzero. -/
theorem lightlikeTransversalVec_ne_zero (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) :
    hS.lightlikeTransversalVec ξ ≠ 0 := by
  intro h0
  have h1 := hS.apply_lightlikeTransversalVec hξ hξ0
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- Rescaling a nonzero normal generator `ξ` by `c ≠ 0` rescales `lightlikeTransversalVec` by
`c⁻¹`. -/
theorem lightlikeTransversalVec_smul (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    hS.lightlikeTransversalVec (c • ξ) = c⁻¹ • hS.lightlikeTransversalVec ξ := by
  symm
  refine hS.eq_lightlikeTransversalVec_of_spec ((g.orthogonal H).smul_mem c hξ)
    (smul_ne_zero hc hξ0) ?_ ?_ ?_
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
      hS.apply_lightlikeTransversalVec hξ hξ0, mul_one]
    exact inv_mul_cancel₀ hc
  · simp [hS.apply_self_lightlikeTransversalVec hξ hξ0]
  · intro z hz
    simp [(hS.lightlikeTransversalVec_spec hξ hξ0).2.2 z hz]

/-- For every nonzero normal generator `ξ ∈ g.orthogonal H`, the lightlike transversal subspace
`g.lightlikeTransversalSubspace H S` equals the line `ℝ ∙ hS.lightlikeTransversalVec ξ`. -/
theorem lightlikeTransversalSubspace_eq_span (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) :
    g.lightlikeTransversalSubspace H S = ℝ ∙ hS.lightlikeTransversalVec ξ := by
  apply le_antisymm
  · rw [lightlikeTransversalSubspace_def, Submodule.span_le]
    rintro N' ⟨ξ', hξ', hξ'0, h1, h2, h3⟩
    obtain ⟨c, rfl⟩ :=
      Submodule.mem_span_singleton.mp
        ((hS.isLightlikeHyperplane.orthogonal_eq_span_singleton hξ hξ0) ▸ hξ')
    have hc : c ≠ 0 := by
      rintro rfl
      exact hξ'0 (zero_smul ℝ ξ)
    have hN' : N' = c⁻¹ • hS.lightlikeTransversalVec ξ := by
      rw [hS.eq_lightlikeTransversalVec_of_spec hξ' hξ'0 h1 h2 h3,
        hS.lightlikeTransversalVec_smul hξ hξ0 hc]
    rw [hN']
    exact Submodule.smul_mem _ c⁻¹ (Submodule.mem_span_singleton_self _)
  · rw [lightlikeTransversalSubspace_def]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span ⟨ξ, hξ, hξ0, hS.lightlikeTransversalVec_spec hξ hξ0⟩))

/-- The lightlike transversal subspace `g.lightlikeTransversalSubspace H S` has dimension `1`. -/
theorem finrank_lightlikeTransversalSubspace (hS : g.IsScreenSubspace H S) :
    Module.finrank ℝ (g.lightlikeTransversalSubspace H S) = 1 := by
  obtain ⟨ξ, hξ, hξ0⟩ := hS.isLightlikeHyperplane.exists_ne_zero_mem_orthogonal
  rw [hS.lightlikeTransversalSubspace_eq_span hξ hξ0]
  exact finrank_span_singleton (hS.lightlikeTransversalVec_ne_zero hξ hξ0)

/-- The lightlike hyperplane `H` and its transversal subspace `g.lightlikeTransversalSubspace H S`
meet trivially. -/
theorem disjoint_hyperplane_transversal (hS : g.IsScreenSubspace H S) :
    Disjoint H (g.lightlikeTransversalSubspace H S) := by
  obtain ⟨ξ, hξ, hξ0⟩ := hS.isLightlikeHyperplane.exists_ne_zero_mem_orthogonal
  rw [hS.lightlikeTransversalSubspace_eq_span hξ hξ0, Submodule.disjoint_def]
  intro v hvH hvN
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvN
  have h0 : g (c • hS.lightlikeTransversalVec ξ) ξ = 0 :=
    (hS.isLightlikeHyperplane.mem_iff_apply_eq_zero hξ hξ0).mp hvH
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
    hS.lightlikeTransversalVec_apply_rad hξ hξ0, mul_one] at h0
  rw [h0, zero_smul]

/-- The normal radical `g.orthogonal H` and the lightlike transversal subspace
`g.lightlikeTransversalSubspace H S` are disjoint. -/
theorem disjoint_normal_transversal (hS : g.IsScreenSubspace H S) :
    Disjoint (g.orthogonal H) (g.lightlikeTransversalSubspace H S) :=
  hS.disjoint_hyperplane_transversal.mono_left hS.isLightlikeHyperplane.orthogonal_le

/-- The normal radical `g.orthogonal H` and the lightlike transversal subspace span the
two-dimensional orthogonal complement `g.orthogonal S` (`S⊥ = H⊥ ⊕ tr(H)`). -/
theorem sup_normal_transversal_eq_orthogonal_screen (hS : g.IsScreenSubspace H S) :
    g.orthogonal H ⊔ g.lightlikeTransversalSubspace H S = g.orthogonal S := by
  obtain ⟨ξ, hξ, hξ0⟩ := hS.isLightlikeHyperplane.exists_ne_zero_mem_orthogonal
  have hle : g.orthogonal H ⊔ g.lightlikeTransversalSubspace H S ≤ g.orthogonal S := by
    refine sup_le (orthogonal_le hS.le) ?_
    rw [hS.lightlikeTransversalSubspace_eq_span hξ hξ0]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (hS.lightlikeTransversalVec_mem_orthogonal_screen hξ hξ0))
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hsup :=
    Submodule.finrank_sup_add_finrank_inf_eq (g.orthogonal H) (g.lightlikeTransversalSubspace H S)
  rw [hS.disjoint_normal_transversal.eq_bot, finrank_bot, add_zero,
    hS.isLightlikeHyperplane.finrank_orthogonal_eq_one,
    hS.finrank_lightlikeTransversalSubspace] at hsup
  rw [hsup, hS.finrank_orthogonal_screen]

/-- Ambient tangent-transversal decomposition `V = H ⊕ tr(H)`. -/
theorem isCompl_hyperplane_transversal (hS : g.IsScreenSubspace H S) :
    IsCompl H (g.lightlikeTransversalSubspace H S) := by
  refine ⟨hS.disjoint_hyperplane_transversal, codisjoint_iff.mpr ?_⟩
  refine Submodule.eq_top_of_finrank_eq ?_
  have hsup :=
    Submodule.finrank_sup_add_finrank_inf_eq H (g.lightlikeTransversalSubspace H S)
  rw [hS.disjoint_hyperplane_transversal.eq_bot, finrank_bot, add_zero,
    hS.finrank_lightlikeTransversalSubspace, hS.isLightlikeHyperplane.finrank_add_one] at hsup
  exact hsup

/-! ### 3. Ambient Screen Projection and Inertia-Index Theorem -/

/-- The canonical **ambient screen projection** `v ↦ v - (g v N) • ξ - (g v ξ) • N` onto `S`
along `g.orthogonal S = (ℝ ∙ ξ) ⊕ (ℝ ∙ N)`. -/
noncomputable def ambientScreenProj (hS : g.IsScreenSubspace H S) (ξ : V) : V →ₗ[ℝ] V where
  toFun v := v - g v (hS.lightlikeTransversalVec ξ) • ξ -
    g v ξ • hS.lightlikeTransversalVec ξ
  map_add' u v := by
    simp only [map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' c v := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, mul_smul]

/-- Defining formula for `ambientScreenProj`. -/
theorem ambientScreenProj_def (hS : g.IsScreenSubspace H S) (ξ v : V) :
    hS.ambientScreenProj ξ v =
      v - g v (hS.lightlikeTransversalVec ξ) • ξ - g v ξ • hS.lightlikeTransversalVec ξ := by
  rfl

@[simp, grind =]
theorem ambientScreenProj_apply (hS : g.IsScreenSubspace H S) (ξ v : V) :
    hS.ambientScreenProj ξ v =
      v - g v (hS.lightlikeTransversalVec ξ) • ξ - g v ξ • hS.lightlikeTransversalVec ξ := by
  rfl

/-- For a nonzero normal generator `ξ ∈ g.orthogonal H`, `ambientScreenProj` lands in `S`. -/
theorem ambientScreenProj_mem_screen (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) (v : V) :
    hS.ambientScreenProj ξ v ∈ S := by
  have hSymm := hS.isLightlikeHyperplane.isSymm
  have hNd := hS.isLightlikeHyperplane.nondegenerate
  suffices hmem : hS.ambientScreenProj ξ v ∈ g.orthogonal (g.orthogonal S) by
    rwa [g.orthogonal_orthogonal hNd hSymm.isRefl S] at hmem
  rw [← hS.sup_normal_transversal_eq_orthogonal_screen,
    hS.isLightlikeHyperplane.orthogonal_eq_span_singleton hξ hξ0,
    hS.lightlikeTransversalSubspace_eq_span hξ hξ0, mem_orthogonal_iff]
  intro y hy
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  have hξξ := hS.isLightlikeHyperplane.apply_self_eq_zero_of_mem_orthogonal hξ
  have hNN := hS.apply_self_lightlikeTransversalVec hξ hξ0
  have hξN := hS.apply_lightlikeTransversalVec hξ hξ0
  have hNξ := hS.lightlikeTransversalVec_apply_rad hξ hξ0
  simp only [ambientScreenProj_apply, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hξξ, hNN, hξN, hNξ,
    hSymm.eq ξ v, hSymm.eq (hS.lightlikeTransversalVec ξ) v]
  ring

/-- Canonical decomposition `v = ambientScreenProj v + (g v N) • ξ + (g v ξ) • N` of any ambient
vector `v ∈ V`. -/
theorem eq_ambientScreenProj_add (hS : g.IsScreenSubspace H S) (ξ v : V) :
    v = hS.ambientScreenProj ξ v + g v (hS.lightlikeTransversalVec ξ) • ξ +
      g v ξ • hS.lightlikeTransversalVec ξ := by
  rw [ambientScreenProj_apply]
  abel

/-- Uniqueness of the ambient decomposition `V = S ⊕ (ℝ ∙ ξ) ⊕ (ℝ ∙ N)`: if `w ∈ S` and
`v = w + a • ξ + b • N`, then `w = hS.ambientScreenProj ξ v`, `a = g v N`, and `b = g v ξ`. -/
theorem eq_ambientScreenProj_and_coeff_of_eq (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) {v w : V} {a b : ℝ}
    (hw : w ∈ S) (hv : v = w + a • ξ + b • hS.lightlikeTransversalVec ξ) :
    w = hS.ambientScreenProj ξ v ∧ a = g v (hS.lightlikeTransversalVec ξ) ∧ b = g v ξ := by
  have hSymm := hS.isLightlikeHyperplane.isSymm
  have hξξ := hS.isLightlikeHyperplane.apply_self_eq_zero_of_mem_orthogonal hξ
  have hNN := hS.apply_self_lightlikeTransversalVec hξ hξ0
  have hξN := hS.apply_lightlikeTransversalVec hξ hξ0
  have hNξ := hS.lightlikeTransversalVec_apply_rad hξ hξ0
  have hwξ : g w ξ = 0 := hS.apply_eq_zero_of_mem_screen_of_mem_orthogonal w hw ξ hξ
  have hwN : g w (hS.lightlikeTransversalVec ξ) = 0 :=
    hSymm.isRefl.eq_zero ((hS.lightlikeTransversalVec_spec hξ hξ0).2.2 w hw)
  have hb : b = g v ξ := by
    have h := congrArg (fun u ↦ g u ξ) hv
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hwξ, hξξ, hNξ] at h
    linarith
  have ha : a = g v (hS.lightlikeTransversalVec ξ) := by
    have h := congrArg (fun u ↦ g u (hS.lightlikeTransversalVec ξ)) hv
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hwN, hξN, hNN] at h
    linarith
  refine ⟨?_, ha, hb⟩
  rw [ambientScreenProj_apply, ← ha, ← hb, hv]
  abel

/-- Ambient quadratic-form decomposition
`g v v = g (ambientScreenProj v) (ambientScreenProj v) + 2 * (g v N) * (g v ξ)`. -/
theorem apply_self_eq_ambientScreenProj (hS : g.IsScreenSubspace H S) {ξ : V}
    (hξ : ξ ∈ g.orthogonal H) (hξ0 : ξ ≠ 0) (v : V) :
    g v v = g (hS.ambientScreenProj ξ v) (hS.ambientScreenProj ξ v) +
      2 * g v (hS.lightlikeTransversalVec ξ) * g v ξ := by
  let w := hS.ambientScreenProj ξ v
  have hw : w ∈ S := hS.ambientScreenProj_mem_screen hξ hξ0 v
  have hSymm := hS.isLightlikeHyperplane.isSymm
  have hξξ := hS.isLightlikeHyperplane.apply_self_eq_zero_of_mem_orthogonal hξ
  have hNN := hS.apply_self_lightlikeTransversalVec hξ hξ0
  have hξN := hS.apply_lightlikeTransversalVec hξ hξ0
  have hNξ := hS.lightlikeTransversalVec_apply_rad hξ hξ0
  have hwξ : g w ξ = 0 := hS.apply_eq_zero_of_mem_screen_of_mem_orthogonal w hw ξ hξ
  have hξw : g ξ w = 0 := hSymm.isRefl.eq_zero hwξ
  have hNw : g (hS.lightlikeTransversalVec ξ) w = 0 :=
    (hS.lightlikeTransversalVec_spec hξ hξ0).2.2 w hw
  have hwN : g w (hS.lightlikeTransversalVec ξ) = 0 := hSymm.isRefl.eq_zero hNw
  conv_lhs => rw [hS.eq_ambientScreenProj_add ξ v]
  change g (w + g v (hS.lightlikeTransversalVec ξ) • ξ + g v ξ • hS.lightlikeTransversalVec ξ)
    (w + g v (hS.lightlikeTransversalVec ξ) • ξ + g v ξ • hS.lightlikeTransversalVec ξ) = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hwξ, hξw, hwN, hNw, hξξ, hNN, hξN, hNξ]
  ring

/-- Auxiliary equivalence splitting `g.toQuadraticMap` as the orthogonal product of its
restrictions to `S` and `g.orthogonal S`, together with `(sigPos, sigNeg) = (1, 1)` on the
hyperbolic plane `g.orthogonal S` spanned by `(1 / 2) • ξ + N` and `(1 / 2) • ξ - N`. -/
private theorem sigPos_sigNeg_orthogonal_screen_eq_one (hS : g.IsScreenSubspace H S) :
    QuadraticMap.Equivalent
        ((g.restrict S).toQuadraticMap.prod (g.restrict (g.orthogonal S)).toQuadraticMap)
        g.toQuadraticMap ∧
      sigPos (g.restrict (g.orthogonal S)).toQuadraticMap = 1 ∧
      sigNeg (g.restrict (g.orthogonal S)).toQuadraticMap = 1 := by
  have hSymm := hS.isLightlikeHyperplane.isSymm
  have hequiv : QuadraticMap.Equivalent
      ((g.restrict S).toQuadraticMap.prod (g.restrict (g.orthogonal S)).toQuadraticMap)
      g.toQuadraticMap := by
    refine ⟨{
      toLinearEquiv := Submodule.prodEquivOfIsCompl S (g.orthogonal S) hS.isCompl_screen_orthogonal
      map_app' := fun ⟨z, w⟩ ↦ ?_ }⟩
    have hzw : g z w = 0 := mem_orthogonal_iff.mp w.property z z.property
    have hwz : g w z = 0 := hSymm.isRefl.eq_zero hzw
    change g ((z : V) + (w : V)) ((z : V) + (w : V)) = g z z + g w w
    simp only [map_add, LinearMap.add_apply, hzw, hwz]
    ring
  obtain ⟨ξ, hξ, hξ0⟩ := hS.isLightlikeHyperplane.exists_ne_zero_mem_orthogonal
  have hξW : ξ ∈ g.orthogonal S := orthogonal_le hS.le hξ
  have hNW : hS.lightlikeTransversalVec ξ ∈ g.orthogonal S :=
    hS.lightlikeTransversalVec_mem_orthogonal_screen hξ hξ0
  let uPos : g.orthogonal S :=
    ⟨(1 / 2 : ℝ) • ξ + hS.lightlikeTransversalVec ξ,
      (g.orthogonal S).add_mem ((g.orthogonal S).smul_mem _ hξW) hNW⟩
  let uNeg : g.orthogonal S :=
    ⟨(1 / 2 : ℝ) • ξ - hS.lightlikeTransversalVec ξ,
      (g.orthogonal S).sub_mem ((g.orthogonal S).smul_mem _ hξW) hNW⟩
  have hξξ := hS.isLightlikeHyperplane.apply_self_eq_zero_of_mem_orthogonal hξ
  have hNN := hS.apply_self_lightlikeTransversalVec hξ hξ0
  have hξN := hS.apply_lightlikeTransversalVec hξ hξ0
  have hNξ := hS.lightlikeTransversalVec_apply_rad hξ hξ0
  have huPos : (g.restrict (g.orthogonal S)) uPos uPos = 1 := by
    change g ((1 / 2 : ℝ) • ξ + hS.lightlikeTransversalVec ξ)
      ((1 / 2 : ℝ) • ξ + hS.lightlikeTransversalVec ξ) = 1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hξξ, hNN, hξN, hNξ]
    norm_num
  have huNeg : (g.restrict (g.orthogonal S)) uNeg uNeg = -1 := by
    change g ((1 / 2 : ℝ) • ξ - hS.lightlikeTransversalVec ξ)
      ((1 / 2 : ℝ) • ξ - hS.lightlikeTransversalVec ξ) = -1
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hξξ, hNN, hξN, hNξ]
    norm_num
  have h1pos : 1 ≤ sigPos (g.restrict (g.orthogonal S)).toQuadraticMap := by
    simpa using (g.restrict (g.orthogonal S)).card_le_sigPos_toQuadraticMap_of_iIsOrtho
      (v := fun _ : Fin 1 ↦ uPos)
      (iIsOrtho_def.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
      (fun _ ↦ by rw [huPos]; exact zero_lt_one)
  have h1neg : 1 ≤ sigNeg (g.restrict (g.orthogonal S)).toQuadraticMap := by
    simpa using (g.restrict (g.orthogonal S)).card_le_sigNeg_toQuadraticMap_of_iIsOrtho
      (v := fun _ : Fin 1 ↦ uNeg)
      (iIsOrtho_def.mpr fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
      (fun _ ↦ by rw [huNeg]; norm_num)
  have hsum :=
    QuadraticForm.sigPos_add_sigNeg_add_radical
      (Q := (g.restrict (g.orthogonal S)).toQuadraticMap)
  rw [hS.finrank_orthogonal_screen] at hsum
  exact ⟨hequiv, by omega, by omega⟩

/-- **Positive Inertia-Index Shift Theorem.** For any screen subspace `S` of a lightlike
hyperplane `H` in `(V, g)`, the positive inertia index of `g` exceeds that of `g|_S` by `1`. -/
theorem sigPos_toQuadraticMap (hS : g.IsScreenSubspace H S) :
    sigPos g.toQuadraticMap = sigPos (g.restrict S).toQuadraticMap + 1 := by
  obtain ⟨hequiv, hpos, -⟩ := hS.sigPos_sigNeg_orthogonal_screen_eq_one
  rw [← hequiv.sigPos_eq, QuadraticForm.sigPos_prod, hpos]

/-- **Negative Inertia-Index Shift Theorem.** For any screen subspace `S` of a lightlike
hyperplane `H` in `(V, g)`, the negative inertia index of `g` exceeds that of `g|_S` by `1`. -/
theorem sigNeg_toQuadraticMap (hS : g.IsScreenSubspace H S) :
    sigNeg g.toQuadraticMap = sigNeg (g.restrict S).toQuadraticMap + 1 := by
  obtain ⟨hequiv, -, hneg⟩ := hS.sigPos_sigNeg_orthogonal_screen_eq_one
  rw [← hequiv.sigNeg_eq, QuadraticForm.sigNeg_prod, hneg]

end FiniteDimensional

end IsScreenSubspace

end LightlikeHyperplane

end LinearMap.BilinForm

/-! ### 4. Smooth Lightlike Hypersurfaces in Semi-Riemannian Manifolds -/

namespace PseudoRiemannian

open TauCeti.Manifold

section LightlikeHypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H_M : Type*} [TopologicalSpace H_M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H_M' : Type*} [TopologicalSpace H_M']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H_M' M']

/-- A smooth **lightlike hypersurface** (equipped with a smooth Duggal--Bejancu screen
distribution) of a smooth semi-Riemannian manifold `(M', g')`. -/
structure LightlikeHypersurface
    (I : ModelWithCorners ℝ E H_M) (I' : ModelWithCorners ℝ E' H_M')
    [IsManifold I' ∞ M']
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (M : Type*) [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M] where
  /-- The underlying smooth immersion `M → M'`. -/
  immersion : M → M'
  /-- `immersion` is a smooth immersion. -/
  isImmersion : _root_.Manifold.IsImmersion I I' ∞ immersion
  /-- `M` has codimension one in the ambient manifold `M'`. -/
  codim_one : Module.finrank ℝ E + 1 = Module.finrank ℝ E'
  /-- At every point `x : M`, the normal radical of the tangent image lies in the tangent image,
  making the tangent image a lightlike hyperplane. -/
  normal_le_tangent (x : M) :
    (g' (immersion x)).toBilinForm.orthogonal
      (LinearMap.range (mfderiv I I' immersion x).toLinearMap) ≤
      LinearMap.range (mfderiv I I' immersion x).toLinearMap
  /-- Chosen smooth screen distribution `S(TM)` on `M`. -/
  screen : Π x : M, Submodule ℝ (TangentSpace I x)
  /-- `screen` is a smooth tangent distribution of rank `finrank ℝ E - 1`. -/
  isContMDiffDistribution_screen :
    TauCeti.IsContMDiffDistribution I ∞ (Module.finrank ℝ E - 1) screen
  /-- At every point `x : M`, `screen x` is complementary to the radical of the induced metric. -/
  isCompl_screen_radical (x : M) :
    IsCompl (screen x)
      (LinearMap.ker ((g' (immersion x)).toBilinForm.comp
        (mfderiv I I' immersion x).toLinearMap (mfderiv I I' immersion x).toLinearMap))

namespace LightlikeHypersurface

section General

variable {I : ModelWithCorners ℝ E H_M} {I' : ModelWithCorners ℝ E' H_M'}
  [IsManifold I' ∞ M'] {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M]

/-- Smoothness of the pullback bilinear-form field `(df_x)^* g'_{f(x)}` on `TM` for any smooth map
`f : M → M'`. -/
private theorem contMDiff_pullbackMetricSection
    (g' : ContMDiffNondegenerateMetric (I := I') (M := M'))
    (f : M → M') (hf : ContMDiff I I' ∞ f) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
        (((mfderiv I I' f x).precomp ℝ).comp ((g' (f x)).comp (mfderiv I I' f x)))) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  let a : M → E →L[ℝ] E' := inTangentCoordinates I I' id f (mfderiv I I' f) x
  let q : M → E' →L[ℝ] E' →L[ℝ] ℝ := fun y ↦ g'.inCoordinates (f x) (f y)
  have ha : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E') ∞ a x :=
    (hf x).mfderiv_const (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
  have hq : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ) ∞ q x :=
    (g'.contMDiffAt_inCoordinates (f x)
      (mem_baseSet_trivializationAt E' (TangentSpace I') (f x))).comp x (hf x)
  have hc := (ha.clm_precomp (F₃ := ℝ)).clm_comp (hq.clm_comp ha)
  refine hc.congr_of_eventuallyEq ?_
  have hnearM : ∀ᶠ y in 𝓝 x, y ∈ (chartAt H_M x).source := chart_source_mem_nhds H_M x
  have hnearM' : ∀ᶠ y in 𝓝 x, f y ∈ (chartAt H_M' (f x)).source :=
    (hf x).continuousAt.preimage_mem_nhds (chart_source_mem_nhds H_M' (f x))
  filter_upwards [hnearM, hnearM'] with y hyM hyM'
  have hyB : y ∈ (trivializationAt E (TangentSpace I) x).baseSet := by simpa using hyM
  have hfyB : f y ∈ (trivializationAt E' (TangentSpace I') (f x)).baseSet := by simpa using hyM'
  dsimp only [a, q, inTangentCoordinates, id_eq]
  have hinv (w : TangentSpace I' (f y)) :
      (trivializationAt E' (TangentSpace I') (f x)).symm (f y)
        ((trivializationAt E' (TangentSpace I') (f x)).continuousLinearEquivAt ℝ (f y) hfyB w) =
        w := by
    rw [← (trivializationAt E' (TangentSpace I') (f x)).continuousLinearEquivAt_symm_apply
      ℝ (f y) hfyB, ContinuousLinearEquiv.symm_apply_apply]
  ext u v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  rw [inCoordinates_apply_eq₂ hyB hyB (by simp), g'.inCoordinates_apply (f x) hfyB,
    ContinuousLinearMap.inCoordinates_eq hyB hfyB]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, ContinuousLinearEquiv.coe_coe,
    Trivialization.continuousLinearEquivAt_symm_apply, hinv]

variable (L : LightlikeHypersurface I I' g' M)

/-- The immersion map of a lightlike hypersurface is smooth (`C^∞`). -/
theorem contMDiff_immersion : ContMDiff I I' ∞ L.immersion :=
  L.isImmersion.contMDiff

/-- The manifold differential `mfderiv I I' L.immersion x` is injective at every point `x : M`. -/
theorem injective_mfderiv (x : M) : Function.Injective (mfderiv I I' L.immersion x) :=
  L.isImmersion.mfderiv_injective (by simp) x

/-- The smooth (degenerate) **induced metric tensor** `g = ι^* g'` on `L`, stored as a smooth
section of the continuous-bilinear-form bundle on `TM`. -/
def inducedMetric :
    Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯ :=
  ⟨fun x ↦ ((mfderiv I I' L.immersion x).precomp ℝ).comp
      ((g' (L.immersion x)).comp (mfderiv I I' L.immersion x)),
    contMDiff_pullbackMetricSection g' L.immersion L.contMDiff_immersion⟩

/-- Defining section formula for `L.inducedMetric`. -/
theorem inducedMetric_def (x : M) :
    L.inducedMetric x =
      ((mfderiv I I' L.immersion x).precomp ℝ).comp
        ((g' (L.immersion x)).comp (mfderiv I I' L.immersion x)) := by
  rfl

@[simp, grind =]
theorem inducedMetric_apply (x : M) (u v : TangentSpace I x) :
    L.inducedMetric x u v =
      g' (L.immersion x) (mfderiv I I' L.immersion x u) (mfderiv I I' L.immersion x v) := by
  rfl

/-- The induced metric on `L` is symmetric on every tangent fibre. -/
theorem isSymm_inducedMetric (x : M) : (L.inducedMetric x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ g'.apply_comm (L.immersion x)
    (mfderiv I I' L.immersion x u) (mfderiv I I' L.immersion x v)⟩

/-- The ambient tangent hyperplane `(d ι_x)(T_x M) ≤ T_{ι(x)} M'` at `x : M`. -/
def tangentSubspace (x : M) : Submodule ℝ (TangentSpace I' (L.immersion x)) :=
  LinearMap.range (mfderiv I I' L.immersion x).toLinearMap

/-- Defining formula for `L.tangentSubspace x`. -/
theorem tangentSubspace_def (x : M) :
    L.tangentSubspace x = LinearMap.range (mfderiv I I' L.immersion x).toLinearMap := by
  rfl

/-- The ambient null normal radical `(T_x M)^⊥ ≤ T_{ι(x)} M'` at `x : M`. -/
def normalSubspace (x : M) : Submodule ℝ (TangentSpace I' (L.immersion x)) :=
  (g' (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x)

/-- Defining formula for `L.normalSubspace x`. -/
theorem normalSubspace_def (x : M) :
    L.normalSubspace x = (g' (L.immersion x)).toBilinForm.orthogonal (L.tangentSubspace x) := by
  rfl

/-- The intrinsic radical `Rad(T_x M)` of the induced metric on `T_x M`. -/
def radicalSubspace (x : M) : Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker ((g' (L.immersion x)).toBilinForm.comp
    (mfderiv I I' L.immersion x).toLinearMap (mfderiv I I' L.immersion x).toLinearMap)

/-- Defining formula for `L.radicalSubspace x`. -/
theorem radicalSubspace_def (x : M) :
    L.radicalSubspace x =
      LinearMap.ker ((g' (L.immersion x)).toBilinForm.comp
        (mfderiv I I' L.immersion x).toLinearMap (mfderiv I I' L.immersion x).toLinearMap) := by
  rfl

/-- `L.radicalSubspace x` is the kernel of `(L.inducedMetric x).toBilinForm`. -/
theorem radicalSubspace_eq_ker_inducedMetric (x : M) :
    L.radicalSubspace x = LinearMap.ker (L.inducedMetric x).toBilinForm := by
  rfl

/-- Pushing the intrinsic radical `L.radicalSubspace x` forward along `mfderiv` yields the ambient
normal radical `L.normalSubspace x`. -/
theorem map_radicalSubspace (x : M) :
    (L.radicalSubspace x).map (mfderiv I I' L.immersion x).toLinearMap = L.normalSubspace x := by
  ext η
  simp only [Submodule.mem_map, radicalSubspace_def, LinearMap.mem_ker, normalSubspace_def,
    LinearMap.BilinForm.mem_orthogonal_iff, tangentSubspace_def, LinearMap.mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩ _ ⟨v, rfl⟩
    have huv : g' (L.immersion x) (mfderiv I I' L.immersion x u)
        (mfderiv I I' L.immersion x v) = 0 := congr($hu v)
    exact (g'.apply_comm (L.immersion x) _ _).trans huv
  · intro hη
    obtain ⟨u, rfl⟩ := L.normal_le_tangent x hη
    refine ⟨u, ?_, rfl⟩
    ext v
    simpa [g'.apply_comm (L.immersion x)] using hη _ ⟨v, rfl⟩

/-- The ambient screen subspace `(d ι_x)(S(T_x M)) ≤ T_{ι(x)} M'` at `x : M`. -/
def ambientScreenSubspace (x : M) : Submodule ℝ (TangentSpace I' (L.immersion x)) :=
  (L.screen x).map (mfderiv I I' L.immersion x).toLinearMap

/-- Defining formula for `L.ambientScreenSubspace x`. -/
theorem ambientScreenSubspace_def (x : M) :
    L.ambientScreenSubspace x = (L.screen x).map (mfderiv I I' L.immersion x).toLinearMap := by
  rfl

/-- The one-dimensional **lightlike transversal fibre** $\mathrm{tr}(T_x M) \le T_{\iota(x)} M'$
at `x : M`. -/
def transversalSubspace (x : M) : Submodule ℝ (TangentSpace I' (L.immersion x)) :=
  (g' (L.immersion x)).toBilinForm.lightlikeTransversalSubspace
    (L.tangentSubspace x) (L.ambientScreenSubspace x)

/-- Defining formula for `L.transversalSubspace x`. -/
theorem transversalSubspace_def (x : M) :
    L.transversalSubspace x =
      (g' (L.immersion x)).toBilinForm.lightlikeTransversalSubspace
        (L.tangentSubspace x) (L.ambientScreenSubspace x) := by
  rfl

/-- Quadratic equivalence between the induced metric restricted to `L.screen x` and the ambient
metric restricted to `L.ambientScreenSubspace x`. -/
private theorem equivalent_screen_quadraticMap (x : M) :
    QuadraticMap.Equivalent
      (((L.inducedMetric x).toBilinForm.restrict (L.screen x)).toQuadraticMap)
      (((g' (L.immersion x)).toBilinForm.restrict (L.ambientScreenSubspace x)).toQuadraticMap) :=
  ⟨{
    toLinearEquiv :=
      Submodule.equivMapOfInjective (mfderiv I I' L.immersion x).toLinearMap
        (L.injective_mfderiv x) (L.screen x)
    map_app' := fun _ ↦ rfl }⟩

end General

section FiniteDimensional

variable [FiniteDimensional ℝ E']
  {I : ModelWithCorners ℝ E H_M} {I' : ModelWithCorners ℝ E' H_M'}
  [IsManifold I' ∞ M'] {g' : ContMDiffNondegenerateMetric (I := I') (M := M')}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M]
  (L : LightlikeHypersurface I I' g' M)

/-- At every point `x : M`, `L.tangentSubspace x` is a lightlike hyperplane of
`(T_{ι(x)} M', g'_{ι(x)})`. -/
theorem isLightlikeHyperplane (x : M) :
    (g' (L.immersion x)).toBilinForm.IsLightlikeHyperplane (L.tangentSubspace x) := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have eM := (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have eM' := (trivializationAt E' (TangentSpace I') (L.immersion x)).continuousLinearEquivAt ℝ
    (L.immersion x) (mem_baseSet_trivializationAt E' (TangentSpace I') (L.immersion x))
  refine ⟨g'.symm (L.immersion x), g'.nondegenerate (L.immersion x), ?_, L.normal_le_tangent x⟩
  rw [tangentSubspace_def, LinearMap.finrank_range_of_inj (L.injective_mfderiv x),
    eM.toLinearEquiv.finrank_eq, eM'.toLinearEquiv.finrank_eq]
  exact L.codim_one

include L in
/-- Whenever `L` has a point `x : M`, the manifold dimension `finrank ℝ E` is at least `1`. -/
theorem one_le_finrank_of_point (x : M) : 1 ≤ Module.finrank ℝ E := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  have eM := (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have h1 := (L.isLightlikeHyperplane x).one_le_finrank
  rwa [tangentSubspace_def, LinearMap.finrank_range_of_inj (L.injective_mfderiv x),
    eM.toLinearEquiv.finrank_eq] at h1

/-- At every point `x : M`, `L.ambientScreenSubspace x` is a screen subspace for the lightlike
hyperplane `L.tangentSubspace x`. -/
theorem isScreenSubspace (x : M) :
    (g' (L.immersion x)).toBilinForm.IsScreenSubspace
      (L.tangentSubspace x) (L.ambientScreenSubspace x) := by
  let df := (mfderiv I I' L.immersion x).toLinearMap
  have hdf : Function.Injective df := L.injective_mfderiv x
  have hcompl := L.isCompl_screen_radical x
  refine ⟨L.isLightlikeHyperplane x, ?_, ?_, ?_⟩
  · rintro _ ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩
  · rw [← L.normalSubspace_def, ← L.map_radicalSubspace x, ambientScreenSubspace_def,
      Submodule.disjoint_def]
    rintro _ ⟨u, huS, rfl⟩ ⟨v, hvR, huv⟩
    obtain rfl : v = u := hdf huv
    have hv0 : v = 0 := Submodule.disjoint_def.mp hcompl.disjoint v huS hvR
    simp [hv0]
  · rw [← L.normalSubspace_def, ← L.map_radicalSubspace x, ambientScreenSubspace_def,
      ← Submodule.map_sup, radicalSubspace_def, hcompl.sup_eq_top, Submodule.map_top,
      tangentSubspace_def]

/-- The canonical **lightlike transversal vector** $N \in \mathrm{tr}(T_x M)$ associated to a
normal vector `ξ ∈ L.normalSubspace x` at `x : M`. -/
def transversalVec (x : M) (ξ : TangentSpace I' (L.immersion x)) :
    TangentSpace I' (L.immersion x) :=
  let _ := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  (L.isScreenSubspace x).lightlikeTransversalVec ξ

/-- Defining formula for `L.transversalVec x ξ`. -/
theorem transversalVec_def (x : M) (ξ : TangentSpace I' (L.immersion x)) :
    let _ := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
    L.transversalVec x ξ = (L.isScreenSubspace x).lightlikeTransversalVec ξ := by
  rfl

/-- At every point `x : M`, the positive inertia index of the ambient metric equals that of the
induced screen metric plus `1`. -/
theorem signature_fst_eq (x : M) :
    (g'.signature (L.immersion x)).1 =
      sigPos (((L.inducedMetric x).toBilinForm.restrict (L.screen x)).toQuadraticMap) + 1 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rw [ContMDiffNondegenerateMetric.signature_fst, (L.isScreenSubspace x).sigPos_toQuadraticMap,
    (L.equivalent_screen_quadraticMap x).sigPos_eq]

/-- At every point `x : M`, the negative inertia index of the ambient metric equals that of the
induced screen metric plus `1`. -/
theorem signature_snd_eq (x : M) :
    (g'.signature (L.immersion x)).2 =
      sigNeg (((L.inducedMetric x).toBilinForm.restrict (L.screen x)).toQuadraticMap) + 1 := by
  have := VectorBundle.finiteDimensional ℝ E' (TangentSpace I') (L.immersion x)
  rw [ContMDiffNondegenerateMetric.signature_snd, (L.isScreenSubspace x).sigNeg_toQuadraticMap,
    (L.equivalent_screen_quadraticMap x).sigNeg_eq]

/-- A smooth manifold admitting a nonempty lightlike hypersurface has strictly indefinite ambient
metric (`0 < sigPos` and `0 < sigNeg`) at every point of the hypersurface. -/
theorem pos_signature_fst_and_snd (x : M) :
    0 < (g'.signature (L.immersion x)).1 ∧ 0 < (g'.signature (L.immersion x)).2 := by
  rw [L.signature_fst_eq x, L.signature_snd_eq x]
  exact ⟨Nat.succ_pos _, Nat.succ_pos _⟩

end FiniteDimensional

end LightlikeHypersurface

end LightlikeHypersurface

/-! ### 5. Canonical Linear Null-Hyperplane Constructor -/

section OfHyperplane

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Manifold differential of a submodule's continuous linear inclusion `H.subtypeL` on model
spaces, typed directly between `TangentSpace` fibres. -/
private theorem mfderiv_subtypeL_eq (H : Submodule ℝ E') (y : H) :
    mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E') H.subtypeL y =
      (H.subtypeL : TangentSpace 𝓘(ℝ, H) y →L[ℝ] TangentSpace 𝓘(ℝ, E') (H.subtypeL y)) := by
  rw [mfderiv_eq_fderiv, H.subtypeL.fderiv]
  rfl

variable [FiniteDimensional ℝ E']

/-- **Canonical Linear Lightlike-Hyperplane Constructor.**
Given a smooth nondegenerate metric `g'` on a finite-dimensional real normed space `E'`, a linear
subspace `H : Submodule ℝ E'`, and a subspace `S₀ : Submodule ℝ H` such that `S₀.map H.subtype` is
a screen subspace for `H` under `g' y` at every `y : H`, the linear inclusion `H.subtypeL : H → E'`
equipped with the constant distribution `fun _ ↦ S₀` forms a smooth `LightlikeHypersurface`. -/
def LightlikeHypersurface.ofHyperplane
    (g' : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E')) (M := E'))
    (H : Submodule ℝ E') (S₀ : Submodule ℝ H)
    (hScreen : ∀ y : H, (g' y).toBilinForm.IsScreenSubspace H (S₀.map H.subtype)) :
    LightlikeHypersurface 𝓘(ℝ, H) 𝓘(ℝ, E') g' H where
  immersion := H.subtypeL
  isImmersion :=
    (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
      H.injective_subtype).isImmersion
  codim_one := (hScreen 0).isLightlikeHyperplane.finrank_add_one
  normal_le_tangent y := by
    have hrange : LinearMap.range (mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E') H.subtypeL y).toLinearMap =
        (H : Submodule ℝ (TangentSpace 𝓘(ℝ, E') (H.subtypeL y))) := by
      rw [mfderiv_subtypeL_eq H y]
      exact H.range_subtype
    rw [hrange]
    exact (hScreen y).isLightlikeHyperplane.orthogonal_le
  screen _ := S₀
  isContMDiffDistribution_screen := by
    have h1 : Module.finrank ℝ (S₀.map H.subtype) + 1 = Module.finrank ℝ H :=
      (hScreen 0).finrank_add_one_eq_hyperplane
    have hmap : Module.finrank ℝ (S₀.map H.subtype) = Module.finrank ℝ S₀ :=
      (Submodule.equivMapOfInjective H.subtype H.injective_subtype S₀).symm.finrank_eq
    have hrank : Module.finrank ℝ S₀ = Module.finrank ℝ H - 1 := by omega
    rw [← hrank]
    exact TauCeti.isContMDiffDistribution_const S₀
  isCompl_screen_radical y := by
    rw [mfderiv_subtypeL_eq H y]
    let B : LinearMap.BilinForm ℝ E' := (g' y).toBilinForm
    have hSy : B.IsScreenSubspace H (S₀.map H.subtype) := hScreen y
    have hSymm : B.IsSymm := hSy.isLightlikeHyperplane.isSymm
    let R₀ : Submodule ℝ H := LinearMap.ker (B.comp H.subtype H.subtype)
    have hCompl : IsCompl S₀ R₀ := by
      refine ⟨?_, codisjoint_iff.mpr ?_⟩
      · rw [Submodule.disjoint_def]
        intro u huS huR
        have huO : (u : E') ∈ B.orthogonal H := by
          rw [LinearMap.BilinForm.mem_orthogonal_iff]
          intro w hw
          have h0 : B u w = 0 := LinearMap.congr_fun huR ⟨w, hw⟩
          exact hSymm.isRefl.eq_zero h0
        have hu0 : (u : E') = 0 :=
          Submodule.disjoint_def.mp hSy.disjoint (u : E') (Submodule.mem_map_of_mem huS) huO
        exact Subtype.ext hu0
      · rw [eq_top_iff]
        intro u _
        have huH : (u : E') ∈ S₀.map H.subtype ⊔ B.orthogonal H :=
          hSy.sup_eq.symm ▸ u.property
        obtain ⟨_, ⟨s, hs, rfl⟩, b, hb, hsb⟩ := Submodule.mem_sup.mp huH
        have hbH : b ∈ H := hSy.isLightlikeHyperplane.orthogonal_le hb
        let r : H := ⟨b, hbH⟩
        have hrR : r ∈ R₀ := by
          ext w
          exact hSymm.isRefl.eq_zero (LinearMap.BilinForm.mem_orthogonal_iff.mp hb w w.property)
        have husr : u = s + r := H.injective_subtype hsb.symm
        rw [husr]
        exact Submodule.add_mem_sup hs hrR
    exact hCompl

@[simp]
theorem LightlikeHypersurface.ofHyperplane_immersion
    (g' : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E')) (M := E'))
    (H : Submodule ℝ E') (S₀ : Submodule ℝ H)
    (hScreen : ∀ y : H, (g' y).toBilinForm.IsScreenSubspace H (S₀.map H.subtype)) :
    (ofHyperplane g' H S₀ hScreen).immersion = H.subtypeL := by
  rfl

@[simp]
theorem LightlikeHypersurface.mfderiv_ofHyperplane_immersion
    (g' : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E')) (M := E'))
    (H : Submodule ℝ E') (S₀ : Submodule ℝ H)
    (hScreen : ∀ y : H, (g' y).toBilinForm.IsScreenSubspace H (S₀.map H.subtype)) (y : H) :
    mfderiv 𝓘(ℝ, H) 𝓘(ℝ, E') (ofHyperplane g' H S₀ hScreen).immersion y =
      (H.subtypeL :
        TangentSpace 𝓘(ℝ, H) y →L[ℝ]
          TangentSpace 𝓘(ℝ, E') ((ofHyperplane g' H S₀ hScreen).immersion y)) := by
  rw [ofHyperplane_immersion]
  exact mfderiv_subtypeL_eq H y

@[simp]
theorem LightlikeHypersurface.ofHyperplane_screen
    (g' : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E')) (M := E'))
    (H : Submodule ℝ E') (S₀ : Submodule ℝ H)
    (hScreen : ∀ y : H, (g' y).toBilinForm.IsScreenSubspace H (S₀.map H.subtype)) (y : H) :
    (ofHyperplane g' H S₀ hScreen).screen y =
      (S₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, H) y)) := by
  rfl

@[simp]
theorem LightlikeHypersurface.ofHyperplane_tangentSubspace
    (g' : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E')) (M := E'))
    (H : Submodule ℝ E') (S₀ : Submodule ℝ H)
    (hScreen : ∀ y : H, (g' y).toBilinForm.IsScreenSubspace H (S₀.map H.subtype)) (y : H) :
    (ofHyperplane g' H S₀ hScreen).tangentSubspace y =
      (H : Submodule ℝ (TangentSpace 𝓘(ℝ, E') ((ofHyperplane g' H S₀ hScreen).immersion y))) := by
  rw [tangentSubspace_def, mfderiv_ofHyperplane_immersion]
  exact H.range_subtype

@[simp]
theorem LightlikeHypersurface.ofHyperplane_normalSubspace
    (g' : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E')) (M := E'))
    (H : Submodule ℝ E') (S₀ : Submodule ℝ H)
    (hScreen : ∀ y : H, (g' y).toBilinForm.IsScreenSubspace H (S₀.map H.subtype)) (y : H) :
    (ofHyperplane g' H S₀ hScreen).normalSubspace y =
      ((g' y).toBilinForm.orthogonal H :
        Submodule ℝ (TangentSpace 𝓘(ℝ, E') ((ofHyperplane g' H S₀ hScreen).immersion y))) := by
  rw [normalSubspace_def, ofHyperplane_tangentSubspace]
  rfl

@[simp]
theorem LightlikeHypersurface.ofHyperplane_ambientScreenSubspace
    (g' : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E')) (M := E'))
    (H : Submodule ℝ E') (S₀ : Submodule ℝ H)
    (hScreen : ∀ y : H, (g' y).toBilinForm.IsScreenSubspace H (S₀.map H.subtype)) (y : H) :
    (ofHyperplane g' H S₀ hScreen).ambientScreenSubspace y =
      (S₀.map H.subtype :
        Submodule ℝ (TangentSpace 𝓘(ℝ, E') ((ofHyperplane g' H S₀ hScreen).immersion y))) := by
  rw [ambientScreenSubspace_def, ofHyperplane_screen, mfderiv_ofHyperplane_immersion]
  rfl

end OfHyperplane

end PseudoRiemannian

end
