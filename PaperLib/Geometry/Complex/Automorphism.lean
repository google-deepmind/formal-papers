module

public import Mathlib.Algebra.Lie.Basic
public import TauCeti.Geometry.Diffeomorphism.Inversion
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Group
public import TauCeti.Topology.Algebra.Group.Connected

import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Holomorphic Automorphisms and Infinitesimal Symmetries

Automorphism groups, identity-component factorization, real-holomorphic vector-field Lie algebras,
and Riemannian isometry embeddings of complex and almost complex manifolds.

## Main definitions

- `PaperLib.Diffeomorph.toRealDiffHom`: real scalar-restriction group homomorphism from
  biholomorphisms to real smooth self-diffeomorphisms.
- `PaperLib.Diffeomorph.pseudoholomorphicSubgroup`, `PaperLib.Diffeomorph.ofIsPseudoholomorphic`,
  `PaperLib.Diffeomorph.toPseudoholomorphicMulEquiv`: $J_M$-pseudoholomorphic subgroup and group
  isomorphism with the biholomorphism group.
- `PaperLib.Diffeomorph.identityComponent`, `PaperLib.Diffeomorph.factorThroughIdentityComponent`:
  connected identity component $\mathrm{Aut}_0(M)$ in the weak Whitney topology and factorization
  of continuous homomorphisms from connected topological groups.
- `PaperLib.ContMDiffSection.mlieBracket`, `PaperLib.SmoothAlmostComplexStructure.applyField`,
  `PaperLib.SmoothAlmostComplexStructure.IsRealHolomorphicField`,
  `PaperLib.SmoothAlmostComplexStructure.realHolomorphicFields`,
  `PaperLib.SmoothAlmostComplexStructure.realHolomorphicFieldsModuleComplex`,
  `PaperLib.SmoothAlmostComplexStructure.realHolomorphicFieldsLieAlgebraComplex`: real-holomorphic
  smooth vector fields and their complex Lie algebra structure when $N_J = 0$.
- `PaperLib.Diffeomorph.autIsometrySubgroup`, `PaperLib.Diffeomorph.toIsomHom`,
  `PaperLib.Diffeomorph.autToIsomHom`: metric-preserving biholomorphism subgroup and injective
  homomorphisms into `TauCeti.Isom 𝓘(ℝ, E) M`.

## Main results

- `PaperLib.Geometry.Complex.isPseudoholomorphic_diffeomorph_symm`,
  `PaperLib.Diffeomorph.toRealDiffHom_injective`,
  `PaperLib.Diffeomorph.existsUnique_toRealDiffHom_eq`,
  `PaperLib.Diffeomorph.exists_toRealDiffHom_eq_iff`: $J_M$-pseudoholomorphic characterization of
  biholomorphisms.
- `PaperLib.Diffeomorph.isClosed_identityComponent`,
  `PaperLib.Diffeomorph.instNormalIdentityComponent`,
  `PaperLib.Diffeomorph.existsUnique_factorThroughIdentityComponent`,
  `PaperLib.Complex.connectedSpace_units`,
  `PaperLib.Diffeomorph.existsUnique_factorThroughIdentityComponent_complexUnits`,
  `PaperLib.Diffeomorph.apply_eq_one_of_identityComponent_eq_bot`: closedness, normality, and
  factorization through $\mathrm{Aut}_0(M)$.
- `PaperLib.SmoothAlmostComplexStructure.IsRealHolomorphicField.mlieBracket`,
  `PaperLib.SmoothAlmostComplexStructure.IsRealHolomorphicField.mlieBracket_applyField_self`,
  `PaperLib.SmoothAlmostComplexStructure.isRealHolomorphicField_applyField_iff`,
  `PaperLib.SmoothAlmostComplexStructure.instModuleComplexRealHolomorphicFields`,
  `PaperLib.SmoothAlmostComplexStructure.instLieAlgebraComplexRealHolomorphicFields`: Lie-algebra
  closure and $\mathbb{C}$-linearity under integrability $N_J = 0$.
- `PaperLib.Diffeomorph.fundamentalForm_alternating`,
  `PaperLib.Diffeomorph.preserves_inner_iff_preserves_fundamentalForm`,
  `PaperLib.Diffeomorph.toIsomHom_injective`, `PaperLib.Diffeomorph.autToIsomHom_injective`:
  metric/fundamental-form equivalence and embeddings into the Riemannian isometry group.

## References

- S. Bochner and D. Montgomery, *Groups on Analytic Manifolds*, Annals of Mathematics 48 (1947),
  659–669, doi:10.2307/1969133.
- A. Lichnerowicz, *Géométrie des groupes de transformations*, Dunod, Paris, 1958.
- S. Kobayashi, *Transformation Groups in Differential Geometry*, Springer, 1972,
  doi:10.1007/978-3-642-61981-6.
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, John Wiley & Sons, 1996.
- D. Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, doi:10.1007/b137952.
-/
public section

open Bundle Function Set Topology VectorField
open scoped Bundle ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace PaperLib.Geometry.Complex
section InversePseudoholomorphic

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- If a smooth self-diffeomorphism $\psi$ of an almost complex manifold $(M, J)$ is
$J$-pseudoholomorphic, then its inverse $\psi^{-1}$ is also $J$-pseudoholomorphic. -/
theorem isPseudoholomorphic_diffeomorph_symm {J : SmoothAlmostComplexStructure I M}
    {ψ : M ≃ₘ^∞⟮I, I⟯ M} (hψ : IsPseudoholomorphic J J ψ) : IsPseudoholomorphic J J ψ.symm := by
  rw [isPseudoholomorphic_iff]; intro y
  have hcomp : (ψ : M → M) ∘ ψ.symm = id := funext ψ.apply_symm_apply
  have hid : IsPseudoholomorphicAt J J ((ψ : M → M) ∘ ψ.symm) y :=
    hcomp ▸ isPseudoholomorphicAt_id J y
  have hinj :=
    LeftInverse.injective (_root_.Diffeomorph.mfderiv_symm_apply_mfderiv_apply ψ (by simp)
      (ψ.symm y))
  exact hid.of_comp (hψ.isPseudoholomorphicAt (ψ.symm y)) hinj
    (ψ.symm.mdifferentiable (by simp) y)

end InversePseudoholomorphic
end PaperLib.Geometry.Complex

namespace PaperLib.Diffeomorph
section RealRestriction

open _root_.Diffeomorph

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Restricting scalars from $\mathbb{C}$ to $\mathbb{R}$ as a group homomorphism from
`M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M` to `M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M`. -/
def toRealDiffHom : (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) →* (M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) where
  toFun Φ :=
    { toEquiv := Φ.toEquiv
      contMDiff_toFun := by
        simpa only [modelWithCornersSelf_restrictScalars] using Φ.contMDiff_toFun.restrictScalars ℝ
      contMDiff_invFun := by
        simpa only [modelWithCornersSelf_restrictScalars] using
          Φ.contMDiff_invFun.restrictScalars ℝ }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Coercion of `PaperLib.Diffeomorph.toRealDiffHom` to a function agrees with `Φ`. -/
@[simp, grind =] theorem coe_toRealDiffHom (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    ⇑(toRealDiffHom Φ) = ⇑Φ := by rfl

/-- Pointwise evaluation of `PaperLib.Diffeomorph.toRealDiffHom`. -/
@[grind =] theorem toRealDiffHom_apply (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) :
    toRealDiffHom Φ x = Φ x := by rfl

/-- Underlying-equivalence characterization of `PaperLib.Diffeomorph.toRealDiffHom`. -/
@[simp, grind =] theorem toRealDiffHom_toEquiv (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    (toRealDiffHom Φ).toEquiv = Φ.toEquiv := by rfl

/-- Inverse of a real-restricted biholomorphism equals the restriction of its inverse. -/
@[simp, grind =] theorem toRealDiffHom_symm (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    (toRealDiffHom Φ).symm = toRealDiffHom Φ.symm := by rfl

/-- The real scalar-restriction homomorphism on biholomorphisms is injective. -/
theorem toRealDiffHom_injective :
    Injective (toRealDiffHom : (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) → (M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)) :=
  fun _ _ h ↦ _root_.Diffeomorph.ext fun x ↦ DFunLike.congr_fun h x

end RealRestriction

section PseudoholomorphicSubgroup

open _root_.Diffeomorph

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The subgroup of $J$-pseudoholomorphic smooth self-diffeomorphisms of $(M, J)$. -/
def pseudoholomorphicSubgroup (J : TauCeti.SmoothAlmostComplexStructure I M) :
    Subgroup (M ≃ₘ^∞⟮I, I⟯ M) where
  carrier := {ψ : M ≃ₘ^∞⟮I, I⟯ M | TauCeti.IsPseudoholomorphic J J ψ}
  one_mem' := TauCeti.isPseudoholomorphic_id J
  mul_mem' hφ hψ := hφ.comp hψ
  inv_mem' hψ := PaperLib.Geometry.Complex.isPseudoholomorphic_diffeomorph_symm hψ

/-- Carrier-set characterization of `PaperLib.Diffeomorph.pseudoholomorphicSubgroup`. -/
theorem pseudoholomorphicSubgroup_def (J : TauCeti.SmoothAlmostComplexStructure I M) :
    (pseudoholomorphicSubgroup J : Set (M ≃ₘ^∞⟮I, I⟯ M)) =
      {ψ : M ≃ₘ^∞⟮I, I⟯ M | TauCeti.IsPseudoholomorphic J J ψ} := by rfl

/-- Membership characterization for `PaperLib.Diffeomorph.pseudoholomorphicSubgroup`. -/
@[simp, grind =] theorem mem_pseudoholomorphicSubgroup_iff
    {J : TauCeti.SmoothAlmostComplexStructure I M} {ψ : M ≃ₘ^∞⟮I, I⟯ M} :
    ψ ∈ pseudoholomorphicSubgroup J ↔ TauCeti.IsPseudoholomorphic J J ψ := Iff.rfl

end PseudoholomorphicSubgroup

section PseudoholomorphicCharacterization

open _root_.Diffeomorph TauCeti TauCeti.SmoothAlmostComplexStructure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Every biholomorphism of a complex manifold $M$ is $J_M$-pseudoholomorphic. -/
theorem isPseudoholomorphic_ofComplexManifold (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) Φ :=
  TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr (Φ.mdifferentiable (by simp))

/-- The underlying real smooth diffeomorphism `toRealDiffHom Φ` is $J_M$-pseudoholomorphic. -/
theorem isPseudoholomorphic_toRealDiffHom (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) (toRealDiffHom Φ) :=
  isPseudoholomorphic_ofComplexManifold Φ

/-- The real manifold differential of any biholomorphism intertwines `ofComplexManifold E M`. -/
theorem mfderiv_ofComplexManifold_commute (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (ofComplexManifold E M x v) =
      ofComplexManifold E M (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v) :=
  ((isPseudoholomorphic_ofComplexManifold Φ).isPseudoholomorphicAt x).mfderiv_apply_commute v

section FiniteDimensional

variable [FiniteDimensional ℂ E]

/-- Lift a $J_M$-pseudoholomorphic real smooth self-diffeomorphism $\psi$ of $M_{\mathbb{R}}$ to a
biholomorphism of $M$, using Cauchy-integral analyticity in finite complex dimension. -/
def ofIsPseudoholomorphic (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hψ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) ψ) :
    M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M where
  toEquiv := ψ.toEquiv
  contMDiff_toFun := by
    have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
    rw [_root_.Diffeomorph.coe_toEquiv]
    exact (TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mp hψ).contMDiff
  contMDiff_invFun := by
    have : IsManifold 𝓘(ℂ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
    rw [← _root_.Diffeomorph.symm_toEquiv, _root_.Diffeomorph.coe_toEquiv]
    exact (TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mp
      (PaperLib.Geometry.Complex.isPseudoholomorphic_diffeomorph_symm hψ)).contMDiff

/-- Underlying-equivalence characterization of `PaperLib.Diffeomorph.ofIsPseudoholomorphic`. -/
theorem ofIsPseudoholomorphic_def (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hψ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) ψ) :
    (ofIsPseudoholomorphic ψ hψ).toEquiv = ψ.toEquiv := by rfl

/-- Coercion of `PaperLib.Diffeomorph.ofIsPseudoholomorphic` to a function agrees with `ψ`. -/
@[simp, grind =] theorem coe_ofIsPseudoholomorphic (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hψ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) ψ) :
    ⇑(ofIsPseudoholomorphic ψ hψ) = ⇑ψ := by rfl

/-- Pointwise evaluation of `PaperLib.Diffeomorph.ofIsPseudoholomorphic`. -/
@[grind =] theorem ofIsPseudoholomorphic_apply (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hψ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) ψ) (x : M) :
    ofIsPseudoholomorphic ψ hψ x = ψ x := by rfl

/-- Coercion of the inverse of `PaperLib.Diffeomorph.ofIsPseudoholomorphic` agrees with
`ψ.symm`. -/
@[simp, grind =] theorem coe_ofIsPseudoholomorphic_symm (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hψ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) ψ) :
    ⇑(ofIsPseudoholomorphic ψ hψ).symm = ⇑ψ.symm := by rfl

/-- Pointwise evaluation of the inverse of `PaperLib.Diffeomorph.ofIsPseudoholomorphic`. -/
@[grind =] theorem ofIsPseudoholomorphic_symm_apply (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hψ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) ψ) (x : M) :
    (ofIsPseudoholomorphic ψ hψ).symm x = ψ.symm x := by rfl

/-- Real scalar restriction of `ofIsPseudoholomorphic ψ hψ` recovers `ψ`. -/
@[simp, grind =] theorem toRealDiffHom_ofIsPseudoholomorphic (ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hψ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) ψ) :
    toRealDiffHom (ofIsPseudoholomorphic ψ hψ) = ψ := _root_.Diffeomorph.ext fun _ ↦ rfl

/-- Lifting the real scalar restriction of a biholomorphism `Φ` recovers `Φ`. -/
@[simp, grind =] theorem ofIsPseudoholomorphic_toRealDiffHom (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    ofIsPseudoholomorphic (toRealDiffHom Φ) (isPseudoholomorphic_toRealDiffHom Φ) = Φ :=
  _root_.Diffeomorph.ext fun _ ↦ rfl

/-- For every $J_M$-pseudoholomorphic real smooth self-diffeomorphism $\psi$ of $M_{\mathbb{R}}$,
there exists a unique biholomorphism $\Phi$ of $M$ whose real scalar restriction equals $\psi$. -/
theorem existsUnique_toRealDiffHom_eq {ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hψ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) ψ) :
    ∃! Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M, toRealDiffHom Φ = ψ :=
  ⟨ofIsPseudoholomorphic ψ hψ, toRealDiffHom_ofIsPseudoholomorphic ψ hψ, fun _ hΦ ↦
    toRealDiffHom_injective (hΦ.trans (toRealDiffHom_ofIsPseudoholomorphic ψ hψ).symm)⟩

/-- A real smooth self-diffeomorphism $\psi$ of $M_{\mathbb{R}}$ lies in the image of
`toRealDiffHom` if and only if $\psi$ is $J_M$-pseudoholomorphic. -/
theorem exists_toRealDiffHom_eq_iff {ψ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} :
    (∃ Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M, toRealDiffHom Φ = ψ) ↔
      IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) ψ :=
  ⟨fun ⟨Φ, hΦ⟩ ↦ hΦ ▸ isPseudoholomorphic_toRealDiffHom Φ,
    fun hψ ↦ ⟨ofIsPseudoholomorphic ψ hψ, toRealDiffHom_ofIsPseudoholomorphic ψ hψ⟩⟩

/-- Group isomorphism between `M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M` and the subgroup of
$J_M$-pseudoholomorphic real smooth self-diffeomorphisms of $M_{\mathbb{R}}$. -/
def toPseudoholomorphicMulEquiv :
    (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) ≃* pseudoholomorphicSubgroup (ofComplexManifold E M) where
  toFun Φ := ⟨toRealDiffHom Φ, isPseudoholomorphic_toRealDiffHom Φ⟩
  invFun ψ := ofIsPseudoholomorphic ψ.val ψ.property
  left_inv Φ := ofIsPseudoholomorphic_toRealDiffHom Φ
  right_inv ψ := Subtype.ext (toRealDiffHom_ofIsPseudoholomorphic ψ.val ψ.property)
  map_mul' _ _ := rfl

/-- Underlying real diffeomorphism of `toPseudoholomorphicMulEquiv Φ`. -/
@[simp, grind =] theorem coe_toPseudoholomorphicMulEquiv_apply (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    (toPseudoholomorphicMulEquiv Φ : M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) = toRealDiffHom Φ := by rfl

/-- Inverse evaluation of `PaperLib.Diffeomorph.toPseudoholomorphicMulEquiv`. -/
@[simp, grind =] theorem toPseudoholomorphicMulEquiv_symm_apply
    (ψ : pseudoholomorphicSubgroup (ofComplexManifold E M)) :
    toPseudoholomorphicMulEquiv.symm ψ =
      ofIsPseudoholomorphic ψ.val (mem_pseudoholomorphicSubgroup_iff.mp ψ.property) := by rfl

end FiniteDimensional
end PseudoholomorphicCharacterization
end PaperLib.Diffeomorph

namespace PaperLib.Complex

/-- The multiplicative group $\mathbb{C}^\times = \mathbb{C} \setminus \{0\}$ is connected, as the
continuous image of the connected space $\mathbb{C}$ under $z \mapsto e^z$. -/
theorem connectedSpace_units : ConnectedSpace ℂˣ := by
  let f : ℂ → ℂˣ := fun z ↦ Units.mk0 (_root_.Complex.exp z) (_root_.Complex.exp_ne_zero z)
  have hf_cont : Continuous f := by
    refine Units.continuous_iff.mpr ⟨_root_.Complex.continuous_exp, ?_⟩
    have hinv : (fun z : ℂ ↦ ((f z)⁻¹ : ℂˣ).val) = fun z ↦ _root_.Complex.exp (-z) := by
      ext z; simp [f, _root_.Complex.exp_neg]
    exact hinv ▸ _root_.Complex.continuous_exp.comp continuous_neg
  have hf_surj : Surjective f := fun u ↦
    ⟨_root_.Complex.log u.val, Units.ext (_root_.Complex.exp_log u.ne_zero)⟩
  exact hf_surj.connectedSpace hf_cont

end PaperLib.Complex

namespace PaperLib.Diffeomorph
section IdentityComponent

open _root_.Diffeomorph
open scoped TauCeti.DiffeomorphWeakWhitney

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The connected identity component $\mathrm{Aut}_0(M)$ of the biholomorphism group of a compact
Hausdorff finite-dimensional complex manifold $M$ in the weak Whitney topology. -/
def identityComponent : Subgroup (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :=
  Subgroup.connectedComponentOfOne (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)

/-- Definitional characterization of `PaperLib.Diffeomorph.identityComponent`. -/
theorem identityComponent_def :
    identityComponent E M = Subgroup.connectedComponentOfOne (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) := by
  rfl

variable {E M}

/-- Underlying carrier set of `PaperLib.Diffeomorph.identityComponent`. -/
@[simp, grind =] theorem coe_identityComponent :
    (identityComponent E M : Set (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) = connectedComponent 1 := by rfl

/-- Membership characterization for `PaperLib.Diffeomorph.identityComponent`. -/
@[simp, grind =] theorem mem_identityComponent_iff {Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M} :
    Φ ∈ identityComponent E M ↔ Φ ∈ connectedComponent 1 := Iff.rfl

/-- The connected identity component $\mathrm{Aut}_0(M)$ is closed in the weak Whitney topology. -/
theorem isClosed_identityComponent :
    IsClosed (identityComponent E M : Set (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) :=
  isClosed_connectedComponent

/-- The connected identity component $\mathrm{Aut}_0(M)$ is a normal subgroup of
$\mathrm{Aut}(M)$. -/
instance instNormalIdentityComponent : (identityComponent E M).Normal :=
  Subgroup.normal_connectedComponentOfOne

section ConnectedGroupFactorization

variable {G : Type*} [Group G] [TopologicalSpace G] [ConnectedSpace G]

/-- Every continuous group homomorphism from a connected topological group $G$ into
$\mathrm{Aut}(M)$ takes values in $\mathrm{Aut}_0(M)$. -/
theorem mem_identityComponent_of_continuous
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) (hρ : Continuous ρ) (g : G) :
    ρ g ∈ identityComponent E M := by
  rw [mem_identityComponent_iff, ← map_one ρ]
  exact hρ.mapsTo_connectedComponent 1
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

/-- The range of a continuous group homomorphism from a connected topological group $G$ into
$\mathrm{Aut}(M)$ is contained in $\mathrm{Aut}_0(M)$. -/
theorem range_le_identityComponent_of_continuous
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) (hρ : Continuous ρ) :
    ρ.range ≤ identityComponent E M := by
  rintro _ ⟨g, rfl⟩; exact mem_identityComponent_of_continuous ρ hρ g

/-- Corestriction of a continuous group homomorphism $\rho : G \to \mathrm{Aut}(M)$ from a
connected topological group $G$ to $\mathrm{Aut}_0(M)$. -/
def factorThroughIdentityComponent
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) (hρ : Continuous ρ) : G →* identityComponent E M :=
  ρ.codRestrict (identityComponent E M) (mem_identityComponent_of_continuous ρ hρ)

/-- Definitional formula for `PaperLib.Diffeomorph.factorThroughIdentityComponent`. -/
theorem factorThroughIdentityComponent_def
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) (hρ : Continuous ρ) :
    factorThroughIdentityComponent ρ hρ =
      ρ.codRestrict (identityComponent E M) (mem_identityComponent_of_continuous ρ hρ) := by rfl

/-- Coercion of `factorThroughIdentityComponent ρ hρ g` to `Aut(M)` equals `ρ g`. -/
@[simp, grind =] theorem coe_factorThroughIdentityComponent_apply
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) (hρ : Continuous ρ) (g : G) :
    (factorThroughIdentityComponent ρ hρ g : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) = ρ g := by rfl

/-- Composing `factorThroughIdentityComponent ρ hρ` with the subgroup inclusion recovers `ρ`. -/
@[simp] theorem subtype_comp_factorThroughIdentityComponent
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) (hρ : Continuous ρ) :
    (identityComponent E M).subtype.comp (factorThroughIdentityComponent ρ hρ) = ρ := by rfl

/-- The factored group homomorphism `factorThroughIdentityComponent ρ hρ` is continuous. -/
theorem continuous_factorThroughIdentityComponent
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) (hρ : Continuous ρ) :
    Continuous (factorThroughIdentityComponent ρ hρ) := hρ.subtype_mk _

/-- Uniqueness of the homomorphism into $\mathrm{Aut}_0(M)$ factoring $\rho$. -/
theorem eq_factorThroughIdentityComponent
    {ρ : G →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)} (hρ : Continuous ρ) {ρ₀ : G →* identityComponent E M}
    (hcomp : (identityComponent E M).subtype.comp ρ₀ = ρ) :
    ρ₀ = factorThroughIdentityComponent ρ hρ :=
  MonoidHom.ext fun g ↦ Subtype.ext (DFunLike.congr_fun hcomp g)

/-- Every continuous group homomorphism $\rho : G \to \mathrm{Aut}(M)$ from a connected topological
group $G$ factors through a unique continuous group homomorphism $\rho_0 : G \to \mathrm{Aut}_0(M)$
satisfying $\iota_0 \circ \rho_0 = \rho$. -/
theorem existsUnique_factorThroughIdentityComponent
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) (hρ : Continuous ρ) :
    ∃! ρ₀ : G →* identityComponent E M,
      Continuous ρ₀ ∧ (identityComponent E M).subtype.comp ρ₀ = ρ :=
  ⟨factorThroughIdentityComponent ρ hρ,
    ⟨continuous_factorThroughIdentityComponent ρ hρ,
      subtype_comp_factorThroughIdentityComponent ρ hρ⟩,
    fun _ h ↦ eq_factorThroughIdentityComponent hρ h.2⟩

/-- Whenever $\mathrm{Aut}_0(M) = \perp$, every continuous group homomorphism from a connected
topological group $G$ into $\mathrm{Aut}(M)$ sends every element of $G$ to `1`. -/
theorem apply_eq_one_of_identityComponent_eq_bot (hbot : identityComponent E M = ⊥)
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) (hρ : Continuous ρ) (g : G) : ρ g = 1 := by
  have hmem := mem_identityComponent_of_continuous ρ hρ g
  rwa [hbot, Subgroup.mem_bot] at hmem

/-- Whenever $\mathrm{Aut}_0(M) = \perp$, every continuous group homomorphism from a connected
topological group $G$ into $\mathrm{Aut}(M)$ equals `1`. -/
theorem eq_one_of_identityComponent_eq_bot (hbot : identityComponent E M = ⊥)
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) (hρ : Continuous ρ) : ρ = 1 :=
  MonoidHom.ext (apply_eq_one_of_identityComponent_eq_bot hbot ρ hρ)

end ConnectedGroupFactorization

/-- Specialization of identity-component factorization to continuous multiplicative actions
$\rho : \mathbb{C}^\times \to \mathrm{Aut}(M)$ of the nonzero complex numbers. -/
theorem existsUnique_factorThroughIdentityComponent_complexUnits
    (ρ : ℂˣ →* (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) (hρ : Continuous ρ) :
    ∃! ρ₀ : ℂˣ →* identityComponent E M,
      Continuous ρ₀ ∧ (identityComponent E M).subtype.comp ρ₀ = ρ :=
  have := PaperLib.Complex.connectedSpace_units
  existsUnique_factorThroughIdentityComponent ρ hρ

end IdentityComponent
end PaperLib.Diffeomorph

namespace PaperLib.ContMDiffSection
section LieBracket

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Lie bracket of two smooth bundled vector fields on $M$, bundled as a smooth section. -/
def mlieBracket (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun := VectorField.mlieBracket I V W
  contMDiff_toFun := VectorField.contMDiff_mlieBracket V.contMDiff W.contMDiff

/-- Coercion of `PaperLib.ContMDiffSection.mlieBracket` agrees with `VectorField.mlieBracket`. -/
@[simp, grind =] theorem coe_mlieBracket (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ⇑(mlieBracket V W) = VectorField.mlieBracket I V W := by rfl

/-- Pointwise evaluation of `PaperLib.ContMDiffSection.mlieBracket`. -/
@[grind =] theorem mlieBracket_apply (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    mlieBracket V W x = VectorField.mlieBracket I V W x := by rfl

end LieBracket
end PaperLib.ContMDiffSection

namespace PaperLib.SmoothAlmostComplexStructure
open TauCeti TauCeti.SmoothAlmostComplexStructure

section ApplyAndPredicate

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

/-- Pointwise action $(J V)_x = J_x(V_x)$ of $J$ on bundled smooth vector fields. -/
def applyField (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun x := J x (V x)
  contMDiff_toFun := J.contMDiff_apply V.contMDiff

/-- Coercion of `PaperLib.SmoothAlmostComplexStructure.applyField` to a dependent function. -/
@[simp, grind =] theorem coe_applyField (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ⇑(applyField J V) = fun x ↦ J x (V x) := by rfl

/-- Pointwise evaluation of `PaperLib.SmoothAlmostComplexStructure.applyField`. -/
@[grind =] theorem applyField_apply (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    applyField J V x = J x (V x) := by rfl

/-- Action of $J$ on the zero smooth vector field is zero. -/
@[simp] theorem applyField_zero : applyField J 0 = 0 :=
  _root_.ContMDiffSection.ext fun x ↦ (J.toEndomorphism x).map_zero

/-- Action of $J$ on smooth vector fields distributes over addition. -/
@[simp] theorem applyField_add (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    applyField J (V + W) = applyField J V + applyField J W :=
  _root_.ContMDiffSection.ext fun x ↦ (J.toEndomorphism x).map_add (V x) (W x)

/-- Action of $J$ on smooth vector fields commutes with negation. -/
@[simp] theorem applyField_neg (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    applyField J (-V) = -applyField J V :=
  _root_.ContMDiffSection.ext fun x ↦ (J.toEndomorphism x).map_neg (V x)

/-- Action of $J$ on smooth vector fields distributes over subtraction. -/
@[simp] theorem applyField_sub (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    applyField J (V - W) = applyField J V - applyField J W :=
  _root_.ContMDiffSection.ext fun x ↦ (J.toEndomorphism x).map_sub (V x) (W x)

/-- Action of $J$ on smooth vector fields commutes with real scalar multiplication. -/
@[simp] theorem applyField_smul (c : ℝ) (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    applyField J (c • V) = c • applyField J V :=
  _root_.ContMDiffSection.ext fun x ↦ (J.toEndomorphism x).map_smul c (V x)

/-- Applying $J$ twice to a smooth vector field negates it: $J(J V) = -V$. -/
@[simp] theorem applyField_applyField (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    applyField J (applyField J V) = -V :=
  _root_.ContMDiffSection.ext fun x ↦ J.apply_apply x (V x)

/-- A smooth vector field $V$ is real-holomorphic if $[V, J Y] = J [V, Y]$ for every smooth vector
field $Y$. -/
def IsRealHolomorphicField (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : Prop :=
  ∀ (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M),
    VectorField.mlieBracket I V (applyField J Y) x = J x (VectorField.mlieBracket I V Y x)

/-- Definitional equality for `PaperLib.SmoothAlmostComplexStructure.IsRealHolomorphicField`. -/
theorem isRealHolomorphicField_def (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    IsRealHolomorphicField J V = (∀ (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M),
      VectorField.mlieBracket I V (applyField J Y) x =
        J x (VectorField.mlieBracket I V Y x)) := by rfl

/-- Unfolding characterization of
`PaperLib.SmoothAlmostComplexStructure.IsRealHolomorphicField`. -/
@[grind =] theorem isRealHolomorphicField_iff
    {V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} :
    IsRealHolomorphicField J V ↔ ∀ (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M),
      VectorField.mlieBracket I V (applyField J Y) x = J x (VectorField.mlieBracket I V Y x) :=
  Iff.rfl

/-- Every real-holomorphic smooth vector field $V$ commutes with $J V$: $[V, J V] = 0$. -/
theorem IsRealHolomorphicField.mlieBracket_applyField_self_eq_zero
    {J : SmoothAlmostComplexStructure I M} {V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hV : IsRealHolomorphicField J V) : VectorField.mlieBracket I V (applyField J V) = 0 := by
  ext x; rw [hV V x, VectorField.mlieBracket_self, Pi.zero_apply]
  exact (J.toEndomorphism x).map_zero

end ApplyAndPredicate

section CompleteLieStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

/-- Bundled-section characterization of `IsRealHolomorphicField`: $[V, J Y] = J [V, Y]$. -/
theorem isRealHolomorphicField_iff_mlieBracket {V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} :
    IsRealHolomorphicField J V ↔ ∀ Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      PaperLib.ContMDiffSection.mlieBracket V (applyField J Y) =
        applyField J (PaperLib.ContMDiffSection.mlieBracket V Y) :=
  ⟨fun h Y ↦ _root_.ContMDiffSection.ext (h Y), fun h Y x ↦ DFunLike.congr_fun (h Y) x⟩

/-- Bundled form of $[V, J V] = 0$ for a real-holomorphic smooth vector field $V$. -/
theorem IsRealHolomorphicField.mlieBracket_applyField_self
    {J : SmoothAlmostComplexStructure I M} {V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hV : IsRealHolomorphicField J V) :
    PaperLib.ContMDiffSection.mlieBracket V (applyField J V) = 0 :=
  _root_.ContMDiffSection.ext fun x ↦ congrFun hV.mlieBracket_applyField_self_eq_zero x

/-- The $\mathbb{R}$-linear subspace $\mathfrak{aut}_{\mathbb{R}}(M, J)$ of real-holomorphic smooth
vector fields on $(M, J)$. -/
def realHolomorphicFields : Submodule ℝ Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  carrier := {V | IsRealHolomorphicField J V}
  zero_mem' _ x := by
    simp only [_root_.ContMDiffSection.coe_zero, VectorField.mlieBracket_zero_left, Pi.zero_apply]
    exact ((J.toEndomorphism x).map_zero).symm
  add_mem' {V₁ V₂} hV₁ hV₂ Y x := by
    rw [_root_.ContMDiffSection.coe_add,
      VectorField.mlieBracket_add_left V₁.mdifferentiableAt V₂.mdifferentiableAt,
      VectorField.mlieBracket_add_left V₁.mdifferentiableAt V₂.mdifferentiableAt, hV₁ Y x, hV₂ Y x]
    exact ((J.toEndomorphism x).map_add _ _).symm
  smul_mem' c {V} hV Y x := by
    rw [_root_.ContMDiffSection.coe_smul,
      VectorField.mlieBracket_const_smul_left V.mdifferentiableAt,
      VectorField.mlieBracket_const_smul_left V.mdifferentiableAt, hV Y x]
    exact ((J.toEndomorphism x).map_smul c _).symm

/-- Carrier-set characterization of
`PaperLib.SmoothAlmostComplexStructure.realHolomorphicFields`. -/
theorem realHolomorphicFields_def :
    (realHolomorphicFields J : Set Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
      {V | IsRealHolomorphicField J V} := by rfl

/-- Membership characterization for
`PaperLib.SmoothAlmostComplexStructure.realHolomorphicFields`. -/
@[simp, grind =] theorem mem_realHolomorphicFields_iff
    {V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} :
    V ∈ realHolomorphicFields J ↔ IsRealHolomorphicField J V := Iff.rfl

/-- Real-holomorphic smooth vector fields are closed under the vector-field Lie bracket, proved via
the Jacobi (Leibniz) identity. -/
theorem IsRealHolomorphicField.mlieBracket {J : SmoothAlmostComplexStructure I M}
    {V₁ V₂ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hV₁ : IsRealHolomorphicField J V₁) (hV₂ : IsRealHolomorphicField J V₂) :
    IsRealHolomorphicField J (PaperLib.ContMDiffSection.mlieBracket V₁ V₂) := by
  have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
  intro Y x
  have hsm (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :=
    (Z.contMDiff.of_le (m := minSmoothness ℝ 2) (by simp)).contMDiffAt (x := x)
  have h₁ : VectorField.mlieBracket I (PaperLib.ContMDiffSection.mlieBracket V₁ V₂)
        (applyField J Y) x =
      VectorField.mlieBracket I V₁ (PaperLib.ContMDiffSection.mlieBracket V₂ (applyField J Y)) x -
        VectorField.mlieBracket I V₂
          (PaperLib.ContMDiffSection.mlieBracket V₁ (applyField J Y)) x :=
    eq_sub_of_add_eq
      (leibniz_identity_mlieBracket_apply (hsm V₁) (hsm V₂) (hsm (applyField J Y))).symm
  have h₂ : VectorField.mlieBracket I (PaperLib.ContMDiffSection.mlieBracket V₁ V₂) Y x =
      VectorField.mlieBracket I V₁ (PaperLib.ContMDiffSection.mlieBracket V₂ Y) x -
        VectorField.mlieBracket I V₂ (PaperLib.ContMDiffSection.mlieBracket V₁ Y) x :=
    eq_sub_of_add_eq (leibniz_identity_mlieBracket_apply (hsm V₁) (hsm V₂) (hsm Y)).symm
  rw [h₁, h₂, (isRealHolomorphicField_iff_mlieBracket J).mp hV₂ Y,
    (isRealHolomorphicField_iff_mlieBracket J).mp hV₁ Y, hV₁ _ x, hV₂ _ x]
  exact ((J.toEndomorphism x).map_sub _ _).symm

/-- Real-holomorphic vector fields form a Lie ring under the smooth vector-field Lie bracket. -/
instance instLieRingRealHolomorphicFields : LieRing (realHolomorphicFields J) where
  bracket V₁ V₂ := ⟨PaperLib.ContMDiffSection.mlieBracket V₁.val V₂.val,
    (mem_realHolomorphicFields_iff J).mpr
      (((mem_realHolomorphicFields_iff J).mp V₁.property).mlieBracket
      ((mem_realHolomorphicFields_iff J).mp V₂.property))⟩
  add_lie V₁ V₂ _ := Subtype.ext <| _root_.ContMDiffSection.ext fun _ ↦ by
    exact VectorField.mlieBracket_add_left V₁.val.mdifferentiableAt V₂.val.mdifferentiableAt
  lie_add _ W₁ W₂ := Subtype.ext <| _root_.ContMDiffSection.ext fun _ ↦ by
    exact VectorField.mlieBracket_add_right W₁.val.mdifferentiableAt W₂.val.mdifferentiableAt
  lie_self V := Subtype.ext <| _root_.ContMDiffSection.ext fun x ↦ by
    change VectorField.mlieBracket I V.val V.val x = 0; simp
  leibniz_lie U V W := Subtype.ext <| _root_.ContMDiffSection.ext fun _ ↦ by
    have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
    exact VectorField.leibniz_identity_mlieBracket_apply
      ((U.val.contMDiff.of_le (by simp)).contMDiffAt)
        ((V.val.contMDiff.of_le (by simp)).contMDiffAt)
      ((W.val.contMDiff.of_le (by simp)).contMDiffAt)

/-- Underlying smooth vector field of the Lie bracket on `realHolomorphicFields J`. -/
@[simp, grind =] theorem coe_lie_realHolomorphicFields (V₁ V₂ : realHolomorphicFields J) :
    ((⁅V₁, V₂⁆ : realHolomorphicFields J) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
      PaperLib.ContMDiffSection.mlieBracket V₁.val V₂.val := rfl

/-- Real-holomorphic smooth vector fields form a real Lie algebra. -/
instance instLieAlgebraRealRealHolomorphicFields :
    LieAlgebra ℝ (realHolomorphicFields J) where
  lie_smul c V W := Subtype.ext <| _root_.ContMDiffSection.ext fun x ↦ by
    change VectorField.mlieBracket I V.val (c • W.val) x =
      c • VectorField.mlieBracket I V.val W.val x
    exact VectorField.mlieBracket_const_smul_right W.val.mdifferentiableAt

end CompleteLieStructure

section IntegrableComplexLieAlgebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (J : SmoothAlmostComplexStructure I M)

/-- On an integrable almost complex manifold ($N_J = 0$), a smooth vector field $V$ is
real-holomorphic if and only if $J V$ is real-holomorphic. -/
theorem isRealHolomorphicField_applyField_iff (hJ : J.nijenhuis = 0)
    {V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} :
    IsRealHolomorphicField J (applyField J V) ↔ IsRealHolomorphicField J V := by
  have forward : ∀ {W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯},
      IsRealHolomorphicField J W → IsRealHolomorphicField J (applyField J W) := fun {W} hW Y x ↦ by
    have hN := J.nijenhuis_eq_zero_iff.mp hJ (X := W) (Y := Y) (x := x)
      W.mdifferentiableAt Y.mdifferentiableAt
    have hWY : J x (VectorField.mlieBracket I W (applyField J Y) x) =
        -VectorField.mlieBracket I W Y x := by rw [hW Y x, J.apply_apply]
    change VectorField.mlieBracket I (fun y ↦ J y (W y)) (fun y ↦ J y (Y y)) x =
      J x (VectorField.mlieBracket I (fun y ↦ J y (W y)) Y x)
    rw [hN]
    change VectorField.mlieBracket I W Y x +
        J x (VectorField.mlieBracket I (applyField J W) Y x) +
        J x (VectorField.mlieBracket I W (applyField J Y) x) =
      J x (VectorField.mlieBracket I (applyField J W) Y x)
    rw [hWY]; abel
  refine ⟨fun hJV ↦ ?_, forward⟩
  have hnegV : (-V) ∈ realHolomorphicFields J := by
    rw [← applyField_applyField J V, mem_realHolomorphicFields_iff]; exact forward hJV
  have hV := (realHolomorphicFields J).neg_mem hnegV
  rwa [_root_.neg_neg, mem_realHolomorphicFields_iff] at hV

/-- Restriction of $J$ to an $\mathbb{R}$-linear endomorphism of $\mathfrak{aut}_{\mathbb{R}}(M, J)$
when $J$ is integrable ($N_J = 0$). -/
def applyRealHolomorphicFields (hJ : J.nijenhuis = 0) :
    Module.End ℝ (realHolomorphicFields J) where
  toFun V := ⟨applyField J V.val, (mem_realHolomorphicFields_iff J).mpr
    ((isRealHolomorphicField_applyField_iff J hJ).mpr
      ((mem_realHolomorphicFields_iff J).mp V.property))⟩
  map_add' V₁ V₂ := Subtype.ext (applyField_add J V₁.val V₂.val)
  map_smul' c V := Subtype.ext (applyField_smul J c V.val)

/-- Underlying smooth vector field of `applyRealHolomorphicFields J hJ V`. -/
@[simp, grind =] theorem coe_applyRealHolomorphicFields (hJ : J.nijenhuis = 0)
    (V : realHolomorphicFields J) :
    (applyRealHolomorphicFields J hJ V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) =
      applyField J V.val := by rfl

/-- The restricted endomorphism `applyRealHolomorphicFields` squares to $-1$. -/
theorem applyRealHolomorphicFields_mul_self (hJ : J.nijenhuis = 0) :
    applyRealHolomorphicFields J hJ * applyRealHolomorphicFields J hJ = -1 := by
  ext V : 1; exact Subtype.ext (applyField_applyField J V.val)

/-- The $\mathbb{C}$-module structure $(a + i b) \cdot V = a V + b (J V)$ on
$\mathfrak{aut}_{\mathbb{R}}(M, J)$ when $N_J = 0$. -/
@[expose, instance_reducible] def realHolomorphicFieldsModuleComplex (hJ : J.nijenhuis = 0) :
    Module ℂ (realHolomorphicFields J) :=
  Module.compHom (realHolomorphicFields J)
    (_root_.Complex.liftAux (applyRealHolomorphicFields J hJ)
      (applyRealHolomorphicFields_mul_self J hJ)).toRingHom

/-- Explicit formula $z \cdot V = (\mathrm{Re}\, z) V + (\mathrm{Im}\, z) (J V)$. -/
theorem coe_realHolomorphicFieldsModuleComplex_smul (hJ : J.nijenhuis = 0) (z : ℂ)
    (V : realHolomorphicFields J) :
    (@SMul.smul ℂ (realHolomorphicFields J) (realHolomorphicFieldsModuleComplex J hJ).toSMul z V :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) = z.re • V.val + z.im • applyField J V.val := by
        rfl

/-- Explicit $(a + i b) \cdot V = a V + b (J V)$ formula for $a, b \in \mathbb{R}$. -/
theorem coe_realHolomorphicFieldsModuleComplex_add_I_mul_smul (hJ : J.nijenhuis = 0) (a b : ℝ)
    (V : realHolomorphicFields J) :
    (@SMul.smul ℂ (realHolomorphicFields J) (realHolomorphicFieldsModuleComplex J hJ).toSMul
        ((a : ℂ) + _root_.Complex.I * (b : ℂ)) V :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) = a • V.val + b • applyField J V.val := by
  rw [coe_realHolomorphicFieldsModuleComplex_smul J hJ]; simp

/-- The complex Lie algebra structure on $\mathfrak{aut}_{\mathbb{R}}(M, J)$ when $N_J = 0$. -/
@[expose, instance_reducible] def realHolomorphicFieldsLieAlgebraComplex (hJ : J.nijenhuis = 0) :
    LieAlgebra ℂ (realHolomorphicFields J) where
  toModule := realHolomorphicFieldsModuleComplex J hJ
  lie_smul z V₁ V₂ := Subtype.ext <| _root_.ContMDiffSection.ext fun x ↦ by
    change VectorField.mlieBracket I V₁.val (⇑(z.re • V₂.val) + ⇑(z.im • applyField J V₂.val)) x =
      z.re • VectorField.mlieBracket I V₁.val V₂.val x +
        z.im • J x (VectorField.mlieBracket I V₁.val V₂.val x)
    rw [VectorField.mlieBracket_add_right (z.re • V₂.val).mdifferentiableAt
        (z.im • applyField J V₂.val).mdifferentiableAt,
      _root_.ContMDiffSection.coe_smul, _root_.ContMDiffSection.coe_smul,
      VectorField.mlieBracket_const_smul_right V₂.val.mdifferentiableAt,
      VectorField.mlieBracket_const_smul_right (applyField J V₂.val).mdifferentiableAt,
      ((mem_realHolomorphicFields_iff J).mp V₁.property) V₂.val x]

end IntegrableComplexLieAlgebra

section ComplexManifoldLieAlgebra

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On any finite-dimensional complex manifold $M$, $V$ is real-holomorphic iff $J_M V$ is. -/
theorem isRealHolomorphicField_applyField_ofComplexManifold_iff
    {V : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯} :
    IsRealHolomorphicField (ofComplexManifold E M) (applyField (ofComplexManifold E M) V) ↔
      IsRealHolomorphicField (ofComplexManifold E M) V :=
  isRealHolomorphicField_applyField_iff (ofComplexManifold E M) nijenhuis_ofComplexManifold

/-- Canonical $\mathbb{C}$-module structure on real-holomorphic vector fields of $M$. -/
instance instModuleComplexRealHolomorphicFields :
    Module ℂ (realHolomorphicFields (ofComplexManifold E M)) :=
  realHolomorphicFieldsModuleComplex (ofComplexManifold E M) nijenhuis_ofComplexManifold

/-- Canonical $\mathbb{C}$-Lie algebra structure on real-holomorphic vector fields of $M$. -/
instance instLieAlgebraComplexRealHolomorphicFields :
    LieAlgebra ℂ (realHolomorphicFields (ofComplexManifold E M)) :=
  realHolomorphicFieldsLieAlgebraComplex (ofComplexManifold E M) nijenhuis_ofComplexManifold

end ComplexManifoldLieAlgebra
end PaperLib.SmoothAlmostComplexStructure

namespace PaperLib.Diffeomorph
section HermitianIsometry

open _root_.Diffeomorph TauCeti TauCeti.SmoothAlmostComplexStructure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

section AlternatingAndEquivalence

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- When `inner ℝ` on $M_{\mathbb{R}}$ is $J_M$-invariant, $\omega_x(u, w) = g_x((J_M)_x u, w)$ is
skew-symmetric and alternating. -/
theorem fundamentalForm_alternating
    (hJ : ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ (ofComplexManifold E M x u) (ofComplexManifold E M x w) = inner ℝ u w)
    (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ (ofComplexManifold E M x u) w = -inner ℝ (ofComplexManifold E M x w) u ∧
      inner ℝ (ofComplexManifold E M x u) u = 0 := by
  have hskew : ∀ a b : TangentSpace 𝓘(ℝ, E) x,
      inner ℝ (ofComplexManifold E M x a) b = -inner ℝ (ofComplexManifold E M x b) a := fun a b ↦ by
    have h1 := hJ x (ofComplexManifold E M x a) b
    rw [(ofComplexManifold E M).apply_apply, inner_neg_left, real_inner_comm] at h1
    exact h1.symm
  exact ⟨hskew u w, by linarith [hskew u u]⟩

/-- For every biholomorphism $\Phi \in \mathrm{Aut}(M)$, its real differential preserves $g$ iff
it preserves $\omega_x(u, w) = g_x((J_M)_x u, w)$. -/
theorem preserves_inner_iff_preserves_fundamentalForm (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    (∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w) = inner ℝ u w) ↔
    (∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ (ofComplexManifold E M (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w) = inner ℝ (ofComplexManifold E M x u) w) := by
  refine ⟨fun hg x u w ↦ ?_, fun hω x u w ↦ ?_⟩
  · rw [← mfderiv_ofComplexManifold_commute Φ x u, hg x (ofComplexManifold E M x u) w]
  · have h := hω x (-(ofComplexManifold E M x u)) w
    have hsq {y : M} (v : TangentSpace 𝓘(ℝ, E) y) :
        -ofComplexManifold E M y (ofComplexManifold E M y v) = v := by
      rw [(ofComplexManifold E M).apply_apply, _root_.neg_neg]
    have hneg_im : ofComplexManifold E M (Φ x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (-(ofComplexManifold E M x u))) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u := by
      rw [map_neg, mfderiv_ofComplexManifold_commute Φ x u]
      exact (((ofComplexManifold E M).toEndomorphism (Φ x)).map_neg _).trans (hsq _)
    have hneg_src : ofComplexManifold E M x (-(ofComplexManifold E M x u)) = u :=
      (((ofComplexManifold E M).toEndomorphism x).map_neg _).trans (hsq u)
    rwa [hneg_im, hneg_src] at h

end AlternatingAndEquivalence

variable (E M) in
/-- The subgroup $\mathrm{Aut}(M, g) \subseteq \mathrm{Aut}(M)$ of metric-preserving
biholomorphisms. -/
def autIsometrySubgroup : Subgroup (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) where
  carrier := {Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M | ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
    inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w) = inner ℝ u w}
  one_mem' _ _ _ := by rw [_root_.Diffeomorph.coe_one, mfderiv_id]; rfl
  mul_mem' {Φ₁ Φ₂} h₁ h₂ x u w := by
    have hd₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ₁ (Φ₂ x) :=
      (toRealDiffHom Φ₁).mdifferentiable (by simp) (Φ₂ x)
    have hd₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ₂ x :=
      (toRealDiffHom Φ₂).mdifferentiable (by simp) x
    rw [_root_.Diffeomorph.coe_mul, mfderiv_comp_apply x hd₁ hd₂, mfderiv_comp_apply x hd₁ hd₂]
    exact (h₁ (Φ₂ x) _ _).trans (h₂ x u w)
  inv_mem' {Φ} hΦ y u w := by
    have h := (RiemannianIsometry.mk (toRealDiffHom Φ) hΦ).symm.inner_mfderiv y u w
    rwa [RiemannianIsometry.coe_symm, toRealDiffHom_symm, coe_toRealDiffHom,
      ← _root_.Diffeomorph.coe_inv] at h

/-- Carrier-set characterization of `PaperLib.Diffeomorph.autIsometrySubgroup`. -/
theorem autIsometrySubgroup_def :
    (autIsometrySubgroup E M : Set (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)) =
      {Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M | ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
        inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w) =
          inner ℝ u w} := by rfl

/-- Membership characterization for `PaperLib.Diffeomorph.autIsometrySubgroup`. -/
@[grind =] theorem mem_autIsometrySubgroup_iff {Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M} :
    Φ ∈ autIsometrySubgroup E M ↔ ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w) = inner ℝ u w :=
  Iff.rfl

/-- Canonical group homomorphism embedding $\mathrm{Aut}(M, g)$ into
$\mathrm{Isom}(M_{\mathbb{R}}, g)$. -/
def toIsomHom : autIsometrySubgroup E M →* TauCeti.Isom 𝓘(ℝ, E) M where
  toFun Φ := { toDiffeomorph := toRealDiffHom Φ.val, inner_mfderiv' := Φ.property }
  map_one' := RiemannianIsometry.ext fun _ ↦ by
    rw [RiemannianIsometry.one_apply, ← RiemannianIsometry.coe_toDiffeomorph]; rfl
  map_mul' _ _ := RiemannianIsometry.ext fun _ ↦ by
    rw [RiemannianIsometry.mul_apply, ← RiemannianIsometry.coe_toDiffeomorph,
      ← RiemannianIsometry.coe_toDiffeomorph, ← RiemannianIsometry.coe_toDiffeomorph]; rfl

/-- Underlying real diffeomorphism of `PaperLib.Diffeomorph.toIsomHom`. -/
@[simp, grind =] theorem toDiffeomorph_toIsomHom (Φ : autIsometrySubgroup E M) :
    (toIsomHom Φ).toDiffeomorph = toRealDiffHom (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) := by rfl

/-- Coercion of `PaperLib.Diffeomorph.toIsomHom` to a function agrees with `Φ`. -/
@[simp, grind =] theorem coe_toIsomHom (Φ : autIsometrySubgroup E M) :
    ⇑(toIsomHom Φ) = ⇑(Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) := by
  rw [← RiemannianIsometry.coe_toDiffeomorph, toDiffeomorph_toIsomHom, coe_toRealDiffHom]

/-- Pointwise evaluation of `PaperLib.Diffeomorph.toIsomHom`. -/
@[grind =] theorem toIsomHom_apply (Φ : autIsometrySubgroup E M) (x : M) :
    toIsomHom Φ x = (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) x := congrFun (coe_toIsomHom Φ) x

/-- The group homomorphism `toIsomHom : autIsometrySubgroup E M →* Isom 𝓘(ℝ, E) M` is injective. -/
theorem toIsomHom_injective :
    Injective (toIsomHom : autIsometrySubgroup E M → TauCeti.Isom 𝓘(ℝ, E) M) := fun _ _ h ↦
  Subtype.ext <| _root_.Diffeomorph.ext fun x ↦ by
    have hx := DFunLike.congr_fun h x; rwa [toIsomHom_apply, toIsomHom_apply] at hx

/-- Global group homomorphism from $\mathrm{Aut}(M)$ into $\mathrm{Isom}(M_{\mathbb{R}}, g)$ when
every biholomorphism preserves the Riemannian metric. -/
def autToIsomHom
    (hg : ∀ (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w) = inner ℝ u w) :
    (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) →* TauCeti.Isom 𝓘(ℝ, E) M where
  toFun Φ := toIsomHom ⟨Φ, hg Φ⟩
  map_one' := toIsomHom.map_one
  map_mul' Φ₁ Φ₂ := toIsomHom.map_mul ⟨Φ₁, hg Φ₁⟩ ⟨Φ₂, hg Φ₂⟩

/-- Definitional formula for `PaperLib.Diffeomorph.autToIsomHom`. -/
theorem autToIsomHom_def
    (hg : ∀ (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w) = inner ℝ u w)
    (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) :
    autToIsomHom hg Φ = toIsomHom ⟨Φ, mem_autIsometrySubgroup_iff.mpr (hg Φ)⟩ := by rfl

/-- Coercion of `PaperLib.Diffeomorph.autToIsomHom` to a function agrees with `Φ`. -/
@[simp, grind =] theorem coe_autToIsomHom
    (hg : ∀ (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w) = inner ℝ u w)
    (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) : ⇑(autToIsomHom hg Φ) = ⇑Φ :=
  coe_toIsomHom ⟨Φ, mem_autIsometrySubgroup_iff.mpr (hg Φ)⟩

/-- Pointwise evaluation of `PaperLib.Diffeomorph.autToIsomHom`. -/
@[grind =] theorem autToIsomHom_apply
    (hg : ∀ (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w) = inner ℝ u w)
    (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) : autToIsomHom hg Φ x = Φ x :=
  congrFun (coe_autToIsomHom hg Φ) x

/-- Whenever every biholomorphism preserves the Riemannian metric, `autToIsomHom hg` embeds
$\mathrm{Aut}(M)$ injectively into $\mathrm{Isom}(M_{\mathbb{R}}, g)$. -/
theorem autToIsomHom_injective
    (hg : ∀ (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x w) = inner ℝ u w) :
    Injective (autToIsomHom hg) := fun _ _ h ↦
  _root_.Diffeomorph.ext fun x ↦ by
    have hx := DFunLike.congr_fun h x; rwa [autToIsomHom_apply, autToIsomHom_apply] at hx

end HermitianIsometry
end PaperLib.Diffeomorph

namespace PaperLib.Geometry.Complex
section ComplexPlaneWitnesses

open TauCeti TauCeti.SmoothAlmostComplexStructure PaperLib.Diffeomorph
  PaperLib.SmoothAlmostComplexStructure

/-- Translation $z \mapsto z + 1$ on $\mathbb{C}$ as a biholomorphism. -/
def complexAddOneBiholomorph : ℂ ≃ₘ^∞⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ℂ where
  toEquiv := Equiv.addRight (1 : ℂ)
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

/-- Pointwise evaluation of `PaperLib.Geometry.Complex.complexAddOneBiholomorph`. -/
@[simp, grind =] theorem complexAddOneBiholomorph_apply (z : ℂ) :
    complexAddOneBiholomorph z = z + 1 := by rfl

/-- Translation $z \mapsto z + 1$ is a non-identity biholomorphism of $\mathbb{C}$. -/
theorem complexAddOneBiholomorph_ne_one : complexAddOneBiholomorph ≠ 1 := fun h ↦ by
  have h0 : complexAddOneBiholomorph 0 = (1 : ℂ ≃ₘ^∞⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ℂ) 0 :=
    DFunLike.congr_fun h 0
  simp at h0

/-- Complex conjugation $z \mapsto \bar{z}$ on $\mathbb{C}$ as a real smooth self-diffeomorphism. -/
def complexConjRealDiffeomorph : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := _root_.Complex.conjCLE.toDiffeomorph

/-- Pointwise evaluation of `PaperLib.Geometry.Complex.complexConjRealDiffeomorph`. -/
@[simp, grind =] theorem complexConjRealDiffeomorph_apply (z : ℂ) :
    complexConjRealDiffeomorph z = starRingEnd ℂ z := by rfl

/-- Complex conjugation $z \mapsto \bar{z}$ is not $J_{\mathbb{C}}$-pseudoholomorphic. -/
theorem not_isPseudoholomorphic_complexConjRealDiffeomorph :
    ¬ IsPseudoholomorphic (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ ℂ)
        complexConjRealDiffeomorph := by
  rw [isPseudoholomorphic_ofComplexManifold_iff]; intro hmdiff
  have hd : DifferentiableAt ℂ (fun z : ℂ ↦ _root_.Complex.conjCLE z) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp (hmdiff 0)
  have huniq : (fderiv ℂ (fun z : ℂ ↦ _root_.Complex.conjCLE z) 0).restrictScalars ℝ =
      _root_.Complex.conjCLE.toContinuousLinearMap :=
    (hd.hasFDerivAt.restrictScalars ℝ).unique
      _root_.Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have h1 : fderiv ℂ (fun z : ℂ ↦ _root_.Complex.conjCLE z) 0 1 = 1 := by
    simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      _root_.Complex.conjCLE_apply, map_one] using DFunLike.congr_fun huniq 1
  have hI : fderiv ℂ (fun z : ℂ ↦ _root_.Complex.conjCLE z) 0 _root_.Complex.I =
      -_root_.Complex.I := by
    simpa only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      _root_.Complex.conjCLE_apply, _root_.Complex.conj_I] using
        DFunLike.congr_fun huniq _root_.Complex.I
  have hsmul := (fderiv ℂ (fun z : ℂ ↦ _root_.Complex.conjCLE z) 0).map_smul _root_.Complex.I 1
  rw [smul_eq_mul, mul_one, hI, h1, smul_eq_mul, mul_one] at hsmul
  exact _root_.Complex.I_ne_zero (by linear_combination (norm := ring) -hsmul / 2)

/-- Nontrivial positive witness for $J_M$-pseudoholomorphic real smooth self-diffeomorphisms. -/
theorem exists_nontrivial_isPseudoholomorphic_diffeomorph :
    ∃ ψ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, Nontrivial ℂ ∧ ψ ≠ 1 ∧
      IsPseudoholomorphic (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ ℂ) ψ :=
  ⟨toRealDiffHom complexAddOneBiholomorph, inferInstance,
    fun h ↦ complexAddOneBiholomorph_ne_one (toRealDiffHom_injective h),
    isPseudoholomorphic_toRealDiffHom complexAddOneBiholomorph⟩

/-- Nontrivial negative witness for $J_M$-pseudoholomorphic real smooth self-diffeomorphisms. -/
theorem exists_nontrivial_not_isPseudoholomorphic_diffeomorph :
    ∃ ψ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      Nontrivial ℂ ∧ ¬ IsPseudoholomorphic (ofComplexManifold ℂ ℂ) (ofComplexManifold ℂ ℂ) ψ :=
  ⟨complexConjRealDiffeomorph, inferInstance, not_isPseudoholomorphic_complexConjRealDiffeomorph⟩

/-- Constant smooth vector field $z \mapsto 1$ on $\mathbb{C}$. -/
def complexConstOneField : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _)⟯ where
  toFun := fun _ : ℂ ↦ (1 : ℂ)
  contMDiff_toFun :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℂ ↦ (1 : ℂ))).mpr contDiff_const

/-- Pointwise evaluation of `PaperLib.Geometry.Complex.complexConstOneField`. -/
@[simp, grind =] theorem complexConstOneField_apply (z : ℂ) :
    (complexConstOneField z : ℂ) = (1 : ℂ) := by rfl

/-- The constant vector field $z \mapsto 1$ on $\mathbb{C}$ is real-holomorphic. -/
theorem isRealHolomorphicField_complexConstOneField :
    IsRealHolomorphicField (ofComplexManifold ℂ ℂ) complexConstOneField := by
  intro Y z; let Yf : ℂ → ℂ := fun w ↦ Y w
  have hY : DifferentiableAt ℝ Yf z :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mp Y.mdifferentiableAt
  have hbr1 : (VectorField.mlieBracket 𝓘(ℝ, ℂ) complexConstOneField
      (applyField (ofComplexManifold ℂ ℂ) Y) z : ℂ) =
      fderiv ℝ (fun w : ℂ ↦ _root_.Complex.I • Yf w) z 1 := by
    have h := VectorField.mlieBracket_const_left_model_space (𝕜 := ℝ) (F := ℂ) (1 : ℂ)
      (applyField (ofComplexManifold ℂ ℂ) Y) z
    have hfun : (fun w : ℂ ↦ ((applyField (ofComplexManifold ℂ ℂ) Y) w : ℂ)) =
        fun w : ℂ ↦ _root_.Complex.I • Yf w :=
      funext fun w ↦ ofComplexManifold_apply (E := ℂ) w (Yf w)
    exact h.trans (congrArg (fun g : ℂ → ℂ ↦ fderiv ℝ g z 1) hfun)
  have hbr2 : (ofComplexManifold ℂ ℂ z
      (VectorField.mlieBracket 𝓘(ℝ, ℂ) complexConstOneField Y z) : ℂ) =
      _root_.Complex.I • fderiv ℝ Yf z 1 :=
    (ofComplexManifold_apply (E := ℂ) z _).trans (congrArg (_root_.Complex.I • ·)
      (VectorField.mlieBracket_const_left_model_space (𝕜 := ℝ) (F := ℂ) (1 : ℂ) Y z))
  have hfd : fderiv ℝ (fun w : ℂ ↦ _root_.Complex.I • Yf w) z 1 =
      _root_.Complex.I • fderiv ℝ Yf z 1 :=
    DFunLike.congr_fun (((_root_.Complex.I • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.comp z
      hY.hasFDerivAt).fderiv) 1
  exact hbr1.trans (hfd.trans hbr2.symm)

/-- Smooth anti-holomorphic vector field $z \mapsto \bar{z}$ on $\mathbb{C}$. -/
def complexConjField : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _)⟯ where
  toFun := fun z : ℂ ↦ (_root_.Complex.conjCLE z : ℂ)
  contMDiff_toFun :=
    (contMDiff_vectorSpace_iff_contDiff (V := fun z : ℂ ↦ (_root_.Complex.conjCLE z : ℂ))).mpr
      _root_.Complex.conjCLE.contDiff

/-- Pointwise evaluation of `PaperLib.Geometry.Complex.complexConjField`. -/
@[simp, grind =] theorem complexConjField_apply (z : ℂ) :
    (complexConjField z : ℂ) = starRingEnd ℂ z := by rfl

/-- The smooth vector field $z \mapsto \bar{z}$ on $\mathbb{C}$ is not real-holomorphic. -/
theorem not_isRealHolomorphicField_complexConjField :
    ¬ IsRealHolomorphicField (ofComplexManifold ℂ ℂ) complexConjField := by
  intro h; have h0 := h complexConstOneField 0
  have hbrI : (VectorField.mlieBracket 𝓘(ℝ, ℂ) complexConjField
      (applyField (ofComplexManifold ℂ ℂ) complexConstOneField) 0 : ℂ) =
      -fderiv ℝ (fun z : ℂ ↦ (_root_.Complex.conjCLE z : ℂ)) 0 _root_.Complex.I := by
    have hfun : (applyField (ofComplexManifold ℂ ℂ) complexConstOneField :
        ∀ w : ℂ, TangentSpace 𝓘(ℝ, ℂ) w) =
        (fun _ : ℂ ↦ _root_.Complex.I : ∀ w : ℂ, TangentSpace 𝓘(ℝ, ℂ) w) :=
      funext fun w ↦ (ofComplexManifold_apply (E := ℂ) w (1 : ℂ)).trans (mul_one _root_.Complex.I)
    rw [hfun]
    exact VectorField.mlieBracket_const_right_model_space (𝕜 := ℝ) (F := ℂ)
      complexConjField _root_.Complex.I 0
  have hbr1 : (ofComplexManifold ℂ ℂ 0
      (VectorField.mlieBracket 𝓘(ℝ, ℂ) complexConjField complexConstOneField 0) : ℂ) =
      _root_.Complex.I • (-fderiv ℝ (fun z : ℂ ↦ (_root_.Complex.conjCLE z : ℂ)) 0 1) :=
    (ofComplexManifold_apply (E := ℂ) 0 _).trans (congrArg (_root_.Complex.I • ·)
      (VectorField.mlieBracket_const_right_model_space (𝕜 := ℝ) (F := ℂ)
        complexConjField (1 : ℂ) 0))
  have h0' : -fderiv ℝ (fun z : ℂ ↦ (_root_.Complex.conjCLE z : ℂ)) 0 _root_.Complex.I =
      _root_.Complex.I • (-fderiv ℝ (fun z : ℂ ↦ (_root_.Complex.conjCLE z : ℂ)) 0 1) :=
    hbrI.symm.trans ((h0 : (_ : ℂ) = (_ : ℂ)).trans hbr1)
  have hd : fderiv ℝ (fun z : ℂ ↦ (_root_.Complex.conjCLE z : ℂ)) 0 =
      _root_.Complex.conjCLE.toContinuousLinearMap :=
    _root_.Complex.conjCLE.toContinuousLinearMap.fderiv
  rw [hd] at h0'
  simp only [ContinuousLinearEquiv.coe_coe, _root_.Complex.conjCLE_apply, _root_.Complex.conj_I,
    map_one, _root_.neg_neg, smul_eq_mul, mul_neg, mul_one] at h0'
  exact _root_.Complex.I_ne_zero (by linear_combination (norm := ring) h0' / 2)

/-- Nontrivial positive witness for
`PaperLib.SmoothAlmostComplexStructure.IsRealHolomorphicField`. -/
theorem exists_nontrivial_isRealHolomorphicField :
    ∃ V : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _)⟯,
      Nontrivial ℂ ∧ V ≠ 0 ∧ IsRealHolomorphicField (ofComplexManifold ℂ ℂ) V :=
  ⟨complexConstOneField, inferInstance,
    fun h ↦ one_ne_zero (α := ℂ) (DFunLike.congr_fun h (0 : ℂ)),
    isRealHolomorphicField_complexConstOneField⟩

/-- Nontrivial negative witness for
`PaperLib.SmoothAlmostComplexStructure.IsRealHolomorphicField`. -/
theorem exists_nontrivial_not_isRealHolomorphicField :
    ∃ V : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ, (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _)⟯,
      Nontrivial ℂ ∧ ¬ IsRealHolomorphicField (ofComplexManifold ℂ ℂ) V :=
  ⟨complexConjField, inferInstance, not_isRealHolomorphicField_complexConjField⟩

end ComplexPlaneWitnesses
end PaperLib.Geometry.Complex
end
