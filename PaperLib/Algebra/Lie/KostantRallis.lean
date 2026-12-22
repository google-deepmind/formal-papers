module

public import PaperLib.Algebra.Lie.Reductive
public import PaperLib.Geometry.Lie.SymmetricPair
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.Algebra.Lie.Dual
public import TauCeti.Algebra.Lie.GeneralLinear.TraceForm
public import TauCeti.Algebra.Lie.Sl2.Centralizer

import TauCeti.Algebra.CharP.Invertible
import TauCeti.Algebra.Lie.InvariantForm.Basic
import TauCeti.Algebra.Lie.Sl2.WeightMultiplicity
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Kostant–Rallis Lagrangian Subspaces, Isotropy Self-Duality, and Orbit Dimensions

Reusable Layer 3 Lie-algebraic infrastructure for involutive Lie algebras `(L, σ)` and symmetric
pairs `(L, L^σ)`, building directly on `PaperLib.Geometry.Lie.SymmetricPair`
(`LieEquiv.IsInvolutive`, `LieHom.fixedSubalgebra`, `LieEquiv.antiFixedSubmodule`,
`LieEquiv.fixedProj`, `LieEquiv.antiFixedProj`,
`LieEquiv.IsInvolutive.isCompl_fixedSubalgebra_antiFixedSubmodule`):

1. **Isotropy module and `σ`-stable submodule / quotient splittings**:
   The canonical isotropy representation `LieModule R σ.toLieHom.fixedSubalgebra
   σ.antiFixedSubmodule`, decomposition `S = (S ⊓ 𝔥) ⊔ (S ⊓ 𝔤^{-σ})` of any `σ`-stable submodule
   (`LieEquiv.IsInvolutive.submodule_eq_sup_inf_fixed_antiFixed`), and the product quotient
   equivalence `L ⧸ S ≃ₗ[R] (𝔥 ⧸ (S ⊓ 𝔥)) × (𝔤^{-σ} ⧸ (S ⊓ 𝔤^{-σ}))`
   (`LieEquiv.IsInvolutive.quotientEquivProdOfStable`).
2. **Nondegeneracy of restrictions, isotropy self-duality, and reductive normalizers**:
   Identification `B.orthogonal 𝔥 = 𝔤^{-σ}` (`LieEquiv.IsInvolutive.orthogonal_fixedSubalgebra`),
   nondegeneracy of `B.restrict 𝔥` and `B.restrict 𝔤^{-σ}`, the `𝔥`-equivariant self-duality
   isomorphism `LieEquiv.antiFixedSubmoduleEquivDual`
   (`σ.antiFixedSubmodule ≃ₗ⁅K, σ.toLieHom.fixedSubalgebra⁆ Dual K σ.antiFixedSubmodule`), and the
   characteristic-zero reductive normalizer Lie algebra splitting
   `{x : L | σ x - x ∈ center K L} = center K L ⊔ 𝔥 = center K L ⊔ (derivedSeries K L 1 ⊓ 𝔥)`.
3. **Invariant-form KKS symplectic form, Kostant–Rallis Lagrangian Theorem, and Richardson tangent
   openness**:
   Given a Lie-invariant nondegenerate bilinear form `B` on `L` and `m : L`, the linear functional
   `LinearMap.BilinForm.dualOfForm B m := B m` has coadjoint stabilizer
   `TauCeti.lieAnnihilator R L (B.dualOfForm m) = centralizerSubalgebra R m`, descending via
   `TauCeti.Algebra.Lie.Coadjoint` to the symplectic KKS form `ω_m([y], [z]) = B m ⁅y, z⁆` on
   `L ⧸ 𝔤_m`. When `B` is `σ`-invariant and `m ∈ σ.antiFixedSubmodule`, `𝔤_m` is `σ`-stable, both
   `𝔥 ⧸ 𝔥_m` and `𝔤^{-σ} ⧸ 𝔤^{-σ}_m` are totally isotropic hence Lagrangian (`dim (L ⧸ 𝔤_m) =
   2 * dim (𝔥 ⧸ 𝔥_m) = 2 * dim (𝔤^{-σ} ⧸ 𝔤^{-σ}_m)` and `dim (range (ad m)) =
   2 * dim (range (ad_𝔥 m))`), with projective/Legendrian corollaries and Richardson's Lie-level
   tangent identity `σ.antiFixedSubmodule ⊓ range (ad K L m) = range (ad_𝔥 m)`.
4. **`sl₂`-triple orbit dimension formula**:
   Using `TauCeti.Algebra.Lie.Sl2.Centralizer` and `TauCeti.finrank_eigenspace_toEnd_neg`, for any
   `t : IsSl2Triple h e f` in finite-dimensional `L` over char-0 `K` whose `ad h`-eigenvalues lie
   in `{-2, -1, 0, 1, 2}`, `finrank K (LinearMap.range (ad K L e)) =
   finrank K ((ad h).eigenspace 1) + 2 * finrank K ((ad h).eigenspace 2)`, together with vanishing
   of `σ`-fixed weight sums when `σ h = -h`.
5. **Nontrivial concrete witnesses**:
   On `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ` and `LieAlgebra.SpecialLinear.sl (Fin 3) ℚ` with the
   negative-transpose involution `X ↦ -Xᵀ` and trace form `B(X, Y) = tr(XY)`, positive
   Kostant–Rallis witnesses and negative non-isotropy / non-involution witnesses.

## Main declarations

* `LieEquiv.instLieRingModuleFixedSubalgebraAntiFixedSubmodule`,
  `LieEquiv.instLieModuleFixedSubalgebraAntiFixedSubmodule`,
  `LieEquiv.IsInvolutive.submodule_eq_sup_inf_fixed_antiFixed`,
  `LieEquiv.IsInvolutive.quotientEquivProdOfStable`.
* `LieEquiv.IsInvolutive.orthogonal_fixedSubalgebra`,
  `LieEquiv.nondegenerate_restrict_fixedSubalgebra`,
  `LieEquiv.nondegenerate_restrict_antiFixedSubmodule`,
  `LieEquiv.antiFixedSubmoduleEquivDual`.
* `LieEquiv.center_eq_sup_fixed_antiFixed`, `LieEquiv.normalizerSubmodule`,
  `LieEquiv.normalizerSubmodule_eq_center_sup_fixed`,
  `LieEquiv.normalizerSubmodule_eq_center_sup_derived_inf_fixed`.
* `LinearMap.BilinForm.dualOfForm`, `LinearMap.BilinForm.lieAnnihilator_dualOfForm`,
  `LinearMap.BilinForm.kksForm_dualOfForm_mk`,
  `LieEquiv.IsInvolutive.centralizerQuotientEquivProd`,
  `LieEquiv.kostantRallis_isIsotropic_fixed`, `LieEquiv.kostantRallis_isIsotropic_antiFixed`,
  `LieEquiv.kostantRallis_finrank_quotient_eq_two_mul`,
  `LieEquiv.kostantRallis_finrank_quotient_antiFixed_eq_two_mul`,
  `LieEquiv.kostantRallis_finrank_range_ad_eq_two_mul`,
  `LieEquiv.kostantRallis_legendrian_finrank`,
  `LieEquiv.richardson_antiFixedSubmodule_inf_range_ad`,
  `LieEquiv.richardson_projective_tangent`.
* `IsSl2Triple.finrank_range_ad_e_eq_eigenspace_one_add_two_mul_two`,
  `LieEquiv.sum_pairing_fixed_eq_zero`.
* `LieAlgebra.SpecialLinear.negTransposeSl`, `LieAlgebra.SpecialLinear.traceBilinFormSl`,
  `LieAlgebra.SpecialLinear.kostantRallis_sl_fin_two_witness`,
  `LieAlgebra.SpecialLinear.kostantRallis_sl_fin_three_witness`,
  `LieAlgebra.SpecialLinear.not_isIsotropic_fixed_sl_fin_two_witness`,
  `LieAlgebra.SpecialLinear.exists_not_isInvolutive_sl_fin_two`.

## References

* Michel Brion, Shin-young Kim, Nicolas Perrin, *Minimal rational curves on complete symmetric
  varieties*, arXiv:2303.03013 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Module (Dual finrank)

/-! ### 1. Isotropy representation and `σ`-stable submodule / quotient splittings -/

namespace LieEquiv

section IsotropyAndSplitting

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Bracketing an anti-fixed element with a fixed element lands in `σ.antiFixedSubmodule`. -/
theorem lie_mem_antiFixedSubmodule_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra
    {σ : L ≃ₗ⁅R⁆ L} {y x : L} (hy : y ∈ σ.antiFixedSubmodule)
    (hx : x ∈ σ.toLieHom.fixedSubalgebra) :
    ⁅y, x⁆ ∈ σ.antiFixedSubmodule := by
  rw [← lie_skew]
  exact σ.antiFixedSubmodule.neg_mem (lie_mem_antiFixedSubmodule_of_mem_fixedSubalgebra hx hy)

/-- The isotropy action of `σ.toLieHom.fixedSubalgebra` on `σ.antiFixedSubmodule` by Lie bracket. -/
instance instLieRingModuleFixedSubalgebraAntiFixedSubmodule (σ : L ≃ₗ⁅R⁆ L) :
    LieRingModule σ.toLieHom.fixedSubalgebra σ.antiFixedSubmodule where
  bracket x y := ⟨⁅(x : L),
      (y : L)⁆, lie_mem_antiFixedSubmodule_of_mem_fixedSubalgebra x.property y.property⟩
  add_lie x y z := Subtype.ext (add_lie (x : L) (y : L) (z : L))
  lie_add x y z := Subtype.ext (lie_add (x : L) (y : L) (z : L))
  leibniz_lie x y z := Subtype.ext (leibniz_lie (x : L) (y : L) (z : L))

/-- Coercion of the isotropy bracket on `σ.antiFixedSubmodule` into `L`. -/
@[simp, grind =]
theorem coe_lie_fixedSubalgebra_antiFixedSubmodule (σ : L ≃ₗ⁅R⁆ L)
    (x : σ.toLieHom.fixedSubalgebra) (y : σ.antiFixedSubmodule) :
    ((⁅x, y⁆ : σ.antiFixedSubmodule) : L) = ⁅(x : L), (y : L)⁆ :=
  rfl

/-- The isotropy representation `LieModule R σ.toLieHom.fixedSubalgebra σ.antiFixedSubmodule`. -/
instance instLieModuleFixedSubalgebraAntiFixedSubmodule (σ : L ≃ₗ⁅R⁆ L) :
    LieModule R σ.toLieHom.fixedSubalgebra σ.antiFixedSubmodule where
  smul_lie c x y := Subtype.ext (smul_lie c (x : L) (y : L))
  lie_smul c x y := Subtype.ext (lie_smul c (x : L) (y : L))

/-- Any `σ`-stable submodule `S` splits as `(S ⊓ 𝔥) ⊔ (S ⊓ 𝔤^{-σ})` when `σ` is involutive and
`IsUnit (2 : R)`. -/
theorem IsInvolutive.submodule_eq_sup_inf_fixed_antiFixed {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) {S : Submodule R L} (hS : ∀ x ∈ S, σ x ∈ S) :
    S = (S ⊓ σ.toLieHom.fixedSubalgebra.toSubmodule) ⊔ (S ⊓ σ.antiFixedSubmodule) := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le inf_le_left inf_le_left)
  have hfx : σ.fixedProj h2 x ∈ S := S.smul_mem _ (S.add_mem hx (hS x hx))
  have hnx : σ.antiFixedProj h2 x ∈ S := S.smul_mem _ (S.sub_mem hx (hS x hx))
  exact Submodule.mem_sup.mpr
    ⟨σ.fixedProj h2 x, ⟨hfx, hσ.fixedProj_mem h2 x⟩,
      σ.antiFixedProj h2 x, ⟨hnx, hσ.antiFixedProj_mem h2 x⟩,
      σ.fixedProj_apply_add_antiFixedProj_apply h2 x⟩

/-- For a `σ`-stable submodule `S`, the canonical linear equivalence
`L ⧸ S ≃ₗ[R] (𝔥 ⧸ (S ⊓ 𝔥)) × (𝔤^{-σ} ⧸ (S ⊓ 𝔤^{-σ}))`. -/
noncomputable def IsInvolutive.quotientEquivProdOfStable {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) {S : Submodule R L} (hS : ∀ x ∈ S, σ x ∈ S) :
    (L ⧸ S) ≃ₗ[R]
      (σ.toLieHom.fixedSubalgebra.toSubmodule ⧸
        S.comap σ.toLieHom.fixedSubalgebra.toSubmodule.subtype) ×
      (σ.antiFixedSubmodule ⧸ S.comap σ.antiFixedSubmodule.subtype) := by
  let eL : (σ.toLieHom.fixedSubalgebra.toSubmodule × σ.antiFixedSubmodule) ≃ₗ[R] L :=
    Submodule.prodEquivOfIsCompl σ.toLieHom.fixedSubalgebra.toSubmodule σ.antiFixedSubmodule
      (hσ.isCompl_fixedSubalgebra_antiFixedSubmodule h2)
  have hS_comap : S.comap eL.toLinearMap =
      (S.comap σ.toLieHom.fixedSubalgebra.toSubmodule.subtype).prod
        (S.comap σ.antiFixedSubmodule.subtype) := by
    ext ⟨u, v⟩
    simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, Submodule.mem_prod,
      Submodule.coe_subtype, eL, Submodule.coe_prodEquivOfIsCompl']
    refine ⟨fun huv ↦ ?_, fun ⟨hu, hv⟩ ↦ S.add_mem hu hv⟩
    have hfix : (u : L) = σ.fixedProj h2 ((u : L) + (v : L)) := by
      rw [map_add, σ.fixedProj_apply_of_mem_fixedSubalgebra h2 u.property,
        σ.fixedProj_apply_of_mem_antiFixedSubmodule h2 v.property, add_zero]
    have hneg : (v : L) = σ.antiFixedProj h2 ((u : L) + (v : L)) := by
      rw [map_add, σ.antiFixedProj_apply_of_mem_fixedSubalgebra h2 u.property,
        σ.antiFixedProj_apply_of_mem_antiFixedSubmodule h2 v.property, zero_add]
    exact ⟨hfix ▸ S.smul_mem _ (S.add_mem huv (hS _ huv)),
      hneg ▸ S.smul_mem _ (S.sub_mem huv (hS _ huv))⟩
  have hmap : S.map (eL.symm : L →ₗ[R] _) =
      (S.comap σ.toLieHom.fixedSubalgebra.toSubmodule.subtype).prod
        (S.comap σ.antiFixedSubmodule.subtype) := by
    rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm, hS_comap]
  exact (Submodule.Quotient.equiv S _ eL.symm hmap).trans (Submodule.quotientProdEquiv _ _)

@[simp]
theorem IsInvolutive.quotientEquivProdOfStable_symm_mk {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) {S : Submodule R L} (hS : ∀ x ∈ S, σ x ∈ S)
    (u : σ.toLieHom.fixedSubalgebra.toSubmodule) (v : σ.antiFixedSubmodule) :
    (hσ.quotientEquivProdOfStable h2 hS).symm (Submodule.Quotient.mk u, Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((u : L) + (v : L)) := by
  simp [IsInvolutive.quotientEquivProdOfStable]

@[simp]
theorem IsInvolutive.quotientEquivProdOfStable_mk {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) {S : Submodule R L} (hS : ∀ x ∈ S, σ x ∈ S) (x : L) :
    hσ.quotientEquivProdOfStable h2 hS (Submodule.Quotient.mk x) =
      (Submodule.Quotient.mk ⟨σ.fixedProj h2 x, hσ.fixedProj_mem h2 x⟩,
       Submodule.Quotient.mk ⟨σ.antiFixedProj h2 x, hσ.antiFixedProj_mem h2 x⟩) := by
  apply (hσ.quotientEquivProdOfStable h2 hS).symm.injective
  rw [LinearEquiv.symm_apply_apply, IsInvolutive.quotientEquivProdOfStable_symm_mk]
  exact congrArg Submodule.Quotient.mk (σ.fixedProj_apply_add_antiFixedProj_apply h2 x).symm

end IsotropyAndSplitting

/-! ### 2. Restricted nondegeneracy, isotropy self-duality, and reductive normalizers -/

section BilinNondegeneracy

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- For a `σ`-invariant right-separating bilinear form `B`, the right orthogonal complement of
`σ.toLieHom.fixedSubalgebra` equals `σ.antiFixedSubmodule` when `σ` is involutive and
`IsUnit (2 : R)`. -/
theorem IsInvolutive.orthogonal_fixedSubalgebra {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) {B : LinearMap.BilinForm R L}
    (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y) (hsep : B.SeparatingRight) :
    B.orthogonal σ.toLieHom.fixedSubalgebra.toSubmodule = σ.antiFixedSubmodule := by
  refine le_antisymm (fun z hz ↦ ?_) (fun y hy x hx ↦
    bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule h2 hBσ hx hy)
  have hfz : σ.fixedProj h2 z = 0 := hsep _ fun w ↦ by
    rw [← σ.fixedProj_apply_add_antiFixedProj_apply h2 w, map_add, LinearMap.add_apply]
    have h1 : B (σ.fixedProj h2 w) (σ.fixedProj h2 z) = 0 := by
      have hzw := hz (σ.fixedProj h2 w) (hσ.fixedProj_mem h2 w)
      rw [← σ.fixedProj_apply_add_antiFixedProj_apply h2 z, map_add,
        bilinForm_apply_eq_zero_of_mem_fixedSubalgebra_of_mem_antiFixedSubmodule h2 hBσ
          (hσ.fixedProj_mem h2 w) (hσ.antiFixedProj_mem h2 z),
        add_zero] at hzw
      exact hzw
    have h2' : B (σ.antiFixedProj h2 w) (σ.fixedProj h2 z) = 0 :=
      bilinForm_apply_eq_zero_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra h2 hBσ
        (hσ.antiFixedProj_mem h2 w) (hσ.fixedProj_mem h2 z)
    rw [h1, h2', add_zero]
  have hz_eq : σ.antiFixedProj h2 z = z := by
    have hsum := σ.fixedProj_apply_add_antiFixedProj_apply h2 z
    rwa [hfz, zero_add] at hsum
  exact hz_eq ▸ hσ.antiFixedProj_mem h2 z

/-- For a `σ`-invariant nondegenerate reflexive bilinear form `B`, the restriction to
`σ.toLieHom.fixedSubalgebra` is nondegenerate. -/
theorem nondegenerate_restrict_fixedSubalgebra {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) {B : LinearMap.BilinForm R L} (hBrefl : B.IsRefl)
    (hBnd : B.Nondegenerate) (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y) :
    (B.restrict σ.toLieHom.fixedSubalgebra.toSubmodule).Nondegenerate := by
  apply B.nondegenerate_restrict_of_disjoint_orthogonal hBrefl
  rw [hσ.orthogonal_fixedSubalgebra h2 hBσ hBnd.2]
  exact σ.disjoint_fixedSubalgebra_antiFixedSubmodule h2

/-- For a `σ`-invariant nondegenerate reflexive bilinear form `B`, the restriction to
`σ.antiFixedSubmodule` is nondegenerate. -/
theorem nondegenerate_restrict_antiFixedSubmodule {σ : L ≃ₗ⁅R⁆ L} (hσ : σ.IsInvolutive)
    (h2 : IsUnit (2 : R)) {B : LinearMap.BilinForm R L} (hBrefl : B.IsRefl)
    (hBnd : B.Nondegenerate) (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y) :
    (B.restrict σ.antiFixedSubmodule).Nondegenerate := by
  have horth : B.orthogonal σ.toLieHom.fixedSubalgebra.toSubmodule = σ.antiFixedSubmodule :=
    hσ.orthogonal_fixedSubalgebra h2 hBσ hBnd.2
  rw [← horth]
  exact B.nondegenerate_restrict_orthogonal_of_sup_eq_top hBrefl hBnd.2
    (horth.symm ▸ (hσ.isCompl_fixedSubalgebra_antiFixedSubmodule h2).sup_eq_top)

end BilinNondegeneracy

section SelfDuality

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- **Self-duality of the isotropy representation**: for a finite-dimensional Lie algebra over a
field with `2 ≠ 0` and an involutive automorphism `σ`, any `σ`-invariant Lie-invariant
nondegenerate symmetric bilinear form `B` induces a `σ.toLieHom.fixedSubalgebra`-equivariant
isomorphism `σ.antiFixedSubmodule ≃ₗ⁅K, σ.toLieHom.fixedSubalgebra⁆ Dual K σ.antiFixedSubmodule`. -/
noncomputable def antiFixedSubmoduleEquivDual {σ : L ≃ₗ⁅K⁆ L} (hσ : σ.IsInvolutive)
    (h2 : (2 : K) ≠ 0) {B : LinearMap.BilinForm K L} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y) :
    σ.antiFixedSubmodule ≃ₗ⁅K, σ.toLieHom.fixedSubalgebra⁆ Dual K σ.antiFixedSubmodule :=
  (B.restrict σ.antiFixedSubmodule).lieModuleEquivDual
    (nondegenerate_restrict_antiFixedSubmodule hσ (isUnit_iff_ne_zero.mpr h2) hBsymm.isRefl hBnd
      hBσ)
    fun x y z ↦ hBinv (x : L) (y : L) (z : L)

@[simp, grind =]
theorem antiFixedSubmoduleEquivDual_apply {σ : L ≃ₗ⁅K⁆ L} (hσ : σ.IsInvolutive)
    (h2 : (2 : K) ≠ 0) {B : LinearMap.BilinForm K L} (hBsymm : B.IsSymm)
    (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y) (y z : σ.antiFixedSubmodule) :
    antiFixedSubmoduleEquivDual hσ h2 hBsymm hBnd hBinv hBσ y z = B (y : L) (z : L) :=
  LinearMap.BilinForm.lieModuleEquivDual_apply _ _ _ y z

end SelfDuality

section CenterAndNormalizerDefs

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Any Lie algebra automorphism stabilizes the center `LieAlgebra.center R L`. -/
theorem apply_mem_center (σ : L ≃ₗ⁅R⁆ L) {z : L} (hz : z ∈ LieAlgebra.center R L) :
    σ z ∈ LieAlgebra.center R L := by
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  rw [← σ.apply_symm_apply y, ← σ.map_lie,
    (LieModule.mem_maxTrivSubmodule R L L z).mp hz (σ.symm y), map_zero]

/-- Any Lie algebra automorphism stabilizes the derived ideal `LieAlgebra.derivedSeries R L 1`. -/
theorem apply_mem_derivedSeries_one (σ : L ≃ₗ⁅R⁆ L) {d : L}
    (hd : d ∈ LieAlgebra.derivedSeries R L 1) :
    σ d ∈ LieAlgebra.derivedSeries R L 1 :=
  (LieIdeal.derivedSeries_map_le (f := σ.toLieHom) 1) (LieIdeal.mem_map hd)

/-- The Lie-level normalizer subspace `{x : L | σ x - x ∈ center R L}` of a symmetric pair
(corresponding to `𝔫 = Lie(N_G(G^σ))`). -/
def normalizerSubmodule (σ : L ≃ₗ⁅R⁆ L) : Submodule R L :=
  (LieAlgebra.center R L).toSubmodule.comap (σ.toLinearMap - LinearMap.id)

/-- Definitional characterization of `LieEquiv.normalizerSubmodule`. -/
theorem normalizerSubmodule_def (σ : L ≃ₗ⁅R⁆ L) :
    σ.normalizerSubmodule =
      (LieAlgebra.center R L).toSubmodule.comap (σ.toLinearMap - LinearMap.id) :=
  rfl

@[simp, grind =]
theorem mem_normalizerSubmodule_iff {σ : L ≃ₗ⁅R⁆ L} {x : L} :
    x ∈ σ.normalizerSubmodule ↔ σ x - x ∈ LieAlgebra.center R L :=
  Iff.rfl

/-- For an involutive automorphism `σ` with `IsUnit (2 : R)`, the center splits as
`center R L = (center R L ⊓ 𝔥) ⊔ (center R L ⊓ 𝔤^{-σ})`. -/
theorem IsInvolutive.center_eq_sup_fixed_antiFixed_of_isUnit {σ : L ≃ₗ⁅R⁆ L}
    (hσ : σ.IsInvolutive) (h2 : IsUnit (2 : R)) :
    (LieAlgebra.center R L).toSubmodule =
      ((LieAlgebra.center R L).toSubmodule ⊓ σ.toLieHom.fixedSubalgebra.toSubmodule) ⊔
        ((LieAlgebra.center R L).toSubmodule ⊓ σ.antiFixedSubmodule) :=
  hσ.submodule_eq_sup_inf_fixed_antiFixed h2 fun _ hz ↦ σ.apply_mem_center hz

end CenterAndNormalizerDefs

section CenterCharZero

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- For an involutive automorphism `σ` of a Lie algebra in characteristic zero, the center splits as
`center K L = (center K L ⊓ 𝔥) ⊔ (center K L ⊓ 𝔤^{-σ})`. -/
theorem center_eq_sup_fixed_antiFixed {σ : L ≃ₗ⁅K⁆ L} (hσ : σ.IsInvolutive) :
    (LieAlgebra.center K L).toSubmodule =
      ((LieAlgebra.center K L).toSubmodule ⊓ σ.toLieHom.fixedSubalgebra.toSubmodule) ⊔
        ((LieAlgebra.center K L).toSubmodule ⊓ σ.antiFixedSubmodule) :=
  hσ.center_eq_sup_fixed_antiFixed_of_isUnit (isUnit_iff_ne_zero.mpr two_ne_zero)

end CenterCharZero

section ReductiveNormalizer

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.HasCentralRadical K L]

/-- **Reductive normalizer Lie algebra splitting (derived form)**: for an automorphism `σ` of a
finite-dimensional reductive Lie algebra in characteristic zero,
`{x | σ x - x ∈ center K L} = center K L ⊔ (derivedSeries K L 1 ⊓ 𝔥)`. -/
theorem normalizerSubmodule_eq_center_sup_derived_inf_fixed (σ : L ≃ₗ⁅K⁆ L) :
    σ.normalizerSubmodule =
      (LieAlgebra.center K L).toSubmodule ⊔
        ((LieAlgebra.derivedSeries K L 1).toSubmodule ⊓
          σ.toLieHom.fixedSubalgebra.toSubmodule) := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le ?_ ?_)
  · obtain ⟨z, hz, d, hd, rfl⟩ := TauCeti.exists_mem_center_add_mem_derivedSeries K L x
    have hdiff : (σ z - z) + (σ d - d) ∈ LieAlgebra.center K L := by
      have hx' : σ (z + d) - (z + d) ∈ LieAlgebra.center K L := mem_normalizerSubmodule_iff.mp hx
      simpa [map_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hx'
    have hzc : σ z - z ∈ LieAlgebra.center K L :=
      (LieAlgebra.center K L).sub_mem (σ.apply_mem_center hz) hz
    have hdc : σ d - d ∈ LieAlgebra.center K L := by
      have h := (LieAlgebra.center K L).sub_mem hdiff hzc
      simpa [add_sub_cancel_left] using h
    have hdd : σ d - d ∈ LieAlgebra.derivedSeries K L 1 :=
      (LieAlgebra.derivedSeries K L 1).sub_mem (σ.apply_mem_derivedSeries_one hd) hd
    have hd0 : σ d - d = 0 := by
      have hbot : σ d - d ∈ (⊥ : LieIdeal K L) :=
        (TauCeti.isCompl_center_derivedSeries K L).disjoint.le_bot ⟨hdc, hdd⟩
      exact (LieSubmodule.mem_bot _).mp hbot
    exact Submodule.mem_sup.mpr
      ⟨z, hz, d, ⟨hd, LieHom.mem_fixedSubalgebra.mpr (sub_eq_zero.mp hd0)⟩, rfl⟩
  · intro z hz
    exact (LieAlgebra.center K L).sub_mem (σ.apply_mem_center hz) hz
  · intro d ⟨_, hd⟩
    have hd' : σ d = d := LieHom.mem_fixedSubalgebra.mp hd
    rw [mem_normalizerSubmodule_iff, hd', sub_self]
    exact (LieAlgebra.center K L).zero_mem

/-- **Reductive normalizer Lie algebra splitting**: for an automorphism `σ` of a finite-dimensional
reductive Lie algebra in characteristic zero, `{x | σ x - x ∈ center K L} = center K L ⊔ 𝔥`. -/
theorem normalizerSubmodule_eq_center_sup_fixed (σ : L ≃ₗ⁅K⁆ L) :
    σ.normalizerSubmodule =
      (LieAlgebra.center K L).toSubmodule ⊔ σ.toLieHom.fixedSubalgebra.toSubmodule := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [normalizerSubmodule_eq_center_sup_derived_inf_fixed]
    exact sup_le_sup_left inf_le_right _
  · intro z hz
    exact (LieAlgebra.center K L).sub_mem (σ.apply_mem_center hz) hz
  · intro h hh
    have hh' : σ h = h := LieHom.mem_fixedSubalgebra.mp hh
    rw [mem_normalizerSubmodule_iff, hh', sub_self]
    exact (LieAlgebra.center K L).zero_mem

end ReductiveNormalizer

end LieEquiv

/-! ### 3. Invariant-form KKS symplectic form, Kostant–Rallis Lagrangian Theorem, and Richardson -/

namespace LinearMap.BilinForm

section DualOfForm

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The linear functional `y ↦ B m y` in `Dual R L` attached to `m : L` by a bilinear form `B`. -/
def dualOfForm (B : LinearMap.BilinForm R L) (m : L) : Dual R L :=
  B m

/-- Definitional characterization of `LinearMap.BilinForm.dualOfForm`. -/
theorem dualOfForm_def (B : LinearMap.BilinForm R L) (m : L) :
    B.dualOfForm m = B m :=
  rfl

@[simp, grind =]
theorem dualOfForm_apply (B : LinearMap.BilinForm R L) (m y : L) :
    B.dualOfForm m y = B m y :=
  rfl

/-- For a Lie-invariant nondegenerate bilinear form `B`, the coadjoint stabilizer
`TauCeti.lieAnnihilator R L (B.dualOfForm m)` equals `LieAlgebra.centralizerSubalgebra R m`. -/
theorem lieAnnihilator_dualOfForm {B : LinearMap.BilinForm R L}
    (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L) (m : L) :
    TauCeti.lieAnnihilator R L (B.dualOfForm m) = LieAlgebra.centralizerSubalgebra R m := by
  ext x
  rw [TauCeti.mem_lieAnnihilator, LieAlgebra.mem_centralizerSubalgebra_iff]
  constructor
  · intro hx
    rw [← lie_skew, neg_eq_zero]
    apply hBnd.1
    intro y
    have hxy := LinearMap.congr_fun hx y
    rw [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero, dualOfForm_apply] at hxy
    rw [hBinv x m y, hxy, neg_zero]
  · intro hx
    ext y
    rw [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero, dualOfForm_apply]
    have h1 : B ⁅x, m⁆ y = -B m ⁅x, y⁆ := hBinv x m y
    rw [← lie_skew, hx, neg_zero, map_zero, LinearMap.zero_apply] at h1
    exact neg_eq_zero.mp h1.symm

/-- The Kirillov–Kostant–Souriau form of `B.dualOfForm m` satisfies
`ω_m([y], [z]) = B m ⁅y, z⁆`. -/
@[grind =]
theorem kksForm_dualOfForm_mk (B : LinearMap.BilinForm R L) (m y z : L) :
    (B.dualOfForm m).kksForm (Submodule.Quotient.mk y) (Submodule.Quotient.mk z) =
      B m ⁅y, z⁆ :=
  Module.Dual.kksForm_mk (B.dualOfForm m) y z

/-- The KKS form of `B.dualOfForm m` is alternating and nondegenerate on `L ⧸ L_{B(m, ·)}`. -/
theorem isAlt_and_nondegenerate_kksForm_dualOfForm (B : LinearMap.BilinForm R L) (m : L) :
    (B.dualOfForm m).kksForm.IsAlt ∧ (B.dualOfForm m).kksForm.Nondegenerate :=
  ⟨(B.dualOfForm m).isAlt_kksForm, (B.dualOfForm m).kksForm_nondegenerate⟩

end DualOfForm

end LinearMap.BilinForm

namespace LieEquiv

section KostantRallis

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- When `m ∈ σ.antiFixedSubmodule`, the centralizer `𝔤_m` is `σ`-stable. -/
theorem apply_mem_centralizer_of_mem_antiFixed {σ : L ≃ₗ⁅K⁆ L} {m : L}
    (hm : m ∈ σ.antiFixedSubmodule) {x : L} (hx : x ∈ LieAlgebra.centralizerSubalgebra K m) :
    σ x ∈ LieAlgebra.centralizerSubalgebra K m := by
  rw [LieAlgebra.mem_centralizerSubalgebra_iff] at hx ⊢
  have h : ⁅-m, σ x⁆ = 0 := by
    rw [← mem_antiFixedSubmodule_iff.mp hm, ← σ.map_lie, hx, map_zero]
  rwa [neg_lie, neg_eq_zero] at h

/-- When `m ∈ σ.antiFixedSubmodule` and `B` is `σ`-invariant, the coadjoint annihilator of
`B.dualOfForm m` is `σ`-stable. -/
theorem apply_mem_lieAnnihilator_dualOfForm_of_mem_antiFixed {σ : L ≃ₗ⁅K⁆ L}
    {B : LinearMap.BilinForm K L} (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y)
    {m : L} (hm : m ∈ σ.antiFixedSubmodule) {x : L}
    (hx : x ∈ TauCeti.lieAnnihilator K L (B.dualOfForm m)) :
    σ x ∈ TauCeti.lieAnnihilator K L (B.dualOfForm m) := by
  rw [TauCeti.mem_lieAnnihilator] at hx ⊢
  ext y
  rw [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero,
    LinearMap.BilinForm.dualOfForm_apply, ← σ.apply_symm_apply y, ← σ.map_lie]
  have h1 : B m (σ ⁅x, σ.symm y⁆) = -B (σ m) (σ ⁅x, σ.symm y⁆) := by
    rw [mem_antiFixedSubmodule_iff.mp hm, map_neg, LinearMap.neg_apply, neg_neg]
  rw [h1, hBσ]
  have hxz := LinearMap.congr_fun hx (σ.symm y)
  rw [Module.Dual.lie_apply, LinearMap.zero_apply, neg_eq_zero,
    LinearMap.BilinForm.dualOfForm_apply] at hxz
  rw [hxz, neg_zero]

/-- Image of `σ.toLieHom.fixedSubalgebra` in the KKS quotient `L ⧸ L_{B(m, ·)}`. -/
def fixedQuotientSubmodule (σ : L ≃ₗ⁅K⁆ L) (B : LinearMap.BilinForm K L) (m : L) :
    Submodule K (L ⧸ (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule) :=
  σ.toLieHom.fixedSubalgebra.toSubmodule.map
    (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule.mkQ

/-- Definitional characterization of `LieEquiv.fixedQuotientSubmodule`. -/
theorem fixedQuotientSubmodule_def (σ : L ≃ₗ⁅K⁆ L) (B : LinearMap.BilinForm K L) (m : L) :
    σ.fixedQuotientSubmodule B m =
      σ.toLieHom.fixedSubalgebra.toSubmodule.map
        (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule.mkQ :=
  rfl

@[simp, grind =]
theorem mem_fixedQuotientSubmodule_iff {σ : L ≃ₗ⁅K⁆ L} {B : LinearMap.BilinForm K L} {m : L}
    {q : L ⧸ (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule} :
    q ∈ σ.fixedQuotientSubmodule B m ↔
      ∃ x ∈ σ.toLieHom.fixedSubalgebra, Submodule.Quotient.mk x = q :=
  Iff.rfl

/-- Image of `σ.antiFixedSubmodule` in the KKS quotient `L ⧸ L_{B(m, ·)}`. -/
def antiFixedQuotientSubmodule (σ : L ≃ₗ⁅K⁆ L) (B : LinearMap.BilinForm K L) (m : L) :
    Submodule K (L ⧸ (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule) :=
  σ.antiFixedSubmodule.map (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule.mkQ

/-- Definitional characterization of `LieEquiv.antiFixedQuotientSubmodule`. -/
theorem antiFixedQuotientSubmodule_def (σ : L ≃ₗ⁅K⁆ L) (B : LinearMap.BilinForm K L) (m : L) :
    σ.antiFixedQuotientSubmodule B m =
      σ.antiFixedSubmodule.map (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule.mkQ :=
  rfl

@[simp, grind =]
theorem mem_antiFixedQuotientSubmodule_iff {σ : L ≃ₗ⁅K⁆ L} {B : LinearMap.BilinForm K L} {m : L}
    {q : L ⧸ (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule} :
    q ∈ σ.antiFixedQuotientSubmodule B m ↔
      ∃ x ∈ σ.antiFixedSubmodule, Submodule.Quotient.mk x = q :=
  Iff.rfl

/-- **Kostant–Rallis isotropy (fixed part)**: when `2 ≠ 0`, `B` is `σ`-invariant, and
`m ∈ σ.antiFixedSubmodule`, the image `𝔥 ⧸ 𝔥_m` in `L ⧸ 𝔤_m` is totally isotropic for the KKS form
`ω_m`. -/
theorem kostantRallis_isIsotropic_fixed {σ : L ≃ₗ⁅K⁆ L} (h2 : (2 : K) ≠ 0)
    {B : LinearMap.BilinForm K L} (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y)
    {m : L} (hm : m ∈ σ.antiFixedSubmodule) :
    σ.fixedQuotientSubmodule B m ≤
      (B.dualOfForm m).kksForm.orthogonal (σ.fixedQuotientSubmodule B m) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩
  change (B.dualOfForm m).kksForm (Submodule.Quotient.mk y) (Submodule.Quotient.mk z) = 0
  rw [LinearMap.BilinForm.kksForm_dualOfForm_mk]
  exact bilinForm_apply_eq_zero_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra
    (isUnit_iff_ne_zero.mpr h2) hBσ hm (σ.toLieHom.fixedSubalgebra.lie_mem hy hz)

/-- **Kostant–Rallis isotropy (anti-fixed part)**: when `2 ≠ 0`, `B` is `σ`-invariant, and
`m ∈ σ.antiFixedSubmodule`, the image `𝔤^{-σ} ⧸ 𝔤^{-σ}_m` in `L ⧸ 𝔤_m` is totally isotropic for the
KKS form `ω_m`. -/
theorem kostantRallis_isIsotropic_antiFixed {σ : L ≃ₗ⁅K⁆ L} (h2 : (2 : K) ≠ 0)
    {B : LinearMap.BilinForm K L} (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y)
    {m : L} (hm : m ∈ σ.antiFixedSubmodule) :
    σ.antiFixedQuotientSubmodule B m ≤
      (B.dualOfForm m).kksForm.orthogonal (σ.antiFixedQuotientSubmodule B m) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩
  change (B.dualOfForm m).kksForm (Submodule.Quotient.mk y) (Submodule.Quotient.mk z) = 0
  rw [LinearMap.BilinForm.kksForm_dualOfForm_mk]
  exact bilinForm_apply_eq_zero_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra
    (isUnit_iff_ne_zero.mpr h2) hBσ hm (lie_mem_fixedSubalgebra_of_mem_antiFixedSubmodule hy hz)

/-- In the KKS quotient `L ⧸ L_{B(m, ·)}`, the images of `𝔥` and `𝔤^{-σ}` are complementary
submodules when `σ` is involutive, `2 ≠ 0`, `B` is `σ`-invariant, and `m ∈ 𝔤^{-σ}`. -/
theorem IsInvolutive.isCompl_fixedQuotient_antiFixedQuotient {σ : L ≃ₗ⁅K⁆ L}
    (hσ : σ.IsInvolutive) (h2 : (2 : K) ≠ 0) {B : LinearMap.BilinForm K L}
    (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y) {m : L} (hm : m ∈ σ.antiFixedSubmodule) :
    IsCompl (σ.fixedQuotientSubmodule B m) (σ.antiFixedQuotientSubmodule B m) := by
  set S := (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule
  have hS : ∀ x ∈ S, σ x ∈ S := fun _ hx ↦
    apply_mem_lieAnnihilator_dualOfForm_of_mem_antiFixed hBσ hm hx
  have h2u : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr h2
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr fun q _ ↦ ?_)⟩
  · rintro q ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hsub : x - y ∈ S :=
      (Submodule.Quotient.mk_eq_zero S).mp (by
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]
        exact hxy.symm)
    have hxS : x ∈ S := by
      have hfp : σ.fixedProj h2u (x - y) ∈ S := S.smul_mem _ (S.add_mem hsub (hS _ hsub))
      rwa [map_sub, σ.fixedProj_apply_of_mem_fixedSubalgebra h2u hx,
        σ.fixedProj_apply_of_mem_antiFixedSubmodule h2u hy, sub_zero] at hfp
    exact (Submodule.Quotient.mk_eq_zero S).mpr hxS
  · induction q using Submodule.Quotient.induction_on with
    | H x =>
      refine Submodule.mem_sup.mpr
        ⟨Submodule.Quotient.mk (σ.fixedProj h2u x),
          ⟨σ.fixedProj h2u x, hσ.fixedProj_mem h2u x, rfl⟩,
         Submodule.Quotient.mk (σ.antiFixedProj h2u x),
          ⟨σ.antiFixedProj h2u x, hσ.antiFixedProj_mem h2u x, rfl⟩, ?_⟩
      rw [← Submodule.Quotient.mk_add, σ.fixedProj_apply_add_antiFixedProj_apply h2u x]

/-- **Richardson Tangent Openness Lemma (Lie level)**: for an involutive automorphism `σ`, `2 ≠ 0`,
and `m ∈ σ.antiFixedSubmodule`, the `-1`-eigenspace intersection with the adjoint tangent space
`⁅m, L⁆` equals the `𝔥`-orbit tangent space `⁅m, 𝔥⁆`:
`σ.antiFixedSubmodule ⊓ range (ad K L m) = range ((ad K L m).domRestrict 𝔥)`. -/
theorem richardson_antiFixedSubmodule_inf_range_ad {σ : L ≃ₗ⁅K⁆ L} (hσ : σ.IsInvolutive)
    (h2 : (2 : K) ≠ 0) {m : L} (hm : m ∈ σ.antiFixedSubmodule) :
    σ.antiFixedSubmodule ⊓ LinearMap.range (LieAlgebra.ad K L m) =
      LinearMap.range
        ((LieAlgebra.ad K L m).domRestrict σ.toLieHom.fixedSubalgebra.toSubmodule) := by
  have h2u : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr h2
  refine le_antisymm ?_ ?_
  · rintro y ⟨hy, x, rfl⟩
    have hsplit : ⁅m, x⁆ = ⁅m, σ.fixedProj h2u x⁆ + ⁅m, σ.antiFixedProj h2u x⁆ := by
      rw [← lie_add, σ.fixedProj_apply_add_antiFixedProj_apply h2u x]
    have h1 : ⁅m, σ.fixedProj h2u x⁆ ∈ σ.antiFixedSubmodule :=
      lie_mem_antiFixedSubmodule_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra hm
        (hσ.fixedProj_mem h2u x)
    have h2' : ⁅m, σ.antiFixedProj h2u x⁆ ∈ σ.toLieHom.fixedSubalgebra :=
      lie_mem_fixedSubalgebra_of_mem_antiFixedSubmodule hm (hσ.antiFixedProj_mem h2u x)
    have hneg0 : ⁅m, σ.antiFixedProj h2u x⁆ = 0 := by
      have hmem_neg : ⁅m, σ.antiFixedProj h2u x⁆ ∈ σ.antiFixedSubmodule := by
        have hsub : ⁅m, x⁆ - ⁅m, σ.fixedProj h2u x⁆ = ⁅m, σ.antiFixedProj h2u x⁆ := by
          rw [hsplit, add_sub_cancel_left]
        rw [← hsub]
        exact σ.antiFixedSubmodule.sub_mem hy h1
      exact Submodule.disjoint_def.mp
        (σ.disjoint_fixedSubalgebra_antiFixedSubmodule h2u) _ h2' hmem_neg
    refine ⟨⟨σ.fixedProj h2u x, hσ.fixedProj_mem h2u x⟩, ?_⟩
    change ⁅m, σ.fixedProj h2u x⁆ = ⁅m, x⁆
    rw [hsplit, hneg0, add_zero]
  · rintro _ ⟨x, rfl⟩
    exact ⟨lie_mem_antiFixedSubmodule_of_mem_antiFixedSubmodule_of_mem_fixedSubalgebra hm
        x.property,
      (x : L), rfl⟩

/-- **Richardson Tangent Openness Lemma (projective / modulo `K • m` form)**: when `m ∈ 𝔤^{-σ}`,
passing to `L ⧸ (K ∙ m)` identifies the image of `𝔤^{-σ}` intersected with the image of `⁅m, L⁆`
with the image of `⁅m, 𝔥⁆`. -/
theorem richardson_projective_tangent {σ : L ≃ₗ⁅K⁆ L} (hσ : σ.IsInvolutive)
    (h2 : (2 : K) ≠ 0) {m : L} (hm : m ∈ σ.antiFixedSubmodule) :
    (σ.antiFixedSubmodule.map (K ∙ m).mkQ) ⊓
        ((LinearMap.range (LieAlgebra.ad K L m)).map (K ∙ m).mkQ) =
      (LinearMap.range
        ((LieAlgebra.ad K L m).domRestrict σ.toLieHom.fixedSubalgebra.toSubmodule)).map
          (K ∙ m).mkQ := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · rintro q ⟨⟨v, hv, rfl⟩, ⟨w, ⟨x, rfl⟩, hw⟩⟩
    have hdiff : v - ⁅m, x⁆ ∈ K ∙ m :=
      (Submodule.Quotient.mk_eq_zero _).mp (by
        rw [Submodule.Quotient.mk_sub, sub_eq_zero]
        exact hw.symm)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiff
    have hmx_neg : ⁅m, x⁆ ∈ σ.antiFixedSubmodule := by
      have : ⁅m, x⁆ = v - c • m := by rw [hc]; abel
      rw [this]
      exact σ.antiFixedSubmodule.sub_mem hv (σ.antiFixedSubmodule.smul_mem c hm)
    have hmx_h : ⁅m, x⁆ ∈ LinearMap.range ((LieAlgebra.ad K L m).domRestrict
        σ.toLieHom.fixedSubalgebra.toSubmodule) := by
      rw [← richardson_antiFixedSubmodule_inf_range_ad hσ h2 hm]
      exact ⟨hmx_neg, x, rfl⟩
    exact ⟨⁅m, x⁆, hmx_h, hw⟩
  · refine Submodule.map_mono ?_
    rw [← richardson_antiFixedSubmodule_inf_range_ad hσ h2 hm]
    exact inf_le_left
  · refine Submodule.map_mono ?_
    rw [← richardson_antiFixedSubmodule_inf_range_ad hσ h2 hm]
    exact inf_le_right

/-- For an involutive automorphism `σ` with `2 ≠ 0` and `m ∈ σ.antiFixedSubmodule`, the quotient
`L ⧸ 𝔤_m` splits canonically as `(𝔥 ⧸ 𝔥_m) × (𝔤^{-σ} ⧸ 𝔤^{-σ}_m)`. -/
noncomputable def IsInvolutive.centralizerQuotientEquivProd {σ : L ≃ₗ⁅K⁆ L}
    (hσ : σ.IsInvolutive) (h2 : (2 : K) ≠ 0) {m : L} (hm : m ∈ σ.antiFixedSubmodule) :
    (L ⧸ (LieAlgebra.centralizerSubalgebra K m).toSubmodule) ≃ₗ[K]
      (σ.toLieHom.fixedSubalgebra.toSubmodule ⧸
        (LieAlgebra.centralizerSubalgebra K m).toSubmodule.comap
          σ.toLieHom.fixedSubalgebra.toSubmodule.subtype) ×
      (σ.antiFixedSubmodule ⧸
        (LieAlgebra.centralizerSubalgebra K m).toSubmodule.comap
          σ.antiFixedSubmodule.subtype) :=
  hσ.quotientEquivProdOfStable (isUnit_iff_ne_zero.mpr h2) fun _ hx ↦
    apply_mem_centralizer_of_mem_antiFixed hm hx

/-- The quotient `P ⧸ (S ⊓ P)` is linearly equivalent to the image of `P` in `V ⧸ S`. -/
private noncomputable def quotientComapEquivMap {V : Type*} [AddCommGroup V] [Module K V]
    (P S : Submodule K V) : (P ⧸ S.comap P.subtype) ≃ₗ[K] P.map S.mkQ :=
  (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, Submodule.ker_mkQ])).trans
    ((S.mkQ.comp P.subtype).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (by
      rw [LinearMap.range_comp, Submodule.range_subtype])))

variable [FiniteDimensional K L]

private theorem finrank_kksQuotient_eq_two_mul {σ : L ≃ₗ⁅K⁆ L} (hσ : σ.IsInvolutive)
    (h2 : (2 : K) ≠ 0) {B : LinearMap.BilinForm K L}
    (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y) {m : L} (hm : m ∈ σ.antiFixedSubmodule) :
    finrank K (L ⧸ (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule) =
        2 * finrank K (σ.fixedQuotientSubmodule B m) ∧
      finrank K (L ⧸ (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule) =
        2 * finrank K (σ.antiFixedQuotientSubmodule B m) := by
  have hsum := Submodule.finrank_add_eq_of_isCompl
    (hσ.isCompl_fixedQuotient_antiFixedQuotient h2 hBσ hm)
  have hle1 := LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal
    (B.dualOfForm m).kksForm_nondegenerate (kostantRallis_isIsotropic_fixed h2 hBσ hm)
  have hle2 := LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal
    (B.dualOfForm m).kksForm_nondegenerate (kostantRallis_isIsotropic_antiFixed h2 hBσ hm)
  omega

/-- **Kostant–Rallis Lagrangian Theorem (quotient form, fixed part)**: for a finite-dimensional
Lie algebra over a field with `2 ≠ 0`, an involutive automorphism `σ`, a `σ`-invariant
Lie-invariant nondegenerate bilinear form `B`, and `m ∈ σ.antiFixedSubmodule`, the fixed image
`𝔥 ⧸ 𝔥_m` is Lagrangian in `L ⧸ 𝔤_m`, hence `finrank K (L ⧸ 𝔤_m) = 2 * finrank K (𝔥 ⧸ 𝔥_m)`. -/
theorem kostantRallis_finrank_quotient_eq_two_mul {σ : L ≃ₗ⁅K⁆ L} (hσ : σ.IsInvolutive)
    (h2 : (2 : K) ≠ 0) {B : LinearMap.BilinForm K L}
    (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y) {m : L} (hm : m ∈ σ.antiFixedSubmodule) :
    finrank K (L ⧸ (LieAlgebra.centralizerSubalgebra K m).toSubmodule) =
      2 * finrank K (σ.toLieHom.fixedSubalgebra.toSubmodule ⧸
        (LieAlgebra.centralizerSubalgebra K m).toSubmodule.comap
          σ.toLieHom.fixedSubalgebra.toSubmodule.subtype) := by
  have hS : (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule =
      (LieAlgebra.centralizerSubalgebra K m).toSubmodule :=
    congrArg LieSubalgebra.toSubmodule (B.lieAnnihilator_dualOfForm hBnd hBinv m)
  rw [(Submodule.quotEquivOfEq _ _ hS.symm).finrank_eq, ← hS,
    (quotientComapEquivMap σ.toLieHom.fixedSubalgebra.toSubmodule _).finrank_eq,
    (finrank_kksQuotient_eq_two_mul hσ h2 hBσ hm).1]
  rfl

/-- **Kostant–Rallis Lagrangian Theorem (quotient form, anti-fixed part)**: under the same
hypotheses, `finrank K (L ⧸ 𝔤_m) = 2 * finrank K (𝔤^{-σ} ⧸ 𝔤^{-σ}_m)`. -/
theorem kostantRallis_finrank_quotient_antiFixed_eq_two_mul {σ : L ≃ₗ⁅K⁆ L}
    (hσ : σ.IsInvolutive) (h2 : (2 : K) ≠ 0) {B : LinearMap.BilinForm K L}
    (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y) {m : L} (hm : m ∈ σ.antiFixedSubmodule) :
    finrank K (L ⧸ (LieAlgebra.centralizerSubalgebra K m).toSubmodule) =
      2 * finrank K (σ.antiFixedSubmodule ⧸
        (LieAlgebra.centralizerSubalgebra K m).toSubmodule.comap
          σ.antiFixedSubmodule.subtype) := by
  have hS : (TauCeti.lieAnnihilator K L (B.dualOfForm m)).toSubmodule =
      (LieAlgebra.centralizerSubalgebra K m).toSubmodule :=
    congrArg LieSubalgebra.toSubmodule (B.lieAnnihilator_dualOfForm hBnd hBinv m)
  rw [(Submodule.quotEquivOfEq _ _ hS.symm).finrank_eq, ← hS,
    (quotientComapEquivMap σ.antiFixedSubmodule _).finrank_eq,
    (finrank_kksQuotient_eq_two_mul hσ h2 hBσ hm).2]
  rfl

/-- **Kostant–Rallis Lagrangian Theorem (orbit tangent-space form)**:
`finrank K (range (ad K L m)) = 2 * finrank K (range ((ad K L m).domRestrict 𝔥))`. -/
theorem kostantRallis_finrank_range_ad_eq_two_mul {σ : L ≃ₗ⁅K⁆ L} (hσ : σ.IsInvolutive)
    (h2 : (2 : K) ≠ 0) {B : LinearMap.BilinForm K L}
    (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y) {m : L} (hm : m ∈ σ.antiFixedSubmodule) :
    finrank K (LinearMap.range (LieAlgebra.ad K L m)) =
      2 * finrank K (LinearMap.range ((LieAlgebra.ad K L m).domRestrict
        σ.toLieHom.fixedSubalgebra.toSubmodule)) := by
  have hq := kostantRallis_finrank_quotient_eq_two_mul hσ h2 hBnd hBinv hBσ hm
  have h1 : finrank K (L ⧸ (LieAlgebra.centralizerSubalgebra K m).toSubmodule) =
      finrank K (LinearMap.range (LieAlgebra.ad K L m)) := by
    rw [LieAlgebra.centralizerSubalgebra_toSubmodule]
    exact (LieAlgebra.ad K L m).quotKerEquivRange.finrank_eq
  have h2' : finrank K (σ.toLieHom.fixedSubalgebra.toSubmodule ⧸
      (LieAlgebra.centralizerSubalgebra K m).toSubmodule.comap
        σ.toLieHom.fixedSubalgebra.toSubmodule.subtype) =
      finrank K (LinearMap.range ((LieAlgebra.ad K L m).domRestrict
        σ.toLieHom.fixedSubalgebra.toSubmodule)) := by
    rw [LieAlgebra.centralizerSubalgebra_toSubmodule, ← LinearMap.ker_domRestrict]
    exact ((LieAlgebra.ad K L m).domRestrict
      σ.toLieHom.fixedSubalgebra.toSubmodule).quotKerEquivRange.finrank_eq
  rw [← h1, ← h2', hq]

/-- **Kostant–Rallis Legendrian / projective dimension corollary**: when `m ≠ 0` lies in
`range ((ad K L m).domRestrict 𝔥)` (the infinitesimal cone / homothety-stability condition),
the projective orbit dimensions satisfy
`dim (range (ad_𝔥 m)) - 1 = dim (range (ad m)) / 2 - 1` and
`dim (range (ad m)) - 1 = 2 * (dim (range (ad_𝔥 m)) - 1) + 1`. -/
theorem kostantRallis_legendrian_finrank {σ : L ≃ₗ⁅K⁆ L} (hσ : σ.IsInvolutive)
    (h2 : (2 : K) ≠ 0) {B : LinearMap.BilinForm K L}
    (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (hBσ : ∀ x y : L, B (σ x) (σ y) = B x y) {m : L} (hm : m ∈ σ.antiFixedSubmodule)
    (hm0 : m ≠ 0)
    (hcone : m ∈ LinearMap.range ((LieAlgebra.ad K L m).domRestrict
      σ.toLieHom.fixedSubalgebra.toSubmodule)) :
    finrank K (LinearMap.range ((LieAlgebra.ad K L m).domRestrict
        σ.toLieHom.fixedSubalgebra.toSubmodule)) - 1 =
      finrank K (LinearMap.range (LieAlgebra.ad K L m)) / 2 - 1 ∧
    finrank K (LinearMap.range (LieAlgebra.ad K L m)) - 1 =
      2 * (finrank K (LinearMap.range ((LieAlgebra.ad K L m).domRestrict
        σ.toLieHom.fixedSubalgebra.toSubmodule)) - 1) + 1 := by
  have hdim := kostantRallis_finrank_range_ad_eq_two_mul hσ h2 hBnd hBinv hBσ hm
  have hpos : 0 < finrank K (LinearMap.range ((LieAlgebra.ad K L m).domRestrict
      σ.toLieHom.fixedSubalgebra.toSubmodule)) := by
    have _ : Nontrivial (LinearMap.range ((LieAlgebra.ad K L m).domRestrict
        σ.toLieHom.fixedSubalgebra.toSubmodule)) :=
      ⟨⟨⟨m, hcone⟩, 0, fun h ↦ hm0 (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  omega

end KostantRallis

end LieEquiv

/-! ### 4. `sl₂`-triple orbit dimension formula and `σ`-fixed weight sum vanishing -/

section Sl2OrbitDimension

open LieAlgebra LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

/-- **Orbit dimension formula for `sl₂`-triples with `ad h`-weights in `{-2, -1, 0, 1, 2}`**:
for any `t : IsSl2Triple h e f` in a finite-dimensional Lie algebra `L` over a field of
characteristic zero such that every integer eigenspace `(ad K L h).eigenspace (z : K)` with
`2 < |z|` vanishes,
`finrank K (range (ad K L e)) = finrank K (𝔤(1)) + 2 * finrank K (𝔤(2))`. -/
theorem IsSl2Triple.finrank_range_ad_e_eq_eigenspace_one_add_two_mul_two {h e f : L}
    (t : IsSl2Triple h e f)
    (hbound : ∀ z : ℤ, 2 < |z| → (ad K L h).eigenspace (z : K) = ⊥) :
    finrank K (LinearMap.range (ad K L e)) =
      finrank K ((ad K L h).eigenspace 1) + 2 * finrank K ((ad K L h).eigenspace 2) := by
  set S : Finset ℤ := {-2, -1, 0, 1, 2}
  have hsup : ⨆ z : S, (ad K L h).eigenspace ((z : ℤ) : K) = ⊤ := by
    rw [eq_top_iff, ← TauCeti.iSup_eigenspace_toEnd_intCast_eq_top (K := K) (M := L) t]
    refine iSup_le fun z ↦ ?_
    by_cases hz : z ∈ S
    · exact le_iSup (fun w : S ↦ (ad K L h).eigenspace ((w : ℤ) : K)) ⟨z, hz⟩
    · have hgt : 2 < |z| := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases le_or_gt 0 z with h0 | h0
        · rw [abs_of_nonneg h0]; omega
        · rw [abs_of_neg h0]; omega
      change (ad K L h).eigenspace (z : K) ≤ _
      rw [hbound z hgt]
      exact bot_le
  have hindep : iSupIndep fun z : S ↦ (ad K L h).eigenspace ((z : ℤ) : K) :=
    (ad K L h).eigenspaces_iSupIndep.comp (Int.cast_injective.comp Subtype.val_injective)
  have hdimL : finrank K L = ∑ z ∈ S, finrank K ((ad K L h).eigenspace (z : K)) := by
    have htop := TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep
    rw [hsup, finrank_top] at htop
    rw [htop]
    exact Finset.sum_coe_sort S (fun z : ℤ ↦ finrank K ((ad K L h).eigenspace (z : K)))
  have hsumS : ∑ z ∈ S, finrank K ((ad K L h).eigenspace (z : K)) =
      finrank K ((ad K L h).eigenspace (-2 : K)) +
        finrank K ((ad K L h).eigenspace (-1 : K)) +
        finrank K ((ad K L h).eigenspace 0) +
        finrank K ((ad K L h).eigenspace 1) +
        finrank K ((ad K L h).eigenspace 2) := by
    simp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Int.cast_neg, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
    abel_nf
  have hsym1 : finrank K ((ad K L h).eigenspace (1 : K)) =
      finrank K ((ad K L h).eigenspace (-1 : K)) :=
    TauCeti.finrank_eigenspace_toEnd_neg (M := L) t 1
  have hsym2 : finrank K ((ad K L h).eigenspace (2 : K)) =
      finrank K ((ad K L h).eigenspace (-2 : K)) :=
    TauCeti.finrank_eigenspace_toEnd_neg (M := L) t 2
  have hcent := t.finrank_range_ad_e_add_finrank_eigenspace_zero_add_finrank_eigenspace_one (K := K)
  omega

/-- **Vanishing of `σ`-fixed weight sums**: if `σ` is an automorphism of `M` with
`h ∈ σ.antiFixedSubmodule` and `IsUnit (2 : R)`, then for any finite set `S` of linear functionals
`α : Dual R M` fixed by the dual action (`α ∘ σ = α`), `∑ i ∈ S, α i h = 0`. -/
theorem LieEquiv.sum_pairing_fixed_eq_zero {R : Type*} [CommRing R] {M : Type*} [LieRing M]
    [LieAlgebra R M] (h2 : IsUnit (2 : R)) {σ : M ≃ₗ⁅R⁆ M} {h : M}
    (hh : h ∈ σ.antiFixedSubmodule) {ι : Type*} (S : Finset ι) (α : ι → Dual R M)
    (hfix : ∀ i ∈ S, ∀ x : M, α i (σ x) = α i x) :
    ∑ i ∈ S, α i h = 0 := by
  let _ := h2.invertible
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  apply TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := R)
  calc α i h = α i (σ h) := (hfix i hi h).symm
    _ = α i (-h) := by rw [LieEquiv.mem_antiFixedSubmodule_iff.mp hh]
    _ = -α i h := map_neg (α i) h

end Sl2OrbitDimension

/-! ### 5. Nontrivial concrete witnesses on `sl (Fin 2) ℚ` and `sl (Fin 3) ℚ` -/

namespace LieAlgebra.SpecialLinear

section MatrixWitnesses

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n R : Type*) [Fintype n] [DecidableEq n] [CommRing R]

/-- The negative-transpose involution `X ↦ -Xᵀ` restricted to `sl n R`. -/
def negTransposeSl : sl n R ≃ₗ⁅R⁆ sl n R :=
  (sl n R).restrictNegTranspose fun X hX ↦ by
    rwa [mem_sl_iff, Matrix.trace_transpose, ← mem_sl_iff]

@[simp, grind =]
theorem coe_negTransposeSl (X : sl n R) :
    (negTransposeSl n R X : Matrix n n R) = -Matrix.transpose (X : Matrix n n R) :=
  LieSubalgebra.coe_restrictNegTranspose_apply (sl n R) _ X

/-- `negTransposeSl` is involutive on `sl n R`. -/
theorem isInvolutive_negTransposeSl : (negTransposeSl n R).IsInvolutive :=
  LieSubalgebra.restrictNegTranspose_involutive (sl n R) _

@[simp]
theorem symm_negTransposeSl : (negTransposeSl n R).symm = negTransposeSl n R :=
  LieSubalgebra.restrictNegTranspose_symm (sl n R) _

/-- The trace bilinear form `B(X, Y) = tr(X * Y)` restricted to `sl n R`. -/
def traceBilinFormSl : LinearMap.BilinForm R (sl n R) :=
  (TauCeti.traceBilinForm R n).restrict (sl n R).toSubmodule

/-- Definitional characterization of `LieAlgebra.SpecialLinear.traceBilinFormSl`. -/
theorem traceBilinFormSl_def :
    traceBilinFormSl n R = (TauCeti.traceBilinForm R n).restrict (sl n R).toSubmodule :=
  rfl

@[simp, grind =]
theorem traceBilinFormSl_apply (X Y : sl n R) :
    traceBilinFormSl n R X Y = ((X : Matrix n n R) * (Y : Matrix n n R)).trace :=
  TauCeti.traceBilinForm_apply (X : Matrix n n R) (Y : Matrix n n R)

/-- `traceBilinFormSl` is symmetric. -/
theorem isSymm_traceBilinFormSl : (traceBilinFormSl n R).IsSymm :=
  (TauCeti.traceBilinForm_isSymm R n).restrict _

/-- `traceBilinFormSl` is Lie-invariant. -/
theorem lieInvariant_traceBilinFormSl : (traceBilinFormSl n R).lieInvariant (sl n R) :=
  fun X Y Z ↦ TauCeti.traceBilinForm_lieInvariant R n X.val Y.val Z.val

/-- `traceBilinFormSl` is invariant under `negTransposeSl`. -/
theorem traceBilinFormSl_negTranspose (X Y : sl n R) :
    traceBilinFormSl n R (negTransposeSl n R X) (negTransposeSl n R Y) =
      traceBilinFormSl n R X Y := by
  rw [traceBilinFormSl_apply, traceBilinFormSl_apply, coe_negTransposeSl, coe_negTransposeSl,
    neg_mul, mul_neg, neg_neg, ← Matrix.transpose_mul, Matrix.trace_transpose,
    Matrix.trace_mul_comm (Y : Matrix n n R)]

/-- `traceBilinFormSl` is nondegenerate over a commutative ring where `card n` is invertible. -/
theorem nondegenerate_traceBilinFormSl [Invertible (Fintype.card n : R)] :
    (traceBilinFormSl n R).Nondegenerate := by
  refine (isSymm_traceBilinFormSl n R).isRefl.nondegenerate_iff_separatingLeft.mpr fun X hX ↦ ?_
  apply Subtype.ext
  apply (TauCeti.traceBilinForm_nondegenerate R n).1
  intro Y
  obtain ⟨Z, W, hZ, hW, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.mp
    (TauCeti.isCompl_center_derivedSeries_one_matrix R n).codisjoint Y
  obtain ⟨r, rfl⟩ := TauCeti.mem_center_matrix_iff.mp hZ
  have hWsl : W ∈ sl n R := by
    rw [← TauCeti.derivedSeries_one_toLieSubalgebra_eq_sl R n]
    exact hW
  have hX1 : ((X : Matrix n n R) * (r • (1 : Matrix n n R))).trace = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, mem_sl_iff.mp X.property, smul_zero]
  have hXW : ((X : Matrix n n R) * W).trace = 0 := by
    simpa [traceBilinFormSl_apply] using hX ⟨W, hWsl⟩
  simp only [TauCeti.traceBilinForm_apply, mul_add, Matrix.trace_add, hX1, hXW, add_zero]

/-- **Positive Kostant–Rallis witness on `sl (Fin 2) ℚ`**: for `σ(X) = -Xᵀ` and the symmetric
element `m = E₀₀ - E₁₁ ∈ (sl (Fin 2) ℚ)^{-σ}`, `finrank ℚ (range (ad m)) = 2` and
`finrank ℚ (range (ad_𝔥 m)) = 1`, verifying `2 = 2 * 1`. -/
theorem kostantRallis_sl_fin_two_witness :
    let σ := negTransposeSl (Fin 2) ℚ
    let m : sl (Fin 2) ℚ := singleSubSingle (0 : Fin 2) 1 (1 : ℚ)
    σ.IsInvolutive ∧ m ∈ σ.antiFixedSubmodule ∧
      finrank ℚ (LinearMap.range (LieAlgebra.ad ℚ (sl (Fin 2) ℚ) m)) =
        2 * finrank ℚ (LinearMap.range
          ((LieAlgebra.ad ℚ (sl (Fin 2) ℚ) m).domRestrict
            σ.toLieHom.fixedSubalgebra.toSubmodule)) ∧
      finrank ℚ (LinearMap.range
          ((LieAlgebra.ad ℚ (sl (Fin 2) ℚ) m).domRestrict
            σ.toLieHom.fixedSubalgebra.toSubmodule)) = 1 := by
  let σ := negTransposeSl (Fin 2) ℚ
  let m : sl (Fin 2) ℚ := singleSubSingle (0 : Fin 2) 1 (1 : ℚ)
  have hσ : σ.IsInvolutive := isInvolutive_negTransposeSl (Fin 2) ℚ
  have hm : m ∈ σ.antiFixedSubmodule := by
    rw [LieEquiv.mem_antiFixedSubmodule_iff]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, m]
  have hkr := LieEquiv.kostantRallis_finrank_range_ad_eq_two_mul hσ (two_ne_zero (α := ℚ))
    (nondegenerate_traceBilinFormSl (Fin 2) ℚ)
    (lieInvariant_traceBilinFormSl (Fin 2) ℚ) (traceBilinFormSl_negTranspose (Fin 2) ℚ) hm
  have hdim_h : finrank ℚ (LinearMap.range
      ((LieAlgebra.ad ℚ (sl (Fin 2) ℚ) m).domRestrict
        σ.toLieHom.fixedSubalgebra.toSubmodule)) = 1 := by
    let u : sl (Fin 2) ℚ := single (0 : Fin 2) 1 (by decide) 1 - single 1 0 (by decide) 1
    have hle : finrank ℚ σ.toLieHom.fixedSubalgebra.toSubmodule ≤ 1 := by
      have hspan : σ.toLieHom.fixedSubalgebra.toSubmodule ≤ ℚ ∙ u := by
        intro X hX
        rw [Submodule.mem_span_singleton]
        refine ⟨(X : Matrix (Fin 2) (Fin 2) ℚ) 0 1, ?_⟩
        apply Subtype.ext
        have hX' : -Matrix.transpose (X : Matrix (Fin 2) (Fin 2) ℚ) =
            (X : Matrix (Fin 2) (Fin 2) ℚ) := by
          have hXfix : σ X = X := LieHom.mem_fixedSubalgebra.mp hX
          simpa [σ, coe_negTransposeSl] using congrArg Subtype.val hXfix
        have h00 : (X : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 := by
          have h := congrFun (congrFun hX' 0) 0
          simp only [Matrix.neg_apply, Matrix.transpose_apply] at h
          linarith
        have h11 : (X : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0 := by
          have h := congrFun (congrFun hX' 1) 1
          simp only [Matrix.neg_apply, Matrix.transpose_apply] at h
          linarith
        have h10 : (X : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = -(X : Matrix (Fin 2) (Fin 2) ℚ) 0 1 := by
          have h := congrFun (congrFun hX' 1) 0
          simp only [Matrix.neg_apply, Matrix.transpose_apply] at h
          linarith
        ext i j
        fin_cases i <;> fin_cases j <;> simp [u, h00, h11, h10]
      exact (Submodule.finrank_mono hspan).trans
        ((finrank_span_le_card ({u} : Set (sl (Fin 2) ℚ))).trans (by simp))
    have hrange_le : finrank ℚ (LinearMap.range
        ((LieAlgebra.ad ℚ (sl (Fin 2) ℚ) m).domRestrict
          σ.toLieHom.fixedSubalgebra.toSubmodule)) ≤ 1 :=
      (LinearMap.finrank_range_le _).trans hle
    have hne : (LinearMap.range
        ((LieAlgebra.ad ℚ (sl (Fin 2) ℚ) m).domRestrict
          σ.toLieHom.fixedSubalgebra.toSubmodule)) ≠ ⊥ := by
      have hu : u ∈ σ.toLieHom.fixedSubalgebra := by
        rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom]
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [σ, u]
      intro hbot
      have h0 : ⁅m, u⁆ = 0 := (Submodule.mem_bot ℚ).mp (hbot ▸ ⟨⟨u, hu⟩, rfl⟩)
      have h01 := congrFun (congrFun (congrArg Subtype.val h0) 0) 1
      norm_num [m, u, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
        Fin.sum_univ_two] at h01
    have hpos : 0 < finrank ℚ (LinearMap.range
        ((LieAlgebra.ad ℚ (sl (Fin 2) ℚ) m).domRestrict
          σ.toLieHom.fixedSubalgebra.toSubmodule)) :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
    omega
  exact ⟨hσ, hm, hkr, hdim_h⟩

/-- **Positive Kostant–Rallis witness on `sl (Fin 3) ℚ`**: for `σ(X) = -Xᵀ` and the symmetric
element `m = E₀₀ - E₁₁ ∈ (sl (Fin 3) ℚ)^{-σ}`,
`finrank ℚ (range (ad m)) = 2 * finrank ℚ (range (ad_𝔥 m))` with nonzero orbit. -/
theorem kostantRallis_sl_fin_three_witness :
    let σ := negTransposeSl (Fin 3) ℚ
    let m : sl (Fin 3) ℚ := singleSubSingle (0 : Fin 3) 1 (1 : ℚ)
    σ.IsInvolutive ∧ m ∈ σ.antiFixedSubmodule ∧
      finrank ℚ (LinearMap.range (LieAlgebra.ad ℚ (sl (Fin 3) ℚ) m)) =
        2 * finrank ℚ (LinearMap.range
          ((LieAlgebra.ad ℚ (sl (Fin 3) ℚ) m).domRestrict
            σ.toLieHom.fixedSubalgebra.toSubmodule)) ∧
      0 < finrank ℚ (LinearMap.range
          ((LieAlgebra.ad ℚ (sl (Fin 3) ℚ) m).domRestrict
            σ.toLieHom.fixedSubalgebra.toSubmodule)) := by
  let σ := negTransposeSl (Fin 3) ℚ
  let m : sl (Fin 3) ℚ := singleSubSingle (0 : Fin 3) 1 (1 : ℚ)
  have hσ : σ.IsInvolutive := isInvolutive_negTransposeSl (Fin 3) ℚ
  have hm : m ∈ σ.antiFixedSubmodule := by
    rw [LieEquiv.mem_antiFixedSubmodule_iff]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, m]
  have hkr := LieEquiv.kostantRallis_finrank_range_ad_eq_two_mul hσ (two_ne_zero (α := ℚ))
    (nondegenerate_traceBilinFormSl (Fin 3) ℚ)
    (lieInvariant_traceBilinFormSl (Fin 3) ℚ) (traceBilinFormSl_negTranspose (Fin 3) ℚ) hm
  have hpos : 0 < finrank ℚ (LinearMap.range
      ((LieAlgebra.ad ℚ (sl (Fin 3) ℚ) m).domRestrict
        σ.toLieHom.fixedSubalgebra.toSubmodule)) := by
    let u : sl (Fin 3) ℚ := single (0 : Fin 3) 1 (by decide) 1 - single 1 0 (by decide) 1
    have hu : u ∈ σ.toLieHom.fixedSubalgebra := by
      rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom]
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [σ, u]
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hbot := Submodule.finrank_eq_zero.mp h0
    have hmu : ⁅m, u⁆ = 0 := (Submodule.mem_bot ℚ).mp (hbot ▸ ⟨⟨u, hu⟩, rfl⟩)
    have h01 := congrFun (congrFun (congrArg Subtype.val hmu) 0) 1
    norm_num [m, u, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
      Fin.sum_univ_three] at h01
  exact ⟨hσ, hm, hkr, hpos⟩

/-- **Negative witness (sharpness of `m ∈ 𝔤^{-σ}`)**: on `sl (Fin 2) ℚ` with `σ(X) = -Xᵀ`, taking
`m = E₀₁ - E₁₀ ∈ σ.toLieHom.fixedSubalgebra`, the anti-fixed image `𝔤^{-σ} ⧸ 𝔤^{-σ}_m` is *not*
isotropic for the KKS form `ω_m`. -/
theorem not_isIsotropic_fixed_sl_fin_two_witness :
    let σ := negTransposeSl (Fin 2) ℚ
    let B := traceBilinFormSl (Fin 2) ℚ
    let m : sl (Fin 2) ℚ := single (0 : Fin 2) 1 (by decide) 1 - single 1 0 (by decide) 1
    m ∈ σ.toLieHom.fixedSubalgebra ∧
      ¬ (σ.antiFixedQuotientSubmodule B m ≤
        (B.dualOfForm m).kksForm.orthogonal (σ.antiFixedQuotientSubmodule B m)) := by
  let σ := negTransposeSl (Fin 2) ℚ
  let B := traceBilinFormSl (Fin 2) ℚ
  let m : sl (Fin 2) ℚ := single (0 : Fin 2) 1 (by decide) 1 - single 1 0 (by decide) 1
  have hm : m ∈ σ.toLieHom.fixedSubalgebra := by
    rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, m]
  refine ⟨hm, fun hiso ↦ ?_⟩
  let y : sl (Fin 2) ℚ := singleSubSingle (0 : Fin 2) 1 (1 : ℚ)
  let z : sl (Fin 2) ℚ := single (0 : Fin 2) 1 (by decide) 1 + single 1 0 (by decide) 1
  have hy : y ∈ σ.antiFixedSubmodule := by
    rw [LieEquiv.mem_antiFixedSubmodule_iff]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, y]
  have hz : z ∈ σ.antiFixedSubmodule := by
    rw [LieEquiv.mem_antiFixedSubmodule_iff]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, z]
  have hval : (B.dualOfForm m).kksForm (Submodule.Quotient.mk y) (Submodule.Quotient.mk z) = 0 :=
    hiso ⟨z, hz, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [LinearMap.BilinForm.kksForm_dualOfForm_mk] at hval
  norm_num [B, m, y, z, traceBilinFormSl_apply, LieRing.of_associative_ring_bracket,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at hval

/-- **Negative witness for `LieEquiv.IsInvolutive`**: on `sl (Fin 2) ℚ`, conjugation by
`diag(2, 1)` gives a Lie automorphism sending `(e, f, h) ↦ (2e, 2⁻¹ f, h)` that is not
involutive. -/
theorem exists_not_isInvolutive_sl_fin_two :
    ∃ σ : sl (Fin 2) ℚ ≃ₗ⁅ℚ⁆ sl (Fin 2) ℚ, ¬ σ.IsInvolutive := by
  let D : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![2, 1]
  let Dinv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![2⁻¹, 1]
  have hDD : D * Dinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hDD' : Dinv * D = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two]
  let conj (A B : Matrix (Fin 2) (Fin 2) ℚ) (hBA : B * A = 1) (X : sl (Fin 2) ℚ) : sl (Fin 2) ℚ :=
    ⟨A * (X : Matrix (Fin 2) (Fin 2) ℚ) * B, by
      rw [mem_sl_iff, Matrix.trace_mul_cycle, hBA, Matrix.one_mul, mem_sl_iff.mp X.property]⟩
  let σ : sl (Fin 2) ℚ ≃ₗ⁅ℚ⁆ sl (Fin 2) ℚ :=
    { toFun := conj D Dinv hDD'
      invFun := conj Dinv D hDD
      map_add' := fun X Y ↦ Subtype.ext (by simp [conj, mul_add, add_mul])
      map_smul' := fun c X ↦ Subtype.ext (by simp [conj])
      left_inv := fun X ↦ Subtype.ext (by
        change Dinv * (D * (X : Matrix (Fin 2) (Fin 2) ℚ) * Dinv) * D = X
        rw [← Matrix.mul_assoc Dinv (D * _), ← Matrix.mul_assoc Dinv D, hDD', Matrix.one_mul,
          Matrix.mul_assoc, hDD', Matrix.mul_one])
      right_inv := fun X ↦ Subtype.ext (by
        change D * (Dinv * (X : Matrix (Fin 2) (Fin 2) ℚ) * D) * Dinv = X
        rw [← Matrix.mul_assoc D (Dinv * _), ← Matrix.mul_assoc D Dinv, hDD, Matrix.one_mul,
          Matrix.mul_assoc, hDD, Matrix.mul_one])
      map_lie' := fun {X Y} ↦ Subtype.ext (by
        simp only [conj, sl_bracket, mul_sub, sub_mul, Matrix.mul_assoc]
        have h1 : Dinv * (D * ((Y : Matrix (Fin 2) (Fin 2) ℚ) * Dinv)) =
            (Y : Matrix (Fin 2) (Fin 2) ℚ) * Dinv := by
          rw [← Matrix.mul_assoc, hDD', Matrix.one_mul]
        have h2 : Dinv * (D * ((X : Matrix (Fin 2) (Fin 2) ℚ) * Dinv)) =
            (X : Matrix (Fin 2) (Fin 2) ℚ) * Dinv := by
          rw [← Matrix.mul_assoc, hDD', Matrix.one_mul]
        rw [h1, h2]) }
  refine ⟨σ, fun hσ ↦ ?_⟩
  let e : sl (Fin 2) ℚ := single (0 : Fin 2) 1 (by decide) 1
  have he := congrFun (congrFun (congrArg Subtype.val (hσ e)) 0) 1
  have hval : ((σ (σ e) : sl (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 4 := by
    change (D * (D * (e : Matrix (Fin 2) (Fin 2) ℚ) * Dinv) * Dinv) 0 1 = 4
    norm_num [D, Dinv, e, Matrix.mul_apply, Fin.sum_univ_two]
  have he01 : ((e : sl (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 1 := by
    norm_num [e]
  linarith

end MatrixWitnesses

end LieAlgebra.SpecialLinear
