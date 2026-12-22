module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.WittExtension
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Extension

/-!
# Radical Splittings and Witt's Extension Theorem for Bilinear Spaces

For a reflexive bilinear form `B : LinearMap.BilinForm R M` over a commutative ring `R`, `B`
descends along `LinearMap.ker B` to `LinearMap.BilinForm.IsRefl.quotientKer` on
`M ⧸ LinearMap.ker B`, and every complement `W` to `LinearMap.ker B` splits `(M, B)` as
`(LinearMap.ker B, 0) ⊥ (M ⧸ LinearMap.ker B, hB.quotientKer)`. We then establish **Witt's
extension theorem** from arbitrary subspaces in both the characteristic-free alternating setting and
the symmetric setting away from characteristic `2`, paired with an explicit characteristic-`2`
counterexample on `Fin 4 → ZMod 2`.

## Main declarations

* `LinearMap.BilinForm.IsRefl.quotientKer`, `IsRefl.quotientKer_def`, `isRefl_quotientKer`,
  `nondegenerate_quotientKer`, `isSymm_quotientKer_iff`, `isAlt_quotientKer_iff`,
  `restrictComplKerIsometryEquiv`, `restrictComplKerIsometryEquiv_def`,
  `kerProdQuotientKerIsometryEquiv`, `kerProdQuotientKerIsometryEquiv_def`,
  `equivalent_zero_prod_quotientKer`, `equivalent_iff_quotientKer_equivalent`,
  `IsometryEquiv.quotientKer`, `IsometryEquiv.quotientKer_def`, `Equivalent.quotientKer`.
* `LinearMap.BilinForm.IsAlt.exists_isometryEquiv_extend_self`, `exists_isometryGroup_extend`,
  `exists_isometryEquiv_extend_restrict`, `exists_isometryGroup_extend_restrict` (corollaries of
  upstream `LinearMap.BilinForm.IsAlt.exists_isometryEquiv_extend`).
* `LinearMap.BilinForm.IsSymm.exists_isometryEquiv_extend_self`, `exists_isometryGroup_extend`,
  `exists_isometryEquiv_extend`, `exists_isometryEquiv_extend_restrict`,
  `exists_isometryGroup_extend_restrict`, `exists_isometryEquiv_extend_self_of_ringChar_ne_two`,
  `exists_isometryGroup_extend_of_ringChar_ne_two`,
  `exists_isometryEquiv_extend_of_ringChar_ne_two`.
* `LinearMap.BilinForm.charTwoDotForm`, `charTwoDotForm_def`, `charTwoIsotropicVec₁`,
  `charTwoIsotropicVec₁_def`, `charTwoIsotropicVec₂`, `charTwoIsotropicVec₂_def`,
  `charTwoDotForm_restrict_span_vec₁`, `charTwoDotForm_restrict_span_vec₂`,
  `isometryEquiv_charTwoDotForm_vec₂`, `isometryGroup_charTwoDotForm_vec₂`,
  `charTwoIsotropicLineMap`, `charTwoIsotropicLineMap_def`,
  `not_exists_isometryEquiv_charTwoDotForm_vec₁_eq_vec₂`,
  `not_exists_isometryGroup_charTwoDotForm_vec₁_eq_vec₂`,
  `not_exists_isometryEquiv_extend_charTwoIsotropicLineMap`,
  `not_exists_isometryGroup_extend_charTwoIsotropicLineMap`,
  `exists_deg_symm_nontrivial_quotientKer_int`.
-/

@[expose] public section

namespace LinearMap.BilinForm

open Module

/-! ### Radical quotient nondegeneracy and complement splittings -/

section RadicalQuotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}

/-- The bilinear form descended from a reflexive bilinear form `B` onto `M ⧸ LinearMap.ker B`. -/
def IsRefl.quotientKer (hB : B.IsRefl) : LinearMap.BilinForm R (M ⧸ LinearMap.ker B) :=
  LinearMap.IsRefl.liftQ₂ B (LinearMap.ker B) hB le_rfl

/-- Explicit definition of `IsRefl.quotientKer`. -/
theorem IsRefl.quotientKer_def (hB : B.IsRefl) :
    hB.quotientKer = LinearMap.IsRefl.liftQ₂ B (LinearMap.ker B) hB le_rfl := rfl

/-- Evaluating `hB.quotientKer` on quotient classes recovers `B x y`. -/
@[simp, grind =] theorem IsRefl.quotientKer_mk_mk (hB : B.IsRefl) (x y : M) :
    hB.quotientKer (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y := rfl

/-- The descended bilinear form `hB.quotientKer` on `M ⧸ LinearMap.ker B` is reflexive. -/
theorem IsRefl.isRefl_quotientKer (hB : B.IsRefl) : hB.quotientKer.IsRefl := fun x y hxy ↦ by
  induction x using Submodule.Quotient.induction_on with | H u =>
  induction y using Submodule.Quotient.induction_on with | H v => exact hB u v hxy

/-- The descended bilinear form `hB.quotientKer` on `M ⧸ LinearMap.ker B` is nondegenerate. -/
theorem IsRefl.nondegenerate_quotientKer (hB : B.IsRefl) : hB.quotientKer.Nondegenerate := by
  have hleft : hB.quotientKer.SeparatingLeft := fun x hx ↦ by
    induction x using Submodule.Quotient.induction_on with | H u =>
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    exact LinearMap.ext fun v ↦ hx (Submodule.Quotient.mk v)
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ hB.isRefl_quotientKer x y (hy x)⟩

/-- The descended bilinear form `hB.quotientKer` is symmetric if and only if `B` is symmetric. -/
@[simp, grind =] theorem IsRefl.isSymm_quotientKer_iff (hB : B.IsRefl) :
    hB.quotientKer.IsSymm ↔ B.IsSymm := by
  refine ⟨fun h ↦ ⟨fun x y ↦ h.eq (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)⟩,
    fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  induction x using Submodule.Quotient.induction_on with | H u =>
  induction y using Submodule.Quotient.induction_on with | H v => exact h.eq u v

/-- The descended bilinear form `hB.quotientKer` is alternating if and only if `B` is. -/
@[simp, grind =] theorem IsRefl.isAlt_quotientKer_iff (hB : B.IsRefl) :
    hB.quotientKer.IsAlt ↔ B.IsAlt := by
  refine ⟨fun h x ↦ h (Submodule.Quotient.mk x), fun h x ↦ ?_⟩
  induction x using Submodule.Quotient.induction_on with | H u => exact h u

private lemma symm_quotientEquivOfIsCompl_projectionOnto_eq_mk
    {P W : Submodule R M} (hW : IsCompl P W) (z : M) :
    (P.quotientEquivOfIsCompl W hW).symm (W.projectionOnto P hW.symm z) =
      Submodule.Quotient.mk z := by
  have hw : (P.quotientEquivOfIsCompl W hW).symm (W.projectionOnto P hW.symm z) =
      Submodule.Quotient.mk (W.projection P hW.symm z) :=
    LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hW)
      (W.projectionOnto P hW.symm z)
  rw [hw, Submodule.Quotient.eq, ← neg_sub]
  exact neg_mem (Submodule.sub_projection_mem hW.symm z)

/-- Restricting the quotient map to a complement `W` of `LinearMap.ker B` gives an isometric
isomorphism `(W, B.restrict W) ≃ (M ⧸ LinearMap.ker B, hB.quotientKer)`. -/
noncomputable def IsRefl.restrictComplKerIsometryEquiv (hB : B.IsRefl)
    {W : Submodule R M} (hW : IsCompl (LinearMap.ker B) W) :
    (B.restrict W).IsometryEquiv hB.quotientKer where
  toLinearEquiv := ((LinearMap.ker B).quotientEquivOfIsCompl W hW).symm
  map_app' n m := by
    change hB.quotientKer (((LinearMap.ker B).quotientEquivOfIsCompl W hW).symm n)
      (((LinearMap.ker B).quotientEquivOfIsCompl W hW).symm m) = _
    have hn : ((LinearMap.ker B).quotientEquivOfIsCompl W hW).symm n =
        (Submodule.Quotient.mk (n : M) : M ⧸ LinearMap.ker B) :=
      LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hW) n
    have hm : ((LinearMap.ker B).quotientEquivOfIsCompl W hW).symm m =
        (Submodule.Quotient.mk (m : M) : M ⧸ LinearMap.ker B) :=
      LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hW) m
    rw [hn, hm, hB.quotientKer_mk_mk, restrict_apply, LinearMap.domRestrict_apply]

/-- Underlying linear equivalence of `IsRefl.restrictComplKerIsometryEquiv`. -/
theorem IsRefl.restrictComplKerIsometryEquiv_def (hB : B.IsRefl)
    {W : Submodule R M} (hW : IsCompl (LinearMap.ker B) W) :
    (hB.restrictComplKerIsometryEquiv hW).toLinearEquiv =
      ((LinearMap.ker B).quotientEquivOfIsCompl W hW).symm := rfl

/-- Applying `hB.restrictComplKerIsometryEquiv hW` sends `w : W` to `Submodule.Quotient.mk w`. -/
@[simp, grind =] theorem IsRefl.restrictComplKerIsometryEquiv_apply (hB : B.IsRefl)
    {W : Submodule R M} (hW : IsCompl (LinearMap.ker B) W) (w : W) :
    hB.restrictComplKerIsometryEquiv hW w = (Submodule.Quotient.mk (w : M) : M ⧸ LinearMap.ker B) :=
  LinearMap.congr_fun (Submodule.toLinearMap_symm_quotientEquivOfIsCompl hW) w

/-- Applying the inverse of `hB.restrictComplKerIsometryEquiv hW` uses `quotientEquivOfIsCompl`. -/
@[simp, grind =] theorem IsRefl.restrictComplKerIsometryEquiv_symm_apply (hB : B.IsRefl)
    {W : Submodule R M} (hW : IsCompl (LinearMap.ker B) W) (x : M ⧸ LinearMap.ker B) :
    (hB.restrictComplKerIsometryEquiv hW).symm x =
      (LinearMap.ker B).quotientEquivOfIsCompl W hW x := rfl

/-- Given a complement `W` to `LinearMap.ker B`, `(M, B)` splits isometrically as
`(LinearMap.ker B, 0) ⊥ (M ⧸ LinearMap.ker B, hB.quotientKer)`. -/
noncomputable def IsRefl.kerProdQuotientKerIsometryEquiv (hB : B.IsRefl)
    {W : Submodule R M} (hW : IsCompl (LinearMap.ker B) W) :
    B.IsometryEquiv ((0 : LinearMap.BilinForm R (LinearMap.ker B)).prod hB.quotientKer) where
  toLinearEquiv := ((LinearMap.ker B).prodEquivOfIsCompl W hW).symm.trans
    (LinearEquiv.prodCongr (LinearEquiv.refl R (LinearMap.ker B))
      ((LinearMap.ker B).quotientEquivOfIsCompl W hW).symm)
  map_app' n m := by
    let e := ((LinearMap.ker B).prodEquivOfIsCompl W hW).symm.trans
      (LinearEquiv.prodCongr (LinearEquiv.refl R (LinearMap.ker B))
        ((LinearMap.ker B).quotientEquivOfIsCompl W hW).symm)
    have he_snd (z : M) : (e z).2 = Submodule.Quotient.mk z := by
      change ((LinearMap.ker B).quotientEquivOfIsCompl W hW).symm
        (((LinearMap.ker B).prodEquivOfIsCompl W hW).symm z).2 = Submodule.Quotient.mk z
      rw [Submodule.prodEquivOfIsCompl_symm_apply]
      exact symm_quotientEquivOfIsCompl_projectionOnto_eq_mk hW z
    change ((0 : LinearMap.BilinForm R (LinearMap.ker B)).prod hB.quotientKer) (e n) (e m) = B n m
    rw [prod_apply, LinearMap.zero_apply, LinearMap.zero_apply, zero_add, he_snd, he_snd,
      hB.quotientKer_mk_mk]

/-- Underlying linear equivalence of `IsRefl.kerProdQuotientKerIsometryEquiv`. -/
theorem IsRefl.kerProdQuotientKerIsometryEquiv_def (hB : B.IsRefl)
    {W : Submodule R M} (hW : IsCompl (LinearMap.ker B) W) :
    (hB.kerProdQuotientKerIsometryEquiv hW).toLinearEquiv =
      ((LinearMap.ker B).prodEquivOfIsCompl W hW).symm.trans
        (LinearEquiv.prodCongr (LinearEquiv.refl R (LinearMap.ker B))
          ((LinearMap.ker B).quotientEquivOfIsCompl W hW).symm) := rfl

/-- Applying `hB.kerProdQuotientKerIsometryEquiv hW` splits `x` into its radical projection and
its quotient class. -/
@[simp, grind =] theorem IsRefl.kerProdQuotientKerIsometryEquiv_apply (hB : B.IsRefl)
    {W : Submodule R M} (hW : IsCompl (LinearMap.ker B) W) (x : M) :
    hB.kerProdQuotientKerIsometryEquiv hW x =
      ((LinearMap.ker B).projectionOnto W hW x, Submodule.Quotient.mk x) := by
  refine Prod.ext rfl ?_
  change ((LinearMap.ker B).quotientEquivOfIsCompl W hW).symm
    (((LinearMap.ker B).prodEquivOfIsCompl W hW).symm x).2 = Submodule.Quotient.mk x
  rw [Submodule.prodEquivOfIsCompl_symm_apply]
  exact symm_quotientEquivOfIsCompl_projectionOnto_eq_mk hW x

/-- Applying the inverse of `hB.kerProdQuotientKerIsometryEquiv hW` adds the radical element and
the complement lift of the quotient class. -/
@[simp, grind =] theorem IsRefl.kerProdQuotientKerIsometryEquiv_symm_apply (hB : B.IsRefl)
    {W : Submodule R M} (hW : IsCompl (LinearMap.ker B) W)
    (p : LinearMap.ker B × (M ⧸ LinearMap.ker B)) :
    (hB.kerProdQuotientKerIsometryEquiv hW).symm p =
      (p.1 : M) + ((LinearMap.ker B).quotientEquivOfIsCompl W hW p.2 : M) := rfl

end RadicalQuotient

section QuotientDescent

variable {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  {B₁ : LinearMap.BilinForm R M₁} {B₂ : LinearMap.BilinForm R M₂} {B₃ : LinearMap.BilinForm R M₃}

/-- Any isometric isomorphism `(M₁, B₁) ≃ (M₂, B₂)` between reflexive bilinear modules descends to
an isometric isomorphism of their nondegenerate radical quotients. -/
def IsometryEquiv.quotientKer {hB₁ : B₁.IsRefl} {hB₂ : B₂.IsRefl}
    (e : B₁.IsometryEquiv B₂) : hB₁.quotientKer.IsometryEquiv hB₂.quotientKer where
  toLinearEquiv := Submodule.Quotient.equiv (LinearMap.ker B₁) (LinearMap.ker B₂)
    e.toLinearEquiv e.map_ker
  map_app' n m := by
    induction n using Submodule.Quotient.induction_on with | H u =>
    induction m using Submodule.Quotient.induction_on with | H v =>
    change hB₂.quotientKer (Submodule.Quotient.mk (e u)) (Submodule.Quotient.mk (e v)) = _
    rw [hB₂.quotientKer_mk_mk, hB₁.quotientKer_mk_mk, e.map_app]

/-- Underlying linear equivalence of `IsometryEquiv.quotientKer`. -/
theorem IsometryEquiv.quotientKer_def {hB₁ : B₁.IsRefl} {hB₂ : B₂.IsRefl}
    (e : B₁.IsometryEquiv B₂) : (e.quotientKer (hB₁ := hB₁) (hB₂ := hB₂)).toLinearEquiv =
      Submodule.Quotient.equiv (LinearMap.ker B₁) (LinearMap.ker B₂) e.toLinearEquiv e.map_ker :=
  rfl

/-- `IsometryEquiv.quotientKer` maps quotient classes via `e`. -/
@[simp, grind =]
theorem IsometryEquiv.quotientKer_mk {hB₁ : B₁.IsRefl} {hB₂ : B₂.IsRefl}
    (e : B₁.IsometryEquiv B₂) (x : M₁) :
    e.quotientKer (hB₁ := hB₁) (hB₂ := hB₂) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e x) := rfl

/-- Inverting `e.quotientKer` agrees with `e.symm.quotientKer`. -/
@[simp, grind =] theorem IsometryEquiv.quotientKer_symm {hB₁ : B₁.IsRefl} {hB₂ : B₂.IsRefl}
    (e : B₁.IsometryEquiv B₂) : (e.quotientKer (hB₁ := hB₁) (hB₂ := hB₂)).symm =
      e.symm.quotientKer (hB₁ := hB₂) (hB₂ := hB₁) :=
  DFunLike.ext _ _ fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl

/-- Descending the identity isometry yields the identity on the radical quotient. -/
@[simp, grind =] theorem IsometryEquiv.quotientKer_refl (hB₁ : B₁.IsRefl) :
    (IsometryEquiv.refl B₁).quotientKer (hB₁ := hB₁) (hB₂ := hB₁) =
      IsometryEquiv.refl hB₁.quotientKer :=
  DFunLike.ext _ _ fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl

/-- Descending a composition of isometries agrees with composing the descended isometries. -/
@[simp, grind =] theorem IsometryEquiv.quotientKer_trans {hB₁ : B₁.IsRefl} {hB₂ : B₂.IsRefl}
    {hB₃ : B₃.IsRefl} (e₁ : B₁.IsometryEquiv B₂) (e₂ : B₂.IsometryEquiv B₃) :
    (e₁.trans e₂).quotientKer (hB₁ := hB₁) (hB₂ := hB₃) =
      (e₁.quotientKer (hB₁ := hB₁) (hB₂ := hB₂)).trans
        (e₂.quotientKer (hB₁ := hB₂) (hB₂ := hB₃)) :=
  DFunLike.ext _ _ fun x ↦ Submodule.Quotient.induction_on _ x fun _ ↦ rfl

/-- Equivalent reflexive bilinear modules have equivalent radical quotients. -/
theorem Equivalent.quotientKer {hB₁ : B₁.IsRefl} {hB₂ : B₂.IsRefl}
    (h : B₁.Equivalent B₂) : hB₁.quotientKer.Equivalent hB₂.quotientKer :=
  h.map IsometryEquiv.quotientKer

end QuotientDescent

section FieldRadical

variable {K V V₁ V₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  {B : LinearMap.BilinForm K V} {B₁ : LinearMap.BilinForm K V₁} {B₂ : LinearMap.BilinForm K V₂}

/-- Over a field, every reflexive bilinear space splits isometrically as
`(LinearMap.ker B, 0) ⊥ (V ⧸ LinearMap.ker B, hB.quotientKer)`. -/
theorem IsRefl.equivalent_zero_prod_quotientKer (hB : B.IsRefl) :
    B.Equivalent ((0 : LinearMap.BilinForm K (LinearMap.ker B)).prod hB.quotientKer) :=
  let ⟨_, hW⟩ := (LinearMap.ker B).exists_isCompl; ⟨hB.kerProdQuotientKerIsometryEquiv hW⟩

/-- Two finite-dimensional reflexive bilinear spaces of equal dimension over a field are
isometrically equivalent if and only if their nondegenerate radical quotients are equivalent. -/
theorem IsRefl.equivalent_iff_quotientKer_equivalent
    [FiniteDimensional K V₁] [FiniteDimensional K V₂] (hB₁ : B₁.IsRefl) (hB₂ : B₂.IsRefl)
    (hdim : finrank K V₁ = finrank K V₂) :
    B₁.Equivalent B₂ ↔ hB₁.quotientKer.Equivalent hB₂.quotientKer := by
  refine ⟨Equivalent.quotientKer, fun ⟨e⟩ ↦ ?_⟩
  have hq := e.toLinearEquiv.finrank_eq
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker B₁)
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.ker B₂)
  let e₀ : LinearMap.ker B₁ ≃ₗ[K] LinearMap.ker B₂ := LinearEquiv.ofFinrankEq _ _ (by omega)
  let eProd : ((0 : LinearMap.BilinForm K (LinearMap.ker B₁)).prod hB₁.quotientKer).IsometryEquiv
      ((0 : LinearMap.BilinForm K (LinearMap.ker B₂)).prod hB₂.quotientKer) :=
    { toLinearEquiv := LinearEquiv.prodCongr e₀ e.toLinearEquiv
      map_app' := fun n m ↦ by
        change ((0 : LinearMap.BilinForm K (LinearMap.ker B₂)).prod hB₂.quotientKer)
          (e₀ n.1, e n.2) (e₀ m.1, e m.2) = _
        simp only [prod_apply, LinearMap.zero_apply, e.map_app] }
  obtain ⟨W₁, hW₁⟩ := (LinearMap.ker B₁).exists_isCompl
  obtain ⟨W₂, hW₂⟩ := (LinearMap.ker B₂).exists_isCompl
  exact ⟨(hB₁.kerProdQuotientKerIsometryEquiv hW₁).trans
    (eProd.trans (hB₂.kerProdQuotientKerIsometryEquiv hW₂).symm)⟩

end FieldRadical

/-! ### Characteristic-free symplectic Witt extension theorem -/

section SymplecticWitt

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

/-- Single-space symplectic Witt extension on `(V, B)` over any field `K`. -/
theorem IsAlt.exists_isometryEquiv_extend_self [FiniteDimensional K V]
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {S : Submodule K V} (f : S →ₗ[K] V)
    (hf : Function.Injective f) (hfB : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ Φ : B.IsometryEquiv B, ∀ x : S, Φ x = f x :=
  hB.exists_isometryEquiv_extend hnd hB hnd rfl f hf hfB

/-- Single-space symplectic Witt extension into `B.isometryGroup`. -/
theorem IsAlt.exists_isometryGroup_extend [FiniteDimensional K V]
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {S : Submodule K V} (f : S →ₗ[K] V)
    (hf : Function.Injective f) (hfB : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ Φ : B.isometryGroup, ∀ x : S, (Φ : V ≃ₗ[K] V) x = f x := by
  obtain ⟨Φ, hΦ⟩ := hB.exists_isometryEquiv_extend_self hnd f hf hfB
  exact ⟨(isometryGroupEquivIsometryEquiv B).symm Φ, fun x ↦
    (congrFun (coe_isometryGroupEquivIsometryEquiv_symm B Φ) x).trans (hΦ x)⟩

/-- Every isometric isomorphism between two subspaces `S, T ≤ V` of a finite-dimensional
nondegenerate alternating bilinear space `(V, B)` extends to `Φ : B.IsometryEquiv B`. -/
theorem IsAlt.exists_isometryEquiv_extend_restrict [FiniteDimensional K V]
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {S T : Submodule K V}
    (e : (B.restrict S).IsometryEquiv (B.restrict T)) :
    ∃ Φ : B.IsometryEquiv B, ∀ x : S, Φ x = e x :=
  hB.exists_isometryEquiv_extend_self hnd (T.subtype ∘ₗ e.toLinearEquiv.toLinearMap)
    (T.injective_subtype.comp e.injective) fun x y ↦ e.map_app y x

/-- Every isometric isomorphism between two subspaces `S, T ≤ V` of a finite-dimensional
nondegenerate alternating bilinear space `(V, B)` extends to an element of `B.isometryGroup`. -/
theorem IsAlt.exists_isometryGroup_extend_restrict [FiniteDimensional K V]
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {S T : Submodule K V}
    (e : (B.restrict S).IsometryEquiv (B.restrict T)) :
    ∃ Φ : B.isometryGroup, ∀ x : S, (Φ : V ≃ₗ[K] V) x = e x :=
  hB.exists_isometryGroup_extend hnd (T.subtype ∘ₗ e.toLinearEquiv.toLinearMap)
    (T.injective_subtype.comp e.injective) fun x y ↦ e.map_app y x

end SymplecticWitt

/-! ### Symmetric Witt extension theorem away from characteristic `2` -/

section SymmetricWittHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

private lemma radical_sup_hyperbolic_partner_eq (hB : B.IsSymm)
    {U : Submodule K V} {u v : V} (hu_orth : u ∈ B.orthogonal U) (hv_orth : v ∈ B.orthogonal U)
    (huv : B u v = 1) (huu : B u u = 0) :
    (U ⊔ (K ∙ u) ⊔ (K ∙ v)) ⊓ B.orthogonal (U ⊔ (K ∙ u) ⊔ (K ∙ v)) = U ⊓ B.orthogonal U := by
  set S' := U ⊔ (K ∙ u) ⊔ (K ∙ v)
  apply le_antisymm
  · rintro x ⟨hxS', hxO⟩
    obtain ⟨s, hs, yv, hyv, rfl⟩ := Submodule.mem_sup.mp hxS'
    obtain ⟨w, hw, yu, hyu, rfl⟩ := Submodule.mem_sup.mp hs
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hyu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hyv
    have huS' : u ∈ S' :=
      Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
    have hvS' : v ∈ S' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    have hb0 : b = 0 := by
      have h := mem_orthogonal_iff.mp hxO u huS'
      rwa [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hB.eq u w, mem_orthogonal_iff.mp hu_orth w hw, huu, huv, mul_zero, mul_one,
        add_zero, zero_add] at h
    have ha0 : a = 0 := by
      have h := mem_orthogonal_iff.mp hxO v hvS'
      rwa [hb0, zero_smul, add_zero, map_add, map_smul, smul_eq_mul,
        hB.eq v w, mem_orthogonal_iff.mp hv_orth w hw, hB.eq v u, huv, mul_one, zero_add] at h
    rw [ha0, hb0, zero_smul, zero_smul, add_zero, add_zero] at hxO ⊢
    exact ⟨hw, B.orthogonal_le (le_sup_left.trans le_sup_left) hxO⟩
  · rintro x ⟨hxU, hxO⟩
    refine ⟨Submodule.mem_sup_left (Submodule.mem_sup_left hxU),
      mem_orthogonal_iff.mpr fun y hy ↦ ?_⟩
    obtain ⟨s, hs, yv, hyv, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨w, hw, yu, hyu, rfl⟩ := Submodule.mem_sup.mp hs
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hyu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hyv
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      mem_orthogonal_iff.mp hxO w hw, hB.eq u x, mem_orthogonal_iff.mp hu_orth x hxU,
      hB.eq v x, mem_orthogonal_iff.mp hv_orth x hxU, mul_zero, add_zero]

end SymmetricWittHelpers

section SymmetricWitt

variable {K V V₁ V₂ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  {B : LinearMap.BilinForm K V} {B₁ : LinearMap.BilinForm K V₁} {B₂ : LinearMap.BilinForm K V₂}

private lemma supSpanSingleton_isometry_of_eq
    (g : V₁ →ₗ.[K] V₂) (hiso : ∀ x y : g.domain, B₂ (g x) (g y) = B₁ x y)
    {v : V₁} {v' : V₂} (hv : v ∉ g.domain) (hvv : B₁ v v = 0) (hv'v' : B₂ v' v' = 0)
    (hpair₁ : ∀ s : g.domain, B₂ (g s) v' = B₁ s v)
    (hpair₂ : ∀ s : g.domain, B₂ v' (g s) = B₁ v s)
    (x y : (g.supSpanSingleton v v' hv).domain) :
    B₂ (g.supSpanSingleton v v' hv x) (g.supSpanSingleton v v' hv y) = B₁ x y := by
  obtain ⟨s, c, hx, hgx⟩ := LinearPMap.exists_eq_add_smul_supSpanSingleton g v' hv x
  obtain ⟨t, d, hy, hgy⟩ := LinearPMap.exists_eq_add_smul_supSpanSingleton g v' hv y
  simp only [RingHom.id_apply] at hgx hgy
  rw [hgx, hgy, hx, hy]
  have h₁ := hpair₁ s; have h₂ := hpair₂ t; have h₃ := hiso s t
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hvv, hv'v'] at h₁ h₂ h₃ ⊢
  rw [h₁, h₂, h₃]

private theorem exists_isometryEquiv_extend_of_nondegenerate_restrict [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) {S : Submodule K V} (f : S →ₗ[K] V)
    (hf : Function.Injective f) (hiso : ∀ x y : S, B (f x) (f y) = B x y)
    (hS : (B.restrict S).Nondegenerate) :
    ∃ Φ : B.IsometryEquiv B, ∀ x : S, Φ x = f x := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let qIso : (B.toQuadraticMap.restrict S).IsometryEquiv
      (B.toQuadraticMap.restrict (LinearMap.range f)) :=
    { toLinearEquiv := LinearEquiv.ofInjective f hf, map_app' := fun x ↦ hiso x x }
  have hflipS : LinearMap.flip (B.restrict S) = B.restrict S :=
    LinearMap.ext₂ fun x y ↦ (hB.restrict S).eq y x
  have hQ_S : (B.restrict S).toQuadraticMap = B.toQuadraticMap.restrict S := rfl
  obtain ⟨eQ, heQ⟩ := qIso.exists_extension (hQ_S ▸ hS.toQuadraticMap hflipS)
  have hassoc := congrArg (QuadraticMap.associated (R := K))
    (QuadraticMap.ext eQ.map_app :
      B.toQuadraticMap.comp eQ.toLinearEquiv.toLinearMap = B.toQuadraticMap)
  rw [QuadraticMap.associated_comp, QuadraticMap.associated_left_inverse K hB.eq] at hassoc
  exact ⟨{ toLinearEquiv := eQ.toLinearEquiv
           map_app' := fun x y ↦ LinearMap.congr_fun₂ hassoc x y }, heQ⟩

private lemma exists_hyperbolic_partner [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {U : Submodule K V} {u : V} (huU : u ∉ U) (hu_orth : u ∈ B.orthogonal U) (huu : B u u = 0) :
    ∃ v : V, v ∈ B.orthogonal U ∧ B u v = 1 ∧ B v v = 0 ∧ v ∉ U ⊔ (K ∙ u) := by
  have hlt : U < U ⊔ (K ∙ u) := lt_of_le_of_ne le_sup_left
    fun h ↦ huU (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
  have hle_top := (U ⊔ (K ∙ u)).finrank_le
  have horth_lt : B.orthogonal (U ⊔ (K ∙ u)) < B.orthogonal U :=
    lt_of_le_of_ne (B.orthogonal_le le_sup_left) fun h ↦ by
      have h1 := B.finrank_orthogonal hnd U
      have h2' := B.finrank_orthogonal hnd (U ⊔ (K ∙ u)); rw [h] at h2'; omega
  obtain ⟨z, hzU, hzS⟩ := not_le_iff_exists_mem_notMem.1 horth_lt.not_ge
  have huz : B u z ≠ 0 := fun huz0 ↦ hzS <| mem_orthogonal_iff.mpr fun y hy ↦ by
    obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      mem_orthogonal_iff.mp hzU w hw, huz0, mul_zero, add_zero]
  let z₁ : V := (B u z)⁻¹ • z
  have hz₁U : z₁ ∈ B.orthogonal U := Submodule.smul_mem _ _ hzU
  have huz₁ : B u z₁ = 1 := by simp [z₁, inv_mul_cancel₀ huz]
  let v : V := z₁ - (2⁻¹ * B z₁ z₁) • u
  have hvU : v ∈ B.orthogonal U := Submodule.sub_mem _ hz₁U (Submodule.smul_mem _ _ hu_orth)
  have huv : B u v = 1 := by simp [v, huz₁, huu]
  have hvv : B v v = 0 := by
    simp only [v, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hB.eq z₁ u, huz₁, huu, mul_zero, mul_one]
    have h2' : 2 * (2⁻¹ * B z₁ z₁) = B z₁ z₁ := by rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    linear_combination -h2'
  refine ⟨v, hvU, huv, hvv, fun hv_mem ↦ ?_⟩
  obtain ⟨w, hw, y, hy, hwy⟩ := Submodule.mem_sup.mp hv_mem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hpair : B u v = 0 := by
    rw [← hwy, map_add, map_smul, smul_eq_mul, hB.eq u w, mem_orthogonal_iff.mp hu_orth w hw,
      huu, mul_zero, add_zero]
  exact one_ne_zero (huv.symm.trans hpair)

private lemma finrank_radical_compl_line [FiniteDimensional K V] (hB : B.IsSymm)
    {S : Submodule K V} {U_S : Submodule K S} {u₀ : S} (hu₀_ne : u₀ ≠ 0)
    (hu_orth : (u₀ : V) ∈ B.orthogonal S) (hcompl : IsCompl (K ∙ u₀) U_S) {r : ℕ}
    (hr : finrank K ↥(S ⊓ B.orthogonal S) = r + 1) :
    finrank K ↥(U_S.map S.subtype ⊓ B.orthogonal (U_S.map S.subtype)) = r := by
  set U := U_S.map S.subtype; set u : V := (u₀ : V)
  have hu_ne : u ≠ 0 := fun h ↦ hu₀_ne (Subtype.ext h)
  have hS_eq : S = (K ∙ u) ⊔ U := by
    have hmap := congrArg (Submodule.map S.subtype) hcompl.sup_eq_top
    rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype,
      Submodule.map_span, Set.image_singleton] at hmap; exact hmap.symm
  have hdisj : (K ∙ u) ⊓ (U ⊓ B.orthogonal U) = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨hku, hxU, -⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hku
    obtain ⟨w, hw, hw_eq⟩ := Submodule.mem_map.mp hxU
    have hw_eq' : w = c • u₀ := Subtype.ext hw_eq
    have hmem : c • u₀ ∈ (K ∙ u₀) ⊓ U_S :=
      ⟨Submodule.smul_mem _ c (Submodule.mem_span_singleton_self u₀), hw_eq' ▸ hw⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
  have hsup : (K ∙ u) ⊔ (U ⊓ B.orthogonal U) = S ⊓ B.orthogonal S := by
    apply le_antisymm
    · refine sup_le ((Submodule.span_singleton_le_iff_mem u _).mpr ⟨u₀.property, hu_orth⟩) ?_
      rintro z ⟨hzU, hzO⟩
      rw [Submodule.mem_inf, mem_orthogonal_iff]
      refine ⟨(Submodule.map_subtype_le S U_S) hzU, fun y hy ↦ ?_⟩
      rw [hS_eq] at hy
      obtain ⟨ku, hku, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hku
      have hwx0 := mem_orthogonal_iff.mp hzO w hw
      have huz0 := (hB.eq u z).trans
        (mem_orthogonal_iff.mp hu_orth z ((Submodule.map_subtype_le S U_S) hzU))
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hwx0, huz0, mul_zero, add_zero]
    · rintro z ⟨hzS, hzO⟩; rw [hS_eq] at hzS
      obtain ⟨ku, hku, w, hw, rfl⟩ := Submodule.mem_sup.mp hzS
      refine Submodule.add_mem_sup hku ⟨hw, ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hku
      have hw_orth : w ∈ B.orthogonal S := by
        simpa using Submodule.sub_mem _ hzO (Submodule.smul_mem _ c hu_orth)
      exact B.orthogonal_le (Submodule.map_subtype_le S U_S) hw_orth
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ u) (U ⊓ B.orthogonal U)
  rw [hsup, hdisj, finrank_bot, add_zero, finrank_span_singleton hu_ne, hr] at hdim; omega

private theorem exists_symm_isometryEquiv_extend_aux [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate) :
    ∀ (r : ℕ) (g : V →ₗ.[K] V),
      finrank K ↥(g.domain ⊓ B.orthogonal g.domain) = r → Function.Injective g →
      (∀ x y : g.domain, B (g x) (g y) = B x y) →
      ∃ Φ : B.IsometryEquiv B, ∀ x : g.domain, Φ x = g x := by
  intro r; induction r with
  | zero =>
    intro g hr hinj hiso
    exact exists_isometryEquiv_extend_of_nondegenerate_restrict h2 hB g.toFun hinj hiso
      (B.nondegenerate_restrict_of_disjoint_orthogonal hB.isRefl
        (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hr)))
  | succ r ih =>
    intro g hr hinj hiso
    set S := g.domain
    have hrad_ne : S ⊓ B.orthogonal S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hr; omega
    obtain ⟨u, ⟨huS, hu_orth_S⟩, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrad_ne
    let u₀ : S := ⟨u, huS⟩
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ hu_ne (congrArg Subtype.val h)
    obtain ⟨U_S, hcompl⟩ := (K ∙ u₀).exists_isCompl
    have hu₀_not_US : u₀ ∉ U_S := fun hmem ↦ hu₀_ne <|
      Submodule.disjoint_def.mp hcompl.disjoint u₀ (Submodule.mem_span_singleton_self u₀) hmem
    have huu : B u u = 0 := mem_orthogonal_iff.mp hu_orth_S u huS
    set U : Submodule K V := U_S.map S.subtype
    have hS_eq : S = U ⊔ (K ∙ u) := by
      have hmap := congrArg (Submodule.map S.subtype) hcompl.symm.sup_eq_top
      rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype,
        Submodule.map_span, Set.image_singleton] at hmap; exact hmap.symm
    have hu_not_U : u ∉ U := fun ⟨x, hx, hxu⟩ ↦ hu₀_not_US ((Subtype.ext hxu : x = u₀) ▸ hx)
    have hu_orth_U : u ∈ B.orthogonal U :=
      B.orthogonal_le (Submodule.map_subtype_le S U_S) hu_orth_S
    obtain ⟨v, hvU, huv, hvv, hv_not_S⟩ :=
      exists_hyperbolic_partner h2 hB hnd hu_not_U hu_orth_U huu
    rw [← hS_eq] at hv_not_S
    set U' : Submodule K V := U_S.map g.toFun
    have hT_eq : LinearMap.range g.toFun = U' ⊔ (K ∙ g u₀) := by
      rw [← Submodule.map_top g.toFun, ← hcompl.symm.sup_eq_top, Submodule.map_sup,
        Submodule.map_span, Set.image_singleton]; rfl
    have hu'_not_U' : g u₀ ∉ U' := fun ⟨x, hx, hxu⟩ ↦ hu₀_not_US (hinj hxu ▸ hx)
    have hu'_orth_U' : g u₀ ∈ B.orthogonal U' := by
      rw [mem_orthogonal_iff]; rintro _ ⟨x, _, rfl⟩
      change B (g x) (g u₀) = 0; rw [hiso]; exact mem_orthogonal_iff.mp hu_orth_S x x.property
    obtain ⟨v', hv'U', hu'v', hv'v', hv'_not_T⟩ :=
      exists_hyperbolic_partner h2 hB hnd hu'_not_U' hu'_orth_U' ((hiso u₀ u₀).trans huu)
    rw [← hT_eq] at hv'_not_T
    have hpair : ∀ s : S, B (g s) v' = B s v := fun s ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ :=
        Submodule.mem_sup.mp (hcompl.symm.sup_eq_top ▸ Submodule.mem_top (x := s))
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hgx0 : B (g x) v' = 0 := mem_orthogonal_iff.mp hv'U' (g x) (Submodule.mem_map_of_mem hx)
      have hx0 : B (x : V) v = 0 := mem_orthogonal_iff.mp hvU x (Submodule.mem_map_of_mem hx)
      have hgu0 : B (g u₀) v' = 1 := hu'v'
      change B (g.toFun (x + c • u₀)) v' = B ((x : V) + c • u) v
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearPMap.toFun_eq_coe, hgx0, hx0, hgu0, huv]
    let g' := g.supSpanSingleton v v' hv_not_S
    have hg'_dom : g'.domain = U ⊔ (K ∙ u) ⊔ (K ∙ v) := by
      change S ⊔ (K ∙ v) = U ⊔ (K ∙ u) ⊔ (K ∙ v); rw [hS_eq]
    have hfin_g' : finrank K ↥(g'.domain ⊓ B.orthogonal g'.domain) = r := by
      rw [hg'_dom, radical_sup_hyperbolic_partner_eq hB hu_orth_U hvU huv huu]
      exact finrank_radical_compl_line hB hu₀_ne hu_orth_S hcompl hr
    obtain ⟨Φ, hext⟩ := ih g' hfin_g'
      (LinearPMap.supSpanSingleton_injective hinj hv_not_S hv'_not_T)
      (supSpanSingleton_isometry_of_eq g hiso hv_not_S hvv hv'v' hpair
        fun t ↦ by rw [hB.eq v' (g t), hpair t, hB.eq v t])
    exact ⟨Φ, fun x ↦ (hext ⟨x, Submodule.mem_sup_left x.property⟩).trans
      (LinearPMap.supSpanSingleton_apply_mk_of_mem g v' hv_not_S x.property)⟩

/-- **Symmetric Witt extension theorem for arbitrary subspaces (single-space form).** Over a field
`K` with `(2 : K) ≠ 0`, on a finite-dimensional nondegenerate symmetric bilinear space `(V, B)`,
every injective form-preserving linear map `f : S →ₗ[K] V` from any subspace `S ≤ V` extends to an
isometric automorphism `Φ : B.IsometryEquiv B`. -/
theorem IsSymm.exists_isometryEquiv_extend_self [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {S : Submodule K V} (f : S →ₗ[K] V) (hf : Function.Injective f)
    (hfB : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ Φ : B.IsometryEquiv B, ∀ x : S, Φ x = f x :=
  exists_symm_isometryEquiv_extend_aux h2 hB hnd _ ⟨S, f⟩ rfl hf hfB

/-- Single-space symmetric Witt extension into `B.isometryGroup` when `(2 : K) ≠ 0`. -/
theorem IsSymm.exists_isometryGroup_extend [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {S : Submodule K V} (f : S →ₗ[K] V) (hf : Function.Injective f)
    (hfB : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ Φ : B.isometryGroup, ∀ x : S, (Φ : V ≃ₗ[K] V) x = f x := by
  obtain ⟨Φ, hΦ⟩ := hB.exists_isometryEquiv_extend_self h2 hnd f hf hfB
  exact ⟨(isometryGroupEquivIsometryEquiv B).symm Φ, fun x ↦
    (congrFun (coe_isometryGroupEquivIsometryEquiv_symm B Φ) x).trans (hΦ x)⟩

/-- **Symmetric Witt extension theorem for arbitrary subspaces (two-space form).** Over a field `K`
with `(2 : K) ≠ 0`, if `(V₁, B₁)` is a finite-dimensional nondegenerate symmetric bilinear space
equivalent to `(V₂, B₂)`, every injective form-preserving linear map `f : S →ₗ[K] V₂` from any
subspace `S ≤ V₁` extends to an isometric isomorphism `Φ : B₁.IsometryEquiv B₂`. -/
theorem IsSymm.exists_isometryEquiv_extend [FiniteDimensional K V₁]
    (h2 : (2 : K) ≠ 0) (hB₁ : B₁.IsSymm) (hnd₁ : B₁.Nondegenerate) (hequiv : B₁.Equivalent B₂)
    {S : Submodule K V₁} (f : S →ₗ[K] V₂) (hf : Function.Injective f)
    (hfB : ∀ x y : S, B₂ (f x) (f y) = B₁ x y) :
    ∃ Φ : B₁.IsometryEquiv B₂, ∀ x : S, Φ x = f x := by
  obtain ⟨e⟩ := hequiv
  obtain ⟨Ψ, hΨ⟩ := hB₁.exists_isometryEquiv_extend_self h2 hnd₁
    (e.symm.toLinearEquiv.toLinearMap ∘ₗ f) (e.symm.injective.comp hf)
    fun x y ↦ (e.symm.map_app (f y) (f x)).trans (hfB x y)
  refine ⟨Ψ.trans e, fun x ↦ ?_⟩
  rw [IsometryEquiv.trans_apply, hΨ x, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    IsometryEquiv.coe_toLinearEquiv, e.apply_symm_apply]

/-- Every isometric isomorphism between two subspaces `S, T ≤ V` of a finite-dimensional
nondegenerate symmetric bilinear space `(V, B)` over `K` with `(2 : K) ≠ 0` extends to
`Φ : B.IsometryEquiv B`. -/
theorem IsSymm.exists_isometryEquiv_extend_restrict [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate) {S T : Submodule K V}
    (e : (B.restrict S).IsometryEquiv (B.restrict T)) :
    ∃ Φ : B.IsometryEquiv B, ∀ x : S, Φ x = e x :=
  hB.exists_isometryEquiv_extend_self h2 hnd (T.subtype ∘ₗ e.toLinearEquiv.toLinearMap)
    (T.injective_subtype.comp e.injective) fun x y ↦ e.map_app y x

/-- Every isometric isomorphism between two subspaces `S, T ≤ V` of a finite-dimensional
nondegenerate symmetric bilinear space `(V, B)` over `K` with `(2 : K) ≠ 0` extends to an element
of `B.isometryGroup`. -/
theorem IsSymm.exists_isometryGroup_extend_restrict [FiniteDimensional K V]
    (h2 : (2 : K) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate) {S T : Submodule K V}
    (e : (B.restrict S).IsometryEquiv (B.restrict T)) :
    ∃ Φ : B.isometryGroup, ∀ x : S, (Φ : V ≃ₗ[K] V) x = e x :=
  hB.exists_isometryGroup_extend h2 hnd (T.subtype ∘ₗ e.toLinearEquiv.toLinearMap)
    (T.injective_subtype.comp e.injective) fun x y ↦ e.map_app y x

/-- Single-space symmetric Witt extension on `(V, B)` over any field `K` with `ringChar K ≠ 2`. -/
theorem IsSymm.exists_isometryEquiv_extend_self_of_ringChar_ne_two [FiniteDimensional K V]
    (hchar : ringChar K ≠ 2) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {S : Submodule K V} (f : S →ₗ[K] V) (hf : Function.Injective f)
    (hfB : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ Φ : B.IsometryEquiv B, ∀ x : S, Φ x = f x :=
  hB.exists_isometryEquiv_extend_self (Ring.two_ne_zero hchar) hnd f hf hfB

/-- Single-space symmetric Witt extension into `B.isometryGroup` over any field `K` with
`ringChar K ≠ 2`. -/
theorem IsSymm.exists_isometryGroup_extend_of_ringChar_ne_two [FiniteDimensional K V]
    (hchar : ringChar K ≠ 2) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {S : Submodule K V} (f : S →ₗ[K] V) (hf : Function.Injective f)
    (hfB : ∀ x y : S, B (f x) (f y) = B x y) :
    ∃ Φ : B.isometryGroup, ∀ x : S, (Φ : V ≃ₗ[K] V) x = f x :=
  hB.exists_isometryGroup_extend (Ring.two_ne_zero hchar) hnd f hf hfB

/-- Two-space symmetric Witt extension over any field `K` with `ringChar K ≠ 2`. -/
theorem IsSymm.exists_isometryEquiv_extend_of_ringChar_ne_two [FiniteDimensional K V₁]
    (hchar : ringChar K ≠ 2) (hB₁ : B₁.IsSymm) (hnd₁ : B₁.Nondegenerate)
    (hequiv : B₁.Equivalent B₂) {S : Submodule K V₁} (f : S →ₗ[K] V₂)
    (hf : Function.Injective f) (hfB : ∀ x y : S, B₂ (f x) (f y) = B₁ x y) :
    ∃ Φ : B₁.IsometryEquiv B₂, ∀ x : S, Φ x = f x :=
  hB₁.exists_isometryEquiv_extend (Ring.two_ne_zero hchar) hnd₁ hequiv f hf hfB

end SymmetricWitt

/-! ### Characteristic-`2` counterexample on `(ZMod 2)⁴` and non-vacuity witnesses -/

section CharTwoCounterexample

/-- The standard dot-product bilinear form `B(x, y) = ∑ i, x i * y i` on `Fin 4 → ZMod 2`. -/
def charTwoDotForm : LinearMap.BilinForm (ZMod 2) (Fin 4 → ZMod 2) :=
  Matrix.toBilin' (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))

/-- Explicit matrix definition of `LinearMap.BilinForm.charTwoDotForm`. -/
theorem charTwoDotForm_def :
    charTwoDotForm = Matrix.toBilin' (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) := rfl

/-- Explicit coordinate sum formula for `charTwoDotForm`. -/
@[simp, grind =] theorem charTwoDotForm_apply (x y : Fin 4 → ZMod 2) :
    charTwoDotForm x y = ∑ i : Fin 4, x i * y i := by
  simp [charTwoDotForm, Matrix.toBilin'_apply', dotProduct]

/-- The dot-product form on `Fin 4 → ZMod 2` is symmetric. -/
theorem isSymm_charTwoDotForm : charTwoDotForm.IsSymm := ⟨fun x y ↦ by simp [mul_comm]⟩

/-- The dot-product form on `Fin 4 → ZMod 2` is nondegenerate. -/
theorem nondegenerate_charTwoDotForm : charTwoDotForm.Nondegenerate := by
  have hleft : charTwoDotForm.SeparatingLeft := fun x hx ↦ funext fun i ↦ by
    simpa [charTwoDotForm_apply, Pi.single_apply] using hx (Pi.single i 1)
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ isSymm_charTwoDotForm.eq x y ▸ hy x⟩

/-- First isotropic vector `w₁ = ![1, 1, 0, 0]` in `Fin 4 → ZMod 2`. -/
def charTwoIsotropicVec₁ : Fin 4 → ZMod 2 := ![1, 1, 0, 0]

/-- Explicit vector literal defining `charTwoIsotropicVec₁`. -/
theorem charTwoIsotropicVec₁_def : charTwoIsotropicVec₁ = (![1, 1, 0, 0] : Fin 4 → ZMod 2) := rfl

/-- Coordinate values of `charTwoIsotropicVec₁`. -/
@[simp, grind =] theorem charTwoIsotropicVec₁_apply (i : Fin 4) :
    charTwoIsotropicVec₁ i = (![1, 1, 0, 0] : Fin 4 → ZMod 2) i := rfl

/-- Characteristic isotropic vector `w₂ = ![1, 1, 1, 1]` in `Fin 4 → ZMod 2`. -/
def charTwoIsotropicVec₂ : Fin 4 → ZMod 2 := ![1, 1, 1, 1]

/-- Explicit vector literal defining `charTwoIsotropicVec₂`. -/
theorem charTwoIsotropicVec₂_def : charTwoIsotropicVec₂ = (![1, 1, 1, 1] : Fin 4 → ZMod 2) := rfl

/-- Coordinate values of `charTwoIsotropicVec₂`. -/
@[simp, grind =] theorem charTwoIsotropicVec₂_apply (i : Fin 4) :
    charTwoIsotropicVec₂ i = (![1, 1, 1, 1] : Fin 4 → ZMod 2) i := rfl

/-- `w₁ = ![1, 1, 0, 0]` is nonzero in `Fin 4 → ZMod 2`. -/
theorem charTwoIsotropicVec₁_ne_zero : charTwoIsotropicVec₁ ≠ 0 := fun h ↦ by
  have h0 : charTwoIsotropicVec₁ 0 = 0 := congrFun h 0; revert h0; decide

/-- `w₂ = ![1, 1, 1, 1]` is nonzero in `Fin 4 → ZMod 2`. -/
theorem charTwoIsotropicVec₂_ne_zero : charTwoIsotropicVec₂ ≠ 0 := fun h ↦ by
  have h0 : charTwoIsotropicVec₂ 0 = 0 := congrFun h 0; revert h0; decide

/-- `w₁ = ![1, 1, 0, 0]` is isotropic for `charTwoDotForm`. -/
theorem charTwoDotForm_vec₁_self :
    charTwoDotForm charTwoIsotropicVec₁ charTwoIsotropicVec₁ = 0 := by
  rw [charTwoDotForm_apply, charTwoIsotropicVec₁_def]; decide

/-- `w₂ = ![1, 1, 1, 1]` is isotropic for `charTwoDotForm`. -/
theorem charTwoDotForm_vec₂_self :
    charTwoDotForm charTwoIsotropicVec₂ charTwoIsotropicVec₂ = 0 := by
  rw [charTwoDotForm_apply, charTwoIsotropicVec₂_def]; decide

private lemma restrict_span_singleton_eq_zero_of_apply_self_eq_zero {w : Fin 4 → ZMod 2}
    (hw : charTwoDotForm w w = 0) :
    charTwoDotForm.restrict (Submodule.span (ZMod 2) {w}) = 0 := by
  ext ⟨_, hx⟩ ⟨_, hy⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp only [restrict_apply, LinearMap.domRestrict_apply, LinearMap.zero_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hw, mul_zero]

/-- `charTwoDotForm` restricts to `0` on the isotropic line spanned by `![1, 1, 0, 0]`. -/
@[simp, grind =] theorem charTwoDotForm_restrict_span_vec₁ :
    charTwoDotForm.restrict (Submodule.span (ZMod 2) {charTwoIsotropicVec₁}) = 0 :=
  restrict_span_singleton_eq_zero_of_apply_self_eq_zero charTwoDotForm_vec₁_self

/-- `charTwoDotForm` restricts to `0` on the isotropic line spanned by `![1, 1, 1, 1]`. -/
@[simp, grind =] theorem charTwoDotForm_restrict_span_vec₂ :
    charTwoDotForm.restrict (Submodule.span (ZMod 2) {charTwoIsotropicVec₂}) = 0 :=
  restrict_span_singleton_eq_zero_of_apply_self_eq_zero charTwoDotForm_vec₂_self

/-- On `Fin 4 → ZMod 2`, every self-pairing `B(x, x)` equals `B(x, ![1, 1, 1, 1])`. -/
theorem charTwoDotForm_self_eq_pair_vec₂ (x : Fin 4 → ZMod 2) :
    charTwoDotForm x x = charTwoDotForm x charTwoIsotropicVec₂ := by
  rw [charTwoDotForm_apply, charTwoDotForm_apply, charTwoIsotropicVec₂_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  fin_cases i <;> (generalize x _ = a; fin_cases a <;> rfl)

/-- Every self-isometry of `charTwoDotForm` fixes the characteristic vector `![1, 1, 1, 1]`. -/
@[simp, grind =] theorem isometryEquiv_charTwoDotForm_vec₂
    (Φ : charTwoDotForm.IsometryEquiv charTwoDotForm) :
    Φ charTwoIsotropicVec₂ = charTwoIsotropicVec₂ := by
  refine eq_of_sub_eq_zero (nondegenerate_charTwoDotForm.2 _ fun x ↦ ?_)
  rw [LinearMap.map_sub, sub_eq_zero]
  have h1 := Φ.map_app charTwoIsotropicVec₂ (Φ.symm x)
  have h2 := Φ.map_app (Φ.symm x) (Φ.symm x)
  rw [Φ.apply_symm_apply] at h1 h2
  rw [h1, ← charTwoDotForm_self_eq_pair_vec₂ (Φ.symm x), ← h2, charTwoDotForm_self_eq_pair_vec₂ x]

/-- Every element of `charTwoDotForm.isometryGroup` fixes `![1, 1, 1, 1]`. -/
@[simp, grind =] theorem isometryGroup_charTwoDotForm_vec₂ (Φ : charTwoDotForm.isometryGroup) :
    (Φ : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) charTwoIsotropicVec₂ =
      charTwoIsotropicVec₂ := by
  rw [← congrFun (coe_isometryGroupEquivIsometryEquiv charTwoDotForm Φ) charTwoIsotropicVec₂]
  exact isometryEquiv_charTwoDotForm_vec₂ (isometryGroupEquivIsometryEquiv charTwoDotForm Φ)

/-- The `ZMod 2`-linear map on `Submodule.span (ZMod 2) {![1, 1, 0, 0]}` sending `![1, 1, 0, 0]` to
`![1, 1, 1, 1]`. -/
def charTwoIsotropicLineMap :
    Submodule.span (ZMod 2) {charTwoIsotropicVec₁} →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
  (LinearMap.smulRight (LinearMap.proj (0 : Fin 4)) charTwoIsotropicVec₂).domRestrict
    (Submodule.span (ZMod 2) {charTwoIsotropicVec₁})

/-- Explicit definition of `charTwoIsotropicLineMap`. -/
theorem charTwoIsotropicLineMap_def :
    charTwoIsotropicLineMap =
      (LinearMap.smulRight (LinearMap.proj (0 : Fin 4)) charTwoIsotropicVec₂).domRestrict
        (Submodule.span (ZMod 2) {charTwoIsotropicVec₁}) := rfl

/-- Applying `charTwoIsotropicLineMap` scales `charTwoIsotropicVec₂` by the `0`-th coordinate. -/
@[simp, grind =] theorem charTwoIsotropicLineMap_apply
    (x : Submodule.span (ZMod 2) {charTwoIsotropicVec₁}) :
    charTwoIsotropicLineMap x = (x : Fin 4 → ZMod 2) 0 • charTwoIsotropicVec₂ := rfl

/-- `charTwoIsotropicLineMap` maps `![1, 1, 0, 0]` to `![1, 1, 1, 1]`. -/
theorem charTwoIsotropicLineMap_vec₁ :
    charTwoIsotropicLineMap ⟨charTwoIsotropicVec₁,
      Submodule.mem_span_singleton_self charTwoIsotropicVec₁⟩ = charTwoIsotropicVec₂ := by
  rw [charTwoIsotropicLineMap_apply]
  change charTwoIsotropicVec₁ 0 • charTwoIsotropicVec₂ = charTwoIsotropicVec₂
  rw [charTwoIsotropicVec₁_apply]; simp

/-- `charTwoIsotropicLineMap` is injective. -/
theorem charTwoIsotropicLineMap_injective : Function.Injective charTwoIsotropicLineMap := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨x, hx⟩ hker
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [LinearMap.mem_ker, charTwoIsotropicLineMap_apply] at hker
  have hc : c = 0 := by simpa using congrFun hker 0
  subst hc; ext; simp

/-- `charTwoIsotropicLineMap` preserves the dot-product form `charTwoDotForm`. -/
theorem charTwoDotForm_charTwoIsotropicLineMap
    (x y : Submodule.span (ZMod 2) {charTwoIsotropicVec₁}) :
    charTwoDotForm (charTwoIsotropicLineMap x) (charTwoIsotropicLineMap y) =
      charTwoDotForm x y := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp y.property
  rw [charTwoIsotropicLineMap_apply, charTwoIsotropicLineMap_apply, ← ha, ← hb]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, charTwoDotForm_vec₁_self,
    charTwoDotForm_vec₂_self, mul_zero]

/-- **Characteristic-`2` sharpness (vector form).** No self-isometry of the nondegenerate symmetric
dot-product form on `Fin 4 → ZMod 2` maps `![1, 1, 0, 0]` to `![1, 1, 1, 1]`. -/
theorem not_exists_isometryEquiv_charTwoDotForm_vec₁_eq_vec₂ :
    ¬ ∃ Φ : charTwoDotForm.IsometryEquiv charTwoDotForm,
      Φ charTwoIsotropicVec₁ = charTwoIsotropicVec₂ := by
  rintro ⟨Φ, hΦ⟩
  have heq : charTwoIsotropicVec₁ = charTwoIsotropicVec₂ :=
    Φ.injective (hΦ.trans (isometryEquiv_charTwoDotForm_vec₂ Φ).symm)
  have h2 : charTwoIsotropicVec₁ 2 = charTwoIsotropicVec₂ 2 := congrFun heq 2
  revert h2; decide

/-- **Characteristic-`2` sharpness (`isometryGroup` vector form).** No element of
`charTwoDotForm.isometryGroup` maps `![1, 1, 0, 0]` to `![1, 1, 1, 1]`. -/
theorem not_exists_isometryGroup_charTwoDotForm_vec₁_eq_vec₂ :
    ¬ ∃ Φ : charTwoDotForm.isometryGroup,
      (Φ : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) charTwoIsotropicVec₁ =
        charTwoIsotropicVec₂ := by
  rintro ⟨Φ, hΦ⟩
  exact not_exists_isometryEquiv_charTwoDotForm_vec₁_eq_vec₂
    ⟨isometryGroupEquivIsometryEquiv charTwoDotForm Φ,
      (congrFun (coe_isometryGroupEquivIsometryEquiv charTwoDotForm Φ) _).trans hΦ⟩

/-- **Characteristic-`2` sharpness (subspace extension form).** The injective form-preserving
linear map `charTwoIsotropicLineMap` on `Submodule.span (ZMod 2) {![1, 1, 0, 0]}` admits no
extension to a self-isometry of `charTwoDotForm`. -/
theorem not_exists_isometryEquiv_extend_charTwoIsotropicLineMap :
    ¬ ∃ Φ : charTwoDotForm.IsometryEquiv charTwoDotForm,
      ∀ x : Submodule.span (ZMod 2) {charTwoIsotropicVec₁}, Φ x = charTwoIsotropicLineMap x := by
  rintro ⟨Φ, hΦ⟩
  refine not_exists_isometryEquiv_charTwoDotForm_vec₁_eq_vec₂ ⟨Φ, ?_⟩
  have h1 := hΦ ⟨charTwoIsotropicVec₁, Submodule.mem_span_singleton_self charTwoIsotropicVec₁⟩
  rwa [charTwoIsotropicLineMap_vec₁] at h1

/-- **Characteristic-`2` sharpness (`isometryGroup` subspace extension form).** The injective
form-preserving linear map `charTwoIsotropicLineMap` admits no extension to an element of
`charTwoDotForm.isometryGroup`. -/
theorem not_exists_isometryGroup_extend_charTwoIsotropicLineMap :
    ¬ ∃ Φ : charTwoDotForm.isometryGroup,
      ∀ x : Submodule.span (ZMod 2) {charTwoIsotropicVec₁},
        (Φ : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) x = charTwoIsotropicLineMap x := by
  rintro ⟨Φ, hΦ⟩
  exact not_exists_isometryEquiv_extend_charTwoIsotropicLineMap
    ⟨isometryGroupEquivIsometryEquiv charTwoDotForm Φ, fun x ↦
      (congrFun (coe_isometryGroupEquivIsometryEquiv charTwoDotForm Φ) x).trans (hΦ x)⟩

/-- Active `[Nontrivial]` non-vacuity witness on `ℤ × ℤ`: the degenerate symmetric bilinear form
`B((x₁, x₂), (y₁, y₂)) = x₁ * y₁` has nontrivial radical and nontrivial radical quotient, its
descended form `hB.quotientKer` is symmetric and nondegenerate, and `(ℤ × ℤ, B)` splits
isometrically along the first-coordinate radical complement. -/
theorem exists_deg_symm_nontrivial_quotientKer_int :
    ∃ (B : LinearMap.BilinForm ℤ (ℤ × ℤ)) (hB : B.IsSymm) (W : Submodule ℤ (ℤ × ℤ))
      (hW : IsCompl (LinearMap.ker B) W),
      ¬ B.Nondegenerate ∧ Nontrivial (LinearMap.ker B) ∧
        Nontrivial ((ℤ × ℤ) ⧸ LinearMap.ker B) ∧
        hB.isRefl.quotientKer.Nondegenerate ∧ hB.isRefl.quotientKer.IsSymm ∧
        (hB.isRefl.kerProdQuotientKerIsometryEquiv hW (1, 1)).2 =
          Submodule.Quotient.mk (1, 1) := by
  let B : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ)
  have hB : B.IsSymm := ⟨fun x y ↦ by simp [B, mul_comm]⟩
  have hker : LinearMap.ker B = LinearMap.range (LinearMap.inr ℤ ℤ ℤ) := by
    ext ⟨a, b⟩
    simp only [B, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.compl₁₂_apply,
      LinearMap.fst_apply, LinearMap.mul_apply', LinearMap.zero_apply, LinearMap.mem_range,
      LinearMap.inr_apply, Prod.mk.injEq]
    exact ⟨fun h ↦ ⟨b, (by simpa using h (1, 0) : a = 0).symm, rfl⟩,
      by rintro ⟨_, rfl, rfl⟩ ⟨_, _⟩; simp⟩
  let W : Submodule ℤ (ℤ × ℤ) := LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
  have hW : IsCompl (LinearMap.ker B) W := hker ▸ IsCompl.symm isCompl_range_inl_inr
  refine ⟨B, hB, W, hW, ?_, ?_, ?_, hB.isRefl.nondegenerate_quotientKer,
    (hB.isRefl.isSymm_quotientKer_iff).mpr hB, ?_⟩
  · exact fun hnd ↦ one_ne_zero <| congrArg Prod.snd <| hnd.1 (0, 1) fun _ ↦ by simp [B]
  · exact ⟨⟨⟨(0, 1), hker ▸ ⟨1, rfl⟩⟩, 0,
      fun h0 ↦ one_ne_zero (congrArg (fun z : LinearMap.ker B ↦ z.val.2) h0)⟩⟩
  · refine ⟨⟨Submodule.Quotient.mk (1, 0), 0, ?_⟩⟩
    rw [ne_eq, Submodule.Quotient.mk_eq_zero, hker]
    rintro ⟨_, hb⟩; exact one_ne_zero (congrArg Prod.fst hb).symm
  · rw [IsRefl.kerProdQuotientKerIsometryEquiv_apply]

end CharTwoCounterexample

end LinearMap.BilinForm
