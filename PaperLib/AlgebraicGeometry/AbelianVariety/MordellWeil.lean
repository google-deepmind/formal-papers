module

public import PaperLib.AlgebraicGeometry.AbelianVariety.RationalPoints
public import PaperLib.AlgebraicGeometry.AbelianVariety.Torsion
public import PaperLib.Meta.Megatheorem

import PaperLib.AlgebraicGeometry.AbelianVariety.AmpleBundle
import PaperLib.AlgebraicGeometry.AbelianVariety.CubeTheorem
import PaperLib.AlgebraicGeometry.AbelianVariety.CurveCube
import PaperLib.AlgebraicGeometry.AbelianVariety.HeightDescent
import PaperLib.AlgebraicGeometry.AbelianVariety.WeakMordellWeil
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.GroupTheory.Finiteness

/-!
# Mordell–Weil Theorem for Abelian Varieties

This module develops the group `A(K)` of `K`-rational points of an abelian variety `A` over a
field `K`, proves the Mordell–Weil theorem `mordellWeil_fg` for abelian varieties over number
fields under standard Lean axioms together with its standard structural corollaries, and proves in
standard Lean axioms both
nontrivial base-case witnesses (dimension `0`, elliptic curves over arbitrary number fields,
products of abelian varieties including a concrete dimension-`2` example over `ℚ`, and arbitrary
abelian varieties over finite fields) and hypothesis-sharpness counterexamples showing that
dropping the finite-degree `[NumberField K]` hypothesis (base change to `AlgebraicClosure ℚ`) or
properness (`ℚˣ` for $\mathbb{G}_m$ and `ℚ` for $\mathbb{G}_a$) causes finite generation to fail.

## Main declarations

* `PaperLib.AlgebraicGeometry.AbelianVariety.RationalPoints`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.RationalPoints.map`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.RationalPoints.ofIso`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.rationalPointsProdAddEquiv`, and
  `PaperLib.AlgebraicGeometry.AbelianVariety.toAbelianVarietyRationalPointsAddEquiv`:
  the additive group `A(K)` of `K`-rational points of an abelian variety `A` over `K`, its
  functoriality, product splitting `((A.prod B)(K)) ≃+ A(K) × B(K)`, and identification with
  `W.toAffine.Point` for an elliptic Weierstrass curve `W`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mordellWeil_fg`:
  the Mordell–Weil theorem asserting `AddGroup.FG (RationalPoints A)` for any abelian variety `A`
  over a number field `K`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mordellWeil_fg_corollaries`:
  bundled structural consequences of Mordell–Weil (`ℤ`-module finiteness, finite torsion,
  free-plus-torsion decomposition, weak Mordell–Weil finiteness of `A(K) / nA(K)`, finiteness of
  `n`-torsion, and invariance under finite extensions of the base number field).
* `TauCeti.AlgebraicGeometry.AbelianVariety.subsingleton_rationalPoints_of_dim_eq_zero`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.fg_rationalPoints_of_dim_eq_zero`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.fg_rationalPoints_trivial`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.fg_rationalPoints_toAbelianVariety_of_numberField`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.fg_rationalPoints_prod`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.exists_dim_two_rat_abelianVariety_fg`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.finite_rationalPoints_of_finiteField`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.fg_rationalPoints_of_finiteField`: proved in Lean with
  standard axioms, base-case witnesses for Mordell–Weil in dimension `0`, dimension `1`, products
  (including a concrete dimension-`2` witness over `ℚ`), and arbitrary dimension over finite
  fields.
* `TauCeti.AlgebraicGeometry.AbelianVariety.not_fg_rationalPoints_baseChange_algebraicClosure`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.exists_dim_one_algebraicClosure_not_fg`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.not_group_fg_units_rat`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.not_addGroup_fg_additive_units_rat`, and
  `TauCeti.AlgebraicGeometry.AbelianVariety.not_addGroup_fg_rat`: proved in Lean with standard
  axioms, hypothesis-sharpness counterexamples refuting finite generation over
  `AlgebraicClosure ℚ` and for the non-proper algebraic groups `ℚˣ` ($\mathbb{G}_m(\mathbb{Q})$)
  and `ℚ` ($\mathbb{G}_a(\mathbb{Q})$).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped Hom

universe u

noncomputable section

/-! ### Under standard Lean axioms, abelian-group structure helpers -/

section AbelianGroupHelpers

private def moduleTorsionAddEquiv {G : Type*} [AddCommGroup G] :
    Submodule.torsion ℤ G ≃+ AddCommGroup.torsion G where
  toFun x := ⟨x.val, by
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x.val).mp x.property
    refine ⟨a.natAbs, Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha), ?_⟩
    have hsmul : a • x.val = 0 := hax
    rcases Int.natAbs_eq a with h | h
    · rw [← natCast_zsmul, ← h]
      exact hsmul
    · rw [← neg_eq_zero, ← natCast_zsmul, ← neg_smul, ← h]
      exact hsmul⟩
  invFun x := ⟨x.val, by
    rw [Submodule.mem_torsion_iff]
    have hx := x.property
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hx
    obtain ⟨n, hn, hnx⟩ := hx
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')⟩, ?_⟩
    change (n : ℤ) • x.val = 0
    rwa [natCast_zsmul]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma exists_rank_and_torsion_addEquiv_of_fg {G : Type*} [AddCommGroup G]
    [hG : AddGroup.FG G] :
    ∃ r : ℕ, Nonempty (G ≃+ (Fin r → ℤ) × AddCommGroup.torsion G) := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hG
  obtain ⟨r, ⟨g⟩⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := G ⧸ Submodule.torsion ℤ G)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ LinearMap.id
    (Submodule.torsion ℤ G).mkQ_surjective
  have hexact : LinearMap.range (Submodule.torsion ℤ G).subtype =
      LinearMap.ker (Submodule.torsion ℤ G).mkQ := by
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  let e₁ : G ≃ₗ[ℤ] Submodule.torsion ℤ G × (G ⧸ Submodule.torsion ℤ G) :=
    (lequivProdOfRightSplitExact (Submodule.torsion ℤ G).injective_subtype hexact hf).symm
  let e₂ : G ≃+ Submodule.torsion ℤ G × (Fin r →₀ ℤ) :=
    e₁.toAddEquiv.trans ((AddEquiv.refl _).prodCongr g.toAddEquiv)
  let e₃ : G ≃+ (Fin r → ℤ) × AddCommGroup.torsion G :=
    e₂.trans <| AddEquiv.prodComm.trans <|
      Finsupp.addEquivFunOnFinite.prodCongr moduleTorsionAddEquiv
  exact ⟨r, ⟨e₃⟩⟩

private lemma finite_quotient_range_zsmul_of_fg {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {n : ℤ} (hn : n ≠ 0) :
    Finite (G ⧸ (n • AddMonoidHom.id G).range) := by
  have htor : IsAddTorsion (G ⧸ (n • AddMonoidHom.id G).range) := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      refine ⟨n.natAbs, Int.natAbs_pos.mpr hn, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      rcases Int.natAbs_eq n with h | h
      · refine ⟨x, ?_⟩
        change n • x = n.natAbs • x
        rw [← natCast_zsmul, ← h]
      · refine ⟨-x, ?_⟩
        change n • (-x) = n.natAbs • x
        have hneg : -n = (n.natAbs : ℤ) := by omega
        rw [smul_neg, ← neg_smul, hneg, natCast_zsmul]
  exact AddCommGroup.finite_of_fg_isAddTorsion _ htor

private lemma addGroup_fg_of_injective_hom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [hH : AddGroup.FG H] (f : G →+ H) (hf : Function.Injective f) :
    AddGroup.FG G := by
  have : Module.Finite ℤ H := Module.Finite.iff_addGroup_fg.mpr hH
  have : Module.Finite ℤ (LinearMap.range f.toIntLinearMap) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite ℤ G :=
    Module.Finite.equiv (LinearEquiv.ofInjective f.toIntLinearMap hf).symm
  exact Module.Finite.iff_addGroup_fg.mp this

end AbelianGroupHelpers

/-! ### The Mordell–Weil theorem and structural corollaries -/

section MordellWeil

/-- **The Mordell–Weil theorem** (Weil 1929, *Acta Math.* 52, 281–315): for any abelian variety
`A` over a number field `K`, the group `A(K)` of `K`-rational points of `A` is finitely
generated. -/
theorem mordellWeil_fg {K : Type u} [Field K] [NumberField K] (A : AbelianVariety K) :
    AddGroup.FG (RationalPoints A) := by
  have hCube : ∀ (L : Type u) [Field L] (B : AbelianVariety L)
      (M : LineBundleClass B.toScheme), SatisfiesCubeIdentity B M :=
    fun _ _ B M ↦ satisfiesCubeIdentity_of_curveCube curveCube_eq_one B M
  obtain ⟨L₁, _, _, _, M₁, hM₁_va, hM₁_sym⟩ :=
    exists_finiteExtension_veryAmple_symmetric A (fun L _ _ M ↦ hCube L _ M)
  have : NumberField L₁ := NumberField.of_module_finite (K := K) (L := L₁)
  obtain ⟨L₂, _, _, _, hweak₂⟩ :=
    exists_finiteExtension_weakMordellWeil_two (A.baseChange L₁) hM₁_va (hCube L₁ _ M₁)
  have : NumberField L₂ := NumberField.of_module_finite (K := L₁) (L := L₂)
  let M₂ := LineBundleClass.pullback ((A.baseChange L₁).baseChangeπ L₂) M₁
  have hM₂_va := isVeryAmpleOver_pullback_baseChangeπ (L := L₂) (A.baseChange L₁) hM₁_va
  have hM₂_sym := isSymmetricLineBundle_pullback_baseChangeπ (L := L₂) (A.baseChange L₁) hM₁_sym
  have : AddGroup.FG (RationalPoints ((A.baseChange L₁).baseChange L₂)) :=
    addGroup_fg_of_veryAmple_symmetric_cube_weak ((A.baseChange L₁).baseChange L₂)
      hM₂_va hM₂_sym (hCube L₂ _ M₂) hweak₂
  have : AddGroup.FG (RationalPoints (A.baseChange L₁)) :=
    addGroup_fg_of_injective_hom (RationalPoints.baseChangeMap (A.baseChange L₁) L₂)
      (RationalPoints.baseChangeMap_injective (A.baseChange L₁) L₂)
  exact addGroup_fg_of_injective_hom (RationalPoints.baseChangeMap A L₁)
    (RationalPoints.baseChangeMap_injective A L₁)

/-- Bundled structural consequences of `mordellWeil_fg` for an abelian variety `A` over a number
field `K`:
1. `A(K)` is a finitely generated `ℤ`-module;
2. `A(K)_tors` is finite;
3. `A(K) ≃+ (Fin r → ℤ) × A(K)_tors` for some rank `r : ℕ`;
4. weak Mordell–Weil: `A(K) / [n](A(K))` is finite for every `n ≠ 0`;
5. `n`-torsion `{x : A(K) // n • x = 0}` is finite for every `n ≠ 0`;
6. finite base-change invariance: `A_L(L)` is finitely generated for every finite extension
   `L / K`. -/
theorem mordellWeil_fg_corollaries {K : Type u} [Field K] [NumberField K]
    (A : AbelianVariety K) :
    Module.Finite ℤ (RationalPoints A) ∧
    Finite (AddCommGroup.torsion (RationalPoints A)) ∧
    (∃ r : ℕ,
      Nonempty (RationalPoints A ≃+ (Fin r → ℤ) × AddCommGroup.torsion (RationalPoints A))) ∧
    (∀ {n : ℤ}, n ≠ 0 → Finite (RationalPoints A ⧸ (RationalPoints.map (mulBy A n)).range)) ∧
    (∀ {n : ℤ}, n ≠ 0 → Finite {x : RationalPoints A // n • x = 0}) ∧
    (∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      AddGroup.FG (RationalPoints (A.baseChange L))) := by
  have hfg : AddGroup.FG (RationalPoints A) := mordellWeil_fg A
  have htors : Finite (AddCommGroup.torsion (RationalPoints A)) :=
    TauCeti.AddCommGroup.finite_torsion_of_fg _
  refine ⟨Module.Finite.iff_addGroup_fg.mpr hfg, htors,
    exists_rank_and_torsion_addEquiv_of_fg, ?_, ?_, ?_⟩
  · intro n hn
    rw [RationalPoints.map_mulBy]
    exact finite_quotient_range_zsmul_of_fg hn
  · intro n hn
    refine Finite.of_injective
      (fun x : {x : RationalPoints A // n • x = 0} ↦
        (⟨x.val, by
          rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
          refine ⟨n.natAbs, Int.natAbs_pos.mpr hn, ?_⟩
          rcases Int.natAbs_eq n with h | h
          · rw [← natCast_zsmul, ← h]
            exact x.property
          · rw [← neg_eq_zero, ← natCast_zsmul, ← neg_smul, ← h]
            exact x.property⟩ : AddCommGroup.torsion (RationalPoints A))) ?_
    intro x y h
    exact Subtype.ext (congrArg (Subtype.val : AddCommGroup.torsion (RationalPoints A) → _) h)
  · intro L _ _ _
    have : NumberField L := NumberField.of_module_finite (K := K) (L := L)
    exact mordellWeil_fg (A.baseChange L)

end MordellWeil

/-! ### Base-case (under standard Lean axioms) witnesses -/

section BaseCases

/-- Every `0`-dimensional abelian variety over an arbitrary field `K` has a subsingleton group of
`K`-rational points. -/
theorem subsingleton_rationalPoints_of_dim_eq_zero {K : Type u} [Field K]
    {A : AbelianVariety K} (h : A.dim = 0) :
    Subsingleton (RationalPoints A) := by
  have : IsIso A.toOver.hom := (isIso_toOver_hom_iff A).mpr h
  refine ⟨fun x y ↦ PointGroup.ext ?_⟩
  ext1
  exact (cancel_mono A.toOver.hom).mp (x.toPoint.w.trans y.toPoint.w.symm)

/-- Every `0`-dimensional abelian variety over an arbitrary field `K` has finitely generated
`K`-rational points. -/
theorem fg_rationalPoints_of_dim_eq_zero {K : Type u} [Field K] {A : AbelianVariety K}
    (h : A.dim = 0) :
    AddGroup.FG (RationalPoints A) := by
  have := subsingleton_rationalPoints_of_dim_eq_zero h
  exact inferInstance

/-- The trivial abelian variety over any field `K` has finitely generated `K`-rational points. -/
theorem fg_rationalPoints_trivial (K : Type u) [Field K] :
    AddGroup.FG (RationalPoints (trivial K)) :=
  fg_rationalPoints_of_dim_eq_zero (dim_trivial K)

/-- Under standard Lean axioms, dimension-`1` base case of Mordell–Weil: for any number field `K`
and any elliptic
Weierstrass curve `W` over `K`, `RationalPoints W.toAbelianVariety` is finitely generated. -/
theorem fg_rationalPoints_toAbelianVariety_of_numberField {K : Type u} [Field K]
    [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] :
    AddGroup.FG (RationalPoints W.toAbelianVariety) := by
  classical
  have : AddGroup.FG W.toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := W.toAffine)
  exact AddGroup.fg_of_surjective
    (f := (toAbelianVarietyRationalPointsAddEquiv W).symm.toAddMonoidHom)
    (toAbelianVarietyRationalPointsAddEquiv W).symm.surjective

/-- Finite generation of `K`-rational points is closed under products of abelian varieties. -/
theorem fg_rationalPoints_prod {K : Type u} [Field K] {A B : AbelianVariety K}
    (hA : AddGroup.FG (RationalPoints A)) (hB : AddGroup.FG (RationalPoints B)) :
    AddGroup.FG (RationalPoints (A.prod B)) := by
  have : AddGroup.FG (RationalPoints A × RationalPoints B) := inferInstance
  exact AddGroup.fg_of_surjective
    (f := (rationalPointsProdAddEquiv A B).symm.toAddMonoidHom)
    (rationalPointsProdAddEquiv A B).symm.surjective

/-- Under standard Lean axioms, dimension-`2` witness over `ℚ`: there exists a `2`-dimensional
abelian variety over
`ℚ` (the square of the elliptic curve $Y^2 = X^3 - X$) whose `ℚ`-rational point group is finitely
generated. -/
theorem exists_dim_two_rat_abelianVariety_fg :
    ∃ A : AbelianVariety ℚ, A.dim = 2 ∧ AddGroup.FG (RationalPoints A) := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hW : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  let E : AbelianVariety ℚ := @WeierstrassCurve.toAbelianVariety ℚ _ W hW
  have hE : AddGroup.FG (RationalPoints E) :=
    @fg_rationalPoints_toAbelianVariety_of_numberField ℚ _ _ W hW
  refine ⟨E.prod E, ?_, fg_rationalPoints_prod hE hE⟩
  exact @WeierstrassCurve.dim_prod_toAbelianVariety ℚ _ W hW W hW

private lemma finite_algHom_of_finiteType {k R : Type u} [Field k] [Finite k] [CommRing R]
    [Algebra k R] [hft : Algebra.FiniteType k R] :
    Finite (R →ₐ[k] k) := by
  obtain ⟨s, hs⟩ := hft.out
  refine Finite.of_injective (fun (f : R →ₐ[k] k) (x : s) ↦ f x.val) ?_
  intro f g hfg
  apply AlgHom.ext
  intro r
  have hr : r ∈ Algebra.adjoin k (s : Set R) := by rw [hs]; trivial
  have heq : Algebra.adjoin k (s : Set R) ≤ AlgHom.equalizer f g := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    exact congrFun hfg ⟨x, hx⟩
  exact heq hr

private lemma finite_sections_of_spec_finiteType {k : Type u} [Field k] [Finite k]
    {R : CommRingCat.{u}} (φ : CommRingCat.of k ⟶ R) (hφ : φ.hom.FiniteType) :
    Finite {g : Spec (.of k) ⟶ Spec R // g ≫ Spec.map φ = 𝟙 (Spec (.of k))} := by
  let : Algebra k R := φ.hom.toAlgebra
  have hft : Algebra.FiniteType k R := hφ
  have : Finite (R →ₐ[k] k) := finite_algHom_of_finiteType
  refine Finite.of_injective
    (fun g : {g : Spec (.of k) ⟶ Spec R // g ≫ Spec.map φ = 𝟙 (Spec (.of k))} ↦
      ({ toRingHom := (Spec.homEquiv g.val).hom
         commutes' := fun c ↦ by
           have hcomp : φ ≫ Spec.homEquiv g.val = 𝟙 (CommRingCat.of k) := by
             apply Spec.homEquiv.symm.injective
             change Spec.map (φ ≫ Spec.homEquiv g.val) = Spec.map (𝟙 (CommRingCat.of k))
             rw [Spec.map_comp, Spec.map_id]
             change Spec.homEquiv.symm (Spec.homEquiv g.val) ≫ Spec.map φ = 𝟙 (Spec (.of k))
             rw [Equiv.symm_apply_apply]
             exact g.property
           exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k ↦ f c) hcomp } :
        R →ₐ[k] k)) ?_
  intro g₁ g₂ h
  apply Subtype.ext
  apply Spec.homEquiv.injective
  ext x
  exact congrArg (fun f : R →ₐ[k] k ↦ f x) h

/-- For any abelian variety `A` over a finite field `k`, the group `A(k)` of `k`-rational points
is finite. -/
theorem finite_rationalPoints_of_finiteField {k : Type u} [Field k] [Finite k]
    (A : AbelianVariety k) :
    Finite (RationalPoints A) := by
  have hcomp : CompactSpace A.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  let 𝒰 := A.toScheme.affineCover.finiteSubcover
  have hAff : ∀ i : 𝒰.I₀, IsAffine (𝒰.X i) := fun i ↦ by
    dsimp [𝒰]
    infer_instance
  let R : 𝒰.I₀ → CommRingCat.{u} := fun i ↦ Γ(𝒰.X i, ⊤)
  let e : (i : 𝒰.I₀) → (𝒰.X i ≅ Spec (R i)) := fun i ↦ (𝒰.X i).isoSpec
  let φ : (i : 𝒰.I₀) → (CommRingCat.of k ⟶ R i) := fun i ↦
    Spec.homEquiv ((e i).inv ≫ 𝒰.f i ≫ A.toOver.hom)
  have hSpec : ∀ i : 𝒰.I₀, Spec.map (φ i) = (e i).inv ≫ 𝒰.f i ≫ A.toOver.hom := fun i ↦
    Spec.homEquiv.symm_apply_apply _
  have hφ : ∀ i : 𝒰.I₀, (φ i).hom.FiniteType := fun i ↦ by
    have : LocallyOfFiniteType (Spec.map (φ i)) := by
      rw [hSpec i]
      infer_instance
    exact HasRingHomProperty.Spec_iff.mp this
  have hfin_fiber : ∀ i : 𝒰.I₀,
      Finite {g : Spec (.of k) ⟶ Spec (R i) // g ≫ Spec.map (φ i) = 𝟙 (Spec (.of k))} :=
    fun i ↦ finite_sections_of_spec_finiteType (φ i) (hφ i)
  let T := (i : 𝒰.I₀) × {g : Spec (.of k) ⟶ Spec (R i) // g ≫ Spec.map (φ i) = 𝟙 (Spec (.of k))}
  have hfinT : Finite T := inferInstance
  let p₀ : Spec (.of k) := IsLocalRing.closedPoint k
  have hsub : Subsingleton (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (Subsingleton (Spec (.of k)))
  have hcov : ∀ x : RationalPoints A, ∃ i : 𝒰.I₀,
      Set.range (PointGroup.toPoint x).left ⊆ Set.range (𝒰.f i) := by
    intro x
    obtain ⟨i, hi⟩ := 𝒰.exists_eq ((PointGroup.toPoint x).left p₀)
    refine ⟨i, ?_⟩
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q p₀]
    exact hi
  let ψ : T → (Spec (.of k) ⟶ A.toScheme) := fun t ↦ t.2.val ≫ (e t.1).inv ≫ 𝒰.f t.1
  refine Finite.of_injective
    (fun x : RationalPoints A ↦
      let i := (hcov x).choose
      let hi := (hcov x).choose_spec
      let g : Spec (.of k) ⟶ Spec (R i) :=
        IsOpenImmersion.lift (𝒰.f i) (PointGroup.toPoint x).left hi ≫ (e i).hom
      (⟨i, ⟨g, by
        rw [hSpec i, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
          IsOpenImmersion.lift_fac]
        have hw := (PointGroup.toPoint x).w
        simpa only [Over.tensorUnit_hom] using hw⟩⟩ : T)) ?_
  intro x y hxy
  have hψ := congrArg ψ hxy
  dsimp only [ψ] at hψ
  rw [Category.assoc, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac,
    Category.assoc, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac] at hψ
  exact PointGroup.ext (Over.OverMorphism.ext hψ)

/-- For any abelian variety `A` over a finite field `k`, the group `A(k)` of `k`-rational points
is finitely generated. -/
theorem fg_rationalPoints_of_finiteField {k : Type u} [Field k] [Finite k]
    (A : AbelianVariety k) :
    AddGroup.FG (RationalPoints A) := by
  have := finite_rationalPoints_of_finiteField A
  exact inferInstance

end BaseCases

/-! ### Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section Sharpness

/-- **Sharpness of the `[NumberField K]` hypothesis**: for any elliptic curve `W` over `ℚ`, the
base-changed abelian variety over `AlgebraicClosure ℚ` does not have finitely generated rational
points, because its torsion subgroup is infinite. -/
theorem not_fg_rationalPoints_baseChange_algebraicClosure (W : WeierstrassCurve ℚ)
    [W.IsElliptic] :
    ¬ AddGroup.FG (RationalPoints (W.toAbelianVariety.baseChange (AlgebraicClosure ℚ))) := by
  classical
  let L := AlgebraicClosure ℚ
  let W' : WeierstrassCurve L := W.map (algebraMap ℚ L)
  let e : RationalPoints (W.toAbelianVariety.baseChange L) ≃+ W'.toAffine.Point :=
    (RationalPoints.ofIso (W.toAbelianVarietyBaseChangeIso L)).symm.trans
      (toAbelianVarietyRationalPointsAddEquiv W')
  intro hfg
  have hfg' : AddGroup.FG W'.toAffine.Point :=
    AddGroup.fg_of_surjective (f := e.toAddMonoidHom) e.surjective
  have hfinTor : Finite (AddCommGroup.torsion W'.toAffine.Point) :=
    TauCeti.AddCommGroup.finite_torsion_of_fg _
  let N : ℕ := Nat.card (AddCommGroup.torsion W'.toAffine.Point) + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hNchar : ((N : ℤ) : L) ≠ 0 := by
    rw [Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr hNpos.ne'
  have hinj : Function.Injective
      (fun x : AddSubgroup.torsionBy W'.toAffine.Point (N : ℤ) ↦
        (⟨x.val, by
          rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
          refine ⟨N, hNpos, ?_⟩
          have hx : (N : ℤ) • x.val = 0 := x.property
          rwa [natCast_zsmul] at hx⟩ : AddCommGroup.torsion W'.toAffine.Point)) := by
    intro x y h
    exact Subtype.ext (congrArg (Subtype.val : AddCommGroup.torsion W'.toAffine.Point → _) h)
  have hle : Nat.card (AddSubgroup.torsionBy W'.toAffine.Point (N : ℤ)) ≤
      Nat.card (AddCommGroup.torsion W'.toAffine.Point) :=
    Nat.card_le_card_of_injective _ hinj
  rw [W'.natCard_torsionBy hNchar, Int.natAbs_natCast] at hle
  have hsq : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  omega

/-- Concrete `1`-dimensional abelian variety over `AlgebraicClosure ℚ` whose rational point group
is not finitely generated. -/
theorem exists_dim_one_algebraicClosure_not_fg :
    ∃ A : AbelianVariety (AlgebraicClosure ℚ), A.dim = 1 ∧ ¬ AddGroup.FG (RationalPoints A) := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hW : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  let L := AlgebraicClosure ℚ
  let A : AbelianVariety L := (@WeierstrassCurve.toAbelianVariety ℚ _ W hW).baseChange L
  have hdim : A.dim = 1 := by
    have hiso := @WeierstrassCurve.toAbelianVarietyBaseChangeIso ℚ _ W hW L _ _
    rw [← dim_eq_of_iso hiso]
    exact @WeierstrassCurve.dim_toAbelianVariety L _ (W.map (algebraMap ℚ L)) _
  exact ⟨A, hdim, @not_fg_rationalPoints_baseChange_algebraicClosure W hW⟩

/-- **Sharpness of properness ($\mathbb{G}_m$)**: the multiplicative group `ℚˣ` of nonzero
rational numbers is not finitely generated. -/
theorem not_group_fg_units_rat : ¬ Group.FG ℚˣ := by
  intro hfg
  obtain ⟨S, hS⟩ := hfg.out
  let M : ℕ := S.sup (fun u : ℚˣ ↦ (u : ℚ).num.natAbs + (u : ℚ).den) + 1
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes M
  have : Fact p.Prime := ⟨hp⟩
  let H : Subgroup ℚˣ :=
    { carrier := {u : ℚˣ | padicValRat p (u : ℚ) = 0}
      one_mem' := by simp
      mul_mem' := fun {u v} hu hv ↦ by
        change padicValRat p ((u : ℚ) * (v : ℚ)) = 0
        rw [padicValRat.mul u.ne_zero v.ne_zero, hu, hv, add_zero]
      inv_mem' := fun {u} hu ↦ by
        change padicValRat p ((u⁻¹ : ℚˣ) : ℚ) = 0
        rw [Units.val_inv_eq_inv_val, padicValRat.inv, hu, neg_zero] }
  have hSH : (S : Set ℚˣ) ⊆ H.toSubsemigroup := by
    intro u hu
    have hle : (u : ℚ).num.natAbs + (u : ℚ).den < p := by
      have hsup : (u : ℚ).num.natAbs + (u : ℚ).den ≤
          S.sup (fun v : ℚˣ ↦ (v : ℚ).num.natAbs + (v : ℚ).den) :=
        Finset.le_sup (f := fun v : ℚˣ ↦ (v : ℚ).num.natAbs + (v : ℚ).den) hu
      omega
    have hnum_ne : (u : ℚ).num ≠ 0 := Rat.num_ne_zero.mpr u.ne_zero
    have hnum_pos : 0 < (u : ℚ).num.natAbs := Int.natAbs_pos.mpr hnum_ne
    have hden_pos : 0 < (u : ℚ).den := (u : ℚ).den_pos
    have hndvd_num : ¬ p ∣ (u : ℚ).num.natAbs :=
      Nat.not_dvd_of_pos_of_lt hnum_pos (by omega)
    have hndvd_den : ¬ p ∣ (u : ℚ).den :=
      Nat.not_dvd_of_pos_of_lt hden_pos (by omega)
    have hv_num : padicValInt p (u : ℚ).num = 0 := by
      rw [padicValInt, multiplicity_eq_zero_of_not_dvd hndvd_num]
    have hv_den : multiplicity p (u : ℚ).den = 0 :=
      multiplicity_eq_zero_of_not_dvd hndvd_den
    change padicValRat p (u : ℚ) = 0
    rw [padicValRat_def, hv_num, hv_den]
    simp
  have htop : (⊤ : Subsemigroup ℚˣ) ≤ H.toSubsemigroup := by
    rw [← hS]
    exact Subsemigroup.closure_le.mpr hSH
  let up : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hup : padicValRat p (up : ℚ) = 0 := htop (Subsemigroup.mem_top up)
  change padicValRat p (p : ℚ) = 0 at hup
  rw [padicValRat.self hp.one_lt] at hup
  exact one_ne_zero hup

/-- Additive version of `not_group_fg_units_rat`: `Additive ℚˣ` is not finitely generated. -/
theorem not_addGroup_fg_additive_units_rat : ¬ AddGroup.FG (Additive ℚˣ) :=
  fun h ↦ not_group_fg_units_rat (GroupFG.iff_add_fg.mpr h)

/-- **Sharpness of properness ($\mathbb{G}_a$)**: the additive group `ℚ` is not finitely
generated. -/
theorem not_addGroup_fg_rat : ¬ AddGroup.FG ℚ := by
  intro hfg
  obtain ⟨S, hS⟩ := hfg.out
  let D : ℕ := ∏ q ∈ S, q.den
  have hDpos : 0 < D := Finset.prod_pos fun q _ ↦ q.den_pos
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  let H : AddSubgroup ℚ :=
    { carrier := {x : ℚ | ∃ z : ℤ, (D : ℚ) * x = z}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {x y} ⟨zx, hzx⟩ ⟨zy, hzy⟩ ↦
        ⟨zx + zy, by push_cast; linear_combination hzx + hzy⟩
      neg_mem' := fun {x} ⟨zx, hzx⟩ ↦
        ⟨-zx, by push_cast; linear_combination -hzx⟩ }
  have hSH : (S : Set ℚ) ⊆ H.toAddSubsemigroup := by
    intro q hq
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : ℚ ↦ r.den) hq
    refine ⟨(k : ℤ) * q.num, ?_⟩
    have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have hD_eq : D = q.den * k := hk
    calc
      (D : ℚ) * q = ((q.den : ℚ) * (k : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by
        rw [hD_eq, Nat.cast_mul, Rat.num_div_den]
      _ = (k : ℚ) * (q.num : ℚ) := by field_simp [hqden]
      _ = ((k : ℤ) * q.num : ℤ) := by push_cast; rfl
  have htop : (⊤ : AddSubsemigroup ℚ) ≤ H.toAddSubsemigroup := by
    rw [← hS]
    exact AddSubsemigroup.closure_le.mpr hSH
  obtain ⟨z, hz⟩ := htop (AddSubsemigroup.mem_top (1 / (2 * (D : ℚ))))
  have h2z : (2 * z : ℤ) = 1 := by
    have hq : ((2 * z : ℤ) : ℚ) = (1 : ℚ) := by
      push_cast
      have hmul : (D : ℚ) * (1 / (2 * (D : ℚ))) = 1 / 2 := by field_simp [hDne]
      linarith
    exact_mod_cast hq
  omega

end Sharpness

end

end TauCeti.AlgebraicGeometry.AbelianVariety
