module

public import PaperLib.AlgebraicTopology.Cohomology.ProjectiveModTwo
public import Mathlib.Algebra.MvPolynomial.Rename
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import TauCeti.AlgebraicTopology.Cohomology.Kunneth

/-!
# Künneth Polynomial Extensions and Mod-Two Cohomology of Elementary Abelian $2$-Groups

This module builds on `PaperLib.AlgebraicTopology.Cohomology.ProjectiveModTwo` to establish,
under standard Lean axioms (`0` megatheorems), the Künneth polynomial extension for classifying
spaces of products with $\mathbb{Z}_2$ and the multivariate polynomial mod-$2$ cohomology algebra
presentation for finite elementary abelian $2$-groups:

1. **Künneth polynomial extension for $\mathrm{B}(G \times \mathbb{Z}_2)$**:
   - `AlgebraicTopology.classifyingSpaceProdZModTwoAlgEquiv`: for *every* group `G : Type`
     (with no finite-generation or CW hypotheses on `G`), placing $\mathrm{B}\mathbb{Z}_2$ in the
     first Künneth slot (`instFiniteZModTwoClassifyingHomology`) yields a canonical
     $(\mathbb{Z}/2\mathbb{Z})$-algebra isomorphism
     `Polynomial (ModTwoCohomologyRing (TopCat.of (classifyingSpace G))) ≃ₐ[ZMod 2]
      ModTwoCohomologyRing (TopCat.of (classifyingSpace (G × ZMod2Mul)))`
     intertwining pullback along `MonoidHom.fst` with `Polynomial.C` and sending `Polynomial.X`
     to the pullback of `zmodTwoClassifyingGen` along `MonoidHom.snd`.
2. **Multivariate polynomial presentation for elementary abelian $2$-groups**:
   - `AlgebraicTopology.mvPolySnocAlgEquiv`: multivariate-to-univariate polynomial splitting
     `MvPolynomial (Fin (m + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin m) R)`.
   - `AlgebraicTopology.ElemAbelianTwoGroup`, `AlgebraicTopology.elemAbelianTwoCohomologyGen`,
     `AlgebraicTopology.elemAbelianTwoCohomologyAlgEquiv`, and
     `AlgebraicTopology.elemAbelianEquivModTwoCohomologyAlgEquiv`: for every $m \in \mathbb{N}$
     and every group $E \simeq^* \mathrm{ElemAbelianTwoGroup}\;m$,
     $\mathbb{F}_2[y_1, \dots, y_m] \simeq_{\mathbb{F}_2\text{-alg}}
     H^*(\mathrm{B}E; \mathbb{F}_2)$, together with identification of the restriction kernel along
     $\mathrm{inl} \colon E_m \hookrightarrow E_{m+1}$ with the principal ideal $(y_m)$.

## Main declarations

- `AlgebraicTopology.mvPolySnocAlgEquiv`
- `AlgebraicTopology.classifyingSpaceProdZModTwoAlgEquiv`
- `AlgebraicTopology.ElemAbelianTwoGroup`
- `AlgebraicTopology.elemAbelianTwoSnocMulEquiv`
- `AlgebraicTopology.elemAbelianTwoCoordProj`
- `AlgebraicTopology.elemAbelianTwoInl`
- `AlgebraicTopology.elemAbelianTwoCohomologyGen`
- `AlgebraicTopology.elemAbelianTwoCohomologyAlgEquiv`
- `AlgebraicTopology.elemAbelianEquivModTwoCohomologyAlgEquiv`
- `AlgebraicTopology.elemAbelianTwoInlPullback_ker_eq_span_last`
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Topology TauCeti
open scoped DirectSum

namespace AlgebraicTopology

private lemma algEquiv_dvd_iff {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (x y : A) :
    e x ∣ e y ↔ x ∣ y :=
  ⟨fun ⟨q, hq⟩ ↦ ⟨e.symm q, e.injective (by simp [map_mul, hq])⟩,
   fun ⟨q, hq⟩ ↦ ⟨e q, by simp [hq, map_mul]⟩⟩

/-! ### 1. Multivariate-to-Univariate Polynomial Splitting -/

/-- Multivariate-to-univariate polynomial splitting isomorphism
`(MvPolynomial (Fin (m + 1)) R) ≃ₐ[R] Polynomial (MvPolynomial (Fin m) R)` sending
`X (Fin.last m)` to `Polynomial.X` and `X i.castSucc` to `Polynomial.C (X i)`. -/
def mvPolySnocAlgEquiv (R : Type*) [CommSemiring R] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin m) R) := by
  let fwd : MvPolynomial (Fin (m + 1)) R →ₐ[R] Polynomial (MvPolynomial (Fin m) R) :=
    MvPolynomial.aeval (Fin.lastCases Polynomial.X fun i : Fin m ↦ Polynomial.C (MvPolynomial.X i))
  let cHom : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
    MvPolynomial.rename Fin.castSucc
  let bwd : Polynomial (MvPolynomial (Fin m) R) →ₐ[R] MvPolynomial (Fin (m + 1)) R :=
    { toRingHom := Polynomial.eval₂RingHom cHom.toRingHom (MvPolynomial.X (Fin.last m))
      commutes' := fun r ↦ by
        change Polynomial.eval₂ cHom.toRingHom (MvPolynomial.X (Fin.last m))
          (Polynomial.C (algebraMap R (MvPolynomial (Fin m) R) r)) = _
        rw [Polynomial.eval₂_C]
        exact cHom.commutes r }
  have hcomp₁ : bwd.comp fwd = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [fwd, bwd]
    · simp [fwd, bwd, cHom]
  have hcomp₂ : fwd.comp bwd = AlgHom.id R _ := by
    apply Polynomial.algHom_ext'
    · apply MvPolynomial.algHom_ext
      intro i
      change fwd (bwd (Polynomial.C (MvPolynomial.X i))) = Polynomial.C (MvPolynomial.X i)
      have hb : bwd (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i.castSucc := by
        change Polynomial.eval₂ cHom.toRingHom _ (Polynomial.C (MvPolynomial.X i)) = _
        simp [cHom]
      rw [hb]
      simp [fwd]
    · change fwd (bwd Polynomial.X) = Polynomial.X
      have hb : bwd Polynomial.X = MvPolynomial.X (Fin.last m) := by
        change Polynomial.eval₂ cHom.toRingHom _ Polynomial.X = _
        simp
      rw [hb]
      simp [fwd]
  exact AlgEquiv.ofAlgHom fwd bwd hcomp₂ hcomp₁

@[simp]
theorem mvPolySnocAlgEquiv_X_last (R : Type*) [CommSemiring R] (m : ℕ) :
    mvPolySnocAlgEquiv R m (MvPolynomial.X (Fin.last m)) = Polynomial.X := by
  simp [mvPolySnocAlgEquiv]

@[simp]
theorem mvPolySnocAlgEquiv_X_castSucc (R : Type*) [CommSemiring R] (m : ℕ) (i : Fin m) :
    mvPolySnocAlgEquiv R m (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  simp [mvPolySnocAlgEquiv]

@[simp]
theorem mvPolySnocAlgEquiv_symm_X (R : Type*) [CommSemiring R] (m : ℕ) :
    (mvPolySnocAlgEquiv R m).symm Polynomial.X = MvPolynomial.X (Fin.last m) := by
  apply (mvPolySnocAlgEquiv R m).injective
  rw [AlgEquiv.apply_symm_apply, mvPolySnocAlgEquiv_X_last]

@[simp]
theorem mvPolySnocAlgEquiv_symm_C (R : Type*) [CommSemiring R] (m : ℕ)
    (p : MvPolynomial (Fin m) R) :
    (mvPolySnocAlgEquiv R m).symm (Polynomial.C p) = MvPolynomial.rename Fin.castSucc p := by
  simp [mvPolySnocAlgEquiv]

/-- Under `mvPolySnocAlgEquiv R m`, the kernel of evaluating `X (Fin.last m) ↦ 0`
(`Polynomial.evalRingHom 0`) is the principal ideal generated by `MvPolynomial.X (Fin.last m)`. -/
theorem mvPoly_evalLastZero_ker_eq_span_last (R : Type*) [CommRing R] (m : ℕ) :
    RingHom.ker ((Polynomial.evalRingHom 0).comp (mvPolySnocAlgEquiv R m).toRingHom) =
      Ideal.span {MvPolynomial.X (Fin.last m)} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, RingHom.comp_apply]
  change Polynomial.eval 0 (mvPolySnocAlgEquiv R m f) = 0 ↔ _
  rw [← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot, map_zero, sub_zero,
    ← mvPolySnocAlgEquiv_X_last R m]
  exact algEquiv_dvd_iff (mvPolySnocAlgEquiv R m) _ _

/-! ### 2. Künneth Polynomial Extension for $\mathrm{B}(G \times \mathbb{Z}_2)$ -/

/-- Pullback `(ZMod 2)`-algebra isomorphism on `classifyingSpace` induced contravariantly by a
group isomorphism `e : G ≃* H`. -/
@[no_expose]
def classifyingSpaceMulEquivModTwoCohomologyAlgEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) :
    (TopCat.of (classifyingSpace H)).ModTwoCohomologyRing ≃ₐ[ZMod 2]
      (TopCat.of (classifyingSpace G)).ModTwoCohomologyRing := by
  let fwd := TopCat.modTwoCohomologyRingMap (TopCat.ofHom e.toMonoidHom.classifyingSpaceMap)
  let bwd := TopCat.modTwoCohomologyRingMap (TopCat.ofHom e.symm.toMonoidHom.classifyingSpaceMap)
  have h1 : bwd.comp fwd = AlgHom.id _ _ := by
    have hid : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id _ := by ext; simp
    rw [← TopCat.modTwoCohomologyRingMap_comp, ← TopCat.ofHom_comp,
      ← MonoidHom.classifyingSpaceMap_comp, hid, MonoidHom.classifyingSpaceMap_id,
      TopCat.ofHom_id, TopCat.modTwoCohomologyRingMap_id]
  have h2 : fwd.comp bwd = AlgHom.id _ _ := by
    have hid : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id _ := by ext; simp
    rw [← TopCat.modTwoCohomologyRingMap_comp, ← TopCat.ofHom_comp,
      ← MonoidHom.classifyingSpaceMap_comp, hid, MonoidHom.classifyingSpaceMap_id,
      TopCat.ofHom_id, TopCat.modTwoCohomologyRingMap_id]
  exact AlgEquiv.ofAlgHom fwd bwd h2 h1

@[simp]
theorem classifyingSpaceMulEquivModTwoCohomologyAlgEquiv_apply {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (z : (TopCat.of (classifyingSpace H)).ModTwoCohomologyRing) :
    classifyingSpaceMulEquivModTwoCohomologyAlgEquiv e z =
      TopCat.modTwoCohomologyRingMap (TopCat.ofHom e.toMonoidHom.classifyingSpaceMap) z := by
  delta classifyingSpaceMulEquivModTwoCohomologyAlgEquiv
  rfl

/-- **Künneth polynomial extension for $\mathrm{B}(G \times \mathbb{Z}_2)$**: for *every* group
`G : Type`, the mod-$2$ cohomology algebra of `classifyingSpace (G × Multiplicative (ZMod 2))` is
canonically isomorphic to the univariate polynomial algebra over
`ModTwoCohomologyRing (TopCat.of (classifyingSpace G))`. -/
@[no_expose]
def classifyingSpaceProdZModTwoAlgEquiv (G : Type) [Group G] :
    Polynomial ((TopCat.of (classifyingSpace G)).ModTwoCohomologyRing) ≃ₐ[ZMod 2]
      (TopCat.of (classifyingSpace (G × ZMod2Mul))).ModTwoCohomologyRing := by
  classical
  let BG := TopCat.of (classifyingSpace G)
  let BC := TopCat.of (classifyingSpace ZMod2Mul)
  let U0 : ModuleCat.{0} (ZMod 2) := 𝟙_ (ModuleCat.{0} (ZMod 2))
  let MC : ℕ → ModuleCat.{0} (ZMod 2) := fun p ↦ BC.singularCohomology U0 (ZMod 2) U0 p
  let MG : ℕ → ModuleCat.{0} (ZMod 2) := fun q ↦ BG.singularCohomology U0 (ZMod 2) U0 q
  let fstHom : C(classifyingSpace (G × ZMod2Mul), classifyingSpace G) :=
    (MonoidHom.fst G ZMod2Mul).classifyingSpaceMap
  let sndHom : C(classifyingSpace (G × ZMod2Mul), classifyingSpace ZMod2Mul) :=
    (MonoidHom.snd G ZMod2Mul).classifyingSpaceMap
  let cRing := TopCat.modTwoCohomologyRingMap (TopCat.ofHom fstHom)
  let yPull : (TopCat.of (classifyingSpace (G × ZMod2Mul))).ModTwoCohomologyRing :=
    TopCat.modTwoCohomologyRingMap (TopCat.ofHom sndHom)
      (DirectSum.of BC.modTwoCohomology 1 zmodTwoClassifyingGen)
  let ev : Polynomial BG.ModTwoCohomologyRing →ₐ[ZMod 2]
      (TopCat.of (classifyingSpace (G × ZMod2Mul))).ModTwoCohomologyRing :=
    { toRingHom := Polynomial.eval₂RingHom cRing.toRingHom yPull
      commutes' := fun r ↦ by
        change Polynomial.eval₂ cRing.toRingHom yPull (Polynomial.C (algebraMap _ _ r)) = _
        rw [Polynomial.eval₂_C]
        exact cRing.commutes r }
  let swapEquiv : ZMod2Mul × G ≃* G × ZMod2Mul := MulEquiv.prodComm
  let swapAlgEquiv := classifyingSpaceMulEquivModTwoCohomologyAlgEquiv swapEquiv
  let toProd : TopCat.of (classifyingSpace ZMod2Mul × classifyingSpace G) ⟶ (BC ⊗ BG) :=
    CartesianMonoidalCategory.lift (TopCat.ofHom ContinuousMap.fst) (TopCat.ofHom ContinuousMap.snd)
  let fromProd : (BC ⊗ BG) ⟶ TopCat.of (classifyingSpace ZMod2Mul × classifyingSpace G) :=
    TopCat.ofHom ((CartesianMonoidalCategory.fst BC BG).hom.prodMk
      (CartesianMonoidalCategory.snd BC BG).hom)
  have htf : toProd ≫ fromProd = 𝟙 _ := by
    ext ⟨x, y⟩
    · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_fst
        (TopCat.ofHom ContinuousMap.fst) (TopCat.ofHom ContinuousMap.snd)) (x, y)
    · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_snd
        (TopCat.ofHom ContinuousMap.fst) (TopCat.ofHom ContinuousMap.snd)) (x, y)
  have hft : fromProd ≫ toProd = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      ext z
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
      ext z
      rfl
  let prodTopAlgEquiv : (BC ⊗ BG).ModTwoCohomologyRing ≃ₐ[ZMod 2]
      (TopCat.of (classifyingSpace ZMod2Mul × classifyingSpace G)).ModTwoCohomologyRing :=
    AlgEquiv.ofAlgHom (TopCat.modTwoCohomologyRingMap toProd)
      (TopCat.modTwoCohomologyRingMap fromProd)
      (by rw [← TopCat.modTwoCohomologyRingMap_comp, htf, TopCat.modTwoCohomologyRingMap_id])
      (by rw [← TopCat.modTwoCohomologyRingMap_comp, hft, TopCat.modTwoCohomologyRingMap_id])
  let prodWhe := isWeakHomotopyEquivalence_classifyingSpaceProdMap ZMod2Mul G
  let totalEquiv : (BC ⊗ BG).ModTwoCohomologyRing ≃ₐ[ZMod 2]
      (TopCat.of (classifyingSpace (ZMod2Mul × G))).ModTwoCohomologyRing :=
    prodTopAlgEquiv.trans prodWhe.modTwoCohomologyRingEquiv
  have htotal_apply : ∀ w : (BC ⊗ BG).ModTwoCohomologyRing,
      totalEquiv w = TopCat.modTwoCohomologyRingMap
        (TopCat.ofHom (classifyingSpaceProdMap ZMod2Mul G) ≫ toProd) w := by
    intro w
    change prodWhe.modTwoCohomologyRingEquiv (TopCat.modTwoCohomologyRingMap toProd w) = _
    rw [prodWhe.modTwoCohomologyRingEquiv_apply, TopCat.modTwoCohomologyRingMap_comp]
    rfl
  suffices hbij_comp : Function.Bijective
      (totalEquiv.symm.toAlgHom.comp (swapAlgEquiv.toAlgHom.comp ev)) by
    have h1 : Function.Bijective (swapAlgEquiv.toAlgHom.comp ev) :=
      ⟨fun a b hab ↦ hbij_comp.1 (congrArg totalEquiv.symm hab),
       fun y ↦ by
         obtain ⟨a, ha⟩ := hbij_comp.2 (totalEquiv.symm y)
         exact ⟨a, totalEquiv.symm.injective ha⟩⟩
    have h2 : Function.Bijective ev :=
      ⟨fun a b hab ↦ h1.1 (congrArg swapAlgEquiv hab),
       fun y ↦ by
         obtain ⟨a, ha⟩ := h1.2 (swapAlgEquiv y)
         exact ⟨a, swapAlgEquiv.injective ha⟩⟩
    exact AlgEquiv.ofBijective ev h2
  set ψ := totalEquiv.symm.toAlgHom.comp (swapAlgEquiv.toAlgHom.comp ev)
  have hψ_X : ψ Polynomial.X =
      TopCat.modTwoCohomologyRingMap (CartesianMonoidalCategory.fst BC BG)
        (DirectSum.of BC.modTwoCohomology 1 zmodTwoClassifyingGen) := by
    apply totalEquiv.injective
    change totalEquiv (totalEquiv.symm (swapAlgEquiv (ev Polynomial.X))) = _
    rw [AlgEquiv.apply_symm_apply, htotal_apply,
      classifyingSpaceMulEquivModTwoCohomologyAlgEquiv_apply]
    have hevX : ev Polynomial.X = yPull := Polynomial.eval₂_X _ _
    rw [hevX]
    dsimp only [yPull]
    rw [← AlgHom.comp_apply, ← TopCat.modTwoCohomologyRingMap_comp, ← TopCat.ofHom_comp,
      ← MonoidHom.classifyingSpaceMap_comp, ← AlgHom.comp_apply,
      ← TopCat.modTwoCohomologyRingMap_comp]
    have hmap_eq :
        TopCat.ofHom ((MonoidHom.snd G ZMod2Mul).comp swapEquiv.toMonoidHom).classifyingSpaceMap =
          (TopCat.ofHom (classifyingSpaceProdMap ZMod2Mul G) ≫ toProd) ≫
            CartesianMonoidalCategory.fst BC BG := by
      rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← TopCat.ofHom_comp]
      have hf : (MonoidHom.snd G ZMod2Mul).comp swapEquiv.toMonoidHom =
          MonoidHom.fst ZMod2Mul G := by
        ext; rfl
      rw [hf]
      congr 1
      ext x
      simp [classifyingSpaceProdMap_apply]
    rw [hmap_eq]
  have hψ_C : ∀ z : BG.ModTwoCohomologyRing,
      ψ (Polynomial.C z) =
        TopCat.modTwoCohomologyRingMap (CartesianMonoidalCategory.snd BC BG) z := by
    intro z
    apply totalEquiv.injective
    change totalEquiv (totalEquiv.symm (swapAlgEquiv (ev (Polynomial.C z)))) = _
    rw [AlgEquiv.apply_symm_apply, htotal_apply,
      classifyingSpaceMulEquivModTwoCohomologyAlgEquiv_apply]
    have hevC : ev (Polynomial.C z) = cRing z := Polynomial.eval₂_C _ _
    rw [hevC]
    dsimp only [cRing]
    rw [← AlgHom.comp_apply, ← TopCat.modTwoCohomologyRingMap_comp, ← TopCat.ofHom_comp,
      ← MonoidHom.classifyingSpaceMap_comp, ← AlgHom.comp_apply,
      ← TopCat.modTwoCohomologyRingMap_comp]
    have hmap_eq :
        TopCat.ofHom ((MonoidHom.fst G ZMod2Mul).comp swapEquiv.toMonoidHom).classifyingSpaceMap =
          (TopCat.ofHom (classifyingSpaceProdMap ZMod2Mul G) ≫ toProd) ≫
            CartesianMonoidalCategory.snd BC BG := by
      rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← TopCat.ofHom_comp]
      have hf : (MonoidHom.fst G ZMod2Mul).comp swapEquiv.toMonoidHom =
          MonoidHom.snd ZMod2Mul G := by
        ext; rfl
      rw [hf]
      congr 1
      ext x
      simp [classifyingSpaceProdMap_apply]
    rw [hmap_eq]
  let T (n : ℕ) : ModuleCat.{0} (ZMod 2) :=
    GradedObject.Monoidal.tensorObj (C := ModuleCat.{0} (ZMod 2)) MC MG n
  let TP (p q : ℕ) : ModuleCat.{0} (ZMod 2) := MC p ⊗ MG q
  let chainIso (n : ℕ) :
      ((BC ⊗ BG).singularCohomology (U0 ⊗ U0) (ZMod 2) U0 n : Type) ≃ₗ[ZMod 2]
      (BC ⊗ BG).modTwoCohomology n :=
    ((BC ⊗ BG).singularCohomologyChainCoefficientIso (ZMod 2) U0 (λ_ U0).symm n).toLinearEquiv
  let kunnethEquiv (n : ℕ) : (T n : Type) ≃ₗ[ZMod 2] (BC ⊗ BG).modTwoCohomology n :=
    (TopCat.singularCohomologyKunnethIso BC BG n
      (fun p _ ↦ instFiniteZModTwoClassifyingHomology p)).toLinearEquiv.trans (chainIso n)
  have hkunneth_tmul : ∀ (p q n : ℕ) (h : p + q = n)
      (a : BC.modTwoCohomology p) (b : BG.modTwoCohomology q),
      DirectSum.of (BC ⊗ BG).modTwoCohomology n
        (kunnethEquiv n (GradedObject.Monoidal.ιTensorObj MC MG p q n h (a ⊗ₜ[ZMod 2] b))) =
        TopCat.modTwoCohomologyRingMap (CartesianMonoidalCategory.fst BC BG)
          (DirectSum.of BC.modTwoCohomology p a) *
        TopCat.modTwoCohomologyRingMap (CartesianMonoidalCategory.snd BC BG)
          (DirectSum.of BG.modTwoCohomology q b) := by
    intro p q n h a b
    subst h
    rw [TopCat.modTwoCohomologyRingMap_of, TopCat.modTwoCohomologyRingMap_of,
      TopCat.singularCohomologyRing_of_mul_of]
    congr 1
    have hkun : (TopCat.singularCohomologyKunnethIso BC BG (p + q)
        (fun r _ ↦ instFiniteZModTwoClassifyingHomology r)).toLinearEquiv
          (GradedObject.Monoidal.ιTensorObj MC MG p q (p + q) rfl (a ⊗ₜ[ZMod 2] b)) =
        TauCeti.singularCross (ZMod 2) BC BG (λ_ U0).hom p q (p + q) rfl a b := by
      change (TopCat.singularCohomologyKunnethIso BC BG (p + q) _).hom _ = _
      rw [TopCat.singularCohomologyKunnethIso_hom]
      exact TopCat.singularCohomologyKunneth_ιTensorObj_tmul BC BG (λ_ U0).hom p q (p + q) rfl a b
    dsimp only [kunnethEquiv, LinearEquiv.trans_apply]
    rw [hkun]
    change ((BC ⊗ BG).singularCohomologyChainCoefficientIso (ZMod 2) U0 (λ_ U0).symm (p + q)).hom
        (TauCeti.singularCross (ZMod 2) BC BG (λ_ U0).hom p q (p + q) rfl a b) = _
    rw [TopCat.singularCohomologyChainCoefficientIso_hom, Iso.symm_hom]
    exact (TauCeti.singularCup_fst_snd_eq_homologyMap_singularCross (ZMod 2) BC BG
      (λ_ U0).inv (λ_ U0).hom p q (p + q) rfl a b).symm
  have h1dim : ∀ p : ℕ, Function.Bijective
      (LinearMap.toSpanSingleton (ZMod 2) (BC.modTwoCohomology p)
        (zmodTwoClassifyingGenPow p)) := by
    intro p
    refine ⟨fun c₁ c₂ hc ↦ ?_, fun a ↦ ?_⟩
    · have hsub : (c₁ - c₂) • zmodTwoClassifyingGenPow p = 0 := by
        simpa [sub_smul] using sub_eq_zero.mpr hc
      exact sub_eq_zero.mp
        ((smul_eq_zero.mp hsub).resolve_right (zmodTwoClassifyingGenPow_ne_zero p))
    · obtain ⟨c, rfl⟩ := eq_smul_zmodTwoClassifyingGenPow p a
      exact ⟨c, rfl⟩
  have hterm_eq : ∀ (p q : ℕ) (b : BG.modTwoCohomology q),
      ψ (Polynomial.monomial p (DirectSum.of BG.modTwoCohomology q b)) =
        DirectSum.of (BC ⊗ BG).modTwoCohomology (p + q)
          (kunnethEquiv (p + q)
            (GradedObject.Monoidal.ιTensorObj MC MG p q (p + q) rfl
              (zmodTwoClassifyingGenPow p ⊗ₜ[ZMod 2] b))) := by
    intro p q b
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hψ_C, hψ_X, ← map_pow,
      ← of_zmodTwoClassifyingGenPow, mul_comm, hkunneth_tmul p q (p + q) rfl]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro P hP
    change ψ P = 0 at hP
    by_contra hP0
    have hex_p : ∃ p : ℕ, P.coeff p ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_ne_iff] at hall
      exact hP0 (AddMonoidAlgebra.ext (Finsupp.ext fun p ↦ by simpa using hall p))
    obtain ⟨p₀, hp₀⟩ := hex_p
    have hex_q : ∃ q : ℕ, DirectSum.component (ZMod 2) ℕ (fun s ↦ BG.modTwoCohomology s) q
        (P.coeff p₀) ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_ne_iff] at hall
      exact hp₀ (DirectSum.ext fun q ↦ hall q)
    obtain ⟨q₀, hq₀⟩ := hex_q
    set n := p₀ + q₀
    let termAt (p : ℕ) : (T n : Type) :=
      if hp : p ≤ n then
        GradedObject.Monoidal.ιTensorObj MC MG p (n - p) n (Nat.add_sub_of_le hp)
          (zmodTwoClassifyingGenPow p ⊗ₜ[ZMod 2]
            DirectSum.component (ZMod 2) ℕ (fun s ↦ BG.modTwoCohomology s) (n - p) (P.coeff p))
      else 0
    have hcomp_n : DirectSum.component (ZMod 2) ℕ (fun m ↦ (BC ⊗ BG).modTwoCohomology m) n
        (ψ P) = kunnethEquiv n (∑ p ∈ Finset.range (n + 1), termAt p) := by
      have hstep1 : DirectSum.component (ZMod 2) ℕ (fun m ↦ (BC ⊗ BG).modTwoCohomology m) n
          (ψ P) = ∑ p ∈ Finset.range (P.natDegree + 1), kunnethEquiv n (termAt p) := by
        conv_lhs => rw [P.as_sum_range, map_sum, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [termAt]
        let c := P.coeff p
        have hmon_sum : Polynomial.monomial p c =
            ∑ q ∈ c.support, Polynomial.monomial p
              (DirectSum.of BG.modTwoCohomology q
                (DirectSum.component (ZMod 2) ℕ (fun s ↦ BG.modTwoCohomology s) q c)) := by
          conv_lhs => rw [(DirectSum.sum_support_of c).symm]
          exact map_sum (Polynomial.monomial p) _ _
        change DirectSum.component (ZMod 2) ℕ (fun m ↦ (BC ⊗ BG).modTwoCohomology m) n
          (ψ (Polynomial.monomial p c)) = _
        rw [hmon_sum, map_sum, map_sum]
        simp_rw [hterm_eq]
        by_cases hp : p ≤ n
        · simp only [hp, ↓reduceDIte]
          by_cases hmem : n - p ∈ c.support
          · rw [Finset.sum_eq_single (n - p)]
            · have hdiag : ∀ (q m' : ℕ) (hq : p + q = m') (b : BG.modTwoCohomology q),
                  DirectSum.component (ZMod 2) ℕ (fun m ↦ (BC ⊗ BG).modTwoCohomology m) m'
                    (DirectSum.of (BC ⊗ BG).modTwoCohomology (p + q)
                      ((kunnethEquiv (p + q))
                        ((GradedObject.Monoidal.ιTensorObj MC MG p q (p + q) rfl)
                          (zmodTwoClassifyingGenPow p ⊗ₜ[ZMod 2] b)))) =
                  (kunnethEquiv m')
                    ((GradedObject.Monoidal.ιTensorObj MC MG p q m' hq)
                      (zmodTwoClassifyingGenPow p ⊗ₜ[ZMod 2] b)) := by
                rintro q _ rfl b
                rw [← DirectSum.apply_eq_component, DirectSum.of_eq_same]
              exact hdiag (n - p) n (Nat.add_sub_of_le hp) _
            · intro q _ hqne
              have hne_deg : n ≠ p + q := by omega
              rw [← DirectSum.apply_eq_component, DirectSum.of_eq_of_ne (p + q) n _ hne_deg]
            · intro hnot
              exact absurd hmem hnot
          · have hcomp0 : DirectSum.component (ZMod 2) ℕ (fun s ↦ BG.modTwoCohomology s) (n - p)
                c = 0 := by
              by_contra hne
              exact hmem (DFinsupp.mem_support_toFun c (n - p) |>.mpr hne)
            rw [hcomp0, TensorProduct.tmul_zero, map_zero, map_zero]
            refine Finset.sum_eq_zero fun q hq ↦ ?_
            have hqne : q ≠ n - p := fun heq ↦ hmem (heq ▸ hq)
            have hne_deg : n ≠ p + q := by omega
            rw [← DirectSum.apply_eq_component, DirectSum.of_eq_of_ne (p + q) n _ hne_deg]
        · simp only [hp, ↓reduceDIte, map_zero]
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          have hne_deg : n ≠ p + q := by omega
          rw [← DirectSum.apply_eq_component, DirectSum.of_eq_of_ne (p + q) n _ hne_deg]
      have hu1 : (∑ p ∈ Finset.range (P.natDegree + 1), termAt p) =
          ∑ p ∈ Finset.range (n + 1) ∪ Finset.range (P.natDegree + 1), termAt p := by
        refine Finset.sum_subset Finset.subset_union_right fun p _ hpnot ↦ ?_
        rw [Finset.mem_range] at hpnot
        have hgt : P.natDegree < p := by omega
        dsimp only [termAt]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        split_ifs <;> simp
      have hu2 : (∑ p ∈ Finset.range (n + 1), termAt p) =
          ∑ p ∈ Finset.range (n + 1) ∪ Finset.range (P.natDegree + 1), termAt p := by
        refine Finset.sum_subset Finset.subset_union_left fun p _ hpnot ↦ ?_
        rw [Finset.mem_range] at hpnot
        have hnle : ¬ p ≤ n := by omega
        dsimp only [termAt]
        simp [hnle]
      rw [hstep1, ← map_sum, hu1, ← hu2]
    rw [hP, map_zero] at hcomp_n
    have hsum0 : (∑ p ∈ Finset.range (n + 1), termAt p) = 0 :=
      (kunnethEquiv n).injective (hcomp_n.symm.trans (map_zero (kunnethEquiv n)).symm)
    let descFun : ∀ p q : ℕ, p + q = n → (MC p ⊗ MG q ⟶ TP p₀ q₀) := fun p q h ↦
      if hp : p = p₀ then
        eqToHom (show MC p ⊗ MG q = TP p₀ q₀ by
          have hq : q = q₀ := by omega
          dsimp only [TP]; rw [hp, hq])
      else 0
    let proj_p₀ : T n ⟶ TP p₀ q₀ := GradedObject.Monoidal.tensorObjDesc descFun
    have hproj0 := congrArg (ConcreteCategory.hom proj_p₀) hsum0
    rw [map_zero, map_sum] at hproj0
    have hp₀_le : p₀ ≤ n := by omega
    rw [Finset.sum_eq_single p₀] at hproj0
    · dsimp only [termAt] at hproj0
      simp only [hp₀_le, ↓reduceDIte] at hproj0
      have hsub_eq : n - p₀ = q₀ := by omega
      have hterm_eq_q₀ : ∀ (q' : ℕ) (_ : q' = q₀) (h : p₀ + q' = n),
          GradedObject.Monoidal.ιTensorObj MC MG p₀ q' n h
            (zmodTwoClassifyingGenPow p₀ ⊗ₜ[ZMod 2]
              DirectSum.component (ZMod 2) ℕ (fun s ↦ BG.modTwoCohomology s) q' (P.coeff p₀)) =
          GradedObject.Monoidal.ιTensorObj MC MG p₀ q₀ n (by omega)
            (zmodTwoClassifyingGenPow p₀ ⊗ₜ[ZMod 2]
              DirectSum.component (ZMod 2) ℕ (fun s ↦ BG.modTwoCohomology s) q₀ (P.coeff p₀)) := by
        rintro _ rfl _
        rfl
      rw [hterm_eq_q₀ (n - p₀) hsub_eq] at hproj0
      have hι0 : ConcreteCategory.hom proj_p₀
          (GradedObject.Monoidal.ιTensorObj MC MG p₀ q₀ n (by omega)
            (zmodTwoClassifyingGenPow p₀ ⊗ₜ[ZMod 2]
              DirectSum.component (ZMod 2) ℕ (fun s ↦ BG.modTwoCohomology s) q₀ (P.coeff p₀))) =
          (zmodTwoClassifyingGenPow p₀ ⊗ₜ[ZMod 2]
            DirectSum.component (ZMod 2) ℕ (fun s ↦ BG.modTwoCohomology s) q₀ (P.coeff p₀)) := by
        rw [← CategoryTheory.comp_apply]
        dsimp only [proj_p₀]
        rw [GradedObject.Monoidal.ι_tensorObjDesc]
        simp [descFun]
      have htmul0' : (zmodTwoClassifyingGenPow p₀ ⊗ₜ[ZMod 2]
          DirectSum.component (ZMod 2) ℕ (fun s ↦ BG.modTwoCohomology s) q₀ (P.coeff p₀) :
          TensorProduct (ZMod 2) (BC.modTwoCohomology p₀) (BG.modTwoCohomology q₀)) = 0 :=
        hι0.symm.trans hproj0
      let fSpan := LinearMap.toSpanSingleton (ZMod 2) (BC.modTwoCohomology p₀)
        (zmodTwoClassifyingGenPow p₀)
      let eSpan : ZMod 2 ≃ₗ[ZMod 2] BC.modTwoCohomology p₀ :=
        LinearEquiv.ofBijective fSpan (h1dim p₀)
      have heSpan1 : eSpan 1 = zmodTwoClassifyingGenPow p₀ := by
        change (1 : ZMod 2) • zmodTwoClassifyingGenPow p₀ = _
        exact one_smul (ZMod 2) _
      have heL : eSpan.symm (zmodTwoClassifyingGenPow p₀) = 1 := by
        rw [← heSpan1, eSpan.symm_apply_apply]
      let lMap : TensorProduct (ZMod 2) (BC.modTwoCohomology p₀) (BG.modTwoCohomology q₀) →ₗ[ZMod 2]
          BG.modTwoCohomology q₀ :=
        TensorProduct.lift
          { toFun := fun a ↦ eSpan.symm a • LinearMap.id
            map_add' := fun a₁ a₂ ↦ by ext y; simp [add_smul]
            map_smul' := fun r a ↦ by ext y; simp [mul_smul] }
      have hl := congrArg lMap htmul0'
      rw [map_zero, TensorProduct.lift.tmul] at hl
      change (eSpan.symm (zmodTwoClassifyingGenPow p₀) • LinearMap.id)
          (DirectSum.component (ZMod 2) ℕ (fun s ↦ BG.modTwoCohomology s) q₀ (P.coeff p₀)) = 0 at hl
      rw [heL, one_smul, LinearMap.id_apply] at hl
      exact hq₀ hl
    · intro p _ hpne
      dsimp only [termAt]
      split_ifs with hp
      · rw [← CategoryTheory.comp_apply]
        dsimp only [proj_p₀]
        rw [GradedObject.Monoidal.ι_tensorObjDesc]
        simp [descFun, hpne]
      · simp
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · intro w
    refine DirectSum.induction_on w ⟨0, map_zero ψ⟩ (fun n c ↦ ?_)
      fun _ _ ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ ↦ ⟨P₁ + P₂, by rw [map_add, h₁, h₂]⟩
    suffices ∀ t : (T n : Type),
        DirectSum.of (BC ⊗ BG).modTwoCohomology n (kunnethEquiv n t) ∈ Set.range ψ by
      simpa using this ((kunnethEquiv n).symm c)
    let S : Submodule (ZMod 2) (T n : Type) :=
      Submodule.comap ((DirectSum.lof (ZMod 2) ℕ (fun m ↦ (BC ⊗ BG).modTwoCohomology m) n).comp
        (kunnethEquiv n).toLinearMap) ψ.toLinearMap.range
    suffices hS_top : S = ⊤ by
      intro t
      exact Submodule.mem_comap.mp (hS_top ▸ Submodule.mem_top : t ∈ S)
    by_contra hne_top
    let Q := ModuleCat.of (ZMod 2) ((T n : Type) ⧸ S)
    let qProj : T n ⟶ Q := ModuleCat.ofHom S.mkQ
    have hq_zero : qProj = 0 := by
      refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q h ↦
        ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
      rw [Limits.comp_zero]
      obtain ⟨r, rfl⟩ := eq_smul_zmodTwoClassifyingGenPow p a
      have hsmul : ((r • zmodTwoClassifyingGenPow p : (MC p : Type)) ⊗ₜ[ZMod 2] b :
          (TP p q : Type)) =
          r • ((zmodTwoClassifyingGenPow p : (MC p : Type)) ⊗ₜ[ZMod 2] b) :=
        TensorProduct.smul_tmul' r _ b
      change S.mkQ (GradedObject.Monoidal.ιTensorObj MC MG p q n h
        ((r • zmodTwoClassifyingGenPow p : (MC p : Type)) ⊗ₜ[ZMod 2] b)) = 0
      rw [hsmul, map_smul, map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr,
        smul_zero]
      rw [Submodule.mem_comap]
      refine ⟨Polynomial.monomial p (DirectSum.of BG.modTwoCohomology q b), ?_⟩
      change ψ _ = DirectSum.of (BC ⊗ BG).modTwoCohomology n _
      subst h
      exact hterm_eq p q b
    apply hne_top
    refine eq_top_iff.mpr fun t _ ↦ ?_
    have ht0 : S.mkQ t = 0 := ConcreteCategory.congr_hom hq_zero t
    exact (Submodule.Quotient.mk_eq_zero S).mp ht0

@[simp]
theorem classifyingSpaceProdZModTwoAlgEquiv_X (G : Type) [Group G] :
    classifyingSpaceProdZModTwoAlgEquiv G Polynomial.X =
      TopCat.modTwoCohomologyRingMap (TopCat.ofHom (MonoidHom.snd G ZMod2Mul).classifyingSpaceMap)
        (DirectSum.of (TopCat.of (classifyingSpace ZMod2Mul)).modTwoCohomology 1
          zmodTwoClassifyingGen) := by
  delta classifyingSpaceProdZModTwoAlgEquiv
  exact Polynomial.eval₂_X (TopCat.modTwoCohomologyRingMap
    (TopCat.ofHom (MonoidHom.fst G ZMod2Mul).classifyingSpaceMap)).toRingHom _

@[simp]
theorem classifyingSpaceProdZModTwoAlgEquiv_C (G : Type) [Group G]
    (z : (TopCat.of (classifyingSpace G)).ModTwoCohomologyRing) :
    classifyingSpaceProdZModTwoAlgEquiv G (Polynomial.C z) =
      TopCat.modTwoCohomologyRingMap (TopCat.ofHom (MonoidHom.fst G ZMod2Mul).classifyingSpaceMap)
        z := by
  delta classifyingSpaceProdZModTwoAlgEquiv
  exact Polynomial.eval₂_C (TopCat.modTwoCohomologyRingMap
    (TopCat.ofHom (MonoidHom.fst G ZMod2Mul).classifyingSpaceMap)).toRingHom _

/-! ### 3. Elementary Abelian $2$-Group Cohomology Presentations -/

/-- For every subsingleton group `G`, Milnor's classifying space `classifyingSpace G` is
homeomorphic to `universalGSpace G` and therefore contractible. -/
instance instContractibleSpaceClassifyingSpaceOfSubsingleton (G : Type) [Group G]
    [Subsingleton G] : ContractibleSpace (classifyingSpace G) := by
  let q := classifyingSpaceProj G
  have hinj : Function.Injective q := fun x y hxy ↦ by
    obtain ⟨g, hg, _⟩ := (classifyingSpaceProj_eq_iff_existsUnique (G := G)).mp hxy
    have hg1 : g = (1 : G) := Subsingleton.elim g 1
    rw [hg1, one_smul] at hg
    exact hg.symm
  let e := Equiv.ofBijective q ⟨hinj, classifyingSpaceProj_surjective G⟩
  have hcont_inv : Continuous e.symm :=
    (isQuotientMap_classifyingSpaceProj G).continuous_iff.mpr
      (continuous_id.congr fun x ↦ (e.left_inv x).symm)
  let homeo : universalGSpace G ≃ₜ classifyingSpace G :=
    { toEquiv := e
      continuous_toFun := continuous_classifyingSpaceProj G
      continuous_invFun := hcont_inv }
  exact homeo.symm.contractibleSpace

/-- Elementary abelian $2$-group $E_m := \mathrm{Multiplicative}(\mathrm{Fin}\;m \to
\mathbb{Z}/2\mathbb{Z})$ of rank $m$. -/
abbrev ElemAbelianTwoGroup (m : ℕ) : Type :=
  Multiplicative (Fin m → ZMod 2)

/-- Snoc group isomorphism $E_{m+1} \simeq^* E_m \times \mathbb{Z}_2$ splitting off the last
coordinate `Fin.last m`. -/
def elemAbelianTwoSnocMulEquiv (m : ℕ) :
    ElemAbelianTwoGroup (m + 1) ≃* ElemAbelianTwoGroup m × ZMod2Mul where
  toFun e := (Multiplicative.ofAdd (e.toAdd ∘ Fin.castSucc),
    Multiplicative.ofAdd (e.toAdd (Fin.last m)))
  invFun p := Multiplicative.ofAdd (Fin.lastCases p.2.toAdd p.1.toAdd)
  left_inv e := by
    apply Multiplicative.toAdd.injective
    ext i
    exact Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv p := by
    ext1
    · apply Multiplicative.toAdd.injective
      ext j
      simp
    · apply Multiplicative.toAdd.injective
      simp
  map_mul' _ _ := by
    ext1 <;> rfl

/-- Coordinate projection `ElemAbelianTwoGroup m →* ZMod2Mul` onto the `i`-th factor. -/
def elemAbelianTwoCoordProj {m : ℕ} (i : Fin m) :
    ElemAbelianTwoGroup m →* ZMod2Mul where
  toFun e := Multiplicative.ofAdd (e.toAdd i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Extension-by-zero group inclusion `ElemAbelianTwoGroup m →* ElemAbelianTwoGroup (m + 1)` into
the first `m` coordinates. -/
def elemAbelianTwoInl (m : ℕ) :
    ElemAbelianTwoGroup m →* ElemAbelianTwoGroup (m + 1) :=
  (elemAbelianTwoSnocMulEquiv m).symm.toMonoidHom.comp
    (MonoidHom.inl (ElemAbelianTwoGroup m) ZMod2Mul)

@[simp]
theorem elemAbelianTwoCoordProj_castSucc_comp_inl (m : ℕ) (j : Fin m) :
    (elemAbelianTwoCoordProj j.castSucc).comp (elemAbelianTwoInl m) =
      elemAbelianTwoCoordProj j := by
  refine MonoidHom.ext fun g ↦ Multiplicative.toAdd.injective ?_
  simp [elemAbelianTwoCoordProj, elemAbelianTwoInl, elemAbelianTwoSnocMulEquiv]

/-- Degree-$1$ cohomology generator $y_i \in H^1(\mathrm{B}E_m; \mathbb{F}_2)$ pulled back along
`elemAbelianTwoCoordProj i`. -/
def elemAbelianTwoCohomologyGen {m : ℕ} (i : Fin m) :
    (TopCat.of (classifyingSpace (ElemAbelianTwoGroup m))).modTwoCohomology 1 :=
  TopCat.singularCohomologyMap
    (TopCat.ofHom (elemAbelianTwoCoordProj i).classifyingSpaceMap) 1 zmodTwoClassifyingGen

theorem elemAbelianTwoCohomologyGen_def {m : ℕ} (i : Fin m) :
    elemAbelianTwoCohomologyGen i =
      TopCat.singularCohomologyMap
        (TopCat.ofHom (elemAbelianTwoCoordProj i).classifyingSpaceMap) 1 zmodTwoClassifyingGen :=
  (rfl)

/-- **Multivariate polynomial mod-$2$ cohomology algebra of `ElemAbelianTwoGroup m`**:
$\mathbb{F}_2[y_1, \dots, y_m] \simeq_{\mathbb{F}_2\text{-alg}}
H^*(\mathrm{B}E_m; \mathbb{F}_2)$. -/
@[no_expose]
def elemAbelianTwoCohomologyAlgEquiv :
    ∀ m : ℕ, MvPolynomial (Fin m) (ZMod 2) ≃ₐ[ZMod 2]
      (TopCat.of (classifyingSpace (ElemAbelianTwoGroup m))).ModTwoCohomologyRing
  | 0 =>
    have hfU : (ContinuousMap.const (classifyingSpace (ElemAbelianTwoGroup 0))
        PUnit.unit).IsWeakHomotopyEquivalence := by
      obtain ⟨b₀, hb₀⟩ := id_nullhomotopic (classifyingSpace (ElemAbelianTwoGroup 0))
      have hri : (ContinuousMap.const (classifyingSpace (ElemAbelianTwoGroup 0)) PUnit.unit).comp
          (ContinuousMap.const PUnit.{1} b₀) = ContinuousMap.id PUnit.{1} := by
        ext
      exact ({ toFun := .const _ PUnit.unit
               invFun := .const _ b₀
               left_inv := hb₀.symm
               right_inv := hri ▸ ContinuousMap.Homotopic.refl _ } :
        ContinuousMap.HomotopyEquiv (classifyingSpace (ElemAbelianTwoGroup 0)) PUnit.{1})
          |>.isWeakHomotopyEquivalence
    (MvPolynomial.isEmptyAlgEquiv (ZMod 2) (Fin 0)).trans
      (TopCat.modTwoCohomologyRingPUnitAlgEquiv.symm.trans hfU.modTwoCohomologyRingEquiv)
  | m + 1 =>
    (mvPolySnocAlgEquiv (ZMod 2) m).trans
      ((Polynomial.mapAlgEquiv (elemAbelianTwoCohomologyAlgEquiv m)).trans
        ((classifyingSpaceProdZModTwoAlgEquiv (ElemAbelianTwoGroup m)).trans
          (classifyingSpaceMulEquivModTwoCohomologyAlgEquiv (elemAbelianTwoSnocMulEquiv m))))

@[simp]
theorem elemAbelianTwoCohomologyAlgEquiv_X :
    ∀ {m : ℕ} (i : Fin m),
      elemAbelianTwoCohomologyAlgEquiv m (MvPolynomial.X i) =
        DirectSum.of (TopCat.of (classifyingSpace (ElemAbelianTwoGroup m))).modTwoCohomology 1
          (elemAbelianTwoCohomologyGen i)
  | 0, i => Fin.elim0 i
  | m + 1, i => by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change classifyingSpaceMulEquivModTwoCohomologyAlgEquiv (elemAbelianTwoSnocMulEquiv m)
        (classifyingSpaceProdZModTwoAlgEquiv (ElemAbelianTwoGroup m)
          (Polynomial.map (elemAbelianTwoCohomologyAlgEquiv m).toRingHom
            (mvPolySnocAlgEquiv (ZMod 2) m (MvPolynomial.X (Fin.last m))))) = _
      rw [mvPolySnocAlgEquiv_X_last, Polynomial.map_X, classifyingSpaceProdZModTwoAlgEquiv_X,
        classifyingSpaceMulEquivModTwoCohomologyAlgEquiv_apply, TopCat.modTwoCohomologyRingMap_of,
        TopCat.modTwoCohomologyRingMap_of]
      congr 1
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp,
        ← MonoidHom.classifyingSpaceMap_comp]
      have hproj : (MonoidHom.snd (ElemAbelianTwoGroup m) ZMod2Mul).comp
          (elemAbelianTwoSnocMulEquiv m).toMonoidHom =
          elemAbelianTwoCoordProj (Fin.last m) := by
        ext e
        rfl
      rw [hproj]
      rfl
    · change classifyingSpaceMulEquivModTwoCohomologyAlgEquiv (elemAbelianTwoSnocMulEquiv m)
        (classifyingSpaceProdZModTwoAlgEquiv (ElemAbelianTwoGroup m)
          (Polynomial.map (elemAbelianTwoCohomologyAlgEquiv m).toRingHom
            (mvPolySnocAlgEquiv (ZMod 2) m (MvPolynomial.X j.castSucc)))) = _
      rw [mvPolySnocAlgEquiv_X_castSucc, Polynomial.map_C]
      change classifyingSpaceMulEquivModTwoCohomologyAlgEquiv (elemAbelianTwoSnocMulEquiv m)
        (classifyingSpaceProdZModTwoAlgEquiv (ElemAbelianTwoGroup m)
          (Polynomial.C (elemAbelianTwoCohomologyAlgEquiv m (MvPolynomial.X j)))) = _
      rw [elemAbelianTwoCohomologyAlgEquiv_X j, classifyingSpaceProdZModTwoAlgEquiv_C,
        classifyingSpaceMulEquivModTwoCohomologyAlgEquiv_apply, TopCat.modTwoCohomologyRingMap_of,
        TopCat.modTwoCohomologyRingMap_of]
      congr 1
      dsimp only [elemAbelianTwoCohomologyGen]
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
        ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
        ← TopCat.ofHom_comp, ← TopCat.ofHom_comp, ← MonoidHom.classifyingSpaceMap_comp,
        ← MonoidHom.classifyingSpaceMap_comp]
      have hproj : (elemAbelianTwoCoordProj j).comp
          ((MonoidHom.fst (ElemAbelianTwoGroup m) ZMod2Mul).comp
            (elemAbelianTwoSnocMulEquiv m).toMonoidHom) =
          elemAbelianTwoCoordProj j.castSucc := by
        ext e
        rfl
      rw [hproj]

/-- **Transported multivariate polynomial mod-$2$ cohomology algebra** for any group `E : Type`
equipped with a group isomorphism `e : E ≃* ElemAbelianTwoGroup m`. -/
@[no_expose]
def elemAbelianEquivModTwoCohomologyAlgEquiv {E : Type} [Group E] {m : ℕ}
    (e : E ≃* ElemAbelianTwoGroup m) :
    MvPolynomial (Fin m) (ZMod 2) ≃ₐ[ZMod 2]
      (TopCat.of (classifyingSpace E)).ModTwoCohomologyRing :=
  (elemAbelianTwoCohomologyAlgEquiv m).trans
    (classifyingSpaceMulEquivModTwoCohomologyAlgEquiv e)

@[simp]
theorem elemAbelianEquivModTwoCohomologyAlgEquiv_X {E : Type} [Group E] {m : ℕ}
    (e : E ≃* ElemAbelianTwoGroup m) (i : Fin m) :
    elemAbelianEquivModTwoCohomologyAlgEquiv e (MvPolynomial.X i) =
      DirectSum.of (TopCat.of (classifyingSpace E)).modTwoCohomology 1
        (TopCat.singularCohomologyMap
          (TopCat.ofHom ((elemAbelianTwoCoordProj i).comp e.toMonoidHom).classifyingSpaceMap) 1
          zmodTwoClassifyingGen) := by
  delta elemAbelianEquivModTwoCohomologyAlgEquiv
  change classifyingSpaceMulEquivModTwoCohomologyAlgEquiv e
      (elemAbelianTwoCohomologyAlgEquiv m (MvPolynomial.X i)) = _
  rw [elemAbelianTwoCohomologyAlgEquiv_X, classifyingSpaceMulEquivModTwoCohomologyAlgEquiv_apply,
    TopCat.modTwoCohomologyRingMap_of]
  congr 1
  dsimp only [elemAbelianTwoCohomologyGen]
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp,
    ← MonoidHom.classifyingSpaceMap_comp]

/-- Under `elemAbelianTwoCohomologyAlgEquiv (m + 1)`, the kernel of restriction along
`elemAbelianTwoInl m` is the principal ideal generated by `y_{m+1}`
(`DirectSum.of _ 1 (elemAbelianTwoCohomologyGen (Fin.last m))`). -/
theorem elemAbelianTwoInlPullback_ker_eq_span_last (m : ℕ) :
    RingHom.ker ((TopCat.modTwoCohomologyRingMap
        (TopCat.ofHom (elemAbelianTwoInl m).classifyingSpaceMap)).toRingHom) =
      Ideal.span
        {DirectSum.of (TopCat.of (classifyingSpace (ElemAbelianTwoGroup (m + 1)))).modTwoCohomology
          1 (elemAbelianTwoCohomologyGen (Fin.last m))} := by
  let inlPull := TopCat.modTwoCohomologyRingMap
    (TopCat.ofHom (elemAbelianTwoInl m).classifyingSpaceMap)
  let eqv := elemAbelianTwoCohomologyAlgEquiv (m + 1)
  let eqvM := elemAbelianTwoCohomologyAlgEquiv m
  have hinl_X : inlPull (DirectSum.of _ 1 (elemAbelianTwoCohomologyGen (Fin.last m))) = 0 := by
    rw [TopCat.modTwoCohomologyRingMap_of]
    dsimp only [elemAbelianTwoCohomologyGen]
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, ← TopCat.ofHom_comp,
      ← MonoidHom.classifyingSpaceMap_comp]
    have htriv : (elemAbelianTwoCoordProj (Fin.last m)).comp (elemAbelianTwoInl m) = 1 := by
      ext g
      apply Multiplicative.toAdd.injective
      simp [elemAbelianTwoCoordProj, elemAbelianTwoInl, elemAbelianTwoSnocMulEquiv]
    rw [htriv]
    let toUnit : ElemAbelianTwoGroup m →* ElemAbelianTwoGroup 0 := 1
    let fromUnit : ElemAbelianTwoGroup 0 →* ZMod2Mul := 1
    have hfac : (1 : ElemAbelianTwoGroup m →* ZMod2Mul) = fromUnit.comp toUnit := by ext; rfl
    rw [hfac, MonoidHom.classifyingSpaceMap_comp, TopCat.ofHom_comp,
      TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    have hzeroU : IsZero
        ((TopCat.of (classifyingSpace (ElemAbelianTwoGroup 0))).singularCohomology
          (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 1) :=
      TauCeti.isZero_singularCohomology_of_contractibleSpace _ _ _ _ (by decide)
    have hsubU : Subsingleton
        ((TopCat.of (classifyingSpace (ElemAbelianTwoGroup 0))).modTwoCohomology 1) :=
      ModuleCat.subsingleton_of_isZero hzeroU
    rw [Subsingleton.elim (TopCat.singularCohomologyMap
      (TopCat.ofHom fromUnit.classifyingSpaceMap) 1 zmodTwoClassifyingGen) 0, map_zero, map_zero]
  let lhsHom : MvPolynomial (Fin (m + 1)) (ZMod 2) →+* MvPolynomial (Fin m) (ZMod 2) :=
    (eqvM.symm.toAlgHom.comp (inlPull.comp eqv.toAlgHom)).toRingHom
  let rhsHom : MvPolynomial (Fin (m + 1)) (ZMod 2) →+* MvPolynomial (Fin m) (ZMod 2) :=
    (Polynomial.evalRingHom 0).comp (mvPolySnocAlgEquiv (ZMod 2) m).toRingHom
  have hhom_eq : lhsHom = rhsHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (eqvM.symm.toAlgHom.comp (inlPull.comp eqv.toAlgHom))
          (algebraMap (ZMod 2) _ r) =
        Polynomial.eval 0 (mvPolySnocAlgEquiv (ZMod 2) m (algebraMap (ZMod 2) _ r))
      rw [AlgHom.commutes, AlgEquiv.commutes]
      change algebraMap (ZMod 2) _ r =
        Polynomial.eval 0 (Polynomial.C (algebraMap (ZMod 2) _ r))
      rw [Polynomial.eval_C]
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change eqvM.symm (inlPull (eqv (MvPolynomial.X (Fin.last m)))) =
          Polynomial.eval 0 (mvPolySnocAlgEquiv (ZMod 2) m (MvPolynomial.X (Fin.last m)))
        rw [elemAbelianTwoCohomologyAlgEquiv_X, hinl_X, map_zero, mvPolySnocAlgEquiv_X_last,
          Polynomial.eval_X]
      · change eqvM.symm (inlPull (eqv (MvPolynomial.X j.castSucc))) =
          Polynomial.eval 0 (mvPolySnocAlgEquiv (ZMod 2) m (MvPolynomial.X j.castSucc))
        rw [elemAbelianTwoCohomologyAlgEquiv_X, TopCat.modTwoCohomologyRingMap_of,
          mvPolySnocAlgEquiv_X_castSucc, Polynomial.eval_C]
        have hinl_j : TopCat.singularCohomologyMap
            (TopCat.ofHom (elemAbelianTwoInl m).classifyingSpaceMap) 1
            (elemAbelianTwoCohomologyGen j.castSucc) = elemAbelianTwoCohomologyGen j := by
          dsimp only [elemAbelianTwoCohomologyGen]
          rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
            ← TopCat.ofHom_comp, ← MonoidHom.classifyingSpaceMap_comp]
          have hproj : (elemAbelianTwoCoordProj j.castSucc).comp (elemAbelianTwoInl m) =
              elemAbelianTwoCoordProj j := by
            ext g
            apply Multiplicative.toAdd.injective
            simp [elemAbelianTwoCoordProj, elemAbelianTwoInl, elemAbelianTwoSnocMulEquiv]
          rw [hproj]
        rw [hinl_j, ← elemAbelianTwoCohomologyAlgEquiv_X j]
        exact eqvM.symm_apply_apply _
  ext z
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change inlPull z = 0 ↔ _
  have hz : inlPull z = 0 ↔ lhsHom (eqv.symm z) = 0 := by
    change inlPull z = 0 ↔ eqvM.symm (inlPull (eqv (eqv.symm z))) = 0
    rw [eqv.apply_symm_apply]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ eqvM.symm.injective (h.trans (map_zero _).symm)⟩
  rw [hz, hhom_eq, ← RingHom.mem_ker, mvPoly_evalLastZero_ker_eq_span_last,
    Ideal.mem_span_singleton, ← algEquiv_dvd_iff eqv, eqv.apply_symm_apply,
    elemAbelianTwoCohomologyAlgEquiv_X]

end AlgebraicTopology

end
