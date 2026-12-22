module

public import PaperLib.Analysis.SectorialCalculus.UnboundedFredholm
public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp

import TauCeti.Analysis.Normed.Operator.Resolvent.Characterization
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Unshifted Fredholm Partial Linear Operators and Multiplication Essential Spectra

This module develops the unshifted Fredholm predicate `LinearPMap.IsFredholm` and Fredholm index
`LinearPMap.index` for unbounded partial linear operators $T : \mathcal{D}(T) \subseteq X \to X$
over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, bridges them over $\mathbb{C}$ to
`LinearPMap.IsFredholmShift`, `LinearPMap.fredholmIndex`, `LinearPMap.essentialSpectrum`, and
bounded `ContinuousLinearMap.IsFredholm`, and characterizes the Fredholm essential spectrum of
maximal $L^2$ multiplication operators when level sets have measure zero:

1. **Unshifted Fredholm predicate and index over `RCLike 𝕜`** (`LinearPMap.IsFredholm`,
   `LinearPMap.index`): closed range together with finite-dimensional kernel and cokernel,
   bijectivity criteria, and similarity/conjugation invariance.
2. **Complex shift and bounded-operator bridges**: exact equivalences between
   `A.IsFredholmShift z` and `(z • PaperLib.LinearPMap.id ℂ X - A).IsFredholm`, agreement at $z = 0$
   (`isFredholmShift_zero_iff`, `fredholmIndex_zero`), agreement on `T.toLinearMap.toPMap ⊤` with
   `ContinuousLinearMap.IsFredholm` and `ContinuousLinearMap.index`, similarity invariance of the
   unbounded spectrum (`spectrum_eq_of_conj`), and conjugation invariance of
   `LinearPMap.essentialSpectrum` (`essentialSpectrum_conj`).
3. **Multiplication essential spectrum under null level sets**: if $\varphi : \alpha \to \mathbb{C}$
   is $\mu$-a.e. measurable and $\mu\{x \mid \varphi(x) = z\} = 0$, then closedness of
   $\mathrm{ran}(z I - M_\varphi)$ forces bijectivity onto $L^2(\mu, \mathbb{C})$ via truncated
   dominated convergence, whence $z \in \sigma_{\mathrm{ess}}(M_\varphi) \iff z \in
   \sigma(M_\varphi)$ (`MeasureTheory.mem_essentialSpectrum_l2MultOp_iff_mem_spectrum` and
   `MeasureTheory.mem_essentialSpectrum_mulRealLp_iff_mem_spectrum`), together with concrete
   witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$ and $L^2(\mathbb{R}, \mathbb{C})$.

## Main declarations

* `LinearPMap.IsFredholm`, `LinearPMap.index`, `LinearPMap.isFredholm_of_bijective`,
  `LinearPMap.index_eq_zero_of_bijective`.
* `LinearPMap.isFredholm_iff_of_conj`, `LinearPMap.index_eq_of_conj`,
  `LinearPMap.isFredholm_conj_iff`, `LinearPMap.index_conj`.
* `LinearPMap.isFredholm_toPMap_iff`, `LinearPMap.index_toPMap_eq`,
  `LinearPMap.isFredholmShift_zero_iff`, `LinearPMap.fredholmIndex_zero`,
  `LinearPMap.isFredholmShift_iff_isFredholm_sub`, `LinearPMap.fredholmIndex_eq_index_sub`,
  `LinearPMap.mem_essentialSpectrum_iff_not_isFredholm`, `LinearPMap.spectrum_eq_of_conj`,
  `LinearPMap.essentialSpectrum_conj`.
* `MeasureTheory.mem_essentialSpectrum_l2MultOp_iff_mem_spectrum`,
  `MeasureTheory.mulRealLp_eq_l2MultOp_ofReal`,
  `MeasureTheory.mem_essentialSpectrum_mulRealLp_iff_mem_spectrum`.
* `LinearPMap.isFredholm_id`, `LinearPMap.index_id`,
  `LinearPMap.not_isFredholm_zero_smul_id`, `LinearPMap.not_isFredholm_zero_smul_id_lp_nat`,
  `MeasureTheory.essentialSpectrum_mulRealLp_id_real`.

## References

* Yuming Chen, Vitali Vougalter, *Existence of solutions for a class of integro-differential
  equations with the logarithmic Laplacian and transport*, arXiv:2404.09019 (2024) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal LinearPMap Topology

namespace LinearPMap

/-! ### 1. Unshifted Fredholm Partial Linear Operators over `RCLike 𝕜` -/

section RCLike

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- An unbounded partial linear operator $T : \mathcal{D}(T) \subseteq X \to X$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is **Fredholm** if its range is closed in $X$ and both
its kernel and cokernel are finite-dimensional over $\mathbb{K}$. -/
def IsFredholm (T : X →ₗ.[𝕜] X) : Prop :=
  _root_.IsClosed (LinearMap.range T.toFun : Set X) ∧
    FiniteDimensional 𝕜 (LinearMap.ker T.toFun) ∧
    FiniteDimensional 𝕜 (X ⧸ LinearMap.range T.toFun)

/-- Definitional unfolding of `LinearPMap.IsFredholm`. -/
theorem isFredholm_def (T : X →ₗ.[𝕜] X) :
    T.IsFredholm = (_root_.IsClosed (LinearMap.range T.toFun : Set X) ∧
      FiniteDimensional 𝕜 (LinearMap.ker T.toFun) ∧
      FiniteDimensional 𝕜 (X ⧸ LinearMap.range T.toFun)) := by rfl

/-- Characterization of `LinearPMap.IsFredholm` by closed range and finite-dimensional kernel and
cokernel. -/
@[grind =]
theorem isFredholm_iff (T : X →ₗ.[𝕜] X) :
    T.IsFredholm ↔ _root_.IsClosed (LinearMap.range T.toFun : Set X) ∧
      FiniteDimensional 𝕜 (LinearMap.ker T.toFun) ∧
      FiniteDimensional 𝕜 (X ⧸ LinearMap.range T.toFun) := by rfl

/-- The **Fredholm index** $\mathrm{ind}(T) = \dim_{\mathbb{K}} \ker T -
\dim_{\mathbb{K}}(X / \mathrm{ran}\,T)$ of an unbounded partial linear operator. -/
def index (T : X →ₗ.[𝕜] X) : ℤ :=
  (Module.finrank 𝕜 (LinearMap.ker T.toFun) : ℤ) -
    (Module.finrank 𝕜 (X ⧸ LinearMap.range T.toFun) : ℤ)

/-- Definitional unfolding of `LinearPMap.index`. -/
theorem index_def (T : X →ₗ.[𝕜] X) :
    T.index = (Module.finrank 𝕜 (LinearMap.ker T.toFun) : ℤ) -
      (Module.finrank 𝕜 (X ⧸ LinearMap.range T.toFun) : ℤ) := by rfl

/-- Any partial linear operator mapping its domain bijectively onto $X$ is Fredholm. -/
theorem isFredholm_of_bijective {T : X →ₗ.[𝕜] X} (hbij : Function.Bijective T.toFun) :
    T.IsFredholm := by
  rw [isFredholm_iff, LinearMap.ker_eq_bot.mpr hbij.1, LinearMap.range_eq_top.mpr hbij.2]
  exact ⟨isClosed_univ, inferInstance, inferInstance⟩

/-- Any partial linear operator mapping its domain bijectively onto $X$ has Fredholm index $0$. -/
theorem index_eq_zero_of_bijective {T : X →ₗ.[𝕜] X} (hbij : Function.Bijective T.toFun) :
    T.index = 0 := by
  rw [index_def, LinearMap.ker_eq_bot.mpr hbij.1, LinearMap.range_eq_top.mpr hbij.2]
  have hsub : Subsingleton (X ⧸ (⊤ : Submodule 𝕜 X)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  simp [Module.finrank_zero_of_subsingleton]

private def domainEquivConj {T : X →ₗ.[𝕜] X} {S : Y →ₗ.[𝕜] Y} (e : X ≃L[𝕜] Y)
    (hdom : S.domain = T.domain.map e.toLinearMap) : T.domain ≃ₗ[𝕜] S.domain :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ ⟨e x.val, hdom ▸ ⟨x.val, x.property, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (_root_.map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (_root_.map_smul e _ _) }
    { toFun := fun y ↦ ⟨e.symm y.val, by
        obtain ⟨x, hx, hxy⟩ := (hdom ▸ y.property : y.val ∈ T.domain.map e.toLinearMap)
        have h : e.symm y.val = x := by rw [← hxy]; exact e.symm_apply_apply x
        exact h ▸ hx⟩
      map_add' := fun _ _ ↦ Subtype.ext (_root_.map_add e.symm _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (_root_.map_smul e.symm _ _) }
    (by ext y; exact e.apply_symm_apply y.val)
    (by ext x; exact e.symm_apply_apply x.val)

private lemma toFun_conj_comp {T : X →ₗ.[𝕜] X} {S : Y →ₗ.[𝕜] Y} (e : X ≃L[𝕜] Y)
    (hdom : S.domain = T.domain.map e.toLinearMap)
    (hconj : ∀ x : T.domain, S ⟨e x.val, hdom ▸ ⟨x.val, x.property, rfl⟩⟩ = e (T x)) :
    S.toFun.comp (domainEquivConj e hdom).toLinearMap = e.toLinearMap.comp T.toFun := by
  ext x; exact hconj x

private lemma range_toFun_conj {T : X →ₗ.[𝕜] X} {S : Y →ₗ.[𝕜] Y} (e : X ≃L[𝕜] Y)
    (hdom : S.domain = T.domain.map e.toLinearMap)
    (hconj : ∀ x : T.domain, S ⟨e x.val, hdom ▸ ⟨x.val, x.property, rfl⟩⟩ = e (T x)) :
    LinearMap.range S.toFun = (LinearMap.range T.toFun).map e.toLinearMap := by
  rw [← LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range (domainEquivConj e hdom)),
    toFun_conj_comp e hdom hconj, LinearMap.range_comp]

private def kerEquivConj {T : X →ₗ.[𝕜] X} {S : Y →ₗ.[𝕜] Y} (e : X ≃L[𝕜] Y)
    (hdom : S.domain = T.domain.map e.toLinearMap)
    (hconj : ∀ x : T.domain, S ⟨e x.val, hdom ▸ ⟨x.val, x.property, rfl⟩⟩ = e (T x)) :
    LinearMap.ker T.toFun ≃ₗ[𝕜] LinearMap.ker S.toFun :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ ⟨domainEquivConj e hdom x.val, LinearMap.mem_ker.mpr <| by
        have h := LinearMap.congr_fun (toFun_conj_comp e hdom hconj) x.val
        change (S.toFun.comp (domainEquivConj e hdom).toLinearMap) x.val = 0
        rw [h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.mem_ker.mp x.property,
          _root_.map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (_root_.map_add (domainEquivConj e hdom) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (_root_.map_smul (domainEquivConj e hdom) _ _) }
    { toFun := fun y ↦ ⟨(domainEquivConj e hdom).symm y.val, LinearMap.mem_ker.mpr <| by
        have h := LinearMap.congr_fun (toFun_conj_comp e hdom hconj)
          ((domainEquivConj e hdom).symm y.val)
        have h' : e (T.toFun ((domainEquivConj e hdom).symm y.val)) = 0 := by
          change (e.toLinearMap.comp T.toFun) _ = 0
          rw [← h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
          exact LinearMap.mem_ker.mp y.property
        exact e.injective (h'.trans (_root_.map_zero e).symm)⟩
      map_add' := fun _ _ ↦ Subtype.ext (_root_.map_add (domainEquivConj e hdom).symm _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (_root_.map_smul (domainEquivConj e hdom).symm _ _) }
    (by ext y; exact congrArg Subtype.val (LinearEquiv.apply_symm_apply _ y.val))
    (by ext x; exact congrArg Subtype.val (LinearEquiv.symm_apply_apply _ x.val))

private def quotientMapEquivRCLike (e : X ≃L[𝕜] Y) (M : Submodule 𝕜 X) :
    (X ⧸ M) ≃ₗ[𝕜] (Y ⧸ M.map e.toLinearMap) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ M (M.map e.toLinearMap) e.toLinearMap fun x hx ↦ ⟨x, hx, rfl⟩)
    (Submodule.mapQ (M.map e.toLinearMap) M e.symm.toLinearMap <| by
      rintro _ ⟨x, hx, rfl⟩; change e.symm (e x) ∈ M; rwa [e.symm_apply_apply])
    (by
      ext y; change Submodule.Quotient.mk (e (e.symm y)) = Submodule.Quotient.mk y
      rw [e.apply_symm_apply])
    (by
      ext x; change Submodule.Quotient.mk (e.symm (e x)) = Submodule.Quotient.mk x
      rw [e.symm_apply_apply])

/-- Similarity invariance of `LinearPMap.IsFredholm` under a `ContinuousLinearEquiv`. -/
theorem isFredholm_iff_of_conj {T : X →ₗ.[𝕜] X} {S : Y →ₗ.[𝕜] Y} (e : X ≃L[𝕜] Y)
    (hdom : S.domain = T.domain.map e.toLinearMap)
    (hconj : ∀ x : T.domain, S ⟨e x.val, hdom ▸ ⟨x.val, x.property, rfl⟩⟩ = e (T x)) :
    S.IsFredholm ↔ T.IsFredholm := by
  rw [isFredholm_iff, isFredholm_iff, range_toFun_conj e hdom hconj]
  have hcl : _root_.IsClosed (((LinearMap.range T.toFun).map e.toLinearMap) : Set Y) ↔
      _root_.IsClosed (LinearMap.range T.toFun : Set X) := by
    have heq : (((LinearMap.range T.toFun).map e.toLinearMap) : Set Y) =
        e '' (LinearMap.range T.toFun : Set X) := rfl
    rw [heq]; exact e.toHomeomorph.isClosed_image
  rw [hcl]
  exact and_congr_right fun _ ↦ and_congr
    ⟨fun _ ↦ (kerEquivConj e hdom hconj).symm.finiteDimensional,
      fun _ ↦ (kerEquivConj e hdom hconj).finiteDimensional⟩
    ⟨fun _ ↦ (quotientMapEquivRCLike e _).symm.finiteDimensional,
      fun _ ↦ (quotientMapEquivRCLike e _).finiteDimensional⟩

/-- Similarity invariance of `LinearPMap.index` under a `ContinuousLinearEquiv`. -/
theorem index_eq_of_conj {T : X →ₗ.[𝕜] X} {S : Y →ₗ.[𝕜] Y} (e : X ≃L[𝕜] Y)
    (hdom : S.domain = T.domain.map e.toLinearMap)
    (hconj : ∀ x : T.domain, S ⟨e x.val, hdom ▸ ⟨x.val, x.property, rfl⟩⟩ = e (T x)) :
    S.index = T.index := by
  rw [index_def, index_def, range_toFun_conj e hdom hconj,
    (kerEquivConj e hdom hconj).finrank_eq.symm,
    (quotientMapEquivRCLike e (LinearMap.range T.toFun)).finrank_eq.symm]

/-- Conjugation by a `ContinuousLinearEquiv` preserves `LinearPMap.IsFredholm`. -/
@[simp, grind =]
theorem isFredholm_conj_iff (e : X ≃L[𝕜] Y) (T : X →ₗ.[𝕜] X) :
    (T.conj (e : X ≃ₗ[𝕜] Y)).IsFredholm ↔ T.IsFredholm :=
  isFredholm_iff_of_conj e (conj_domain T (e : X ≃ₗ[𝕜] Y)) (fun x ↦ conj_apply_map x)

/-- Conjugation by a `ContinuousLinearEquiv` preserves `LinearPMap.index`. -/
@[simp, grind =]
theorem index_conj (e : X ≃L[𝕜] Y) (T : X →ₗ.[𝕜] X) :
    (T.conj (e : X ≃ₗ[𝕜] Y)).index = T.index :=
  index_eq_of_conj e (conj_domain T (e : X ≃ₗ[𝕜] Y)) (fun x ↦ conj_apply_map x)

end RCLike

/-! ### 2. Bridges to Complex Fredholm Shifts, Bounded Operators, and Essential Spectrum -/

section ComplexShifts

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private def subIdDomainEquiv (A : X →ₗ.[ℂ] X) (z : ℂ) :
    (z • PaperLib.LinearPMap.id ℂ X - A).domain ≃ₗ[ℂ] A.domain where
  toFun x := ⟨x.val, x.property.2⟩
  invFun x :=
    ⟨x.val, ⟨by rw [smul_domain, PaperLib.LinearPMap.id_domain]; exact Submodule.mem_top,
        x.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma sub_id_toFun_eq_shiftLinearMap (A : X →ₗ.[ℂ] X) (z : ℂ) :
    (z • PaperLib.LinearPMap.id ℂ X - A).toFun =
      (A.shiftLinearMap z).comp (subIdDomainEquiv A z).toLinearMap := by
  ext w
  rw [toFun_eq_coe, sub_apply, smul_apply, PaperLib.LinearPMap.id_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, shiftLinearMap_apply]
  rfl

private def kerSubIdEquivShift (A : X →ₗ.[ℂ] X) (z : ℂ) :
    LinearMap.ker (z • PaperLib.LinearPMap.id ℂ X - A).toFun ≃ₗ[ℂ]
      LinearMap.ker (A.shiftLinearMap z) :=
  LinearEquiv.ofLinearMap
    { toFun := fun w ↦ ⟨subIdDomainEquiv A z w.val, LinearMap.mem_ker.mpr <| by
        have h := LinearMap.congr_fun (sub_id_toFun_eq_shiftLinearMap A z) w.val
        exact h.symm.trans (LinearMap.mem_ker.mp w.property)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨(subIdDomainEquiv A z).symm x.val, LinearMap.mem_ker.mpr <| by
        have h := LinearMap.congr_fun (sub_id_toFun_eq_shiftLinearMap A z)
          ((subIdDomainEquiv A z).symm x.val)
        rw [h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
        exact LinearMap.mem_ker.mp x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by ext; rfl) (by ext; rfl)

/-- Unbounded shift $z I - A$ is a Fredholm shift iff the partial linear operator
$z \cdot \mathrm{id} - A$ satisfies `LinearPMap.IsFredholm`. -/
theorem isFredholmShift_iff_isFredholm_sub (A : X →ₗ.[ℂ] X) (z : ℂ) :
    A.IsFredholmShift z ↔ (z • PaperLib.LinearPMap.id ℂ X - A).IsFredholm := by
  have hran : LinearMap.range (z • PaperLib.LinearPMap.id ℂ X - A).toFun =
      LinearMap.range (A.shiftLinearMap z) := by
    rw [sub_id_toFun_eq_shiftLinearMap A z,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range (subIdDomainEquiv A z))]
  rw [isFredholmShift_iff, isFredholm_iff, hran]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun _ ↦ (kerSubIdEquivShift A z).symm.finiteDimensional,
      fun _ ↦ (kerSubIdEquivShift A z).finiteDimensional⟩

/-- The Fredholm index of the shift $z I - A$ coincides with
`(z • PaperLib.LinearPMap.id ℂ X - A).index`. -/
theorem fredholmIndex_eq_index_sub (A : X →ₗ.[ℂ] X) (z : ℂ) :
    A.fredholmIndex z = (z • PaperLib.LinearPMap.id ℂ X - A).index := by
  have hran : LinearMap.range (z • PaperLib.LinearPMap.id ℂ X - A).toFun =
      LinearMap.range (A.shiftLinearMap z) := by
    rw [sub_id_toFun_eq_shiftLinearMap A z,
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range (subIdDomainEquiv A z))]
  rw [fredholmIndex_def, index_def, hran, (kerSubIdEquivShift A z).finrank_eq]

private lemma range_shiftLinearMap_zero (A : X →ₗ.[ℂ] X) :
    LinearMap.range (A.shiftLinearMap 0) = LinearMap.range A.toFun := by
  ext y; simp only [LinearMap.mem_range, shiftLinearMap_apply, zero_smul, zero_sub]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [toFun_eq_coe, LinearPMap.map_neg, hx]⟩,
    fun ⟨x, hx⟩ ↦ ⟨-x, by rw [LinearPMap.map_neg, neg_neg, ← toFun_eq_coe, hx]⟩⟩

private def kerShiftZeroEquiv (A : X →ₗ.[ℂ] X) :
    LinearMap.ker (A.shiftLinearMap 0) ≃ₗ[ℂ] LinearMap.ker A.toFun :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ ⟨x.val, LinearMap.mem_ker.mpr <| by
        have hx := LinearMap.mem_ker.mp x.property
        rw [shiftLinearMap_apply, zero_smul, zero_sub, neg_eq_zero] at hx
        rwa [toFun_eq_coe]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨x.val, LinearMap.mem_ker.mpr <| by
        rw [shiftLinearMap_apply, zero_smul, zero_sub, neg_eq_zero, ← toFun_eq_coe]
        exact LinearMap.mem_ker.mp x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by ext; rfl) (by ext; rfl)

/-- At $z = 0$, `A.IsFredholmShift 0` is equivalent to unshifted `A.IsFredholm`. -/
@[grind =]
theorem isFredholmShift_zero_iff (A : X →ₗ.[ℂ] X) :
    A.IsFredholmShift 0 ↔ A.IsFredholm := by
  rw [isFredholmShift_iff, isFredholm_iff, range_shiftLinearMap_zero]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦
    ⟨fun _ ↦ (kerShiftZeroEquiv A).finiteDimensional,
      fun _ ↦ (kerShiftZeroEquiv A).symm.finiteDimensional⟩

/-- At $z = 0$, `A.fredholmIndex 0` coincides with unshifted `A.index`. -/
@[simp, grind =]
theorem fredholmIndex_zero (A : X →ₗ.[ℂ] X) :
    A.fredholmIndex 0 = A.index := by
  rw [fredholmIndex_def, index_def, range_shiftLinearMap_zero, (kerShiftZeroEquiv A).finrank_eq]

/-- Characterization of `LinearPMap.essentialSpectrum` in terms of `LinearPMap.IsFredholm`:
$z \in \sigma_{\mathrm{ess}}(A) \iff z I - A$ is not Fredholm. -/
theorem mem_essentialSpectrum_iff_not_isFredholm (A : X →ₗ.[ℂ] X) {z : ℂ} :
    z ∈ A.essentialSpectrum ↔ ¬ (z • PaperLib.LinearPMap.id ℂ X - A).IsFredholm := by
  rw [mem_essentialSpectrum_iff, isFredholmShift_iff_isFredholm_sub]

/-- For a globally defined bounded operator $T \in \mathcal{B}(X)$ on a complex Banach space $X$,
`(T.toLinearMap.toPMap ⊤).IsFredholm` agrees with `ContinuousLinearMap.IsFredholm T`. -/
@[simp, grind =]
theorem isFredholm_toPMap_iff [CompleteSpace X] (T : X →L[ℂ] X) :
    (T.toLinearMap.toPMap ⊤).IsFredholm ↔ T.IsFredholm := by
  rw [← isFredholmShift_zero_iff, isFredholmShift_toPMap_iff, zero_smul, sub_zero]

/-- For a globally defined bounded operator $T \in \mathcal{B}(X)$, `(T.toLinearMap.toPMap ⊤).index`
agrees with `ContinuousLinearMap.index T`. -/
@[simp, grind =]
theorem index_toPMap_eq (T : X →L[ℂ] X) :
    (T.toLinearMap.toPMap ⊤).index = T.index := by
  rw [← fredholmIndex_zero, fredholmIndex_toPMap_eq, zero_smul, sub_zero]

/-- Similarity invariance of `LinearPMap.spectrum` under a `ContinuousLinearEquiv`. -/
theorem spectrum_eq_of_conj {A : X →ₗ.[ℂ] X} {B : Y →ₗ.[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hdom : B.domain = A.domain.map e.toLinearMap)
    (hconj : ∀ x : A.domain, B ⟨e x.val, hdom ▸ ⟨x.val, x.property, rfl⟩⟩ = e (A x)) :
    B.spectrum = A.spectrum := by
  ext z
  rw [← coe_mem_extendedSpectrum_iff B z, ← coe_mem_extendedSpectrum_iff A z,
    extendedSpectrum_eq_of_conj e hdom hconj]

/-- Conjugation by a `ContinuousLinearEquiv` preserves `LinearPMap.essentialSpectrum`. -/
@[simp, grind =]
theorem essentialSpectrum_conj (e : X ≃L[ℂ] Y) (A : X →ₗ.[ℂ] X) :
    (A.conj (e : X ≃ₗ[ℂ] Y)).essentialSpectrum = A.essentialSpectrum :=
  essentialSpectrum_eq_of_conj e (conj_domain A (e : X ≃ₗ[ℂ] Y)) (fun x ↦ conj_apply_map x)

end ComplexShifts

/-! ### 3. Concrete Identity and Zero-Operator Witnesses -/

private lemma bijective_id_toFun (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] :
    Function.Bijective (PaperLib.LinearPMap.id 𝕜 X).toFun := by
  refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · simpa only [toFun_eq_coe, PaperLib.LinearPMap.id_apply] using hxy
  · have hy : y ∈ (PaperLib.LinearPMap.id 𝕜 X).domain := by
      rw [PaperLib.LinearPMap.id_domain]; exact Submodule.mem_top
    exact ⟨⟨y, hy⟩, by rw [toFun_eq_coe, PaperLib.LinearPMap.id_apply]⟩

/-- The identity partial linear operator `PaperLib.LinearPMap.id 𝕜 X` is Fredholm. -/
theorem isFredholm_id (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (PaperLib.LinearPMap.id 𝕜 X).IsFredholm :=
  isFredholm_of_bijective (bijective_id_toFun 𝕜 X)

/-- The identity partial linear operator `PaperLib.LinearPMap.id 𝕜 X` has Fredholm index $0$. -/
theorem index_id (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (PaperLib.LinearPMap.id 𝕜 X).index = 0 :=
  index_eq_zero_of_bijective (bijective_id_toFun 𝕜 X)

/-- On any infinite-dimensional normed space $X$ over $\mathbb{K}$, the everywhere-defined zero
operator `(0 : 𝕜) • PaperLib.LinearPMap.id 𝕜 X` fails to be Fredholm because its cokernel is
isomorphic to $X$. -/
theorem not_isFredholm_zero_smul_id {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X) :
    ¬ ((0 : 𝕜) • PaperLib.LinearPMap.id 𝕜 X).IsFredholm := by
  intro hF
  have hran : LinearMap.range ((0 : 𝕜) • PaperLib.LinearPMap.id 𝕜 X).toFun = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro y ⟨x, rfl⟩
    change ((0 : 𝕜) • PaperLib.LinearPMap.id 𝕜 X) x = 0
    rw [smul_apply, zero_smul]
  have hcoker : FiniteDimensional 𝕜 (X ⧸ (⊥ : Submodule 𝕜 X)) := hran ▸ hF.2.2
  exact hinf (Submodule.quotEquivOfEqBot ⊥ rfl).finiteDimensional

/-- Concrete real infinite-dimensional non-Fredholm witness on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem not_isFredholm_zero_smul_id_lp_nat :
    ¬ ((0 : ℝ) • PaperLib.LinearPMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).IsFredholm := by
  refine not_isFredholm_zero_smul_id fun hfin ↦ ?_
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hval := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x i) hg
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      FunLike.coe_zero, Pi.zero_apply, e] at hval
    rw [Finset.sum_eq_single i] at hval
    · simpa [lp.single_apply] using hval
    · intro j _ hji; simp [lp.single_apply, hji.symm]
    · intro hi'; exact absurd hi hi'
  exact hli.finite.not_infinite inferInstance

end LinearPMap

namespace MeasureTheory

/-! ### 4. Essential Spectrum of Multiplication Operators with Null Level Sets -/

/-- If $\varphi : \alpha \to \mathbb{C}$ is $\mu$-a.e. measurable and the level set
$\{x \mid \varphi(x) = z\}$ is $\mu$-null, then $z$ belongs to the Fredholm essential spectrum of
`l2MultOp μ φ` if and only if $z$ belongs to its spectrum. -/
theorem mem_essentialSpectrum_l2MultOp_iff_mem_spectrum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {φ : α → ℂ} (hφ : AEMeasurable φ μ) {z : ℂ}
    (hnull : μ {x : α | φ x = z} = 0) :
    z ∈ (l2MultOp μ φ).essentialSpectrum ↔ z ∈ (l2MultOp μ φ).spectrum := by
  refine ⟨fun hz ↦ LinearPMap.essentialSpectrum_subset_spectrum _ hz, fun hz ↦ ?_⟩
  rw [LinearPMap.mem_essentialSpectrum_iff]
  intro hFred
  set M := l2MultOp μ φ
  set ψ : α → ℂ := hφ.mk φ
  have hψ_meas : Measurable ψ := hφ.measurable_mk
  have hφψ : φ =ᵐ[μ] ψ := hφ.ae_eq_mk
  have hne : ∀ᵐ x ∂μ, z - φ x ≠ 0 := by
    have h0 : ∀ᵐ x ∂μ, φ x ≠ z := by rw [ae_iff]; simp_rw [not_not]; exact hnull
    exact h0.mono fun _ hx hsub ↦ hx (sub_eq_zero.mp hsub).symm
  have hneψ : ∀ᵐ x ∂μ, z - ψ x ≠ 0 :=
    hne.mp (hφψ.mono fun _ h1 h2 ↦ h1 ▸ h2)
  have hinj : Function.Injective (M.shiftLinearMap z) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hw0 : z • (w : Lp ℂ 2 μ) - M w = 0 := by
      simpa [LinearPMap.shiftLinearMap_apply] using LinearMap.mem_ker.mp hw
    apply Subtype.ext; change (w : Lp ℂ 2 μ) = 0; refine Lp.ext ?_
    filter_upwards [Lp.ext_iff.mp hw0, Lp.coeFn_sub (z • (w : Lp ℂ 2 μ)) (M w),
      Lp.coeFn_smul z (w : Lp ℂ 2 μ), l2MultOp_apply_ae μ φ w,
      Lp.coeFn_zero ℂ 2 μ, hne] with x heq hsub hsm hM hz0 hnz
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hM, ← sub_mul, hz0,
      Pi.zero_apply] at heq
    rw [hz0, Pi.zero_apply]; exact (mul_eq_zero.mp heq).resolve_left hnz
  have hsurj : Function.Surjective (M.shiftLinearMap z) := fun g ↦ by
    let S (n : ℕ) : Set α := {x : α | (n + 1 : ℝ)⁻¹ ≤ ‖z - ψ x‖ ∧ ‖ψ x‖ ≤ n}
    have hS (n : ℕ) : MeasurableSet (S n) :=
      (measurableSet_le measurable_const (measurable_const.sub hψ_meas).norm).inter
        (measurableSet_le hψ_meas.norm measurable_const)
    let gn (n : ℕ) : Lp ℂ 2 μ :=
      ((Lp.memLp g).indicator (hS n).nullMeasurableSet).toLp ((S n).indicator g)
    have hgn_ran (n : ℕ) : gn n ∈ (LinearMap.range (M.shiftLinearMap z) : Set (Lp ℂ 2 μ)) := by
      have hf_mem : MemLp (fun x ↦ (S n).indicator (fun y ↦ (z - ψ y)⁻¹ * g y) x) 2 μ := by
        refine (Lp.memLp g).of_le_mul (c := (n + 1 : ℝ))
          ((((measurable_const.sub hψ_meas).inv).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable g)).indicator (hS n)) (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ S n
        · rw [indicator_of_mem hx, norm_mul, norm_inv]
          exact mul_le_mul_of_nonneg_right
            ((inv_anti₀ (by positivity) hx.1).trans_eq (inv_inv _)) (norm_nonneg _)
        · rw [indicator_of_notMem hx, norm_zero]; positivity
      let fn : Lp ℂ 2 μ := hf_mem.toLp _
      have hfn_dom : fn ∈ M.domain := by
        rw [l2MultOp_domain, mem_l2MultOpDomain_iff]
        have hψ_dom : MemLp (fun x ↦ ψ x * fn x) 2 μ := by
          refine (Lp.memLp fn).of_le_mul (c := (n : ℝ))
            (hψ_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fn))
            (hf_mem.coeFn_toLp.mono fun x hfx ↦ ?_)
          by_cases hx : x ∈ S n
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)
          · dsimp only at hfx ⊢; rw [hfx, indicator_of_notMem hx, mul_zero, norm_zero]; positivity
        exact hψ_dom.ae_eq (hφψ.symm.mono fun x hx ↦ by dsimp only; rw [hx])
      refine ⟨⟨fn, hfn_dom⟩, Lp.ext ?_⟩
      filter_upwards [Lp.coeFn_sub (z • fn) (M ⟨fn, hfn_dom⟩), Lp.coeFn_smul z fn,
        l2MultOp_apply_ae μ φ ⟨fn, hfn_dom⟩, hf_mem.coeFn_toLp,
        ((Lp.memLp g).indicator (hS n).nullMeasurableSet).coeFn_toLp, hφψ]
        with x hsub hsm hM hfx hgx hxφψ
      change ((M.shiftLinearMap z) ⟨fn, hfn_dom⟩ : α → ℂ) x = (gn n : α → ℂ) x
      rw [LinearPMap.shiftLinearMap_apply, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul,
        hM, hxφψ, ← sub_mul, hfx, hgx]
      by_cases hx : x ∈ S n
      · rw [indicator_of_mem hx, indicator_of_mem hx, ← mul_assoc,
          mul_inv_cancel₀ (norm_pos_iff.mp ((by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹).trans_le
            hx.1)), one_mul]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
    have htend : Tendsto gn atTop (𝓝 g) := by
      refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' gn g).mpr <|
        (TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num)
          (Eventually.of_forall fun n ↦ (Lp.aestronglyMeasurable g).indicator (hS n))
          (Lp.memLp g) (C := 1)
          (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ S n <;> simp [hx]) ?_).congr fun n ↦ eLpNorm_congr_ae
          (((Lp.memLp g).indicator (hS n).nullMeasurableSet).coeFn_toLp.sub EventuallyEq.rfl).symm
      filter_upwards [hneψ] with x hnz
      obtain ⟨N, hN⟩ := exists_nat_ge (max ‖(z - ψ x)⁻¹‖ ‖ψ x‖)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      have h1 : ‖(z - ψ x)⁻¹‖ ≤ (n + 1 : ℝ) :=
        (le_max_left _ _).trans (hN.trans (by exact_mod_cast Nat.le_succ_of_le hn))
      have h1' : (n + 1 : ℝ)⁻¹ ≤ ‖z - ψ x‖ := by
        simpa only [norm_inv, inv_inv] using inv_anti₀ (norm_pos_iff.mpr (inv_ne_zero hnz)) h1
      have hxS : x ∈ S n := ⟨h1', (le_max_right _ _).trans (hN.trans (Nat.cast_le.mpr hn))⟩
      exact (indicator_of_mem hxS (g : α → ℂ)).symm
    exact ((LinearPMap.isFredholmShift_iff M z).mp hFred).1.mem_of_tendsto htend
      (Eventually.of_forall hgn_ran)
  have hbij : Function.Bijective (fun x : M.domain ↦ z • (x : Lp ℂ 2 μ) - M x) := by
    have hfun : (fun x : M.domain ↦ z • (x : Lp ℂ 2 μ) - M x) = ⇑(M.shiftLinearMap z) :=
      funext fun x ↦ (M.shiftLinearMap_apply z x).symm
    rw [hfun]; exact ⟨hinj, hsurj⟩
  exact ((LinearPMap.mem_spectrum_iff M z).mp hz)
    ((LinearPMap.IsClosed.mem_continuousResolventSet_iff_bijective
      (l2MultOp_isClosed hφ)).mpr hbij)

/-- Maximal real multiplication `mulRealLp μ f` coincides as a complex partial linear operator on
`Lp ℂ 2 μ` with `l2MultOp μ (fun x ↦ (f x : ℂ))`. -/
theorem mulRealLp_eq_l2MultOp_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) :
    mulRealLp μ f = l2MultOp μ (fun x ↦ (f x : ℂ)) := by
  have hdom : (mulRealLp μ f).domain = (l2MultOp μ (fun x ↦ (f x : ℂ))).domain := by
    ext g; rw [mem_mulRealLp_domain_iff, l2MultOp_domain, mem_l2MultOpDomain_iff]
  refine LinearPMap.ext hdom fun g hf hg ↦ Lp.ext ?_
  exact (coeFn_mulRealLp_apply μ f ⟨g, hf⟩).trans
    (l2MultOp_apply_ae μ (fun t ↦ (f t : ℂ)) ⟨g, hg⟩).symm

/-- For an $\mu$-a.e. measurable real symbol $f : \alpha \to \mathbb{R}$, if the real level set
$f^{-1}(\{r\})$ is $\mu$-null whenever $z = (r : \mathbb{C})$, then $z \in
\sigma_{\mathrm{ess}}(M_f) \iff z \in \sigma(M_f)$. -/
theorem mem_essentialSpectrum_mulRealLp_iff_mem_spectrum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} (hf : AEMeasurable f μ) {z : ℂ}
    (hnull : ∀ r : ℝ, z = (r : ℂ) → μ (f ⁻¹' {r}) = 0) :
    z ∈ (mulRealLp μ f).essentialSpectrum ↔ z ∈ (mulRealLp μ f).spectrum := by
  rw [mulRealLp_eq_l2MultOp_ofReal]
  refine mem_essentialSpectrum_l2MultOp_iff_mem_spectrum μ
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hf) ?_
  change μ {x : α | (f x : ℂ) = z} = 0
  by_cases him : z.im = 0
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
    have hset : {x : α | (f x : ℂ) = z} = f ⁻¹' {z.re} := by
      ext x; rw [hz]; simp
    rw [hset]; exact hnull z.re hz
  · have hset : {x : α | (f x : ℂ) = z} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      exact him (by simpa using (congrArg Complex.im hx).symm)
    rw [hset, measure_empty]

/-- Concrete witness on $L^2(\mathbb{R}, \mathbb{C})$: the position multiplication operator
`mulRealLp volume id` has Fredholm essential spectrum equal to the entire real axis in $\mathbb{C}$.
-/
theorem essentialSpectrum_mulRealLp_id_real :
    (mulRealLp (volume : Measure ℝ) (id : ℝ → ℝ)).essentialSpectrum = Set.range Complex.ofReal := by
  have hspec : (mulRealLp (volume : Measure ℝ) (id : ℝ → ℝ)).spectrum =
      Set.range Complex.ofReal := by
    rw [spectrum_mulRealLp_eq_ofReal_essentialRange (volume : Measure ℝ) id
      measurable_id.aemeasurable]
    have heq := essentialRange_eq_closure_image_of_continuousOn (volume : Measure ℝ)
      (s := (Set.univ : Set ℝ)) isOpen_univ (by simp)
      (fun U hU _ hUne ↦ (hU.measure_pos (volume : Measure ℝ) hUne).ne') continuousOn_id
    rw [heq, Set.image_id, closure_univ, Set.image_univ]
  ext z
  rw [mem_essentialSpectrum_mulRealLp_iff_mem_spectrum (volume : Measure ℝ)
      measurable_id.aemeasurable (fun r _ ↦ by simp), hspec]

end MeasureTheory

end
