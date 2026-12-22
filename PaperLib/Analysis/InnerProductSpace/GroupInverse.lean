module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Bounded Group Inverses and Split Operators on Hilbert Spaces

Bounded operator theory for algebraically range-kernel complemented endomorphisms (*split
operators*), oblique range-kernel projections, bounded group inverses, and EP operators on
complete Hilbert spaces over `𝕜` (`[RCLike 𝕜]`), proved under standard Lean axioms.

Given a bounded linear endomorphism `T : H →L[𝕜] H` on a complete Hilbert space `H`, `T` is a
*split operator* (`ContinuousLinearMap.IsSplitOperator`) when its range and kernel are algebraic
complements (`IsCompl T.range T.ker`). By Banach's open mapping theorem applied to the restricted
action on `T.kerᗮ × T.ker`, algebraic range-kernel complementarity automatically forces `T.range`
to be closed and upgrades `IsCompl T.range T.ker` to a topological splitting
`Submodule.IsTopCompl T.range T.ker`. This yields the bounded oblique projection
`ContinuousLinearMap.rangeKerProj` onto `T.range` along `T.ker` and the unique bounded *group
inverse* `ContinuousLinearMap.groupInverse` (`T♯`) satisfying `T ∘L T♯ ∘L T = T`,
`T♯ ∘L T ∘L T♯ = T♯`, and `T ∘L T♯ = T♯ ∘L T`.

We establish Robert's characterization of split operators (`IsSplitOperator T`, range-kernel
stability `(T ^ 2).range = T.range ∧ (T ^ 2).ker = T.ker`, and existence of a bounded group
inverse), the Corach–Maestripieri factorization `Q⁺ = P_{(ker Q)ᗮ} ∘L P_{ran Q}` for the
Moore–Penrose pseudoinverse of any bounded idempotent `Q` together with its dual product identity
`(P_{ran Q} ∘L P_{(ker Q)ᗮ})⁺ = Q†`, adjoint invariance of splitness and group inversion, and the
EP-operator criterion `T♯ = T⁺ ↔ T.range = T†.range`, complemented by concrete sharpness witnesses
on `EuclideanSpace 𝕜 (Fin 2)`.

## Main declarations

* Split operators & oblique projection: `ContinuousLinearMap.IsSplitOperator`,
  `ContinuousLinearMap.IsSplitOperator.isClosed_range`,
  `ContinuousLinearMap.IsSplitOperator.isTopCompl`, `ContinuousLinearMap.rangeKerProj`,
  `ContinuousLinearMap.comp_rangeKerProj`, `ContinuousLinearMap.rangeKerProj_comp`.
* Bounded group inverse & Robert's equivalence: `ContinuousLinearMap.IsGroupInverse`,
  `ContinuousLinearMap.IsSplitOperator.rangeEquiv`, `ContinuousLinearMap.groupInverse`,
  `ContinuousLinearMap.isGroupInverse_groupInverse`,
  `ContinuousLinearMap.eq_groupInverse_iff_isGroupInverse`,
  `ContinuousLinearMap.comp_groupInverse_eq_rangeKerProj`,
  `ContinuousLinearMap.groupInverse_comp_eq_rangeKerProj`,
  `ContinuousLinearMap.isSplitOperator_iff_range_sq_and_ker_sq`,
  `ContinuousLinearMap.isSplitOperator_iff_exists_isGroupInverse`,
  `ContinuousLinearMap.isSplitOperator_tfae`.
* Idempotent Moore–Penrose factorization, adjoints & EP operators:
  `ContinuousLinearMap.moorePenrose_of_isIdempotentElem`,
  `ContinuousLinearMap.isClosed_range_starProjection_comp_starProjection_of_isIdempotentElem`,
  `ContinuousLinearMap.moorePenrose_starProjection_range_comp_ker_orthogonal_of_isIdempotentElem`,
  `ContinuousLinearMap.isSplitOperator_adjoint_iff`, `ContinuousLinearMap.groupInverse_adjoint`,
  `ContinuousLinearMap.adjoint_rangeKerProj`,
  `ContinuousLinearMap.isSplitOperator_of_isClosed_range_of_range_eq_range_adjoint`,
  `ContinuousLinearMap.IsSelfAdjoint.isSplitOperator_of_isClosed_range`,
  `ContinuousLinearMap.groupInverse_eq_moorePenrose_iff`.
* Sharpness witnesses on `EuclideanSpace 𝕜 (Fin 2)`:
  `ContinuousLinearMap.exists_oblique_splitOperator_groupInverse_ne_moorePenrose_finTwo`,
  `ContinuousLinearMap.exists_nilpotent_not_isSplitOperator_finTwo`.

## References

* Guillermina Fongi, María Celeste Gonzalez, *Proper splittings of Hilbert space operators*,
  arXiv:2403.10247 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProduct InnerProductSpace

namespace ContinuousLinearMap

/-! ### Algebraic predicates, ascent-descent stability, and uniqueness -/

section Algebraic

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A continuous linear endomorphism `T : H →L[𝕜] H` is a *split operator* if its range and kernel
are algebraic complements in `H`. On a complete Hilbert space, this automatically forces `T.range`
to be closed and the direct-sum decomposition `H = T.range ⊕ T.ker` to be topological. -/
def IsSplitOperator (T : H →L[𝕜] H) : Prop :=
  IsCompl T.range T.ker

/-- Definitional equality for `ContinuousLinearMap.IsSplitOperator`. -/
theorem isSplitOperator_def (T : H →L[𝕜] H) :
    T.IsSplitOperator = IsCompl T.range T.ker := by rfl

@[simp, grind =]
theorem isSplitOperator_iff (T : H →L[𝕜] H) :
    T.IsSplitOperator ↔ IsCompl T.range T.ker := Iff.rfl

/-- A continuous linear operator `X : H →L[𝕜] H` is a *group inverse* of `T : H →L[𝕜] H` if
`T ∘L X ∘L T = T`, `X ∘L T ∘L X = X`, and `T ∘L X = X ∘L T`. -/
def IsGroupInverse (T X : H →L[𝕜] H) : Prop :=
  T ∘L X ∘L T = T ∧ X ∘L T ∘L X = X ∧ T ∘L X = X ∘L T

/-- Definitional equality for `ContinuousLinearMap.IsGroupInverse`. -/
theorem isGroupInverse_def (T X : H →L[𝕜] H) :
    T.IsGroupInverse X = (T ∘L X ∘L T = T ∧ X ∘L T ∘L X = X ∧ T ∘L X = X ∘L T) := by rfl

@[grind =]
theorem isGroupInverse_iff (T X : H →L[𝕜] H) :
    T.IsGroupInverse X ↔ T ∘L X ∘L T = T ∧ X ∘L T ∘L X = X ∧ T ∘L X = X ∘L T := Iff.rfl

/-- Symmetry of the group-inverse relation: if `X` is a group inverse of `T`, then `T` is a group
inverse of `X`. -/
theorem IsGroupInverse.symm {T X : H →L[𝕜] H} (h : T.IsGroupInverse X) :
    X.IsGroupInverse T :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Uniqueness of the bounded group inverse: an operator admits at most one group inverse. -/
theorem IsGroupInverse.unique {T X Y : H →L[𝕜] H}
    (hX : T.IsGroupInverse X) (hY : T.IsGroupInverse Y) : X = Y := by
  rcases hX with ⟨hTXT, hXTX, hTX⟩
  rcases hY with ⟨hTYT, hYTY, hTY⟩
  have hproj : T ∘L X = T ∘L Y := by
    calc
      T ∘L X = (T ∘L Y ∘L T) ∘L X := by rw [hTYT]
      _ = (T ∘L Y) ∘L (T ∘L X) := by simp only [comp_assoc]
      _ = (Y ∘L T) ∘L (X ∘L T) := by rw [hTY, hTX]
      _ = Y ∘L (T ∘L X ∘L T) := by simp only [comp_assoc]
      _ = Y ∘L T := by rw [hTXT]
      _ = T ∘L Y := hTY.symm
  calc
    X = X ∘L (T ∘L X) := hXTX.symm
    _ = X ∘L (T ∘L Y) := by rw [hproj]
    _ = (X ∘L T) ∘L Y := (comp_assoc X T Y).symm
    _ = (T ∘L X) ∘L Y := by rw [← hTX]
    _ = (T ∘L Y) ∘L Y := by rw [hproj]
    _ = (Y ∘L T) ∘L Y := by rw [hTY]
    _ = Y ∘L T ∘L Y := comp_assoc Y T Y
    _ = Y := hYTY

/-- Robert's ascent-descent criterion: `T` is a split operator (`H = T.range ⊕ T.ker`) if and only
if `(T ^ 2).range = T.range` and `(T ^ 2).ker = T.ker`. -/
theorem isSplitOperator_iff_range_sq_and_ker_sq (T : H →L[𝕜] H) :
    T.IsSplitOperator ↔ (T ^ 2).range = T.range ∧ (T ^ 2).ker = T.ker := by
  have hsq : T ^ 2 = T ∘L T := sq T
  constructor
  · intro hT
    refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, rfl⟩
      rw [coe_coe, hsq, comp_apply]
      exact LinearMap.mem_range_self _ (T x)
    · rintro _ ⟨x, rfl⟩
      have hx_sup : x ∈ T.range ⊔ T.ker := by
        rw [hT.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp hx_sup with ⟨_, ⟨u, rfl⟩, v, hv, rfl⟩
      refine ⟨u, ?_⟩
      rw [LinearMap.mem_ker, coe_coe] at hv
      rw [coe_coe, coe_coe, hsq, comp_apply, map_add, hv, add_zero]
    · intro x hx
      rw [LinearMap.mem_ker, coe_coe, hsq, comp_apply] at hx
      have hmem : T x ∈ T.range ⊓ T.ker :=
        ⟨LinearMap.mem_range_self _ x, by simpa [LinearMap.mem_ker] using hx⟩
      rw [hT.inf_eq_bot, Submodule.mem_bot] at hmem
      simpa [LinearMap.mem_ker] using hmem
    · intro x hx
      rw [LinearMap.mem_ker, coe_coe] at hx ⊢
      rw [hsq, comp_apply, hx, map_zero]
  · rintro ⟨hrange, hker⟩
    rw [isSplitOperator_iff]
    refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
    · rintro y ⟨⟨x, rfl⟩, hyker⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, coe_coe] at hyker
      have hx_sq : x ∈ (T ^ 2).ker := by
        rw [LinearMap.mem_ker, coe_coe, hsq, comp_apply]
        exact hyker
      rw [hker, LinearMap.mem_ker, coe_coe] at hx_sq
      rw [Submodule.mem_bot]
      exact hx_sq
    · intro x _
      have hTx : T x ∈ (T ^ 2).range := by
        rw [hrange]
        exact LinearMap.mem_range_self _ x
      rcases hTx with ⟨z, hz⟩
      rw [coe_coe, hsq, comp_apply] at hz
      refine Submodule.mem_sup.mpr ⟨T z, LinearMap.mem_range_self _ z, x - T z, ?_, ?_⟩
      · rw [LinearMap.mem_ker, coe_coe, map_sub, hz, sub_self]
      · exact add_sub_cancel (T z) x

/-- Any operator admitting a bounded group inverse is a split operator. -/
theorem IsGroupInverse.isSplitOperator {T X : H →L[𝕜] H} (hX : T.IsGroupInverse X) :
    T.IsSplitOperator := by
  rcases hX with ⟨hTXT, _, hTX⟩
  have hsq : T ^ 2 = T ∘L T := sq T
  rw [isSplitOperator_iff_range_sq_and_ker_sq]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [coe_coe, hsq, comp_apply]
    exact LinearMap.mem_range_self _ (T x)
  · rintro _ ⟨x, rfl⟩
    refine ⟨X x, ?_⟩
    rw [coe_coe, coe_coe, hsq]
    have hcomp : (T ∘L T) ∘L X = T := by rw [comp_assoc, hTX, hTXT]
    exact DFunLike.congr_fun hcomp x
  · intro x hx
    rw [LinearMap.mem_ker, coe_coe, hsq] at hx
    rw [LinearMap.mem_ker, coe_coe]
    have hcomp : X ∘L (T ∘L T) = T := by rw [← comp_assoc, ← hTX, comp_assoc, hTXT]
    calc
      T x = (X ∘L (T ∘L T)) x := DFunLike.congr_fun hcomp.symm x
      _ = X ((T ∘L T) x) := rfl
      _ = 0 := by rw [hx, map_zero]
  · intro x hx
    rw [LinearMap.mem_ker, coe_coe] at hx ⊢
    rw [hsq, comp_apply, hx, map_zero]

private lemma isClosed_range_of_isIdempotentElem {Q : H →L[𝕜] H} (hQ : IsIdempotentElem Q) :
    IsClosed (Q.range : Set H) :=
  (IsIdempotentElem.isTopCompl hQ).isClosed

private lemma starProjection_congr {U V : Submodule 𝕜 H}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) :
    U.starProjection = V.starProjection := by
  subst h
  rfl

end Algebraic

/-! ### Complete Hilbert-space theory: closed range, oblique projection, and group inverse -/

section CompleteHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every split operator on a complete Hilbert space has closed range. -/
theorem IsSplitOperator.isClosed_range {T : H →L[𝕜] H} (hT : T.IsSplitOperator) :
    IsClosed (T.range : Set H) := by
  let K : Submodule 𝕜 H := T.ker
  have : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  let Φ : (Kᗮ × K) →L[𝕜] H := (T.comp Kᗮ.subtypeL).coprod K.subtypeL
  have hΦ_apply (p : Kᗮ × K) : Φ p = T (p.1 : H) + (p.2 : H) := rfl
  have hbij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      rintro ⟨u, v⟩ huv
      rw [hΦ_apply] at huv
      have hTu_mem : T (u : H) ∈ T.range ⊓ T.ker := by
        refine ⟨LinearMap.mem_range_self _ (u : H), ?_⟩
        rw [eq_neg_of_add_eq_zero_left huv]
        exact K.neg_mem v.property
      rw [hT.inf_eq_bot, Submodule.mem_bot] at hTu_mem
      have hu_bot : (u : H) ∈ K ⊓ Kᗮ := ⟨by simpa [K, LinearMap.mem_ker] using hTu_mem, u.property⟩
      rw [K.inf_orthogonal_eq_bot, Submodule.mem_bot] at hu_bot
      exact Prod.ext (Subtype.ext hu_bot) (Subtype.ext (by simpa [hTu_mem] using huv))
    · intro x
      have hx_sup : x ∈ T.range ⊔ T.ker := by rw [hT.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hx_sup with ⟨_, ⟨w, rfl⟩, v, hv, rfl⟩
      let u : Kᗮ := ⟨w - K.starProjection w, K.sub_starProjection_mem_orthogonal w⟩
      refine ⟨(u, ⟨v, hv⟩), ?_⟩
      have hKproj : T (K.starProjection w) = 0 := by
        have hmem : K.starProjection w ∈ T.ker := K.starProjection_apply_mem w
        rwa [LinearMap.mem_ker, coe_coe] at hmem
      simp [hΦ_apply, u, map_sub, hKproj]
  let e : (Kᗮ × K) ≃L[𝕜] H :=
    ContinuousLinearEquiv.ofBijective Φ
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  let S : Set (Kᗮ × K) := Set.univ ×ˢ {(0 : K)}
  have hrange_eq : (T.range : Set H) = e '' S := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      let u : Kᗮ := ⟨w - K.starProjection w, K.sub_starProjection_mem_orthogonal w⟩
      refine ⟨(u, 0), ⟨trivial, rfl⟩, ?_⟩
      have hKproj : T (K.starProjection w) = 0 := by
        have hmem : K.starProjection w ∈ T.ker := K.starProjection_apply_mem w
        rwa [LinearMap.mem_ker, coe_coe] at hmem
      simp [e, hΦ_apply, u, map_sub, hKproj]
    · rintro ⟨⟨u, v⟩, ⟨_, hv0⟩, rfl⟩
      rw [Set.mem_singleton_iff] at hv0
      subst hv0
      simp [e, hΦ_apply]
  rw [hrange_eq]
  exact e.toHomeomorph.isClosed_image.mpr (isClosed_univ.prod isClosed_singleton)

/-- The range of a split operator on a complete Hilbert space admits an orthogonal projection. -/
theorem IsSplitOperator.hasOrthogonalProjection_range {T : H →L[𝕜] H} (hT : T.IsSplitOperator) :
    T.range.HasOrthogonalProjection :=
  have : CompleteSpace T.range := hT.isClosed_range.completeSpace_coe
  inferInstance

/-- For a split operator `T : H →L[𝕜] H` on a complete Hilbert space, `T.range` and `T.ker` are
topological complements. -/
theorem IsSplitOperator.isTopCompl {T : H →L[𝕜] H} (hT : T.IsSplitOperator) :
    Submodule.IsTopCompl T.range T.ker := by
  have : CompleteSpace T.range := hT.isClosed_range.completeSpace_coe
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let Ψ : (T.range × T.ker) →L[𝕜] H := T.range.subtypeL.coprod T.ker.subtypeL
  have hΨ_coe : (Ψ : T.range × T.ker → H) = T.range.prodEquivOfIsCompl T.ker hT := by
    ext p; rfl
  have hbij : Function.Bijective Ψ := by
    rw [hΨ_coe]
    exact (T.range.prodEquivOfIsCompl T.ker hT).bijective
  let e : (T.range × T.ker) ≃L[𝕜] H :=
    ContinuousLinearEquiv.ofBijective Ψ
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  rw [Submodule.IsCompl.isTopCompl_iff_isHomeomorph_prodEquivOfIsCompl hT, ← hΨ_coe]
  exact e.toHomeomorph.isHomeomorph

/-- The bounded oblique projection onto `T.range` along `T.ker` associated with a split operator
`T : H →L[𝕜] H`. -/
noncomputable def rangeKerProj (T : H →L[𝕜] H) (hT : T.IsSplitOperator) : H →L[𝕜] H :=
  T.range.projectionL T.ker hT.isTopCompl

/-- Explicit formula for `ContinuousLinearMap.rangeKerProj` in terms of `Submodule.projectionL`. -/
theorem rangeKerProj_def (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    T.rangeKerProj hT = T.range.projectionL T.ker hT.isTopCompl := by rfl

@[simp] theorem isIdempotentElem_rangeKerProj (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    IsIdempotentElem (T.rangeKerProj hT) :=
  Submodule.isIdempotentElem_projectionL hT.isTopCompl

@[simp] theorem range_rangeKerProj (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    (T.rangeKerProj hT).range = T.range :=
  Submodule.range_projectionL hT.isTopCompl

@[simp] theorem ker_rangeKerProj (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    (T.rangeKerProj hT).ker = T.ker :=
  Submodule.ker_projectionL hT.isTopCompl

theorem rangeKerProj_apply_mem_range (T : H →L[𝕜] H) (hT : T.IsSplitOperator) (x : H) :
    T.rangeKerProj hT x ∈ T.range :=
  Submodule.projectionL_apply_mem hT.isTopCompl x

theorem rangeKerProj_eq_self_iff (T : H →L[𝕜] H) (hT : T.IsSplitOperator) (x : H) :
    T.rangeKerProj hT x = x ↔ x ∈ T.range :=
  Submodule.projectionL_eq_self_iff hT.isTopCompl x

theorem rangeKerProj_apply_eq_zero_iff (T : H →L[𝕜] H) (hT : T.IsSplitOperator) {x : H} :
    T.rangeKerProj hT x = 0 ↔ x ∈ T.ker :=
  Submodule.projectionL_apply_eq_zero_iff hT.isTopCompl

@[simp] theorem comp_rangeKerProj (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    T ∘L T.rangeKerProj hT = T := by
  ext x
  have hidem : T.rangeKerProj hT (T.rangeKerProj hT x) = T.rangeKerProj hT x :=
    DFunLike.congr_fun (T.isIdempotentElem_rangeKerProj hT) x
  have hker : x - T.rangeKerProj hT x ∈ T.ker := by
    rw [← T.ker_rangeKerProj hT, LinearMap.mem_ker, coe_coe, map_sub, hidem, sub_self]
  rw [LinearMap.mem_ker, coe_coe, map_sub, sub_eq_zero] at hker
  exact hker.symm

@[simp] theorem rangeKerProj_comp (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    T.rangeKerProj hT ∘L T = T := by
  ext x
  exact (T.rangeKerProj_eq_self_iff hT (T x)).mpr (LinearMap.mem_range_self _ x)

/-- Restricting a split operator `T : H →L[𝕜] H` to `T.range` defines a continuous linear
automorphism `T.range ≃L[𝕜] T.range`. -/
noncomputable def IsSplitOperator.rangeEquiv {T : H →L[𝕜] H} (hT : T.IsSplitOperator) :
    T.range ≃L[𝕜] T.range := by
  have : CompleteSpace T.range := hT.isClosed_range.completeSpace_coe
  let f : T.range →L[𝕜] T.range :=
    (T.domRestrict T.range).codRestrict T.range fun x ↦ LinearMap.mem_range_self _ (x : H)
  have hf_coe (x : T.range) : (f x : H) = T (x : H) := rfl
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hx0 : T (x : H) = 0 := by simpa [hf_coe] using congrArg Subtype.val hx
      have hmem : (x : H) ∈ T.range ⊓ T.ker := ⟨x.property, by simpa [LinearMap.mem_ker] using hx0⟩
      rw [hT.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    · intro y
      rcases y.property with ⟨z, hz⟩
      refine ⟨⟨T.rangeKerProj hT z, T.rangeKerProj_apply_mem_range hT z⟩, Subtype.ext ?_⟩
      rw [hf_coe]
      exact (DFunLike.congr_fun (T.comp_rangeKerProj hT) z).trans hz
  exact ContinuousLinearEquiv.ofBijective f
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

@[simp] theorem IsSplitOperator.rangeEquiv_apply {T : H →L[𝕜] H} (hT : T.IsSplitOperator)
    (x : T.range) : (hT.rangeEquiv x : H) = T (x : H) := by rfl

@[simp] theorem IsSplitOperator.apply_rangeEquiv_symm {T : H →L[𝕜] H} (hT : T.IsSplitOperator)
    (y : T.range) : T (hT.rangeEquiv.symm y : H) = (y : H) := by
  rw [← hT.rangeEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The bounded *group inverse* `T♯` of a split operator `T : H →L[𝕜] H` on a complete Hilbert
space. It projects along `T.ker` onto `T.range`, inverts the isomorphism
`hT.rangeEquiv : T.range ≃L[𝕜] T.range`, and embeds `T.range` back into `H`. -/
noncomputable def groupInverse (T : H →L[𝕜] H) (hT : T.IsSplitOperator) : H →L[𝕜] H :=
  T.range.subtypeL ∘L hT.rangeEquiv.symm.toContinuousLinearMap ∘L
    T.range.projectionOntoL T.ker hT.isTopCompl

/-- Explicit composition formula for `ContinuousLinearMap.groupInverse`. -/
theorem groupInverse_def (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    T.groupInverse hT =
      T.range.subtypeL ∘L hT.rangeEquiv.symm.toContinuousLinearMap ∘L
        T.range.projectionOntoL T.ker hT.isTopCompl := by rfl

theorem groupInverse_apply_mem_range (T : H →L[𝕜] H) (hT : T.IsSplitOperator) (x : H) :
    T.groupInverse hT x ∈ T.range := by
  rw [groupInverse_def]
  exact Subtype.coe_prop _

@[simp] theorem comp_groupInverse_eq_rangeKerProj (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    T ∘L T.groupInverse hT = T.rangeKerProj hT := by
  ext x
  simp only [comp_apply, groupInverse_def, Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe, IsSplitOperator.apply_rangeEquiv_symm,
    Submodule.coe_projectionOntoL_apply, rangeKerProj_def]

@[simp] theorem groupInverse_comp_eq_rangeKerProj (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    T.groupInverse hT ∘L T = T.rangeKerProj hT := by
  ext x
  let u : T.range := ⟨T.rangeKerProj hT x, T.rangeKerProj_apply_mem_range hT x⟩
  have hTu : T (u : H) = T x := DFunLike.congr_fun (T.comp_rangeKerProj hT) x
  have hproj : T.range.projectionOntoL T.ker hT.isTopCompl (T x) = hT.rangeEquiv u := by
    apply Subtype.ext
    rw [Submodule.coe_projectionOntoL_apply,
      (Submodule.projectionL_eq_self_iff hT.isTopCompl (T x)).mpr (LinearMap.mem_range_self _ x),
      IsSplitOperator.rangeEquiv_apply, hTu]
  simp only [comp_apply, groupInverse_def, hproj, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, Submodule.subtypeL_apply, u]

/-- The operator `T.groupInverse hT` satisfies the three defining equations of the group inverse of
`T`. -/
@[simp] theorem isGroupInverse_groupInverse (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    T.IsGroupInverse (T.groupInverse hT) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [T.groupInverse_comp_eq_rangeKerProj hT, T.comp_rangeKerProj hT]
  · rw [T.comp_groupInverse_eq_rangeKerProj hT]
    ext x
    have hproj :
        T.range.projectionOntoL T.ker hT.isTopCompl (T.rangeKerProj hT x) =
          T.range.projectionOntoL T.ker hT.isTopCompl x := by
      apply Subtype.ext
      rw [Submodule.coe_projectionOntoL_apply, Submodule.coe_projectionOntoL_apply,
        ← rangeKerProj_def]
      exact DFunLike.congr_fun (T.isIdempotentElem_rangeKerProj hT) x
    simp only [groupInverse_def, comp_apply, hproj]
  · rw [T.comp_groupInverse_eq_rangeKerProj hT, T.groupInverse_comp_eq_rangeKerProj hT]

/-- Characterization of `T.groupInverse hT` as the unique bounded group inverse of `T`. -/
theorem eq_groupInverse_iff_isGroupInverse (T : H →L[𝕜] H) (hT : T.IsSplitOperator)
    (X : H →L[𝕜] H) : X = T.groupInverse hT ↔ T.IsGroupInverse X :=
  ⟨fun h ↦ h ▸ T.isGroupInverse_groupInverse hT,
    fun h ↦ h.unique (T.isGroupInverse_groupInverse hT)⟩

@[simp] theorem range_groupInverse (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    (T.groupInverse hT).range = T.range := by
  refine le_antisymm ?_ fun y hy ↦ ⟨T y, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact T.groupInverse_apply_mem_range hT x
  · have hcomp := DFunLike.congr_fun (T.groupInverse_comp_eq_rangeKerProj hT) y
    simpa only [coe_coe, comp_apply, (T.rangeKerProj_eq_self_iff hT y).mpr hy] using hcomp

@[simp] theorem ker_groupInverse (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    (T.groupInverse hT).ker = T.ker := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, coe_coe, coe_coe]
  constructor
  · intro hx
    have hproj : T.rangeKerProj hT x = 0 := by
      rw [← T.comp_groupInverse_eq_rangeKerProj hT, comp_apply, hx, map_zero]
    exact (T.rangeKerProj_apply_eq_zero_iff hT).mp hproj
  · intro hx
    have hproj : T.rangeKerProj hT x = 0 := (T.rangeKerProj_apply_eq_zero_iff hT).mpr hx
    calc
      T.groupInverse hT x = (T.groupInverse hT ∘L T ∘L T.groupInverse hT) x :=
        DFunLike.congr_fun (T.isGroupInverse_groupInverse hT).2.1.symm x
      _ = T.groupInverse hT (T.rangeKerProj hT x) := by
        rw [T.comp_groupInverse_eq_rangeKerProj hT, comp_apply]
      _ = 0 := by rw [hproj, map_zero]

/-- The bounded group inverse of a split operator has closed range. -/
theorem isClosed_range_groupInverse (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    IsClosed ((T.groupInverse hT).range : Set H) := by
  rw [range_groupInverse]
  exact hT.isClosed_range

/-- The bounded group inverse of a split operator is itself a split operator. -/
theorem isSplitOperator_groupInverse (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    (T.groupInverse hT).IsSplitOperator := by
  rw [isSplitOperator_iff, range_groupInverse, ker_groupInverse]
  exact hT

/-- Group inversion is an involution on split operators: `(T♯)♯ = T`. -/
@[simp] theorem groupInverse_groupInverse (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    (T.groupInverse hT).groupInverse (T.isSplitOperator_groupInverse hT) = T :=
  (((T.groupInverse hT).eq_groupInverse_iff_isGroupInverse
      (T.isSplitOperator_groupInverse hT) T).mpr
    (T.isGroupInverse_groupInverse hT).symm).symm

/-- Robert's theorem: a continuous linear operator on a complete Hilbert space is a split operator
if and only if it admits a bounded group inverse. -/
theorem isSplitOperator_iff_exists_isGroupInverse (T : H →L[𝕜] H) :
    T.IsSplitOperator ↔ ∃ X : H →L[𝕜] H, T.IsGroupInverse X :=
  ⟨fun hT ↦ ⟨T.groupInverse hT, T.isGroupInverse_groupInverse hT⟩,
    fun ⟨_, hX⟩ ↦ hX.isSplitOperator⟩

/-- Three-way equivalence (Robert's theorem) between splitness, range-kernel stability of `T ^ 2`,
and existence of a bounded group inverse. -/
theorem isSplitOperator_tfae (T : H →L[𝕜] H) :
    [T.IsSplitOperator,
      (T ^ 2).range = T.range ∧ (T ^ 2).ker = T.ker,
      ∃ X : H →L[𝕜] H, T.IsGroupInverse X].TFAE := by
  tfae_have 1 ↔ 2 := T.isSplitOperator_iff_range_sq_and_ker_sq
  tfae_have 1 ↔ 3 := T.isSplitOperator_iff_exists_isGroupInverse
  tfae_finish

/-! ### Idempotent Moore–Penrose formula, adjoints, and EP operators -/

/-- The range of a bounded idempotent on a complete Hilbert space admits an orthogonal
projection. -/
theorem hasOrthogonalProjection_range_of_isIdempotentElem {Q : H →L[𝕜] H}
    (hQ : IsIdempotentElem Q) : Q.range.HasOrthogonalProjection :=
  have : CompleteSpace Q.range := (isClosed_range_of_isIdempotentElem hQ).completeSpace_coe
  inferInstance

private lemma comp_starProjection_ker_orthogonal {Q : H →L[𝕜] H} :
    Q ∘L Q.kerᗮ.starProjection = Q := by
  have : CompleteSpace Q.ker := Q.isClosed_ker.completeSpace_coe
  ext x
  rw [comp_apply, Submodule.starProjection_orthogonal_val, map_sub]
  have hmem : Q.ker.starProjection x ∈ Q.ker := Q.ker.starProjection_apply_mem x
  rw [LinearMap.mem_ker, coe_coe] at hmem
  rw [hmem, sub_zero]

private lemma starProjection_ker_orthogonal_comp_of_isIdempotentElem {Q : H →L[𝕜] H}
    (hQ : IsIdempotentElem Q) :
    Q.kerᗮ.starProjection ∘L Q = Q.kerᗮ.starProjection := by
  have hrange_adj : Q.adjoint.range = Q.kerᗮ :=
    Q.range_adjoint_eq_orthogonal_ker_of_isClosed_range (isClosed_range_of_isIdempotentElem hQ)
  have hadj_idem : Q.adjoint ∘L Q.adjoint = Q.adjoint := by
    rw [← adjoint_comp]
    exact congrArg ContinuousLinearMap.adjoint hQ
  have hadj_comp : Q.adjoint ∘L Q.kerᗮ.starProjection = Q.kerᗮ.starProjection := by
    ext x
    have hx_mem : Q.kerᗮ.starProjection x ∈ Q.adjoint.range := by
      rw [hrange_adj]
      exact Q.kerᗮ.starProjection_apply_mem x
    rcases hx_mem with ⟨z, hz⟩
    rw [coe_coe] at hz
    rw [comp_apply, ← hz]
    exact DFunLike.congr_fun hadj_idem z
  have hPK_adj : Q.kerᗮ.starProjection.adjoint = Q.kerᗮ.starProjection :=
    (isSelfAdjoint_starProjection Q.kerᗮ).adjoint_eq
  calc
    Q.kerᗮ.starProjection ∘L Q = (Q.adjoint ∘L Q.kerᗮ.starProjection).adjoint := by
      rw [adjoint_comp, hPK_adj, adjoint_adjoint]
    _ = Q.kerᗮ.starProjection := by rw [hadj_comp, hPK_adj]

/-- Corach–Maestripieri factorization: the bounded Moore–Penrose pseudoinverse of any bounded
idempotent `Q : H →L[𝕜] H` is the product `P_{(ker Q)ᗮ} ∘L P_{ran Q}` of orthogonal projections. -/
theorem moorePenrose_of_isIdempotentElem {Q : H →L[𝕜] H} (hQ : IsIdempotentElem Q)
    [Q.range.HasOrthogonalProjection] :
    Q.moorePenrose (IsIdempotentElem.isTopCompl hQ).isClosed =
      Q.kerᗮ.starProjection ∘L Q.range.starProjection := by
  let B : H →L[𝕜] H := Q.kerᗮ.starProjection ∘L Q.range.starProjection
  have hQ_PR : Q ∘L Q.range.starProjection = Q.range.starProjection := by
    ext x
    rcases Q.range.starProjection_apply_mem x with ⟨z, hz⟩
    rw [coe_coe] at hz
    rw [comp_apply, ← hz]
    exact DFunLike.congr_fun hQ z
  have hPR_Q : Q.range.starProjection ∘L Q = Q := by
    ext x
    exact Q.range.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ x)
  have hQB : Q ∘L B = Q.range.starProjection := by
    dsimp [B]
    rw [← comp_assoc, comp_starProjection_ker_orthogonal, hQ_PR]
  have hBQ : B ∘L Q = Q.kerᗮ.starProjection := by
    dsimp [B]
    rw [comp_assoc, hPR_Q, starProjection_ker_orthogonal_comp_of_isIdempotentElem hQ]
  have hQBQ : Q ∘L B ∘L Q = Q := by rw [← comp_assoc, hQB, hPR_Q]
  have hBQB : B ∘L Q ∘L B = B := by
    rw [← comp_assoc, hBQ]
    dsimp [B]
    rw [← comp_assoc]
    have hPK2 : Q.kerᗮ.starProjection ∘L Q.kerᗮ.starProjection = Q.kerᗮ.starProjection := by
      ext x
      exact Q.kerᗮ.starProjection_eq_self_iff.mpr (Q.kerᗮ.starProjection_apply_mem x)
    rw [hPK2]
  have hmp : LinearMap.IsMoorePenroseInverse (Q : H →ₗ[𝕜] H) (B : H →ₗ[𝕜] H) :=
    { comp_comp_self := congrArg ContinuousLinearMap.toLinearMap hQBQ
      comp_comp_self' := congrArg ContinuousLinearMap.toLinearMap hBQB
      isSymmetric_comp := by
        rw [show (Q : H →ₗ[𝕜] H) ∘ₗ (B : H →ₗ[𝕜] H) = (Q.range.starProjection : H →ₗ[𝕜] H) from
          congrArg ContinuousLinearMap.toLinearMap hQB]
        exact Q.range.starProjection_isSymmetric
      isSymmetric_comp' := by
        rw [show (B : H →ₗ[𝕜] H) ∘ₗ (Q : H →ₗ[𝕜] H) = (Q.kerᗮ.starProjection : H →ₗ[𝕜] H) from
          congrArg ContinuousLinearMap.toLinearMap hBQ]
        exact Q.kerᗮ.starProjection_isSymmetric }
  exact ((Q.eq_moorePenrose_iff_isMoorePenroseInverse
    (IsIdempotentElem.isTopCompl hQ).isClosed B).mp hmp).symm

private lemma starProjection_range_comp_ker_orthogonal_eq_adjoint_moorePenrose
    {Q : H →L[𝕜] H} (hQ : IsIdempotentElem Q) [Q.range.HasOrthogonalProjection] :
    Q.range.starProjection ∘L Q.kerᗮ.starProjection =
      Q.adjoint.moorePenrose
        (Q.isClosed_range_adjoint_of_isClosed_range (isClosed_range_of_isIdempotentElem hQ)) := by
  rw [Q.moorePenrose_adjoint (isClosed_range_of_isIdempotentElem hQ),
    moorePenrose_of_isIdempotentElem hQ, adjoint_comp,
    (isSelfAdjoint_starProjection Q.range).adjoint_eq,
    (isSelfAdjoint_starProjection Q.kerᗮ).adjoint_eq]

/-- For any bounded idempotent `Q : H →L[𝕜] H`, the product `P_{ran Q} ∘L P_{(ker Q)ᗮ}` of
orthogonal projections has closed range. -/
theorem isClosed_range_starProjection_comp_starProjection_of_isIdempotentElem
    {Q : H →L[𝕜] H} (hQ : IsIdempotentElem Q) [Q.range.HasOrthogonalProjection] :
    IsClosed ((Q.range.starProjection ∘L Q.kerᗮ.starProjection).range : Set H) := by
  rw [starProjection_range_comp_ker_orthogonal_eq_adjoint_moorePenrose hQ]
  exact Q.adjoint.isClosed_range_moorePenrose
    (Q.isClosed_range_adjoint_of_isClosed_range (isClosed_range_of_isIdempotentElem hQ))

/-- For any bounded idempotent `Q : H →L[𝕜] H`, the Moore–Penrose pseudoinverse of the orthogonal
projection product `P_{ran Q} ∘L P_{(ker Q)ᗮ}` equals the adjoint `Q†`. -/
theorem moorePenrose_starProjection_range_comp_ker_orthogonal_of_isIdempotentElem
    {Q : H →L[𝕜] H} (hQ : IsIdempotentElem Q) [Q.range.HasOrthogonalProjection] :
    (Q.range.starProjection ∘L Q.kerᗮ.starProjection).moorePenrose
      (isClosed_range_starProjection_comp_starProjection_of_isIdempotentElem hQ) =
      Q.adjoint := by
  have hEq := starProjection_range_comp_ker_orthogonal_eq_adjoint_moorePenrose hQ
  have hmp := (Q.adjoint.isMoorePenroseInverse_moorePenrose
    (Q.isClosed_range_adjoint_of_isClosed_range (isClosed_range_of_isIdempotentElem hQ))).symm
  rw [← hEq] at hmp
  let S := Q.range.starProjection ∘L Q.kerᗮ.starProjection
  exact ((S.eq_moorePenrose_iff_isMoorePenroseInverse
    (isClosed_range_starProjection_comp_starProjection_of_isIdempotentElem hQ) Q.adjoint).mp
    hmp).symm

/-- Taking Hilbert-space adjoints preserves the bounded group-inverse relation. -/
theorem IsGroupInverse.adjoint {T X : H →L[𝕜] H} (h : T.IsGroupInverse X) :
    T.adjoint.IsGroupInverse X.adjoint := by
  rcases h with ⟨hTXT, hXTX, hTX⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← adjoint_comp, ← adjoint_comp, comp_assoc, hTXT]
  · rw [← adjoint_comp, ← adjoint_comp, comp_assoc, hXTX]
  · rw [← adjoint_comp, ← hTX, adjoint_comp]

/-- An operator on a complete Hilbert space is a split operator if and only if its adjoint is a
split operator. -/
theorem isSplitOperator_adjoint_iff (T : H →L[𝕜] H) :
    T.adjoint.IsSplitOperator ↔ T.IsSplitOperator := by
  rw [isSplitOperator_iff_exists_isGroupInverse, isSplitOperator_iff_exists_isGroupInverse]
  refine ⟨fun ⟨Y, hY⟩ ↦ ⟨Y.adjoint, ?_⟩, fun ⟨X, hX⟩ ↦ ⟨X.adjoint, hX.adjoint⟩⟩
  simpa only [adjoint_adjoint] using hY.adjoint

/-- Group inversion commutes with taking Hilbert-space adjoints: `(T†)♯ = (T♯)†`. -/
theorem groupInverse_adjoint (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    T.adjoint.groupInverse (T.isSplitOperator_adjoint_iff.mpr hT) =
      (T.groupInverse hT).adjoint :=
  ((T.adjoint.eq_groupInverse_iff_isGroupInverse
      (T.isSplitOperator_adjoint_iff.mpr hT) (T.groupInverse hT).adjoint).mpr
    (T.isGroupInverse_groupInverse hT).adjoint).symm

/-- The Hilbert-space adjoint of the oblique range-kernel projection `T.rangeKerProj hT` is the
oblique range-kernel projection of `T.adjoint`. -/
@[simp] theorem adjoint_rangeKerProj (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    (T.rangeKerProj hT).adjoint =
      T.adjoint.rangeKerProj (T.isSplitOperator_adjoint_iff.mpr hT) := by
  rw [← T.groupInverse_comp_eq_rangeKerProj hT, adjoint_comp, ← T.groupInverse_adjoint hT,
    T.adjoint.comp_groupInverse_eq_rangeKerProj (T.isSplitOperator_adjoint_iff.mpr hT)]

/-- Every closed-range EP operator (`T.range = T.adjoint.range`) on a complete Hilbert space is a
split operator. -/
theorem isSplitOperator_of_isClosed_range_of_range_eq_range_adjoint {T : H →L[𝕜] H}
    (hclosed : IsClosed (T.range : Set H)) (hrange : T.range = T.adjoint.range) :
    T.IsSplitOperator := by
  have : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  rw [isSplitOperator_iff, hrange, T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hclosed]
  exact T.ker.isCompl_orthogonal.symm

/-- Every closed-range self-adjoint operator on a complete Hilbert space is a split operator. -/
theorem IsSelfAdjoint.isSplitOperator_of_isClosed_range {T : H →L[𝕜] H}
    (hsa : IsSelfAdjoint T) (hclosed : IsClosed (T.range : Set H)) :
    T.IsSplitOperator :=
  isSplitOperator_of_isClosed_range_of_range_eq_range_adjoint hclosed
    (congrArg (fun S : H →L[𝕜] H ↦ S.range) hsa.adjoint_eq.symm)

/-- EP-operator characterization: for a split operator `T : H →L[𝕜] H`, its group inverse agrees
with its Moore–Penrose pseudoinverse if and only if `T.range = T.adjoint.range`. -/
theorem groupInverse_eq_moorePenrose_iff (T : H →L[𝕜] H) (hT : T.IsSplitOperator) :
    T.groupInverse hT = T.moorePenrose hT.isClosed_range ↔ T.range = T.adjoint.range := by
  constructor
  · intro hEq
    have hrange := congrArg (fun S : H →L[𝕜] H ↦ S.range) hEq
    rw [T.range_groupInverse hT, T.range_moorePenrose hT.isClosed_range,
      ← T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hT.isClosed_range] at hrange
    exact hrange
  · intro hrange
    have : CompleteSpace T.range := hT.isClosed_range.completeSpace_coe
    have hRK : T.range = T.kerᗮ :=
      hrange.trans (T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hT.isClosed_range)
    have hmp := T.isMoorePenroseInverse_moorePenrose hT.isClosed_range
    have hgi : T.IsGroupInverse (T.moorePenrose hT.isClosed_range) := by
      refine ⟨coe_injective hmp.comp_comp_self, coe_injective hmp.comp_comp_self', ?_⟩
      rw [T.comp_moorePenrose_eq_starProjection_range hT.isClosed_range,
        T.moorePenrose_comp_eq_starProjection_ker_orthogonal hT.isClosed_range]
      exact starProjection_congr hRK
    exact ((T.eq_groupInverse_iff_isGroupInverse hT
      (T.moorePenrose hT.isClosed_range)).mpr hgi).symm

end CompleteHilbert

/-! ### Sharpness witnesses on `EuclideanSpace 𝕜 (Fin 2)` -/

section Witnesses

private noncomputable def finTwoObliqueProj (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜) +
    EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜))

private lemma finTwoObliqueProj_apply {𝕜 : Type*} [RCLike 𝕜]
    (x : EuclideanSpace 𝕜 (Fin 2)) :
    finTwoObliqueProj 𝕜 x = (x 0 + x 1) • EuclideanSpace.single (0 : Fin 2) (1 : 𝕜) := rfl

private noncomputable def finTwoNilpotentShift (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜).smulRight
    (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜))

private lemma finTwoNilpotentShift_apply {𝕜 : Type*} [RCLike 𝕜]
    (x : EuclideanSpace 𝕜 (Fin 2)) :
    finTwoNilpotentShift 𝕜 x = (x 1) • EuclideanSpace.single (0 : Fin 2) (1 : 𝕜) := rfl

private noncomputable def finTwoFirstCoordProj (𝕜 : Type*) [RCLike 𝕜] :
    EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜).smulRight
    (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜))

/-- Concrete witness on `EuclideanSpace 𝕜 (Fin 2)`: the oblique idempotent
`(x₀, x₁) ↦ (x₀ + x₁, 0)` is a split operator with nontrivial kernel and range whose group inverse
strictly differs from its Moore–Penrose pseudoinverse (`T.range ≠ T.adjoint.range`). -/
theorem exists_oblique_splitOperator_groupInverse_ne_moorePenrose_finTwo
    (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (T : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2))
      (hT : T.IsSplitOperator),
      IsIdempotentElem T ∧ T.ker ≠ ⊥ ∧ T.range ≠ ⊥ ∧
        T.range ≠ T.adjoint.range ∧
        T.groupInverse hT ≠ T.moorePenrose hT.isClosed_range := by
  let T := finTwoObliqueProj 𝕜
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : 𝕜)
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have hidem : IsIdempotentElem T := by
    ext x i
    change T (T x) i = T x i
    rw [finTwoObliqueProj_apply, finTwoObliqueProj_apply]
    simp
  have hT : T.IsSplitOperator := (IsIdempotentElem.isTopCompl hidem).isCompl
  have hv_ker : e₀ - e₁ ∈ T.ker := by
    rw [LinearMap.mem_ker, coe_coe]
    change T (e₀ - e₁) = 0
    rw [finTwoObliqueProj_apply]
    simp [he₀_0, he₀_1, he₁_0, he₁_1]
  have hker_ne : T.ker ≠ ⊥ := fun hbot ↦ by
    have hmem := hv_ker
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 : (e₀ - e₁) 0 = 0 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 0) hmem
    simp [he₀_0, he₁_0] at h0
  have he₀_range : e₀ ∈ T.range := by
    refine ⟨e₀, ?_⟩
    change T e₀ = e₀
    rw [finTwoObliqueProj_apply, he₀_0, he₀_1, add_zero, one_smul]
  have hrange_ne : T.range ≠ ⊥ := fun hbot ↦ by
    have hmem := he₀_range
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 : e₀ 0 = 0 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 0) hmem
    rw [he₀_0] at h0
    exact one_ne_zero h0
  have hrange_ne_adj : T.range ≠ T.adjoint.range := fun heq ↦ by
    have he₀_orth : e₀ ∈ T.kerᗮ := by
      rw [← T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hT.isClosed_range, ← heq]
      exact he₀_range
    have hinner : ⟪e₀, e₀ - e₁⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal' _ _).mp he₀_orth _ hv_ker
    rw [inner_sub_right] at hinner
    have h00 : ⟪e₀, e₀⟫_𝕜 = 1 := by
      dsimp [e₀]
      rw [EuclideanSpace.inner_single_left]
      simp
    have h01 : ⟪e₀, e₁⟫_𝕜 = 0 := by
      dsimp [e₀]
      rw [EuclideanSpace.inner_single_left, he₁_0, mul_zero]
    rw [h00, h01, sub_zero] at hinner
    exact one_ne_zero hinner
  have hgi_ne_mp : T.groupInverse hT ≠ T.moorePenrose hT.isClosed_range :=
    mt (T.groupInverse_eq_moorePenrose_iff hT).mp hrange_ne_adj
  exact ⟨T, hT, hidem, hker_ne, hrange_ne, hrange_ne_adj, hgi_ne_mp⟩

/-- Concrete witness on `EuclideanSpace 𝕜 (Fin 2)`: the nilpotent shift `(x₀, x₁) ↦ (x₁, 0)` is
nonzero and has closed range, yet satisfies `N ^ 2 = 0` and fails to be a split operator. -/
theorem exists_nilpotent_not_isSplitOperator_finTwo (𝕜 : Type*) [RCLike 𝕜] :
    ∃ N : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      N ≠ 0 ∧ N ^ 2 = 0 ∧
        IsClosed (N.range : Set (EuclideanSpace 𝕜 (Fin 2))) ∧
        ¬ N.IsSplitOperator := by
  let N := finTwoNilpotentShift 𝕜
  let P := finTwoFirstCoordProj 𝕜
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : 𝕜)
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have hNe₁ : N e₁ = e₀ := by
    change finTwoNilpotentShift 𝕜 e₁ = e₀
    rw [finTwoNilpotentShift_apply, he₁_1, one_smul]
  have hN_ne : N ≠ 0 := fun h0 ↦ by
    have h : (N e₁) 0 = 0 := by simp [h0]
    rw [hNe₁, he₀_0] at h
    exact one_ne_zero h
  have hN_sq : N ^ 2 = 0 := by
    have hsq : N ^ 2 = N ∘L N := sq N
    ext x i
    rw [hsq, comp_apply]
    change N (N x) i = 0
    rw [finTwoNilpotentShift_apply, finTwoNilpotentShift_apply]
    simp
  have hP_idem : IsIdempotentElem P := by
    ext x i
    change P (P x) i = P x i
    dsimp [P, finTwoFirstCoordProj]
    simp
  have hrange_eq : N.range = P.range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨(x 1) • e₀, ?_⟩
      change P ((x 1) • e₀) = N x
      dsimp [P, finTwoFirstCoordProj]
      simp [N, finTwoNilpotentShift_apply, e₀]
    · rintro _ ⟨x, rfl⟩
      refine ⟨(x 0) • e₁, ?_⟩
      change N ((x 0) • e₁) = P x
      dsimp [P, finTwoFirstCoordProj]
      simp [N, finTwoNilpotentShift_apply, e₁]
  have hclosed : IsClosed (N.range : Set (EuclideanSpace 𝕜 (Fin 2))) := by
    rw [hrange_eq]
    exact isClosed_range_of_isIdempotentElem hP_idem
  have hnot_split : ¬ N.IsSplitOperator := by
    rw [N.isSplitOperator_iff_range_sq_and_ker_sq, hN_sq]
    rintro ⟨_, hker⟩
    have he₁_top : e₁ ∈ (0 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)).ker := by
      simp
    rw [hker, LinearMap.mem_ker, coe_coe, hNe₁] at he₁_top
    have h0 : e₀ 0 = 0 := congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 0) he₁_top
    exact one_ne_zero (he₀_0.symm.trans h0)
  exact ⟨N, hN_ne, hN_sq, hclosed, hnot_split⟩

end Witnesses

end ContinuousLinearMap
