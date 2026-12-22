module

public import PaperLib.Geometry.MetricLieGroup.LeftTrivialization

import PaperLib.Geometry.Lie.HermitianLieAlgebra.SkewNormalForm
import PaperLib.Geometry.Lie.SymplecticLieAlgebra

/-!
# Flat Metric Lie Algebras, Milnor Splitting, and Barberis--Dotti--Fino Normal Form

Algebraic Riemannian geometry of flat left-invariant metrics on finite-dimensional real Lie groups,
established via the metric Lie algebra curvature tensor `LieAlgebra.metricCurvature`:

1. **Flat metric Lie algebra predicate** (`PaperLib.LieAlgebra.IsFlatMetricLieAlgebra`): vanishing
   of `LieAlgebra.metricCurvature`, with `_def`, `@[grind =] _iff`, and automatic flatness of
   abelian metric Lie algebras.
2. **Milnor's theorem**: a finite-dimensional real metric Lie algebra is flat if and only if it
   splits orthogonally as $\mathfrak{h} \oplus \mathfrak{u}$ with $\mathfrak{h}$ an abelian
   subalgebra acting by skew-adjoint operators on $L$ and $\mathfrak{u}$ an abelian ideal.
3. **Barberis--Dotti--Fino normal form**: refinement of Milnor's splitting to the orthogonal
   decomposition $\mathfrak{h} \oplus \mathfrak{z}(L) \oplus [L, L]$ together with simultaneous
   $2 \times 2$ block action of $\mathfrak{h}$ on $[L, L]$ and injective weight map
   $f : \mathfrak{h} \to \mathbb{R}^p$ with nonzero components.
4. **Nontrivial witnesses**: flat non-abelian `Milnor3 0 1 1` and curved `Milnor3 2 2 2`.

## Main declarations

* `PaperLib.LieAlgebra.IsFlatMetricLieAlgebra`, `PaperLib.LieAlgebra.isFlatMetricLieAlgebra_def`,
  `PaperLib.LieAlgebra.isFlatMetricLieAlgebra_iff`,
  `PaperLib.LieAlgebra.isFlatMetricLieAlgebra_of_isLieAbelian`.
* `PaperLib.LieAlgebra.IsFlatMetricLieAlgebra.isUnimodular`,
  `PaperLib.LieAlgebra.IsFlatMetricLieAlgebra.isSolvable`,
  `PaperLib.LieAlgebra.IsFlatMetricLieAlgebra.isLieAbelian_derivedSeries_one`,
  `PaperLib.LieAlgebra.IsFlatMetricLieAlgebra.isLieAbelian_orthogonal_derivedSeries_one`,
  `PaperLib.LieAlgebra.IsFlatMetricLieAlgebra.skewAdjoint_ad_of_mem_orthogonal_derivedSeries_one`,
  `PaperLib.LieAlgebra.IsFlatMetricLieAlgebra.metricLeviCivita_eq_bracket_orthogonalProjection`,
  `PaperLib.LieAlgebra.IsFlatMetricLieAlgebra.center_le_orthogonal_derivedSeries_one`,
  `PaperLib.LieAlgebra.isFlatMetricLieAlgebra_iff_milnor`.
* `PaperLib.LieAlgebra.isFlatMetricLieAlgebra_iff_bdf`.
* `PaperLib.LieAlgebra.Milnor3.isFlatMetricLieAlgebra_zero_one_one`,
  `PaperLib.LieAlgebra.Milnor3.not_isLieAbelian_zero_one_one`,
  `PaperLib.LieAlgebra.Milnor3.not_isFlatMetricLieAlgebra_two_two_two`.

## References

* Dongmei Zhang, Fangyang Zheng, *Flat Hermitian Lie algebras are Kähler*, arXiv:2504.08512
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

noncomputable section

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra

/-! ### 1. Flat Metric Lie Algebra Predicate -/

/-- A finite-dimensional real metric Lie algebra is *flat* if its algebraic Riemann curvature
operator `metricCurvature X Y Z` vanishes identically for all `X, Y, Z : L`. -/
def IsFlatMetricLieAlgebra (L : Type*) [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] : Prop :=
  ∀ X Y Z : L, metricCurvature X Y Z = 0

section FlatMetricPredicate

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- Definitional unfolding of `PaperLib.LieAlgebra.IsFlatMetricLieAlgebra`. -/
theorem isFlatMetricLieAlgebra_def :
    IsFlatMetricLieAlgebra L = ∀ X Y Z : L, metricCurvature X Y Z = 0 := by
  rfl

/-- Characterization of `PaperLib.LieAlgebra.IsFlatMetricLieAlgebra` by vanishing curvature. -/
@[grind =]
theorem isFlatMetricLieAlgebra_iff :
    IsFlatMetricLieAlgebra L ↔ ∀ X Y Z : L, metricCurvature X Y Z = 0 := by
  rfl

/-- Every abelian finite-dimensional real metric Lie algebra is flat. -/
theorem isFlatMetricLieAlgebra_of_isLieAbelian [IsLieAbelian L] :
    IsFlatMetricLieAlgebra L := by
  intro X Y Z
  have had : LinearMap.BilinForm.lieInvariant L (innerₗ L) := fun A B C ↦ by
    simp only [innerₗ_apply_apply, LieModule.IsTrivial.trivial, inner_zero_left,
      inner_zero_right, neg_zero]
  rw [metricCurvature_eq_neg_quarter_lie_of_lieInvariant had, LieModule.IsTrivial.trivial,
    smul_zero]

end FlatMetricPredicate

/-! ### 2. Milnor's Theorem on Flat Metric Lie Algebras -/

private def metricLeviCivitaLinearMap (L : Type*) [PaperLib.NormedLieRing L]
    [InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L] : L →ₗ[ℝ] L →ₗ[ℝ] L where
  toFun X :=
    { toFun := fun Y ↦ metricLeviCivita X Y
      map_add' := fun Y₁ Y₂ ↦ metricLeviCivita_add_right X Y₁ Y₂
      map_smul' := fun c Y ↦ metricLeviCivita_smul_right c X Y }
  map_add' X₁ X₂ := by ext Y; exact metricLeviCivita_add_left X₁ X₂ Y
  map_smul' c X := by ext Y; exact metricLeviCivita_smul_left c X Y

section MilnorTheorem

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

private lemma isLeftSymmetric_metricLeviCivita (hflat : IsFlatMetricLieAlgebra L) :
    LinearMap.IsLeftSymmetric (metricLeviCivitaLinearMap L) := by
  rw [LinearMap.isLeftSymmetric_iff_algCurvature_eq_zero]
  intro X Y
  ext Z
  change metricLeviCivita X (metricLeviCivita Y Z) - metricLeviCivita Y (metricLeviCivita X Z) -
      metricLeviCivita (metricLeviCivita X Y - metricLeviCivita Y X) Z = 0
  rw [metricLeviCivita_sub_swap, ← metricCurvature_def]
  exact hflat X Y Z

private lemma commBracket_metricLeviCivita :
    LinearMap.commBracket (metricLeviCivitaLinearMap L) = LieAlgebra.lieBracket ℝ L := by
  ext X Y
  exact metricLeviCivita_sub_swap X Y

omit [FiniteDimensional ℝ L] in
private lemma mem_orthogonal_derivedSeries_one_inner {X a b : L}
    (hX : X ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ) :
    ⟪X, ⁅a, b⁆⟫ = 0 := by
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp hX ⁅a, b⁆ (by
    change ⁅a, b⁆ ∈ (derivedSeries ℝ L 1).toSubmodule
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨a, b, rfl⟩)

private lemma metricLeviCivita_self_eq_zero_of_mem_orthogonal_derivedSeries_one {X : L}
    (hX : X ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ) :
    metricLeviCivita X X = 0 := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  rw [inner_metricLeviCivita, lie_self, inner_zero_left, ← lie_skew X Z, inner_neg_left]
  have h2 : ⟪X, ⁅Z, X⁆⟫ = 0 := mem_orthogonal_derivedSeries_one_inner hX
  rw [real_inner_comm ⁅Z, X⁆ X] at h2
  rw [h2]
  norm_num

private lemma symmPart_ad_metricRicci_eq {X : L}
    (hX : X ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ) :
    let S : Module.End ℝ L := (2 : ℝ)⁻¹ • (LieAlgebra.ad ℝ L X + adAdjoint X)
    metricRicci X X = -∑ i, ‖S (stdOrthonormalBasis ℝ L i)‖ ^ 2 := by
  intro S
  let b := stdOrthonormalBasis ℝ L
  let K : Module.End ℝ L := (2 : ℝ)⁻¹ • (LieAlgebra.ad ℝ L X - adAdjoint X)
  have hK_eq : ∀ Y : L, K Y = metricLeviCivita X Y := fun Y ↦ by
    refine ext_inner_right ℝ fun Z ↦ ?_
    rw [inner_metricLeviCivita]
    simp only [K, LinearMap.smul_apply, LinearMap.sub_apply, LieAlgebra.ad_apply,
      real_inner_smul_left, inner_sub_left, inner_adAdjoint_left]
    have hYZ : ⟪⁅Y, Z⁆, X⟫ = 0 := by
      rw [real_inner_comm]; exact mem_orthogonal_derivedSeries_one_inner hX
    rw [hYZ, ← lie_skew Z X, inner_neg_left, real_inner_comm Z ⁅X, Y⁆, real_inner_comm ⁅X, Z⁆ Y]
    ring
  have hS_eq : ∀ Y : L, (-S) Y = metricLeviCivita Y X := fun Y ↦ by
    have htor := metricLeviCivita_sub_swap X Y
    have hY : metricLeviCivita Y X = metricLeviCivita X Y - ⁅X, Y⁆ := by rw [← htor]; abel
    rw [hY, ← hK_eq Y]
    simp only [K, S, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LieAlgebra.ad_apply]
    module
  have hS_symm : S.IsSymmetric := fun u v ↦ by
    simp only [S, LinearMap.smul_apply, LinearMap.add_apply, LieAlgebra.ad_apply,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_adAdjoint_left, inner_adAdjoint_right]
    ring
  have had_eq : LieAlgebra.ad ℝ L X = S + K := by
    ext Y
    simp only [S, K, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply]
    module
  have hXX : metricLeviCivita X X = 0 :=
    metricLeviCivita_self_eq_zero_of_mem_orthogonal_derivedSeries_one hX
  have hcurv_op : ∀ Y : L, metricCurvature Y X X = (K ∘ₗ S - S ∘ₗ K - S ∘ₗ S) Y := fun Y ↦ by
    rw [metricCurvature_def, hXX, metricLeviCivita_zero_right, zero_sub]
    have h1 : metricLeviCivita X (metricLeviCivita Y X) = K ((-S) Y) := by rw [hS_eq Y, hK_eq]
    have h2 : metricLeviCivita ⁅Y, X⁆ X = (-S) (-(LieAlgebra.ad ℝ L X Y)) := by
      have hbr : ⁅Y, X⁆ = -(LieAlgebra.ad ℝ L X Y) := by rw [LieAlgebra.ad_apply, ← lie_skew]
      rw [hbr, hS_eq]
    rw [h1, h2]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_neg, LinearMap.neg_apply, had_eq,
      LinearMap.add_apply, map_add]
    abel
  have hric_tr : metricRicci X X = LinearMap.trace ℝ L (K ∘ₗ S - S ∘ₗ K - S ∘ₗ S) := by
    rw [metricRicci_def]
    congr 1
    exact LinearMap.ext fun Y ↦ hcurv_op Y
  rw [hric_tr, map_sub, map_sub, LinearMap.trace_comp_comm' K S, sub_self, zero_sub,
    LinearMap.trace_eq_sum_inner (S ∘ₗ S) b]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs1 : ⟪b i, (S ∘ₗ S) (b i)⟫ = ⟪S (b i), S (b i)⟫ := by
    rw [LinearMap.comp_apply, ← hS_symm (S (b i)) (b i), real_inner_comm]
  rw [hs1, real_inner_self_eq_norm_sq]

/-- In a flat finite-dimensional real metric Lie algebra, every element orthogonal to `[L, L]`
has skew-adjoint adjoint operator `ad X`. -/
theorem IsFlatMetricLieAlgebra.skewAdjoint_ad_of_mem_orthogonal_derivedSeries_one
    (hflat : IsFlatMetricLieAlgebra L) {X : L}
    (hX : X ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ) :
    ∀ Y Z : L, ⟪⁅X, Y⁆, Z⟫ + ⟪Y, ⁅X, Z⁆⟫ = 0 := by
  let b := stdOrthonormalBasis ℝ L
  let S : Module.End ℝ L := (2 : ℝ)⁻¹ • (LieAlgebra.ad ℝ L X + adAdjoint X)
  have hric : metricRicci X X = 0 := by
    rw [metricRicci_eq_sum_inner b]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hflat, inner_zero_right]
  have hsq := symmPart_ad_metricRicci_eq hX
  change metricRicci X X = -∑ i, ‖S (b i)‖ ^ 2 at hsq
  rw [hric, eq_comm, neg_eq_zero] at hsq
  have hS0 : S = 0 := by
    refine b.toBasis.ext fun i ↦ ?_
    have hi : ‖S (b i)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i)
    simpa using hi
  intro Y Z
  have hSY := LinearMap.congr_fun hS0 Y
  simp only [S, LinearMap.smul_apply, LinearMap.add_apply, LieAlgebra.ad_apply,
    LinearMap.zero_apply, smul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at hSY
  have hin := congrArg (fun v : L ↦ ⟪v, Z⟫) hSY
  simp only [inner_add_left, inner_adAdjoint_left, inner_zero_left] at hin
  exact hin

/-- Every flat finite-dimensional real metric Lie algebra is unimodular. -/
theorem IsFlatMetricLieAlgebra.isUnimodular (hflat : IsFlatMetricLieAlgebra L) :
    IsUnimodular ℝ L := by
  let U : L := (InnerProductSpace.toDual ℝ L).symm
    (LinearMap.toContinuousLinearMap (LieAlgebra.traceAd ℝ L))
  have hU_inner : ∀ Z : L, ⟪U, Z⟫ = LieAlgebra.traceAd ℝ L Z := fun Z ↦ by
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hU_orth : U ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ := fun W hW ↦ by
    rw [real_inner_comm, hU_inner]
    exact traceAd_eq_zero_of_mem_derivedSeries_one hW
  have hU_skew := hflat.skewAdjoint_ad_of_mem_orthogonal_derivedSeries_one hU_orth
  have htrU : LieAlgebra.traceAd ℝ L U = 0 := by
    let b := stdOrthonormalBasis ℝ L
    rw [traceAd_apply, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hs := hU_skew (b i) (b i)
    rw [real_inner_comm (b i) ⁅U, b i⁆] at hs
    change ⟪b i, ⁅U, b i⁆⟫ = 0
    linarith
  have hU0 : U = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, hU_inner U, htrU]
  rw [isUnimodular_iff]; intro Z
  rw [← traceAd_apply, ← hU_inner Z, hU0, inner_zero_left]

private lemma metricLeviCivita_eq_bracket_of_mem_orthogonal_derivedSeries_one
    (hflat : IsFlatMetricLieAlgebra L) {x : L}
    (hx : x ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ) (Y : L) :
    metricLeviCivita x Y = ⁅x, Y⁆ := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  have h1 : ⟪⁅Y, Z⁆, x⟫ = 0 := by
    rw [real_inner_comm]; exact mem_orthogonal_derivedSeries_one_inner hx
  have h3 : ⟪⁅Z, x⁆, Y⟫ = ⟪⁅x, Y⁆, Z⟫ := by
    have hsk := hflat.skewAdjoint_ad_of_mem_orthogonal_derivedSeries_one hx Y Z
    rw [← lie_skew Z x, inner_neg_left, real_inner_comm Y ⁅x, Z⁆]
    linarith
  rw [inner_metricLeviCivita, h1, h3]; ring

private lemma metricLeviCivita_derivedSeries_one_orthogonal_eq_zero
    (hflat : IsFlatMetricLieAlgebra L) {y : L}
    {x : L} (hx : x ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ) :
    metricLeviCivita y x = 0 := by
  have htor := metricLeviCivita_sub_swap x y
  have heq : metricLeviCivita y x = metricLeviCivita x y - ⁅x, y⁆ := by rw [← htor]; abel
  rw [heq, metricLeviCivita_eq_bracket_of_mem_orthogonal_derivedSeries_one hflat hx y, sub_self]

private lemma metricLeviCivita_mem_derivedSeries_one
    (hflat : IsFlatMetricLieAlgebra L) (y z : L) :
    metricLeviCivita y z ∈ derivedSeries ℝ L 1 := by
  change metricLeviCivita y z ∈ (derivedSeries ℝ L 1).toSubmodule
  rw [← (derivedSeries ℝ L 1).toSubmodule.orthogonal_orthogonal]
  intro x hx
  have had := inner_metricLeviCivita_add y z x
  rw [metricLeviCivita_derivedSeries_one_orthogonal_eq_zero hflat hx,
    inner_zero_right, add_zero] at had
  rw [real_inner_comm, had]

private instance instNormedLieRingLieIdeal (I : LieIdeal ℝ L) :
    PaperLib.NormedLieRing I where
  toNormedAddCommGroup := inferInstance
  bracket x y := ⁅x, y⁆
  add_lie := add_lie
  lie_add := lie_add
  lie_self := lie_self
  leibniz_lie := leibniz_lie
  exists_norm_lie_le :=
    let ⟨C, hCpos, hC⟩ := PaperLib.NormedLieRing.exists_norm_lie_le (𝔤 := L)
    ⟨C, hCpos, fun x y ↦ hC x.val y.val⟩

private instance instInnerProductLieAlgebraLieIdeal (I : LieIdeal ℝ L) :
    InnerProductLieAlgebra ℝ I where
  toNormedSpace := inferInstance
  toInner := (Submodule.innerProductSpace I.toSubmodule).toInner
  norm_sq_eq_re_inner := (Submodule.innerProductSpace I.toSubmodule).norm_sq_eq_re_inner
  conj_inner_symm := (Submodule.innerProductSpace I.toSubmodule).conj_inner_symm
  add_left := (Submodule.innerProductSpace I.toSubmodule).add_left
  smul_left := (Submodule.innerProductSpace I.toSubmodule).smul_left
  lie_smul := lie_smul

private lemma isFlatMetricLieAlgebra_derivedSeries_one
    (hflat : IsFlatMetricLieAlgebra L) :
    IsFlatMetricLieAlgebra (derivedSeries ℝ L 1) := by
  let u := derivedSeries ℝ L 1
  have : FiniteDimensional ℝ u := FiniteDimensional.finiteDimensional_submodule _
  have hnabla_eq : ∀ x y : u,
      (@metricLeviCivita u (instNormedLieRingLieIdeal u)
        (instInnerProductLieAlgebraLieIdeal u) _ x y : L) =
        metricLeviCivita (x : L) (y : L) := by
    intro x y
    let val : L := metricLeviCivita (x : L) (y : L)
    have hval_mem : val ∈ u := metricLeviCivita_mem_derivedSeries_one hflat x.val y.val
    have hres : @metricLeviCivita u (instNormedLieRingLieIdeal u)
        (instInnerProductLieAlgebraLieIdeal u) _ x y = ⟨val, hval_mem⟩ := by
      refine (@eq_metricLeviCivita_of_torsionFree_of_metricCompatible u
        (instNormedLieRingLieIdeal u) (instInnerProductLieAlgebraLieIdeal u) _
        (fun a b ↦ ⟨metricLeviCivita (a : L) (b : L),
          metricLeviCivita_mem_derivedSeries_one hflat a.val b.val⟩)
        (fun a b ↦ Subtype.ext (metricLeviCivita_sub_swap (a : L) (b : L)))
        (fun a b c ↦ by
          change ⟪metricLeviCivita (a : L) (b : L), (c : L)⟫ +
            ⟪(b : L), metricLeviCivita (a : L) (c : L)⟫ = 0
          exact inner_metricLeviCivita_add (a : L) (b : L) (c : L)) x y).symm
    exact congrArg (fun q : u ↦ (q : L)) hres
  intro x y z
  apply Subtype.ext
  have h1 : (@metricLeviCivita u (instNormedLieRingLieIdeal u)
      (instInnerProductLieAlgebraLieIdeal u) _ x
      (@metricLeviCivita u (instNormedLieRingLieIdeal u)
        (instInnerProductLieAlgebraLieIdeal u) _ y z) : L) =
      metricLeviCivita (x : L) (metricLeviCivita (y : L) (z : L)) := by
    rw [hnabla_eq x _, hnabla_eq y z]
  have h2 : (@metricLeviCivita u (instNormedLieRingLieIdeal u)
      (instInnerProductLieAlgebraLieIdeal u) _ y
      (@metricLeviCivita u (instNormedLieRingLieIdeal u)
        (instInnerProductLieAlgebraLieIdeal u) _ x z) : L) =
      metricLeviCivita (y : L) (metricLeviCivita (x : L) (z : L)) := by
    rw [hnabla_eq y _, hnabla_eq x z]
  have h3 : (@metricLeviCivita u (instNormedLieRingLieIdeal u)
      (instInnerProductLieAlgebraLieIdeal u) _ ⁅x, y⁆ z : L) =
      metricLeviCivita ⁅(x : L), (y : L)⁆ (z : L) := by
    rw [hnabla_eq ⁅x, y⁆ z]; rfl
  change ((@metricCurvature u (instNormedLieRingLieIdeal u)
      (instInnerProductLieAlgebraLieIdeal u) _ x y z : u) : L) = 0
  rw [metricCurvature_def]
  have ha : ∀ a b : u, ((a - b : u) : L) = (a : L) - (b : L) := fun _ _ ↦ rfl
  rw [ha, ha, h1, h2, h3, ← metricCurvature_def]
  exact hflat (x : L) (y : L) (z : L)

private lemma isSolvable_of_isFlatMetricLieAlgebra_aux :
    ∀ n : ℕ, ∀ {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
      [FiniteDimensional ℝ L], Module.finrank ℝ L ≤ n →
      IsFlatMetricLieAlgebra L → LieAlgebra.IsSolvable L := by
  intro n
  induction n with
  | zero =>
    intro L _ _ _ hle _
    have h0 : Module.finrank ℝ L = 0 := by omega
    have : Subsingleton L := Module.finrank_zero_iff.mp h0
    have : IsLieAbelian L := inferInstance
    infer_instance
  | succ n ih =>
    intro L _ _ _ hle hflat
    by_cases h0 : Module.finrank ℝ L = 0
    · exact ih (by omega) hflat
    have hpos : 0 < Module.finrank ℝ L := Nat.pos_of_ne_zero h0
    have : Nontrivial L := Module.finrank_pos_iff.mp hpos
    have hls := isLeftSymmetric_metricLeviCivita hflat
    have hne_top : ⁅(⊤ : LieIdeal ℝ L), (⊤ : LieIdeal ℝ L)⁆ ≠ ⊤ :=
      hls.derivedIdeal_ne_top_of_isLeftSymmetric commBracket_metricLeviCivita
    have hder_ne_top : derivedSeries ℝ L 1 ≠ ⊤ := by
      simpa [LieAlgebra.derivedSeries_def] using hne_top
    have hlt_top : (derivedSeries ℝ L 1).toSubmodule < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦
        hder_ne_top ((LieSubmodule.toSubmodule_inj _ _).mp htop)
    have hfin_lt : Module.finrank ℝ (derivedSeries ℝ L 1) < Module.finrank ℝ L := by
      have h1 : Module.finrank ℝ (derivedSeries ℝ L 1).toSubmodule <
          Module.finrank ℝ (⊤ : Submodule ℝ L) := Submodule.finrank_lt_finrank_of_lt hlt_top
      rw [finrank_top] at h1
      exact h1
    have : FiniteDimensional ℝ (derivedSeries ℝ L 1) :=
      FiniteDimensional.finiteDimensional_submodule _
    have hsolv_u : LieAlgebra.IsSolvable (derivedSeries ℝ L 1) :=
      ih (by omega) (isFlatMetricLieAlgebra_derivedSeries_one hflat)
    have hquot_ab : IsLieAbelian (L ⧸ derivedSeries ℝ L 1) := by
      refine ⟨fun q₁ q₂ ↦ ?_⟩
      obtain ⟨x, rfl⟩ := (derivedSeries ℝ L 1).surjective_mkQ q₁
      obtain ⟨y, rfl⟩ := (derivedSeries ℝ L 1).surjective_mkQ q₂
      rw [← LieHom.map_lie, ← LieHom.mem_ker, LieIdeal.mkQ_ker,
        ← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
        LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.subset_span ⟨x, y, rfl⟩
    have : LieAlgebra.IsSolvable (L ⧸ derivedSeries ℝ L 1) := inferInstance
    exact LieAlgebra.isSolvable_of_isSolvable_ideal_quotient (derivedSeries ℝ L 1) hsolv_u
      inferInstance

/-- Every flat finite-dimensional real metric Lie algebra is solvable. -/
theorem IsFlatMetricLieAlgebra.isSolvable (hflat : IsFlatMetricLieAlgebra L) :
    LieAlgebra.IsSolvable L :=
  isSolvable_of_isFlatMetricLieAlgebra_aux (Module.finrank ℝ L) le_rfl hflat

attribute [local instance 100] LieRing.ofAssociativeRing in
private def leviCivitaLeftMulHom (hflat : IsFlatMetricLieAlgebra L) :
    L →ₗ⁅ℝ⁆ Module.End ℝ L where
  toLinearMap :=
    { toFun := fun X ↦ LinearMap.leftMul (metricLeviCivitaLinearMap L) X
      map_add' := fun X₁ X₂ ↦ by ext Y; simp [metricLeviCivitaLinearMap]
      map_smul' := fun c X ↦ by ext Y; simp [metricLeviCivitaLinearMap] }
  map_lie' {X Y} := by
    have hls := isLeftSymmetric_metricLeviCivita hflat
    have h := hls.leftMul_commBracket X Y
    rwa [commBracket_metricLeviCivita, LieAlgebra.lieBracket_apply] at h

attribute [local instance 100] LieRing.ofAssociativeRing in
private lemma metricLeviCivita_eq_zero_of_mem_derivedSeries_one
    (hflat : IsFlatMetricLieAlgebra L) {y : L} (hy : y ∈ derivedSeries ℝ L 1) (z : L) :
    metricLeviCivita y z = 0 := by
  have : LieAlgebra.IsSolvable L := hflat.isSolvable
  let f := leviCivitaLeftMulHom hflat
  have hf_solv : LieAlgebra.IsSolvable f.range := inferInstance
  have hf_skew : ∀ A ∈ f.range, ∀ u v : L, ⟪A u, v⟫ + ⟪u, A v⟫ = 0 := by
    rintro A ⟨X, rfl⟩ u v
    exact inner_metricLeviCivita_add X u v
  have hf_ab : IsLieAbelian f.range :=
    isLieAbelian_of_isSolvable_of_skewAdjoint f.range hf_solv hf_skew
  have hyspan : y ∈ Submodule.span ℝ {⁅a, b⁆ | (a : L) (b : L)} := by
    have hy' : y ∈ (derivedSeries ℝ L 1).toSubmodule := hy
    rwa [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq] at hy'
  have hmem : ∀ y₀ ∈ Submodule.span ℝ {⁅a, b⁆ | (a : L) (b : L)}, metricLeviCivita y₀ z = 0 := by
    intro y₀ hy₀
    induction hy₀ using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, b, rfl⟩ := hu
      have hbr : f ⁅a, b⁆ = ⁅f a, f b⁆ := LieHom.map_lie f a b
      have h0 : ⁅f.rangeRestrict a, f.rangeRestrict b⁆ = 0 := LieModule.IsTrivial.trivial _ _
      have h0' : ⁅f a, f b⁆ = 0 := congrArg Subtype.val h0
      rw [h0'] at hbr
      exact LinearMap.congr_fun hbr z
    | zero => exact metricLeviCivita_zero_left z
    | add u v _ _ hu hv => rw [metricLeviCivita_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [metricLeviCivita_smul_left, hu, smul_zero]
  exact hmem y hyspan

/-- In a flat finite-dimensional real metric Lie algebra, the derived ideal `[L, L]` is
abelian. -/
theorem IsFlatMetricLieAlgebra.isLieAbelian_derivedSeries_one (hflat : IsFlatMetricLieAlgebra L) :
    IsLieAbelian (derivedSeries ℝ L 1) := by
  refine ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ Subtype.ext ?_⟩
  change ⁅y₁, y₂⁆ = 0
  rw [← metricLeviCivita_sub_swap y₁ y₂,
    metricLeviCivita_eq_zero_of_mem_derivedSeries_one hflat hy₁ y₂,
    metricLeviCivita_eq_zero_of_mem_derivedSeries_one hflat hy₂ y₁, sub_zero]

/-- In a flat finite-dimensional real metric Lie algebra, the orthogonal complement `[L, L]ᗮ` is
closed under the Lie bracket and forms an abelian Lie subalgebra. -/
theorem IsFlatMetricLieAlgebra.isLieAbelian_orthogonal_derivedSeries_one
    (hflat : IsFlatMetricLieAlgebra L) :
    ∃ h : LieSubalgebra ℝ L,
      h.toSubmodule = (derivedSeries ℝ L 1).toSubmoduleᗮ ∧ IsLieAbelian h := by
  have hclosed : ∀ x y : L, x ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ →
      y ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ → ⁅x, y⁆ = 0 := by
    intro x y hx hy
    refine ext_inner_right ℝ fun Z ↦ ?_
    have hsk := hflat.skewAdjoint_ad_of_mem_orthogonal_derivedSeries_one hx y Z
    have hy0 : ⟪y, ⁅x, Z⁆⟫ = 0 := mem_orthogonal_derivedSeries_one_inner hy
    rw [hy0, add_zero] at hsk
    rw [hsk, inner_zero_left]
  refine ⟨{ (derivedSeries ℝ L 1).toSubmoduleᗮ with
      lie_mem' := fun {x y} hx hy ↦ by
        rw [hclosed x y hx hy]
        exact Submodule.zero_mem _ }, rfl, ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩⟩
  exact hclosed x y hx hy

/-- In a flat finite-dimensional real metric Lie algebra, the Levi-Civita connection satisfies
`metricLeviCivita X Y = ⁅(derivedSeries ℝ L 1).toSubmoduleᗮ.starProjection X, Y⁆`. -/
theorem IsFlatMetricLieAlgebra.metricLeviCivita_eq_bracket_orthogonalProjection
    (hflat : IsFlatMetricLieAlgebra L) (X Y : L) :
    metricLeviCivita X Y = ⁅(derivedSeries ℝ L 1).toSubmoduleᗮ.starProjection X, Y⁆ := by
  let hSub := (derivedSeries ℝ L 1).toSubmoduleᗮ
  let P := hSub.starProjection
  have hPX_mem : P X ∈ hSub := Submodule.starProjection_apply_mem hSub X
  have hQ_mem : X - P X ∈ derivedSeries ℝ L 1 := by
    have h1 : X - P X ∈ hSubᗮ := Submodule.sub_starProjection_mem_orthogonal X
    change X - P X ∈ (derivedSeries ℝ L 1).toSubmodule
    rwa [← (derivedSeries ℝ L 1).toSubmodule.orthogonal_orthogonal]
  have hnabla_Q : metricLeviCivita (X - P X) Y = 0 :=
    metricLeviCivita_eq_zero_of_mem_derivedSeries_one hflat hQ_mem Y
  calc
    metricLeviCivita X Y = metricLeviCivita (P X + (X - P X)) Y := by rw [add_sub_cancel]
    _ = metricLeviCivita (P X) Y + metricLeviCivita (X - P X) Y :=
      metricLeviCivita_add_left _ _ _
    _ = ⁅P X, Y⁆ := by
      rw [hnabla_Q, add_zero,
        metricLeviCivita_eq_bracket_of_mem_orthogonal_derivedSeries_one hflat hPX_mem Y]

/-- In a flat finite-dimensional real metric Lie algebra, the center lies in the orthogonal
complement `[L, L]ᗮ`. -/
theorem IsFlatMetricLieAlgebra.center_le_orthogonal_derivedSeries_one
    (hflat : IsFlatMetricLieAlgebra L) :
    (center ℝ L).toSubmodule ≤ (derivedSeries ℝ L 1).toSubmoduleᗮ := by
  intro z hz y hy
  have hy_span : y ∈ Submodule.span ℝ {⁅a, b⁆ | (a : L) (b : L)} := by
    have hy' : y ∈ (derivedSeries ℝ L 1).toSubmodule := hy
    rwa [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq] at hy'
  rw [real_inner_comm]
  have hab_u := hflat.isLieAbelian_derivedSeries_one
  obtain ⟨h, hh_eq, hh_ab⟩ := hflat.isLieAbelian_orthogonal_derivedSeries_one
  have hcompl : IsCompl h.toSubmodule (derivedSeries ℝ L 1).toSubmodule := by
    rw [hh_eq, isCompl_comm]; exact Submodule.isCompl_orthogonal _
  have hz_mem : ∀ a b : L, ⟪z, ⁅a, b⁆⟫ = 0 := by
    intro a b
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top :
        a ∈ h.toSubmodule ⊔ (derivedSeries ℝ L 1).toSubmodule)
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top :
        b ∈ h.toSubmodule ⊔ (derivedSeries ℝ L 1).toSubmodule)
    have h11 : ⁅a₁, b₁⁆ = 0 :=
      congrArg Subtype.val (LieModule.IsTrivial.trivial (⟨a₁, ha₁⟩ : h) ⟨b₁, hb₁⟩)
    have h22 : ⁅a₂, b₂⁆ = 0 := congrArg Subtype.val
      (LieModule.IsTrivial.trivial (⟨a₂, ha₂⟩ : derivedSeries ℝ L 1) ⟨b₂, hb₂⟩)
    rw [add_lie, lie_add, lie_add, h11, h22, zero_add, add_zero, inner_add_right]
    have ha₁' : a₁ ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ := hh_eq ▸ ha₁
    have hb₁' : b₁ ∈ (derivedSeries ℝ L 1).toSubmoduleᗮ := hh_eq ▸ hb₁
    have hsk1 := hflat.skewAdjoint_ad_of_mem_orthogonal_derivedSeries_one ha₁' b₂ z
    have hz1 : ⁅a₁, z⁆ = 0 := by rw [← lie_skew]; simp [hz a₁]
    rw [hz1, inner_zero_right, add_zero, real_inner_comm] at hsk1
    have hsk2 := hflat.skewAdjoint_ad_of_mem_orthogonal_derivedSeries_one hb₁' a₂ z
    have hz2 : ⁅b₁, z⁆ = 0 := by rw [← lie_skew]; simp [hz b₁]
    rw [hz2, inner_zero_right, add_zero, real_inner_comm] at hsk2
    rw [← lie_skew a₂ b₁, inner_neg_right, hsk1, hsk2, neg_zero, add_zero]
  have hspan_zero : ∀ y₀ ∈ Submodule.span ℝ {⁅a, b⁆ | (a : L) (b : L)}, ⟪z, y₀⟫ = 0 := by
    intro y₀ hy₀
    induction hy₀ using Submodule.span_induction with
    | mem u hu => obtain ⟨a, b, rfl⟩ := hu; exact hz_mem a b
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_right, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_right, hu, mul_zero]
  exact hspan_zero y hy_span

private lemma isFlatMetricLieAlgebra_of_milnor_splitting
    (h : LieSubalgebra ℝ L) (u : LieIdeal ℝ L)
    (hcompl : IsCompl h.toSubmodule u.toSubmodule)
    (horth : ∀ x ∈ h, ∀ y ∈ u, ⟪x, y⟫ = 0)
    (hhab : IsLieAbelian h) (huab : IsLieAbelian u)
    (hskew : ∀ x ∈ h, ∀ y z : L, ⟪⁅x, y⁆, z⟫ + ⟪y, ⁅x, z⁆⟫ = 0) :
    IsFlatMetricLieAlgebra L := by
  have hnabla_h : ∀ x ∈ h, ∀ Y : L, metricLeviCivita x Y = ⁅x, Y⁆ := by
    intro x hx Y
    symm; rw [eq_metricLeviCivita_iff]; intro Z
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top :
        Y ∈ h.toSubmodule ⊔ u.toSubmodule)
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top :
        Z ∈ h.toSubmodule ⊔ u.toSubmodule)
    have hyz_h : ⁅y₁, z₁⁆ = 0 := congrArg Subtype.val
      (LieModule.IsTrivial.trivial (⟨y₁, hy₁⟩ : h) ⟨z₁, hz₁⟩)
    have hbr_u : ⁅y₁ + y₂, z₁ + z₂⁆ ∈ u := by
      rw [add_lie, lie_add, lie_add, hyz_h, zero_add]
      have hy₂z₁ : ⁅y₂, z₁⁆ ∈ u := by rw [← lie_skew]; exact u.neg_mem (u.lie_mem hy₂)
      exact u.add_mem (u.lie_mem hz₂) (u.add_mem hy₂z₁ (u.lie_mem hz₂))
    have h1 : ⟪⁅y₁ + y₂, z₁ + z₂⁆, x⟫ = 0 := by
      rw [real_inner_comm]; exact horth x hx _ hbr_u
    have h2 : ⟪⁅z₁ + z₂, x⁆, y₁ + y₂⟫ = ⟪⁅x, y₁ + y₂⁆, z₁ + z₂⟫ := by
      have hs := hskew x hx (y₁ + y₂) (z₁ + z₂)
      rw [← lie_skew (z₁ + z₂) x, inner_neg_left, real_inner_comm (y₁ + y₂) ⁅x, z₁ + z₂⁆]
      linarith
    rw [h1, h2]; ring
  have hnabla_u : ∀ y ∈ u, ∀ Y : L, metricLeviCivita y Y = 0 := by
    intro y hy Y
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
      Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top :
        Y ∈ h.toSubmodule ⊔ u.toSubmodule)
    have h1 : metricLeviCivita y y₁ = 0 := by
      have htor := metricLeviCivita_sub_swap y₁ y
      have heq : metricLeviCivita y y₁ = metricLeviCivita y₁ y - ⁅y₁, y⁆ := by rw [← htor]; abel
      rw [heq, hnabla_h y₁ hy₁ y, sub_self]
    have h2 : metricLeviCivita y y₂ = 0 := by
      refine ext_inner_right ℝ fun Z ↦ ?_
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ :=
        Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top :
          Z ∈ h.toSubmodule ⊔ u.toSubmodule)
      have hyy₂ : ⁅y, y₂⁆ = 0 := congrArg Subtype.val
        (LieModule.IsTrivial.trivial (⟨y, hy⟩ : u) ⟨y₂, hy₂⟩)
      have hy₂z₂ : ⁅y₂, z₂⁆ = 0 := congrArg Subtype.val
        (LieModule.IsTrivial.trivial (⟨y₂, hy₂⟩ : u) ⟨z₂, hz₂⟩)
      have hz₂y : ⁅z₂, y⁆ = 0 := congrArg Subtype.val
        (LieModule.IsTrivial.trivial (⟨z₂, hz₂⟩ : u) ⟨y, hy⟩)
      have hzy : ⟪⁅z₁, y₂⁆, y⟫ + ⟪y₂, ⁅z₁, y⁆⟫ = 0 := hskew z₁ hz₁ y₂ y
      rw [← lie_skew z₁ y₂, inner_neg_left] at hzy
      have h1 : ⟪⁅z₁, y⁆, y₂⟫ = ⟪⁅y₂, z₁⁆, y⟫ := by
        rw [real_inner_comm]; linarith
      have h2 : ⟪⁅z₁ + z₂, y⁆, y₂⟫ = ⟪⁅y₂, z₁⁆, y⟫ := by
        rw [add_lie, hz₂y, add_zero, h1]
      have h3 : ⟪⁅y₂, z₁ + z₂⁆, y⟫ = ⟪⁅y₂, z₁⁆, y⟫ := by
        rw [lie_add, hy₂z₂, add_zero]
      rw [inner_metricLeviCivita, hyy₂, inner_zero_left, h3, h2]
      ring
    rw [metricLeviCivita_add_right, h1, h2, add_zero]
  intro X Y Z
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top :
      X ∈ h.toSubmodule ⊔ u.toSubmodule)
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
    Submodule.mem_sup.mp (hcompl.codisjoint.eq_top ▸ Submodule.mem_top :
      Y ∈ h.toSubmodule ⊔ u.toSubmodule)
  have hcurv_add_snd : ∀ A B₁ B₂ C : L,
      metricCurvature A (B₁ + B₂) C = metricCurvature A B₁ C + metricCurvature A B₂ C := by
    intro A B₁ B₂ C
    rw [metricCurvature_swap A (B₁ + B₂), metricCurvature_add_first, metricCurvature_swap B₁ A,
      metricCurvature_swap B₂ A]
    abel
  rw [metricCurvature_add_first, hcurv_add_snd, hcurv_add_snd]
  have hh : metricCurvature x₁ y₁ Z = 0 := by
    have hxy : ⁅x₁, y₁⁆ = 0 := congrArg Subtype.val
      (LieModule.IsTrivial.trivial (⟨x₁, hx₁⟩ : h) ⟨y₁, hy₁⟩)
    rw [metricCurvature_def, hnabla_h y₁ hy₁ Z, hnabla_h x₁ hx₁ ⁅y₁, Z⁆,
      hnabla_h x₁ hx₁ Z, hnabla_h y₁ hy₁ ⁅x₁, Z⁆, hxy, metricLeviCivita_zero_left, sub_zero,
      leibniz_lie x₁ y₁ Z, hxy, zero_lie, zero_add, sub_self]
  have hu1 : metricCurvature x₁ y₂ Z = 0 := by
    rw [metricCurvature_def, hnabla_u y₂ hy₂ Z, metricLeviCivita_zero_right,
      hnabla_h x₁ hx₁ Z, hnabla_u y₂ hy₂ ⁅x₁, Z⁆, hnabla_u ⁅x₁, y₂⁆ (u.lie_mem hy₂) Z,
      sub_self, sub_zero]
  have hu2 : metricCurvature x₂ y₁ Z = 0 := by
    rw [metricCurvature_swap, metricCurvature_def, hnabla_u x₂ hx₂ Z, metricLeviCivita_zero_right,
      hnabla_h y₁ hy₁ Z, hnabla_u x₂ hx₂ ⁅y₁, Z⁆, hnabla_u ⁅y₁, x₂⁆ (u.lie_mem hx₂) Z,
      sub_self, sub_zero, neg_zero]
  have huu : metricCurvature x₂ y₂ Z = 0 := by
    rw [metricCurvature_def, hnabla_u y₂ hy₂ Z, metricLeviCivita_zero_right,
      hnabla_u x₂ hx₂ Z, metricLeviCivita_zero_right,
      hnabla_u ⁅x₂, y₂⁆ (u.lie_mem hy₂) Z, sub_self, sub_zero]
  rw [hh, hu1, hu2, huu, add_zero, add_zero]

/-- **Milnor's theorem on flat metric Lie algebras**: a finite-dimensional real metric Lie algebra
is flat if and only if it decomposes as an orthogonal direct sum `h ⊕ u` of an abelian Lie
subalgebra `h` and an abelian Lie ideal `u` such that `ad x` is skew-adjoint for every `x ∈ h`.
-/
theorem isFlatMetricLieAlgebra_iff_milnor :
    IsFlatMetricLieAlgebra L ↔
      ∃ (h : LieSubalgebra ℝ L) (u : LieIdeal ℝ L),
        IsCompl h.toSubmodule u.toSubmodule ∧
        (∀ x ∈ h, ∀ y ∈ u, ⟪x, y⟫ = 0) ∧
        IsLieAbelian h ∧ IsLieAbelian u ∧
        ∀ x ∈ h, ∀ y z : L, ⟪⁅x, y⁆, z⟫ + ⟪y, ⁅x, z⁆⟫ = 0 := by
  refine ⟨fun hflat ↦ ?_, ?_⟩
  · obtain ⟨h, hh_eq, hh_ab⟩ := hflat.isLieAbelian_orthogonal_derivedSeries_one
    refine ⟨h, derivedSeries ℝ L 1, ?_, ?_, hh_ab, hflat.isLieAbelian_derivedSeries_one, ?_⟩
    · rw [hh_eq, isCompl_comm]; exact Submodule.isCompl_orthogonal _
    · intro x (hx : x ∈ h.toSubmodule) y hy
      rw [hh_eq] at hx
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hx y hy
    · intro x (hx : x ∈ h.toSubmodule) y z
      rw [hh_eq] at hx
      exact hflat.skewAdjoint_ad_of_mem_orthogonal_derivedSeries_one hx y z
  · rintro ⟨h, u, hcompl, horth, hhab, huab, hskew⟩
    exact isFlatMetricLieAlgebra_of_milnor_splitting h u hcompl horth hhab huab hskew

end MilnorTheorem

/-! ### 3. Barberis--Dotti--Fino Flat Metric Classification -/

section BarberisDottiFino

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- **Barberis--Dotti--Fino classification of flat metric Lie algebras**: a finite-dimensional real
metric Lie algebra is flat if and only if `[L, L]` is abelian and `L` splits orthogonally as
`h ⊕ center ℝ L ⊕ [L, L]` with `h` an abelian Lie subalgebra acting on `[L, L]` via simultaneous
$2 \times 2$ rotation planes in an orthonormal basis of `[L, L]` with an injective weight map
`f : h →ₗ[ℝ] (Fin p → ℝ)` whose every component is nonzero. -/
theorem isFlatMetricLieAlgebra_iff_bdf :
    IsFlatMetricLieAlgebra L ↔
      IsLieAbelian (derivedSeries ℝ L 1) ∧
      ∃ (h : LieSubalgebra ℝ L),
        IsLieAbelian h ∧
        h.toSubmodule ⊔ (center ℝ L).toSubmodule ⊔ (derivedSeries ℝ L 1).toSubmodule = ⊤ ∧
        (∀ x ∈ h, ∀ y ∈ center ℝ L, ⟪x, y⟫ = 0) ∧
        (∀ x ∈ h, ∀ y ∈ derivedSeries ℝ L 1, ⟪x, y⟫ = 0) ∧
        (∀ x ∈ center ℝ L, ∀ y ∈ derivedSeries ℝ L 1, ⟪x, y⟫ = 0) ∧
        ∃ (p : ℕ)
          (ε : OrthonormalBasis (Fin (2 * p)) ℝ (derivedSeries ℝ L 1).toSubmodule)
          (f : h →ₗ[ℝ] (Fin p → ℝ)),
          Function.Injective f ∧
          (∀ i : Fin p, ∃ x : h, f x i ≠ 0) ∧
          ∀ (x : h) (i : Fin p),
            ⁅(x : L), (ε ⟨2 * i.val, by omega⟩ : L)⁆ =
              f x i • (ε ⟨2 * i.val + 1, by omega⟩ : L) ∧
            ⁅(x : L), (ε ⟨2 * i.val + 1, by omega⟩ : L)⁆ =
              -(f x i) • (ε ⟨2 * i.val, by omega⟩ : L) := by
  let u := derivedSeries ℝ L 1
  let _ : FiniteDimensional ℝ u := FiniteDimensional.finiteDimensional_submodule _
  constructor
  · intro hflat
    have hu_ab := hflat.isLieAbelian_derivedSeries_one
    have hcent_le := hflat.center_le_orthogonal_derivedSeries_one
    obtain ⟨h0, hh0_eq, hh0_ab⟩ := hflat.isLieAbelian_orthogonal_derivedSeries_one
    let hSub : Submodule ℝ L := (center ℝ L).toSubmoduleᗮ ⊓ u.toSubmoduleᗮ
    have hhSub_le : hSub ≤ u.toSubmoduleᗮ := inf_le_right
    have hclosed : ∀ x y : L, x ∈ hSub → y ∈ hSub → ⁅x, y⁆ = 0 := fun x y hx hy ↦ by
      have hx0 : x ∈ h0 := by rw [← LieSubalgebra.mem_toSubmodule, hh0_eq]; exact hhSub_le hx
      have hy0 : y ∈ h0 := by rw [← LieSubalgebra.mem_toSubmodule, hh0_eq]; exact hhSub_le hy
      exact congrArg Subtype.val (LieModule.IsTrivial.trivial (⟨x, hx0⟩ : h0) ⟨y, hy0⟩)
    let h : LieSubalgebra ℝ L :=
      { hSub with
        lie_mem' := fun {x y} hx hy ↦ by rw [hclosed x y hx hy]; exact Submodule.zero_mem _ }
    have hh_ab : IsLieAbelian h := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (hclosed x y hx hy)⟩
    have hsup_uorth : h.toSubmodule ⊔ (center ℝ L).toSubmodule = u.toSubmoduleᗮ := by
      rw [sup_comm]
      exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hcent_le
    have hsup_top : h.toSubmodule ⊔ (center ℝ L).toSubmodule ⊔ u.toSubmodule = ⊤ := by
      rw [hsup_uorth, sup_comm]
      exact Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have horth_hz : ∀ x ∈ h, ∀ y ∈ center ℝ L, ⟪x, y⟫ = 0 := fun x hx y hy ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hx.1 y hy
    have horth_hu : ∀ x ∈ h, ∀ y ∈ u, ⟪x, y⟫ = 0 := fun x hx y hy ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp (hhSub_le hx) y hy
    have horth_zu : ∀ x ∈ center ℝ L, ∀ y ∈ u, ⟪x, y⟫ = 0 := fun x hx y hy ↦ by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp (hcent_le hx) y hy
    let ρ : h →ₗ[ℝ] Module.End ℝ u :=
      { toFun := fun x ↦
          { toFun := fun y ↦ ⟨⁅(x : L), (y : L)⁆, u.lie_mem y.property⟩
            map_add' := fun y₁ y₂ ↦ Subtype.ext (lie_add _ _ _)
            map_smul' := fun c y ↦ Subtype.ext (lie_smul _ _ _) }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Subtype.ext (add_lie _ _ _)
        map_smul' := fun c x ↦ LinearMap.ext fun y ↦ Subtype.ext (smul_lie _ _ _) }
    have hρ_skew : ∀ x : h, ∀ y₁ y₂ : u, ⟪ρ x y₁, y₂⟫ + ⟪y₁, ρ x y₂⟫ = 0 := fun x y₁ y₂ ↦ by
      change ⟪⁅(x : L), (y₁ : L)⁆, (y₂ : L)⟫ + ⟪(y₁ : L), ⁅(x : L), (y₂ : L)⁆⟫ = 0
      exact hflat.skewAdjoint_ad_of_mem_orthogonal_derivedSeries_one
          (hhSub_le x.property) y₁.val y₂.val
    have hρ_comm : ∀ x₁ x₂ : h, ρ x₁ ∘ₗ ρ x₂ = ρ x₂ ∘ₗ ρ x₁ := fun x₁ x₂ ↦ by
      refine LinearMap.ext fun y ↦ Subtype.ext ?_
      change ⁅(x₁ : L), ⁅(x₂ : L), (y : L)⁆⁆ = ⁅(x₂ : L), ⁅(x₁ : L), (y : L)⁆⁆
      have h12 : ⁅(x₁ : L), (x₂ : L)⁆ = 0 := hclosed x₁.val x₂.val x₁.property x₂.property
      have hj := leibniz_lie (x₁ : L) (x₂ : L) (y : L)
      rw [h12, zero_lie, zero_add] at hj
      exact hj
    have hρ_ker : ∀ v : u, (∀ x : h, ρ x v = 0) → v = 0 := by
      intro v hv
      have hv_cent : (v : L) ∈ center ℝ L := by
        rw [LieModule.mem_maxTrivSubmodule]
        intro w
        obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ :=
          Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top :
            w ∈ (h.toSubmodule ⊔ (center ℝ L).toSubmodule) ⊔ u.toSubmodule)
        obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hx₀
        have hxv : ⁅x, (v : L)⁆ = 0 := congrArg Subtype.val (hv ⟨x, hx⟩)
        have hzv : ⁅z, (v : L)⁆ = 0 := by rw [← lie_skew]; simp [hz v.val]
        have hyv : ⁅y₀, (v : L)⁆ = 0 := congrArg Subtype.val
          (LieModule.IsTrivial.trivial (⟨y₀, hy₀⟩ : u) v)
        rw [add_lie, add_lie, hxv, hzv, hyv, add_zero, add_zero]
      have hv_norm : ⟪(v : L), (v : L)⟫ = 0 := horth_zu v.val hv_cent v.val v.property
      exact Subtype.ext (inner_self_eq_zero.mp hv_norm)
    let _ : FiniteDimensional ℝ h := FiniteDimensional.finiteDimensional_submodule _
    obtain ⟨p, ε, f, hf_ne, hf_act⟩ :=
      exists_orthonormalBasis_skewAdjoint_family ρ hρ_skew hρ_comm hρ_ker
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]; intro x hx
      have hxu : ∀ y : u, ⁅(x : L), (y : L)⁆ = 0 := by
        intro y
        rw [← ε.sum_repr y]
        have hy_sum : (∑ k : Fin (2 * p), ε.repr y k • ε k : u).val =
            ∑ k : Fin (2 * p), ε.repr y k • (ε k : L) := by simp
        rw [hy_sum, lie_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [lie_smul]
        have hk : ⁅(x : L), (ε k : L)⁆ = 0 := by
          rcases Nat.even_or_odd' k.val with ⟨i, hi | hi⟩
          · have hik : k = ⟨2 * i, by omega⟩ := Fin.ext hi
            have hi_lt : i < p := by omega
            have hact := (hf_act x ⟨i, hi_lt⟩).1
            have hfx : f x ⟨i, hi_lt⟩ = 0 := congrFun hx ⟨i, hi_lt⟩
            rw [hik]
            simpa [ρ, hfx] using congrArg Subtype.val hact
          · have hik : k = ⟨2 * i + 1, by omega⟩ := Fin.ext hi
            have hi_lt : i < p := by omega
            have hact := (hf_act x ⟨i, hi_lt⟩).2
            have hfx : f x ⟨i, hi_lt⟩ = 0 := congrFun hx ⟨i, hi_lt⟩
            rw [hik]
            simpa [ρ, hfx] using congrArg Subtype.val hact
        rw [hk, smul_zero]
      have hx_cent : (x : L) ∈ center ℝ L := by
        rw [LieModule.mem_maxTrivSubmodule]; intro w
        obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ :=
          Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top :
            w ∈ (h.toSubmodule ⊔ (center ℝ L).toSubmodule) ⊔ u.toSubmodule)
        obtain ⟨x', hx', z, hz, rfl⟩ := Submodule.mem_sup.mp hx₀
        have hxx' : ⁅(x : L), x'⁆ = 0 := hclosed x.val x' x.property hx'
        have hxz : ⁅(x : L), z⁆ = 0 := by rw [← lie_skew]; simp [hz x.val]
        have hxy : ⁅(x : L), y₀⁆ = 0 := hxu ⟨y₀, hy₀⟩
        rw [add_lie, add_lie, ← lie_skew x' x.val, hxx', neg_zero,
          ← lie_skew z x.val, hxz, neg_zero, ← lie_skew y₀ x.val, hxy, neg_zero, add_zero, add_zero]
      have hx_norm : ⟪(x : L), (x : L)⟫ = 0 := horth_hz x.val x.property x.val hx_cent
      exact Subtype.ext (inner_self_eq_zero.mp hx_norm)
    refine ⟨hu_ab, h, hh_ab, hsup_top, horth_hz, horth_hu, horth_zu, p, ε, f, hf_inj, hf_ne,
      fun x i ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hf_act x i
    exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  · rintro ⟨hu_ab, h, hh_ab, hsup_top, _, horth_hu, horth_zu, p, ε, f, _, _, hf_act⟩
    let h'Sub : Submodule ℝ L := h.toSubmodule ⊔ (center ℝ L).toSubmodule
    have h'closed : ∀ x y : L, x ∈ h'Sub → y ∈ h'Sub → ⁅x, y⁆ = 0 := by
      intro x y hx hy
      obtain ⟨x₁, hx₁, z₁, hz₁, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨x₂, hx₂, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hy
      have hxx : ⁅x₁, x₂⁆ = 0 :=
        congrArg Subtype.val (LieModule.IsTrivial.trivial (⟨x₁, hx₁⟩ : h) ⟨x₂, hx₂⟩)
      have hxz : ⁅x₁, z₂⁆ = 0 := by rw [← lie_skew]; simp [hz₂ x₁]
      have hzx : ⁅z₁, x₂⁆ = 0 := by rw [← lie_skew]; simp [hz₁ x₂]
      have hzz : ⁅z₁, z₂⁆ = 0 := by rw [← lie_skew]; simp [hz₁ z₂]
      rw [add_lie, lie_add, lie_add, hxx, hxz, hzx, hzz, add_zero, add_zero]
    let h' : LieSubalgebra ℝ L :=
      { h'Sub with
        lie_mem' := fun {x y} hx hy ↦ by rw [h'closed x y hx hy]; exact Submodule.zero_mem _ }
    have hh'_ab : IsLieAbelian h' := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (h'closed x y hx hy)⟩
    have horth' : ∀ x ∈ h', ∀ y ∈ u, ⟪x, y⟫ = 0 := by
      intro x hx y hy
      obtain ⟨x₁, hx₁, z₁, hz₁, rfl⟩ := Submodule.mem_sup.mp hx
      rw [inner_add_left, horth_hu x₁ hx₁ y hy, horth_zu z₁ hz₁ y hy, add_zero]
    have hcompl' : IsCompl h'.toSubmodule u.toSubmodule := by
      refine ⟨Submodule.disjoint_def.mpr fun v hv₁ hv₂ ↦ ?_, codisjoint_iff.mpr hsup_top⟩
      exact inner_self_eq_zero.mp (horth' v hv₁ v hv₂)
    have hskew' : ∀ x ∈ h', ∀ y z : L, ⟪⁅x, y⁆, z⟫ + ⟪y, ⁅x, z⁆⟫ = 0 := by
      intro w hw y z
      obtain ⟨x, hx, a, ha, rfl⟩ := Submodule.mem_sup.mp hw
      have hax : ∀ q : L, ⁅x + a, q⁆ = ⁅x, q⁆ := fun q ↦ by
        have haq : ⁅a, q⁆ = 0 := by rw [← lie_skew]; simp [ha q]
        rw [add_lie, haq, add_zero]
      rw [hax y, hax z]
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
        Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top : y ∈ h'Sub ⊔ u.toSubmodule)
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ :=
        Submodule.mem_sup.mp (hsup_top ▸ Submodule.mem_top : z ∈ h'Sub ⊔ u.toSubmodule)
      have hxy₁ : ⁅x, y₁⁆ = 0 := h'closed x y₁ (Submodule.mem_sup_left hx) hy₁
      have hxz₁ : ⁅x, z₁⁆ = 0 := h'closed x z₁ (Submodule.mem_sup_left hx) hz₁
      have hzu1 : ⟪⁅x, y₂⁆, z₁⟫ = 0 := by
        rw [real_inner_comm]; exact horth' z₁ hz₁ _ (u.lie_mem hy₂)
      have hyu1 : ⟪y₁, ⁅x, z₂⁆⟫ = 0 := horth' y₁ hy₁ _ (u.lie_mem hz₂)
      rw [lie_add, hxy₁, zero_add, lie_add, hxz₁, zero_add,
        inner_add_right, hzu1, zero_add, inner_add_left, hyu1, zero_add]
      let y₂u : u := ⟨y₂, hy₂⟩
      let z₂u : u := ⟨z₂, hz₂⟩
      have hact_pair : ∀ k₁ k₂ : Fin (2 * p),
          ⟪⁅x, (ε k₁ : L)⁆, (ε k₂ : L)⟫ + ⟪(ε k₁ : L), ⁅x, (ε k₂ : L)⁆⟫ = 0 := by
        intro k₁ k₂
        rcases Nat.even_or_odd' k₁.val with ⟨i₁, hi₁ | hi₁⟩ <;>
          rcases Nat.even_or_odd' k₂.val with ⟨i₂, hi₂ | hi₂⟩
        · have h1 : k₁ = ⟨2 * i₁, by omega⟩ := Fin.ext hi₁
          have h2 : k₂ = ⟨2 * i₂, by omega⟩ := Fin.ext hi₂
          rw [h1, h2, (hf_act ⟨x, hx⟩ ⟨i₁, by omega⟩).1, (hf_act ⟨x, hx⟩ ⟨i₂, by omega⟩).1,
            real_inner_smul_left, real_inner_smul_right]
          have hne1 : (⟨2 * i₁ + 1, by omega⟩ : Fin (2 * p)) ≠ ⟨2 * i₂, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨2 * i₁, by omega⟩ : Fin (2 * p)) ≠ ⟨2 * i₂ + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h01 : ⟪(ε ⟨2 * i₁ + 1, by omega⟩ : u.toSubmodule),
              (ε ⟨2 * i₂, by omega⟩ : u.toSubmodule)⟫ = 0 := ε.inner_eq_zero hne1
          have h02 : ⟪(ε ⟨2 * i₁, by omega⟩ : u.toSubmodule),
              (ε ⟨2 * i₂ + 1, by omega⟩ : u.toSubmodule)⟫ = 0 := ε.inner_eq_zero hne2
          change f ⟨x, hx⟩ ⟨i₁, by omega⟩ *
              ⟪(ε ⟨2 * i₁ + 1, by omega⟩ : u.toSubmodule),
                (ε ⟨2 * i₂, by omega⟩ : u.toSubmodule)⟫ +
            f ⟨x, hx⟩ ⟨i₂, by omega⟩ *
              ⟪(ε ⟨2 * i₁, by omega⟩ : u.toSubmodule),
                (ε ⟨2 * i₂ + 1, by omega⟩ : u.toSubmodule)⟫ = 0
          rw [h01, h02, mul_zero, mul_zero, add_zero]
        · have h1 : k₁ = ⟨2 * i₁, by omega⟩ := Fin.ext hi₁
          have h2 : k₂ = ⟨2 * i₂ + 1, by omega⟩ := Fin.ext hi₂
          rw [h1, h2, (hf_act ⟨x, hx⟩ ⟨i₁, by omega⟩).1, (hf_act ⟨x, hx⟩ ⟨i₂, by omega⟩).2,
            real_inner_smul_left, real_inner_smul_right]
          change f ⟨x, hx⟩ ⟨i₁, by omega⟩ *
              ⟪ε ⟨2 * i₁ + 1, by omega⟩, ε ⟨2 * i₂ + 1, by omega⟩⟫ +
            -(f ⟨x, hx⟩ ⟨i₂, by omega⟩) *
              ⟪ε ⟨2 * i₁, by omega⟩, ε ⟨2 * i₂, by omega⟩⟫ = 0
          by_cases heq : i₁ = i₂
          · subst heq; rw [ε.inner_eq_one, ε.inner_eq_one]; ring
          · have ha1 : (⟨2 * i₁ + 1, by omega⟩ : Fin (2 * p)) ≠ ⟨2 * i₂ + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; apply heq; omega
            have ha2 : (⟨2 * i₁, by omega⟩ : Fin (2 * p)) ≠ ⟨2 * i₂, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; apply heq; omega
            rw [ε.inner_eq_zero ha1, ε.inner_eq_zero ha2]; ring
        · have h1 : k₁ = ⟨2 * i₁ + 1, by omega⟩ := Fin.ext hi₁
          have h2 : k₂ = ⟨2 * i₂, by omega⟩ := Fin.ext hi₂
          rw [h1, h2, (hf_act ⟨x, hx⟩ ⟨i₁, by omega⟩).2, (hf_act ⟨x, hx⟩ ⟨i₂, by omega⟩).1,
            real_inner_smul_left, real_inner_smul_right]
          change -(f ⟨x, hx⟩ ⟨i₁, by omega⟩) *
              ⟪ε ⟨2 * i₁, by omega⟩, ε ⟨2 * i₂, by omega⟩⟫ +
            f ⟨x, hx⟩ ⟨i₂, by omega⟩ *
              ⟪ε ⟨2 * i₁ + 1, by omega⟩, ε ⟨2 * i₂ + 1, by omega⟩⟫ = 0
          by_cases heq : i₁ = i₂
          · subst heq; rw [ε.inner_eq_one, ε.inner_eq_one]; ring
          · have ha1 : (⟨2 * i₁, by omega⟩ : Fin (2 * p)) ≠ ⟨2 * i₂, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; apply heq; omega
            have ha2 : (⟨2 * i₁ + 1, by omega⟩ : Fin (2 * p)) ≠ ⟨2 * i₂ + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; apply heq; omega
            rw [ε.inner_eq_zero ha1, ε.inner_eq_zero ha2]; ring
        · have h1 : k₁ = ⟨2 * i₁ + 1, by omega⟩ := Fin.ext hi₁
          have h2 : k₂ = ⟨2 * i₂ + 1, by omega⟩ := Fin.ext hi₂
          rw [h1, h2, (hf_act ⟨x, hx⟩ ⟨i₁, by omega⟩).2, (hf_act ⟨x, hx⟩ ⟨i₂, by omega⟩).2,
            real_inner_smul_left, real_inner_smul_right]
          have hne1 : (⟨2 * i₁, by omega⟩ : Fin (2 * p)) ≠ ⟨2 * i₂ + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨2 * i₁ + 1, by omega⟩ : Fin (2 * p)) ≠ ⟨2 * i₂, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h01 : ⟪(ε ⟨2 * i₁, by omega⟩ : u.toSubmodule),
              (ε ⟨2 * i₂ + 1, by omega⟩ : u.toSubmodule)⟫ = 0 := ε.inner_eq_zero hne1
          have h02 : ⟪(ε ⟨2 * i₁ + 1, by omega⟩ : u.toSubmodule),
              (ε ⟨2 * i₂, by omega⟩ : u.toSubmodule)⟫ = 0 := ε.inner_eq_zero hne2
          change -(f ⟨x, hx⟩ ⟨i₁, by omega⟩) *
              ⟪(ε ⟨2 * i₁, by omega⟩ : u.toSubmodule),
                (ε ⟨2 * i₂ + 1, by omega⟩ : u.toSubmodule)⟫ +
            -(f ⟨x, hx⟩ ⟨i₂, by omega⟩) *
              ⟪(ε ⟨2 * i₁ + 1, by omega⟩ : u.toSubmodule),
                (ε ⟨2 * i₂, by omega⟩ : u.toSubmodule)⟫ = 0
          rw [h01, h02, mul_zero, mul_zero, add_zero]
      have hy_exp : y₂ = ∑ k₁ : Fin (2 * p), ε.repr y₂u k₁ • (ε k₁ : L) := by
        simpa using congrArg Subtype.val (ε.sum_repr y₂u).symm
      have hz_exp : z₂ = ∑ k₂ : Fin (2 * p), ε.repr z₂u k₂ • (ε k₂ : L) := by
        simpa using congrArg Subtype.val (ε.sum_repr z₂u).symm
      conv_lhs => rw [hy_exp, hz_exp]
      simp only [lie_sum, lie_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
      have h0 := hact_pair k₂ k₁
      calc
        ε.repr z₂u k₁ * (ε.repr y₂u k₂ * ⟪⁅x, (ε k₂ : L)⁆, (ε k₁ : L)⟫) +
          ε.repr z₂u k₁ * (ε.repr y₂u k₂ * ⟪(ε k₂ : L), ⁅x, (ε k₁ : L)⁆⟫)
            = ε.repr z₂u k₁ * ε.repr y₂u k₂ *
                (⟪⁅x, (ε k₂ : L)⁆, (ε k₁ : L)⟫ + ⟪(ε k₂ : L), ⁅x, (ε k₁ : L)⁆⟫) := by ring
        _ = 0 := by rw [h0, mul_zero]
    exact isFlatMetricLieAlgebra_of_milnor_splitting h' u hcompl' horth' hh'_ab hu_ab hskew'

end BarberisDottiFino

/-! ### 4. Nontrivial Flat and Curved Witnesses on `Milnor3` -/

namespace Milnor3

open _root_.LieAlgebra.Milnor3

private lemma e2_metricLeviCivita (i j : Fin 3) :
    metricLeviCivita (orthonormalBasis 0 1 1 i) (orthonormalBasis 0 1 1 j) =
      if i = 0 then (if j = 1 then orthonormalBasis 0 1 1 2
        else if j = 2 then -(orthonormalBasis 0 1 1 1) else 0)
      else 0 := by
  have hb := isMilnorBasis 0 1 1
  have hmc00 : metricLeviCivita (orthonormalBasis 0 1 1 0) (orthonormalBasis 0 1 1 0) = 0 :=
    hb.metricLeviCivita_self 0
  have hmc01 : metricLeviCivita (orthonormalBasis 0 1 1 0) (orthonormalBasis 0 1 1 1) =
      orthonormalBasis 0 1 1 2 := by
    rw [hb.metricLeviCivita_zero_one]; norm_num [milnorMu_zero]
  have hmc02 : metricLeviCivita (orthonormalBasis 0 1 1 0) (orthonormalBasis 0 1 1 2) =
      -(orthonormalBasis 0 1 1 1) := by
    rw [hb.metricLeviCivita_zero_two]; norm_num [milnorMu_zero]
  have hmc10 : metricLeviCivita (orthonormalBasis 0 1 1 1) (orthonormalBasis 0 1 1 0) = 0 := by
    rw [hb.metricLeviCivita_one_zero]; norm_num [milnorMu_one]
  have hmc11 : metricLeviCivita (orthonormalBasis 0 1 1 1) (orthonormalBasis 0 1 1 1) = 0 :=
    hb.metricLeviCivita_self 1
  have hmc12 : metricLeviCivita (orthonormalBasis 0 1 1 1) (orthonormalBasis 0 1 1 2) = 0 := by
    rw [hb.metricLeviCivita_one_two]; norm_num [milnorMu_one]
  have hmc20 : metricLeviCivita (orthonormalBasis 0 1 1 2) (orthonormalBasis 0 1 1 0) = 0 := by
    rw [hb.metricLeviCivita_two_zero]; norm_num [milnorMu_two]
  have hmc21 : metricLeviCivita (orthonormalBasis 0 1 1 2) (orthonormalBasis 0 1 1 1) = 0 := by
    rw [hb.metricLeviCivita_two_one]; norm_num [milnorMu_two]
  have hmc22 : metricLeviCivita (orthonormalBasis 0 1 1 2) (orthonormalBasis 0 1 1 2) = 0 :=
    hb.metricLeviCivita_self 2
  fin_cases i <;> fin_cases j <;>
    first | exact hmc00 | exact hmc01 | exact hmc02 | exact hmc10 | exact hmc11 |
      exact hmc12 | exact hmc20 | exact hmc21 | exact hmc22

private lemma e2_lie_basis (i j : Fin 3) :
    ⁅orthonormalBasis 0 1 1 i, orthonormalBasis 0 1 1 j⁆ =
      if i = 0 then (if j = 1 then orthonormalBasis 0 1 1 2
        else if j = 2 then -(orthonormalBasis 0 1 1 1) else 0)
      else if j = 0 then (if i = 1 then -(orthonormalBasis 0 1 1 2)
        else orthonormalBasis 0 1 1 1)
      else 0 := by
  have hb := isMilnorBasis 0 1 1
  have hl01 : ⁅orthonormalBasis 0 1 1 0, orthonormalBasis 0 1 1 1⁆ =
      orthonormalBasis 0 1 1 2 := by rw [hb.lie_zero_one, one_smul]
  have hl02 : ⁅orthonormalBasis 0 1 1 0, orthonormalBasis 0 1 1 2⁆ =
      -(orthonormalBasis 0 1 1 1) := by rw [hb.lie_zero_two, neg_smul, one_smul]
  have hl10 : ⁅orthonormalBasis 0 1 1 1, orthonormalBasis 0 1 1 0⁆ =
      -(orthonormalBasis 0 1 1 2) := by rw [hb.lie_one_zero, neg_smul, one_smul]
  have hl12 : ⁅orthonormalBasis 0 1 1 1, orthonormalBasis 0 1 1 2⁆ = 0 := by
    rw [hb.lie_one_two, zero_smul]
  have hl20 : ⁅orthonormalBasis 0 1 1 2, orthonormalBasis 0 1 1 0⁆ =
      orthonormalBasis 0 1 1 1 := by rw [hb.lie_two_zero, one_smul]
  have hl21 : ⁅orthonormalBasis 0 1 1 2, orthonormalBasis 0 1 1 1⁆ = 0 := by
    rw [hb.lie_two_one, neg_zero, zero_smul]
  fin_cases i <;> fin_cases j <;>
    first | exact lie_self _ | exact hl01 | exact hl02 | exact hl10 | exact hl12 |
      exact hl20 | exact hl21

private lemma e2_metricCurvature_basis (i j k : Fin 3) :
    metricCurvature (orthonormalBasis 0 1 1 i) (orthonormalBasis 0 1 1 j)
      (orthonormalBasis 0 1 1 k) = 0 := by
  rw [metricCurvature_def]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [e2_metricLeviCivita, e2_lie_basis, metricLeviCivita_zero_left,
      metricLeviCivita_zero_right, metricLeviCivita_neg_left, metricLeviCivita_neg_right]

/-- The 3D Euclidean metric Lie algebra `Milnor3 0 1 1` is flat. -/
theorem isFlatMetricLieAlgebra_zero_one_one : IsFlatMetricLieAlgebra (Milnor3 0 1 1) := by
  intro X Y Z
  let b := orthonormalBasis 0 1 1
  have hcurv_sum : ∀ (f : Fin 3 → ℝ) (B C : Milnor3 0 1 1),
      metricCurvature (∑ i, f i • b i) B C = ∑ i, f i • metricCurvature (b i) B C := by
    intro f B C
    rw [Fin.sum_univ_three, metricCurvature_add_first, metricCurvature_add_first,
      metricCurvature_smul_first, metricCurvature_smul_first, metricCurvature_smul_first,
      Fin.sum_univ_three]
  have hcurv_sum2 : ∀ (A : Milnor3 0 1 1) (f : Fin 3 → ℝ) (C : Milnor3 0 1 1),
      metricCurvature A (∑ j, f j • b j) C = ∑ j, f j • metricCurvature A (b j) C := by
    intro A f C
    rw [metricCurvature_swap A (∑ j, f j • b j), hcurv_sum]
    simp only [metricCurvature_swap _ A, smul_neg, Finset.sum_neg_distrib, neg_neg]
  have hcurv_sum3 : ∀ (A B : Milnor3 0 1 1) (f : Fin 3 → ℝ),
      metricCurvature A B (∑ k, f k • b k) = ∑ k, f k • metricCurvature A B (b k) := by
    intro A B f
    simp only [metricCurvature_def, Fin.sum_univ_three, metricLeviCivita_add_right,
      metricLeviCivita_smul_right]
    module
  rw [← b.sum_repr' X, hcurv_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← b.sum_repr' Y, hcurv_sum2]
  simp only [Finset.smul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← b.sum_repr' Z, hcurv_sum3]
  simp only [Finset.smul_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [e2_metricCurvature_basis i j k, smul_zero, smul_zero, smul_zero]

/-- The flat metric Lie algebra `Milnor3 0 1 1` is non-abelian. -/
theorem not_isLieAbelian_zero_one_one : ¬ IsLieAbelian (Milnor3 0 1 1) := by
  intro hab
  have h0 : ⁅orthonormalBasis 0 1 1 0, orthonormalBasis 0 1 1 1⁆ = 0 :=
    LieModule.IsTrivial.trivial _ _
  rw [(isMilnorBasis 0 1 1).lie_zero_one, one_smul] at h0
  have h1 := congrArg (fun x : Milnor3 0 1 1 ↦ x.toEuclidean 2) h0
  simp only [toEuclidean_orthonormalBasis, ↓reduceIte] at h1
  change (1 : ℝ) = (0 : Milnor3 0 1 1).toEuclidean 2 at h1
  have h2 : (0 : Milnor3 0 1 1).toEuclidean 2 = 0 := by
    change (0 : EuclideanSpace ℝ (Fin 3)) 2 = 0
    simp
  linarith

/-- The curved bi-invariant $\mathrm{SU}(2)$ metric Lie algebra `Milnor3 2 2 2` is not flat. -/
theorem not_isFlatMetricLieAlgebra_two_two_two : ¬ IsFlatMetricLieAlgebra (Milnor3 2 2 2) := by
  intro hflat
  have h0 := congrArg (fun x : Milnor3 2 2 2 ↦ ⟪x, orthonormalBasis 2 2 2 0⟫)
    (hflat (orthonormalBasis 2 2 2 0) (orthonormalBasis 2 2 2 1) (orthonormalBasis 2 2 2 1))
  rw [← metricSectionalNum_def, su2_metricSectionalNum_zero_one, inner_zero_left] at h0
  exact one_ne_zero h0

end Milnor3

end PaperLib.LieAlgebra
