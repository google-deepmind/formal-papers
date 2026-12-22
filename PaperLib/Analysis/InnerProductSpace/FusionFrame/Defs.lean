module

public import PaperLib.Analysis.GeneralizedFrame.Defs
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame

import PaperLib.Analysis.GeneralizedFrame.Operators

/-!
# Fusion Frames: Orthogonal Direct Sums, Operators, Duality, Erasure, and G-Frame Bridges

Consolidated foundations of discrete and finite fusion frames over an `RCLike` scalar field `𝕜`:
* Orthogonal direct sums of finite frames, tight frames, linearly independent families, spanning
  families, and bases across pairwise orthogonal subspaces (`PaperLib.FiniteFrame`).
* Generalized-frame family `fusionGFamily`, Bessel fusion sequences, fusion frames, tight and
  Parseval fusion frames, fusion Riesz bases, orthonormal fusion bases, and exact generalized-frame
  bridges (`PaperLib.InnerProductSpace`).
* Continuous finite fusion frame operators `fusionOp`, Loewner-order characterizations, Parseval
  fusion frames from complete orthogonal decompositions, Casazza–Kutyniok local-to-global
  tightness duality, Casazza–Kutyniok–Li local erasure stability, and separation witnesses on
  `EuclideanSpace ℂ (Fin 2)` under standard Lean axioms.

## Main declarations

- `PaperLib.FiniteFrame`: `sigmaFamily`, `inner_coe_eq_inner_starProjection`,
  `sum_sigmaFamily_norm_inner_sq`, `sum_starProjection_eq_self`, `sum_starProjection_eq_id`,
  `sum_norm_starProjection_sq`, `hasBounds_sigmaFamily*`, `isFrame_sigmaFamily_iff`,
  `isTight_sigmaFamily_iff*`, `linearIndependent_sigmaFamily_iff`, `top_le_span_sigmaFamily_iff`,
  `span_range_sigmaFamily_eq_top_iff`, `isBasis_sigmaFamily_iff`, `basisOfOrthogonalSum`.
- `PaperLib.InnerProductSpace`: `fusionGFamily`, `IsBesselFusionSequenceWithBound`,
  `IsBesselFusionSequence`, `IsFusionFrameWithBounds`, `IsFusionFrame`,
  `IsTightFusionFrameWithBound`, `IsTightFusionFrame`, `IsParsevalFusionFrame`,
  `IsFusionRieszBasisWithBounds`, `IsFusionRieszBasis`, `IsOrthonormalFusionBasis`, g-frame
  bridges, `fusionOp`, Loewner characterizations, `weightedSigmaFamily`,
  `isTightFusionFrameWithBound_iff_isTight_weightedSigmaFamily`, `erasedSubspace`, local erasure
  theorems, and separation witnesses on `EuclideanSpace ℂ (Fin 2)`.

## References

* P. G. Casazza and G. Kutyniok, *Frames of subspaces*, Contemp. Math. **345** (2004), 87–113,
  `doi:10.1090/conm/345/06242`.
* P. G. Casazza, G. Kutyniok, and S. Li, *Fusion frames and distributed processing*,
  Appl. Comput. Harmon. Anal. **25** (2008), 114–132, `doi:10.1016/j.acha.2007.10.001`.
* D. Han and D. R. Larson, *Frames, bases and group representations*,
  Mem. Amer. Math. Soc. **147** (2000), `doi:10.1090/memo/0697`.
* S. F. D. Waldron, *An Introduction to Finite Tight Frames*, Springer New York, 2018,
  `doi:10.1007/978-0-8176-4815-2`.
* Lukas Köhldorfer, Peter Balazs, *On the relation of the frame-related operators of fusion
  frame systems*, arXiv:2303.15129 (2023) (CC BY 4.0). -/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

/-! ### Orthogonal direct sums of finite frames and bases -/

section OrthogonalDirectSum
open _root_.FiniteFrame

namespace PaperLib.FiniteFrame

section SigmaFamilyModule
variable {𝕜 E ι : Type*} {κ : ι → Type*} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]

/-- Ambient disjoint-union family `(Σ i, κ i) → E` sending `⟨i, k⟩` to `(Φ i k : E)`. -/
def sigmaFamily {W : ι → Submodule 𝕜 E} (Φ : ∀ i, κ i → W i) (p : Σ i, κ i) : E := (Φ p.1 p.2 : E)

/-- Definitional equation for `PaperLib.FiniteFrame.sigmaFamily`. -/
theorem sigmaFamily_def {W : ι → Submodule 𝕜 E} (Φ : ∀ i, κ i → W i) :
    sigmaFamily Φ = fun p : Σ i, κ i ↦ (Φ p.1 p.2 : E) := by rfl

/-- Pointwise evaluation `sigmaFamily Φ p = (Φ p.1 p.2 : E)`. -/
@[grind =] theorem sigmaFamily_apply {W : ι → Submodule 𝕜 E} (Φ : ∀ i, κ i → W i)
    (p : Σ i, κ i) : sigmaFamily Φ p = (Φ p.1 p.2 : E) := by rfl
end SigmaFamilyModule

section OrthogonalProjectionSum
variable {𝕜 E ι : Type*} {κ : ι → Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Inner-product localization `⟪(u : E), x⟫_𝕜 = ⟪(u : E), U.starProjection x⟫_𝕜` for `u : U`. -/
theorem inner_coe_eq_inner_starProjection {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    (u : U) (x : E) : ⟪(u : E), x⟫_𝕜 = ⟪(u : E), U.starProjection x⟫_𝕜 := by
  rw [← U.inner_orthogonalProjectionOnto_eq_of_mem_left u x, Submodule.coe_inner,
    Submodule.coe_orthogonalProjectionOnto_apply]

section SubspaceFamily
variable {W : ι → Submodule 𝕜 E}

section FiniteOrthogonalSum
variable [Fintype ι] [∀ i, (W i).HasOrthogonalProjection]

/-- Fiberwise localization of the analysis energy of `sigmaFamily Φ` via orthogonal projections. -/
theorem sum_sigmaFamily_norm_inner_sq [∀ i, Fintype (κ i)] (Φ : ∀ i, κ i → W i) (x : E) :
    ∑ p : Σ i, κ i, ‖⟪sigmaFamily Φ p, x⟫_𝕜‖ ^ 2 =
      ∑ i, ∑ k, ‖⟪Φ i k, (W i).orthogonalProjectionOnto x⟫_𝕜‖ ^ 2 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sigmaFamily_apply, ← (W i).inner_orthogonalProjectionOnto_eq_of_mem_left (Φ i k) x]

private lemma sum_starProjection_eq_of_mem_iSup
    (hW : Pairwise (Function.onFun Submodule.IsOrtho W)) {x : E} (hx : x ∈ ⨆ i, W i) :
    ∑ i, (W i).starProjection x = x := by
  induction hx using Submodule.iSup_induction' with
  | mem i u hu =>
    refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hij ↦ ?_).trans
      ((W i).starProjection_eq_self_iff.mpr hu)
    exact (W j).starProjection_apply_eq_zero_iff.mpr ((hW hij.symm).le hu)
  | zero => simp
  | add u v _ _ hu hv => simp [map_add, Finset.sum_add_distrib, hu, hv]

/-- Orthogonal resolution of the identity `∑ i, (W i).starProjection x = x` when `⨆ i, W i = ⊤`. -/
theorem sum_starProjection_eq_self (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) (x : E) : ∑ i, (W i).starProjection x = x :=
  sum_starProjection_eq_of_mem_iSup hW (htop.symm ▸ Submodule.mem_top)

/-- Operator form `∑ i, (W i).starProjection = ContinuousLinearMap.id 𝕜 E` when `⨆ i, W i = ⊤`. -/
theorem sum_starProjection_eq_id (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) : ∑ i, (W i).starProjection = ContinuousLinearMap.id 𝕜 E := by
  ext x; simp [sum_starProjection_eq_self hW htop x]

/-- Pythagorean identity `∑ i, ‖(W i).starProjection x‖ ^ 2 = ‖x‖ ^ 2` across `⨆ i, W i = ⊤`. -/
theorem sum_norm_starProjection_sq (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) (x : E) : ∑ i, ‖(W i).starProjection x‖ ^ 2 = ‖x‖ ^ 2 := by
  calc ∑ i, ‖(W i).starProjection x‖ ^ 2
      = ∑ i, RCLike.re ⟪(W i).starProjection x, x⟫_𝕜 := Finset.sum_congr rfl fun i _ ↦ by
          rw [(W i).re_inner_starProjection_eq_normSq x, ← Submodule.norm_coe,
            Submodule.coe_orthogonalProjectionOnto_apply]
    _ = RCLike.re ⟪∑ i, (W i).starProjection x, x⟫_𝕜 := by rw [sum_inner, map_sum]
    _ = ‖x‖ ^ 2 := by rw [sum_starProjection_eq_self hW htop x, inner_self_eq_norm_sq]

section FiniteLocalFamilies
variable [∀ i, Fintype (κ i)]

private lemma sum_sigmaFamily_coe_mem (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (Φ : ∀ i, κ i → W i) (i : ι) (u : W i) :
    ∑ p : Σ j, κ j, ‖⟪sigmaFamily Φ p, (u : E)⟫_𝕜‖ ^ 2 = ∑ k, ‖⟪Φ i k, u⟫_𝕜‖ ^ 2 := by
  rw [sum_sigmaFamily_norm_inner_sq]
  refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hij ↦ ?_).trans (by simp)
  have h0 := Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      ((hW hij.symm).le u.property)
  simp [h0]

/-- Quantitative frame bounds `(inf' univ A, sup' univ B)` for `sigmaFamily Φ` across an orthogonal
direct sum when `ι` is nonempty and each `Φ i` has frame bounds `(A i, B i)`. -/
theorem hasBounds_sigmaFamily [Nonempty ι] (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) {A B : ι → ℝ} {Φ : ∀ i, κ i → W i}
    (hΦ : ∀ i, HasBounds 𝕜 (A i) (B i) (Φ i)) :
    HasBounds 𝕜 (Finset.univ.inf' Finset.univ_nonempty A)
      (Finset.univ.sup' Finset.univ_nonempty B) (sigmaFamily Φ) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hAmin : 0 < Finset.univ.inf' Finset.univ_nonempty A :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hΦ i).pos_lower
  have hle := (Finset.inf'_le A (Finset.mem_univ i₀)).trans
    ((hΦ i₀).lower_le_upper.trans (Finset.le_sup' B (Finset.mem_univ i₀)))
  refine hasBounds_iff.mpr ⟨hAmin, hle, fun x ↦ ?_⟩
  rw [sum_sigmaFamily_norm_inner_sq, ← sum_norm_starProjection_sq hW htop x, Finset.mul_sum,
    Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_right (Finset.inf'_le A (Finset.mem_univ i)) (sq_nonneg _)).trans
        ((hΦ i).lower_bound ((W i).orthogonalProjectionOnto x)),
    Finset.sum_le_sum fun i _ ↦
      ((hΦ i).upper_bound ((W i).orthogonalProjectionOnto x)).trans
        (mul_le_mul_of_nonneg_right (Finset.le_sup' B (Finset.mem_univ i)) (sq_nonneg _))⟩

/-- Uniform `(A, B)`-bound characterization for `sigmaFamily Φ` across `⨆ i, W i = ⊤`. -/
theorem hasBounds_sigmaFamily_iff (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) {A B : ℝ} {Φ : ∀ i, κ i → W i} :
    HasBounds 𝕜 A B (sigmaFamily Φ) ↔ 0 < A ∧ A ≤ B ∧ ∀ i, HasBounds 𝕜 A B (Φ i) := by
  refine ⟨fun h ↦ ⟨h.pos_lower, h.lower_le_upper, fun i ↦ hasBounds_iff.mpr
    ⟨h.pos_lower, h.lower_le_upper, fun u ↦ ?_⟩⟩, fun ⟨hA, hAB, hΦ⟩ ↦ ?_⟩
  · have hbound :=
    (hasBounds_iff.mp h).2.2 (u : E); rwa [sum_sigmaFamily_coe_mem, Submodule.norm_coe] at hbound
  · refine hasBounds_iff.mpr ⟨hA, hAB, fun x ↦ ?_⟩
    rw [sum_sigmaFamily_norm_inner_sq, ← sum_norm_starProjection_sq hW htop x, Finset.mul_sum,
      Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ ↦ (hΦ i).lower_bound ((W i).orthogonalProjectionOnto x),
      Finset.sum_le_sum fun i _ ↦ (hΦ i).upper_bound ((W i).orthogonalProjectionOnto x)⟩

/-- Over nonempty `ι`, `sigmaFamily Φ` has bounds `(A, B)` iff each `Φ i` has bounds `(A, B)`. -/
theorem hasBounds_sigmaFamily_iff_of_nonempty [Nonempty ι]
    (hW : Pairwise (Function.onFun Submodule.IsOrtho W)) (htop : ⨆ i, W i = ⊤) {A B : ℝ}
    {Φ : ∀ i, κ i → W i} : HasBounds 𝕜 A B (sigmaFamily Φ) ↔ ∀ i, HasBounds 𝕜 A B (Φ i) := by
  rw [hasBounds_sigmaFamily_iff hW htop]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨(h i₀).pos_lower, (h i₀).lower_le_upper, h⟩⟩

/-- Across `⨆ i, W i = ⊤`, `sigmaFamily Φ` is a frame for `E` iff each `Φ i` is for `W i`. -/
theorem isFrame_sigmaFamily_iff (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) {Φ : ∀ i, κ i → W i} :
    IsFrame 𝕜 (sigmaFamily Φ) ↔ ∀ i, IsFrame 𝕜 (Φ i) := by
  refine ⟨fun ⟨A, B, hAB⟩ i ↦ ((hasBounds_sigmaFamily_iff hW htop).mp hAB).2.2 i |>.isFrame,
    fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨1, 1, hasBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩⟩
    simp [(sum_starProjection_eq_self hW htop x).symm.trans
      (Finset.sum_eq_zero fun i _ ↦ hEmpty.elim i)]
  · choose A B hAB using h; exact (hasBounds_sigmaFamily hW htop hAB).isFrame

/-- Across `⨆ i, W i = ⊤`, `sigmaFamily Φ` is `A`-tight iff `0 < A` and each `Φ i` is `A`-tight. -/
theorem isTight_sigmaFamily_iff (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) {A : ℝ} {Φ : ∀ i, κ i → W i} :
    IsTight 𝕜 A (sigmaFamily Φ) ↔ 0 < A ∧ ∀ i, IsTight 𝕜 A (Φ i) := by
  simp_rw [isTight_iff_hasBounds_self, hasBounds_sigmaFamily_iff hW htop]
  exact ⟨fun ⟨hA, _, h⟩ ↦ ⟨hA, h⟩, fun ⟨hA, h⟩ ↦ ⟨hA, le_rfl, h⟩⟩

/-- When `ι` is nonempty, `sigmaFamily Φ` is `A`-tight iff each `Φ i` is `A`-tight. -/
theorem isTight_sigmaFamily_iff_of_nonempty [Nonempty ι]
    (hW : Pairwise (Function.onFun Submodule.IsOrtho W)) (htop : ⨆ i, W i = ⊤) {A : ℝ}
    {Φ : ∀ i, κ i → W i} : IsTight 𝕜 A (sigmaFamily Φ) ↔ ∀ i, IsTight 𝕜 A (Φ i) := by
  rw [isTight_sigmaFamily_iff hW htop]; obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(h i₀).pos, h⟩⟩
end FiniteLocalFamilies
end FiniteOrthogonalSum

/-- Across pairwise orthogonal `W`, `sigmaFamily Φ` is linearly independent iff each `Φ i` is. -/
theorem linearIndependent_sigmaFamily_iff (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    {Φ : ∀ i, κ i → W i} :
    LinearIndependent 𝕜 (sigmaFamily Φ) ↔ ∀ i, LinearIndependent 𝕜 (Φ i) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hcomp : LinearIndependent 𝕜 ((W i).subtype ∘ Φ i) :=
      h.comp (Sigma.mk i) fun _ _ heq ↦ eq_of_heq (Sigma.mk.inj heq).2
    rwa [LinearMap.linearIndependent_iff (W i).subtype (Submodule.ker_subtype (W i))] at hcomp
  · have hindep : iSupIndep W := (OrthogonalFamily.of_pairwise hW).independent
    refine linearIndependent_iUnion_finite
      (fun j ↦ (LinearMap.linearIndependent_iff (W j).subtype (Submodule.ker_subtype (W j))).mpr
        (h j)) fun i t _ hit ↦ ?_
    exact (hindep i).mono (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact (Φ i k).property))
      (iSup₂_le fun j hjt ↦ le_iSup₂_of_le j (fun (hji : j = i) ↦ hit (hji ▸ hjt))
        (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact (Φ j k).property)))

private lemma span_range_sigmaFamily_eq (Φ : ∀ i, κ i → W i) :
    Submodule.span 𝕜 (Set.range (sigmaFamily Φ)) =
      ⨆ i, Submodule.map (W i).subtype (Submodule.span 𝕜 (Set.range (Φ i))) := by
  have hrng : Set.range (sigmaFamily Φ) = ⋃ i, (W i).subtype '' Set.range (Φ i) := by
    ext x; simp [sigmaFamily_apply]
  rw [hrng, Submodule.span_iUnion]; exact iSup_congr fun i ↦ (Submodule.map_span _ _).symm

/-- Across pairwise orthogonal `(W i)` with `⨆ i, W i = ⊤`, `sigmaFamily Φ` spans `E` iff each
`Φ i` spans `W i`. -/
theorem top_le_span_sigmaFamily_iff (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) {Φ : ∀ i, κ i → W i} : ⊤ ≤ Submodule.span 𝕜 (Set.range (sigmaFamily Φ)) ↔
      ∀ i, ⊤ ≤ Submodule.span 𝕜 (Set.range (Φ i)) := by
  classical
  rw [span_range_sigmaFamily_eq]
  set M : ι → Submodule 𝕜 E :=
    fun i ↦ Submodule.map (W i).subtype (Submodule.span 𝕜 (Set.range (Φ i)))
  refine ⟨fun h i u _ ↦ ?_, fun h ↦ htop ▸ iSup_mono fun i x hx ↦
    Submodule.mem_map.mpr ⟨⟨x, hx⟩, h i Submodule.mem_top, rfl⟩⟩
  obtain ⟨f, hfM, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp M (u : E)).mp
    (h Submodule.mem_top)
  have hfW : ∀ j, f j ∈ W j := fun j ↦ (W j).map_subtype_le _ (hfM j)
  let s : Finset ι := insert i f.support
  have hs_eq : ∑ j ∈ s, f j = (u : E) := by
    rw [← hsum, Finsupp.sum]; exact (Finset.sum_subset (Finset.subset_insert _ _) fun j _ hj ↦
      Finsupp.notMem_support_iff.mp hj).symm
  have herase : ∑ j ∈ s.erase i, f j = (u : E) - f i :=
    eq_sub_of_add_eq' ((Finset.add_sum_erase s f (Finset.mem_insert_self i _)).trans hs_eq)
  have hself : ⟪(u : E) - f i, (u : E) - f i⟫_𝕜 = 0 := by
    nth_rw 2 [← herase]; rw [inner_sum]; exact Finset.sum_eq_zero fun j hj ↦
      (hW (Finset.ne_of_mem_erase hj).symm).inner_eq ((W i).sub_mem u.property (hfW i)) (hfW j)
  rcases Submodule.mem_map.mp ((sub_eq_zero.mp (inner_self_eq_zero.mp hself)) ▸ hfM i) with
    ⟨v, hv, hveq⟩; exact Subtype.ext hveq ▸ hv

/-- Equality-form spanning equivalence for `sigmaFamily Φ` across `⨆ i, W i = ⊤`. -/
theorem span_range_sigmaFamily_eq_top_iff (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) {Φ : ∀ i, κ i → W i} : Submodule.span 𝕜 (Set.range (sigmaFamily Φ)) = ⊤ ↔
      ∀ i, Submodule.span 𝕜 (Set.range (Φ i)) = ⊤ := by
  simp_rw [← top_le_iff]; exact top_le_span_sigmaFamily_iff hW htop

private lemma exists_basis_iff_linearIndependent_and_top_le_span {α M : Type*}
    [AddCommMonoid M] [Module 𝕜 M] (v : α → M) : (∃ b : Module.Basis α 𝕜 M, ⇑b = v) ↔
      LinearIndependent 𝕜 v ∧ ⊤ ≤ Submodule.span 𝕜 (Set.range v) :=
  ⟨fun ⟨b, hb⟩ ↦ hb ▸ ⟨b.linearIndependent, b.span_eq.ge⟩,
    fun ⟨hli, hsp⟩ ↦ ⟨Module.Basis.mk hli hsp, Module.Basis.coe_mk hli hsp⟩⟩

/-- Across pairwise orthogonal `(W i)` with `⨆ i, W i = ⊤`, `sigmaFamily Φ` is a `𝕜`-basis of `E`
iff each `Φ i` is a `𝕜`-basis of `W i`. -/
theorem isBasis_sigmaFamily_iff (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) {Φ : ∀ i, κ i → W i} :
    (∃ b : Module.Basis (Σ i, κ i) 𝕜 E, ⇑b = sigmaFamily Φ) ↔
      ∀ i, ∃ b : Module.Basis (κ i) 𝕜 (W i), ⇑b = Φ i := by
  simp_rw [exists_basis_iff_linearIndependent_and_top_le_span, forall_and]
  rw [linearIndependent_sigmaFamily_iff hW, top_le_span_sigmaFamily_iff hW htop]

/-- Bundled `Module.Basis` of `E` assembled from bases `b i` on `W i` across `⨆ i, W i = ⊤`. -/
noncomputable def basisOfOrthogonalSum (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) (b : ∀ i, Module.Basis (κ i) 𝕜 (W i)) : Module.Basis (Σ i, κ i) 𝕜 E :=
  Module.Basis.mk ((linearIndependent_sigmaFamily_iff hW).mpr fun i ↦ (b i).linearIndependent)
    ((top_le_span_sigmaFamily_iff hW htop).mpr fun i ↦ (b i).span_eq.ge)

/-- Definitional equation for `PaperLib.FiniteFrame.basisOfOrthogonalSum`. -/
theorem basisOfOrthogonalSum_def (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) (b : ∀ i, Module.Basis (κ i) 𝕜 (W i)) :
    basisOfOrthogonalSum hW htop b = Module.Basis.mk
      ((linearIndependent_sigmaFamily_iff hW).mpr fun i ↦ (b i).linearIndependent)
      ((top_le_span_sigmaFamily_iff hW htop).mpr fun i ↦ (b i).span_eq.ge) := by rfl

/-- Underlying family coercion of `PaperLib.FiniteFrame.basisOfOrthogonalSum`. -/
@[simp, grind =] theorem coe_basisOfOrthogonalSum
    (hW : Pairwise (Function.onFun Submodule.IsOrtho W)) (htop : ⨆ i, W i = ⊤)
    (b : ∀ i, Module.Basis (κ i) 𝕜 (W i)) :
    ⇑(basisOfOrthogonalSum hW htop b) = sigmaFamily (fun i ↦ b i) := Module.Basis.coe_mk _ _

/-- Pointwise evaluation of `PaperLib.FiniteFrame.basisOfOrthogonalSum`. -/
theorem basisOfOrthogonalSum_apply (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) (b : ∀ i, Module.Basis (κ i) 𝕜 (W i)) (p : Σ i, κ i) :
    basisOfOrthogonalSum hW htop b p = (b p.1 p.2 : E) := by
  rw [coe_basisOfOrthogonalSum, sigmaFamily_apply]
end SubspaceFamily
end OrthogonalProjectionSum

end PaperLib.FiniteFrame
end OrthogonalDirectSum

/-! ### Fusion g-family, fusion predicates, and generalized-frame bridges -/

section FusionFrameCore
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

section FusionGFamily
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The g-family `i ↦ (v i : 𝕜) • (V i).orthogonalProjectionOnto` associated with a weighted
family of orthoprojectable subspaces `(V i, v i)` of `H`. -/
noncomputable def fusionGFamily (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) (i : ι) : H →L[𝕜] V i := (v i : 𝕜) • (V i).orthogonalProjectionOnto

/-- Definitional equation for `PaperLib.InnerProductSpace.fusionGFamily`. -/
theorem fusionGFamily_def (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) (i : ι) : fusionGFamily V v i = (v i : 𝕜) • (V i).orthogonalProjectionOnto := by rfl

/-- Pointwise evaluation `fusionGFamily V v i f = (v i : 𝕜) • (V i).orthogonalProjectionOnto f`. -/
@[grind =] theorem fusionGFamily_apply (V : ι → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : ι → ℝ) (i : ι) (f : H) :
    fusionGFamily V v i f = (v i : 𝕜) • (V i).orthogonalProjectionOnto f := by rfl

/-- Squared-norm identity `‖fusionGFamily V v i f‖ ^ 2 = v i ^ 2 * ‖(V i).starProjection f‖ ^ 2`. -/
theorem norm_fusionGFamily_apply_sq (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) (i : ι) (f : H) :
    ‖fusionGFamily V v i f‖ ^ 2 = v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 := by
  rw [fusionGFamily_apply, norm_smul, mul_pow, RCLike.norm_ofReal, sq_abs]; rfl

/-- Adjoint action `(fusionGFamily V v i).adjoint g = (v i : 𝕜) • (g : H)`. -/
@[simp, grind =] theorem adjoint_fusionGFamily_apply [CompleteSpace H] (V : ι → Submodule 𝕜 H)
    [∀ i, CompleteSpace (V i)] (v : ι → ℝ) (i : ι) (g : V i) :
    (fusionGFamily V v i).adjoint g = (v i : 𝕜) • (g : H) := by
  rw [fusionGFamily_def, map_smulₛₗ, starRingEnd_apply, RCLike.star_def, RCLike.conj_ofReal,
    Submodule.adjoint_orthogonalProjectionOnto]; rfl
end FusionGFamily

/-! ### Fusion frame, Bessel, Riesz basis, and orthonormal fusion basis predicates -/

section FusionPredicates
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section OrthoprojectablePredicates
variable {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {A B A' B' : ℝ}

/-- A weighted family `(V i, v i)` of orthoprojectable subspaces is a `B`-Bessel fusion sequence
if `∀ i, 0 < v i`, `0 ≤ B`, and `i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2` sums to at most
`B * ‖f‖ ^ 2` for every `f : H`. -/
def IsBesselFusionSequenceWithBound (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) (B : ℝ) : Prop := (∀ i, 0 < v i) ∧ 0 ≤ B ∧ ∀ f : H,
    Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
      (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `PaperLib.InnerProductSpace.IsBesselFusionSequenceWithBound`. -/
theorem isBesselFusionSequenceWithBound_def (V : ι → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : ι → ℝ) (B : ℝ) :
    IsBesselFusionSequenceWithBound V v B = ((∀ i, 0 < v i) ∧ 0 ≤ B ∧ ∀ f : H,
      Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
        (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsBesselFusionSequenceWithBound`. -/
@[grind =] theorem isBesselFusionSequenceWithBound_iff :
    IsBesselFusionSequenceWithBound V v B ↔ (∀ i, 0 < v i) ∧ 0 ≤ B ∧ ∀ f : H,
      Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
        (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by rfl

/-- Finite-sum characterization of `IsBesselFusionSequenceWithBound` when `[Fintype ι]`. -/
theorem isBesselFusionSequenceWithBound_fintype_iff [Fintype ι] :
    IsBesselFusionSequenceWithBound V v B ↔ (∀ i, 0 < v i) ∧ 0 ≤ B ∧
      ∀ f : H, ∑ i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
  simp only [isBesselFusionSequenceWithBound_iff, tsum_fintype, Summable.of_finite, true_and]

/-- Positivity of the weights `v i` of a Bessel fusion sequence. -/
theorem IsBesselFusionSequenceWithBound.weight_pos (hV : IsBesselFusionSequenceWithBound V v B)
    (i : ι) : 0 < v i := hV.1 i

/-- Nonnegativity of the Bessel fusion bound `B`. -/
theorem IsBesselFusionSequenceWithBound.nonneg (hV : IsBesselFusionSequenceWithBound V v B) :
    0 ≤ B := hV.2.1

/-- Summability of `i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2` for a Bessel fusion sequence. -/
theorem IsBesselFusionSequenceWithBound.summable (hV : IsBesselFusionSequenceWithBound V v B)
    (f : H) : Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := (hV.2.2 f).1

/-- Upper Bessel fusion bound `(∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2`. -/
theorem IsBesselFusionSequenceWithBound.tsum_le (hV : IsBesselFusionSequenceWithBound V v B)
    (f : H) : (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := (hV.2.2 f).2

/-- Monotonicity of the Bessel fusion bound `B`. -/
theorem IsBesselFusionSequenceWithBound.mono
    (hV : IsBesselFusionSequenceWithBound V v B) (hBB' : B ≤ B') :
    IsBesselFusionSequenceWithBound V v B' :=
  ⟨hV.weight_pos, hV.nonneg.trans hBB', fun f ↦
    ⟨hV.summable f, (hV.tsum_le f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

/-- `(V, v)` is a Bessel fusion sequence if it admits some Bessel fusion bound `B`. -/
def IsBesselFusionSequence (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) : Prop := ∃ B, IsBesselFusionSequenceWithBound V v B

/-- Definitional equation for `PaperLib.InnerProductSpace.IsBesselFusionSequence`. -/
theorem isBesselFusionSequence_def (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) : IsBesselFusionSequence V v = ∃ B, IsBesselFusionSequenceWithBound V v B := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsBesselFusionSequence`. -/
@[grind =] theorem isBesselFusionSequence_iff :
    IsBesselFusionSequence V v ↔ ∃ B, IsBesselFusionSequenceWithBound V v B := by rfl

/-- Any `B`-Bessel fusion sequence is a Bessel fusion sequence. -/
theorem IsBesselFusionSequenceWithBound.isBesselFusionSequence
    (hV : IsBesselFusionSequenceWithBound V v B) : IsBesselFusionSequence V v := ⟨B, hV⟩

/-- Positivity of the weights of a Bessel fusion sequence. -/
theorem IsBesselFusionSequence.weight_pos (hV : IsBesselFusionSequence V v) (i : ι) : 0 < v i :=
  let ⟨_, hB⟩ := hV; hB.weight_pos i

/-- Summability of `i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2` for a Bessel fusion sequence. -/
theorem IsBesselFusionSequence.summable (hV : IsBesselFusionSequence V v) (f : H) :
    Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := let ⟨_, hB⟩ := hV; hB.summable f

/-- A weighted family `(V i, v i)` of orthoprojectable subspaces is an `(A, B)`-fusion frame if
`∀ i, 0 < v i`, `0 < A ≤ B`, and `i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2` is summable with
sum in `[A * ‖f‖ ^ 2, B * ‖f‖ ^ 2]` for every `f : H`. -/
def IsFusionFrameWithBounds (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) (A B : ℝ) : Prop := (∀ i, 0 < v i) ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
    Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
        (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `PaperLib.InnerProductSpace.IsFusionFrameWithBounds`. -/
theorem isFusionFrameWithBounds_def (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) (A B : ℝ) :
    IsFusionFrameWithBounds V v A B = ((∀ i, 0 < v i) ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
      Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
        A * ‖f‖ ^ 2 ≤ (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
          (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsFusionFrameWithBounds`. -/
@[grind =] theorem isFusionFrameWithBounds_iff :
    IsFusionFrameWithBounds V v A B ↔ (∀ i, 0 < v i) ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
      Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
        A * ‖f‖ ^ 2 ≤ (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ∧
          (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by rfl

/-- Finite-sum characterization of `IsFusionFrameWithBounds` when `[Fintype ι]`. -/
theorem isFusionFrameWithBounds_fintype_iff [Fintype ι] :
    IsFusionFrameWithBounds V v A B ↔ (∀ i, 0 < v i) ∧ 0 < A ∧ A ≤ B ∧ ∀ f : H,
      A * ‖f‖ ^ 2 ≤ ∑ i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 ∧
        ∑ i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
  simp only [isFusionFrameWithBounds_iff, tsum_fintype, Summable.of_finite, true_and]

/-- Finite-sum characterization of `IsFusionFrameWithBounds V 1 A B` when `[Fintype ι]`. -/
theorem isFusionFrameWithBounds_one_fintype_iff [Fintype ι] :
    IsFusionFrameWithBounds V 1 A B ↔ 0 < A ∧ A ≤ B ∧ ∀ f : H,
      A * ‖f‖ ^ 2 ≤ ∑ i, ‖(V i).starProjection f‖ ^ 2 ∧
        ∑ i, ‖(V i).starProjection f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
  simp only [isFusionFrameWithBounds_fintype_iff, Pi.one_apply, one_pow, one_mul,
    zero_lt_one, implies_true, true_and]

/-- Positivity of the weights `v i` of a fusion frame. -/
theorem IsFusionFrameWithBounds.weight_pos (hV : IsFusionFrameWithBounds V v A B) (i : ι) :
    0 < v i := hV.1 i

/-- Positivity of the lower fusion frame bound `A`. -/
theorem IsFusionFrameWithBounds.lower_pos (hV : IsFusionFrameWithBounds V v A B) : 0 < A := hV.2.1

/-- Ordering `A ≤ B` between the lower and upper fusion frame bounds. -/
theorem IsFusionFrameWithBounds.le (hV : IsFusionFrameWithBounds V v A B) : A ≤ B := hV.2.2.1

/-- Positivity of the upper fusion frame bound `B`. -/
theorem IsFusionFrameWithBounds.upper_pos (hV : IsFusionFrameWithBounds V v A B) : 0 < B :=
    hV.lower_pos.trans_le hV.le

/-- Summability of `i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2` for a fusion frame. -/
theorem IsFusionFrameWithBounds.summable (hV : IsFusionFrameWithBounds V v A B) (f : H) :
    Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := (hV.2.2.2 f).1

/-- Lower fusion frame inequality `A * ‖f‖ ^ 2 ≤ ∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2`. -/
theorem IsFusionFrameWithBounds.lower_le (hV : IsFusionFrameWithBounds V v A B) (f : H) :
    A * ‖f‖ ^ 2 ≤ ∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 := (hV.2.2.2 f).2.1

/-- Upper fusion frame inequality `(∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2`. -/
theorem IsFusionFrameWithBounds.le_upper (hV : IsFusionFrameWithBounds V v A B) (f : H) :
    (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := (hV.2.2.2 f).2.2

/-- Every `(A, B)`-fusion frame is a `B`-Bessel fusion sequence. -/
theorem IsFusionFrameWithBounds.isBesselFusionSequenceWithBound
    (hV : IsFusionFrameWithBounds V v A B) : IsBesselFusionSequenceWithBound V v B :=
  ⟨hV.weight_pos, hV.upper_pos.le, fun f ↦ ⟨hV.summable f, hV.le_upper f⟩⟩

/-- Every `(A, B)`-fusion frame is a Bessel fusion sequence. -/
theorem IsFusionFrameWithBounds.isBesselFusionSequence (hV : IsFusionFrameWithBounds V v A B) :
    IsBesselFusionSequence V v := hV.isBesselFusionSequenceWithBound.isBesselFusionSequence

/-- Widening the bounds of an `(A, B)`-fusion frame to `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsFusionFrameWithBounds.mono (hV : IsFusionFrameWithBounds V v A B) (hA' : 0 < A')
    (hAA' : A' ≤ A) (hBB' : B ≤ B') : IsFusionFrameWithBounds V v A' B' :=
  ⟨hV.weight_pos, hA', hAA'.trans (hV.le.trans hBB'), fun f ↦
    ⟨hV.summable f,
      (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖f‖)).trans (hV.lower_le f),
      (hV.le_upper f).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖f‖))⟩⟩

/-- `(V, v)` is a fusion frame if it admits positive fusion frame bounds `0 < A ≤ B`. -/
def IsFusionFrame (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection] (v : ι → ℝ) : Prop :=
  ∃ A B, IsFusionFrameWithBounds V v A B

/-- Definitional equation for `PaperLib.InnerProductSpace.IsFusionFrame`. -/
theorem isFusionFrame_def (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) : IsFusionFrame V v = ∃ A B, IsFusionFrameWithBounds V v A B := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsFusionFrame`. -/
@[grind =] theorem isFusionFrame_iff :
    IsFusionFrame V v ↔ ∃ A B, IsFusionFrameWithBounds V v A B := by rfl

/-- Every `(A, B)`-fusion frame is a fusion frame. -/
theorem IsFusionFrameWithBounds.isFusionFrame (hV : IsFusionFrameWithBounds V v A B) :
    IsFusionFrame V v := ⟨A, B, hV⟩

/-- Positivity of the weights of a fusion frame. -/
theorem IsFusionFrame.weight_pos (hV : IsFusionFrame V v) (i : ι) : 0 < v i :=
  let ⟨_, _, hAB⟩ := hV; hAB.weight_pos i

/-- Every fusion frame is a Bessel fusion sequence. -/
theorem IsFusionFrame.isBesselFusionSequence (hV : IsFusionFrame V v) :
    IsBesselFusionSequence V v := let ⟨_, _, hAB⟩ := hV; hAB.isBesselFusionSequence

/-- An `A`-tight fusion frame is an `(A, A)`-fusion frame. -/
def IsTightFusionFrameWithBound (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) (A : ℝ) : Prop := IsFusionFrameWithBounds V v A A

/-- Definitional equation for `PaperLib.InnerProductSpace.IsTightFusionFrameWithBound`. -/
theorem isTightFusionFrameWithBound_def (V : ι → Submodule 𝕜 H)
    [∀ i, (V i).HasOrthogonalProjection] (v : ι → ℝ) (A : ℝ) :
    IsTightFusionFrameWithBound V v A = IsFusionFrameWithBounds V v A A := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsTightFusionFrameWithBound`. -/
@[grind =] theorem isTightFusionFrameWithBound_iff :
    IsTightFusionFrameWithBound V v A ↔ IsFusionFrameWithBounds V v A A := by rfl

/-- Finite-sum characterization of `IsTightFusionFrameWithBound` when `[Fintype ι]`. -/
theorem isTightFusionFrameWithBound_fintype_iff [Fintype ι] :
    IsTightFusionFrameWithBound V v A ↔ (∀ i, 0 < v i) ∧ 0 < A ∧
      ∀ f : H, ∑ i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 = A * ‖f‖ ^ 2 := by
  rw [isTightFusionFrameWithBound_iff, isFusionFrameWithBounds_fintype_iff]
  refine ⟨fun ⟨hv, hA, _, hbd⟩ ↦ ⟨hv, hA, fun f ↦ le_antisymm (hbd f).2 (hbd f).1⟩,
    fun ⟨hv, hA, heq⟩ ↦ ⟨hv, hA, le_rfl, fun f ↦ ⟨(heq f).ge, (heq f).le⟩⟩⟩

/-- Finite-sum characterization of unweighted `IsTightFusionFrameWithBound V 1 A` when
`[Fintype ι]`. -/
theorem isTightFusionFrameWithBound_one_fintype_iff [Fintype ι] :
    IsTightFusionFrameWithBound V 1 A ↔
    0 < A ∧ ∀ f : H, ∑ i, ‖(V i).starProjection f‖ ^ 2 = A * ‖f‖ ^ 2 := by
  simp only [isTightFusionFrameWithBound_fintype_iff, Pi.one_apply, one_pow, one_mul,
    zero_lt_one, implies_true, true_and]

/-- Positivity of the tight fusion frame bound `A`. -/
theorem IsTightFusionFrameWithBound.pos (hV : IsTightFusionFrameWithBound V v A) : 0 < A :=
  IsFusionFrameWithBounds.lower_pos hV

/-- Positivity of the weights `v i` of an `A`-tight fusion frame. -/
theorem IsTightFusionFrameWithBound.weight_pos (hV : IsTightFusionFrameWithBound V v A)
    (i : ι) : 0 < v i := IsFusionFrameWithBounds.weight_pos hV i

/-- Exact energy identity `(∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) = A * ‖f‖ ^ 2`. -/
theorem IsTightFusionFrameWithBound.tsum_eq (hV : IsTightFusionFrameWithBound V v A) (f : H) :
    (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) = A * ‖f‖ ^ 2 :=
  le_antisymm (hV.le_upper f) (hV.lower_le f)

/-- Every `A`-tight fusion frame has equal fusion frame bounds `(A, A)`. -/
theorem IsTightFusionFrameWithBound.isFusionFrameWithBounds
    (hV : IsTightFusionFrameWithBound V v A) : IsFusionFrameWithBounds V v A A := hV

/-- Every `A`-tight fusion frame is a fusion frame. -/
theorem IsTightFusionFrameWithBound.isFusionFrame (hV : IsTightFusionFrameWithBound V v A) :
    IsFusionFrame V v := IsFusionFrameWithBounds.isFusionFrame hV

/-- A weighted family `(V i, v i)` is a tight fusion frame if it is `A`-tight for some `A > 0`. -/
def IsTightFusionFrame (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) : Prop := ∃ A, IsTightFusionFrameWithBound V v A

/-- Definitional equation for `PaperLib.InnerProductSpace.IsTightFusionFrame`. -/
theorem isTightFusionFrame_def (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) : IsTightFusionFrame V v = ∃ A, IsTightFusionFrameWithBound V v A := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsTightFusionFrame`. -/
@[grind =] theorem isTightFusionFrame_iff :
    IsTightFusionFrame V v ↔ ∃ A, IsTightFusionFrameWithBound V v A := by rfl

/-- Every `A`-tight fusion frame is a tight fusion frame. -/
theorem IsTightFusionFrameWithBound.isTightFusionFrame (hV : IsTightFusionFrameWithBound V v A) :
    IsTightFusionFrame V v := ⟨A, hV⟩

/-- Every tight fusion frame is a fusion frame. -/
theorem IsTightFusionFrame.isFusionFrame (hV : IsTightFusionFrame V v) : IsFusionFrame V v :=
  let ⟨_, hA⟩ := hV; hA.isFusionFrame

/-- A Parseval fusion frame is a `(1, 1)`-fusion frame. -/
def IsParsevalFusionFrame (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) : Prop := IsFusionFrameWithBounds V v 1 1

/-- Definitional equation for `PaperLib.InnerProductSpace.IsParsevalFusionFrame`. -/
theorem isParsevalFusionFrame_def (V : ι → Submodule 𝕜 H) [∀ i, (V i).HasOrthogonalProjection]
    (v : ι → ℝ) : IsParsevalFusionFrame V v = IsFusionFrameWithBounds V v 1 1 := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsParsevalFusionFrame`. -/
@[grind =] theorem isParsevalFusionFrame_iff :
    IsParsevalFusionFrame V v ↔ IsFusionFrameWithBounds V v 1 1 := by rfl

/-- Characterization of `IsParsevalFusionFrame` as `1`-tight fusion frame. -/
theorem isParsevalFusionFrame_iff_isTightFusionFrameWithBound_one : IsParsevalFusionFrame V v ↔
    IsTightFusionFrameWithBound V v 1 := by rfl

/-- Finite-sum characterization of `IsParsevalFusionFrame` when `[Fintype ι]`. -/
theorem isParsevalFusionFrame_fintype_iff [Fintype ι] :
    IsParsevalFusionFrame V v ↔ (∀ i, 0 < v i) ∧
      ∀ f : H, ∑ i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [isParsevalFusionFrame_iff_isTightFusionFrameWithBound_one,
    isTightFusionFrameWithBound_fintype_iff]
  simp [zero_lt_one]

/-- Finite-sum characterization of unweighted `IsParsevalFusionFrame V 1` when `[Fintype ι]`. -/
theorem isParsevalFusionFrame_one_fintype_iff [Fintype ι] : IsParsevalFusionFrame V 1 ↔
    ∀ f : H, ∑ i, ‖(V i).starProjection f‖ ^ 2 = ‖f‖ ^ 2 := by
  simp only [isParsevalFusionFrame_fintype_iff, Pi.one_apply, one_pow, one_mul,
    zero_lt_one, implies_true, true_and]

/-- Positivity of the weights `v i` of a Parseval fusion frame. -/
theorem IsParsevalFusionFrame.weight_pos (hV : IsParsevalFusionFrame V v) (i : ι) : 0 < v i :=
  IsFusionFrameWithBounds.weight_pos hV i

/-- Parseval energy identity `(∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) = ‖f‖ ^ 2`. -/
theorem IsParsevalFusionFrame.tsum_eq (hV : IsParsevalFusionFrame V v) (f : H) :
    (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) = ‖f‖ ^ 2 := by
  simpa using IsTightFusionFrameWithBound.tsum_eq hV f

/-- Every Parseval fusion frame has fusion frame bounds `(1, 1)`. -/
theorem IsParsevalFusionFrame.isFusionFrameWithBounds (hV : IsParsevalFusionFrame V v) :
    IsFusionFrameWithBounds V v 1 1 := hV

/-- Every Parseval fusion frame is a `1`-tight fusion frame. -/
theorem IsParsevalFusionFrame.isTightFusionFrameWithBound (hV : IsParsevalFusionFrame V v) :
    IsTightFusionFrameWithBound V v 1 := hV

/-- Every Parseval fusion frame is a tight fusion frame. -/
theorem IsParsevalFusionFrame.isTightFusionFrame (hV : IsParsevalFusionFrame V v) :
    IsTightFusionFrame V v := ⟨1, hV⟩

/-- Every Parseval fusion frame is a fusion frame. -/
theorem IsParsevalFusionFrame.isFusionFrame (hV : IsParsevalFusionFrame V v) : IsFusionFrame V v :=
  IsFusionFrameWithBounds.isFusionFrame hV
end OrthoprojectablePredicates

section FusionRieszBasisPredicates
variable {V : ι → Submodule 𝕜 H} {v : ι → ℝ} {α β : ℝ}

/-- A weighted family `(V i, v i)` is an `(α, β)`-fusion Riesz basis if `∀ i, 0 < v i`,
`(⨆ i, V i).topologicalClosure = ⊤`, `0 < α ≤ β`, and finite synthesis sums satisfy two-sided
`ℓ²`-norm bounds with constants `α, β`. -/
def IsFusionRieszBasisWithBounds (V : ι → Submodule 𝕜 H) (v : ι → ℝ) (α β : ℝ) : Prop :=
  (∀ i, 0 < v i) ∧ (⨆ i, V i).topologicalClosure = ⊤ ∧ 0 < α ∧ α ≤ β ∧
    ∀ (s : Finset ι) (f : ∀ i, V i),
      α * (∑ j ∈ s, ‖(f j : H)‖ ^ 2) ≤ ‖∑ j ∈ s, (v j : 𝕜) • (f j : H)‖ ^ 2 ∧
        ‖∑ j ∈ s, (v j : 𝕜) • (f j : H)‖ ^ 2 ≤ β * (∑ j ∈ s, ‖(f j : H)‖ ^ 2)

/-- Definitional equation for `PaperLib.InnerProductSpace.IsFusionRieszBasisWithBounds`. -/
theorem isFusionRieszBasisWithBounds_def (V : ι → Submodule 𝕜 H) (v : ι → ℝ) (α β : ℝ) :
    IsFusionRieszBasisWithBounds V v α β =
      ((∀ i, 0 < v i) ∧ (⨆ i, V i).topologicalClosure = ⊤ ∧ 0 < α ∧ α ≤ β ∧
        ∀ (s : Finset ι) (f : ∀ i, V i),
          α * (∑ j ∈ s, ‖(f j : H)‖ ^ 2) ≤ ‖∑ j ∈ s, (v j : 𝕜) • (f j : H)‖ ^ 2 ∧
            ‖∑ j ∈ s, (v j : 𝕜) • (f j : H)‖ ^ 2 ≤ β * (∑ j ∈ s, ‖(f j : H)‖ ^ 2)) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsFusionRieszBasisWithBounds`. -/
@[grind =] theorem isFusionRieszBasisWithBounds_iff : IsFusionRieszBasisWithBounds V v α β ↔
      (∀ i, 0 < v i) ∧ (⨆ i, V i).topologicalClosure = ⊤ ∧ 0 < α ∧ α ≤ β ∧
        ∀ (s : Finset ι) (f : ∀ i, V i),
          α * (∑ j ∈ s, ‖(f j : H)‖ ^ 2) ≤ ‖∑ j ∈ s, (v j : 𝕜) • (f j : H)‖ ^ 2 ∧
            ‖∑ j ∈ s, (v j : 𝕜) • (f j : H)‖ ^ 2 ≤ β * (∑ j ∈ s, ‖(f j : H)‖ ^ 2) := by rfl

/-- Positivity of the weights of a fusion Riesz basis. -/
theorem IsFusionRieszBasisWithBounds.weight_pos (hV : IsFusionRieszBasisWithBounds V v α β)
    (i : ι) : 0 < v i := hV.1 i

/-- Density of the linear span of `(V i)` for a fusion Riesz basis. -/
theorem IsFusionRieszBasisWithBounds.iSup_topologicalClosure_eq_top
    (hV : IsFusionRieszBasisWithBounds V v α β) : (⨆ i, V i).topologicalClosure = ⊤ := hV.2.1

/-- Positivity of the lower fusion Riesz bound `α`. -/
theorem IsFusionRieszBasisWithBounds.lower_pos (hV : IsFusionRieszBasisWithBounds V v α β) :
    0 < α := hV.2.2.1

/-- Ordering `α ≤ β` between the lower and upper fusion Riesz bounds. -/
theorem IsFusionRieszBasisWithBounds.le (hV : IsFusionRieszBasisWithBounds V v α β) :
    α ≤ β := hV.2.2.2.1

/-- Lower finite synthesis bound for a fusion Riesz basis. -/
theorem IsFusionRieszBasisWithBounds.lower_le (hV : IsFusionRieszBasisWithBounds V v α β)
    (s : Finset ι) (f : ∀ i, V i) :
    α * (∑ j ∈ s, ‖(f j : H)‖ ^ 2) ≤ ‖∑ j ∈ s, (v j : 𝕜) • (f j : H)‖ ^ 2 := (hV.2.2.2.2 s f).1

/-- Upper finite synthesis bound for a fusion Riesz basis. -/
theorem IsFusionRieszBasisWithBounds.le_upper (hV : IsFusionRieszBasisWithBounds V v α β)
    (s : Finset ι) (f : ∀ i, V i) :
    ‖∑ j ∈ s, (v j : 𝕜) • (f j : H)‖ ^ 2 ≤ β * (∑ j ∈ s, ‖(f j : H)‖ ^ 2) := (hV.2.2.2.2 s f).2

/-- `(V, v)` is a fusion Riesz basis if it admits fusion Riesz basis bounds `0 < α ≤ β`. -/
def IsFusionRieszBasis (V : ι → Submodule 𝕜 H) (v : ι → ℝ) : Prop :=
  ∃ α β, IsFusionRieszBasisWithBounds V v α β

/-- Definitional equation for `PaperLib.InnerProductSpace.IsFusionRieszBasis`. -/
theorem isFusionRieszBasis_def (V : ι → Submodule 𝕜 H) (v : ι → ℝ) :
    IsFusionRieszBasis V v = ∃ α β, IsFusionRieszBasisWithBounds V v α β := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsFusionRieszBasis`. -/
@[grind =] theorem isFusionRieszBasis_iff :
    IsFusionRieszBasis V v ↔ ∃ α β, IsFusionRieszBasisWithBounds V v α β := by rfl

/-- Every `(α, β)`-fusion Riesz basis is a fusion Riesz basis. -/
theorem IsFusionRieszBasisWithBounds.isFusionRieszBasis (hV : IsFusionRieszBasisWithBounds V v α β)
    :
    IsFusionRieszBasis V v := ⟨α, β, hV⟩

/-- Positivity of the weights of a fusion Riesz basis. -/
theorem IsFusionRieszBasis.weight_pos (hV : IsFusionRieszBasis V v) (i : ι) : 0 < v i :=
  let ⟨_, _, hαβ⟩ := hV; hαβ.weight_pos i
end FusionRieszBasisPredicates

section OrthonormalFusionBasis
variable {V : ι → Submodule 𝕜 H}

/-- `V` is an orthonormal fusion basis of `H` if pairwise orthogonal and dense. -/
def IsOrthonormalFusionBasis (V : ι → Submodule 𝕜 H) : Prop :=
  Pairwise (fun i j ↦ V i ⟂ V j) ∧ (⨆ i, V i).topologicalClosure = ⊤

/-- Definitional equation for `PaperLib.InnerProductSpace.IsOrthonormalFusionBasis`. -/
theorem isOrthonormalFusionBasis_def (V : ι → Submodule 𝕜 H) : IsOrthonormalFusionBasis V =
    (Pairwise (fun i j ↦ V i ⟂ V j) ∧ (⨆ i, V i).topologicalClosure = ⊤) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsOrthonormalFusionBasis`. -/
@[grind =] theorem isOrthonormalFusionBasis_iff : IsOrthonormalFusionBasis V ↔
      Pairwise (fun i j ↦ V i ⟂ V j) ∧ (⨆ i, V i).topologicalClosure = ⊤ := by rfl

/-- Pairwise orthogonality of subspaces in an orthonormal fusion basis. -/
theorem IsOrthonormalFusionBasis.pairwise_isOrtho (hV : IsOrthonormalFusionBasis V) :
    Pairwise (fun i j ↦ V i ⟂ V j) := hV.1

/-- Density of `⨆ i, V i` for an orthonormal fusion basis. -/
theorem IsOrthonormalFusionBasis.iSup_topologicalClosure_eq_top (hV : IsOrthonormalFusionBasis V) :
    (⨆ i, V i).topologicalClosure = ⊤ := hV.2

/-- Every orthonormal fusion basis is a `(1, 1)`-fusion Riesz basis with unit weights. -/
theorem IsOrthonormalFusionBasis.isFusionRieszBasisWithBounds (hV : IsOrthonormalFusionBasis V) :
    IsFusionRieszBasisWithBounds V (fun _ ↦ (1 : ℝ)) 1 1 := by
  classical
  refine ⟨fun _ ↦ zero_lt_one, hV.2, zero_lt_one, le_rfl, fun s f ↦ ?_⟩
  have hpyth : ‖∑ j ∈ s, (f j : H)‖ ^ 2 = ∑ j ∈ s, ‖(f j : H)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]; simp_rw [inner_sum]
    have hdiag : ∀ i ∈ s, ∑ j ∈ s, ⟪(f i : H), (f j : H)⟫_𝕜 = ⟪(f i : H), (f i : H)⟫_𝕜 := by
      intro i hi; rw [Finset.sum_eq_single i]
      · intro j _ hji; exact (hV.1 hji.symm).inner_eq (f i).property (f j).property
      · intro hni; exact (hni hi).elim
    rw [Finset.sum_congr rfl hdiag, map_sum]; simp_rw [inner_self_eq_norm_sq]
  simpa using ⟨hpyth.ge, hpyth.le⟩
end OrthonormalFusionBasis
end FusionPredicates

/-! ### Exact bridges between fusion frames and generalized frames -/

section GFrameBridge
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {V : ι → Submodule 𝕜 H} [∀ i, (V i).HasOrthogonalProjection] {v : ι → ℝ} {A B α β : ℝ}

/-- Bridge between `IsBesselFusionSequenceWithBound` and `IsGBesselWithBound`. -/
theorem isBesselFusionSequenceWithBound_iff_isGBesselWithBound :
    IsBesselFusionSequenceWithBound V v B ↔
      (∀ i, 0 < v i) ∧ IsGBesselWithBound (fusionGFamily V v) B := by
  simp only [isBesselFusionSequenceWithBound_iff, isGBesselWithBound_iff,
    norm_fusionGFamily_apply_sq]

/-- Bridge between `IsBesselFusionSequence` and `IsGBessel` for `fusionGFamily`. -/
theorem isBesselFusionSequence_iff_isGBessel :
    IsBesselFusionSequence V v ↔ (∀ i, 0 < v i) ∧ IsGBessel (fusionGFamily V v) := by
  simp only [isBesselFusionSequence_iff, isGBessel_iff,
    isBesselFusionSequenceWithBound_iff_isGBesselWithBound]
  exact ⟨fun ⟨B, hv, hB⟩ ↦ ⟨hv, B, hB⟩, fun ⟨hv, B, hB⟩ ↦ ⟨B, hv, hB⟩⟩

/-- Bridge between `IsFusionFrameWithBounds` and `IsGFrameWithBounds` for `fusionGFamily`. -/
theorem isFusionFrameWithBounds_iff_isGFrameWithBounds : IsFusionFrameWithBounds V v A B ↔
      (∀ i, 0 < v i) ∧ IsGFrameWithBounds (fusionGFamily V v) A B := by
  simp only [isFusionFrameWithBounds_iff, isGFrameWithBounds_iff, norm_fusionGFamily_apply_sq]

/-- Bridge between unweighted `IsFusionFrameWithBounds V 1 A B` and `IsGFrameWithBounds` for
`fun i ↦ (V i).starProjection`. -/
theorem isFusionFrameWithBounds_one_iff_isGFrameWithBounds : IsFusionFrameWithBounds V 1 A B ↔
    IsGFrameWithBounds (fun i ↦ (V i).starProjection) A B := by
  simp only [isFusionFrameWithBounds_iff, isGFrameWithBounds_iff, Pi.one_apply, one_pow,
    one_mul, zero_lt_one, implies_true, true_and]

/-- Bridge between `IsFusionFrame` and `IsGFrame` for `fusionGFamily`. -/
theorem isFusionFrame_iff_isGFrame :
    IsFusionFrame V v ↔ (∀ i, 0 < v i) ∧ IsGFrame (fusionGFamily V v) := by
  simp only [isFusionFrame_iff, isGFrame_iff, isFusionFrameWithBounds_iff_isGFrameWithBounds]
  exact ⟨fun ⟨A, B, hv, hAB⟩ ↦ ⟨hv, A, B, hAB⟩, fun ⟨hv, A, B, hAB⟩ ↦ ⟨A, B, hv, hAB⟩⟩

/-- Bridge between `IsTightFusionFrameWithBound` and `IsTightGFrameWithBound`. -/
theorem isTightFusionFrameWithBound_iff_isTightGFrameWithBound :
    IsTightFusionFrameWithBound V v A ↔
      (∀ i, 0 < v i) ∧ IsTightGFrameWithBound (fusionGFamily V v) A := by
  simp only [isTightFusionFrameWithBound_iff, isTightGFrameWithBound_iff,
    isFusionFrameWithBounds_iff_isGFrameWithBounds]

/-- Bridge between `IsParsevalFusionFrame` and `IsParsevalGFrame` for `fusionGFamily`. -/
theorem isParsevalFusionFrame_iff_isParsevalGFrame :
    IsParsevalFusionFrame V v ↔ (∀ i, 0 < v i) ∧ IsParsevalGFrame (fusionGFamily V v) := by
  simp only [isParsevalFusionFrame_iff, isParsevalGFrame_iff,
    isFusionFrameWithBounds_iff_isGFrameWithBounds]

section GFrameBridgeComplete
variable [CompleteSpace H]

/-- For nonvanishing weights `v i ≠ 0`, `fusionGFamily V v` is g-complete if and only if
`(⨆ i, V i).topologicalClosure = ⊤`. -/
theorem isGComplete_fusionGFamily_iff_iSup_topologicalClosure_eq_top (hv : ∀ i, v i ≠ 0) :
    IsGComplete (fusionGFamily V v) ↔ (⨆ i, V i).topologicalClosure = ⊤ := by
  rw [isGComplete_iff, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.orthogonal_eq_top_iff, Submodule.eq_bot_iff]
  have horth : ∀ f : H, (∀ i, fusionGFamily V v i f = 0) ↔ f ∈ (⨆ i, V i)ᗮ := by
    intro f
    have hsmul : ∀ i, fusionGFamily V v i f = 0 ↔ f ∈ (V i)ᗮ := fun i ↦ by
      rw [fusionGFamily_apply, smul_eq_zero_iff_right (RCLike.ofReal_ne_zero.mpr (hv i)),
        Submodule.orthogonalProjectionOnto_eq_zero_iff]
    simp_rw [hsmul]
    refine ⟨fun h y hy ↦ ?_, fun h i y hy ↦ h y (le_iSup V i hy)⟩
    have hle : ⨆ i, V i ≤ (𝕜 ∙ f)ᗮ := iSup_le fun i x hx ↦
      (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (h i x hx)
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left (u := f) (v := y)).mp (hle hy)
  exact ⟨fun h f hf ↦ h f ((horth f).mpr hf), fun h f hf ↦ h f ((horth f).mp hf)⟩
end GFrameBridgeComplete
end GFrameBridge

section GFrameBridgeCompleteSubspaces
variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace H] {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)]
  {v : ι → ℝ} {α β : ℝ}

/-- Bridge between `IsFusionRieszBasisWithBounds` and `IsGRieszBasisWithBounds`. -/
theorem isFusionRieszBasisWithBounds_iff_isGRieszBasisWithBounds :
    IsFusionRieszBasisWithBounds V v α β ↔
      (∀ i, 0 < v i) ∧ IsGRieszBasisWithBounds (fusionGFamily V v) α β := by
  rw [isFusionRieszBasisWithBounds_iff, isGRieszBasisWithBounds_iff,
    isGRieszSequenceWithBounds_iff]
  refine ⟨fun ⟨hv, htop, hα, hαβ, hbd⟩ ↦ ?_, fun ⟨hv, hc, hα, hαβ, hbd⟩ ↦ ?_⟩
  · refine ⟨hv, (isGComplete_fusionGFamily_iff_iSup_topologicalClosure_eq_top
      (fun i ↦ (hv i).ne')).mpr htop, hα, hαβ, fun s f ↦ ?_⟩
    simpa [adjoint_fusionGFamily_apply] using hbd s f
  · refine ⟨hv, (isGComplete_fusionGFamily_iff_iSup_topologicalClosure_eq_top
      (fun i ↦ (hv i).ne')).mp hc, hα, hαβ, fun s f ↦ ?_⟩
    simpa [adjoint_fusionGFamily_apply] using hbd s f

/-- Bridge between `IsFusionRieszBasis` and `IsGRieszBasis` for `fusionGFamily`. -/
theorem isFusionRieszBasis_iff_isGRieszBasis :
    IsFusionRieszBasis V v ↔ (∀ i, 0 < v i) ∧ IsGRieszBasis (fusionGFamily V v) := by
  rw [isFusionRieszBasis_iff, isGRieszBasis_iff_exists_bounds]
  simp only [isFusionRieszBasisWithBounds_iff_isGRieszBasisWithBounds]
  exact ⟨fun ⟨α, β, hv, hαβ⟩ ↦ ⟨hv, α, β, hαβ⟩, fun ⟨hv, α, β, hαβ⟩ ↦ ⟨α, β, hv, hαβ⟩⟩

/-- Every `(α, β)`-fusion Riesz basis is an `(α, β)`-fusion frame. -/
theorem IsFusionRieszBasisWithBounds.isFusionFrameWithBounds
    (hV : IsFusionRieszBasisWithBounds V v α β) : IsFusionFrameWithBounds V v α β := by
  obtain ⟨hv, hrb⟩ := isFusionRieszBasisWithBounds_iff_isGRieszBasisWithBounds.mp hV
  exact isFusionFrameWithBounds_iff_isGFrameWithBounds.mpr ⟨hv, hrb.isGFrameWithBounds⟩

/-- Every fusion Riesz basis is a fusion frame. -/
theorem IsFusionRieszBasis.isFusionFrame (hV : IsFusionRieszBasis V v) : IsFusionFrame V v :=
  let ⟨_, _, hαβ⟩ := hV; hαβ.isFusionFrameWithBounds.isFusionFrame

/-- Every orthonormal fusion basis of complete subspaces is a Parseval fusion frame. -/
theorem IsOrthonormalFusionBasis.isParsevalFusionFrame (hV : IsOrthonormalFusionBasis V) :
    IsParsevalFusionFrame V (fun _ ↦ (1 : ℝ)) :=
  hV.isFusionRieszBasisWithBounds.isFusionFrameWithBounds

/-- Bridge between `IsOrthonormalFusionBasis` and `IsGOrthonormalBasis` for unit weights. -/
theorem isOrthonormalFusionBasis_iff_isGOrthonormalBasis_one :
    IsOrthonormalFusionBasis V ↔ IsGOrthonormalBasis (fusionGFamily V (fun _ ↦ 1)) := by
  refine ⟨fun hV ↦ isGOrthonormalBasis_iff.mpr ?_, fun hΛ ↦ ?_⟩
  · refine ⟨fun i x y ↦ ?_, fun i j hij x y ↦ ?_, fun f ↦ ?_⟩
    · simp [adjoint_fusionGFamily_apply]
    · simp only [adjoint_fusionGFamily_apply, RCLike.ofReal_one, one_smul]
      exact (hV.1 hij).inner_eq x.property y.property
    · have hp : IsParsevalGFrame (fusionGFamily V (fun _ ↦ 1)) :=
        (isParsevalFusionFrame_iff_isParsevalGFrame.mp hV.isParsevalFusionFrame).2
      have hs := (hp.isGFrame.isGBessel.summable f).hasSum; rwa [hp.tsum_eq f] at hs
  · refine ⟨fun i j hij u hu v hv ↦ ?_, ?_⟩
    · have h0 := (isGOrthonormalBasis_iff.mp hΛ).2.1 i j hij ⟨u, hu⟩ ⟨v, hv⟩
      exact inner_eq_zero_symm.mp (by simpa [adjoint_fusionGFamily_apply] using h0)
    · exact (isGComplete_fusionGFamily_iff_iSup_topologicalClosure_eq_top
        (fun _ ↦ one_ne_zero)).mp hΛ.isGComplete
end GFrameBridgeCompleteSubspaces

/-! ### Finite fusion frame operator, Loewner characterization, and orthogonal decompositions -/

section FusionOperator
variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Continuous finite fusion frame operator `x ↦ ∑ i, ((w i : 𝕜) ^ 2) • (W i).starProjection x`. -/
noncomputable def fusionOp (W : ι → Submodule 𝕜 E) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) : E →L[𝕜] E := ∑ i, ((w i : 𝕜) ^ 2) • (W i).starProjection

/-- Definitional equation for `PaperLib.InnerProductSpace.fusionOp`. -/
theorem fusionOp_def (W : ι → Submodule 𝕜 E) [∀ i, (W i).HasOrthogonalProjection] (w : ι → ℝ) :
    fusionOp W w = ∑ i, ((w i : 𝕜) ^ 2) • (W i).starProjection := by rfl

section FusionOpProps
variable (W : ι → Submodule 𝕜 E) [∀ i, (W i).HasOrthogonalProjection] (w : ι → ℝ)

/-- Pointwise evaluation `fusionOp W w x = ∑ i, ((w i : 𝕜) ^ 2) • (W i).starProjection x`. -/
@[simp, grind =] theorem fusionOp_apply (x : E) :
    fusionOp W w x = ∑ i, ((w i : 𝕜) ^ 2) • (W i).starProjection x := by simp [fusionOp_def]

/-- Unweighted fusion frame operator `fusionOp W 1 = ∑ i, (W i).starProjection`. -/
@[simp] theorem fusionOp_one : fusionOp W 1 = ∑ i, (W i).starProjection := by simp [fusionOp_def]

private lemma inner_starProjection_eq_both (U : Submodule 𝕜 E) [U.HasOrthogonalProjection]
    (x y : E) : ⟪U.starProjection x, y⟫_𝕜 = ⟪U.starProjection x, U.starProjection y⟫_𝕜 := by
  have idem : U.starProjection (U.starProjection x) = U.starProjection x :=
    DFunLike.congr_fun U.isIdempotentElem_starProjection x
  conv_lhs => rw [← idem, U.inner_starProjection_left_eq_right]

/-- Sesquilinear form of `fusionOp W w` in the left slot. -/
theorem inner_fusionOp_left (x y : E) : ⟪fusionOp W w x, y⟫_𝕜 =
    ∑ i, ((w i : 𝕜) ^ 2) * ⟪(W i).starProjection x, (W i).starProjection y⟫_𝕜 := by
  rw [fusionOp_apply, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, map_pow, RCLike.conj_ofReal, inner_starProjection_eq_both]

/-- Sesquilinear form of `fusionOp W w` in the right slot. -/
theorem inner_fusionOp_right (x y : E) : ⟪x, fusionOp W w y⟫_𝕜 =
    ∑ i, ((w i : 𝕜) ^ 2) * ⟪(W i).starProjection x, (W i).starProjection y⟫_𝕜 := by
  rw [fusionOp_apply, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, ← (W i).inner_starProjection_left_eq_right, inner_starProjection_eq_both]

/-- Real quadratic form `RCLike.re ⟪fusionOp W w x, x⟫_𝕜` of `fusionOp W w`. -/
theorem re_inner_fusionOp_self (x : E) :
    RCLike.re ⟪fusionOp W w x, x⟫_𝕜 = ∑ i, w i ^ 2 * ‖(W i).starProjection x‖ ^ 2 := by
  rw [inner_fusionOp_left, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← RCLike.ofReal_pow, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

/-- Symmetry of the continuous fusion frame operator `fusionOp W w`. -/
theorem isSymmetric_fusionOp : (fusionOp W w : E →ₗ[𝕜] E).IsSymmetric :=
  fun x y ↦ by rw [ContinuousLinearMap.coe_coe, inner_fusionOp_left, inner_fusionOp_right]
end FusionOpProps

section FusionOpComplete
variable [CompleteSpace E] {W : ι → Submodule 𝕜 E} [∀ i, (W i).HasOrthogonalProjection]
  {w : ι → ℝ} {C D : ℝ}

/-- On a complete Hilbert space, `fusionOp W w` is self-adjoint. -/
theorem isSelfAdjoint_fusionOp (W : ι → Submodule 𝕜 E) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) : IsSelfAdjoint (fusionOp W w) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  (isSymmetric_fusionOp W w)

/-- The Hilbert-space adjoint of `fusionOp W w` equals `fusionOp W w`. -/
@[simp, grind =] theorem adjoint_fusionOp (W : ι → Submodule 𝕜 E)
    [∀ i, (W i).HasOrthogonalProjection] (w : ι → ℝ) : (fusionOp W w).adjoint = fusionOp W w :=
  (isSelfAdjoint_fusionOp W w).adjoint_eq

/-- On a complete Hilbert space, `fusionOp W w` is a positive operator. -/
theorem isPositive_fusionOp (W : ι → Submodule 𝕜 E) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) : (fusionOp W w).IsPositive := ContinuousLinearMap.isPositive_def'.mpr
  ⟨isSelfAdjoint_fusionOp W w, fun x ↦ by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, re_inner_fusionOp_self]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)⟩

/-- On a complete Hilbert space, `0 ≤ fusionOp W w` in the Loewner order. -/
@[simp] theorem fusionOp_nonneg (W : ι → Submodule 𝕜 E) [∀ i, (W i).HasOrthogonalProjection]
    (w : ι → ℝ) : 0 ≤ fusionOp W w :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_fusionOp W w)

private lemma isSelfAdjoint_real_smul_one (c : ℝ) : IsSelfAdjoint ((c : 𝕜) • (1 : E →L[𝕜] E)) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    simp [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]

private lemma loewner_re_inner_iff {S T : E →L[𝕜] E} (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) : S ≤ T ↔ ∀ x : E, RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_def']
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hT.sub hS, fun x ↦ ?_⟩⟩ <;>
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply, inner_sub_left, map_sub, sub_nonneg]
      using h x

/-- Loewner-order characterization `(C : 𝕜) • 1 ≤ fusionOp W w ≤ (D : 𝕜) • 1`. -/
theorem isFusionFrameWithBounds_iff_loewner : IsFusionFrameWithBounds W w C D ↔
    (∀ i, 0 < w i) ∧ 0 < C ∧ C ≤ D ∧ (C : 𝕜) • (1 : E →L[𝕜] E) ≤ fusionOp W w ∧
      fusionOp W w ≤ (D : 𝕜) • (1 : E →L[𝕜] E) := by
  rw [isFusionFrameWithBounds_fintype_iff,
    loewner_re_inner_iff (isSelfAdjoint_real_smul_one C) (isSelfAdjoint_fusionOp W w),
    loewner_re_inner_iff (isSelfAdjoint_fusionOp W w) (isSelfAdjoint_real_smul_one D)]
  simp only [smul_apply, one_apply_eq_self, inner_smul_left, RCLike.conj_ofReal,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq, re_inner_fusionOp_self, forall_and]

/-- Operator characterization `fusionOp W w = (C : 𝕜) • 1` of a `C`-tight fusion frame. -/
theorem isTightFusionFrameWithBound_iff_fusionOp_eq_smul_one : IsTightFusionFrameWithBound W w C ↔
    (∀ i, 0 < w i) ∧ 0 < C ∧ fusionOp W w = (C : 𝕜) • (1 : E →L[𝕜] E) := by
  rw [isTightFusionFrameWithBound_iff, isFusionFrameWithBounds_iff_loewner]
  exact ⟨fun ⟨hw, hC, _, hle, hge⟩ ↦ ⟨hw, hC, le_antisymm hge hle⟩,
    fun ⟨hw, hC, heq⟩ ↦ ⟨hw, hC, le_rfl, heq.ge, heq.le⟩⟩

/-- Operator characterization `fusionOp W w = 1` of a Parseval fusion frame. -/
theorem isParsevalFusionFrame_iff_fusionOp_eq_one : IsParsevalFusionFrame W w ↔
    (∀ i, 0 < w i) ∧ fusionOp W w = 1 := by
  rw [isParsevalFusionFrame_iff_isTightFusionFrameWithBound_one,
    isTightFusionFrameWithBound_iff_fusionOp_eq_smul_one, RCLike.ofReal_one, one_smul]
  exact ⟨fun ⟨hw, _, heq⟩ ↦ ⟨hw, heq⟩, fun ⟨hw, heq⟩ ↦ ⟨hw, zero_lt_one, heq⟩⟩

/-- Operator characterization `fusionOp W 1 = 1` of an unweighted Parseval fusion frame. -/
theorem isParsevalFusionFrame_one_iff_fusionOp_eq_one :
    IsParsevalFusionFrame W 1 ↔ fusionOp W 1 = 1 := by
  rw [isParsevalFusionFrame_iff_fusionOp_eq_one]; exact and_iff_right fun _ ↦ zero_lt_one
end FusionOpComplete

/-- Unweighted fusion operator `fusionOp W 1 = 1` for a complete pairwise orthogonal family. -/
theorem fusionOp_one_of_orthogonal_iSup_eq_top {W : ι → Submodule 𝕜 E}
    [∀ i, (W i).HasOrthogonalProjection] (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) : fusionOp W 1 = 1 := by
  rw [fusionOp_one]; exact PaperLib.FiniteFrame.sum_starProjection_eq_id hW htop
end FusionOperator

/-- Any complete finite pairwise orthogonal family `(W i)` forms an unweighted Parseval fusion
frame. -/
theorem isParsevalFusionFrame_of_orthogonal_iSup_eq_top {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Finite ι] {W : ι → Submodule 𝕜 E}
    [∀ i, (W i).HasOrthogonalProjection] (hW : Pairwise (Function.onFun Submodule.IsOrtho W))
    (htop : ⨆ i, W i = ⊤) : IsParsevalFusionFrame W 1 := by
  have := Fintype.ofFinite ι
  exact isParsevalFusionFrame_one_fintype_iff.mpr
    (PaperLib.FiniteFrame.sum_norm_starProjection_sq hW htop)

/-! ### Casazza–Kutyniok local-to-global tightness duality -/

section LocalToGlobalTight
open _root_.FiniteFrame

variable {𝕜 E ι : Type*} {κ : ι → Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {W : ι → Submodule 𝕜 E}

/-- Weighted ambient disjoint-union family `(Σ i, κ i) → E` sending `⟨i, k⟩` to
`(w i : 𝕜) • (Φ i k : E)`. -/
def weightedSigmaFamily (w : ι → ℝ) (Φ : ∀ i, κ i → W i) (p : Σ i, κ i) : E :=
  (w p.1 : 𝕜) • (Φ p.1 p.2 : E)

/-- Definitional equation for `PaperLib.InnerProductSpace.weightedSigmaFamily`. -/
theorem weightedSigmaFamily_def (w : ι → ℝ) (Φ : ∀ i, κ i → W i) :
    weightedSigmaFamily w Φ = fun p : Σ i, κ i ↦ (w p.1 : 𝕜) • (Φ p.1 p.2 : E) := by rfl

/-- Pointwise evaluation `weightedSigmaFamily w Φ p = (w p.1 : 𝕜) • (Φ p.1 p.2 : E)`. -/
@[grind =] theorem weightedSigmaFamily_apply (w : ι → ℝ) (Φ : ∀ i, κ i → W i)
    (p : Σ i, κ i) : weightedSigmaFamily w Φ p = (w p.1 : 𝕜) • (Φ p.1 p.2 : E) := by rfl

/-- Unit-weight specialization `weightedSigmaFamily 1 Φ = PaperLib.FiniteFrame.sigmaFamily Φ`. -/
@[simp] theorem weightedSigmaFamily_one (Φ : ∀ i, κ i → W i) :
    weightedSigmaFamily 1 Φ = PaperLib.FiniteFrame.sigmaFamily Φ := by
  ext p; simp [weightedSigmaFamily_apply, PaperLib.FiniteFrame.sigmaFamily_apply]

section FiniteTightDuality
variable [Fintype ι] [∀ i, Fintype (κ i)] [∀ i, (W i).HasOrthogonalProjection]

/-- Weighted fiberwise localization of the analysis energy of `weightedSigmaFamily w Φ`. -/
theorem sum_weightedSigmaFamily_norm_inner_sq (w : ι → ℝ) (Φ : ∀ i, κ i → W i) (x : E) :
    ∑ p : Σ i, κ i, ‖⟪weightedSigmaFamily w Φ p, x⟫_𝕜‖ ^ 2 =
      ∑ i, w i ^ 2 * ∑ k, ‖⟪Φ i k, (W i).orthogonalProjectionOnto x⟫_𝕜‖ ^ 2 := by
  rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weightedSigmaFamily_apply, inner_smul_left, norm_mul, RCLike.conj_ofReal,
    RCLike.norm_ofReal, mul_pow, sq_abs,
    ← (W i).inner_orthogonalProjectionOnto_eq_of_mem_left (Φ i k) x]

/-- Casazza–Kutyniok local-to-global tightness duality (weighted): over nonempty `ι` with
`0 < w i` and `A`-tight local frames `Φ i`, `(W, w)` is `C`-tight iff `weightedSigmaFamily w Φ` is
`(A * C)`-tight. -/
theorem isTightFusionFrameWithBound_iff_isTight_weightedSigmaFamily [Nonempty ι] {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) {A C : ℝ} {Φ : ∀ i, κ i → W i} (hΦ : ∀ i, IsTight 𝕜 A (Φ i)) :
    IsTightFusionFrameWithBound W w C ↔ IsTight 𝕜 (A * C) (weightedSigmaFamily w Φ) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; have hA : 0 < A := (hΦ i₀).pos
  have hsum : ∀ x : E, ∑ p : Σ i, κ i, ‖⟪weightedSigmaFamily w Φ p, x⟫_𝕜‖ ^ 2 =
      A * ∑ i, w i ^ 2 * ‖(W i).starProjection x‖ ^ 2 := fun x ↦ by
    rw [sum_weightedSigmaFamily_norm_inner_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hΦ i).sum_norm_inner_sq ((W i).orthogonalProjectionOnto x)]
    change w i ^ 2 * (A * ‖(W i).starProjection x‖ ^ 2) =
      A * (w i ^ 2 * ‖(W i).starProjection x‖ ^ 2); ring
  refine ⟨fun hW ↦ isTight_iff.mpr ⟨mul_pos hA hW.pos, fun x ↦ ?_⟩, fun hgl ↦ ?_⟩
  · have hWsq : ∑ i, w i ^ 2 * ‖(W i).starProjection x‖ ^ 2 = C * ‖x‖ ^ 2 := by
      simpa only [tsum_fintype] using hW.tsum_eq x
    rw [hsum x, hWsq, mul_assoc]
  · refine isTightFusionFrameWithBound_fintype_iff.mpr
      ⟨hw, pos_of_mul_pos_right hgl.pos hA.le, fun x ↦ ?_⟩
    have hx := hgl.sum_norm_inner_sq x; rw [hsum x, mul_assoc] at hx
    exact mul_left_cancel₀ hA.ne' hx

/-- Casazza–Kutyniok local-to-global tightness duality (unweighted): over nonempty `ι` with
`A`-tight local frames `Φ i`, `(W, 1)` is `C`-tight iff `sigmaFamily Φ` is `(A * C)`-tight. -/
theorem isTightFusionFrameWithBound_one_iff_isTight_sigmaFamily [Nonempty ι] {A C : ℝ}
    {Φ : ∀ i, κ i → W i} (hΦ : ∀ i, IsTight 𝕜 A (Φ i)) : IsTightFusionFrameWithBound W 1 C ↔
      IsTight 𝕜 (A * C) (PaperLib.FiniteFrame.sigmaFamily Φ) := by
  rw [← weightedSigmaFamily_one]
  exact isTightFusionFrameWithBound_iff_isTight_weightedSigmaFamily (fun _ ↦ zero_lt_one) hΦ
end FiniteTightDuality
end LocalToGlobalTight

/-! ### Casazza–Kutyniok–Li local erasure stability -/

section LocalErasure
open _root_.FiniteFrame

variable {𝕜 E ι : Type*} {κ : ι → Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- On a nontrivial space `F`, any lower frame bound `A₀` for a retained subfamily `S₀` of a
`B₀`-tight frame `Ψ` satisfies `A₀ ≤ B₀`. -/
theorem le_of_lower_bound_of_isTight_of_nontrivial {F κ₀ : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [Nontrivial F] [Fintype κ₀] {A₀ B₀ : ℝ} {Ψ : κ₀ → F}
    (hΨ : IsTight 𝕜 B₀ Ψ) {S₀ : Finset κ₀}
    (hS₀ : ∀ u : F, A₀ * ‖u‖ ^ 2 ≤ ∑ k ∈ S₀, ‖⟪Ψ k, u⟫_𝕜‖ ^ 2) : A₀ ≤ B₀ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  have hle : A₀ * ‖u‖ ^ 2 ≤ B₀ * ‖u‖ ^ 2 := (hS₀ u).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq (hΨ.sum_norm_inner_sq u))
  exact le_of_mul_le_mul_right hle (sq_pos_of_pos (norm_pos_iff.mpr hu))

/-- Any finite fusion frame `(W, w)` on a nontrivial space `E` has at least one nontrivial `W i`. -/
theorem exists_nontrivial_of_isFusionFrameWithBounds [Finite ι] [Nontrivial E] {C D : ℝ}
    {W : ι → Submodule 𝕜 E} [∀ i, (W i).HasOrthogonalProjection] {w : ι → ℝ}
    (hW : IsFusionFrameWithBounds W w C D) : ∃ i, Nontrivial (W i) := by
  have := Fintype.ofFinite ι; obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hpos : 0 < ∑ i, w i ^ 2 * ‖(W i).starProjection x‖ ^ 2 := by
    have hlo := (isFusionFrameWithBounds_fintype_iff.mp hW).2.2.2 x |>.1
    exact (mul_pos hW.lower_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le hlo
  by_contra! hsub
  have hzero : ∑ i, w i ^ 2 * ‖(W i).starProjection x‖ ^ 2 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    have : Subsingleton (W i) := hsub i
    have hs0 : (W i).starProjection x = 0 := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply,
        Subsingleton.elim ((W i).orthogonalProjectionOnto x) 0, Submodule.coe_zero]
    simp [hs0]
  linarith

section ErasedSubspaceAPI
variable {W : ι → Submodule 𝕜 E} (Φ : ∀ i, κ i → W i) (S : ∀ i, Finset (κ i))

/-- Retained subspace `span 𝕜 {(Φ i k : E) | k ∈ S i}` after local erasures outside `S i`. -/
def erasedSubspace (i : ι) : Submodule 𝕜 E := Submodule.span 𝕜
  ((fun k ↦ (Φ i k : E)) '' (S i : Set (κ i)))

/-- Definitional equation for `PaperLib.InnerProductSpace.erasedSubspace`. -/
theorem erasedSubspace_def (i : ι) : erasedSubspace Φ S i =
    Submodule.span 𝕜 ((fun k ↦ (Φ i k : E)) '' (S i : Set (κ i))) := by rfl

/-- Membership characterization for `erasedSubspace Φ S i`. -/
@[grind =] theorem mem_erasedSubspace_iff {Φ : ∀ i, κ i → W i} {S : ∀ i, Finset (κ i)}
    {i : ι} {x : E} : x ∈ erasedSubspace Φ S i ↔
      x ∈ Submodule.span 𝕜 ((fun k ↦ (Φ i k : E)) '' (S i : Set (κ i))) := by rfl

/-- Every retained vector `(Φ i k : E)` (`k ∈ S i`) belongs to `erasedSubspace Φ S i`. -/
theorem mem_erasedSubspace_of_mem {i : ι} {k : κ i} (hk : k ∈ S i) :
    (Φ i k : E) ∈ erasedSubspace Φ S i := Submodule.subset_span ⟨k, hk, rfl⟩

/-- Every retained subspace `erasedSubspace Φ S i` is contained in `W i`. -/
theorem erasedSubspace_le (i : ι) : erasedSubspace Φ S i ≤ W i :=
  Submodule.span_le.mpr (by rintro _ ⟨k, _, rfl⟩; exact (Φ i k).property)

/-- Each retained subspace `erasedSubspace Φ S i` is finite-dimensional over `𝕜`. -/
instance instFiniteDimensionalErasedSubspace (i : ι) : FiniteDimensional 𝕜 ↥(erasedSubspace Φ S i)
    :=
  FiniteDimensional.span_of_finite 𝕜 ((S i).finite_toSet.image _)

/-- Each retained subspace `erasedSubspace Φ S i` is complete in the norm inherited from `E`. -/
instance instCompleteSpaceErasedSubspace (i : ι) : CompleteSpace ↥(erasedSubspace Φ S i) :=
  have : ProperSpace ↥(erasedSubspace Φ S i) := FiniteDimensional.proper_rclike 𝕜 _; inferInstance

/-- Each retained subspace `erasedSubspace Φ S i` automatically admits an orthogonal projection. -/
instance instHasOrthogonalProjectionErasedSubspace (i : ι) :
    (erasedSubspace Φ S i).HasOrthogonalProjection := inferInstance
end ErasedSubspaceAPI

section ErasureTheorems
variable [Fintype ι] [Nonempty ι] [∀ i, Fintype (κ i)]
  {C D B₀ : ℝ} {W : ι → Submodule 𝕜 E} [∀ i, (W i).HasOrthogonalProjection]
  {Φ : ∀ i, κ i → W i} {S : ∀ i, Finset (κ i)} {A : ι → ℝ}

private lemma erasedSubspace_energy_bounds (hW : IsFusionFrameWithBounds W 1 C D)
    (hΦ : ∀ i, IsTight 𝕜 B₀ (Φ i)) (hA_pos : ∀ i, 0 < A i)
    (hret : ∀ i (u : W i), A i * ‖u‖ ^ 2 ≤ ∑ k ∈ S i, ‖⟪Φ i k, u⟫_𝕜‖ ^ 2) (x : E) :
    (C * Finset.univ.inf' Finset.univ_nonempty A / B₀) * ‖x‖ ^ 2 ≤
        ∑ i, ‖(erasedSubspace Φ S i).starProjection x‖ ^ 2 ∧
      ∑ i, ‖(erasedSubspace Φ S i).starProjection x‖ ^ 2 ≤ D * ‖x‖ ^ 2 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; have hB₀ : 0 < B₀ := (hΦ i₀).pos
  set Amin := Finset.univ.inf' Finset.univ_nonempty A; have hAmin_pos : 0 < Amin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hA_pos i
  have hWf := (isFusionFrameWithBounds_one_fintype_iff.mp hW).2.2 x
  refine ⟨?_, ?_⟩
  · have hpt : ∀ i, Amin * ‖(W i).starProjection x‖ ^ 2 ≤
        B₀ * ‖(erasedSubspace Φ S i).starProjection x‖ ^ 2 := fun i ↦ by
      let u : W i := (W i).orthogonalProjectionOnto x
      let v : W i := ⟨(erasedSubspace Φ S i).starProjection x,
        erasedSubspace_le Φ S i ((erasedSubspace Φ S i).starProjection_apply_mem x)⟩
      have heq_on_S : ∀ k ∈ S i, ⟪Φ i k, u⟫_𝕜 = ⟪Φ i k, v⟫_𝕜 := fun k hk ↦ by
        rw [(W i).inner_orthogonalProjectionOnto_eq_of_mem_left (Φ i k) x, Submodule.coe_inner,
          ← PaperLib.FiniteFrame.inner_coe_eq_inner_starProjection
            ⟨(Φ i k : E), mem_erasedSubspace_of_mem Φ S hk⟩ x]
      calc Amin * ‖(W i).starProjection x‖ ^ 2 ≤ A i * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (Finset.inf'_le A (Finset.mem_univ i)) (sq_nonneg _)
        _ ≤ ∑ k ∈ S i, ‖⟪Φ i k, u⟫_𝕜‖ ^ 2 := hret i u
        _ = ∑ k ∈ S i, ‖⟪Φ i k, v⟫_𝕜‖ ^ 2 := Finset.sum_congr rfl fun k hk ↦ by rw [heq_on_S k hk]
        _ ≤ ∑ k : κ i, ‖⟪Φ i k, v⟫_𝕜‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = B₀ * ‖(erasedSubspace Φ S i).starProjection x‖ ^ 2 := (hΦ i).sum_norm_inner_sq v
    have hsum : Amin * ∑ i, ‖(W i).starProjection x‖ ^ 2 ≤
        B₀ * ∑ i, ‖(erasedSubspace Φ S i).starProjection x‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hpt i
    have hmul : C * Amin * ‖x‖ ^ 2 ≤ B₀ * ∑ i, ‖(erasedSubspace Φ S i).starProjection x‖ ^ 2 := calc
      C * Amin * ‖x‖ ^ 2 = Amin * (C * ‖x‖ ^ 2) := by ring
      _ ≤ Amin * ∑ i, ‖(W i).starProjection x‖ ^ 2 := mul_le_mul_of_nonneg_left hWf.1 hAmin_pos.le
      _ ≤ B₀ * ∑ i, ‖(erasedSubspace Φ S i).starProjection x‖ ^ 2 := hsum
    rw [div_mul_eq_mul_div, div_le_iff₀ hB₀]; linarith [hmul]
  · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hWf.2
    have hcomp := (DFunLike.congr_fun
      (Submodule.starProjection_comp_starProjection_of_le (erasedSubspace_le Φ S i)) x).symm
    rw [hcomp]
    exact pow_le_pow_left₀ (norm_nonneg _) ((erasedSubspace Φ S i).norm_starProjection_apply_le _) 2

/-- Casazza–Kutyniok–Li local erasure stability: `(erasedSubspace Φ S, 1)` has unweighted fusion
frame bounds `(C * (inf' univ A) / B₀, D)` whenever `C * (inf' univ A) / B₀ ≤ D`. -/
theorem isFusionFrameWithBounds_erasedSubspace (hW : IsFusionFrameWithBounds W 1 C D)
    (hΦ : ∀ i, IsTight 𝕜 B₀ (Φ i)) (hA_pos : ∀ i, 0 < A i)
    (hret : ∀ i (u : W i), A i * ‖u‖ ^ 2 ≤ ∑ k ∈ S i, ‖⟪Φ i k, u⟫_𝕜‖ ^ 2)
    (hle : C * Finset.univ.inf' Finset.univ_nonempty A / B₀ ≤ D) : IsFusionFrameWithBounds
      (erasedSubspace Φ S) 1 (C * Finset.univ.inf' Finset.univ_nonempty A / B₀) D := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hAmin : 0 < Finset.univ.inf' Finset.univ_nonempty A :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hA_pos i
  exact isFusionFrameWithBounds_one_fintype_iff.mpr
    ⟨div_pos (mul_pos hW.lower_pos hAmin) (hΦ i₀).pos, hle,
      erasedSubspace_energy_bounds hW hΦ hA_pos hret⟩

/-- Local erasure stability when at least one subspace `W i₀` is nontrivial. -/
theorem isFusionFrameWithBounds_erasedSubspace_of_exists_nontrivial
    (hW : IsFusionFrameWithBounds W 1 C D) (hΦ : ∀ i, IsTight 𝕜 B₀ (Φ i))
    (hA_pos : ∀ i, 0 < A i) (hret : ∀ i (u : W i), A i * ‖u‖ ^ 2 ≤ ∑ k ∈ S i, ‖⟪Φ i k, u⟫_𝕜‖ ^ 2)
    (hn : ∃ i, Nontrivial (W i)) : IsFusionFrameWithBounds (erasedSubspace Φ S) 1
      (C * Finset.univ.inf' Finset.univ_nonempty A / B₀) D := by
  obtain ⟨i₀, hi₀⟩ := hn
  have hdiv : Finset.univ.inf' Finset.univ_nonempty A / B₀ ≤ 1 := (div_le_one (hΦ i₀).pos).mpr
    ((Finset.inf'_le A (Finset.mem_univ i₀)).trans
      (le_of_lower_bound_of_isTight_of_nontrivial (hΦ i₀) (hret i₀)))
  have hle : C * Finset.univ.inf' Finset.univ_nonempty A / B₀ ≤ D := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hdiv hW.lower_pos.le).trans ((mul_one C).le.trans hW.le)
  exact isFusionFrameWithBounds_erasedSubspace hW hΦ hA_pos hret hle

/-- Local erasure stability on any nontrivial inner product space `E`. -/
theorem isFusionFrameWithBounds_erasedSubspace_of_nontrivial [Nontrivial E]
    (hW : IsFusionFrameWithBounds W 1 C D) (hΦ : ∀ i, IsTight 𝕜 B₀ (Φ i))
    (hA_pos : ∀ i, 0 < A i) (hret : ∀ i (u : W i), A i * ‖u‖ ^ 2 ≤ ∑ k ∈ S i, ‖⟪Φ i k, u⟫_𝕜‖ ^ 2) :
    IsFusionFrameWithBounds (erasedSubspace Φ S) 1
      (C * Finset.univ.inf' Finset.univ_nonempty A / B₀)
      D := isFusionFrameWithBounds_erasedSubspace_of_exists_nontrivial hW hΦ hA_pos hret
  (exists_nontrivial_of_isFusionFrameWithBounds hW)

/-- Parseval local erasure bounds `((inf' univ A) / B₀, 1)` on any nontrivial space `E`. -/
theorem isFusionFrameWithBounds_erasedSubspace_of_parseval [Nontrivial E]
    (hW : IsParsevalFusionFrame W 1) (hΦ : ∀ i, IsTight 𝕜 B₀ (Φ i))
    (hA_pos : ∀ i, 0 < A i) (hret : ∀ i (u : W i), A i * ‖u‖ ^ 2 ≤ ∑ k ∈ S i, ‖⟪Φ i k, u⟫_𝕜‖ ^ 2) :
    IsFusionFrameWithBounds (erasedSubspace Φ S) 1 (Finset.univ.inf' Finset.univ_nonempty A / B₀)
      1 := by simpa only [one_mul] using
  isFusionFrameWithBounds_erasedSubspace_of_nontrivial hW.isFusionFrameWithBounds hΦ hA_pos hret

end ErasureTheorems

/-- Unconditional Parseval local erasure stability (without assuming `Nontrivial E`). -/
theorem isFusionFrame_erasedSubspace_of_parseval [Finite ι] [Nonempty ι] [∀ i, Fintype (κ i)]
    {B₀ : ℝ} {W : ι → Submodule 𝕜 E} [∀ i, (W i).HasOrthogonalProjection] {Φ : ∀ i, κ i → W i}
    {S : ∀ i, Finset (κ i)} {A : ι → ℝ} (hW : IsParsevalFusionFrame W 1)
    (hΦ : ∀ i, IsTight 𝕜 B₀ (Φ i)) (hA_pos : ∀ i, 0 < A i)
    (hret : ∀ i (u : W i), A i * ‖u‖ ^ 2 ≤ ∑ k ∈ S i, ‖⟪Φ i k, u⟫_𝕜‖ ^ 2) :
    IsFusionFrame (erasedSubspace Φ S) 1 := by
  have := Fintype.ofFinite ι; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hAmin : 0 < Finset.univ.inf' Finset.univ_nonempty A :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hA_pos i
  set c := min 1 (Finset.univ.inf' Finset.univ_nonempty A / B₀)
  refine ⟨c, 1, isFusionFrameWithBounds_one_fintype_iff.mpr
    ⟨lt_min zero_lt_one (div_pos hAmin (hΦ i₀).pos), min_le_left 1 _, fun x ↦ ?_⟩⟩
  have hbounds := erasedSubspace_energy_bounds hW.isFusionFrameWithBounds hΦ hA_pos hret x
  rw [one_mul] at hbounds
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_right 1 _) (sq_nonneg _)).trans hbounds.1,
    hbounds.2⟩
end LocalErasure

/-! ### Benchmark and separation witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section PlanarWitnesses
private lemma norm_starProjection_unit_span_sq {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1)
    (x : EuclideanSpace ℂ (Fin 2)) : ‖(ℂ ∙ v).starProjection x‖ ^ 2 = ‖⟪v, x⟫_ℂ‖ ^ 2 := by
  rw [Submodule.starProjection_unit_singleton ℂ hv x, norm_smul, hv, mul_one]

private lemma norm_sq_c2 (x : EuclideanSpace ℂ (Fin 2)) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Coordinate-axis one-dimensional subspaces `(ℂ ∙ e₀, ℂ ∙ e₁)` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def coordAxisSubspaceFinTwo (i : Fin 2) : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ℂ ∙ EuclideanSpace.single i (1 : ℂ)

/-- Definitional equation for `PaperLib.InnerProductSpace.coordAxisSubspaceFinTwo`. -/
theorem coordAxisSubspaceFinTwo_def (i : Fin 2) : coordAxisSubspaceFinTwo i =
    (ℂ ∙ EuclideanSpace.single i (1 : ℂ)) := by rfl

/-- The coordinate-axis subspaces on `EuclideanSpace ℂ (Fin 2)` are pairwise orthogonal. -/
theorem pairwise_isOrtho_coordAxisSubspaceFinTwo :
    Pairwise (Function.onFun Submodule.IsOrtho coordAxisSubspaceFinTwo) := by
  intro i j hij
  rw [Function.onFun, coordAxisSubspaceFinTwo_def, coordAxisSubspaceFinTwo_def,
    Submodule.isOrtho_span]
  rintro _ ⟨rfl⟩ _ ⟨rfl⟩; exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).2 hij

/-- The coordinate-axis subspaces span `EuclideanSpace ℂ (Fin 2)`. -/
theorem iSup_coordAxisSubspaceFinTwo_eq_top : ⨆ i, coordAxisSubspaceFinTwo i = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hx : x = x 0 • EuclideanSpace.single 0 (1 : ℂ) + x 1 • EuclideanSpace.single 1 (1 : ℂ) := by
    ext j; fin_cases j <;> simp
  rw [hx]; exact Submodule.add_mem _
    (Submodule.mem_iSup_of_mem 0 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
    (Submodule.mem_iSup_of_mem 1 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

/-- Benchmark witness: `coordAxisSubspaceFinTwo` is an unweighted Parseval fusion frame. -/
theorem isParsevalFusionFrame_coordAxisSubspaceFinTwo : IsParsevalFusionFrame
    coordAxisSubspaceFinTwo 1 := isParsevalFusionFrame_of_orthogonal_iSup_eq_top
  pairwise_isOrtho_coordAxisSubspaceFinTwo iSup_coordAxisSubspaceFinTwo_eq_top

/-- The unweighted fusion frame operator of `coordAxisSubspaceFinTwo` is `1`. -/
theorem fusionOp_coordAxisSubspaceFinTwo : fusionOp coordAxisSubspaceFinTwo 1 = 1 :=
  fusionOp_one_of_orthogonal_iSup_eq_top pairwise_isOrtho_coordAxisSubspaceFinTwo
  iSup_coordAxisSubspaceFinTwo_eq_top

/-- The three unit Mercedes–Benz vectors in `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def mercedesBenzVecFinTwo : Fin 3 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-1 / 2, (√3 : ℂ) / 2]
  | 2 => WithLp.toLp 2 ![-1 / 2, -(√3 : ℂ) / 2]

/-- Definitional values for `PaperLib.InnerProductSpace.mercedesBenzVecFinTwo`. -/
theorem mercedesBenzVecFinTwo_def : mercedesBenzVecFinTwo 0 = WithLp.toLp 2 ![1, 0] ∧
    mercedesBenzVecFinTwo 1 = WithLp.toLp 2 ![-1 / 2, (√3 : ℂ) / 2] ∧
    mercedesBenzVecFinTwo 2 = WithLp.toLp 2 ![-1 / 2, -(√3 : ℂ) / 2] := ⟨rfl, rfl, rfl⟩

/-- Three-line Mercedes–Benz subspace family `j ↦ ℂ ∙ mercedesBenzVecFinTwo j`. -/
noncomputable def mercedesBenzSubspaceFinTwo (j : Fin 3) : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ℂ ∙ mercedesBenzVecFinTwo j

/-- Definitional equation for `PaperLib.InnerProductSpace.mercedesBenzSubspaceFinTwo`. -/
theorem mercedesBenzSubspaceFinTwo_def (j : Fin 3) : mercedesBenzSubspaceFinTwo j =
    (ℂ ∙ mercedesBenzVecFinTwo j) := by rfl

private lemma norm_mercedesBenzVecFinTwo (j : Fin 3) : ‖mercedesBenzVecFinTwo j‖ = 1 := by
  have hs3 : ‖(√3 : ℂ)‖ = √3 := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  have hsq : ‖mercedesBenzVecFinTwo j‖ ^ 2 = 1 := by
    rw [norm_sq_c2 (mercedesBenzVecFinTwo j)]
    fin_cases j <;> simp only [mercedesBenzVecFinTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_div, norm_neg, norm_one, norm_zero, RCLike.norm_ofNat, hs3, div_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)] <;> norm_num
  nlinarith [norm_nonneg (mercedesBenzVecFinTwo j)]

/-- `mercedesBenzSubspaceFinTwo` is an unweighted `(3 / 2)`-tight fusion frame on `ℂ²`. -/
theorem isTightFusionFrameWithBound_mercedesBenzSubspaceFinTwo : IsTightFusionFrameWithBound
    mercedesBenzSubspaceFinTwo 1 (3 / 2) := by
  refine isTightFusionFrameWithBound_one_fintype_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_three, norm_sq_c2 x]
  simp_rw [mercedesBenzSubspaceFinTwo_def,
    norm_starProjection_unit_span_sq (norm_mercedesBenzVecFinTwo _) x]
  have h0 : ⟪mercedesBenzVecFinTwo 0, x⟫_ℂ = x 0 := by
    simp [mercedesBenzVecFinTwo, PiLp.inner_apply, Fin.sum_univ_two]
  have h1 : ⟪mercedesBenzVecFinTwo 1, x⟫_ℂ = -(1 / 2 : ℂ) * x 0 + ((√3 : ℂ) / 2) * x 1 := by
    simp [mercedesBenzVecFinTwo, PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]; ring
  have h2 : ⟪mercedesBenzVecFinTwo 2, x⟫_ℂ = -(1 / 2 : ℂ) * x 0 - ((√3 : ℂ) / 2) * x 1 := by
    simp [mercedesBenzVecFinTwo, PiLp.inner_apply, Fin.sum_univ_two, map_ofNat]; ring
  rw [h0, h1, h2]
  set a : ℂ := -(1 / 2 : ℂ) * x 0; set b : ℂ := ((√3 : ℂ) / 2) * x 1
  have hpara : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]; ring
  have ha : ‖a‖ ^ 2 = (1 / 4) * ‖x 0‖ ^ 2 := by
    simp only [a, norm_mul, norm_neg, norm_div, norm_one, RCLike.norm_ofNat, mul_pow]; ring
  have hs3 : ‖(√3 : ℂ)‖ = √3 := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  have hb : ‖b‖ ^ 2 = (3 / 4) * ‖x 1‖ ^ 2 := by
    simp only [b, norm_mul, norm_div, hs3, RCLike.norm_ofNat, mul_pow, div_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]; ring
  linarith

/-- `mercedesBenzSubspaceFinTwo` is an unweighted fusion frame on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isFusionFrame_mercedesBenzSubspaceFinTwo : IsFusionFrame mercedesBenzSubspaceFinTwo 1 :=
  isTightFusionFrameWithBound_mercedesBenzSubspaceFinTwo.isFusionFrame

/-- Separation witness: `mercedesBenzSubspaceFinTwo` is `(3 / 2)`-tight yet not Parseval. -/
theorem not_isParsevalFusionFrame_mercedesBenzSubspaceFinTwo : ¬ IsParsevalFusionFrame
    mercedesBenzSubspaceFinTwo 1 := by
  intro hp; let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀, norm_sq_c2]
  have hp_eq := isParsevalFusionFrame_one_fintype_iff.mp hp e₀
  have ht_eq := isTightFusionFrameWithBound_one_fintype_iff.mp
    isTightFusionFrameWithBound_mercedesBenzSubspaceFinTwo |>.2 e₀
  linarith

/-- Separation witness: `mercedesBenzSubspaceFinTwo` is not pairwise orthogonal. -/
theorem not_pairwise_isOrtho_mercedesBenzSubspaceFinTwo :
    ¬ Pairwise (Function.onFun Submodule.IsOrtho mercedesBenzSubspaceFinTwo) := by
  intro hpw
  have hinner := (hpw (by decide : (0 : Fin 3) ≠ 1)).inner_eq
    (Submodule.mem_span_singleton_self (mercedesBenzVecFinTwo 0))
    (Submodule.mem_span_singleton_self (mercedesBenzVecFinTwo 1))
  simp [mercedesBenzVecFinTwo, PiLp.inner_apply, Fin.sum_univ_two] at hinner

/-- Anisotropic positive weights `(1, 2)` on `Fin 2`. -/
def anisotropicWeightFinTwo : Fin 2 → ℝ := ![1, 2]

/-- Definitional equation for `PaperLib.InnerProductSpace.anisotropicWeightFinTwo`. -/
theorem anisotropicWeightFinTwo_def : anisotropicWeightFinTwo = ![1, 2] := by rfl

private lemma sum_coordAxis_anisotropic_sq (x : EuclideanSpace ℂ (Fin 2)) :
    ∑ i : Fin 2,
      anisotropicWeightFinTwo i ^ 2 * ‖(coordAxisSubspaceFinTwo i).starProjection x‖ ^ 2 =
        ‖x 0‖ ^ 2 + 4 * ‖x 1‖ ^ 2 := by
  have hn := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1
  rw [Fin.sum_univ_two, coordAxisSubspaceFinTwo_def, coordAxisSubspaceFinTwo_def,
    norm_starProjection_unit_span_sq (hn 0) x, norm_starProjection_unit_span_sq (hn 1) x,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp only [anisotropicWeightFinTwo, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, one_mul]
  ring

/-- `coordAxisSubspaceFinTwo` with weights `(1, 2)` has exact fusion frame bounds `(1, 4)`. -/
theorem isFusionFrameWithBounds_coordAxisSubspaceFinTwo_anisotropicWeight : IsFusionFrameWithBounds
    coordAxisSubspaceFinTwo anisotropicWeightFinTwo 1 4 := by
  refine isFusionFrameWithBounds_fintype_iff.mpr ⟨fun i ↦ by
    fin_cases i <;> simp [anisotropicWeightFinTwo], by norm_num, by norm_num, fun x ↦ ?_⟩
  rw [sum_coordAxis_anisotropic_sq, norm_sq_c2 x]
  constructor <;> nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]

/-- `coordAxisSubspaceFinTwo` with weights `(1, 2)` is a fusion frame on `ℂ²`. -/
theorem isFusionFrame_coordAxisSubspaceFinTwo_anisotropicWeight : IsFusionFrame
    coordAxisSubspaceFinTwo anisotropicWeightFinTwo :=
  isFusionFrameWithBounds_coordAxisSubspaceFinTwo_anisotropicWeight.isFusionFrame

/-- Separation witness: `(coordAxisSubspaceFinTwo, ![1, 2])` is not `C`-tight for any `C : ℝ`. -/
theorem not_isTightFusionFrameWithBound_coordAxisSubspaceFinTwo_anisotropicWeight (C : ℝ) :
    ¬ IsTightFusionFrameWithBound coordAxisSubspaceFinTwo anisotropicWeightFinTwo C := by
  intro hC
  let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h0 := (isTightFusionFrameWithBound_fintype_iff.mp hC).2.2 e₀
  have h1 := (isTightFusionFrameWithBound_fintype_iff.mp hC).2.2 e₁
  rw [sum_coordAxis_anisotropic_sq, norm_sq_c2 e₀] at h0
  rw [sum_coordAxis_anisotropic_sq, norm_sq_c2 e₁] at h1; simp [e₀, e₁] at h0 h1; linarith

/-- Single-axis subspace family `Fin 1 → Submodule ℂ (EuclideanSpace ℂ (Fin 2))` (`0 ↦ ℂ ∙ e₀`). -/
noncomputable def singleAxisSubspaceFinTwo : Fin 1 → Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
  fun _ ↦ ℂ ∙ EuclideanSpace.single 0 (1 : ℂ)

/-- Definitional equation for `PaperLib.InnerProductSpace.singleAxisSubspaceFinTwo`. -/
theorem singleAxisSubspaceFinTwo_def (i : Fin 1) : singleAxisSubspaceFinTwo i =
    (ℂ ∙ EuclideanSpace.single 0 (1 : ℂ)) := by rfl

/-- Non-fusion witness: `singleAxisSubspaceFinTwo` is not a fusion frame for any weight `w`. -/
theorem not_isFusionFrame_singleAxisSubspaceFinTwo (w : Fin 1 → ℝ) :
    ¬ IsFusionFrame singleAxisSubspaceFinTwo w := by
  rintro ⟨C, D, hCD⟩
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 (1 : ℂ)
  have he₁ : ‖e₁‖ ^ 2 = 1 := by rw [(EuclideanSpace.orthonormal_single (𝕜 := ℂ)).1 1]; norm_num
  have horth : e₁ ∈ (singleAxisSubspaceFinTwo 0)ᗮ := by
    rw [singleAxisSubspaceFinTwo_def, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).2 (by decide)
  have hp0 := (singleAxisSubspaceFinTwo 0).starProjection_apply_eq_zero_iff.mpr horth
  have hlo := (isFusionFrameWithBounds_fintype_iff.mp hCD).2.2.2 e₁ |>.1
  rw [Fin.sum_univ_one, hp0, norm_zero, he₁] at hlo; nlinarith [hCD.lower_pos]
end PlanarWitnesses

end PaperLib.InnerProductSpace
end FusionFrameCore
