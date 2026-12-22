module

public import PaperLib.RingTheory.StanleyDepth.HilbertDepth
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.LaurentSeries

import PaperLib.RingTheory.KrullDimension.ModuleSupport
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Hilbert–Poincaré Series and Krull Dimension of $\mathbb{Z}$-Graded Modules

Piecewise finiteness and degree lower bounds for finitely generated $\mathbb{Z}$-graded modules
over $S = K[x_i : i \in \sigma]$, module Krull dimension `zModuleDim`, formal power-series and
Laurent Hilbert–Poincaré series, shift and exactness formulas, and closed rational evaluations.

## Main declarations

- `MvPolynomial.IsMonomialIdeal.isHomogeneous_zGradedPiece`,
  `MvPolynomial.exists_zGradedPiece_eq_bot_of_lt`,
  `MvPolynomial.moduleFinite_zGradedPiece`,
  `MvPolynomial.instModuleFiniteSubmoduleZGradedPiece`,
  `MvPolynomial.instModuleFiniteQuotientZGradedPiece`,
  `MvPolynomial.instModuleFiniteShiftZGradedPiece`,
  `MvPolynomial.instModuleFiniteProdZGradedPiece`,
  `MvPolynomial.instModuleFinitePiZGradedPiece`, `MvPolynomial.GradedAlgRetract.piece_of_neg`:
  homogeneity, degree lower bound, and piece finiteness.
- `MvPolynomial.zModuleDim`, `MvPolynomial.zModuleDim_spec`, `MvPolynomial.zModuleDim_le_card`,
  `MvPolynomial.zModuleDim_self`, `MvPolynomial.zModuleDim_coordVarIdeal_univ`,
  `MvPolynomial.zModuleDim_quotient_coordVarIdeal_univ`: module Krull dimension over $S$.
- `MvPolynomial.zHilbertPowerSeries`, `MvPolynomial.zHilbertPoincareSeries`,
  `MvPolynomial.coe_zHilbertPowerSeries_eq_zHilbertPoincareSeries`,
  `MvPolynomial.zHilbertPoincareSeries_shiftZGradedPiece`,
  `MvPolynomial.zHilbertPowerSeries_shiftZGradedPiece_natCast`,
  `MvPolynomial.zHilbertPowerSeries_prodZGradedPiece`,
  `MvPolynomial.zHilbertPowerSeries_piZGradedPiece`,
  `MvPolynomial.zHilbertPowerSeries_eq_add_of_exact`: power/Laurent Hilbert series and exactness.
- `MvPolynomial.zHilbertPowerSeries_zGradedPiece_mul`,
  `MvPolynomial.zHilbertPowerSeries_retract_piece_mul`,
  `MvPolynomial.zHilbertPoincareSeries_of_isHilbertDecomposition`,
  `MvPolynomial.zHilbertPowerSeries_quotient_coordVarIdeal_univ`,
  `MvPolynomial.zHilbertPowerSeries_coordVarIdeal_univ_add_one`,
  `MvPolynomial.zHilbertPowerSeries_coordVarIdeal_univ_add_one_mul`: closed rational identities.

## References

* Adrian Popescu, *An algorithm to compute the Hilbert depth*, arXiv:1307.6084 (2013) (source
  licensed under CC-PDDC).
-/

@[expose] public section

open DirectSum
open scoped LaurentSeries Pointwise

namespace MvPolynomial

/-! ### 1. Piece finiteness and lower degree bound -/

/-- Every monomial ideal `I : Ideal (MvPolynomial σ K)` is homogeneous for `zGradedPiece K σ`. -/
theorem IsMonomialIdeal.isHomogeneous_zGradedPiece {K σ : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    I.IsHomogeneous (zGradedPiece K σ) := by
  intro d p hp
  have hdec : (DirectSum.decompose (zGradedPiece K σ) p d : MvPolynomial σ K) = ∑ α ∈ p.support,
      (DirectSum.decompose (zGradedPiece K σ) (monomial α (p.coeff α)) d : MvPolynomial σ K) := by
    conv_lhs => rw [(support_sum_monomial_coeff p).symm]
    rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
  rw [hdec]; refine Submodule.sum_mem I fun α hα ↦ ?_
  have hmon_mem : monomial α (p.coeff α) ∈ I := by
    have hmul : monomial α (p.coeff α) = C (p.coeff α) * monomial α 1 := by
      rw [C_mul_monomial, mul_one]
    exact hmul ▸ I.mul_mem_left (C (p.coeff α)) (isMonomialIdeal_iff.mp hI hp α hα)
  by_cases hdeg : totalIntDegree (natToIntMultigrade α) = d
  · rwa [DirectSum.decompose_of_mem_same (zGradedPiece K σ)
      (hdeg ▸ monomial_mem_zGradedPiece α (p.coeff α))]
  · rw [DirectSum.decompose_of_mem_ne (zGradedPiece K σ)
      (monomial_mem_zGradedPiece α (p.coeff α)) hdeg]
    exact I.zero_mem

section GradedFG
variable {K : Type*} (σ : Type*) {M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [Module (MvPolynomial σ K) M]

private lemma homogeneous_smul_decomp_eq (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] [∀ (i : ℤ) (x : ↥(ℳ i)), Decidable (x ≠ 0)]
    {s : Finset M} (hs : Submodule.span (MvPolynomial σ K) (s : Set M) = ⊤) {d : ℤ} {x : M}
    (hx : x ∈ ℳ d) :
    ∃ f : M → MvPolynomial σ K, x = ∑ m ∈ s, ∑ c ∈ (DirectSum.decompose ℳ m).support,
      (DirectSum.decompose (zGradedPiece K σ) (f m) (d - c) : MvPolynomial σ K) •
        (DirectSum.decompose ℳ m c : M) := by
  obtain ⟨f, -, hfx⟩ := Submodule.mem_span_finset.mp (hs ▸ Submodule.mem_top : x ∈ _)
  refine ⟨f, ?_⟩
  let proj : M →+ M :=
    { toFun := fun z ↦ (DirectSum.decompose ℳ z d : M), map_zero' := by simp,
      map_add' := fun _ _ ↦ by simp }
  have hproj_x : proj x = x := DirectSum.decompose_of_mem_same ℳ hx
  conv_lhs => rw [← hproj_x, ← hfx]
  rw [map_sum proj]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm_eq : f m • m =
      ∑ c ∈ (DirectSum.decompose ℳ m).support, f m • (DirectSum.decompose ℳ m c : M) :=
    (congrArg (f m • ·) (DirectSum.sum_support_decompose ℳ m).symm).trans Finset.smul_sum
  rw [hm_eq, map_sum proj]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsmul := DirectSum.coe_decompose_smul_add_of_right_mem
    (zGradedPiece K σ) ℳ (a := f m) (i := d - c) (DirectSum.decompose ℳ m c).property
  rw [sub_add_cancel] at hsmul; exact hsmul

/-- Every finitely generated $\mathbb{Z}$-graded `MvPolynomial σ K`-module is bounded below. -/
theorem exists_zGradedPiece_eq_bot_of_lt [Module.Finite (MvPolynomial σ K) M]
    (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] : ∃ d₀ : ℤ, ∀ d < d₀, ℳ d = ⊥ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := MvPolynomial σ K) (M := M)
  let D : Finset ℤ := s.biUnion fun m ↦ (DirectSum.decompose ℳ m).support
  by_cases hD : D.Nonempty
  · refine ⟨D.min' hD, fun d hd ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
    obtain ⟨f, hfx⟩ := homogeneous_smul_decomp_eq σ ℳ hs hx; rw [Submodule.mem_bot, hfx]
    refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun c hc ↦ ?_
    have hc_ge : D.min' hD ≤ c := Finset.min'_le D c (Finset.mem_biUnion.mpr ⟨m, hm, hc⟩)
    let q : MvPolynomial σ K := DirectSum.decompose (zGradedPiece K σ) (f m) (d - c)
    have hq : q ∈ zGradedPiece K σ (d - c) := Subtype.prop _
    rw [zGradedPiece_of_neg (by omega), Submodule.mem_bot] at hq; exact smul_eq_zero_of_left hq _
  · refine ⟨0, fun d _ ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
    obtain ⟨f, hfx⟩ := homogeneous_smul_decomp_eq σ ℳ hs hx; rw [Submodule.mem_bot, hfx]
    exact Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun c hc ↦
      absurd ⟨c, Finset.mem_biUnion.mpr ⟨m, hm, hc⟩⟩ hD

/-- Over `[CommRing K] [Finite σ]`, every piece `ℳ d` of a finite $\mathbb{Z}$-graded module is
finitely generated over `K`. -/
theorem moduleFinite_zGradedPiece [Finite σ] [IsScalarTower K (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (d : ℤ) : Module.Finite K (ℳ d) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := MvPolynomial σ K) (M := M)
  let idx := s.sigma fun m ↦ (DirectSum.decompose ℳ m).support
  let termMap (p : idx) : zGradedPiece K σ (d - p.val.2) →ₗ[K] ℳ d :=
    { toFun := fun g ↦ ⟨g.val • (DirectSum.decompose ℳ p.val.1 p.val.2 : M), by
        have hm := SetLike.GradedSMul.smul_mem g.property
            (DirectSum.decompose ℳ p.val.1 p.val.2).property
        rwa [vadd_eq_add, sub_add_cancel] at hm⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext (add_smul g₁.val g₂.val _)
      map_smul' := fun r g ↦ Subtype.ext (smul_assoc r g.val _) }
  let Φ : (∀ p : idx, zGradedPiece K σ (d - p.val.2)) →ₗ[K] ℳ d :=
    ∑ p : idx, (termMap p).comp (LinearMap.proj p)
  refine Module.Finite.of_surjective Φ fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨f, hfx⟩ := homogeneous_smul_decomp_eq σ ℳ hs hx
  refine ⟨fun p ↦ DirectSum.decompose (zGradedPiece K σ) (f p.val.1) (d - p.val.2), Subtype.ext ?_⟩
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  change (∑ p ∈ idx.attach, (DirectSum.decompose (zGradedPiece K σ) (f p.val.1) (d - p.val.2) :
    MvPolynomial σ K) • (DirectSum.decompose ℳ p.val.1 p.val.2 : M)) = x
  rw [Finset.sum_attach idx (fun q ↦
    (DirectSum.decompose (zGradedPiece K σ) (f q.1) (d - q.2) : MvPolynomial σ K) •
      (DirectSum.decompose ℳ q.1 q.2 : M))]
  simpa [idx, Finset.sum_sigma'] using hfx.symm

end GradedFG

section InducedPieceFiniteness
variable {K σ M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [Module (MvPolynomial σ K) M] [IsScalarTower K (MvPolynomial σ K) M]

/-- Over `[CommRing K] [IsNoetherianRing K]`, `submoduleZGradedPiece` inherits `Module.Finite K`. -/
instance instModuleFiniteSubmoduleZGradedPiece [IsNoetherianRing K] (ℳ : ℤ → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) (d : ℤ) [Module.Finite K (ℳ d)] :
    Module.Finite K (submoduleZGradedPiece ℳ U d) := by
  let ι : submoduleZGradedPiece ℳ U d →ₗ[K] ℳ d :=
    (((U.subtype.restrictScalars K).comp (submoduleZGradedPiece ℳ U d).subtype).codRestrict
      (ℳ d)) fun u ↦ mem_submoduleZGradedPiece_iff.mp u.property
  have : IsNoetherian K (ℳ d) := isNoetherian_of_isNoetherianRing_of_finite K ↥(ℳ d)
  exact Module.Finite.of_injective ι fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥(ℳ d) → M) h))

/-- Over `[CommRing K]`, `quotientZGradedPiece` inherits `Module.Finite K` from `ℳ`. -/
instance instModuleFiniteQuotientZGradedPiece (ℳ : ℤ → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) (d : ℤ) [Module.Finite K (ℳ d)] :
    Module.Finite K (quotientZGradedPiece ℳ U d) := by
  let π : ℳ d →ₗ[K] quotientZGradedPiece ℳ U d :=
    (((U.mkQ.restrictScalars K).comp (ℳ d).subtype).codRestrict
      (quotientZGradedPiece ℳ U d)) fun x ↦ mk_mem_quotientZGradedPiece U x.property
  refine Module.Finite.of_surjective π fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨x, hx, rfl⟩ := mem_quotientZGradedPiece_iff.mp hy; exact ⟨⟨x, hx⟩, rfl⟩

end InducedPieceFiniteness

/-- `shiftZGradedPiece ℳ s` inherits `Module.Finite K` at degree `d` from `ℳ (d - s)`. -/
instance instModuleFiniteShiftZGradedPiece {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (ℳ : ℤ → Submodule K M) (s d : ℤ) [Module.Finite K (ℳ (d - s))] :
    Module.Finite K (shiftZGradedPiece ℳ s d) := by
  rw [shiftZGradedPiece_apply]; infer_instance

/-- `TauCeti.Graded.prod ℳ₁ ℳ₂ d` inherits `Module.Finite K` from `ℳ₁ d` and `ℳ₂ d`. -/
instance instModuleFiniteProdZGradedPiece {K M₁ M₂ : Type*} [CommRing K] [AddCommGroup M₁]
    [Module K M₁] [AddCommGroup M₂] [Module K M₂] (ℳ₁ : ℤ → Submodule K M₁)
    (ℳ₂ : ℤ → Submodule K M₂) (d : ℤ) [Module.Finite K (ℳ₁ d)] [Module.Finite K (ℳ₂ d)] :
    Module.Finite K (TauCeti.Graded.prod ℳ₁ ℳ₂ d) := by
  rw [TauCeti.Graded.prod_apply]
  exact Module.Finite.equiv ((ℳ₁ d).prodEquiv (ℳ₂ d)).symm

/-- `piZGradedPiece ℳ d` inherits `Module.Finite K` from its finite family of components. -/
instance instModuleFinitePiZGradedPiece {K ι : Type*} [CommRing K] [Finite ι]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
    (ℳ : ∀ i, ℤ → Submodule K (N i)) (d : ℤ) [∀ i, Module.Finite K (ℳ i d)] :
    Module.Finite K (piZGradedPiece ℳ d) := by
  let e : (∀ i, ℳ i d) ≃ₗ[K] piZGradedPiece ℳ d :=
    { toFun := fun y ↦ ⟨fun i ↦ (y i).val, mem_piZGradedPiece_iff.mpr fun i ↦ (y i).property⟩
      invFun := fun x i ↦ ⟨x.val i, mem_piZGradedPiece_iff.mp x.property i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.equiv e

/-- For any $\mathbb{Z}$-graded algebra retract `ρ`, `ρ.piece d = ⊥` in negative degrees `d < 0`. -/
theorem GradedAlgRetract.piece_of_neg {K σ : Type*} [CommRing K]
    (ρ : GradedAlgRetract (zGradedPiece K σ)) {d : ℤ} (hd : d < 0) : ρ.piece d = ⊥ := by
  rw [eq_bot_iff]; intro y hy; rw [Submodule.mem_bot]
  have hm := ρ.mem_piece_iff.mp hy
  rw [zGradedPiece_of_neg hd, Submodule.mem_bot] at hm
  exact GradedAlgRetract.RetractModule.ext (Subtype.ext hm)

/-! ### 2. Module Krull dimension `zModuleDim` -/

section ZModuleDim
variable (K σ M : Type*) [CommRing K] [AddCommGroup M] [Module (MvPolynomial σ K) M]

/-- $\mathbb{N}$-valued Krull dimension $\dim M$ of an `MvPolynomial σ K`-module `M`. -/
noncomputable def zModuleDim : ℕ := by
  classical
  exact if h : ∃ k : ℕ, Module.supportDim (MvPolynomial σ K) M = (k : WithBot ℕ∞) then h.choose
    else 0

/-- Definitional unfolding of `MvPolynomial.zModuleDim`. -/
lemma zModuleDim_def : zModuleDim K σ M =
    @dite ℕ (∃ k : ℕ, Module.supportDim (MvPolynomial σ K) M = (k : WithBot ℕ∞))
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

@[simp, grind =] theorem zModuleDim_of_subsingleton [Subsingleton M] : zModuleDim K σ M = 0 := by
  rw [zModuleDim_def]; split_ifs with h
  · obtain ⟨k, hk⟩ := h
    rw [Module.supportDim_eq_bot_of_subsingleton] at hk; exact absurd hk WithBot.bot_ne_coe
  · rfl

end ZModuleDim

/-- If `Module.supportDim (MvPolynomial σ K) M = (k : WithBot ℕ∞)`, then `k = zModuleDim K σ M`. -/
theorem eq_zModuleDim_of_supportDim_eq {K σ M : Type*} [CommRing K] [AddCommGroup M]
    [Module (MvPolynomial σ K) M] {k : ℕ}
    (h : Module.supportDim (MvPolynomial σ K) M = (k : WithBot ℕ∞)) : k = zModuleDim K σ M := by
  rw [zModuleDim_def]; split_ifs with hex
  · exact Nat.cast_injective (R := WithBot ℕ∞) (h.symm.trans hex.choose_spec)
  · exact absurd ⟨k, h⟩ hex

/-- `zModuleDim` is invariant under `MvPolynomial σ K`-linear equivalences. -/
theorem zModuleDim_congr {K σ M N : Type*} [CommRing K] [AddCommGroup M]
    [Module (MvPolynomial σ K) M] [AddCommGroup N] [Module (MvPolynomial σ K) N]
    (e : M ≃ₗ[MvPolynomial σ K] N) : zModuleDim K σ M = zModuleDim K σ N :=
  congrArg (fun x : WithBot ℕ∞ ↦ @dite ℕ (∃ k : ℕ, x = (k : WithBot ℕ∞))
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)) (Module.supportDim_eq_of_equiv e)

section ZModuleDimField
variable (K σ : Type*) [Field K]

/-- Over `[Field K] [Finite σ]`, `(zModuleDim K σ M : WithBot ℕ∞) = Module.supportDim S M` for
nontrivial `M`. -/
theorem zModuleDim_spec (M : Type*) [Finite σ] [AddCommGroup M] [Module (MvPolynomial σ K) M]
    [Nontrivial M] : (zModuleDim K σ M : WithBot ℕ∞) = Module.supportDim (MvPolynomial σ K) M := by
  have hdim : ringKrullDim (MvPolynomial σ K) = (Nat.card σ : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add]
  have : FiniteRingKrullDim (MvPolynomial σ K) := finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨hdim ▸ WithBot.coe_ne_bot, hdim ▸ fun h ↦ ENat.natCast_ne_top _ (WithBot.coe_inj.mp h)⟩
  obtain ⟨k, hk⟩ := Module.exists_supportDim_eq_natCast (R := MvPolynomial σ K) (M := M)
  rw [← eq_zModuleDim_of_supportDim_eq hk, hk]

/-- Over `[Field K] [Fintype σ]`, `zModuleDim K σ M ≤ Fintype.card σ`. -/
theorem zModuleDim_le_card (M : Type*) [Fintype σ] [AddCommGroup M]
    [Module (MvPolynomial σ K) M] : zModuleDim K σ M ≤ Fintype.card σ := by
  rcases subsingleton_or_nontrivial M with hsub | hnt
  · simp
  · refine Nat.cast_le (α := WithBot ℕ∞).mp ((zModuleDim_spec K σ M).trans_le
      ((Module.supportDim_le_ringKrullDim (MvPolynomial σ K) M).trans_eq ?_))
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card]

@[simp, grind =] theorem zModuleDim_self [Fintype σ] :
    zModuleDim K σ (MvPolynomial σ K) = Fintype.card σ :=
  (eq_zModuleDim_of_supportDim_eq <| by
    rw [Module.supportDim_self_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card]).symm

/-- Over `[Field K] [Fintype σ] [Nonempty σ]`, `coordVarIdeal K Set.univ` has `zModuleDim = |σ|`. -/
theorem zModuleDim_coordVarIdeal_univ [Fintype σ] [Nonempty σ] :
    zModuleDim K σ ↥(coordVarIdeal K (Set.univ : Set σ)) = Fintype.card σ := by
  let 𝔪 : Ideal (MvPolynomial σ K) := coordVarIdeal K (Set.univ : Set σ)
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have hXi₀ : (X i₀ : MvPolynomial σ K) ∈ 𝔪 := by
    change X i₀ ∈ coordVarIdeal K (Set.univ : Set σ)
    rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨i₀, Set.mem_univ i₀, rfl⟩
  have : Nontrivial ↥𝔪 := ⟨⟨0, ⟨X i₀, hXi₀⟩, fun h ↦ X_ne_zero i₀ (congrArg Subtype.val h).symm⟩⟩
  refine (eq_zModuleDim_of_supportDim_eq ?_).symm
  rw [Module.supportDim_of_isTorsionFree (MvPolynomial σ K) ↥𝔪,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card]

@[simp, grind =] theorem zModuleDim_quotient_coordVarIdeal_univ :
    zModuleDim K σ (MvPolynomial σ K ⧸ coordVarIdeal K (Set.univ : Set σ)) = 0 :=
  (eq_zModuleDim_of_supportDim_eq <| (Module.supportDim_quotient_eq_ringKrullDim _).trans
    (ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
      inferInstance))).symm

end ZModuleDimField

/-! ### 3. Hilbert–Poincaré power series and Laurent series -/

section BasicSeries
variable (K : Type*) [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]

/-- Formal power-series Hilbert–Poincaré series $\sum_{n=0}^\infty (\mathrm{finrank}_K M_n) X^n$. -/
noncomputable def zHilbertPowerSeries (ℳ : ℤ → Submodule K M) : PowerSeries ℤ :=
  PowerSeries.mk fun n : ℕ ↦ (Module.finrank K (ℳ n) : ℤ)

/-- Definitional unfolding of `MvPolynomial.zHilbertPowerSeries`. -/
lemma zHilbertPowerSeries_def (ℳ : ℤ → Submodule K M) :
    zHilbertPowerSeries K ℳ = PowerSeries.mk fun n : ℕ ↦ (Module.finrank K (ℳ n) : ℤ) := rfl

@[simp, grind =] theorem coeff_zHilbertPowerSeries (ℳ : ℤ → Submodule K M) (n : ℕ) :
    PowerSeries.coeff n (zHilbertPowerSeries K ℳ) = (Module.finrank K (ℳ n) : ℤ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem zHilbertPowerSeries_of_subsingleton [Nontrivial K] [Subsingleton M]
    (ℳ : ℤ → Submodule K M) : zHilbertPowerSeries K ℳ = 0 := by
  ext n
  rw [coeff_zHilbertPowerSeries, Module.finrank_zero_of_subsingleton, Nat.cast_zero, map_zero]

/-- Formal Laurent Hilbert–Poincaré series $\sum_{d \in \mathbb{Z}} (\mathrm{finrank}_K M_d) X^d$ in
`LaurentSeries ℤ`, defined via `HahnSeries.ofSuppBddBelow` when bounded below and `0` otherwise. -/
noncomputable def zHilbertPoincareSeries (ℳ : ℤ → Submodule K M) : LaurentSeries ℤ := by
  classical
  exact if h : BddBelow (Function.support fun d : ℤ ↦ (Module.finrank K (ℳ d) : ℤ)) then
    HahnSeries.ofSuppBddBelow (fun d : ℤ ↦ (Module.finrank K (ℳ d) : ℤ)) h
  else 0

/-- Definitional unfolding of `MvPolynomial.zHilbertPoincareSeries`. -/
lemma zHilbertPoincareSeries_def (ℳ : ℤ → Submodule K M) :
    zHilbertPoincareSeries K ℳ = @dite (LaurentSeries ℤ)
      (BddBelow (Function.support fun d : ℤ ↦ (Module.finrank K (ℳ d) : ℤ)))
      (Classical.propDecidable _)
      (fun h ↦ HahnSeries.ofSuppBddBelow (fun d : ℤ ↦ (Module.finrank K (ℳ d) : ℤ)) h)
      (fun _ ↦ 0) := rfl

end BasicSeries

section CoeffAndShift
variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]

private lemma coeff_zHilbertPoincareSeries_of_bddBelow_support {ℳ : ℤ → Submodule K M}
    (hbdd : BddBelow (Function.support fun d : ℤ ↦ (Module.finrank K (ℳ d) : ℤ))) (d : ℤ) :
    (zHilbertPoincareSeries K ℳ).coeff d = (Module.finrank K (ℳ d) : ℤ) := by
  rw [zHilbertPoincareSeries_def]; split_ifs
  exact congrFun HahnSeries.coeff_ofSuppBddBelow d

/-- Over `[CommRing K] [Nontrivial K]`, whenever `ℳ d = ⊥` for all `d < d₀`, the `d`-th Laurent
coefficient of `zHilbertPoincareSeries K ℳ` equals `(Module.finrank K (ℳ d) : ℤ)`. -/
theorem coeff_zHilbertPoincareSeries_of_bddBelow [Nontrivial K] {ℳ : ℤ → Submodule K M}
    (hbdd : ∃ d₀ : ℤ, ∀ d < d₀, ℳ d = ⊥) (d : ℤ) :
    (zHilbertPoincareSeries K ℳ).coeff d = (Module.finrank K (ℳ d) : ℤ) := by
  obtain ⟨d₀, hd₀⟩ := hbdd
  refine coeff_zHilbertPoincareSeries_of_bddBelow_support ⟨d₀, fun c hc ↦ ?_⟩ d
  by_contra! hlt; apply hc; dsimp only; rw [hd₀ c hlt, finrank_bot, Nat.cast_zero]

/-- For every finite $\mathbb{Z}$-graded `MvPolynomial σ K`-module `(M, ℳ)` over `[CommRing K]
[Nontrivial K]`, `(zHilbertPoincareSeries K ℳ).coeff d = (Module.finrank K (ℳ d) : ℤ)`. -/
theorem coeff_zHilbertPoincareSeries (σ : Type*) [Nontrivial K] [Module (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (d : ℤ) :
    (zHilbertPoincareSeries K ℳ).coeff d = (Module.finrank K (ℳ d) : ℤ) :=
  coeff_zHilbertPoincareSeries_of_bddBelow (exists_zGradedPiece_eq_bot_of_lt σ ℳ) d

variable (K) in
@[simp, grind =] theorem zHilbertPoincareSeries_of_subsingleton [Subsingleton M]
    (ℳ : ℤ → Submodule K M) : zHilbertPoincareSeries K ℳ = 0 := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · rw [zHilbertPoincareSeries_def]; split_ifs with h
    · obtain ⟨b, hb⟩ := h; have := hb (a := b - 1) (by simp [Module.finrank_subsingleton]); omega
    · rfl
  · ext d; rw [coeff_zHilbertPoincareSeries_of_bddBelow ⟨0, fun _ _ ↦ Subsingleton.elim _ _⟩,
      Module.finrank_zero_of_subsingleton, Nat.cast_zero, HahnSeries.coeff_zero]

/-- When `ℳ d = ⊥` for all `d < 0` over `[CommRing K] [Nontrivial K]`, coercing
`zHilbertPowerSeries K ℳ` to `LaurentSeries ℤ` yields `zHilbertPoincareSeries K ℳ`. -/
theorem coe_zHilbertPowerSeries_eq_zHilbertPoincareSeries [Nontrivial K] {ℳ : ℤ → Submodule K M}
    (hneg : ∀ d < 0, ℳ d = ⊥) :
    ((zHilbertPowerSeries K ℳ : PowerSeries ℤ) : LaurentSeries ℤ) = zHilbertPoincareSeries K ℳ := by
  ext d; rw [PowerSeries.coeff_coe, coeff_zHilbertPoincareSeries_of_bddBelow ⟨0, hneg⟩]
  split_ifs with hd
  · rw [hneg d hd, finrank_bot, Nat.cast_zero]
  · rw [coeff_zHilbertPowerSeries, Int.natAbs_of_nonneg (not_lt.mp hd)]

variable (K) in
@[simp, grind =] theorem zHilbertPoincareSeries_shiftZGradedPiece (ℳ : ℤ → Submodule K M) (s : ℤ) :
    zHilbertPoincareSeries K (shiftZGradedPiece ℳ s) =
      HahnSeries.single s 1 * zHilbertPoincareSeries K ℳ := by
  have hiff : BddBelow (Function.support fun d : ℤ ↦
        (Module.finrank K (shiftZGradedPiece ℳ s d) : ℤ)) ↔
      BddBelow (Function.support fun d : ℤ ↦ (Module.finrank K (ℳ d) : ℤ)) :=
    ⟨fun ⟨b, hb⟩ ↦ ⟨b - s, fun c hc ↦ by
      have hc' : c + s ∈ Function.support fun d : ℤ ↦
          (Module.finrank K (shiftZGradedPiece ℳ s d) : ℤ) := by
        rw [Function.mem_support] at hc ⊢; rwa [shiftZGradedPiece_apply, add_sub_cancel_right]
      have := hb hc'; omega⟩,
     fun ⟨b, hb⟩ ↦ ⟨b + s, fun c hc ↦ by
      have hc' : c - s ∈ Function.support fun d : ℤ ↦ (Module.finrank K (ℳ d) : ℤ) := by
        rw [Function.mem_support] at hc ⊢; rwa [shiftZGradedPiece_apply] at hc
      have := hb hc'; omega⟩⟩
  by_cases hbdd : BddBelow (Function.support fun d : ℤ ↦ (Module.finrank K (ℳ d) : ℤ))
  · ext d; rw [coeff_zHilbertPoincareSeries_of_bddBelow_support (hiff.mpr hbdd),
      HahnSeries.coeff_single_mul, one_mul, coeff_zHilbertPoincareSeries_of_bddBelow_support hbdd,
      shiftZGradedPiece_apply]
  · have hnot := mt hiff.mp hbdd
    have hl : zHilbertPoincareSeries K (shiftZGradedPiece ℳ s) = 0 := by
      rw [zHilbertPoincareSeries_def]; split_ifs; rfl
    have hr : zHilbertPoincareSeries K ℳ = 0 := by rw [zHilbertPoincareSeries_def]; split_ifs; rfl
    rw [hl, hr, mul_zero]

/-- Shifting a nonnegatively graded family `ℳ` (`∀ d < 0, ℳ d = ⊥`) upward by `(a : ℕ)` multiplies
`zHilbertPowerSeries K ℳ` by `PowerSeries.X ^ a`. -/
theorem zHilbertPowerSeries_shiftZGradedPiece_natCast [Nontrivial K] {ℳ : ℤ → Submodule K M}
    (hneg : ∀ d < 0, ℳ d = ⊥) (a : ℕ) :
    zHilbertPowerSeries K (shiftZGradedPiece ℳ (a : ℤ)) =
      PowerSeries.X ^ a * zHilbertPowerSeries K ℳ := by
  ext n; rw [coeff_zHilbertPowerSeries, PowerSeries.coeff_X_pow_mul', shiftZGradedPiece_apply]
  split_ifs with han
  · rw [coeff_zHilbertPowerSeries, show (n : ℤ) - (a : ℤ) = ((n - a : ℕ) : ℤ) by omega]
  · rw [hneg ((n : ℤ) - (a : ℤ)) (by omega), finrank_bot, Nat.cast_zero]

private noncomputable def pieceLinearEquiv {N : Type*} [AddCommGroup N] [Module K N]
    {ℳ : ℤ → Submodule K M} {𝒩 : ℤ → Submodule K N} (e : M ≃ₗ[K] N)
    (he : ∀ d x, x ∈ ℳ d ↔ e x ∈ 𝒩 d) (d : ℤ) : ℳ d ≃ₗ[K] 𝒩 d where
  toFun x := ⟨e x.val, (he d x.val).mp x.property⟩
  invFun y := ⟨e.symm y.val, (he d _).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x₁ x₂ := Subtype.ext (map_add e x₁.val x₂.val)
  map_smul' c x := Subtype.ext (map_smul e c x.val)

/-- `zHilbertPowerSeries` is invariant under degree-preserving `K`-linear equivalences. -/
theorem zHilbertPowerSeries_congr_linearEquiv {N : Type*} [AddCommGroup N] [Module K N]
    {ℳ : ℤ → Submodule K M} {𝒩 : ℤ → Submodule K N} (e : M ≃ₗ[K] N)
    (he : ∀ d x, x ∈ ℳ d ↔ e x ∈ 𝒩 d) : zHilbertPowerSeries K ℳ = zHilbertPowerSeries K 𝒩 := by
  ext n; simp only [coeff_zHilbertPowerSeries]
  exact congrArg Nat.cast (pieceLinearEquiv e he n).finrank_eq

/-- `zHilbertPoincareSeries` is invariant under degree-preserving `K`-linear equivalences. -/
theorem zHilbertPoincareSeries_congr_linearEquiv {N : Type*} [AddCommGroup N] [Module K N]
    {ℳ : ℤ → Submodule K M} {𝒩 : ℤ → Submodule K N} (e : M ≃ₗ[K] N)
    (he : ∀ d x, x ∈ ℳ d ↔ e x ∈ 𝒩 d) : zHilbertPoincareSeries K ℳ = zHilbertPoincareSeries K 𝒩 :=
  congrArg (fun g : ℤ → ℤ ↦ @dite (LaurentSeries ℤ) (BddBelow (Function.support g))
    (Classical.propDecidable _) (fun h ↦ HahnSeries.ofSuppBddBelow g h) (fun _ ↦ 0))
    (funext fun d ↦ congrArg Nat.cast (pieceLinearEquiv e he d).finrank_eq)

end CoeffAndShift

/-- Over a field `K`, `zHilbertPowerSeries` is additive on binary products `TauCeti.Graded.prod`. -/
theorem zHilbertPowerSeries_prodZGradedPiece {K M₁ M₂ : Type*} [Field K] [AddCommGroup M₁]
    [Module K M₁] [AddCommGroup M₂] [Module K M₂] (ℳ₁ : ℤ → Submodule K M₁)
    (ℳ₂ : ℤ → Submodule K M₂) [∀ n : ℕ, Module.Finite K (ℳ₁ n)] [∀ n : ℕ, Module.Finite K (ℳ₂ n)] :
    zHilbertPowerSeries K (TauCeti.Graded.prod ℳ₁ ℳ₂) =
      zHilbertPowerSeries K ℳ₁ + zHilbertPowerSeries K ℳ₂ := by
  ext n
  rw [map_add, coeff_zHilbertPowerSeries, coeff_zHilbertPowerSeries, coeff_zHilbertPowerSeries,
    TauCeti.Graded.prod_apply, ((ℳ₁ n).prodEquiv (ℳ₂ n)).finrank_eq, Module.finrank_prod,
    Nat.cast_add]

/-- Over a field `K`, `zHilbertPowerSeries` converts finite products `piZGradedPiece` into sums. -/
theorem zHilbertPowerSeries_piZGradedPiece {K ι : Type*} [Field K] [Fintype ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)] (ℳ : ∀ i, ℤ → Submodule K (N i))
    [∀ (i : ι) (n : ℕ), Module.Finite K (ℳ i n)] :
    zHilbertPowerSeries K (piZGradedPiece ℳ) = ∑ i : ι, zHilbertPowerSeries K (ℳ i) := by
  ext n; rw [map_sum, coeff_zHilbertPowerSeries]
  let e : piZGradedPiece ℳ n ≃ₗ[K] ∀ i : ι, ℳ i n :=
    { toFun := fun x i ↦ ⟨x.val i, mem_piZGradedPiece_iff.mp x.property i⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).val, mem_piZGradedPiece_iff.mpr fun i ↦ (y i).property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (coeff_zHilbertPowerSeries K (ℳ i) n).symm

/-- Over a field `K`, `zHilbertPowerSeries` is additive along any degree-preserving short exact
sequence `0 → U →ₗ[K] M →ₗ[K] N → 0` of $\mathbb{Z}$-decomposed spaces. -/
theorem zHilbertPowerSeries_eq_add_of_exact {K U M N : Type*} [Field K] [AddCommGroup U]
    [Module K U] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {𝒰 : ℤ → Submodule K U} [DirectSum.Decomposition 𝒰]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    {𝒩 : ℤ → Submodule K N} [DirectSum.Decomposition 𝒩] {f : U →ₗ[K] M} {g : M →ₗ[K] N}
    (hf_inj : Function.Injective f) (hg_surj : Function.Surjective g) (hexact : Function.Exact f g)
    (hf_hom : ∀ (d : ℤ) ⦃u : U⦄, u ∈ 𝒰 d → f u ∈ ℳ d)
    (hg_hom : ∀ (d : ℤ) ⦃x : M⦄, x ∈ ℳ d → g x ∈ 𝒩 d) [∀ n : ℕ, Module.Finite K (ℳ n)] :
    zHilbertPowerSeries K ℳ = zHilbertPowerSeries K 𝒰 + zHilbertPowerSeries K 𝒩 := by
  ext n
  rw [map_add, coeff_zHilbertPowerSeries, coeff_zHilbertPowerSeries, coeff_zHilbertPowerSeries,
    ← Nat.cast_add]; congr 1
  let d : ℤ := n
  let f_d : 𝒰 d →ₗ[K] ℳ d := (f.comp (𝒰 d).subtype).codRestrict (ℳ d) fun u ↦ hf_hom d u.property
  let g_d : ℳ d →ₗ[K] 𝒩 d := (g.comp (ℳ d).subtype).codRestrict (𝒩 d) fun x ↦ hg_hom d x.property
  have hf_d_inj : Function.Injective f_d := fun _ _ h ↦
    Subtype.ext (hf_inj (congrArg (Subtype.val : ↥(ℳ d) → M) h))
  have hg_d_surj : Function.Surjective g_d := fun ⟨y, hy⟩ ↦ by
    obtain ⟨z, rfl⟩ := hg_surj y; refine ⟨DirectSum.decompose ℳ z d, Subtype.ext ?_⟩
    exact (DirectSum.map_decompose_shift ℳ 𝒩 g.toAddMonoidHom id Function.injective_id
      hg_hom d z).trans (DirectSum.decompose_of_mem_same 𝒩 hy)
  have hker_eq : LinearMap.ker g_d = LinearMap.range f_d := by
    ext ⟨x, hx⟩; rw [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.mem_range]
    change g x = 0 ↔ ∃ u : 𝒰 d, f_d u = ⟨x, hx⟩
    refine ⟨fun hgx ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · obtain ⟨w, rfl⟩ := (hexact x).mp hgx; refine ⟨DirectSum.decompose 𝒰 w d, Subtype.ext ?_⟩
      exact (DirectSum.map_decompose_shift 𝒰 ℳ f.toAddMonoidHom id Function.injective_id
        hf_hom d w).trans (DirectSum.decompose_of_mem_same ℳ hx)
    · have hfu : f u.val = x := congrArg (Subtype.val : ↥(ℳ d) → M) hu
      rw [← hfu]; exact hexact.apply_apply_eq_zero u.val
  have hdim := (LinearMap.finrank_range_add_finrank_ker g_d).symm
  rwa [LinearMap.range_eq_top.mpr hg_d_surj, finrank_top, hker_eq,
    LinearMap.finrank_range_of_inj hf_d_inj, add_comm] at hdim

/-! ### 4. Exact Hilbert series evaluations and $\mathbb{Q}[X_0, X_1]$ witnesses -/

section EvaluationsAndWitnesses

/-- Over `[Field K] [Fintype σ]`, `zHilbertPowerSeries K (zGradedPiece K σ) * (1 - X)^|σ| = 1`. -/
theorem zHilbertPowerSeries_zGradedPiece_mul (K σ : Type*) [Field K] [Fintype σ] :
    zHilbertPowerSeries K (zGradedPiece K σ) * (1 - PowerSeries.X) ^ Fintype.card σ = 1 := by
  have hprod := PowerSeries.mk_natCard_weight_mul_prod_one_sub_X_pow (R := ℤ)
    (d := fun _ : σ ↦ 1) (fun _ ↦ one_ne_zero)
  have hrhs : (∏ _ : σ, (1 - PowerSeries.X ^ 1 : PowerSeries ℤ)) =
      (1 - PowerSeries.X) ^ Fintype.card σ := by simp
  have hlhs : PowerSeries.mk (fun n : ℕ ↦
      (Nat.card {e : σ →₀ ℕ // Finsupp.weight (fun _ : σ ↦ 1) e = n} : ℤ)) =
      zHilbertPowerSeries K (zGradedPiece K σ) := by
    ext n; rw [PowerSeries.coeff_mk, coeff_zHilbertPowerSeries, finrank_zGradedPiece_eq_natCard]
    refine congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun α ↦ ?_))
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [smul_eq_mul, mul_one, ← Nat.cast_sum, Nat.cast_inj]
  rwa [hlhs, hrhs] at hprod

/-- Over `[Field K] [Finite σ]`, `zHilbertPowerSeries K ρ.piece * (1 - X)^ρ.zRank = 1`. -/
theorem zHilbertPowerSeries_retract_piece_mul {K σ : Type*} [Field K] [Finite σ]
    (ρ : GradedAlgRetract (zGradedPiece K σ)) :
    zHilbertPowerSeries K ρ.piece * (1 - PowerSeries.X) ^ ρ.zRank = 1 := by
  have heq : zHilbertPowerSeries K ρ.piece =
      zHilbertPowerSeries K (zGradedPiece K (Fin ρ.zRank)) := by
    ext n; rw [coeff_zHilbertPowerSeries, coeff_zHilbertPowerSeries, ρ.finrank_piece_zGradedPiece,
      finrank_zGradedPiece_eq_natCard]
  rw [heq]; simpa using zHilbertPowerSeries_zGradedPiece_mul K (Fin ρ.zRank)

/-- Along any $\mathbb{Z}$-graded Hilbert decomposition over `[Field K] [Finite σ]`,
`zHilbertPoincareSeries K ℳ` decomposes as the shifted sum of retract Hilbert power series. -/
theorem zHilbertPoincareSeries_of_isHilbertDecomposition {K σ M : Type*} [Field K] [Finite σ]
    [AddCommGroup M] [Module K M] {ℳ : ℤ → Submodule K M} {r : ℕ}
    {ρ : Fin r → GradedAlgRetract (zGradedPiece K σ)} {s : Fin r → ℤ}
    (hH : IsHilbertDecomposition (zGradedPiece K σ) ℳ ρ s) :
    zHilbertPoincareSeries K ℳ = ∑ i : Fin r, HahnSeries.single (s i) 1 *
      ((zHilbertPowerSeries K (ρ i).piece : PowerSeries ℤ) : LaurentSeries ℤ) := by
  have hbdd_M : ∃ d₀ : ℤ, ∀ d < d₀, ℳ d = ⊥ := by
    obtain ⟨e, he⟩ := hH
    cases r with
    | zero =>
      refine ⟨0, fun _ _ ↦ eq_bot_iff.mpr fun _ _ ↦ ?_⟩
      rw [Submodule.mem_bot]; exact e.injective (funext fun i ↦ i.elim0)
    | succ r' =>
      let B : Finset ℤ := Finset.univ.image s
      have hB : B.Nonempty := ⟨s 0, Finset.mem_image_of_mem s (Finset.mem_univ 0)⟩
      refine ⟨B.min' hB, fun d hd ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
      rw [Submodule.mem_bot]; refine e.injective (funext fun i ↦ ?_)
      have hsi : B.min' hB ≤ s i := Finset.min'_le B (s i) (Finset.mem_image_of_mem s (by simp))
      have hm := (he d x).mp hx i
      rw [(ρ i).piece_of_neg (by omega), Submodule.mem_bot] at hm; simpa using hm
  ext d; rw [coeff_zHilbertPoincareSeries_of_bddBelow hbdd_M, hH.finrank_eq_sum d, Nat.cast_sum,
    HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_zHilbertPowerSeries_eq_zHilbertPoincareSeries (fun c hc ↦ (ρ i).piece_of_neg hc),
    ← zHilbertPoincareSeries_shiftZGradedPiece,
    coeff_zHilbertPoincareSeries_of_bddBelow ⟨s i, fun c hc ↦ by
      rw [shiftZGradedPiece_apply]; exact (ρ i).piece_of_neg (by omega)⟩, shiftZGradedPiece_apply]

@[simp, grind =] theorem zHilbertPowerSeries_quotient_coordVarIdeal_univ (K σ : Type*) [Field K] :
    zHilbertPowerSeries K (quotientZGradedPiece (zGradedPiece K σ)
      (coordVarIdeal K (Set.univ : Set σ))) = 1 := by
  set 𝔪 : Ideal (MvPolynomial σ K) := coordVarIdeal K (Set.univ : Set σ)
  ext n; rw [coeff_zHilbertPowerSeries, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hspan : quotientZGradedPiece (zGradedPiece K σ) 𝔪 ((0 : ℕ) : ℤ) =
        Submodule.span K {(𝔪.mkQ.restrictScalars K) 1} := by
      rw [Nat.cast_zero, quotientZGradedPiece_apply, zGradedPiece_zero, Submodule.map_span,
        Set.image_singleton]
    have hne : ((𝔪.mkQ.restrictScalars K) (1 : MvPolynomial σ K)) ≠ 0 := by
      change (Submodule.Quotient.mk (1 : MvPolynomial σ K) : MvPolynomial σ K ⧸ 𝔪) ≠ 0
      rw [Ne, Submodule.Quotient.mk_eq_zero, mem_coordVarIdeal_univ_iff_coeff_zero]; simp
    simp only [↓reduceIte]; rw [hspan, finrank_span_singleton hne, Nat.cast_one]
  · simp only [hn.ne', ↓reduceIte]
    have hbot : quotientZGradedPiece (zGradedPiece K σ) 𝔪 n = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨p, hp, rfl⟩; rw [Submodule.mem_bot]
      change (Submodule.Quotient.mk p : MvPolynomial σ K ⧸ 𝔪) = 0
      rw [Submodule.Quotient.mk_eq_zero, mem_coordVarIdeal_univ_iff_coeff_zero]
      by_contra hc; have hdeg := mem_zGradedPiece_iff.mp hp hc; simp at hdeg; omega
    rw [hbot, finrank_bot, Nat.cast_zero]

/-- Over `[Field K] [Finite σ]`, `zHilbertPowerSeries K (submoduleZGradedPiece (zGradedPiece K σ)
𝔪) + 1 = zHilbertPowerSeries K (zGradedPiece K σ)`. -/
theorem zHilbertPowerSeries_coordVarIdeal_univ_add_one (K σ : Type*) [Field K] [Finite σ] :
    zHilbertPowerSeries K (submoduleZGradedPiece (zGradedPiece K σ)
      (coordVarIdeal K (Set.univ : Set σ))) + 1 = zHilbertPowerSeries K (zGradedPiece K σ) := by
  let 𝔪 : Submodule (MvPolynomial σ K) (MvPolynomial σ K) := coordVarIdeal K (Set.univ : Set σ)
  have hhom := (isMonomialIdeal_coordVarIdeal K (Set.univ : Set σ)).isHomogeneous_zGradedPiece
  let _ := submoduleZDecomposition hhom; let _ := quotientZDecomposition hhom
  have hexact : Function.Exact (𝔪.subtype.restrictScalars K) (𝔪.mkQ.restrictScalars K) :=
    LinearMap.exact_iff.mpr <| by
      rw [LinearMap.ker_restrictScalars, LinearMap.range_restrictScalars, Submodule.ker_mkQ,
        Submodule.range_subtype]
  have hadd := zHilbertPowerSeries_eq_add_of_exact
    (𝒰 := submoduleZGradedPiece (zGradedPiece K σ) 𝔪) (ℳ := zGradedPiece K σ)
    (𝒩 := quotientZGradedPiece (zGradedPiece K σ) 𝔪) Subtype.val_injective
    (Submodule.mkQ_surjective 𝔪) hexact (fun _ _ hu ↦ hu) (fun _ _ ↦ mk_mem_quotientZGradedPiece 𝔪)
  rw [zHilbertPowerSeries_quotient_coordVarIdeal_univ] at hadd; exact hadd.symm

/-- Over `[Field K] [Fintype σ]`, `(zHilbertPowerSeries K (submoduleZGradedPiece (zGradedPiece K σ)
𝔪) + 1) * (1 - PowerSeries.X) ^ Fintype.card σ = 1`. -/
theorem zHilbertPowerSeries_coordVarIdeal_univ_add_one_mul (K σ : Type*) [Field K] [Fintype σ] :
    (zHilbertPowerSeries K (submoduleZGradedPiece (zGradedPiece K σ)
      (coordVarIdeal K (Set.univ : Set σ))) + 1) * (1 - PowerSeries.X) ^ Fintype.card σ = 1 := by
  rw [zHilbertPowerSeries_coordVarIdeal_univ_add_one, zHilbertPowerSeries_zGradedPiece_mul]

/-- Concrete witness: `zHilbertPowerSeries ℚ diagonalZRetract.piece * (1 - PowerSeries.X) = 1`. -/
theorem zHilbertPowerSeries_diagonalZRetract_mul :
    zHilbertPowerSeries ℚ diagonalZRetract.piece * (1 - PowerSeries.X) = 1 := by
  simpa [zRank_diagonalZRetract] using zHilbertPowerSeries_retract_piece_mul diagonalZRetract

/-- Concrete witness: `(X₀, X₁) ⊆ ℚ[X₀, X₁]` has `zModuleDim = 2` and initial Hilbert coefficients
`0, 2, 3` in degrees `0, 1, 2`. -/
theorem coeff_zHilbertPowerSeries_coordVarIdeal_univ_rat_fin_two :
    let H := zHilbertPowerSeries ℚ (submoduleZGradedPiece (zGradedPiece ℚ (Fin 2))
      (coordVarIdeal ℚ (Set.univ : Set (Fin 2))))
    zModuleDim ℚ (Fin 2) ↥(coordVarIdeal ℚ (Set.univ : Set (Fin 2))) = 2 ∧
      PowerSeries.coeff 0 H = 0 ∧ PowerSeries.coeff 1 H = 2 ∧ PowerSeries.coeff 2 H = 3 := by
  intro H; refine ⟨by simpa using zModuleDim_coordVarIdeal_univ ℚ (Fin 2), ?_⟩
  have hmul : (H + 1) * (1 - 2 * PowerSeries.X ^ 1 + PowerSeries.X ^ 2) = 1 := by
    convert zHilbertPowerSeries_coordVarIdeal_univ_add_one_mul ℚ (Fin 2) using 2
    rw [Fintype.card_fin]; ring
  rw [mul_add, mul_sub, mul_one, mul_comm (H + 1) (2 * PowerSeries.X ^ 1), mul_assoc,
    mul_comm (H + 1) (PowerSeries.X ^ 2)] at hmul
  have hc0 := congrArg (PowerSeries.coeff 0) hmul; have hc1 := congrArg (PowerSeries.coeff 1) hmul
  have hc2 := congrArg (PowerSeries.coeff 2) hmul
  simp only [map_add, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul'] at hc0 hc1 hc2
  norm_num at hc0 hc1 hc2; simp only [PowerSeries.coeff_zero_eq_constantCoeff] at hc0 hc1 hc2 ⊢
  omega

end EvaluationsAndWitnesses

end MvPolynomial
