module

public import PaperLib.Analysis.InnerProductSpace.NormEquality
public import PaperLib.Analysis.Spectral.NormalMultiplicity.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Normed.Lp.Diagonal.Spectrum
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Orthogonal Cyclic Decomposition, Borel Multiplicity, and Compact Spectrum Realization

Building on `PaperLib.Analysis.Spectral.NormalMultiplicity.Basic`, this module establishes:
1. **Iterated Hilbert direct-sum commutativity (`LinearIsometryEquiv.lpComm`)** and **countable
   disjoint measurable `L²` splittings (`MeasureTheory.lpDisjointUnionEquiv`)**.
2. **Zorn-free orthogonal cyclic decomposition (`ContinuousLinearMap.borelCyclicSeq`)** of any
   separable complex Hilbert space under a normal bounded operator `N`.
3. **Borel multiplicity rearrangement (`MeasureTheory.borelMultiplicitySet`)** and **Conway's
   Spectral Multiplicity Theorem**
   (`ContinuousLinearMap.exists_antitone_borel_isUnitarilyEquiv_directSum_spectralMul`, Conway Ch.
   IX, Corollary 10.12), plus ambient complex-plane corollaries (`Δ' : ℕ → Set ℂ`).
4. **Compact spectrum realization (`exists_isStarNormal_spectrum_eq_of_isCompact`)** on arbitrary
   infinite-dimensional complex Hilbert spaces, and concrete positive/negative multiplicity
   benchmarks on `lp (fun _ : ℕ ↦ ℂ) 2`.

## Main declarations

- Hilbert direct-sum Fubini & disjoint `L²` splittings: `LinearIsometryEquiv.lpComm`,
  `MeasureTheory.lpDisjointUnionEquiv`, `ContinuousLinearMap.lpDisjointUnionEquiv_spectralMul`.
- Separable orthogonal cyclic decomposition (`ContinuousLinearMap`): `borelCyclicSeq`,
  `orthogonalFamily_borelCyclicSeq`, `topologicalClosure_iSup_borelCyclicSeq`,
  `isUnitarilyEquiv_directSum_borelCyclicSeq`.
- Borel multiplicity & Conway's theorem (`MeasureTheory`, `ContinuousLinearMap`):
  `borelMultiplicityRaw`, `borelMultiplicitySet`, `borelMultiplicityCell`,
  `antitone_borelMultiplicitySet`, `measurableSet_borelMultiplicitySet`, `borelMultiplicityEquiv`,
  `exists_antitone_borel_isUnitarilyEquiv_directSum_spectralMul`,
  `exists_antitone_borel_subset_spectrum_isUnitarilyEquiv`,
  `exists_antitone_borel_complex_isUnitarilyEquiv`.
- Compact spectrum realization & `ℓ²(ℕ, ℂ)` benchmarks:
  `ContinuousLinearMap.exists_isStarNormal_spectrum_eq_of_isCompact`,
  `lp.isUnitarilyEquiv_diagonalCLM_comp_equiv`,
  `lp.exists_isStarNormal_same_spectrum_not_isUnitarilyEquiv_nat`,
  `lp.not_isScalarSpectralMeasure_zero_nat`.

## References

* Mukund Madhav Mishra, Rachna Aggarwal, *Group of isometries of the Hilbert ball equipped with
  the Caratheodory metric*, arXiv:2108.05703 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace lp ComplexConjugate

/-! ### Iterated `ℓ²` direct-sum commutativity and countable disjoint `L²` splittings
-/

namespace LinearIsometryEquiv

section LpComm

variable {ι κ 𝕜 : Type*} [NontriviallyNormedField 𝕜] {G : ι → κ → Type*}
  [∀ i j, NormedAddCommGroup (G i j)] [∀ i j, NormedSpace 𝕜 (G i j)]

private lemma memℓp_coord_two (x : lp (fun i ↦ lp (fun j ↦ G i j) 2) 2) (j : κ) :
    Memℓp (fun i ↦ x i j) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen' (C := ‖x‖ ^ (2 : ℝ≥0∞).toReal) fun s ↦ ?_
  calc
    ∑ i ∈ s, ‖x i j‖ ^ (2 : ℝ≥0∞).toReal ≤ ∑ i ∈ s, ‖x i‖ ^ (2 : ℝ≥0∞).toReal := by
      gcongr with i _
      exact lp.norm_apply_le_norm two_ne_zero (x i) j
    _ ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow hp x s

private def lpSwapCoord (x : lp (fun i ↦ lp (fun j ↦ G i j) 2) 2) (j : κ) :
    lp (fun i ↦ G i j) 2 :=
  ⟨fun i ↦ x i j, memℓp_coord_two x j⟩

private lemma sum_rpow_lpSwapCoord_le (x : lp (fun i ↦ lp (fun j ↦ G i j) 2) 2)
    (t : Finset κ) :
    ∑ j ∈ t, ‖lpSwapCoord x j‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_j (j : κ) : Summable (fun i ↦ ‖x i j‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp (lpSwapCoord x j)).summable hp
  calc
    ∑ j ∈ t, ‖lpSwapCoord x j‖ ^ (2 : ℝ≥0∞).toReal
        = ∑ j ∈ t, ∑' i, ‖x i j‖ ^ (2 : ℝ≥0∞).toReal :=
      Finset.sum_congr rfl fun j _ ↦ lp.norm_rpow_eq_tsum hp (lpSwapCoord x j)
    _ = ∑' i, ∑ j ∈ t, ‖x i j‖ ^ (2 : ℝ≥0∞).toReal :=
      (Summable.tsum_finsetSum fun j _ ↦ hsum_j j).symm
    _ ≤ ∑' i, ‖x i‖ ^ (2 : ℝ≥0∞).toReal :=
      Summable.tsum_le_tsum (fun i ↦ lp.sum_rpow_le_norm_rpow hp (x i) t)
        (summable_sum fun j _ ↦ hsum_j j) ((lp.memℓp x).summable hp)
    _ = ‖x‖ ^ (2 : ℝ≥0∞).toReal := (lp.norm_rpow_eq_tsum hp x).symm

private def lpSwapAux (x : lp (fun i ↦ lp (fun j ↦ G i j) 2) 2) :
    lp (fun j ↦ lp (fun i ↦ G i j) 2) 2 :=
  ⟨lpSwapCoord x, memℓp_gen' (sum_rpow_lpSwapCoord_le x)⟩

private lemma norm_lpSwapAux_le (x : lp (fun i ↦ lp (fun j ↦ G i j) 2) 2) :
    ‖lpSwapAux x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg x) (sum_rpow_lpSwapCoord_le x)

/-- Canonical Fubini linear isometric equivalence exchanging the summation indices of a double
`ℓ²`-Hilbert direct sum: `⨁ᵢ ⨁ⱼ G i j ≃ₗᵢ[𝕜] ⨁ⱼ ⨁ᵢ G i j`. -/
def lpComm :
    lp (fun i ↦ lp (fun j ↦ G i j) 2) 2 ≃ₗᵢ[𝕜] lp (fun j ↦ lp (fun i ↦ G i j) 2) 2 where
  toFun := lpSwapAux
  invFun := lpSwapAux
  map_add' _ _ := by ext j i; rfl
  map_smul' _ _ := by ext j i; rfl
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext j i; rfl
  norm_map' x := by
    refine le_antisymm (norm_lpSwapAux_le x) ?_
    have hxx : lpSwapAux (lpSwapAux x) = x := by ext i j; rfl
    have h2 := norm_lpSwapAux_le (lpSwapAux x)
    rwa [hxx] at h2

@[simp] theorem lpComm_apply_apply (x : lp (fun i ↦ lp (fun j ↦ G i j) 2) 2) (j : κ) (i : ι) :
    lpComm (𝕜 := 𝕜) x j i = x i j := by
  simp [lpComm, lpSwapAux, lpSwapCoord]

@[simp] theorem lpComm_symm :
    (lpComm (𝕜 := 𝕜) (G := G)).symm = lpComm (𝕜 := 𝕜) (G := fun j i ↦ G i j) := by
  ext y i j
  rw [lpComm_apply_apply]
  change lpSwapAux y i j = _
  rfl

end LpComm

end LinearIsometryEquiv

namespace MeasureTheory

section DisjointUnionLp

variable {X ι : Type*} [MeasurableSpace X] [Countable ι] (μ : Measure X)
  {A : Set X} {S : ι → Set X}

omit [Countable ι] in
private lemma orthogonalFamily_extendByZeroLp (hS : ∀ i, MeasurableSet (S i))
    (hsub : ∀ i, S i ⊆ A) (hdisj : Pairwise (Disjoint on S)) :
    OrthogonalFamily ℂ (fun i ↦ Lp ℂ 2 (μ.restrict (S i)))
      (fun i ↦ TauCeti.extendByZeroLpₗᵢ ℂ μ (hS i).nullMeasurableSet (hsub i)) := by
  intro i j hij f g
  rw [L2.inner_def]
  have hae : (fun x ↦ ⟪TauCeti.extendByZeroLpₗᵢ ℂ μ (hS i).nullMeasurableSet (hsub i) f x,
      TauCeti.extendByZeroLpₗᵢ ℂ μ (hS j).nullMeasurableSet (hsub j) g x⟫_ℂ) =ᵐ[μ.restrict A]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ ℂ (hS i).nullMeasurableSet (hsub i) f,
      TauCeti.coeFn_extendByZeroLpₗᵢ ℂ (hS j).nullMeasurableSet (hsub j) g] with x hxf hxg
    rw [hxf, hxg]
    by_cases hxi : x ∈ S i
    · simp [indicator_of_notMem (Set.disjoint_left.1 (hdisj hij) hxi)]
    · simp [indicator_of_notMem hxi]
  rw [integral_congr_ae hae, integral_zero]

private lemma isHilbertSum_extendByZeroLp (hA : MeasurableSet A)
    (hS : ∀ i, MeasurableSet (S i)) (hdisj : Pairwise (Disjoint on S))
    (hunion : (⋃ i, S i) = A) :
    IsHilbertSum ℂ (fun i ↦ Lp ℂ 2 (μ.restrict (S i)))
      (fun i ↦ TauCeti.extendByZeroLpₗᵢ ℂ μ (hS i).nullMeasurableSet
        (hunion ▸ subset_iUnion S i)) := by
  let hsub : ∀ i, S i ⊆ A := fun i ↦ hunion ▸ subset_iUnion S i
  let V : ∀ i, Lp ℂ 2 (μ.restrict (S i)) →ₗᵢ[ℂ] Lp ℂ 2 (μ.restrict A) :=
    fun i ↦ TauCeti.extendByZeroLpₗᵢ ℂ μ (hS i).nullMeasurableSet (hsub i)
  refine IsHilbertSum.mk (orthogonalFamily_extendByZeroLp μ hS hsub hdisj) ?_
  rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  refine eq_bot_iff.2 fun h hh ↦ ?_
  have hzero_on (i : ι) : ∀ᵐ x ∂μ.restrict A, x ∈ S i → (h : X → ℂ) x = 0 := by
    let f₀ : Lp ℂ 2 ((μ.restrict A).restrict (S i)) :=
      LpToLpRestrictCLM X ℂ ℂ (μ.restrict A) 2 (S i) h
    let f : Lp ℂ 2 (μ.restrict (S i)) :=
      TauCeti.castLpₗᵢ (E := ℂ) (p := 2) (𝕜 := ℂ) (Measure.restrict_restrict_of_subset (hsub i)) f₀
    have hVf_mem : V i f ∈ ⨆ j, LinearMap.range (V j).toLinearMap :=
      Submodule.mem_iSup_of_mem i ⟨f, rfl⟩
    have hinner : ⟪V i f, h⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ h).1 hh (V i f) hVf_mem
    have hrestrict_ae : (f : X → ℂ) =ᵐ[μ.restrict (S i)] (h : X → ℂ) := by
      have h_eq : (μ.restrict A).restrict (S i) = μ.restrict (S i) :=
        Measure.restrict_restrict_of_subset (hsub i)
      have hf_coe : (f : X → ℂ) = (f₀ : X → ℂ) :=
        funext (TauCeti.coeFn_castLpₗᵢ h_eq f₀)
      rw [hf_coe, ← h_eq]
      exact LpToLpRestrictCLM_coeFn ℂ (S i) h
    have hVf_ae : (V i f : X → ℂ) =ᵐ[μ.restrict A] (S i).indicator (h : X → ℂ) := by
      have hind := (ae_eq_restrict_iff_indicator_ae_eq (hS i)).1 hrestrict_ae
      filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ ℂ (hS i).nullMeasurableSet (hsub i) f,
        ae_restrict_of_ae hind] with x hx1 hx2
      exact hx1.trans hx2
    have hprod_ae : (fun x ↦ ⟪(V i f : X → ℂ) x, (h : X → ℂ) x⟫_ℂ) =ᵐ[μ.restrict A]
        fun x ↦ (((S i).indicator (fun w ↦ ‖(h : X → ℂ) w‖ ^ 2) x : ℝ) : ℂ) := by
      filter_upwards [hVf_ae] with x hx
      rw [hx]
      by_cases hxi : x ∈ S i
      · simp [hxi, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      · simp [hxi]
    have hint_zero : ∫ x, (S i).indicator (fun w ↦ ‖(h : X → ℂ) w‖ ^ 2) x ∂(μ.restrict A) = 0 := by
      have hc := hinner
      rw [L2.inner_def, integral_congr_ae hprod_ae, integral_complex_ofReal] at hc
      exact Complex.ofReal_eq_zero.1 hc
    have hint_sq : Integrable ((S i).indicator fun w ↦ ‖(h : X → ℂ) w‖ ^ 2) (μ.restrict A) :=
      ((Lp.memLp h).norm.integrable_sq).indicator (hS i)
    have hae_ind := (integral_eq_zero_iff_of_nonneg
      (fun x ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) x) hint_sq).1 hint_zero
    filter_upwards [hae_ind] with x hx hxi
    simpa [indicator_of_mem hxi] using hx
  refine Lp.ext ?_
  filter_upwards [ae_all_iff.2 hzero_on, ae_restrict_mem hA,
    Lp.coeFn_zero ℂ 2 (μ.restrict A)] with x hall hxA hz0
  rw [← hunion, mem_iUnion] at hxA
  obtain ⟨i, hxi⟩ := hxA
  rw [hall i hxi, hz0, Pi.zero_apply]

/-- Canonical linear isometric equivalence decomposing `Lp ℂ 2 (μ.restrict A)` over a countable
pairwise-disjoint measurable partition `A = ⋃ i, S i` into the Hilbert direct sum
`lp (fun i ↦ Lp ℂ 2 (μ.restrict (S i))) 2`. -/
def lpDisjointUnionEquiv (hA : MeasurableSet A) (hS : ∀ i, MeasurableSet (S i))
    (hdisj : Pairwise (Disjoint on S)) (hunion : (⋃ i, S i) = A) :
    Lp ℂ 2 (μ.restrict A) ≃ₗᵢ[ℂ] lp (fun i ↦ Lp ℂ 2 (μ.restrict (S i))) 2 :=
  (isHilbertSum_extendByZeroLp μ hA hS hdisj hunion).linearIsometryEquiv

/-- On a coordinate basis vector `lp.single 2 i f`, `(lpDisjointUnionEquiv ...).symm` acts by
extension by zero from `S i` to `A`. -/
theorem lpDisjointUnionEquiv_symm_single [DecidableEq ι] (hA : MeasurableSet A)
    (hS : ∀ i, MeasurableSet (S i)) (hdisj : Pairwise (Disjoint on S))
    (hunion : (⋃ i, S i) = A) (i : ι) (f : Lp ℂ 2 (μ.restrict (S i))) :
    (lpDisjointUnionEquiv μ hA hS hdisj hunion).symm (lp.single 2 i f) =
      TauCeti.extendByZeroLpₗᵢ ℂ μ (hS i).nullMeasurableSet (hunion ▸ subset_iUnion S i) f :=
  (isHilbertSum_extendByZeroLp μ hA hS hdisj hunion).linearIsometryEquiv_symm_apply_single f

end DisjointUnionLp

end MeasureTheory

namespace ContinuousLinearMap

section DisjointUnionIntertwine

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Countable ι]

/-- `MeasureTheory.lpDisjointUnionEquiv` intertwines `N.spectralMul (μ.restrict A)` with the
coordinatewise direct sum of `N.spectralMul (μ.restrict (S i))` across any countable disjoint Borel
partition `A = ⋃ i, S i`. -/
theorem lpDisjointUnionEquiv_spectralMul (N : H →L[ℂ] H) (μ : Measure (spectrum ℂ N))
    {A : Set (spectrum ℂ N)} (hA : MeasurableSet A) {S : ι → Set (spectrum ℂ N)}
    (hS : ∀ i, MeasurableSet (S i)) (hdisj : Pairwise (Disjoint on S))
    (hunion : (⋃ i, S i) = A) (f : Lp ℂ 2 (μ.restrict A)) :
    MeasureTheory.lpDisjointUnionEquiv μ hA hS hdisj hunion (N.spectralMul (μ.restrict A) f) =
      lp.mapCLM 2 (fun i ↦ N.spectralMul (μ.restrict (S i))) (norm_nonneg N)
        (fun _ ↦ N.norm_spectralMul_le _)
        (MeasureTheory.lpDisjointUnionEquiv μ hA hS hdisj hunion f) := by
  classical
  let Φ := MeasureTheory.lpDisjointUnionEquiv μ hA hS hdisj hunion
  let M := lp.mapCLM 2 (fun i ↦ N.spectralMul (μ.restrict (S i))) (norm_nonneg N)
    (fun _ ↦ N.norm_spectralMul_le _)
  suffices hsymm : ∀ w : lp (fun i ↦ Lp ℂ 2 (μ.restrict (S i))) 2,
      N.spectralMul (μ.restrict A) (Φ.symm w) = Φ.symm (M w) by
    simpa [Φ, M] using congrArg Φ (hsymm (Φ f))
  have hsingle (i : ι) (g : Lp ℂ 2 (μ.restrict (S i))) :
      N.spectralMul (μ.restrict A) (Φ.symm (lp.single 2 i g)) =
        Φ.symm (M (lp.single 2 i g)) := by
    have hsub : S i ⊆ A := hunion ▸ subset_iUnion S i
    dsimp only [Φ, M]
    rw [lp.mapCLM_single, MeasureTheory.lpDisjointUnionEquiv_symm_single,
      MeasureTheory.lpDisjointUnionEquiv_symm_single, N.spectralMul_eq_iff]
    have hNg := (ae_eq_restrict_iff_indicator_ae_eq (hS i)).1
      (N.coeFn_spectralMul (μ.restrict (S i)) g)
    filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ ℂ (hS i).nullMeasurableSet hsub g,
      TauCeti.coeFn_extendByZeroLpₗᵢ ℂ (hS i).nullMeasurableSet hsub
        (N.spectralMul (μ.restrict (S i)) g),
      ae_restrict_of_ae hNg] with z hzg hzNg hmul
    rw [hzg, hzNg, hmul]
    by_cases hzi : z ∈ S i <;> simp [hzi]
  intro w
  have hw := lp.hasSum_single ENNReal.ofNat_ne_top w
  have h1 := ((N.spectralMul (μ.restrict A)).comp
    Φ.symm.toLinearIsometry.toContinuousLinearMap).hasSum hw
  have h2 := (Φ.symm.toLinearIsometry.toContinuousLinearMap.comp M).hasSum hw
  exact h1.unique (h2.congr_fun fun i ↦ by simpa using hsingle i (w i))

end DisjointUnionIntertwine

/-! ### Zorn-free separable orthogonal cyclic decomposition
-/

section OrthogonalCyclicDecomp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (N : H →L[ℂ] H) [IsStarNormal N]

private structure CyclicExhaustionStep : Type _ where
  subspace : Submodule ℂ H
  isClosed_subspace : IsClosed (subspace : Set H)
  isReducing : ∀ g : TauCeti.BoundedBorelFunction (spectrum ℂ N),
    subspace.IsReducing (N.borelCalculus g : Module.End ℂ H)

private def cyclicExhaustion [SeparableSpace H] : ℕ → CyclicExhaustionStep N
  | 0 =>
    { subspace := ⊥
      isClosed_subspace := by
        simpa only [Submodule.bot_coe] using (isClosed_singleton : IsClosed ({(0 : H)} : Set H))
      isReducing := fun _ ↦ Submodule.isReducing_bot }
  | k + 1 =>
    let S := cyclicExhaustion k
    have : IsClosed (S.subspace : Set H) := S.isClosed_subspace
    have : Nonempty H := ⟨0⟩
    let ek : H := (S.subspace)ᗮ.starProjection (TopologicalSpace.denseSeq H k)
    let M' : Submodule ℂ H := (S.subspace ⊔ N.borelCyclicSubspace ek).topologicalClosure
    have : IsClosed (M' : Set H) := Submodule.isClosed_topologicalClosure _
    { subspace := M'
      isClosed_subspace := Submodule.isClosed_topologicalClosure _
      isReducing := fun g ↦ by
        rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint]
        have hinv (φ : TauCeti.BoundedBorelFunction (spectrum ℂ N)) :
            M' ∈ Module.End.invtSubmodule (N.borelCalculus φ : Module.End ℂ H) := by
          intro y hy
          have hcl : IsClosed (M'.comap (N.borelCalculus φ).toLinearMap : Set H) :=
            (Submodule.isClosed_topologicalClosure _).preimage (N.borelCalculus φ).continuous
          refine Submodule.topologicalClosure_minimal _ ?_ hcl hy
          rw [sup_le_iff]
          exact ⟨fun u hu ↦ Submodule.le_topologicalClosure _
              (Submodule.mem_sup_left ((S.isReducing φ).mem_invtSubmodule hu)),
            fun u hu ↦ Submodule.le_topologicalClosure _
              (Submodule.mem_sup_right (N.borelCalculus_mem_borelCyclicSubspace φ ek hu))⟩
        refine ⟨hinv g, fun y hy ↦ ?_⟩
        change (ContinuousLinearMap.adjoint (N.borelCalculus g)) y ∈ M'
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
        exact hinv (star g) hy }

/-- Canonical sequence `e : ℕ → H` on a separable Hilbert space whose star-cyclic Borel subspaces
`N.borelCyclicSubspace (e k)` are pairwise orthogonal and span `H` topologically. -/
def borelCyclicSeq [SeparableSpace H] (k : ℕ) : H :=
  have : Nonempty H := ⟨0⟩
  have : IsClosed ((N.cyclicExhaustion k).subspace : Set H) :=
    (N.cyclicExhaustion k).isClosed_subspace
  ((N.cyclicExhaustion k).subspace)ᗮ.starProjection (TopologicalSpace.denseSeq H k)

private lemma cyclicExhaustion_mono [SeparableSpace H] :
    Monotone (fun k ↦ (N.cyclicExhaustion k).subspace) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left.trans (Submodule.le_topologicalClosure _)

private lemma borelCyclicSubspace_le_succ [SeparableSpace H] (k : ℕ) :
    N.borelCyclicSubspace (N.borelCyclicSeq k) ≤ (N.cyclicExhaustion (k + 1)).subspace :=
  le_sup_right.trans (Submodule.le_topologicalClosure _)

private lemma borelCyclicSubspace_le_orthogonal [SeparableSpace H] (k : ℕ) :
    N.borelCyclicSubspace (N.borelCyclicSeq k) ≤ ((N.cyclicExhaustion k).subspace)ᗮ := by
  have : IsClosed ((N.cyclicExhaustion k).subspace : Set H) :=
    (N.cyclicExhaustion k).isClosed_subspace
  rw [N.borelCyclicSubspace_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
    (Submodule.isClosed_orthogonal ((N.cyclicExhaustion k).subspace))
  rintro w ⟨f, rfl⟩
  have hek_mem : N.borelCyclicSeq k ∈ ((N.cyclicExhaustion k).subspace)ᗮ :=
    Submodule.starProjection_apply_mem _ _
  exact ((N.cyclicExhaustion k).isReducing f).orthogonal_mem_invtSubmodule hek_mem

/-- On a separable Hilbert space, the star-cyclic Borel subspaces `N.borelCyclicSubspace (e k)`
along `e = N.borelCyclicSeq` form an `OrthogonalFamily`. -/
theorem orthogonalFamily_borelCyclicSeq [SeparableSpace H] :
    OrthogonalFamily ℂ (fun k : ℕ ↦ N.borelCyclicSubspace (N.borelCyclicSeq k))
      (fun k : ℕ ↦ (N.borelCyclicSubspace (N.borelCyclicSeq k)).subtypeₗᵢ) := by
  have hlt_ortho {j k : ℕ} (hlt : j < k) :
      (N.borelCyclicSubspace (N.borelCyclicSeq j)).IsOrtho
        (N.borelCyclicSubspace (N.borelCyclicSeq k)) := by
    have : IsClosed ((N.cyclicExhaustion k).subspace : Set H) :=
      (N.cyclicExhaustion k).isClosed_subspace
    have hle_j : N.borelCyclicSubspace (N.borelCyclicSeq j) ≤ (N.cyclicExhaustion k).subspace :=
      (N.borelCyclicSubspace_le_succ j).trans (N.cyclicExhaustion_mono (Nat.succ_le_of_lt hlt))
    exact Submodule.isOrtho_iff_le.2 (hle_j.trans (Submodule.le_orthogonal_iff_le_orthogonal.1
      (N.borelCyclicSubspace_le_orthogonal k)))
  refine OrthogonalFamily.of_pairwise fun j k hjk ↦ ?_
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact hlt_ortho hlt
  · exact absurd rfl hjk
  · exact (hlt_ortho hgt).symm

/-- On a separable Hilbert space, the star-cyclic Borel subspaces `N.borelCyclicSubspace (e k)`
along `e = N.borelCyclicSeq` span `H` topologically. -/
theorem topologicalClosure_iSup_borelCyclicSeq [SeparableSpace H] :
    (⨆ k : ℕ, N.borelCyclicSubspace (N.borelCyclicSeq k)).topologicalClosure = ⊤ := by
  have : Nonempty H := ⟨0⟩
  let W := (⨆ k : ℕ, N.borelCyclicSubspace (N.borelCyclicSeq k)).topologicalClosure
  have hM_le : ∀ k : ℕ, (N.cyclicExhaustion k).subspace ≤ W := by
    intro k
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      refine Submodule.topologicalClosure_minimal _ (sup_le ih ?_)
        (Submodule.isClosed_topologicalClosure _)
      exact (le_iSup (fun j : ℕ ↦ N.borelCyclicSubspace (N.borelCyclicSeq j)) k).trans
        (Submodule.le_topologicalClosure _)
  have hd_mem (k : ℕ) : TopologicalSpace.denseSeq H k ∈ W := by
    let Sk := (N.cyclicExhaustion k).subspace
    have : IsClosed (Sk : Set H) := (N.cyclicExhaustion k).isClosed_subspace
    have hsplit : Sk.starProjection (TopologicalSpace.denseSeq H k) + N.borelCyclicSeq k =
        TopologicalSpace.denseSeq H k :=
      Sk.starProjection_add_starProjection_orthogonal (TopologicalSpace.denseSeq H k)
    rw [← hsplit]
    refine hM_le (k + 1) (Submodule.le_topologicalClosure _ ?_)
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Sk.starProjection_apply_mem _))
      (Submodule.mem_sup_right (N.self_mem_borelCyclicSubspace _))
  rw [eq_top_iff]
  intro x _
  have hcl : closure (Set.range (TopologicalSpace.denseSeq H)) ⊆ (W : Set H) :=
    closure_minimal (Set.forall_mem_range.2 hd_mem) (Submodule.isClosed_topologicalClosure _)
  exact hcl ((TopologicalSpace.denseRange_denseSeq H).closure_range ▸ mem_univ x)

/-- On a separable Hilbert space, a normal operator `N` is unitarily equivalent to the `ℓ²` direct
sum of its restrictions to the orthogonal star-cyclic subspaces `N.borelCyclicSubspace (e k)`. -/
theorem isUnitarilyEquiv_directSum_borelCyclicSeq [SeparableSpace H] :
    N.IsUnitarilyEquiv
      (lp.mapCLM 2
        (fun k : ℕ ↦ N.restrict
          (fun _ hy ↦ N.apply_mem_borelCyclicSubspace (N.borelCyclicSeq k) hy))
        (norm_nonneg N)
        (fun k ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N) fun y ↦ by
          simpa only [← Submodule.norm_coe, coe_restrict_apply] using N.le_opNorm (y : H))) := by
  have hHS := IsHilbertSum.mkInternal
    (fun k : ℕ ↦ N.borelCyclicSubspace (N.borelCyclicSeq k))
    N.orthogonalFamily_borelCyclicSeq N.topologicalClosure_iSup_borelCyclicSeq.ge
  let Φ := hHS.linearIsometryEquiv
  let M := lp.mapCLM 2
    (fun k : ℕ ↦ N.restrict
      (fun _ hy ↦ N.apply_mem_borelCyclicSubspace (N.borelCyclicSeq k) hy))
    (norm_nonneg N)
    (fun k ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N) fun y ↦ by
      simpa only [← Submodule.norm_coe, coe_restrict_apply] using N.le_opNorm (y : H))
  suffices hsymm : ∀ w, N (Φ.symm w) = Φ.symm (M w) by
    exact (N.isUnitarilyEquiv_iff M).2 ⟨Φ, fun x ↦ by simpa [Φ, M] using congrArg Φ (hsymm (Φ x))⟩
  intro w
  exact (N.hasSum (hHS.hasSum_linearIsometryEquiv_symm w)).unique
    ((hHS.hasSum_linearIsometryEquiv_symm (M w)).congr_fun fun _ ↦ rfl)

end OrthogonalCyclicDecomp

end ContinuousLinearMap

/-! ### Borel multiplicity rearrangement and Conway's spectral multiplicity theorem
-/

namespace MeasureTheory

section BorelMultiplicitySets

variable {X : Type*}

private lemma exists_finset_subset_card_eq {F : Finset ℕ} :
    ∀ {m : ℕ}, m ≤ F.card → ∃ G : Finset ℕ, G ⊆ F ∧ G.card = m := by
  induction F using Finset.induction_on with
  | empty =>
    intro m hm
    rw [Finset.card_empty, Nat.le_zero] at hm
    exact ⟨∅, Subset.rfl, by simp [hm]⟩
  | @insert a s ha ih =>
    intro m hm
    rw [Finset.card_insert_of_notMem ha] at hm
    rcases Nat.of_le_succ hm with hle | rfl
    · obtain ⟨G, hGs, hcard⟩ := ih hle
      exact ⟨G, hGs.trans (Finset.subset_insert a s), hcard⟩
    · exact ⟨insert a s, Subset.rfl, Finset.card_insert_of_notMem ha⟩

/-- Raw `(r + 1)`-fold Borel multiplicity set `Δ̃ r` of `B : ℕ → Set X`: points belonging to at
least `r + 1` sets `B k`. -/
def borelMultiplicityRaw (B : ℕ → Set X) (r : ℕ) : Set X :=
  {z : X | ∃ F : Finset ℕ, F.card = r + 1 ∧ ∀ k ∈ F, z ∈ B k}

/-- Definitional equality for `MeasureTheory.borelMultiplicityRaw`. -/
theorem borelMultiplicityRaw_def (B : ℕ → Set X) (r : ℕ) :
    borelMultiplicityRaw B r = {z : X | ∃ F : Finset ℕ, F.card = r + 1 ∧ ∀ k ∈ F, z ∈ B k} :=
  (rfl)

theorem mem_borelMultiplicityRaw_iff (B : ℕ → Set X) (r : ℕ) (z : X) :
    z ∈ borelMultiplicityRaw B r ↔ ∃ F : Finset ℕ, F.card = r + 1 ∧ ∀ k ∈ F, z ∈ B k := Iff.rfl

/-- Canonical Conway Borel multiplicity sequence `Δ : ℕ → Set X` associated with `B : ℕ → Set X`,
given by `Δ 0 = Set.univ` and `Δ (r + 1) = borelMultiplicityRaw B (r + 1)`. -/
def borelMultiplicitySet (B : ℕ → Set X) (n : ℕ) : Set X :=
  if n = 0 then Set.univ else borelMultiplicityRaw B n

@[simp] theorem borelMultiplicitySet_zero (B : ℕ → Set X) :
    borelMultiplicitySet B 0 = Set.univ := by
  simp [borelMultiplicitySet]

@[simp] theorem borelMultiplicitySet_succ (B : ℕ → Set X) (r : ℕ) :
    borelMultiplicitySet B (r + 1) = borelMultiplicityRaw B (r + 1) := by
  simp [borelMultiplicitySet]

private def countBefore (B : ℕ → Set X) (k : ℕ) (z : X) : ℕ :=
  ∑ j ∈ Finset.range k, (B j).indicator 1 z

private lemma countBefore_eq_card_filter (B : ℕ → Set X) (k : ℕ) (z : X)
    [DecidablePred (fun j ↦ z ∈ B j)] :
    countBefore B k z = ((Finset.range k).filter (fun j ↦ z ∈ B j)).card := by
  rw [countBefore, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : z ∈ B j <;> simp [hj]

/-- Two-way partition cell `E k r` consisting of points `z ∈ B k` belonging to exactly `r` earlier
sets `B j` with `j < k`. -/
def borelMultiplicityCell (B : ℕ → Set X) (k r : ℕ) : Set X :=
  {z : X | z ∈ B k ∧ countBefore B k z = r}

/-- Membership in `borelMultiplicityCell B k r` in terms of `Finset.filter` cardinality. -/
theorem mem_borelMultiplicityCell_iff_card_filter (B : ℕ → Set X) (k r : ℕ) (z : X)
    [DecidablePred (fun j ↦ z ∈ B j)] :
    z ∈ borelMultiplicityCell B k r ↔
      z ∈ B k ∧ ((Finset.range k).filter (fun j ↦ z ∈ B j)).card = r := by
  simp [borelMultiplicityCell, countBefore_eq_card_filter]

/-- For fixed `k`, the cells `borelMultiplicityCell B k r` (`r : ℕ`) are pairwise disjoint. -/
theorem pairwise_disjoint_borelMultiplicityCell_right (B : ℕ → Set X) (k : ℕ) :
    Pairwise (Disjoint on fun r : ℕ ↦ borelMultiplicityCell B k r) :=
  fun _ _ hr ↦ Set.disjoint_left.2 fun _ hz1 hz2 ↦ hr (hz1.2.symm.trans hz2.2)

/-- For fixed `k`, the union of `borelMultiplicityCell B k r` over all `r : ℕ` equals `B k`. -/
theorem iUnion_borelMultiplicityCell_right (B : ℕ → Set X) (k : ℕ) :
    (⋃ r : ℕ, borelMultiplicityCell B k r) = B k := by
  ext z
  simp only [mem_iUnion, borelMultiplicityCell, mem_ofPred_eq]
  exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦ ⟨countBefore B k z, hz, rfl⟩⟩

/-- For fixed `r`, the cells `borelMultiplicityCell B k r` (`k : ℕ`) are pairwise disjoint. -/
theorem pairwise_disjoint_borelMultiplicityCell_left (B : ℕ → Set X) (r : ℕ) :
    Pairwise (Disjoint on fun k : ℕ ↦ borelMultiplicityCell B k r) := by
  intro k₁ k₂ hk
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hk.symm ((Nat.lt_or_gt_of_ne hk).resolve_left hlt)).symm
  refine Set.disjoint_left.2 fun z hz1 hz2 ↦ ?_
  have hsub : Finset.range (k₁ + 1) ⊆ Finset.range k₂ :=
    Finset.range_subset_range.2 (Nat.succ_le_of_lt hlt)
  have hle : countBefore B (k₁ + 1) z ≤ countBefore B k₂ z := Finset.sum_le_sum_of_subset hsub
  have hsucc : countBefore B (k₁ + 1) z = countBefore B k₁ z + 1 := by
    simp [countBefore, Finset.sum_range_succ, hz1.1]
  have h1 := hz1.2; have h2 := hz2.2
  omega

/-- For fixed `r`, the union of `borelMultiplicityCell B k r` over all `k : ℕ` equals
`borelMultiplicityRaw B r`. -/
theorem iUnion_borelMultiplicityCell_left (B : ℕ → Set X) (r : ℕ) :
    (⋃ k : ℕ, borelMultiplicityCell B k r) = borelMultiplicityRaw B r := by
  classical
  ext z
  simp only [mem_iUnion, mem_borelMultiplicityCell_iff_card_filter, mem_borelMultiplicityRaw_iff]
  refine ⟨fun ⟨k, hzk, hcard⟩ ↦ ?_, fun ⟨F, hFcard, hFz⟩ ↦ ?_⟩
  · let F₀ := (Finset.range k).filter (fun j ↦ z ∈ B j)
    have hk_not : k ∉ F₀ := by simp [F₀]
    refine ⟨insert k F₀, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hk_not, hcard]
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj₀
      · exact hzk
      · exact (Finset.mem_filter.1 hj₀).2
  · let M : ℕ := F.sup id + 1
    have hFM : F ⊆ Finset.range M := fun j hj ↦
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    have hex : ∃ m : ℕ, r + 1 ≤ countBefore B m z := by
      refine ⟨M, ?_⟩
      rw [← hFcard, Finset.card_eq_sum_ones]
      have h1 : (∑ j ∈ F, 1) = ∑ j ∈ F, (B j).indicator (1 : X → ℕ) z :=
        Finset.sum_congr rfl fun j hj ↦ by simp [hFz j hj]
      rw [h1]
      exact Finset.sum_le_sum_of_subset hFM
    let m := Nat.find hex
    have hm_spec : r + 1 ≤ countBefore B m z := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro hm0; rw [hm0] at hm_spec; simp [countBefore] at hm_spec
    let k := m - 1
    have hmk : m = k + 1 := (Nat.succ_pred_eq_of_ne_zero hm_ne).symm
    have hlt_k : countBefore B k z < r + 1 := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
    rw [hmk, countBefore, Finset.sum_range_succ, ← countBefore] at hm_spec
    by_cases hzk : z ∈ B k
    · simp only [indicator_of_mem hzk, Pi.one_apply] at hm_spec
      exact ⟨k, hzk, by rw [← countBefore_eq_card_filter]; omega⟩
    · simp only [indicator_of_notMem hzk] at hm_spec; omega

/-- `borelMultiplicityRaw B 0` is the union `⋃ k, B k`. -/
theorem borelMultiplicityRaw_zero (B : ℕ → Set X) :
    borelMultiplicityRaw B 0 = ⋃ k : ℕ, B k := by
  ext z
  simp only [mem_borelMultiplicityRaw_iff, zero_add, Finset.card_eq_one, mem_iUnion]
  exact ⟨fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, hk k (Finset.mem_singleton_self k)⟩,
    fun ⟨k, hk⟩ ↦ ⟨{k}, ⟨k, rfl⟩, fun j hj ↦ (Finset.mem_singleton.1 hj) ▸ hk⟩⟩

/-- `borelMultiplicityRaw B` is antitone. -/
theorem antitone_borelMultiplicityRaw (B : ℕ → Set X) :
    Antitone (borelMultiplicityRaw B) := by
  intro r₁ r₂ hr z ⟨F, hFcard, hFz⟩
  have hle : r₁ + 1 ≤ F.card := by omega
  obtain ⟨G, hGF, hGcard⟩ := exists_finset_subset_card_eq hle
  exact ⟨G, hGcard, fun k hk ↦ hFz k (hGF hk)⟩

/-- `borelMultiplicitySet B` is antitone. -/
theorem antitone_borelMultiplicitySet (B : ℕ → Set X) :
    Antitone (borelMultiplicitySet B) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  cases n with
  | zero => rw [borelMultiplicitySet_zero]; exact subset_univ _
  | succ r =>
    rw [borelMultiplicitySet_succ, borelMultiplicitySet_succ]
    exact antitone_borelMultiplicityRaw B (Nat.le_succ (r + 1))

end BorelMultiplicitySets

section BorelMultiplicityMeasurable

variable {X : Type*} [MeasurableSpace X]

private lemma measurable_countBefore {B : ℕ → Set X} (hB : ∀ k, MeasurableSet (B k)) (k : ℕ) :
    Measurable (countBefore B k) :=
  Finset.measurable_sum (Finset.range k) fun j _ ↦ measurable_const.indicator (hB j)

/-- Every cell `borelMultiplicityCell B k r` is measurable when each `B k` is measurable. -/
theorem measurableSet_borelMultiplicityCell {B : ℕ → Set X} (hB : ∀ k, MeasurableSet (B k))
    (k r : ℕ) : MeasurableSet (borelMultiplicityCell B k r) :=
  (hB k).inter ((measurable_countBefore hB k) (measurableSet_singleton r))

/-- Every `borelMultiplicityRaw B r` is measurable when each `B k` is measurable. -/
theorem measurableSet_borelMultiplicityRaw {B : ℕ → Set X} (hB : ∀ k, MeasurableSet (B k))
    (r : ℕ) : MeasurableSet (borelMultiplicityRaw B r) := by
  rw [← iUnion_borelMultiplicityCell_left B r]
  exact MeasurableSet.iUnion fun k ↦ measurableSet_borelMultiplicityCell hB k r

/-- Every `borelMultiplicitySet B n` is measurable when each `B k` is measurable. -/
theorem measurableSet_borelMultiplicitySet {B : ℕ → Set X} (hB : ∀ k, MeasurableSet (B k))
    (n : ℕ) : MeasurableSet (borelMultiplicitySet B n) := by
  cases n with
  | zero => rw [borelMultiplicitySet_zero]; exact MeasurableSet.univ
  | succ r => rw [borelMultiplicitySet_succ]; exact measurableSet_borelMultiplicityRaw hB (r + 1)

/-- If `μ (Set.univ \ borelMultiplicityRaw B 0) = 0`, then `μ.restrict (borelMultiplicityRaw B 0)`
equals `μ.restrict (borelMultiplicitySet B 0)`. -/
theorem restrict_borelMultiplicityRaw_zero_eq {μ : Measure X} {B : ℕ → Set X}
    (hB : ∀ k, MeasurableSet (B k)) (hnull : μ (Set.univ \ borelMultiplicityRaw B 0) = 0) :
    μ.restrict (borelMultiplicityRaw B 0) = μ.restrict (borelMultiplicitySet B 0) := by
  ext S hS
  rw [borelMultiplicitySet_zero, Measure.restrict_univ, Measure.restrict_apply hS]
  have hdiff : μ (S \ borelMultiplicityRaw B 0) = 0 :=
    measure_mono_null
      (show S \ borelMultiplicityRaw B 0 ⊆ Set.univ \ borelMultiplicityRaw B 0 from
        fun x hx ↦ ⟨mem_univ x, hx.2⟩) hnull
  conv_rhs => rw [← inter_union_sdiff S (borelMultiplicityRaw B 0)]
  rw [measure_union disjoint_inf_sdiff (hS.diff (measurableSet_borelMultiplicityRaw hB 0)),
    hdiff, add_zero]

private lemma restrict_borelMultiplicityRaw_eq {μ : Measure X} {B : ℕ → Set X}
    (hB : ∀ k, MeasurableSet (B k)) (hnull : μ (Set.univ \ borelMultiplicityRaw B 0) = 0)
    (n : ℕ) :
    μ.restrict (borelMultiplicityRaw B n) = μ.restrict (borelMultiplicitySet B n) := by
  cases n with
  | zero => exact restrict_borelMultiplicityRaw_zero_eq hB hnull
  | succ r => rw [borelMultiplicitySet_succ]

/-- Canonical Hilbert direct-sum rearrangement equivalence
`⨁_k Lp ℂ 2 (μ.restrict (B k)) ≃ₗᵢ[ℂ] ⨁_n Lp ℂ 2 (μ.restrict (borelMultiplicitySet B n))`
whenever `μ (Set.univ \ borelMultiplicityRaw B 0) = 0`. -/
def borelMultiplicityEquiv {μ : Measure X} {B : ℕ → Set X}
    (hB : ∀ k, MeasurableSet (B k)) (hnull : μ (Set.univ \ borelMultiplicityRaw B 0) = 0) :
    lp (fun k : ℕ ↦ Lp ℂ 2 (μ.restrict (B k))) 2 ≃ₗᵢ[ℂ]
      lp (fun n : ℕ ↦ Lp ℂ 2 (μ.restrict (borelMultiplicitySet B n))) 2 :=
  (((LinearIsometryEquiv.lpCongrRight (𝕜 := ℂ) (p := 2) fun k : ℕ ↦
      lpDisjointUnionEquiv μ (hB k) (fun r ↦ measurableSet_borelMultiplicityCell hB k r)
        (pairwise_disjoint_borelMultiplicityCell_right B k)
        (iUnion_borelMultiplicityCell_right B k)).trans
    (LinearIsometryEquiv.lpComm (𝕜 := ℂ)
      (G := fun k r : ℕ ↦ Lp ℂ 2 (μ.restrict (borelMultiplicityCell B k r))))).trans
    (LinearIsometryEquiv.lpCongrRight (𝕜 := ℂ) (p := 2) fun r : ℕ ↦
      (lpDisjointUnionEquiv μ (measurableSet_borelMultiplicityRaw hB r)
        (fun k ↦ measurableSet_borelMultiplicityCell hB k r)
        (pairwise_disjoint_borelMultiplicityCell_left B r)
        (iUnion_borelMultiplicityCell_left B r)).symm)).trans
    (LinearIsometryEquiv.lpCongrRight (𝕜 := ℂ) (p := 2) fun n : ℕ ↦
      TauCeti.castLpₗᵢ (E := ℂ) (p := 2) (𝕜 := ℂ)
        (restrict_borelMultiplicityRaw_eq hB hnull n))

private lemma borelMultiplicityEquiv_apply {μ : Measure X} {B : ℕ → Set X}
    (hB : ∀ k, MeasurableSet (B k)) (hnull : μ (Set.univ \ borelMultiplicityRaw B 0) = 0)
    (v : lp (fun k : ℕ ↦ Lp ℂ 2 (μ.restrict (B k))) 2) :
    borelMultiplicityEquiv hB hnull v =
      LinearIsometryEquiv.lpCongrRight (𝕜 := ℂ) (p := 2)
        (fun n : ℕ ↦ TauCeti.castLpₗᵢ (E := ℂ) (p := 2) (𝕜 := ℂ)
          (restrict_borelMultiplicityRaw_eq hB hnull n))
        (LinearIsometryEquiv.lpCongrRight (𝕜 := ℂ) (p := 2)
          (fun r : ℕ ↦ (lpDisjointUnionEquiv μ (measurableSet_borelMultiplicityRaw hB r)
            (fun k ↦ measurableSet_borelMultiplicityCell hB k r)
            (pairwise_disjoint_borelMultiplicityCell_left B r)
            (iUnion_borelMultiplicityCell_left B r)).symm)
          (LinearIsometryEquiv.lpComm (𝕜 := ℂ)
            (G := fun k r : ℕ ↦ Lp ℂ 2 (μ.restrict (borelMultiplicityCell B k r)))
            (LinearIsometryEquiv.lpCongrRight (𝕜 := ℂ) (p := 2)
              (fun k : ℕ ↦ lpDisjointUnionEquiv μ (hB k)
                (fun r ↦ measurableSet_borelMultiplicityCell hB k r)
                (pairwise_disjoint_borelMultiplicityCell_right B k)
                (iUnion_borelMultiplicityCell_right B k)) v))) := rfl

end BorelMultiplicityMeasurable

end MeasureTheory

namespace ContinuousLinearMap

section ConwaySpectralMultiplicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma castLp_spectralMul_eq (N : H →L[ℂ] H)
    {ν₁ ν₂ : Measure (spectrum ℂ N)} (h : ν₁ = ν₂) (f : Lp ℂ 2 ν₁) :
    TauCeti.castLpₗᵢ (E := ℂ) (p := 2) (𝕜 := ℂ) h (N.spectralMul ν₁ f) =
      N.spectralMul ν₂ (TauCeti.castLpₗᵢ (E := ℂ) (p := 2) (𝕜 := ℂ) h f) := by
  subst h
  simp

private lemma mapCLM_eval {ι : Type*} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    (T : ∀ i, E i →L[ℂ] F i) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i, ‖T i‖ ≤ K)
    (x : lp E 2) (i : ι) :
    (lp.mapCLM 2 T hK hTK x) i = T i (x i) := by
  simp

private lemma lpCongrRight_mapCLM_intertwine {ι : Type*} {G₁ G₂ : ι → Type*}
    [∀ i, NormedAddCommGroup (G₁ i)] [∀ i, NormedSpace ℂ (G₁ i)]
    [∀ i, NormedAddCommGroup (G₂ i)] [∀ i, NormedSpace ℂ (G₂ i)]
    (U : ∀ i, G₁ i ≃ₗᵢ[ℂ] G₂ i)
    (T₁ : ∀ i, G₁ i →L[ℂ] G₁ i) (T₂ : ∀ i, G₂ i →L[ℂ] G₂ i)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hT₁ : ∀ i, ‖T₁ i‖ ≤ K₁)
    (hK₂ : 0 ≤ K₂) (hT₂ : ∀ i, ‖T₂ i‖ ≤ K₂)
    (hinter : ∀ i x, U i (T₁ i x) = T₂ i (U i x)) (x : lp G₁ 2) :
    LinearIsometryEquiv.lpCongrRight (𝕜 := ℂ) (p := 2) U (lp.mapCLM 2 T₁ hK₁ hT₁ x) =
      lp.mapCLM 2 T₂ hK₂ hT₂ (LinearIsometryEquiv.lpCongrRight (𝕜 := ℂ) (p := 2) U x) := by
  refine lp.ext (funext fun i ↦ ?_)
  rw [LinearIsometryEquiv.lpCongrRight_apply, mapCLM_eval, mapCLM_eval,
    LinearIsometryEquiv.lpCongrRight_apply, hinter]

private lemma lpComm_mapCLM_intertwine {ι κ : Type*} {G : ι → κ → Type*}
    [∀ i j, NormedAddCommGroup (G i j)] [∀ i j, NormedSpace ℂ (G i j)]
    (T : ∀ i j, G i j →L[ℂ] G i j) {K : ℝ} (hK : 0 ≤ K) (hTK : ∀ i j, ‖T i j‖ ≤ K)
    (y : lp (fun i ↦ lp (fun j ↦ G i j) 2) 2) :
    LinearIsometryEquiv.lpComm (𝕜 := ℂ)
        (lp.mapCLM 2 (fun i ↦ lp.mapCLM 2 (fun j ↦ T i j) hK (hTK i)) hK
          (fun _ ↦ lp.norm_mapCLM_le _ _ _ _) y) =
      lp.mapCLM 2 (fun j ↦ lp.mapCLM 2 (fun i ↦ T i j) hK (fun i ↦ hTK i j)) hK
        (fun _ ↦ lp.norm_mapCLM_le _ _ _ _) (LinearIsometryEquiv.lpComm (𝕜 := ℂ) y) := by
  refine lp.ext (funext fun j ↦ lp.ext (funext fun i ↦ ?_))
  rw [LinearIsometryEquiv.lpComm_apply_apply, mapCLM_eval, mapCLM_eval, mapCLM_eval, mapCLM_eval,
    LinearIsometryEquiv.lpComm_apply_apply]

private lemma trans4_intertwine {E₀ E₁ E₂ E₃ E₄ : Type*}
    {e₁ : E₀ → E₁} {e₂ : E₁ → E₂} {e₃ : E₂ → E₃} {e₄ : E₃ → E₄}
    {M₀ : E₀ → E₀} {M₁ : E₁ → E₁} {M₂ : E₂ → E₂} {M₃ : E₃ → E₃} {M₄ : E₄ → E₄}
    (h₁ : ∀ x, e₁ (M₀ x) = M₁ (e₁ x))
    (h₂ : ∀ x, e₂ (M₁ x) = M₂ (e₂ x))
    (h₃ : ∀ x, e₃ (M₂ x) = M₃ (e₃ x))
    (h₄ : ∀ x, e₄ (M₃ x) = M₄ (e₄ x)) (x : E₀) :
    e₄ (e₃ (e₂ (e₁ (M₀ x)))) = M₄ (e₄ (e₃ (e₂ (e₁ x)))) := by
  rw [h₁, h₂, h₃, h₄]

/-- `MeasureTheory.borelMultiplicityEquiv` intertwines the coordinatewise direct sums of
`N.spectralMul (μ.restrict (B k))` and
`N.spectralMul (μ.restrict (MeasureTheory.borelMultiplicitySet B n))`. -/
theorem borelMultiplicityEquiv_spectralMul (N : H →L[ℂ] H) (μ : Measure (spectrum ℂ N))
    {B : ℕ → Set (spectrum ℂ N)} (hB : ∀ k, MeasurableSet (B k))
    (hnull : μ (Set.univ \ MeasureTheory.borelMultiplicityRaw B 0) = 0)
    (x : lp (fun k : ℕ ↦ Lp ℂ 2 (μ.restrict (B k))) 2) :
    MeasureTheory.borelMultiplicityEquiv hB hnull
        (lp.mapCLM 2 (fun k ↦ N.spectralMul (μ.restrict (B k))) (norm_nonneg N)
          (fun _ ↦ N.norm_spectralMul_le _) x) =
      lp.mapCLM 2 (fun n ↦ N.spectralMul (μ.restrict (MeasureTheory.borelMultiplicitySet B n)))
        (norm_nonneg N) (fun _ ↦ N.norm_spectralMul_le _)
        (MeasureTheory.borelMultiplicityEquiv hB hnull x) := by
  simp only [MeasureTheory.borelMultiplicityEquiv_apply]
  exact trans4_intertwine
    (lpCongrRight_mapCLM_intertwine
      (fun k ↦ MeasureTheory.lpDisjointUnionEquiv μ (hB k)
        (fun r ↦ MeasureTheory.measurableSet_borelMultiplicityCell hB k r)
        (MeasureTheory.pairwise_disjoint_borelMultiplicityCell_right B k)
        (MeasureTheory.iUnion_borelMultiplicityCell_right B k))
      (fun k ↦ N.spectralMul (μ.restrict (B k)))
      (fun k ↦ lp.mapCLM 2
        (fun r ↦ N.spectralMul (μ.restrict (MeasureTheory.borelMultiplicityCell B k r)))
        (norm_nonneg N) (fun _ ↦ N.norm_spectralMul_le _))
      (norm_nonneg N) (fun _ ↦ N.norm_spectralMul_le _)
      (norm_nonneg N) (fun _ ↦ lp.norm_mapCLM_le _ _ _ _)
      (fun k f ↦ N.lpDisjointUnionEquiv_spectralMul μ (hB k)
        (fun r ↦ MeasureTheory.measurableSet_borelMultiplicityCell hB k r)
        (MeasureTheory.pairwise_disjoint_borelMultiplicityCell_right B k)
        (MeasureTheory.iUnion_borelMultiplicityCell_right B k) f))
    (lpComm_mapCLM_intertwine
      (fun k r ↦ N.spectralMul (μ.restrict (MeasureTheory.borelMultiplicityCell B k r)))
      (norm_nonneg N) (fun _ _ ↦ N.norm_spectralMul_le _))
    (lpCongrRight_mapCLM_intertwine
      (fun r ↦ (MeasureTheory.lpDisjointUnionEquiv μ
        (MeasureTheory.measurableSet_borelMultiplicityRaw hB r)
        (fun k ↦ MeasureTheory.measurableSet_borelMultiplicityCell hB k r)
        (MeasureTheory.pairwise_disjoint_borelMultiplicityCell_left B r)
        (MeasureTheory.iUnion_borelMultiplicityCell_left B r)).symm)
      (fun r ↦ lp.mapCLM 2
        (fun k ↦ N.spectralMul (μ.restrict (MeasureTheory.borelMultiplicityCell B k r)))
        (norm_nonneg N) (fun _ ↦ N.norm_spectralMul_le _))
      (fun r ↦ N.spectralMul (μ.restrict (MeasureTheory.borelMultiplicityRaw B r)))
      (norm_nonneg N) (fun _ ↦ lp.norm_mapCLM_le _ _ _ _)
      (norm_nonneg N) (fun _ ↦ N.norm_spectralMul_le _)
      (fun r u ↦ by
        let Ψ := MeasureTheory.lpDisjointUnionEquiv μ
          (MeasureTheory.measurableSet_borelMultiplicityRaw hB r)
          (fun k ↦ MeasureTheory.measurableSet_borelMultiplicityCell hB k r)
          (MeasureTheory.pairwise_disjoint_borelMultiplicityCell_left B r)
          (MeasureTheory.iUnion_borelMultiplicityCell_left B r)
        apply Ψ.injective
        have hsp := N.lpDisjointUnionEquiv_spectralMul μ
          (MeasureTheory.measurableSet_borelMultiplicityRaw hB r)
          (fun k ↦ MeasureTheory.measurableSet_borelMultiplicityCell hB k r)
          (MeasureTheory.pairwise_disjoint_borelMultiplicityCell_left B r)
          (MeasureTheory.iUnion_borelMultiplicityCell_left B r) (Ψ.symm u)
        change Ψ (N.spectralMul _ (Ψ.symm u)) = lp.mapCLM 2 _ _ _ (Ψ (Ψ.symm u)) at hsp
        rw [Ψ.apply_symm_apply] at hsp
        exact (Ψ.apply_symm_apply _).trans hsp.symm))
    (lpCongrRight_mapCLM_intertwine
      (fun n ↦ TauCeti.castLpₗᵢ (E := ℂ) (p := 2) (𝕜 := ℂ)
        (MeasureTheory.restrict_borelMultiplicityRaw_eq hB hnull n))
      (fun r ↦ N.spectralMul (μ.restrict (MeasureTheory.borelMultiplicityRaw B r)))
      (fun n ↦ N.spectralMul (μ.restrict (MeasureTheory.borelMultiplicitySet B n)))
      (norm_nonneg N) (fun _ ↦ N.norm_spectralMul_le _)
      (norm_nonneg N) (fun _ ↦ N.norm_spectralMul_le _)
      (fun n f ↦ castLp_spectralMul_eq N
        (MeasureTheory.restrict_borelMultiplicityRaw_eq hB hnull n) f)) x

private lemma measure_compl_borelMultiplicityRaw_zero_eq_zero (N : H →L[ℂ] H)
    [IsStarNormal N] [SeparableSpace H]
    {μ : Measure (spectrum ℂ N)} [IsFiniteMeasure μ] (hμ : N.IsScalarSpectralMeasure μ) :
    μ (Set.univ \ MeasureTheory.borelMultiplicityRaw
      (fun k : ℕ ↦ {z : spectrum ℂ N |
        0 < (N.diagMeasure (N.borelCyclicSeq k)).rnDeriv μ z}) 0) = 0 := by
  let B : ℕ → Set (spectrum ℂ N) := fun k ↦
    {z : spectrum ℂ N | 0 < (N.diagMeasure (N.borelCyclicSeq k)).rnDeriv μ z}
  have hB (k : ℕ) : MeasurableSet (B k) :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
  let S : Set (spectrum ℂ N) := Set.univ \ MeasureTheory.borelMultiplicityRaw B 0
  have hSm : MeasurableSet S :=
    MeasurableSet.univ.diff (MeasureTheory.measurableSet_borelMultiplicityRaw hB 0)
  have hdiag0 (k : ℕ) : N.diagMeasure (N.borelCyclicSeq k) S = 0 := by
    have hac := hμ.diagMeasure_absolutelyContinuous (N.borelCyclicSeq k)
    rw [← Measure.withDensity_rnDeriv_eq _ _ hac, withDensity_apply _ hSm,
      setLIntegral_eq_zero_iff hSm (Measure.measurable_rnDeriv _ _)]
    refine Eventually.of_forall fun z hzS ↦ ?_
    have hz_not : z ∉ B k := fun hzk ↦
      hzS.2 ((MeasureTheory.borelMultiplicityRaw_zero B).symm ▸ mem_iUnion.2 ⟨k, hzk⟩)
    exact nonpos_iff_eq_zero.1 (not_lt.1 hz_not)
  have hproj_ek (k : ℕ) : N.spectralPVM.proj S hSm (N.borelCyclicSeq k) = 0 := by
    have hsq := N.spectralPVM.enorm_sq_proj_apply S hSm (N.borelCyclicSeq k)
    rw [N.spectralPVM_diag, hdiag0 k, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero] at hsq
    exact hsq
  have hker_le (k : ℕ) :
      N.borelCyclicSubspace (N.borelCyclicSeq k) ≤ (N.spectralPVM.proj S hSm).ker := by
    rw [N.borelCyclicSubspace_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (N.spectralPVM.proj S hSm).isClosed_ker
    rintro w ⟨f, rfl⟩
    change N.spectralPVM.proj S hSm (N.borelCalculus f (N.borelCyclicSeq k)) = 0
    rw [← N.borelCalculus_indicator hSm, ← mul_apply_eq_comp,
      (N.commute_borelCalculus_borelCalculus _ f).eq, mul_apply_eq_comp,
      N.borelCalculus_indicator hSm, hproj_ek k, map_zero]
  have htop_ker : (⊤ : Submodule ℂ H) ≤ (N.spectralPVM.proj S hSm).ker := by
    rw [← N.topologicalClosure_iSup_borelCyclicSeq]
    exact Submodule.topologicalClosure_minimal _ (iSup_le hker_le)
      (N.spectralPVM.proj S hSm).isClosed_ker
  have hproj0 : N.spectralPVM.proj S hSm = 0 := by ext x; exact htop_ker trivial
  exact ((N.isScalarSpectralMeasure_iff μ).1 hμ S hSm).2 hproj0

/-- **Conway's Spectral Multiplicity Theorem** (Conway, *A Course in Functional Analysis*, Ch. IX,
Corollary 10.12). For any normal bounded operator `N` on a separable complex Hilbert space `H` and
any finite scalar-valued spectral measure `μ` of `N`, there exists an antitone sequence
`Δ : ℕ → Set (spectrum ℂ N)` of Borel subsets of `spectrum ℂ N` with `Δ 0 = Set.univ` such that `N`
is unitarily equivalent to the `ℓ²` direct sum of `N.spectralMul (μ.restrict (Δ n))`. -/
theorem exists_antitone_borel_isUnitarilyEquiv_directSum_spectralMul [SeparableSpace H]
    (N : H →L[ℂ] H) [IsStarNormal N] (μ : Measure (spectrum ℂ N)) [IsFiniteMeasure μ]
    (hμ : N.IsScalarSpectralMeasure μ) :
    ∃ Δ : ℕ → Set (spectrum ℂ N),
      Δ 0 = Set.univ ∧ Antitone Δ ∧ (∀ n, MeasurableSet (Δ n)) ∧
        N.IsUnitarilyEquiv
          (lp.mapCLM 2 (fun n ↦ N.spectralMul (μ.restrict (Δ n))) (norm_nonneg N)
            (fun _ ↦ N.norm_spectralMul_le _)) := by
  let B : ℕ → Set (spectrum ℂ N) := fun k ↦
    {z : spectrum ℂ N | 0 < (N.diagMeasure (N.borelCyclicSeq k)).rnDeriv μ z}
  have hB (k : ℕ) : MeasurableSet (B k) :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
  have hnull := measure_compl_borelMultiplicityRaw_zero_eq_zero N hμ
  let Δ := MeasureTheory.borelMultiplicitySet B
  refine ⟨Δ, MeasureTheory.borelMultiplicitySet_zero B,
    MeasureTheory.antitone_borelMultiplicitySet B,
    MeasureTheory.measurableSet_borelMultiplicitySet hB, ?_⟩
  have hstep1 := N.isUnitarilyEquiv_directSum_borelCyclicSeq
  have hstep2 :
      (lp.mapCLM 2
        (fun k : ℕ ↦ N.restrict
          (fun _ hy ↦ N.apply_mem_borelCyclicSubspace (N.borelCyclicSeq k) hy))
        (norm_nonneg N)
        (fun k ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg N) fun y ↦ by
          simpa only [← Submodule.norm_coe, coe_restrict_apply] using N.le_opNorm (y : H)))
        |>.IsUnitarilyEquiv
      (lp.mapCLM 2 (fun k ↦ N.spectralMul (μ.restrict (B k))) (norm_nonneg N)
        (fun _ ↦ N.norm_spectralMul_le _)) := by
    refine isUnitarilyEquiv_mapCLM _ _ (norm_nonneg N) _ (norm_nonneg N) _ fun k ↦ ?_
    exact (N.isUnitarilyEquiv_restrict_borelCyclicSubspace (N.borelCyclicSeq k)).trans
      (N.isUnitarilyEquiv_spectralMul_restrict_rnDeriv_pos
        (hμ.diagMeasure_absolutelyContinuous (N.borelCyclicSeq k)))
  have hstep3 :
      (lp.mapCLM 2 (fun k ↦ N.spectralMul (μ.restrict (B k))) (norm_nonneg N)
        (fun _ ↦ N.norm_spectralMul_le _)).IsUnitarilyEquiv
      (lp.mapCLM 2 (fun n ↦ N.spectralMul (μ.restrict (Δ n))) (norm_nonneg N)
        (fun _ ↦ N.norm_spectralMul_le _)) :=
    (isUnitarilyEquiv_iff _ _).2 ⟨MeasureTheory.borelMultiplicityEquiv hB hnull,
      N.borelMultiplicityEquiv_spectralMul μ hB hnull⟩
  exact (hstep1.trans hstep2).trans hstep3

/-- Borel planar-subset form of Conway's Spectral Multiplicity Theorem: there exists an antitone
sequence `Δ' : ℕ → Set ℂ` of Borel subsets of `ℂ` with `Δ' 0 = spectrum ℂ N` such that `N` is
unitarily equivalent to `⨁_n N.spectralMul (μ.restrict ((↑) ⁻¹' Δ' n))`. -/
theorem exists_antitone_borel_subset_spectrum_isUnitarilyEquiv [SeparableSpace H]
    (N : H →L[ℂ] H) [IsStarNormal N] (μ : Measure (spectrum ℂ N)) [IsFiniteMeasure μ]
    (hμ : N.IsScalarSpectralMeasure μ) :
    ∃ Δ' : ℕ → Set ℂ,
      Δ' 0 = spectrum ℂ N ∧ Antitone Δ' ∧ (∀ n, MeasurableSet (Δ' n)) ∧
        N.IsUnitarilyEquiv
          (lp.mapCLM 2
            (fun n ↦ N.spectralMul (μ.restrict (((↑) : spectrum ℂ N → ℂ) ⁻¹' Δ' n)))
            (norm_nonneg N) (fun _ ↦ N.norm_spectralMul_le _)) := by
  obtain ⟨Δ, hΔ0, hΔ_anti, hΔ_meas, hN⟩ :=
    exists_antitone_borel_isUnitarilyEquiv_directSum_spectralMul N μ hμ
  have hemb : MeasurableEmbedding ((↑) : spectrum ℂ N → ℂ) :=
    MeasurableEmbedding.subtypeVal (spectrum.isCompact ℂ N).isClosed.measurableSet
  let Δ' : ℕ → Set ℂ := fun n ↦ ((↑) : spectrum ℂ N → ℂ) '' Δ n
  have hpre (n : ℕ) : μ.restrict (Δ n) = μ.restrict (((↑) : spectrum ℂ N → ℂ) ⁻¹' Δ' n) :=
    congrArg μ.restrict (preimage_image_eq (Δ n) Subtype.coe_injective).symm
  have hcast :
      (lp.mapCLM 2 (fun n ↦ N.spectralMul (μ.restrict (Δ n))) (norm_nonneg N)
        (fun _ ↦ N.norm_spectralMul_le _)).IsUnitarilyEquiv
      (lp.mapCLM 2 (fun n ↦ N.spectralMul (μ.restrict (((↑) : spectrum ℂ N → ℂ) ⁻¹' Δ' n)))
        (norm_nonneg N) (fun _ ↦ N.norm_spectralMul_le _)) :=
    isUnitarilyEquiv_mapCLM _ _ (norm_nonneg N) _ (norm_nonneg N) _ fun n ↦
      (isUnitarilyEquiv_iff _ _).2 ⟨TauCeti.castLpₗᵢ (E := ℂ) (p := 2) (𝕜 := ℂ) (hpre n),
        castLp_spectralMul_eq N (hpre n)⟩
  exact ⟨Δ', by dsimp only [Δ']; rw [hΔ0, Subtype.coe_image_univ],
    fun m n hmn ↦ image_mono (hΔ_anti hmn),
    fun n ↦ hemb.measurableSet_image.2 (hΔ_meas n), hN.trans hcast⟩

private lemma isUnitarilyEquiv_spectralMul_restrictSpectralMulCLM (N : H →L[ℂ] H)
    (μ : Measure (spectrum ℂ N)) {B : Set (spectrum ℂ N)} (hB : MeasurableSet B) :
    (N.spectralMul (μ.restrict B)).IsUnitarilyEquiv
      (MeasureTheory.restrictSpectralMulCLM
        ((spectrum.isBounded ℂ N).subset (Subtype.coe_image_subset (spectrum ℂ N) B))
        (Measure.map ((↑) : spectrum ℂ N → ℂ) μ)) := by
  let ν : Measure ℂ := Measure.map ((↑) : spectrum ℂ N → ℂ) μ
  let B' : Set ℂ := ((↑) : spectrum ℂ N → ℂ) '' B
  have hemb : MeasurableEmbedding ((↑) : spectrum ℂ N → ℂ) :=
    MeasurableEmbedding.subtypeVal (spectrum.isCompact ℂ N).isClosed.measurableSet
  have hB'm : MeasurableSet B' := hemb.measurableSet_image.2 hB
  have hB'_bdd : Bornology.IsBounded B' :=
    (spectrum.isBounded ℂ N).subset (Subtype.coe_image_subset (spectrum ℂ N) B)
  have hmap_eq : Measure.map ((↑) : spectrum ℂ N → ℂ) (μ.restrict B) = ν.restrict B' := by
    ext A hA
    rw [Measure.map_apply measurable_subtypeVal hA,
      Measure.restrict_apply (hA.preimage measurable_subtypeVal),
      Measure.restrict_apply hA, Measure.map_apply measurable_subtypeVal (hA.inter hB'm),
      preimage_inter, preimage_image_eq B Subtype.coe_injective]
  have hmp : MeasurePreserving ((↑) : spectrum ℂ N → ℂ) (μ.restrict B) (ν.restrict B') :=
    ⟨measurable_subtypeVal, hmap_eq⟩
  let L := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ ((↑) : spectrum ℂ N → ℂ) hmp
  have hsurj : Function.Surjective L := by
    intro f₀
    let f_mk : spectrum ℂ N → ℂ := (Lp.aestronglyMeasurable f₀).mk f₀
    have hf_mk_meas : Measurable f_mk :=
      (Lp.aestronglyMeasurable f₀).stronglyMeasurable_mk.measurable
    let F : ℂ → ℂ := Function.extend ((↑) : spectrum ℂ N → ℂ) f_mk 0
    have hF_meas : Measurable F := hemb.measurable_extend hf_mk_meas measurable_const
    have hF_comp : F ∘ ((↑) : spectrum ℂ N → ℂ) = f_mk :=
      funext fun z ↦ Subtype.coe_injective.extend_apply f_mk 0 z
    have hF_mem : MemLp F 2 (ν.restrict B') := by
      rw [← hmap_eq, memLp_iff,
        inhmgELpNorm_map_measure hF_meas.aestronglyMeasurable measurable_subtypeVal.aemeasurable,
        hF_comp, inhmgELpNorm_congr_ae (Lp.aestronglyMeasurable f₀).ae_eq_mk.symm]
      exact Lp.inhmgELpNorm_lt_top f₀
    refine ⟨hF_mem.toLp F, Lp.ext ?_⟩
    have hcoe : (hF_mem.toLp F : ℂ → ℂ) ∘ ((↑) : spectrum ℂ N → ℂ) =ᵐ[μ.restrict B]
        F ∘ ((↑) : spectrum ℂ N → ℂ) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hF_mem.coeFn_toLp
    filter_upwards [Lp.coeFn_compMeasurePreserving (hF_mem.toLp F) hmp, hcoe,
      (Lp.aestronglyMeasurable f₀).ae_eq_mk] with z hz1 hz2 hz3
    exact hz1.trans (hz2.trans ((congrFun hF_comp z).trans hz3.symm))
  refine IsUnitarilyEquiv.symm ((isUnitarilyEquiv_iff _ _).2
    ⟨LinearIsometryEquiv.ofSurjective L hsurj, fun g ↦ ?_⟩)
  change L (MeasureTheory.restrictSpectralMulCLM hB'_bdd ν g) =
    N.spectralMul (μ.restrict B) (L g)
  symm
  rw [N.spectralMul_eq_iff]
  have hmg : (MeasureTheory.restrictSpectralMulCLM hB'_bdd ν g : ℂ → ℂ) ∘
      ((↑) : spectrum ℂ N → ℂ) =ᵐ[μ.restrict B]
      (fun w : ℂ ↦ w * g w) ∘ ((↑) : spectrum ℂ N → ℂ) :=
    hmp.quasiMeasurePreserving.ae_eq_comp
      (MeasureTheory.coeFn_restrictSpectralMulCLM hB'_bdd hB'm ν g)
  filter_upwards [Lp.coeFn_compMeasurePreserving g hmp,
    Lp.coeFn_compMeasurePreserving (MeasureTheory.restrictSpectralMulCLM hB'_bdd ν g) hmp,
    hmg] with z hzg hzLg hzmul
  dsimp only [L]
  rw [Lp.compMeasurePreservingₗᵢ_apply, Lp.compMeasurePreservingₗᵢ_apply, hzg, hzLg, hzmul]
  rfl

/-- Ambient complex-plane form of Conway's Spectral Multiplicity Theorem: pushing `μ` forward to
`ν = Measure.map Subtype.val μ : Measure ℂ`, there exists an antitone sequence `Δ' : ℕ → Set ℂ` of
bounded Borel subsets of `ℂ` with `Δ' 0 = spectrum ℂ N` such that `N` is unitarily equivalent to
the `ℓ²` direct sum of `MeasureTheory.restrictSpectralMulCLM (hΔ'_bdd n) ν`. -/
theorem exists_antitone_borel_complex_isUnitarilyEquiv [SeparableSpace H]
    (N : H →L[ℂ] H) [IsStarNormal N] (μ : Measure (spectrum ℂ N)) [IsFiniteMeasure μ]
    (hμ : N.IsScalarSpectralMeasure μ) :
    ∃ (Δ' : ℕ → Set ℂ) (hΔ'_bdd : ∀ n, Bornology.IsBounded (Δ' n))
      (hΔ'_norm : ∀ n, ∀ z ∈ Δ' n, ‖z‖ ≤ ‖N‖),
      Δ' 0 = spectrum ℂ N ∧ Antitone Δ' ∧ (∀ n, MeasurableSet (Δ' n)) ∧
        N.IsUnitarilyEquiv
          (lp.mapCLM 2
            (fun n ↦ MeasureTheory.restrictSpectralMulCLM (hΔ'_bdd n)
              (Measure.map ((↑) : spectrum ℂ N → ℂ) μ))
            (norm_nonneg N)
            (fun n ↦ MeasureTheory.norm_restrictSpectralMulCLM_le_of_bound (hΔ'_bdd n) _
              (norm_nonneg N) (hΔ'_norm n))) := by
  obtain ⟨Δ, hΔ0, hΔ_anti, hΔ_meas, hN⟩ :=
    exists_antitone_borel_isUnitarilyEquiv_directSum_spectralMul N μ hμ
  have hemb : MeasurableEmbedding ((↑) : spectrum ℂ N → ℂ) :=
    MeasurableEmbedding.subtypeVal (spectrum.isCompact ℂ N).isClosed.measurableSet
  let Δ' : ℕ → Set ℂ := fun n ↦ ((↑) : spectrum ℂ N → ℂ) '' Δ n
  have hΔ'_bdd (n : ℕ) : Bornology.IsBounded (Δ' n) :=
    (spectrum.isBounded ℂ N).subset (Subtype.coe_image_subset (spectrum ℂ N) (Δ n))
  have hΔ'_norm (n : ℕ) : ∀ z ∈ Δ' n, ‖z‖ ≤ ‖N‖ := by
    rintro _ ⟨z, -, rfl⟩
    by_cases hH : Nontrivial H
    · exact spectrum.norm_le_norm_of_mem z.property
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
      exact False.elim (by simpa [spectrum.of_subsingleton] using z.property)
  have hrel :
      (lp.mapCLM 2 (fun n ↦ N.spectralMul (μ.restrict (Δ n))) (norm_nonneg N)
        (fun _ ↦ N.norm_spectralMul_le _)).IsUnitarilyEquiv
      (lp.mapCLM 2
        (fun n ↦ MeasureTheory.restrictSpectralMulCLM (hΔ'_bdd n)
          (Measure.map ((↑) : spectrum ℂ N → ℂ) μ))
        (norm_nonneg N)
        (fun n ↦ MeasureTheory.norm_restrictSpectralMulCLM_le_of_bound (hΔ'_bdd n) _
          (norm_nonneg N) (hΔ'_norm n))) :=
    isUnitarilyEquiv_mapCLM _ _ (norm_nonneg N) _ (norm_nonneg N) _ fun n ↦
      isUnitarilyEquiv_spectralMul_restrictSpectralMulCLM N μ (hΔ_meas n)
  exact ⟨Δ', hΔ'_bdd, hΔ'_norm, by dsimp only [Δ']; rw [hΔ0, Subtype.coe_image_univ],
    fun m n hmn ↦ image_mono (hΔ_anti hmn),
    fun n ↦ hemb.measurableSet_image.2 (hΔ_meas n), hN.trans hrel⟩

end ConwaySpectralMultiplicity

end ContinuousLinearMap

/-! ### Compact spectrum realization and concrete `ℓ²(ℕ, ℂ)` benchmarks
-/

namespace ContinuousLinearMap

/-- **Compact Spectrum Realization.** On any infinite-dimensional complex Hilbert space `H`, every
nonempty compact subset `K ⊆ ℂ` is the spectrum of a normal bounded operator `N : H →L[ℂ] H`. -/
theorem exists_isStarNormal_spectrum_eq_of_isCompact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) {K : Set ℂ}
    (hne : K.Nonempty) (hK : IsCompact K) :
    ∃ N : H →L[ℂ] H, IsStarNormal N ∧ spectrum ℂ N = K := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ H
  have hs_inf : Infinite s := by
    by_contra hs_fin
    rw [not_infinite_iff_finite] at hs_fin
    let _ : Fintype s := Fintype.ofFinite s
    have htop : (⊤ : Submodule ℂ H) ≤ Submodule.span ℂ (Set.range b) := by
      intro x _
      have hx : x = ∑ i : s, b.repr x i • b i :=
        (b.hasSum_repr x).unique (hasSum_fintype _)
      rw [hx]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hfg : (⊤ : Submodule ℂ H).FG := by
      have htop_eq : (⊤ : Submodule ℂ H) = Submodule.span ℂ (Set.range b) :=
        le_antisymm htop le_top
      rw [htop_eq]
      exact Submodule.fg_span (Set.finite_range b)
    have : Module.Finite ℂ (⊤ : Submodule ℂ H) := Module.Finite.iff_fg.2 hfg
    exact hinf (Module.Finite.equiv Submodule.topEquiv)
  let emb : ℕ ↪ s := Infinite.natEmbedding s
  obtain ⟨t, htK, htc, hKt⟩ := hK.exists_countable_dense_subset
  have htne : t.Nonempty := (hne.mono hKt).of_closure
  obtain ⟨f₀, rfl⟩ := htc.exists_eq_range htne
  let z₀ : ℂ := hne.some
  have hz₀ : z₀ ∈ K := hne.some_mem
  let f : s → ℂ := Function.extend emb f₀ (fun _ ↦ z₀)
  have hfK (i : s) : f i ∈ K := by
    by_cases hi : i ∈ Set.range emb
    · obtain ⟨n, rfl⟩ := hi
      simpa only [f, emb.injective.extend_apply] using htK ⟨n, rfl⟩
    · simp only [f, Function.extend_apply' _ _ _ hi, hz₀]
  have hcl : closure (Set.range f) = K := by
    refine Subset.antisymm ?_ (hKt.trans (closure_mono ?_))
    · rw [← hK.isClosed.closure_eq]
      exact closure_mono (Set.forall_mem_range.2 hfK)
    · rintro _ ⟨n, rfl⟩
      exact ⟨emb n, emb.injective.extend_apply f₀ (fun _ ↦ z₀) n⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hmem : Memℓp f ∞ := memℓp_infty ⟨r, Set.forall_mem_range.2 fun i ↦ by
    simpa [dist_zero_right] using hr (hfK i)⟩
  let d : ℓ^∞(s, ℂ) := ⟨f, hmem⟩
  let D : ℓ²(s, ℂ) →L[ℂ] ℓ²(s, ℂ) := lp.diagonalCLM (p := 2) d
  let N : H →L[ℂ] H := b.repr.symm.conjStarAlgEquiv D
  have hND : D.IsUnitarilyEquiv N :=
    (isUnitarilyEquiv_iff_exists_conjStarAlgEquiv D N).2 ⟨b.repr.symm, rfl⟩
  have : IsStarNormal D := lp.isStarNormal_diagonalCLM d
  refine ⟨N, hND.isStarNormal, ?_⟩
  rw [← hND.spectrum_eq, lp.spectrum_diagonalCLM]
  exact hcl

end ContinuousLinearMap

namespace lp

section SequenceBenchmarks

private lemma sum_rpow_comp_equiv_le (x : lp (fun _ : ℕ ↦ ℂ) 2) (σ : ℕ ≃ ℕ) (s : Finset ℕ) :
    ∑ n ∈ s, ‖x (σ n)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hmap : ∑ n ∈ s, ‖x (σ n)‖ ^ (2 : ℝ≥0∞).toReal =
      ∑ m ∈ s.map σ.toEmbedding, ‖x m‖ ^ (2 : ℝ≥0∞).toReal := by
    simp [Finset.sum_map]
  rw [hmap]
  exact lp.sum_rpow_le_norm_rpow hp x (s.map σ.toEmbedding)

private def permLpAux (σ : ℕ ≃ ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ x (σ n), memℓp_gen' (sum_rpow_comp_equiv_le x σ)⟩

private lemma norm_permLpAux_le (σ : ℕ ≃ ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖permLpAux σ x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg x) (sum_rpow_comp_equiv_le x σ)

private def permEquivₗᵢ (σ : ℕ ≃ ℕ) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun := permLpAux σ
  invFun := permLpAux σ.symm
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl
  left_inv x := by ext n; simp [permLpAux]
  right_inv y := by ext n; simp [permLpAux]
  norm_map' x := by
    refine le_antisymm (norm_permLpAux_le σ x) ?_
    have hxx : permLpAux σ.symm (permLpAux σ x) = x := by ext n; simp [permLpAux]
    have h2 := norm_permLpAux_le σ.symm (permLpAux σ x)
    rwa [hxx] at h2

/-- Permuting a bounded sequence `d : ℓ^∞(ℕ, ℂ)` along any bijection `σ : ℕ ≃ ℕ` produces a bounded
sequence `permSeq d σ : ℓ^∞(ℕ, ℂ)`. -/
def permSeq (d : ℓ^∞(ℕ, ℂ)) (σ : ℕ ≃ ℕ) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n ↦ d (σ n), memℓp_infty ⟨‖d‖, Set.forall_mem_range.2 fun n ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero d (σ n)⟩⟩

@[simp] theorem permSeq_apply (d : ℓ^∞(ℕ, ℂ)) (σ : ℕ ≃ ℕ) (n : ℕ) :
    permSeq d σ n = d (σ n) := by
  simp [permSeq]

/-- **Positive multiplicity benchmark on `lp (fun _ : ℕ ↦ ℂ) 2`.** Every bounded diagonal operator
`lp.diagonalCLM (p := 2) d` on `lp (fun _ : ℕ ↦ ℂ) 2` is unitarily equivalent to the permuted
diagonal operator `lp.diagonalCLM (p := 2) (permSeq d σ)` for any bijection `σ : ℕ ≃ ℕ`. -/
theorem isUnitarilyEquiv_diagonalCLM_comp_equiv (d : ℓ^∞(ℕ, ℂ)) (σ : ℕ ≃ ℕ) :
    (lp.diagonalCLM (p := 2) d).IsUnitarilyEquiv
      (lp.diagonalCLM (p := 2) (permSeq d σ)) := by
  refine (ContinuousLinearMap.isUnitarilyEquiv_iff _ _).2 ⟨permEquivₗᵢ σ, fun x ↦ ?_⟩
  ext n
  simp [permEquivₗᵢ, permLpAux]

/-- **Positive rank-one coordinate benchmark on `lp (fun _ : ℕ ↦ ℂ) 2`.** The rank-one coordinate
projections onto coordinates `0` and `1` of `lp (fun _ : ℕ ↦ ℂ) 2` are unitarily equivalent normal
operators. -/
theorem isUnitarilyEquiv_diagonalCLM_single_zero_one :
    (lp.diagonalCLM (p := 2) (lp.single ∞ (0 : ℕ) (1 : ℂ))).IsUnitarilyEquiv
      (lp.diagonalCLM (p := 2) (lp.single ∞ (1 : ℕ) (1 : ℂ))) := by
  have h := isUnitarilyEquiv_diagonalCLM_comp_equiv
    (lp.single ∞ (0 : ℕ) (1 : ℂ)) (Equiv.swap 0 1)
  have hseq : permSeq (lp.single ∞ (0 : ℕ) (1 : ℂ)) (Equiv.swap 0 1) =
      lp.single ∞ (1 : ℕ) (1 : ℂ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [lp.single_apply]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [lp.single_apply]
      · simp [lp.single_apply, Equiv.swap_apply_of_ne_of_ne hn0 hn1, hn0, hn1]
  rwa [hseq] at h

/-- **Negative multiplicity benchmark on `lp (fun _ : ℕ ↦ ℂ) 2`.** There exist two normal bounded
operators `P₁` and `P₂` on `lp (fun _ : ℕ ↦ ℂ) 2` with identical spectrum `{0, 1}` and identical
operator norm `1` that are not unitarily equivalent (rank-`1` vs. rank-`2` multiplicity at `1`). -/
theorem exists_isStarNormal_same_spectrum_not_isUnitarilyEquiv_nat :
    ∃ P₁ P₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      IsStarNormal P₁ ∧ IsStarNormal P₂ ∧
        spectrum ℂ P₁ = ({0, 1} : Set ℂ) ∧ spectrum ℂ P₂ = ({0, 1} : Set ℂ) ∧
        ‖P₁‖ = 1 ∧ ‖P₂‖ = 1 ∧ ¬ P₁.IsUnitarilyEquiv P₂ := by
  let d₁ : ℓ^∞(ℕ, ℂ) := lp.single ∞ (0 : ℕ) (1 : ℂ)
  let d₂ : ℓ^∞(ℕ, ℂ) := lp.single ∞ (0 : ℕ) (1 : ℂ) + lp.single ∞ (1 : ℕ) (1 : ℂ)
  let P₁ := lp.diagonalCLM (p := 2) d₁
  let P₂ := lp.diagonalCLM (p := 2) d₂
  have hran₁ : Set.range d₁ = ({0, 1} : Set ℂ) := by
    ext z
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr (by simpa [d₁] using hn.symm)
      · exact Or.inl (by simpa [d₁, lp.single_apply, hn0] using hn.symm)
    · rcases hz with rfl | rfl
      · exact ⟨1, by simp [d₁, lp.single_apply]⟩
      · exact ⟨0, by simp [d₁]⟩
  have hran₂ : Set.range d₂ = ({0, 1} : Set ℂ) := by
    ext z
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hz ↦ ?_⟩
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr (by simpa [d₂, lp.single_apply] using hn.symm)
      · rcases eq_or_ne n 1 with rfl | hn1
        · exact Or.inr (by simpa [d₂, lp.single_apply] using hn.symm)
        · exact Or.inl (by simpa [d₂, lp.single_apply, hn0, hn1] using hn.symm)
    · rcases hz with rfl | rfl
      · exact ⟨2, by simp [d₂, lp.single_apply]⟩
      · exact ⟨0, by simp [d₂, lp.single_apply]⟩
  have hcl : closure ({0, 1} : Set ℂ) = ({0, 1} : Set ℂ) :=
    ((Set.finite_singleton 1).insert 0).isClosed.closure_eq
  have hnorm₁ : ‖d₁‖ = 1 :=
    (lp.norm_single (E := fun _ : ℕ ↦ ℂ) ENNReal.zero_lt_top (i := 0) (1 : ℂ)).trans norm_one
  have hnorm₂ : ‖d₂‖ = 1 := by
    refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_) ?_
    · rcases eq_or_ne n 0 with rfl | hn0
      · simp [d₂, lp.single_apply]
      · rcases eq_or_ne n 1 with rfl | hn1
        · simp [d₂, lp.single_apply]
        · simp [d₂, lp.single_apply, hn0, hn1]
    · simpa [d₂, lp.single_apply] using lp.norm_apply_le_norm ENNReal.top_ne_zero d₂ 0
  refine ⟨P₁, P₂, lp.isStarNormal_diagonalCLM d₁, lp.isStarNormal_diagonalCLM d₂,
    by rw [lp.spectrum_diagonalCLM, hran₁, hcl],
    by rw [lp.spectrum_diagonalCLM, hran₂, hcl],
    by rw [lp.norm_diagonalCLM, hnorm₁],
    by rw [lp.norm_diagonalCLM, hnorm₂], ?_⟩
  intro hEq
  obtain ⟨U, hU⟩ := (ContinuousLinearMap.isUnitarilyEquiv_iff P₁ P₂).1 hEq
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (0 : ℕ) (1 : ℂ)
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (1 : ℕ) (1 : ℂ)
  let v₀ := U.symm e₀
  let v₁ := U.symm e₁
  have hP₂_e₀ : P₂ e₀ = e₀ := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [P₂, d₂, e₀, lp.single_apply]
    · simp [P₂, d₂, e₀, lp.single_apply, hn0]
  have hP₂_e₁ : P₂ e₁ = e₁ := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [P₂, d₂, e₁, lp.single_apply]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [P₂, d₂, e₁, lp.single_apply]
      · simp [P₂, d₂, e₁, lp.single_apply, hn1]
  have hfix (v : lp (fun _ : ℕ ↦ ℂ) 2) (hv : P₁ v = v) : v = v 0 • e₀ := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [e₀]
    · have hvn := congrArg (fun w : lp (fun _ : ℕ ↦ ℂ) 2 ↦ w n) hv
      simpa [P₁, d₁, e₀, lp.single_apply, hn0] using hvn.symm
  have hv₀_eq : v₀ = v₀ 0 • e₀ := hfix v₀ (U.injective (by
    rw [hU v₀, U.apply_symm_apply, hP₂_e₀]))
  have hv₁_eq : v₁ = v₁ 0 • e₀ := hfix v₁ (U.injective (by
    rw [hU v₁, U.apply_symm_apply, hP₂_e₁]))
  have he₀_norm : ‖e₀‖ = 1 :=
    (lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) (i := 0) (1 : ℂ)).trans norm_one
  have he₁_norm : ‖e₁‖ = 1 :=
    (lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) (i := 1) (1 : ℂ)).trans norm_one
  have hv₀0_ne : v₀ 0 ≠ 0 := by
    intro h0
    have hn : ‖v₀‖ = 1 := (U.symm.norm_map e₀).trans he₀_norm
    rw [hv₀_eq, h0, zero_smul, norm_zero] at hn; norm_num at hn
  have hv₁0_ne : v₁ 0 ≠ 0 := by
    intro h0
    have hn : ‖v₁‖ = 1 := (U.symm.norm_map e₁).trans he₁_norm
    rw [hv₁_eq, h0, zero_smul, norm_zero] at hn; norm_num at hn
  have hinner_zero : ⟪v₀, v₁⟫_ℂ = 0 := by
    rw [U.symm.inner_map_map, lp.inner_single_left]
    simp [e₁, lp.single_apply]
  rw [hv₀_eq, hv₁_eq, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
    he₀_norm] at hinner_zero
  simp [hv₀0_ne, hv₁0_ne] at hinner_zero

/-- **Negative scalar-measure benchmark on `lp (fun _ : ℕ ↦ ℂ) 2`.** Because `lp (fun _ : ℕ ↦ ℂ) 2`
is nontrivial, the zero measure is never a scalar-valued spectral measure of any normal operator on
`lp (fun _ : ℕ ↦ ℂ) 2`, whereas a finite scalar-valued spectral measure always exists. -/
theorem not_isScalarSpectralMeasure_zero_nat
    (N : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) [IsStarNormal N] :
    ¬ N.IsScalarSpectralMeasure 0 ∧
      ∃ μ : Measure (spectrum ℂ N), IsFiniteMeasure μ ∧ N.IsScalarSpectralMeasure μ := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := lp.separableSpace ENNReal.ofNat_ne_top
  refine ⟨fun h0 ↦ ?_, N.exists_isScalarSpectralMeasure⟩
  have hp := ((N.isScalarSpectralMeasure_iff 0).1 h0 Set.univ MeasurableSet.univ).1 rfl
  rw [N.spectralPVM.proj_univ] at hp
  have he := congrArg (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦
    T (lp.single 2 (0 : ℕ) (1 : ℂ)) 0) hp
  simp at he

end SequenceBenchmarks

end lp
