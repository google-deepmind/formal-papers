module

public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Broken Polynomial Discontinuous Galerkin Spaces and Basis-Free $L^2$-Projection Stability

This module develops coordinate-free broken polynomial discontinuous Galerkin (DG) spaces and
basis-free variational $L^2$-projection $L^\infty$-stability on affine-equivalent polytopal meshes,
building directly on `Module.polyFunSubmodule` and
`PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse`:

1. **Reference $L^2(\widehat{K})$-orthonormal polynomial bases and basis-free $L^2$-projection
   $L^\infty$-stability**: spectral diagonalization of the positive-definite polynomial Gram mass
   matrix on a compact reference cell `KHat` with nonempty interior yields an explicit finite
   $L^2(\widehat{K}, \mu)$-orthonormal basis of `Module.polyFunSubmodule E k`. Pushing forward along
   any invertible affine map `A : E ≃ᵃ[ℝ] E` via `FiniteElement.affineScaledBasis` yields unique
   Riesz representation (`FiniteElement.l2RieszRepLM`) and transformation-independent
   $L^\infty$-stability (`FiniteElement.exists_abs_l2Proj_polyFunSubmodule_affine_le`) for every
   variational $L^2(A '' KHat)$-projection onto `Module.polyFunSubmodule E k`, without choosing or
   exposing any basis in user-facing signatures.
2. **Broken polynomial DG submodule (`FiniteElement.brokenPolySubmodule`)**: on an arbitrary indexed
   cell family `cell : K → Set E` (allowing closed cells overlapping on null boundary facets),
   `brokenPolySubmodule μ k cell` consists of functions `v : E → ℝ` agreeing
   `μ.restrict (cell κ)`-almost everywhere with a degree-`≤ k` polynomial on every cell `κ`. When
   `cell κ` has nonempty interior, the polynomial representative on `cell κ` is unique globally on
   `E` (`FiniteElement.cellPolyRep`), recovers pointwise $L^\infty$, gradient inverse, and
   $L^\infty$–$L^1$ cell-oscillation bounds on regular closed cells
   (`closure (interior (cell κ)) = cell κ`), and admits linear cellwise assembly
   (`FiniteElement.assembleBrokenPoly`) on countable `AEDisjoint` cell partitions together with
   global strong measurability (`FiniteElement.aestronglyMeasurable_of_mem_brokenPolySubmodule`).
3. **Concrete non-vacuity and discontinuity witnesses**: a discontinuous piecewise-$\mathcal{P}^1$
   element on `[0, 1] ∪ [1, 2]` with a nonzero jump across `x = 1`, and a variational
   $L^2([0, 1])$-projection witness on $\mathcal{P}^1(\mathbb{R})$.

## Main declarations

* `FiniteElement.const_mem_polyFunSubmodule`, `FiniteElement.comp_affineEquiv_mem_polyFunSubmodule`:
  constant membership and affine composition invariance for `Module.polyFunSubmodule E k`.
* `FiniteElement.exists_l2OrthonormalBasis_polyFunSubmodule`,
  `FiniteElement.l2RieszRepLM`, `FiniteElement.setIntegral_l2RieszRepLM_mul`,
  `FiniteElement.l2RieszRepLM_unique`, `FiniteElement.existsUnique_l2RieszRep_polyFunSubmodule`,
  `FiniteElement.exists_abs_l2Proj_polyFunSubmodule_affine_le`: reference $L^2$-orthonormal
  polynomial basis, linear Riesz representation map on `Module.polyFunSubmodule E k`, and
  basis-free affine-invariant $L^\infty$-stability of variational $L^2$-projections.
* `FiniteElement.brokenPolySubmodule`, `FiniteElement.const_mem_brokenPolySubmodule`,
  `FiniteElement.cellPolyRep`, `FiniteElement.ae_eq_cellPolyRep`,
  `FiniteElement.cellPolyRep_unique`, `FiniteElement.cellPolyRep_const`,
  `FiniteElement.setIntegral_eq_cellPolyRep`, `FiniteElement.abs_cellPolyRep_le_of_ae_le`,
  `FiniteElement.abs_cellPolyRep_le_of_forall_le`,
  `FiniteElement.aestronglyMeasurable_of_mem_brokenPolySubmodule`: broken polynomial DG space,
  unique cellwise polynomial representative linear map, trace/supremum transfer to closed cells,
  and global `AEStronglyMeasurable` inheritance on countable covers.
* `FiniteElement.assembleBrokenPolyFun`, `FiniteElement.ae_eq_assembleBrokenPolyFun`,
  `FiniteElement.assembleBrokenPoly`, `FiniteElement.cellPolyRep_assembleBrokenPoly`,
  `FiniteElement.abs_assembleBrokenPoly_le`: cellwise assembly linear map
  `(K → Module.polyFunSubmodule E k) →ₗ[ℝ] brokenPolySubmodule μ k cell` on countable `AEDisjoint`
  measurable partitions.
* `FiniteElement.exists_brokenPolySubmodule_jump_witness_1d`,
  `FiniteElement.exists_l2RieszRepLM_interval_p1_witness`: standard Lean axioms interface-jump and
  variational
  projection witnesses.
-/

@[expose] public section

namespace FiniteElement

open MeasureTheory Set

/-! ### 1. Reference $L^2$-Orthonormal Polynomial Bases and Basis-Free $L^2$-Projection Stability -/

section PolynomialInvariance

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Constant functions belong to `Module.polyFunSubmodule E k` for every degree `k : ℕ`. -/
theorem const_mem_polyFunSubmodule (k : ℕ) (c : ℝ) :
    (fun _ : E ↦ c) ∈ Module.polyFunSubmodule E k := by
  let e := (Module.finBasis ℝ E).equivFun.toAffineEquiv
  refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mpr
    ⟨MvPolynomial.C c, ?_, fun _ ↦ by simp⟩
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]
  exact Nat.zero_le k

/-- Precomposition with any invertible affine equivalence `A : E ≃ᵃ[ℝ] E` preserves
`Module.polyFunSubmodule E k`. -/
theorem comp_affineEquiv_mem_polyFunSubmodule {k : ℕ} (A : E ≃ᵃ[ℝ] E) {p : E → ℝ}
    (hp : p ∈ Module.polyFunSubmodule E k) :
    (p ∘ A) ∈ Module.polyFunSubmodule E k := by
  let e := (Module.finBasis ℝ E).equivFun.toAffineEquiv
  obtain ⟨r, hr, hpr⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp hp
  exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (A.trans e)).mpr ⟨r, hr, fun u ↦ hpr (A u)⟩

end PolynomialInvariance

section VariationalProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma setIntegral_sq_pos_of_mem_polyFunSubmodule (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {k : ℕ} {K : Set E}
    (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    {p : E → ℝ} (hp : p ∈ Module.polyFunSubmodule E k) (hp_ne : p ≠ 0) :
    0 < ∫ u in K, (p u) ^ 2 ∂μ := by
  have hK_fin : μ K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hp_cont : Continuous p :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous
  have hsq_cont : Continuous (fun u ↦ (p u) ^ 2) := hp_cont.pow 2
  have hex : ∃ u₀ ∈ interior K, p u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hInt : (interior (interior K)).Nonempty := by rwa [interior_interior]
    exact hp_ne (polyFunSubmodule_eq_zero_of_eqOn_zero hInt hp hall)
  obtain ⟨u₀, hu₀_int, hu₀_nz⟩ := hex
  let c₀ : ℝ := (p u₀) ^ 2 / 2
  have hc₀_pos : 0 < c₀ := half_pos (sq_pos_of_ne_zero hu₀_nz)
  let U : Set E := interior K ∩ {u : E | c₀ < (p u) ^ 2}
  have hU_open : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const hsq_cont)
  have hu₀_U : u₀ ∈ U := ⟨hu₀_int, half_lt_self (sq_pos_of_ne_zero hu₀_nz)⟩
  have hU_sub : U ⊆ K := Set.inter_subset_left.trans interior_subset
  have hU_pos : 0 < μ U := hU_open.measure_pos μ ⟨u₀, hu₀_U⟩
  have hU_fin : μ U ≠ ⊤ := ne_top_of_le_ne_top hK_fin (measure_mono hU_sub)
  have hU_real_pos : 0 < μ.real U := ENNReal.toReal_pos hU_pos.ne' hU_fin
  have hint_K : IntegrableOn (fun u ↦ (p u) ^ 2) K μ :=
    hsq_cont.continuousOn.integrableOn_compact hK_comp
  calc 0 < c₀ * μ.real U := mul_pos hc₀_pos hU_real_pos
    _ = ∫ _ in U, c₀ ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ u in U, (p u) ^ 2 ∂μ :=
      setIntegral_mono_on (integrableOn_const hU_fin) (hint_K.mono_set hU_sub)
        hU_open.measurableSet fun u hu ↦ hu.2.le
    _ ≤ ∫ u in K, (p u) ^ 2 ∂μ :=
      setIntegral_mono_set hint_K (Filter.Eventually.of_forall fun u ↦ sq_nonneg (p u))
        hU_sub.eventuallySubset

private lemma integrableOn_mul_of_mem_polyFunSubmodule (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
    {k : ℕ} {K : Set E} (hK_comp : IsCompact K) {p q : E → ℝ}
    (hp : p ∈ Module.polyFunSubmodule E k) (hq : q ∈ Module.polyFunSubmodule E k) :
    IntegrableOn (fun u ↦ p u * q u) K μ :=
  (((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp).1.continuous).mul
    ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous)
    ).continuousOn.integrableOn_compact hK_comp

private lemma polyGramMatrix_spectral_decomp (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (k : ℕ) {KHat : Set E}
    (hKHat_comp : IsCompact KHat) (hKHat_int : (interior KHat).Nonempty)
    (e₀ : Module.Basis (Fin (Module.finrank ℝ (Module.polyFunSubmodule E k))) ℝ
      (Module.polyFunSubmodule E k)) :
    ∃ (G : Matrix (Fin (Module.finrank ℝ (Module.polyFunSubmodule E k)))
        (Fin (Module.finrank ℝ (Module.polyFunSubmodule E k))) ℝ)
      (hH : G.IsHermitian),
      (∀ c d : Fin (Module.finrank ℝ (Module.polyFunSubmodule E k)) → ℝ,
        ∫ u in KHat, (∑ i, c i • e₀ i).val u * (∑ j, d j • e₀ j).val u ∂μ =
          dotProduct c (G.mulVec d)) ∧
      (∀ i j, dotProduct ⇑(hH.eigenvectorBasis i) ⇑(hH.eigenvectorBasis j) =
        if i = j then 1 else 0) ∧
      (∀ i, 0 < hH.eigenvalues i) := by
  classical
  let P := Module.polyFunSubmodule E k
  let n := Module.finrank ℝ P
  let G : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ∫ u in KHat, (e₀ i).val u * (e₀ j).val u ∂μ
  have hG_symm : G.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    simp only [G, Matrix.of_apply]; congr 1; ext u; ring
  have hquad : ∀ c d : Fin n → ℝ,
      ∫ u in KHat, (∑ i : Fin n, c i • e₀ i).val u * (∑ j : Fin n, d j • e₀ j).val u ∂μ =
        dotProduct c (G.mulVec d) := fun c d ↦ by
    have hfun : (fun u ↦ (∑ i : Fin n, c i • e₀ i).val u * (∑ j : Fin n, d j • e₀ j).val u) =
        fun u ↦ ∑ i : Fin n, c i * ∑ j : Fin n, ((e₀ i).val u * (e₀ j).val u) * d j := by
      ext u
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun, MeasureTheory.integral_finsetSum]
    · simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, MeasureTheory.integral_finsetSum]
      · congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const (d j) _
      · exact fun j _ ↦ (integrableOn_mul_of_mem_polyFunSubmodule μ hKHat_comp
          (e₀ i).property (e₀ j).property).mul_const (d j)
    · refine fun i _ ↦ Integrable.const_mul ?_ (c i)
      have hsum_int : ∀ (S : Finset (Fin n)),
          IntegrableOn (fun u ↦ ∑ j ∈ S, ((e₀ i).val u * (e₀ j).val u) * d j) KHat μ := fun S ↦ by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons j S hj ih =>
          simp_rw [Finset.sum_cons]
          exact ((integrableOn_mul_of_mem_polyFunSubmodule μ hKHat_comp
            (e₀ i).property (e₀ j).property).mul_const (d j)).add ih
      exact hsum_int Finset.univ
  let hH : G.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hG_symm
  let v : Fin n → EuclideanSpace ℝ (Fin n) := hH.eigenvectorBasis
  have hv_dot : ∀ i j : Fin n, dotProduct ⇑(v i) ⇑(v j) = if i = j then 1 else 0 := fun i j ↦ by
    have hin : dotProduct ⇑(v i) ⇑(v j) = inner ℝ (v i) (v j) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hin]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 i,
        one_pow]
    · rw [ite_eq_right hij]
      exact hH.eigenvectorBasis.orthonormal.2 hij
  have heig_pos : ∀ i : Fin n, 0 < hH.eigenvalues i := fun i ↦ by
    have hv1 := hv_dot i i
    simp only [↓reduceIte] at hv1
    have hv_ne : (⇑(v i) : Fin n → ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    let p_i : P := ∑ r : Fin n, v i r • e₀ r
    have hp_ne : p_i.val ≠ 0 := by
      intro h0
      exact hv_ne (e₀.equivFun.symm.injective
        (by simpa [p_i, Module.Basis.equivFun_symm_apply] using Subtype.ext h0))
    have hpos := setIntegral_sq_pos_of_mem_polyFunSubmodule μ hKHat_comp hKHat_int p_i.property
        hp_ne
    have hsq_eq : (∫ u in KHat, (p_i.val u) ^ 2 ∂μ) = hH.eigenvalues i := by
      have h1 := hquad ⇑(v i) ⇑(v i)
      simp only [p_i, sq] at hpos ⊢
      rw [h1, hH.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    linarith
  exact ⟨G, hH, hquad, hv_dot, heig_pos⟩

/-- **Existence of a finite $L^2(\widehat{K}, \mu)$-orthonormal polynomial basis**: on any compact
cell `KHat` with nonempty interior and any Borel measure `μ` finite on compacts with positive
measure on nonempty open sets, `Module.polyFunSubmodule E k` admits a spanning family
`bHat : Fin (Module.finrank ℝ (Module.polyFunSubmodule E k)) → E → ℝ` that is
$L^2(\widehat{K}, \mu)$-orthonormal and uniformly bounded on `KHat`. -/
theorem exists_l2OrthonormalBasis_polyFunSubmodule (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (k : ℕ) {KHat : Set E}
    (hKHat_comp : IsCompact KHat) (hKHat_int : (interior KHat).Nonempty) :
    ∃ (bHat : Fin (Module.finrank ℝ (Module.polyFunSubmodule E k)) → E → ℝ) (B : ℝ),
      0 ≤ B ∧
      (∀ i, bHat i ∈ Module.polyFunSubmodule E k) ∧
      Submodule.span ℝ (Set.range bHat) = Module.polyFunSubmodule E k ∧
      (∀ i j, ∫ u in KHat, bHat i u * bHat j u ∂μ = if i = j then 1 else 0) ∧
      (∀ i, ∀ u ∈ KHat, |bHat i u| ≤ B) := by
  classical
  let P := Module.polyFunSubmodule E k
  let n := Module.finrank ℝ P
  let e₀ := Module.finBasis ℝ P
  obtain ⟨G, hH, hquad, hv_dot, heig_pos⟩ :=
    polyGramMatrix_spectral_decomp μ k hKHat_comp hKHat_int e₀
  let v : Fin n → EuclideanSpace ℝ (Fin n) := hH.eigenvectorBasis
  let bSub : Fin n → P := fun i ↦
    (Real.sqrt (hH.eigenvalues i))⁻¹ • ∑ r : Fin n, v i r • e₀ r
  let bHat : Fin n → E → ℝ := fun i ↦ (bSub i).val
  have hb_ortho : ∀ i j : Fin n,
      ∫ u in KHat, bHat i u * bHat j u ∂μ = if i = j then 1 else 0 := fun i j ↦ by
    have hci : (bSub i).val =
        (∑ r : Fin n, ((Real.sqrt (hH.eigenvalues i))⁻¹ * v i r) • e₀ r).val := by
      simp [bSub, Finset.smul_sum, smul_smul]
    have hcj : (bSub j).val =
        (∑ r : Fin n, ((Real.sqrt (hH.eigenvalues j))⁻¹ * v j r) • e₀ r).val := by
      simp [bSub, Finset.smul_sum, smul_smul]
    dsimp only [bHat]
    rw [hci, hcj, hquad]
    have hvec1 : (fun r : Fin n ↦ (Real.sqrt (hH.eigenvalues i))⁻¹ * v i r) =
        (Real.sqrt (hH.eigenvalues i))⁻¹ • ⇑(v i) := rfl
    have hvec2 : (fun r : Fin n ↦ (Real.sqrt (hH.eigenvalues j))⁻¹ * v j r) =
        (Real.sqrt (hH.eigenvalues j))⁻¹ • ⇑(v j) := rfl
    rw [hvec1, hvec2, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      hH.mulVec_eigenvectorBasis j, dotProduct_smul, hv_dot i j]
    simp only [smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hpos := heig_pos i
      simp only [↓reduceIte, mul_one]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    · simp [hij]
  have hb_span : Submodule.span ℝ (Set.range bHat) = P := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (bSub i).property
    · intro p hp
      have hexp_e : ∀ r : Fin n, (e₀ r).val ∈ Submodule.span ℝ (Set.range bHat) := fun r ↦ by
        let δ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single r 1
        have hsum_v : ∑ i : Fin n, inner ℝ (v i) δ • v i = δ := hH.eigenvectorBasis.sum_repr' δ
        have hlin : e₀ r = ∑ i : Fin n,
            (inner ℝ (v i) δ * Real.sqrt (hH.eigenvalues i)) • bSub i := by
          have hterm : ∀ i : Fin n,
              (inner ℝ (v i) δ * Real.sqrt (hH.eigenvalues i)) • bSub i =
                inner ℝ (v i) δ • ∑ s : Fin n, v i s • e₀ s := fun i ↦ by
            dsimp only [bSub]
            rw [smul_smul, mul_assoc,
              mul_inv_cancel₀ (Real.sqrt_pos.mpr (heig_pos i)).ne', mul_one]
          simp_rw [hterm, Finset.smul_sum]
          rw [Finset.sum_comm]
          have hcoeff : ∀ s : Fin n,
              (∑ i : Fin n, inner ℝ (v i) δ • v i s • e₀ s) = (δ s) • e₀ s := fun s ↦ by
            simp_rw [smul_smul, ← Finset.sum_smul]
            congr 1
            have hs := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w s) hsum_v
            simpa [Finset.sum_apply, smul_eq_mul] using hs
          simp_rw [hcoeff]
          simp [δ, PiLp.single_apply]
        have hval : (e₀ r).val =
            ∑ i : Fin n, (inner ℝ (v i) δ * Real.sqrt (hH.eigenvalues i)) • bHat i := by
          simpa [bHat, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hlin
        rw [hval]
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hp_repr : (⟨p, hp⟩ : P) = ∑ r : Fin n, (e₀.repr ⟨p, hp⟩ r) • e₀ r :=
        (e₀.sum_repr ⟨p, hp⟩).symm
      have hp_val : p = ∑ r : Fin n, (e₀.repr ⟨p, hp⟩ r) • (e₀ r).val := by
        change P.subtype ⟨p, hp⟩ = _
        conv_lhs => rw [hp_repr]
        rw [map_sum]
        exact Finset.sum_congr rfl fun r _ ↦ map_smul P.subtype _ _
      rw [hp_val]
      exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hexp_e r)
  have hb_bdd : ∀ i : Fin n, ∃ B_i ≥ 0, ∀ u ∈ KHat, |bHat i u| ≤ B_i := fun i ↦ by
    have hcont : Continuous (bHat i) :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (bSub i).property).1.continuous
    obtain ⟨M_i, hM_i⟩ := hKHat_comp.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M_i 0, le_max_right _ _, fun u hu ↦ ?_⟩
    have hu_le : |bHat i u| ≤ M_i := by simpa [Real.norm_eq_abs] using hM_i u hu
    exact hu_le.trans (le_max_left _ _)
  choose B_vec hB_nn hB_le using hb_bdd
  let B : ℝ := ∑ i : Fin n, B_vec i
  refine ⟨bHat, B, Finset.sum_nonneg fun i _ ↦ hB_nn i, fun i ↦ (bSub i).property,
    hb_span, hb_ortho, fun i u hu ↦ (hB_le i u hu).trans ?_⟩
  exact Finset.single_le_sum (fun j _ ↦ hB_nn j) (Finset.mem_univ i)

/-- **Riesz representation linear map on `Module.polyFunSubmodule E k`**: sends every linear
functional `ℓ : Module.polyFunSubmodule E k →ₗ[ℝ] ℝ` to the unique polynomial in
`Module.polyFunSubmodule E k` representing `ℓ` via the $L^2(K, \mu)$ inner product on a compact
cell `K` with nonempty interior. -/
noncomputable def l2RieszRepLM (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (k : ℕ) {K : Set E}
    (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) :
    (Module.polyFunSubmodule E k →ₗ[ℝ] ℝ) →ₗ[ℝ] Module.polyFunSubmodule E k := by
  let hEx := exists_l2OrthonormalBasis_polyFunSubmodule μ k hK_comp hK_int
  let b := hEx.choose
  let hb_mem := hEx.choose_spec.choose_spec.2.1
  exact
    { toFun := fun ℓ ↦ ∑ i, ℓ ⟨b i, hb_mem i⟩ • ⟨b i, hb_mem i⟩
      map_add' := fun ℓ₁ ℓ₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ add_smul _ _ _
      map_smul' := fun c ℓ ↦ by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_smul _ _ _).symm }

/-- Variational reproduction identity for `l2RieszRepLM`: for every linear functional `ℓ` and every
test polynomial `v : Module.polyFunSubmodule E k`,
`∫ x in K, (l2RieszRepLM μ k hK_comp hK_int ℓ).1 x * v.1 x ∂μ = ℓ v`. -/
theorem setIntegral_l2RieszRepLM_mul (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (k : ℕ) {K : Set E}
    (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    (ℓ : Module.polyFunSubmodule E k →ₗ[ℝ] ℝ) (v : Module.polyFunSubmodule E k) :
    ∫ x in K, (l2RieszRepLM μ k hK_comp hK_int ℓ).val x * v.val x ∂μ = ℓ v := by
  classical
  let hEx := exists_l2OrthonormalBasis_polyFunSubmodule μ k hK_comp hK_int
  let b := hEx.choose
  have hb_mem : ∀ i, b i ∈ Module.polyFunSubmodule E k := hEx.choose_spec.choose_spec.2.1
  have hb_span : Submodule.span ℝ (Set.range b) = Module.polyFunSubmodule E k :=
    hEx.choose_spec.choose_spec.2.2.1
  have hb_ortho : ∀ i j, ∫ u in K, b i u * b j u ∂μ = if i = j then 1 else 0 :=
    hEx.choose_spec.choose_spec.2.2.2.1
  let π : Module.polyFunSubmodule E k := l2RieszRepLM μ k hK_comp hK_int ℓ
  have hπ_eq : π = ∑ i, ℓ ⟨b i, hb_mem i⟩ • ⟨b i, hb_mem i⟩ := rfl
  let lhsLM : Module.polyFunSubmodule E k →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∫ x in K, π.val x * w.val x ∂μ
      map_add' := fun w₁ w₂ ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        exact integral_add (integrableOn_mul_of_mem_polyFunSubmodule μ hK_comp π.property
            w₁.property)
          (integrableOn_mul_of_mem_polyFunSubmodule μ hK_comp π.property w₂.property)
      map_smul' := fun c w ↦ by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun x ↦ π.val x * (c * w.val x)) = fun x ↦ c * (π.val x * w.val x) := by
          ext x; ring
        rw [hmul, integral_const_mul] }
  have hbasis : ∀ j, lhsLM ⟨b j, hb_mem j⟩ = ℓ ⟨b j, hb_mem j⟩ := fun j ↦ by
    dsimp only [lhsLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hπ_eq]
    have hfun : (fun x ↦ (∑ i, ℓ ⟨b i, hb_mem i⟩ • (⟨b i, hb_mem i⟩ :
        Module.polyFunSubmodule E k)).val x * b j x) =
        fun x ↦ ∑ i, ℓ ⟨b i, hb_mem i⟩ * (b i x * b j x) := by
      ext x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfun, MeasureTheory.integral_finsetSum]
    · simp_rw [integral_const_mul, hb_ortho]
      simp
    · exact fun i _ ↦ (integrableOn_mul_of_mem_polyFunSubmodule μ hK_comp
        (hb_mem i) (hb_mem j)).const_mul _
  have hv_span : v.val ∈ Submodule.span ℝ (Set.range b) := hb_span.symm ▸ v.property
  refine Submodule.span_induction (p := fun g hg ↦
    lhsLM ⟨g, hb_span ▸ hg⟩ = ℓ ⟨g, hb_span ▸ hg⟩) ?_ ?_ ?_ ?_ hv_span
  · rintro _ ⟨j, rfl⟩
    exact hbasis j
  · exact (map_zero lhsLM).trans (map_zero ℓ).symm
  · intro g₁ g₂ hg₁ hg₂ ih₁ ih₂
    change lhsLM (⟨g₁, hb_span ▸ hg₁⟩ + ⟨g₂, hb_span ▸ hg₂⟩) =
      ℓ (⟨g₁, hb_span ▸ hg₁⟩ + ⟨g₂, hb_span ▸ hg₂⟩)
    rw [map_add, map_add, ih₁, ih₂]
  · intro c g hg ih
    change lhsLM (c • ⟨g, hb_span ▸ hg⟩) = ℓ (c • ⟨g, hb_span ▸ hg⟩)
    rw [map_smul, map_smul, ih]

/-- Uniqueness of the polynomial Riesz representative in `Module.polyFunSubmodule E k` on a compact
cell `K` with nonempty interior. -/
theorem l2RieszRepLM_unique (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (k : ℕ) {K : Set E}
    (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    {ℓ : Module.polyFunSubmodule E k →ₗ[ℝ] ℝ} {π : Module.polyFunSubmodule E k}
    (hπ : ∀ v : Module.polyFunSubmodule E k, ∫ x in K, π.val x * v.val x ∂μ = ℓ v) :
    π = l2RieszRepLM μ k hK_comp hK_int ℓ := by
  let π₀ := l2RieszRepLM μ k hK_comp hK_int ℓ
  by_contra hne
  have hd_ne : (π - π₀).val ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (Subtype.ext h0))
  have hpos := setIntegral_sq_pos_of_mem_polyFunSubmodule μ hK_comp hK_int (π - π₀).property hd_ne
  have hzero : ∫ x in K, ((π - π₀).val x) ^ 2 ∂μ = 0 := by
    have hfun : (fun x ↦ ((π - π₀).val x) ^ 2) =
        fun x ↦ π.val x * (π - π₀).val x - π₀.val x * (π - π₀).val x := by
      ext x; simp [sq, sub_mul]
    rw [hfun, integral_sub
      (integrableOn_mul_of_mem_polyFunSubmodule μ hK_comp π.property (π - π₀).property)
      (integrableOn_mul_of_mem_polyFunSubmodule μ hK_comp π₀.property (π - π₀).property),
      hπ (π - π₀), setIntegral_l2RieszRepLM_mul μ k hK_comp hK_int ℓ (π - π₀), sub_self]
  linarith

/-- Existence and uniqueness of the $L^2(K, \mu)$ Riesz representative in
`Module.polyFunSubmodule E k`. -/
theorem existsUnique_l2RieszRep_polyFunSubmodule (μ : Measure E)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (k : ℕ) {K : Set E}
    (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    (ℓ : Module.polyFunSubmodule E k →ₗ[ℝ] ℝ) :
    ∃! π : Module.polyFunSubmodule E k,
      ∀ v : Module.polyFunSubmodule E k, ∫ x in K, π.val x * v.val x ∂μ = ℓ v :=
  ⟨l2RieszRepLM μ k hK_comp hK_int ℓ,
    setIntegral_l2RieszRepLM_mul μ k hK_comp hK_int ℓ,
    fun _ hπ ↦ l2RieszRepLM_unique μ k hK_comp hK_int hπ⟩

/-- **Basis-free affine-invariant $L^\infty$-stability of variational $L^2$-projections onto
`Module.polyFunSubmodule E k`**: for any measurable compact reference cell `KHat` with nonempty
interior under an additive Haar measure `μ` and any polynomial degree `k : ℕ`, there exists a
constant `C_proj ≥ 0` (depending only on `E`, `μ`, `k`, and `KHat`, and completely independent of
`A`) such that for every invertible affine map `A : E ≃ᵃ[ℝ] E`, every function `ρ : E → ℝ` bounded
by `M_ρ ≥ 0` on `A '' KHat`, and every polynomial `π ∈ Module.polyFunSubmodule E k` satisfying
`∀ v ∈ Module.polyFunSubmodule E k, ∫ y in A '' KHat, π y * v y ∂μ =
  ∫ y in A '' KHat, ρ y * v y ∂μ`,
one has `|π x| ≤ C_proj * M_ρ` for all `x ∈ A '' KHat`. -/
theorem exists_abs_l2Proj_polyFunSubmodule_affine_le (μ : Measure E) [μ.IsAddHaarMeasure]
    (k : ℕ) {KHat : Set E} (hKHat_meas : MeasurableSet KHat) (hKHat_comp : IsCompact KHat)
    (hKHat_int : (interior KHat).Nonempty) :
    ∃ C_proj ≥ 0, ∀ (A : E ≃ᵃ[ℝ] E) {ρ : E → ℝ} {M_ρ : ℝ}, 0 ≤ M_ρ →
      (∀ y ∈ A '' KHat, |ρ y| ≤ M_ρ) →
      ∀ {π : E → ℝ}, π ∈ Module.polyFunSubmodule E k →
        (∀ v ∈ Module.polyFunSubmodule E k,
          ∫ y in A '' KHat, π y * v y ∂μ = ∫ y in A '' KHat, ρ y * v y ∂μ) →
        ∀ x ∈ A '' KHat, |π x| ≤ C_proj * M_ρ := by
  classical
  have hKHat_fin : μ KHat ≠ ⊤ := hKHat_comp.measure_lt_top.ne
  have hKHat_pos_enn : 0 < μ KHat :=
    lt_of_lt_of_le (isOpen_interior.measure_pos μ hKHat_int) (measure_mono interior_subset)
  have hKHat_pos : 0 < μ.real KHat := ENNReal.toReal_pos hKHat_pos_enn.ne' hKHat_fin
  obtain ⟨bHat, B, hB_nn, hbHat_mem, hbHat_span, hbHat_ortho, hbHat_bdd⟩ :=
    exists_l2OrthonormalBasis_polyFunSubmodule μ k hKHat_comp hKHat_int
  let n := Module.finrank ℝ (Module.polyFunSubmodule E k)
  have hbHat_sq : ∀ i : Fin n, IntegrableOn (fun u ↦ (bHat i u) ^ 2) KHat μ := fun i ↦ by
    simpa [sq] using integrableOn_mul_of_mem_polyFunSubmodule μ hKHat_comp
      (hbHat_mem i) (hbHat_mem i)
  have hbHat_int : ∀ i : Fin n, IntegrableOn (bHat i) KHat μ := fun i ↦
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (hbHat_mem i)).1.continuous.continuousOn.integrableOn_compact hKHat_comp
  have hbHat_norm : ∀ i : Fin n, ∫ u in KHat, (bHat i u) ^ 2 ∂μ = 1 := fun i ↦ by
    simpa [sq] using hbHat_ortho i i
  let C_proj : ℝ := (Fintype.card (Fin n) : ℝ) * (B * Real.sqrt (μ.real KHat))
  have hC_nn : 0 ≤ C_proj := by positivity
  refine ⟨C_proj, hC_nn, fun A {ρ M_ρ} hM_ρ hρ_bdd {π} hπ_mem hπ_var x hx ↦ ?_⟩
  let bA := affineScaledBasis A bHat
  have hK_comp : IsCompact (A '' KHat) :=
    hKHat_comp.image A.continuous_of_finiteDimensional
  have hbA_mem : ∀ i : Fin n, bA i ∈ Module.polyFunSubmodule E k := fun i ↦ by
    have hcomp := comp_affineEquiv_mem_polyFunSubmodule A.symm (hbHat_mem i)
    exact Submodule.smul_mem _ (Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|)⁻¹ hcomp
  have hbA_ortho : ∀ i j : Fin n,
      ∫ y in A '' KHat, bA i y * bA j y ∂μ = if i = j then 1 else 0 := fun i j ↦ by
    rw [setIntegral_affineScaledBasis_mul μ A hKHat_meas bHat i j, hbHat_ortho i j]
  have hπ_decomp : π = orthonormalProjFun bA μ (A '' KHat) ρ := by
    have hdet_pos : 0 < |LinearMap.det (A.linear : E →ₗ[ℝ] E)| :=
      abs_pos.mpr (LinearEquiv.isUnit_det' A.linear).ne_zero
    let cA : ℝ := Real.sqrt |LinearMap.det (A.linear : E →ₗ[ℝ] E)|
    have hcA_ne : cA ≠ 0 := (Real.sqrt_pos.mpr hdet_pos).ne'
    have hpull_mem : cA • (π ∘ A) ∈ Submodule.span ℝ (Set.range bHat) := by
      rw [hbHat_span]
      exact Submodule.smul_mem _ cA (comp_affineEquiv_mem_polyFunSubmodule A hπ_mem)
    have hπ_span : π ∈ Submodule.span ℝ (Set.range bA) := by
      suffices htrans : ∀ g ∈ Submodule.span ℝ (Set.range bHat),
          (fun y ↦ cA⁻¹ * g (A.symm y)) ∈ Submodule.span ℝ (Set.range bA) by
        have h := htrans _ hpull_mem
        have heq : (fun y ↦ cA⁻¹ * (cA • (π ∘ A)) (A.symm y)) = π := by
          ext y
          simp [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcA_ne]
        rwa [heq] at h
      intro g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      · simp only [Pi.zero_apply, mul_zero]
        exact Submodule.zero_mem _
      · intro g₁ g₂ _ _ ih₁ ih₂
        have hadd : (fun y ↦ cA⁻¹ * (g₁ + g₂) (A.symm y)) =
            (fun y ↦ cA⁻¹ * g₁ (A.symm y)) + (fun y ↦ cA⁻¹ * g₂ (A.symm y)) := by
          ext y; simp [mul_add]
        rw [hadd]; exact Submodule.add_mem _ ih₁ ih₂
      · intro r g₁ _ ih
        have hsmul : (fun y ↦ cA⁻¹ * (r • g₁) (A.symm y)) =
            r • (fun y ↦ cA⁻¹ * g₁ (A.symm y)) := by
          ext y; simp [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsmul]; exact Submodule.smul_mem _ r ih
    have hself_proj : orthonormalProjFun bA μ (A '' KHat) π = π := by
      refine Submodule.span_induction (p := fun g hg ↦
        orthonormalProjFun bA μ (A '' KHat) g = g) ?_ ?_ ?_ ?_ hπ_span
      · rintro _ ⟨j, rfl⟩
        exact orthonormalProjFun_basis bA μ (A '' KHat)
          (fun i ↦ by simpa using hbA_ortho i i)
          (fun i l hil ↦ by simp [hbA_ortho i l, hil]) j
      · exact orthonormalProjFun_zero bA μ (A '' KHat)
      · intro g₁ g₂ hg₁ hg₂ ih₁ ih₂
        have hg₁_mem : g₁ ∈ Module.polyFunSubmodule E k :=
          (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hbA_mem i)) hg₁
        have hg₂_mem : g₂ ∈ Module.polyFunSubmodule E k :=
          (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hbA_mem i)) hg₂
        rw [orthonormalProjFun_add bA μ (A '' KHat)
          (fun i ↦ integrableOn_mul_of_mem_polyFunSubmodule μ hK_comp hg₁_mem (hbA_mem i))
          (fun i ↦ integrableOn_mul_of_mem_polyFunSubmodule μ hK_comp hg₂_mem (hbA_mem i)),
          ih₁, ih₂]
      · intro r g₁ _ ih
        rw [orthonormalProjFun_smul, ih]
    ext z
    rw [← hself_proj, orthonormalProjFun_apply, orthonormalProjFun_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hπ_var (bA i) (hbA_mem i)]
  rw [hπ_decomp]
  exact abs_orthonormalProjFun_affineScaledBasis_le μ A hKHat_meas hKHat_fin hKHat_pos
    hbHat_sq hbHat_int hbHat_norm hbHat_bdd hM_ρ hρ_bdd hx

end VariationalProjection

/-! ### 2. Broken Polynomial Discontinuous Galerkin Submodule and Cellwise Assembly -/

section BrokenPolynomialDefs

variable {E K : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- **Broken degree-`≤ k` polynomial discontinuous Galerkin subspace**: functions `v : E → ℝ` whose
restriction to each cell `cell κ` agrees `μ.restrict (cell κ)`-almost everywhere with a polynomial
in `Module.polyFunSubmodule E k`. Defining cellwise polynomial structure almost everywhere permits
closed polytopal cells `cell κ` overlapping on measure-zero boundary facets without forcing $C^0$
inter-element continuity. -/
noncomputable def brokenPolySubmodule (μ : Measure E) (k : ℕ) (cell : K → Set E) :
    Submodule ℝ (E → ℝ) where
  carrier := {v | ∀ κ : K, ∃ q ∈ Module.polyFunSubmodule E k, v =ᵐ[μ.restrict (cell κ)] q}
  zero_mem' _ := ⟨0, Submodule.zero_mem _, Filter.EventuallyEq.rfl⟩
  add_mem' {v₁ v₂} hv₁ hv₂ κ := by
    obtain ⟨q₁, hq₁, heq₁⟩ := hv₁ κ
    obtain ⟨q₂, hq₂, heq₂⟩ := hv₂ κ
    exact ⟨q₁ + q₂, Submodule.add_mem _ hq₁ hq₂,
      heq₁.mp (heq₂.mono fun x hx₂ hx₁ ↦ by simp [hx₁, hx₂])⟩
  smul_mem' c {v} hv κ := by
    obtain ⟨q, hq, heq⟩ := hv κ
    exact ⟨c • q, Submodule.smul_mem _ c hq,
      heq.mono fun x hx ↦ by simp [hx]⟩

theorem brokenPolySubmodule_def (μ : Measure E) (k : ℕ) (cell : K → Set E) :
    (brokenPolySubmodule μ k cell : Set (E → ℝ)) =
      {v | ∀ κ : K, ∃ q ∈ Module.polyFunSubmodule E k, v =ᵐ[μ.restrict (cell κ)] q} := rfl

@[simp, grind =]
theorem mem_brokenPolySubmodule_iff {μ : Measure E} {k : ℕ} {cell : K → Set E} {v : E → ℝ} :
    v ∈ brokenPolySubmodule μ k cell ↔
      ∀ κ : K, ∃ q ∈ Module.polyFunSubmodule E k, v =ᵐ[μ.restrict (cell κ)] q := Iff.rfl

/-- Every global constant function belongs to `brokenPolySubmodule μ k cell`. -/
theorem const_mem_brokenPolySubmodule (μ : Measure E) (k : ℕ) (cell : K → Set E) (c : ℝ) :
    (fun _ : E ↦ c) ∈ brokenPolySubmodule μ k cell := fun _ ↦
  ⟨fun _ ↦ c, const_mem_polyFunSubmodule k c, Filter.EventuallyEq.rfl⟩

omit [MeasurableSpace E] in
/-- Underlying function of the cellwise assembly of a family `P : K → Module.polyFunSubmodule E k`
over `cell : K → Set E`. -/
noncomputable def assembleBrokenPolyFun {k : ℕ} (cell : K → Set E)
    (P : K → Module.polyFunSubmodule E k) (x : E) : ℝ :=
  @dite _ (∃ κ : K, x ∈ cell κ) (Classical.propDecidable _)
    (fun h ↦ (P (Classical.choose h)).val x) (fun _ ↦ 0)

omit [MeasurableSpace E] in
theorem assembleBrokenPolyFun_def {k : ℕ} (cell : K → Set E)
    (P : K → Module.polyFunSubmodule E k) (x : E) :
    assembleBrokenPolyFun cell P x =
      @dite _ (∃ κ : K, x ∈ cell κ) (Classical.propDecidable _)
        (fun h ↦ (P (Classical.choose h)).val x) (fun _ ↦ 0) := rfl

/-- On any countable `AEDisjoint μ` family of measurable cells, `assembleBrokenPolyFun cell P`
agrees `μ.restrict (cell κ₀)`-almost everywhere with `(P κ₀).1`. -/
theorem ae_eq_assembleBrokenPolyFun [Countable K] {μ : Measure E} {k : ℕ}
    {cell : K → Set E} (hmeas : ∀ κ : K, MeasurableSet (cell κ))
    (hdisj : Pairwise (Function.onFun (AEDisjoint μ) cell))
    (P : K → Module.polyFunSubmodule E k) (κ₀ : K) :
    assembleBrokenPolyFun cell P =ᵐ[μ.restrict (cell κ₀)] (P κ₀).val := by
  classical
  let S : Set K := {κ : K | κ ≠ κ₀}
  have hS_cnt : S.Countable := Set.to_countable S
  let N : Set E := ⋃ κ ∈ S, cell κ₀ ∩ cell κ
  have hN_null : μ N = 0 :=
    (measure_biUnion_null_iff hS_cnt).mpr fun κ hκ ↦ hdisj (Ne.symm hκ)
  have hN_ae : ∀ᵐ x ∂μ.restrict (cell κ₀), x ∉ N :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hN_null)
  filter_upwards [ae_restrict_mem (hmeas κ₀), hN_ae] with x hx₀ hxN
  rw [assembleBrokenPolyFun_def]
  split_ifs with h
  · have hchoose_mem : x ∈ cell (Classical.choose h) := Classical.choose_spec h
    by_cases heq : Classical.choose h = κ₀
    · rw [heq]
    · exact False.elim (hxN (Set.mem_iUnion₂.mpr ⟨_, heq, hx₀, hchoose_mem⟩))
  · exact absurd ⟨κ₀, hx₀⟩ h

/-- **Cellwise broken-polynomial assembly linear map**: on any countable `AEDisjoint μ` family of
measurable cells, glues an arbitrary cell-indexed tuple of polynomials
`P : K → Module.polyFunSubmodule E k` into an element of `brokenPolySubmodule μ k cell`. -/
noncomputable def assembleBrokenPoly [Countable K] (μ : Measure E) (k : ℕ)
    (cell : K → Set E) (hmeas : ∀ κ : K, MeasurableSet (cell κ))
    (hdisj : Pairwise (Function.onFun (AEDisjoint μ) cell)) :
    (K → Module.polyFunSubmodule E k) →ₗ[ℝ] brokenPolySubmodule μ k cell where
  toFun P := ⟨assembleBrokenPolyFun cell P, fun κ ↦
    ⟨(P κ).val, (P κ).property, ae_eq_assembleBrokenPolyFun hmeas hdisj P κ⟩⟩
  map_add' P₁ P₂ := Subtype.ext <| funext fun x ↦ by
    classical
    change assembleBrokenPolyFun cell (P₁ + P₂) x =
      assembleBrokenPolyFun cell P₁ x + assembleBrokenPolyFun cell P₂ x
    rw [assembleBrokenPolyFun_def, assembleBrokenPolyFun_def, assembleBrokenPolyFun_def]
    split_ifs <;> simp
  map_smul' c P := Subtype.ext <| funext fun x ↦ by
    classical
    change assembleBrokenPolyFun cell (c • P) x = c * assembleBrokenPolyFun cell P x
    rw [assembleBrokenPolyFun_def, assembleBrokenPolyFun_def]
    split_ifs <;> simp

/-- Coercion of `assembleBrokenPoly` to `E → ℝ` unfolds to `assembleBrokenPolyFun`. -/
@[simp, grind =]
theorem coe_assembleBrokenPoly [Countable K] (μ : Measure E) (k : ℕ)
    (cell : K → Set E) (hmeas : ∀ κ : K, MeasurableSet (cell κ))
    (hdisj : Pairwise (Function.onFun (AEDisjoint μ) cell))
    (P : K → Module.polyFunSubmodule E k) :
    (assembleBrokenPoly μ k cell hmeas hdisj P : E → ℝ) = assembleBrokenPolyFun cell P := rfl

/-- Pointwise evaluation of `assembleBrokenPoly`. -/
@[grind =]
theorem assembleBrokenPoly_apply [Countable K] (μ : Measure E) (k : ℕ)
    (cell : K → Set E) (hmeas : ∀ κ : K, MeasurableSet (cell κ))
    (hdisj : Pairwise (Function.onFun (AEDisjoint μ) cell))
    (P : K → Module.polyFunSubmodule E k) (x : E) :
    (assembleBrokenPoly μ k cell hmeas hdisj P : E → ℝ) x = assembleBrokenPolyFun cell P x := rfl

/-- Global uniform bound on `assembleBrokenPoly` from cellwise polynomial bounds. -/
theorem abs_assembleBrokenPoly_le [Countable K] (μ : Measure E) (k : ℕ)
    (cell : K → Set E) (hmeas : ∀ κ : K, MeasurableSet (cell κ))
    (hdisj : Pairwise (Function.onFun (AEDisjoint μ) cell))
    (P : K → Module.polyFunSubmodule E k) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ κ : K, ∀ x ∈ cell κ, |(P κ).val x| ≤ M) (x : E) :
    |(assembleBrokenPoly μ k cell hmeas hdisj P).val x| ≤ M := by
  classical
  change |assembleBrokenPolyFun cell P x| ≤ M
  rw [assembleBrokenPolyFun_def]
  split_ifs with h
  · exact hP (Classical.choose h) x (Classical.choose_spec h)
  · simpa using hM

end BrokenPolynomialDefs

section BrokenPolynomialSubmodule

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma polyFunSubmodule_eq_of_ae_eq (μ : Measure E) [μ.IsOpenPosMeasure] {k : ℕ}
    {C : Set E} (hint : (interior C).Nonempty) {q₁ q₂ : E → ℝ}
    (hq₁ : q₁ ∈ Module.polyFunSubmodule E k) (hq₂ : q₂ ∈ Module.polyFunSubmodule E k)
    (hae : q₁ =ᵐ[μ.restrict C] q₂) : q₁ = q₂ := by
  have hcont₁ : Continuous q₁ :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq₁).1.continuous
  have hcont₂ : Continuous q₂ :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq₂).1.continuous
  have heq_int : ∀ x ∈ interior C, (q₁ - q₂) x = 0 := by
    intro x₀ hx₀
    by_contra hne
    have hq_ne : q₁ x₀ ≠ q₂ x₀ := sub_ne_zero.mp hne
    let N : Set E := {x : E | q₁ x ≠ q₂ x}
    have hN_open : IsOpen N := isOpen_ne_fun hcont₁ hcont₂
    let V : Set E := interior C ∩ N
    have hV_open : IsOpen V := isOpen_interior.inter hN_open
    have hx₀_V : x₀ ∈ V := ⟨hx₀, hq_ne⟩
    have hV_sub : V ⊆ N ∩ C := fun x hx ↦ ⟨hx.2, interior_subset hx.1⟩
    have hN_zero : μ (N ∩ C) = 0 := by
      have h1 : μ.restrict C N = 0 := ae_iff.mp hae
      rwa [Measure.restrict_apply hN_open.measurableSet] at h1
    exact hV_open.measure_ne_zero μ ⟨x₀, hx₀_V⟩ (measure_mono_null hV_sub hN_zero)
  have hInt : (interior (interior C)).Nonempty := by rwa [interior_interior]
  exact sub_eq_zero.mp
    (polyFunSubmodule_eq_zero_of_eqOn_zero hInt (Submodule.sub_mem _ hq₁ hq₂) heq_int)

/-- **Unique cellwise polynomial representative linear map**: on any cell `cell κ` with nonempty
interior under `[μ.IsOpenPosMeasure]`, extracts the unique polynomial in
`Module.polyFunSubmodule E k` agreeing `μ.restrict (cell κ)`-almost everywhere with
`v : brokenPolySubmodule μ k cell`. -/
noncomputable def cellPolyRep (μ : Measure E) [μ.IsOpenPosMeasure] (k : ℕ)
    (cell : K → Set E) (κ : K) (hint : (interior (cell κ)).Nonempty) :
    brokenPolySubmodule μ k cell →ₗ[ℝ] Module.polyFunSubmodule E k where
  toFun v := ⟨(v.property κ).choose, (v.property κ).choose_spec.1⟩
  map_add' v₁ v₂ := Subtype.ext <| by
    have h₁ : v₁.val =ᵐ[μ.restrict (cell κ)] (v₁.property κ).choose := (v₁.property κ).choose_spec.2
    have h₂ : v₂.val =ᵐ[μ.restrict (cell κ)] (v₂.property κ).choose := (v₂.property κ).choose_spec.2
    have h₁₂ : (v₁ + v₂).val =ᵐ[μ.restrict (cell κ)] ((v₁ + v₂).property κ).choose :=
      ((v₁ + v₂).property κ).choose_spec.2
    refine polyFunSubmodule_eq_of_ae_eq μ hint ((v₁ + v₂).property κ).choose_spec.1
      (Submodule.add_mem _ (v₁.property κ).choose_spec.1 (v₂.property κ).choose_spec.1) ?_
    exact h₁₂.symm.trans (h₁.mp (h₂.mono fun x hx₂ hx₁ ↦ by simp [hx₁, hx₂]))
  map_smul' c v := Subtype.ext <| by
    have hv : v.val =ᵐ[μ.restrict (cell κ)] (v.property κ).choose := (v.property κ).choose_spec.2
    have hcv : (c • v).val =ᵐ[μ.restrict (cell κ)] ((c • v).property κ).choose :=
      ((c • v).property κ).choose_spec.2
    refine polyFunSubmodule_eq_of_ae_eq μ hint ((c • v).property κ).choose_spec.1
      (Submodule.smul_mem _ c (v.property κ).choose_spec.1) ?_
    exact hcv.symm.trans (hv.mono fun x hx ↦ by simp [hx])

/-- `v.1` agrees `μ.restrict (cell κ)`-almost everywhere with its polynomial representative
`cellPolyRep μ k cell κ hint v`. -/
theorem ae_eq_cellPolyRep (μ : Measure E) [μ.IsOpenPosMeasure] (k : ℕ)
    (cell : K → Set E) (κ : K) (hint : (interior (cell κ)).Nonempty)
    (v : brokenPolySubmodule μ k cell) :
    v.val =ᵐ[μ.restrict (cell κ)] (cellPolyRep μ k cell κ hint v).val :=
  (v.property κ).choose_spec.2

/-- Uniqueness characterization of `cellPolyRep`. -/
theorem cellPolyRep_unique {μ : Measure E} [μ.IsOpenPosMeasure] {k : ℕ}
    {cell : K → Set E} {κ : K} (hint : (interior (cell κ)).Nonempty)
    {v : brokenPolySubmodule μ k cell} {q : Module.polyFunSubmodule E k}
    (hq : v.val =ᵐ[μ.restrict (cell κ)] q.val) :
    cellPolyRep μ k cell κ hint v = q :=
  Subtype.ext <| polyFunSubmodule_eq_of_ae_eq μ hint
      (cellPolyRep μ k cell κ hint v).property q.property
    ((ae_eq_cellPolyRep μ k cell κ hint v).symm.trans hq)

@[simp]
theorem cellPolyRep_const (μ : Measure E) [μ.IsOpenPosMeasure] (k : ℕ)
    (cell : K → Set E) (κ : K) (hint : (interior (cell κ)).Nonempty) (c : ℝ) :
    cellPolyRep μ k cell κ hint ⟨fun _ ↦ c, const_mem_brokenPolySubmodule μ k cell c⟩ =
      ⟨fun _ ↦ c, const_mem_polyFunSubmodule k c⟩ :=
  cellPolyRep_unique hint Filter.EventuallyEq.rfl

@[simp]
theorem cellPolyRep_assembleBrokenPoly [Countable K] (μ : Measure E) [μ.IsOpenPosMeasure]
    (k : ℕ) (cell : K → Set E) (hmeas : ∀ κ : K, MeasurableSet (cell κ))
    (hdisj : Pairwise (Function.onFun (AEDisjoint μ) cell))
    (P : K → Module.polyFunSubmodule E k) (κ : K) (hint : (interior (cell κ)).Nonempty) :
    cellPolyRep μ k cell κ hint (assembleBrokenPoly μ k cell hmeas hdisj P) = P κ :=
  cellPolyRep_unique hint (ae_eq_assembleBrokenPolyFun hmeas hdisj P κ)

/-- Set integrals on `cell κ` depending pointwise on `v.1 x` coincide with those evaluated on the
smooth polynomial representative `cellPolyRep μ k cell κ hint v`. -/
theorem setIntegral_eq_cellPolyRep (μ : Measure E) [μ.IsOpenPosMeasure] (k : ℕ)
    (cell : K → Set E) (κ : K) (hint : (interior (cell κ)).Nonempty)
    (v : brokenPolySubmodule μ k cell) (F : E → ℝ → ℝ) :
    ∫ x in cell κ, F x (v.val x) ∂μ =
      ∫ x in cell κ, F x ((cellPolyRep μ k cell κ hint v).val x) ∂μ :=
  integral_congr_ae ((ae_eq_cellPolyRep μ k cell κ hint v).mono fun x hx ↦ congrArg (F x) hx)

/-- On any regular closed cell (`closure (interior (cell κ)) = cell κ`), an almost-everywhere bound
`|v.1 x| ≤ M` on `cell κ` transfers to the pointwise bound `|(cellPolyRep ... v).1 x| ≤ M` at every
point `x ∈ cell κ` (including boundary facets and vertices). -/
theorem abs_cellPolyRep_le_of_ae_le {μ : Measure E} [μ.IsOpenPosMeasure] {k : ℕ}
    {cell : K → Set E} {κ : K} (hint : (interior (cell κ)).Nonempty)
    (hreg : closure (interior (cell κ)) = cell κ)
    {v : brokenPolySubmodule μ k cell} {M : ℝ}
    (hv : ∀ᵐ x ∂μ.restrict (cell κ), |v.val x| ≤ M) :
    ∀ x ∈ cell κ, |(cellPolyRep μ k cell κ hint v).val x| ≤ M := by
  let q := (cellPolyRep μ k cell κ hint v).val
  have hq_cont : Continuous q :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (cellPolyRep μ k cell κ hint v).property).1.continuous
  have hq_ae : ∀ᵐ x ∂μ.restrict (cell κ), |q x| ≤ M :=
    (ae_eq_cellPolyRep μ k cell κ hint v).symm.mp
      (hv.mono fun x hx heq ↦ by dsimp only [q]; rwa [heq])
  have hint_sub : interior (cell κ) ⊆ {x : E | |q x| ≤ M} := by
    intro x₀ hx₀
    change |q x₀| ≤ M
    by_contra hgt
    push Not at hgt
    let N : Set E := {x : E | M < |q x|}
    have hN_open : IsOpen N := isOpen_lt continuous_const (continuous_abs.comp hq_cont)
    let W : Set E := interior (cell κ) ∩ N
    have hW_open : IsOpen W := isOpen_interior.inter hN_open
    have hW_sub : W ⊆ N ∩ cell κ := fun x hx ↦ ⟨hx.2, interior_subset hx.1⟩
    have hN_zero : μ (N ∩ cell κ) = 0 := by
      have h1 : μ.restrict (cell κ) {x : E | ¬ |q x| ≤ M} = 0 := ae_iff.mp hq_ae
      have hset : {x : E | ¬ |q x| ≤ M} = N := by ext x; simp [N]
      rw [hset, Measure.restrict_apply hN_open.measurableSet] at h1
      exact h1
    exact hW_open.measure_ne_zero μ ⟨x₀, hx₀, hgt⟩ (measure_mono_null hW_sub hN_zero)
  have hclosed : IsClosed {x : E | |q x| ≤ M} :=
    isClosed_le (continuous_abs.comp hq_cont) continuous_const
  have hcl_sub : cell κ ⊆ {x : E | |q x| ≤ M} :=
    hreg ▸ closure_minimal hint_sub hclosed
  exact fun x hx ↦ hcl_sub hx

/-- Pointwise bound `|v.1 x| ≤ M` on `cell κ` transfers everywhere on a regular closed cell `cell κ`
to `cellPolyRep`. -/
theorem abs_cellPolyRep_le_of_forall_le {μ : Measure E} [μ.IsOpenPosMeasure] {k : ℕ}
    {cell : K → Set E} {κ : K} (hint : (interior (cell κ)).Nonempty)
    (hreg : closure (interior (cell κ)) = cell κ) (hmeas : MeasurableSet (cell κ))
    {v : brokenPolySubmodule μ k cell} {M : ℝ} (hv : ∀ x ∈ cell κ, |v.val x| ≤ M) :
    ∀ x ∈ cell κ, |(cellPolyRep μ k cell κ hint v).val x| ≤ M :=
  abs_cellPolyRep_le_of_ae_le hint hreg ((ae_restrict_mem hmeas).mono hv)

/-- Every element of `brokenPolySubmodule μ k cell` is globally `AEStronglyMeasurable` with respect
to `μ` whenever `K` is countable and `cell` covers `E` `μ`-almost everywhere. -/
theorem aestronglyMeasurable_of_mem_brokenPolySubmodule [Countable K] {μ : Measure E} {k : ℕ}
    {cell : K → Set E} (hcover : ∀ᵐ x ∂μ, ∃ κ : K, x ∈ cell κ)
    {v : E → ℝ} (hv : v ∈ brokenPolySubmodule μ k cell) :
    AEStronglyMeasurable v μ := by
  have hU_ae : (⋃ κ : K, cell κ) ∈ ae μ := by
    filter_upwards [hcover] with x hx
    exact Set.mem_iUnion.mpr hx
  have hrest : μ.restrict (⋃ κ : K, cell κ) = μ := Measure.restrict_eq_self_of_ae_mem hU_ae
  rw [← hrest, aestronglyMeasurable_iUnion_iff]
  intro κ
  obtain ⟨q, hq, hae⟩ := hv κ
  exact (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
    hq).1.continuous.aestronglyMeasurable.congr hae.symm

end BrokenPolynomialSubmodule

/-! ### 3. Non-Vacuity and Interface-Jump Witnesses (under standard Lean axioms) -/

section Witnesses

private lemma id_mem_polyFunSubmodule_real_one :
    (fun x : ℝ ↦ x) ∈ Module.polyFunSubmodule ℝ 1 := by
  let e : ℝ ≃ᵃ[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toLinearEquiv.toAffineEquiv
  refine (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mpr
    ⟨MvPolynomial.X 0, ?_, fun x ↦ by simp [e]⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin 1)).le

/-- **Discontinuous broken-$\mathcal{P}^1$ interface-jump witness**: on the adjacent closed cells
`cell 0 = [0, 1]` and `cell 1 = [1, 2]` sharing the interface vertex `x = 1` (which are
`AEDisjoint volume`), `assembleBrokenPoly` constructs a genuine broken linear element `v` in
`brokenPolySubmodule volume 1 cell` whose left polynomial representative is `x` and right polynomial
representative is `3 - x`, exhibiting a nonzero jump `(cellPolyRep ... 1 v).1 1 -
(cellPolyRep ... 0 v).1 1 = 1 ≠ 0` across `x = 1`. -/
theorem exists_brokenPolySubmodule_jump_witness_1d :
    let cell : Fin 2 → Set ℝ := ![Set.Icc 0 1, Set.Icc 1 2]
    ∃ (v : brokenPolySubmodule volume 1 cell)
      (hint₀ : (interior (cell 0)).Nonempty) (hint₁ : (interior (cell 1)).Nonempty),
      (cellPolyRep volume 1 cell 0 hint₀ v).val 1 = 1 ∧
      (cellPolyRep volume 1 cell 1 hint₁ v).val 1 = 2 ∧
      (cellPolyRep volume 1 cell 1 hint₁ v).val 1 ≠
        (cellPolyRep volume 1 cell 0 hint₀ v).val 1 := by
  intro cell
  have hmeas : ∀ κ : Fin 2, MeasurableSet (cell κ) := fun κ ↦ by
    fin_cases κ <;> exact measurableSet_Icc
  have hinter : cell 0 ∩ cell 1 = {1} := by
    ext x
    simp only [cell, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨_, h1⟩, ⟨h2, _⟩⟩ ↦ le_antisymm h1 h2, fun hx ↦ by subst hx; norm_num⟩
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume) cell) := by
    intro i j hij
    change volume (cell i ∩ cell j) = 0
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change volume (cell 0 ∩ cell 1) = 0
      rw [hinter, Real.volume_singleton]
    · change volume (cell 1 ∩ cell 0) = 0
      rw [Set.inter_comm, hinter, Real.volume_singleton]
    · exact absurd rfl hij
  have hint₀ : (interior (cell 0)).Nonempty := by
    change (interior (Set.Icc (0 : ℝ) 1)).Nonempty
    rw [interior_Icc]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  have hint₁ : (interior (cell 1)).Nonempty := by
    change (interior (Set.Icc (1 : ℝ) 2)).Nonempty
    rw [interior_Icc]
    exact ⟨3 / 2, by norm_num, by norm_num⟩
  let p₀ : Module.polyFunSubmodule ℝ 1 := ⟨fun x ↦ x, id_mem_polyFunSubmodule_real_one⟩
  let p₁ : Module.polyFunSubmodule ℝ 1 :=
    ⟨fun _ ↦ 3, const_mem_polyFunSubmodule 1 3⟩ - p₀
  let P : Fin 2 → Module.polyFunSubmodule ℝ 1 := ![p₀, p₁]
  let v := assembleBrokenPoly volume 1 cell hmeas hdisj P
  refine ⟨v, hint₀, hint₁, ?_, ?_, ?_⟩
  · rw [cellPolyRep_assembleBrokenPoly]
    rfl
  · rw [cellPolyRep_assembleBrokenPoly]
    change (3 : ℝ) - 1 = 2
    norm_num
  · rw [cellPolyRep_assembleBrokenPoly, cellPolyRep_assembleBrokenPoly]
    change (3 : ℝ) - 1 ≠ 1
    norm_num

/-- **Variational $L^2([0, 1])$-projection witness on $\mathcal{P}^1(\mathbb{R})$**: for the point
evaluation functional `ℓ(p) = p(1)` on `Module.polyFunSubmodule ℝ 1`, `l2RieszRepLM` produces a
non-constant linear Riesz kernel (`π(0) ≠ π(1)`, corresponding to `π(x) = 6 x - 2`). -/
theorem exists_l2RieszRepLM_interval_p1_witness :
    let K : Set ℝ := Set.Icc 0 1
    have hK_comp : IsCompact K := isCompact_Icc
    have hK_int : (interior K).Nonempty := by
      rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩
    let ℓ : Module.polyFunSubmodule ℝ 1 →ₗ[ℝ] ℝ :=
      (LinearMap.proj (1 : ℝ)).comp (Module.polyFunSubmodule ℝ 1).subtype
    (l2RieszRepLM volume 1 hK_comp hK_int ℓ).val 0 ≠
      (l2RieszRepLM volume 1 hK_comp hK_int ℓ).val 1 := by
  intro K hK_comp hK_int ℓ
  let π := l2RieszRepLM volume 1 hK_comp hK_int ℓ
  intro heq01
  have heq01' : π.val 0 = π.val 1 := heq01
  let c : ℝ := π.val 0
  have hπ_const : π = ⟨fun _ ↦ c, const_mem_polyFunSubmodule 1 c⟩ := by
    let S := Affine.Simplex.intervalSimplex (0 : ℝ) 1 zero_ne_one
    have hunis := S.isUnisolvent_polyFunSubmodule_principalNode (Module.finrank_self ℝ) 1
    refine Subtype.ext <| hunis.eq_of_forall_apply_eq π.property (const_mem_polyFunSubmodule 1 c) ?_
    intro α
    have hα : α.val 0 ≤ 1 := by simpa using α.property
    interval_cases h0 : α.val 0
    · have hα_eq : α = ⟨fun _ ↦ 1 - 1, by simp⟩ := Subtype.ext <| funext fun i ↦ by
        fin_cases i; exact h0
      have hnode := Affine.Simplex.principalNode_intervalSimplex_of_pos (0 : ℝ) 1 zero_ne_one
        Nat.one_pos (le_rfl : 1 ≤ 1)
      have hnode1 : S.principalNode α = 1 := by
        rw [hα_eq]; simpa [S] using hnode
      change π.val (S.principalNode α) = c
      rw [hnode1, ← heq01']
    · have hα_eq : α = ⟨fun _ ↦ 1 - 0, by simp⟩ := Subtype.ext <| funext fun i ↦ by
        fin_cases i; exact h0
      have hnode := Affine.Simplex.principalNode_intervalSimplex_of_pos (0 : ℝ) 1 zero_ne_one
        Nat.one_pos (Nat.zero_le 1)
      have hnode0 : S.principalNode α = 0 := by
        rw [hα_eq]; simpa [S] using hnode
      change π.val (S.principalNode α) = c
      rw [hnode0]
  have h1 := setIntegral_l2RieszRepLM_mul volume 1 hK_comp hK_int ℓ
    ⟨fun _ ↦ 1, const_mem_polyFunSubmodule 1 1⟩
  have hx := setIntegral_l2RieszRepLM_mul volume 1 hK_comp hK_int ℓ
    ⟨fun x ↦ x, id_mem_polyFunSubmodule_real_one⟩
  change ∫ x in K, π.val x * 1 = 1 at h1
  change ∫ x in K, π.val x * x = 1 at hx
  rw [hπ_const] at h1 hx
  have hvol : volume.real K = 1 := by
    simp [K, Measure.real, Real.volume_Icc]
  have hc1 : c = 1 := by
    simp only [mul_one, setIntegral_const, smul_eq_mul, hvol, one_mul] at h1
    exact h1
  change ∫ x in K, c * x = 1 at hx
  rw [hc1] at hx
  simp only [one_mul] at hx
  have hint_id : ∫ x in K, x = 1 / 2 := by
    have hIoc : ∫ x in K, (2 * x) = ∫ x in Set.Ioc (0 : ℝ) 1, (2 * x) :=
      MeasureTheory.integral_Icc_eq_integral_Ioc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (f := fun x : ℝ ↦ x ^ 2) (f' := fun x : ℝ ↦ 2 * x)
      (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    rw [integral_const_mul] at hIoc
    rw [← intervalIntegral.integral_of_le zero_le_one, hftc] at hIoc
    linarith
  linarith [hx, hint_id]

end Witnesses

end FiniteElement

end
