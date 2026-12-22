module

public import PaperLib.Analysis.MetricGraph.Schrodinger

import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.Order.Northcott.Enumeration

/-!
# Dirichlet Interval Modes and Edgewise Dirichlet Spectral Counting on Metric Graphs

Courant--Fischer spectral identification and counting for mixed-Dirichlet and pure-Dirichlet
zero-potential Laplacians on compact rayless metric multigraphs `G : MetricGraph V BEdge Empty`:

1. **Abstract Courant--Fischer counting (`FormDomain`)**: From any `ι`-indexed orthonormal
   eigenbasis of `G.schrodingerForm D 0 0` with finite sublevel sets `{i | μ i ≤ R}.Finite`,
   identifies `G.schrodingerEigval D 0 0 k = μ (e k)`, equates sublevel cardinalities
   (`≤ R` and `< R`), and proves `G.schrodingerEigval D 0 0 k ≤ R ↔ k < #{μ ≤ R}` (and `< R`).
2. **1D Dirichlet sine modes on `(0, L)` (`0 < L`)**: Defines `dirichletSineFun`, lifts it to
   `dirichletSineW1p : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2` in `TauCeti.w1p0Submodule`,
   proves $L^2$ orthonormality, weak-derivative IBP eigenfunction pairing, and completeness
   `dirichletSineHilbertBasis` via `TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero`.
3. **Edgewise Dirichlet spectrum on `G.FormDomain Set.univ`**: Embeds `dirichletSineW1p` edgewise as
   `dirichletEdgeMode G e n`, builds `dirichletGraphHilbertBasis G`, proves the variational
   eigenfunction identity, derives exact Dirichlet counting formulas for `≤ K ^ 2` and `< K ^ 2`,
   and evaluates
   `(segmentGraph 1 zero_lt_one).schrodingerEigval Set.univ 0 0 k = ((k + 1) * π) ^ 2`.

## Main declarations

- `MetricGraph.schrodingerForm_zero_apply`, `MetricGraph.schrodingerEigval_eq_comp_of_hilbertBasis`,
  `MetricGraph.ncard_schrodingerEigval_le_eq`, `MetricGraph.ncard_schrodingerEigval_lt_eq`,
  `MetricGraph.schrodingerEigval_le_iff_lt_ncard`,
  `MetricGraph.schrodingerEigval_lt_iff_lt_ncard`
- `MetricGraph.dirichletSineFun`, `MetricGraph.dirichletSineW1p`,
  `MetricGraph.dirichletSineW1p_mem_w1p0Submodule`, `MetricGraph.inner_value_dirichletSineW1p`,
  `MetricGraph.inner_gradient_dirichletSineW1p_eq`, `MetricGraph.dirichletSineHilbertBasis`
- `MetricGraph.dirichletEdgeMode`, `MetricGraph.dirichletGraphHilbertBasis`,
  `MetricGraph.schrodingerForm_dirichletEdgeMode`,
  `MetricGraph.ncard_dirichlet_schrodingerEigval_le`,
  `MetricGraph.ncard_dirichlet_schrodingerEigval_lt`,
  `MetricGraph.dirichlet_schrodingerEigval_le_iff`,
  `MetricGraph.dirichlet_schrodingerEigval_lt_iff`,
  `MetricGraph.segmentGraph_dirichlet_schrodingerEigval_eq`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instNormedAddCommGroupFormDomainDirichlet
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) := inferInstance

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
noncomputable local instance instInnerProductSpaceFormDomainDirichlet
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) := inferInstance

/-! ### 1. Abstract Courant--Fischer spectral counting and identification -/

section AbstractSpectralCounting

variable {V BEdge : Type*} [Fintype BEdge]

/-- Evaluation of the zero-potential, zero-coupling Schrödinger form `G.schrodingerForm D 0 0`:
it reduces to the $L^2$ inner product of weak edge derivatives. -/
theorem schrodingerForm_zero_apply [Finite V] (G : MetricGraph V BEdge Empty) (D : Set V)
    (u w : G.FormDomain D) :
    G.schrodingerForm D 0 0 u w = ⟪FormDomain.toDerivL2 u, FormDomain.toDerivL2 w⟫_ℝ := by
  cases nonempty_fintype V; classical
  rw [G.schrodingerForm_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hpot : ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      ((0 : G.GraphL2) e : ℝ → ℝ) x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hzero : (fun x ↦ ((0 : G.GraphL2) e : ℝ → ℝ) x *
        FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) =ᵐ[volume.restrict
          (Ioo 0 (G.edgeLen e))] fun _ ↦ 0 := by
      rw [show ((0 : G.GraphL2) e) = 0 from rfl]
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hx
      rw [hx, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hzero, integral_zero]
  rw [hpot, add_zero]

private lemma orthonormal_fin_toL2_dir {G : MetricGraph V BEdge Empty} {D : Set V}
    {b : HilbertBasis ℕ ℝ G.GraphL2} {φ : ℕ → G.FormDomain D}
    (hJ : ∀ n, FormDomain.toL2 (φ n) = b n) (k : ℕ) :
    Orthonormal ℝ (fun j : Fin (k + 1) ↦ FormDomain.toL2 (φ j.val)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [hJ i.val, hJ j.val, orthonormal_iff_ite.mp b.orthonormal i.val j.val]
  simp [Fin.ext_iff]

private lemma schrodingerForm_zero_sum_le [Finite V] {G : MetricGraph V BEdge Empty} {D : Set V}
    {b : HilbertBasis ℕ ℝ G.GraphL2} {φ : ℕ → G.FormDomain D} {ν : ℕ → ℝ}
    (hmono : Monotone ν) (hJ : ∀ n, FormDomain.toL2 (φ n) = b n)
    (heig : ∀ n w, G.schrodingerForm D 0 0 (φ n) w =
      ν n * ⟪FormDomain.toL2 (φ n), FormDomain.toL2 w⟫_ℝ)
    (k : ℕ) (coeff : Fin (k + 1) → ℝ) :
    G.schrodingerForm D 0 0 (∑ i, coeff i • φ i.val) (∑ i, coeff i • φ i.val) ≤
      ν k * ‖FormDomain.toL2 (∑ i, coeff i • φ i.val)‖ ^ 2 := by
  have horth_J := orthonormal_fin_toL2_dir hJ k
  have hnorm_sq : ‖FormDomain.toL2 (∑ i : Fin (k + 1), coeff i • φ i.val)‖ ^ 2 =
      ∑ i : Fin (k + 1), (coeff i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, map_sum]
    simp only [map_smul]
    rw [horth_J.inner_sum coeff coeff Finset.univ]
    simp [sq]
  have hform_eq : G.schrodingerForm D 0 0 (∑ i, coeff i • φ i.val) (∑ i, coeff i • φ i.val) =
      ∑ i : Fin (k + 1), ν i.val * (coeff i) ^ 2 := by
    have hterm (i j : Fin (k + 1)) :
        ⟪FormDomain.toDerivL2 (φ i.val), FormDomain.toDerivL2 (φ j.val)⟫_ℝ =
          if i = j then ν i.val else 0 := by
      rw [← schrodingerForm_zero_apply, heig i.val (φ j.val), hJ, hJ,
        orthonormal_iff_ite.mp b.orthonormal i.val j.val]
      by_cases hij : i = j
      · subst hij; simp
      · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [hij, hval]
    rw [schrodingerForm_zero_apply, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, real_inner_smul_left, inner_sum, Finset.sum_eq_single i]
    · rw [ContinuousLinearMap.map_smul, real_inner_smul_right, hterm i i, ite_eq_left rfl]; ring
    · intro j _ hji
      rw [ContinuousLinearMap.map_smul, real_inner_smul_right, hterm i j, ite_eq_right hji.symm,
        mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hform_eq, hnorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hmono (Nat.lt_succ_iff.mp i.isLt)) (sq_nonneg _)

private lemma lower_bound_schrodingerForm_zero_of_ortho [Finite V]
    {G : MetricGraph V BEdge Empty} {D : Set V}
    {b : HilbertBasis ℕ ℝ G.GraphL2} {φ : ℕ → G.FormDomain D} {ν : ℕ → ℝ}
    (hmono : Monotone ν) (hJ : ∀ n, FormDomain.toL2 (φ n) = b n)
    (heig : ∀ n w, G.schrodingerForm D 0 0 (φ n) w =
      ν n * ⟪FormDomain.toL2 (φ n), FormDomain.toL2 w⟫_ℝ)
    {k : ℕ} {u₀ : G.FormDomain D} (horth : ∀ j < k, ⟪b j, FormDomain.toL2 u₀⟫_ℝ = 0) :
    ν k * ‖FormDomain.toL2 u₀‖ ^ 2 ≤ G.schrodingerForm D 0 0 u₀ u₀ := by
  have hν_nonneg (n : ℕ) : 0 ≤ ν n := by
    have h1 := heig n (φ n)
    rw [hJ n, real_inner_self_eq_norm_sq, b.orthonormal.1 n, one_pow, mul_one,
      schrodingerForm_zero_apply, real_inner_self_eq_norm_sq] at h1
    linarith [sq_nonneg ‖FormDomain.toDerivL2 (φ n)‖]
  have hinner_φ (n : ℕ) (w : G.FormDomain D) :
      ⟪φ n, w⟫_ℝ = (ν n + 1) * ⟪b n, FormDomain.toL2 w⟫_ℝ := by
    rw [FormDomain.inner_eq_add, ← schrodingerForm_zero_apply G D (φ n) w, heig n w, hJ n]; ring
  let ψ : ℕ → G.FormDomain D := fun n ↦ (Real.sqrt (ν n + 1))⁻¹ • φ n
  have hψ_orth : Orthonormal ℝ ψ := by
    rw [orthonormal_iff_ite]; intro m n; dsimp only [ψ]
    rw [real_inner_smul_left, real_inner_smul_right, hinner_φ m (φ n), hJ n,
      orthonormal_iff_ite.mp b.orthonormal m n]
    by_cases hmn : m = n
    · subst hmn; have hpos : 0 < ν m + 1 := by linarith [hν_nonneg m]
      have hsq : Real.sqrt (ν m + 1) * Real.sqrt (ν m + 1) = ν m + 1 := Real.mul_self_sqrt hpos.le
      simp only [↓reduceIte, mul_one]; field_simp [Real.sqrt_ne_zero'.mpr hpos]; linarith [hsq]
    · simp [hmn]
  have hψ_span : (Submodule.span ℝ (Set.range ψ))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    have hcoeff (n : ℕ) : b.repr (FormDomain.toL2 w) n = 0 := by
      have hin := (Submodule.mem_orthogonal _ _).1 hw _ (Submodule.subset_span ⟨n, rfl⟩)
      dsimp only [ψ] at hin; rw [real_inner_smul_left, hinner_φ n w] at hin
      have hpos : 0 < ν n + 1 := by linarith [hν_nonneg n]
      rw [b.repr_apply_apply]
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hin).resolve_left
        (inv_ne_zero (Real.sqrt_ne_zero'.mpr hpos)))).resolve_left hpos.ne'
    exact FormDomain.injective_toL2
      ((b.repr.map_eq_zero_iff.mp (by ext n; exact hcoeff n)).trans (map_zero _).symm)
  let ψBasis : HilbertBasis ℕ ℝ (G.FormDomain D) :=
    HilbertBasis.mkOfOrthogonalEqBot hψ_orth hψ_span
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum_u : HasSum (fun n ↦ (ν n + 1) * (b.repr (FormDomain.toL2 u₀) n) ^ 2) (‖u₀‖ ^ 2) := by
    have hlp := lp.hasSum_norm hp (ψBasis.repr u₀); rw [ψBasis.repr.norm_map u₀] at hlp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
    refine hlp.congr_fun fun n ↦ ?_
    have hpos : 0 < ν n + 1 := by linarith [hν_nonneg n]
    have hsqrt_id : (Real.sqrt (ν n + 1))⁻¹ * (ν n + 1) = Real.sqrt (ν n + 1) := by
      calc (Real.sqrt (ν n + 1))⁻¹ * (ν n + 1)
          = (Real.sqrt (ν n + 1))⁻¹ * (Real.sqrt (ν n + 1) * Real.sqrt (ν n + 1)) := by
            rw [Real.mul_self_sqrt hpos.le]
        _ = Real.sqrt (ν n + 1) := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos), one_mul]
    have hrep : ψBasis.repr u₀ n = Real.sqrt (ν n + 1) * b.repr (FormDomain.toL2 u₀) n := by
      rw [HilbertBasis.repr_apply_apply, HilbertBasis.coe_mkOfOrthogonalEqBot]
      dsimp only [ψ]; rw [real_inner_smul_left, hinner_φ n u₀, b.repr_apply_apply, ← mul_assoc,
        hsqrt_id]
    rw [hrep, mul_pow, Real.sq_sqrt hpos.le]
  have hsum_L2 : HasSum (fun n ↦ (ν k + 1) * (b.repr (FormDomain.toL2 u₀) n) ^ 2)
      ((ν k + 1) * ‖FormDomain.toL2 u₀‖ ^ 2) := by
    have hlp := lp.hasSum_norm hp (b.repr (FormDomain.toL2 u₀))
    rw [b.repr.norm_map (FormDomain.toL2 u₀)] at hlp
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hlp
    exact hlp.mul_left (ν k + 1)
  have hle : (ν k + 1) * ‖FormDomain.toL2 u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
    refine hasSum_le (fun n ↦ ?_) hsum_L2 hsum_u
    by_cases hnk : n < k
    · have h0 : b.repr (FormDomain.toL2 u₀) n = 0 := by rw [b.repr_apply_apply]; exact horth n hnk
      simp [h0]
    · exact mul_le_mul_of_nonneg_right (by linarith [hmono (not_lt.mp hnk)]) (sq_nonneg _)
  rw [FormDomain.norm_sq_eq_add] at hle; rw [schrodingerForm_zero_apply, real_inner_self_eq_norm_sq]
  linarith

/-- **Courant--Fischer identification from an orthonormal variational eigenbasis**: if
`basis : HilbertBasis ι ℝ G.GraphL2` is realized by eigenfunctions `eigvec : ι → G.FormDomain D`
of `G.schrodingerForm D 0 0` with eigenvalues `μ : ι → ℝ` having finite sublevel sets, then
there is a bijection `e : ℕ ≃ ι` making `μ ∘ e` monotone such that
`G.schrodingerEigval D 0 0 k = μ (e k)` for every `k : ℕ`. -/
theorem schrodingerEigval_eq_comp_of_hilbertBasis [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) {ι : Type*}
    (basis : HilbertBasis ι ℝ G.GraphL2) (eigvec : ι → G.FormDomain D) (μ : ι → ℝ)
    (hJ : ∀ i, FormDomain.toL2 (eigvec i) = basis i)
    (heig : ∀ i w, G.schrodingerForm D 0 0 (eigvec i) w =
      μ i * ⟪FormDomain.toL2 (eigvec i), FormDomain.toL2 w⟫_ℝ)
    (hfin : ∀ R : ℝ, {i : ι | μ i ≤ R}.Finite) :
    ∃ e : ℕ ≃ ι, Monotone (μ ∘ e) ∧ ∀ k : ℕ, G.schrodingerEigval D 0 0 k = μ (e k) := by
  have hinf : Infinite ι := by
    rw [← not_finite_iff_infinite]
    intro _
    cases nonempty_fintype ι
    exact G.not_finiteDimensional_graphL2 (Module.Finite.of_basis basis.toOrthonormalBasis.toBasis)
  obtain ⟨e, he_mono⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le μ hfin
  let b : HilbertBasis ℕ ℝ G.GraphL2 :=
    HilbertBasis.mk (basis.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, basis.dense_span])
  let φ : ℕ → G.FormDomain D := eigvec ∘ e
  let ν : ℕ → ℝ := μ ∘ e
  have hφ_J (n : ℕ) : FormDomain.toL2 (φ n) = b n := (hJ (e n)).trans (by simp [b])
  have hφ_eig (n : ℕ) (w : G.FormDomain D) :
      G.schrodingerForm D 0 0 (φ n) w = ν n * ⟪FormDomain.toL2 (φ n), FormDomain.toL2 w⟫_ℝ :=
    heig (e n) w
  refine ⟨e, he_mono, fun k ↦ ?_⟩
  let S_all : Set ℝ := { r : ℝ | ∃ E : Submodule ℝ (G.FormDomain D),
    Module.finrank ℝ E = k + 1 ∧ r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
      s = G.schrodingerForm D 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } }
  let v : Fin (k + 1) → G.FormDomain D := fun j ↦ φ j.val
  have horth_J := orthonormal_fin_toL2_dir hφ_J k
  let E₀ : Submodule ℝ (G.FormDomain D) := Submodule.span ℝ (Set.range v)
  have hfin_E₀ : Module.finrank ℝ E₀ = k + 1 := by
    rw [finrank_span_eq_card (horth_J.linearIndependent.of_comp
      (FormDomain.toL2 (G := G) (D := D)).toLinearMap), Fintype.card_fin]
  let R₀ : Set ℝ := { s : ℝ | ∃ u ∈ E₀, u ≠ 0 ∧
    s = G.schrodingerForm D 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 }
  have hv_ne (j : Fin (k + 1)) : v j ≠ 0 := fun h0 ↦ by
    have h1 : ‖FormDomain.toL2 (v j)‖ = 1 := horth_J.1 j
    rw [h0, map_zero, norm_zero] at h1; norm_num at h1
  have hR₀_att : ν k ∈ R₀ := by
    refine ⟨v ⟨k, Nat.lt_succ_self k⟩, Submodule.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩,
      hv_ne _, ?_⟩
    have hn : ‖FormDomain.toL2 (φ k)‖ = 1 := horth_J.1 ⟨k, Nat.lt_succ_self k⟩
    rw [show v ⟨k, Nat.lt_succ_self k⟩ = φ k from rfl, hφ_eig k (φ k),
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one, div_one]
  have hR₀_upper : ∀ s ∈ R₀, s ≤ ν k := by
    rintro _ ⟨u, huE, hu0, rfl⟩
    obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huE
    rw [← hcoeff] at hu0 ⊢; rw [div_le_iff₀ (norm_toL2_sq_pos hu0)]
    exact schrodingerForm_zero_sum_le he_mono hφ_J hφ_eig k coeff
  have hlower_all : ∀ r ∈ S_all, ν k ≤ r := by
    rintro _ ⟨E, hfinE, rfl⟩
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
    let π : E →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun u j ↦ ⟪b j.val, FormDomain.toL2 u.val⟫_ℝ
        map_add' := fun u₁ u₂ ↦ by ext j; simp [inner_add_right]
        map_smul' := fun a u₁ ↦ by ext j; simp [inner_smul_right] }
    obtain ⟨u₀, hu₀_ker, hu₀_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (π.ker_ne_bot_of_finrank_lt (by simp [hfinE]))
    have hu₀_val_ne : u₀.val ≠ 0 := Subtype.coe_ne_coe.mpr hu₀_ne
    have hquot : ν k ≤ G.schrodingerForm D 0 0 u₀.val u₀.val / ‖FormDomain.toL2 u₀.val‖ ^ 2 := by
      rw [le_div_iff₀ (norm_toL2_sq_pos hu₀_val_ne)]
      exact lower_bound_schrodingerForm_zero_of_ortho he_mono hφ_J hφ_eig
        fun j hj ↦ congrFun (LinearMap.mem_ker.mp hu₀_ker) ⟨j, hj⟩
    exact hquot.trans (le_csSup (bddAbove_rayleigh_on_finiteDimensional E)
      ⟨u₀.val, u₀.property, hu₀_val_ne, rfl⟩)
  have hmem_E₀ : ν k ∈ S_all := ⟨E₀, hfin_E₀,
    (le_antisymm (csSup_le ⟨ν k, hR₀_att⟩ hR₀_upper) (le_csSup ⟨ν k, hR₀_upper⟩ hR₀_att)).symm⟩
  rw [G.schrodingerEigval_def]
  exact le_antisymm (csInf_le ⟨ν k, hlower_all⟩ hmem_E₀) (le_csInf ⟨ν k, hmem_E₀⟩ hlower_all)

private lemma ncard_preimage_equiv {ι : Type*} (e : ℕ ≃ ι) (S : Set ℕ) (T : Set ι)
    (hiff : ∀ k, k ∈ S ↔ e k ∈ T) : S.ncard = T.ncard := by
  have himg : e '' S = T := by
    ext i
    simp only [mem_image]
    exact ⟨fun ⟨k, hk, hki⟩ ↦ hki ▸ (hiff k).mp hk,
      fun hi ↦ ⟨e.symm i, (hiff _).mpr (by simpa using hi), e.apply_symm_apply i⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma mem_iff_lt_ncard_of_downward {S : Set ℕ} (hS : S.Finite)
    (hdown : ∀ ⦃a b : ℕ⦄, a ≤ b → b ∈ S → a ∈ S) (k : ℕ) :
    k ∈ S ↔ k < S.ncard := by
  have hIio_ncard (x : ℕ) : (Iio x).ncard = x := by
    have heq : (Iio x : Set ℕ) = ((Finset.range x : Finset ℕ) : Set ℕ) := by ext y; simp
    rw [heq, Set.ncard_coe_finset, Finset.card_range]
  have hsub : Iio S.ncard ⊆ S := fun x (hx : x < S.ncard) ↦ by
    by_contra hxS
    have hSsub : S ⊆ Iio x := fun j hj ↦ by
      by_contra hjx; exact hxS (hdown (not_lt.mp hjx) hj)
    have hcard : S.ncard ≤ x := by
      simpa only [hIio_ncard x] using Set.ncard_le_ncard hSsub (finite_Iio x)
    exact not_lt.mpr hcard hx
  simpa only [mem_Iio] using Set.ext_iff.mp
    (Set.eq_of_subset_of_ncard_le hsub (by simp [hIio_ncard]) hS).symm k

private lemma spectral_counting_bundle [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) {ι : Type*}
    (basis : HilbertBasis ι ℝ G.GraphL2) (eigvec : ι → G.FormDomain D) (μ : ι → ℝ)
    (hJ : ∀ i, FormDomain.toL2 (eigvec i) = basis i)
    (heig : ∀ i w, G.schrodingerForm D 0 0 (eigvec i) w =
      μ i * ⟪FormDomain.toL2 (eigvec i), FormDomain.toL2 w⟫_ℝ)
    (hfin : ∀ R : ℝ, {i : ι | μ i ≤ R}.Finite) (R : ℝ) :
    ({k : ℕ | G.schrodingerEigval D 0 0 k ≤ R}.ncard = {i : ι | μ i ≤ R}.ncard) ∧
    ({k : ℕ | G.schrodingerEigval D 0 0 k < R}.ncard = {i : ι | μ i < R}.ncard) ∧
    (∀ k : ℕ, G.schrodingerEigval D 0 0 k ≤ R ↔ k < {i : ι | μ i ≤ R}.ncard) ∧
    (∀ k : ℕ, G.schrodingerEigval D 0 0 k < R ↔ k < {i : ι | μ i < R}.ncard) := by
  obtain ⟨e, he_mono, hid⟩ :=
    G.schrodingerEigval_eq_comp_of_hilbertBasis D basis eigvec μ hJ heig hfin
  have hcard_le : {k : ℕ | G.schrodingerEigval D 0 0 k ≤ R}.ncard = {i : ι | μ i ≤ R}.ncard :=
    ncard_preimage_equiv e _ _ fun k ↦ by simp [hid k]
  have hcard_lt : {k : ℕ | G.schrodingerEigval D 0 0 k < R}.ncard = {i : ι | μ i < R}.ncard :=
    ncard_preimage_equiv e _ _ fun k ↦ by simp [hid k]
  have hS_le : {j : ℕ | G.schrodingerEigval D 0 0 j ≤ R}.Finite := by
    rw [show {j : ℕ | G.schrodingerEigval D 0 0 j ≤ R} = e ⁻¹' {i : ι | μ i ≤ R} by
      ext j; simp [hid j]]
    exact (hfin R).preimage e.injective.injOn
  have hS_lt : {j : ℕ | G.schrodingerEigval D 0 0 j < R}.Finite :=
    hS_le.subset fun j (hj : G.schrodingerEigval D 0 0 j < R) ↦ hj.le
  refine ⟨hcard_le, hcard_lt, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hiff := mem_iff_lt_ncard_of_downward hS_le (fun a b hab hb ↦ by
      change G.schrodingerEigval D 0 0 a ≤ R; change G.schrodingerEigval D 0 0 b ≤ R at hb
      rw [hid] at hb ⊢; exact (he_mono hab).trans hb) k
    rwa [hcard_le] at hiff
  · have hiff := mem_iff_lt_ncard_of_downward hS_lt (fun a b hab hb ↦ by
      change G.schrodingerEigval D 0 0 a < R; change G.schrodingerEigval D 0 0 b < R at hb
      rw [hid] at hb ⊢; exact (he_mono hab).trans_lt hb) k
    rwa [hcard_lt] at hiff

/-- **Spectral counting equality (`≤ R`)**: under the hypotheses of
`MetricGraph.schrodingerEigval_eq_comp_of_hilbertBasis`, the number of Courant--Fischer
eigenvalues `G.schrodingerEigval D 0 0 k ≤ R` equals `{i : ι | μ i ≤ R}.ncard`. -/
theorem ncard_schrodingerEigval_le_eq [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) {ι : Type*}
    (basis : HilbertBasis ι ℝ G.GraphL2) (eigvec : ι → G.FormDomain D) (μ : ι → ℝ)
    (hJ : ∀ i, FormDomain.toL2 (eigvec i) = basis i)
    (heig : ∀ i w, G.schrodingerForm D 0 0 (eigvec i) w =
      μ i * ⟪FormDomain.toL2 (eigvec i), FormDomain.toL2 w⟫_ℝ)
    (hfin : ∀ R : ℝ, {i : ι | μ i ≤ R}.Finite) (R : ℝ) :
    {k : ℕ | G.schrodingerEigval D 0 0 k ≤ R}.ncard = {i : ι | μ i ≤ R}.ncard :=
  (spectral_counting_bundle G D basis eigvec μ hJ heig hfin R).1

/-- **Strict spectral counting equality (`< R`)**: under the hypotheses of
`MetricGraph.schrodingerEigval_eq_comp_of_hilbertBasis`, the number of Courant--Fischer
eigenvalues `G.schrodingerEigval D 0 0 k < R` equals `{i : ι | μ i < R}.ncard`. -/
theorem ncard_schrodingerEigval_lt_eq [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) {ι : Type*}
    (basis : HilbertBasis ι ℝ G.GraphL2) (eigvec : ι → G.FormDomain D) (μ : ι → ℝ)
    (hJ : ∀ i, FormDomain.toL2 (eigvec i) = basis i)
    (heig : ∀ i w, G.schrodingerForm D 0 0 (eigvec i) w =
      μ i * ⟪FormDomain.toL2 (eigvec i), FormDomain.toL2 w⟫_ℝ)
    (hfin : ∀ R : ℝ, {i : ι | μ i ≤ R}.Finite) (R : ℝ) :
    {k : ℕ | G.schrodingerEigval D 0 0 k < R}.ncard = {i : ι | μ i < R}.ncard :=
  (spectral_counting_bundle G D basis eigvec μ hJ heig hfin R).2.1

/-- **Spectral threshold equivalence (`≤ R`)**: `G.schrodingerEigval D 0 0 k ≤ R` holds if and
only if `k < {i : ι | μ i ≤ R}.ncard`. -/
theorem schrodingerEigval_le_iff_lt_ncard [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) {ι : Type*}
    (basis : HilbertBasis ι ℝ G.GraphL2) (eigvec : ι → G.FormDomain D) (μ : ι → ℝ)
    (hJ : ∀ i, FormDomain.toL2 (eigvec i) = basis i)
    (heig : ∀ i w, G.schrodingerForm D 0 0 (eigvec i) w =
      μ i * ⟪FormDomain.toL2 (eigvec i), FormDomain.toL2 w⟫_ℝ)
    (hfin : ∀ R : ℝ, {i : ι | μ i ≤ R}.Finite) (k : ℕ) (R : ℝ) :
    G.schrodingerEigval D 0 0 k ≤ R ↔ k < {i : ι | μ i ≤ R}.ncard :=
  (spectral_counting_bundle G D basis eigvec μ hJ heig hfin R).2.2.1 k

/-- **Strict spectral threshold equivalence (`< R`)**: `G.schrodingerEigval D 0 0 k < R` holds if
and only if `k < {i : ι | μ i < R}.ncard`. -/
theorem schrodingerEigval_lt_iff_lt_ncard [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (D : Set V) {ι : Type*}
    (basis : HilbertBasis ι ℝ G.GraphL2) (eigvec : ι → G.FormDomain D) (μ : ι → ℝ)
    (hJ : ∀ i, FormDomain.toL2 (eigvec i) = basis i)
    (heig : ∀ i w, G.schrodingerForm D 0 0 (eigvec i) w =
      μ i * ⟪FormDomain.toL2 (eigvec i), FormDomain.toL2 w⟫_ℝ)
    (hfin : ∀ R : ℝ, {i : ι | μ i ≤ R}.Finite) (k : ℕ) (R : ℝ) :
    G.schrodingerEigval D 0 0 k < R ↔ k < {i : ι | μ i < R}.ncard :=
  (spectral_counting_bundle G D basis eigvec μ hJ heig hfin R).2.2.2 k

end AbstractSpectralCounting

/-! ### 2. One-dimensional Dirichlet sine modes on `(0, L)` -/

section OneDimDirichletSine

/-- Normalized 1D Dirichlet sine mode `x ↦ √(2 / L) * sin (n π x / L)` on `(0, L)`. -/
noncomputable def dirichletSineFun (L : ℝ) (n : ℕ+) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L)

lemma dirichletSineFun_def (L : ℝ) (n : ℕ+) (x : ℝ) :
    dirichletSineFun L n x = Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L) := by rfl

@[simp, grind =]
lemma dirichletSineFun_apply (L : ℝ) (n : ℕ+) (x : ℝ) :
    dirichletSineFun L n x = Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L) := by rfl

lemma dirichletSineFun_zero (L : ℝ) (n : ℕ+) : dirichletSineFun L n 0 = 0 := by
  simp [dirichletSineFun]

lemma dirichletSineFun_end {L : ℝ} (hL : L ≠ 0) (n : ℕ+) : dirichletSineFun L n L = 0 := by
  rw [dirichletSineFun_def, mul_div_cancel_right₀ _ hL, Real.sin_nat_mul_pi, mul_zero]

private noncomputable def dirichletSineDerivFun (L : ℝ) (n : ℕ+) (x : ℝ) : ℝ :=
  ((n : ℝ) * Real.pi / L) * Real.sqrt (2 / L) * Real.cos ((n : ℝ) * Real.pi * x / L)

lemma continuous_dirichletSineFun (L : ℝ) (n : ℕ+) : Continuous (dirichletSineFun L n) := by
  rw [show dirichletSineFun L n = fun x : ℝ ↦
      Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L) from rfl]
  fun_prop

private lemma continuous_dirichletSineDerivFun (L : ℝ) (n : ℕ+) :
    Continuous (dirichletSineDerivFun L n) := by
  rw [show dirichletSineDerivFun L n = fun x : ℝ ↦
      ((n : ℝ) * Real.pi / L) * Real.sqrt (2 / L) *
        Real.cos ((n : ℝ) * Real.pi * x / L) from rfl]
  fun_prop

private lemma hasDerivAt_dirichletArg (L : ℝ) (n : ℕ+) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (n : ℝ) * Real.pi * t / L) ((n : ℝ) * Real.pi / L) x := by
  simpa [mul_one] using ((hasDerivAt_id x).const_mul ((n : ℝ) * Real.pi)).div_const L

private lemma hasDerivAt_dirichletSineFun (L : ℝ) (n : ℕ+) (x : ℝ) :
    HasDerivAt (dirichletSineFun L n) (dirichletSineDerivFun L n x) x := by
  have hcomp :=
    ((Real.hasDerivAt_sin _).comp x (hasDerivAt_dirichletArg L n x)).const_mul (Real.sqrt (2 / L))
  rw [show (fun y ↦ Real.sqrt (2 / L) * (Real.sin ∘ fun t ↦ (n : ℝ) * Real.pi * t / L) y) =
      dirichletSineFun L n from by ext y; rfl] at hcomp
  exact hcomp.congr_deriv (by dsimp only [dirichletSineDerivFun]; ring)

private lemma deriv_dirichletSineDerivFun (L : ℝ) (n : ℕ+) (x : ℝ) :
    deriv (dirichletSineDerivFun L n) x =
      -(((n : ℝ) * Real.pi / L) ^ 2) * dirichletSineFun L n x := by
  have hcomp := ((Real.hasDerivAt_cos _).comp x (hasDerivAt_dirichletArg L n x)).const_mul
    (((n : ℝ) * Real.pi / L) * Real.sqrt (2 / L))
  rw [show (fun y ↦ (((n : ℝ) * Real.pi / L) * Real.sqrt (2 / L)) *
      (Real.cos ∘ fun t ↦ (n : ℝ) * Real.pi * t / L) y) =
      dirichletSineDerivFun L n from by ext y; rfl] at hcomp
  rw [hcomp.deriv, dirichletSineFun_def]; ring

private lemma memLp_dirichletSineFun (L : ℝ) (n : ℕ+) :
    MemLp (dirichletSineFun L n) 2 (volume.restrict (Ioo 0 L)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  refine MemLp.of_bound (continuous_dirichletSineFun L n).aestronglyMeasurable
    (Real.sqrt (2 / L)) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, dirichletSineFun_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private lemma memLp_dirichletSineDerivFun {L : ℝ} (hL : 0 < L) (n : ℕ+) :
    MemLp (dirichletSineDerivFun L n) 2 (volume.restrict (Ioo 0 L)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  refine MemLp.of_bound (continuous_dirichletSineDerivFun L n).aestronglyMeasurable
    (((n : ℝ) * Real.pi / L) * Real.sqrt (2 / L)) (Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ ((n : ℝ) * Real.pi / L) * Real.sqrt (2 / L) := by
    have hL0 : 0 ≤ L := hL.le; positivity
  rw [Real.norm_eq_abs, dirichletSineDerivFun, abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)

private lemma hasWeakFDerivOn_dirichletSineFun {L : ℝ} (hL : 0 < L) (n : ℕ+) :
    TauCeti.HasWeakFDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩
      ((memLp_dirichletSineFun L n).toLp (dirichletSineFun L n))
      (fun x ↦
        innerSL ℝ ((memLp_dirichletSineDerivFun hL n).toLp (dirichletSineDerivFun L n) x)) := by
  have hweak_raw : TauCeti.HasWeakFDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩
      (dirichletSineFun L n) (fun x ↦ innerSL ℝ (dirichletSineDerivFun L n x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hloc1 : LocallyIntegrableOn (dirichletSineFun L n) (Ioo 0 L) volume :=
      (continuous_dirichletSineFun L n).continuousOn.locallyIntegrableOn measurableSet_Ioo
    have hloc2 : LocallyIntegrableOn (fun x ↦ innerSL ℝ (dirichletSineDerivFun L n x) v)
        (Ioo 0 L) volume :=
      (((continuous_const (y := v)).mul (continuous_dirichletSineDerivFun L n)).congr fun x ↦ by
        rw [innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
        rfl).continuousOn.locallyIntegrableOn measurableSet_Ioo
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hloc1 hloc2 fun x _ ↦ ?_
    simpa [innerSL_apply_apply, smul_eq_mul, mul_comm] using
      (hasDerivAt_dirichletSineFun L n x).hasFDerivAt.hasLineDerivAt v
  refine
    (hweak_raw.congr_ae (memLp_dirichletSineFun L n).coeFn_toLp.symm).congr_ae_deriv ?_
  filter_upwards [(memLp_dirichletSineDerivFun hL n).coeFn_toLp] with x hx; rw [hx]

/-- The 1D Dirichlet sine mode `dirichletSineFun L n` as an element of `W^{1,2}(0, L)`
for `0 < L` and `n : ℕ+`. -/
noncomputable def dirichletSineW1p {L : ℝ} (hL : 0 < L) (n : ℕ+) :
    TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 :=
  TauCeti.W1p.mk
    ((memLp_dirichletSineFun L n).toLp (dirichletSineFun L n))
    ((memLp_dirichletSineDerivFun hL n).toLp (dirichletSineDerivFun L n))
    (hasWeakFDerivOn_dirichletSineFun hL n)

/-- Almost-everywhere value representative of `dirichletSineW1p hL n` on `(0, L)`. -/
theorem value_dirichletSineW1p_ae {L : ℝ} (hL : 0 < L) (n : ℕ+) :
    (TauCeti.W1p.value (dirichletSineW1p hL n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      dirichletSineFun L n := by
  change (TauCeti.W1p.value (TauCeti.W1p.mk _ _ _) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] _
  rw [TauCeti.W1p.value_mk]
  exact (memLp_dirichletSineFun L n).coeFn_toLp

/-- Almost-everywhere weak-gradient representative of `dirichletSineW1p hL n` on `(0, L)`. -/
theorem gradient_dirichletSineW1p_ae {L : ℝ} (hL : 0 < L) (n : ℕ+) :
    (TauCeti.W1p.gradient (dirichletSineW1p hL n) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ ((n : ℝ) * Real.pi / L) * Real.sqrt (2 / L) *
        Real.cos ((n : ℝ) * Real.pi * x / L) := by
  change (TauCeti.W1p.gradient (TauCeti.W1p.mk _ _ _) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] _
  rw [TauCeti.W1p.gradient_mk]
  exact (memLp_dirichletSineDerivFun hL n).coeFn_toLp

/-- The continuous representative of `dirichletSineW1p hL n` on `[0, L]` agrees pointwise with
`dirichletSineFun L n`. -/
theorem intervalRepresentativeL_dirichletSineW1p {L : ℝ} (hL : 0 < L) (n : ℕ+) (t : Icc 0 L) :
    TauCeti.W1p.intervalRepresentativeL hL (dirichletSineW1p hL n) t =
      dirichletSineFun L n t.val := by
  let w : C(Icc 0 L, ℝ) :=
    ⟨fun s ↦ dirichletSineFun L n s.val,
      (continuous_dirichletSineFun L n).comp continuous_subtypeVal⟩
  have hw : TauCeti.W1p.intervalRepresentativeL hL (dirichletSineW1p hL n) = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [value_dirichletSineW1p_ae hL n, ae_restrict_mem measurableSet_Ioo]
      with x hx hxIoo
    rw [hx]
    change dirichletSineFun L n x = dirichletSineFun L n (projIcc 0 L hL.le x).val
    rw [projIcc_of_mem hL.le (Ioo_subset_Icc_self hxIoo)]
  rw [hw]; rfl

/-- `dirichletSineW1p hL n` has vanishing endpoint traces and therefore belongs to
`TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2`. -/
theorem dirichletSineW1p_mem_w1p0Submodule {L : ℝ} (hL : 0 < L) (n : ℕ+) :
    dirichletSineW1p hL n ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2 := by
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL,
    TauCeti.W1p.intervalTraceL_apply]
  apply Prod.ext <;> dsimp only
  · rw [Prod.fst_zero, intervalRepresentativeL_dirichletSineW1p, dirichletSineFun_zero]
  · rw [Prod.snd_zero, intervalRepresentativeL_dirichletSineW1p, dirichletSineFun_end hL.ne']

/-- Exact $L^2(0, L)$ orthonormality of the 1D Dirichlet sine modes `dirichletSineW1p hL`. -/
theorem inner_value_dirichletSineW1p {L : ℝ} (hL : 0 < L) (m n : ℕ+) :
    ⟪TauCeti.W1p.value (dirichletSineW1p hL m), TauCeti.W1p.value (dirichletSineW1p hL n)⟫_ℝ =
      if m = n then 1 else 0 := by
  rw [L2.inner_def]; simp only [Opens.coe_mk]
  have hint : ∫ x in Ioo 0 L, inner ℝ (TauCeti.W1p.value (dirichletSineW1p hL m) x)
        (TauCeti.W1p.value (dirichletSineW1p hL n) x) =
      (2 / L) * ∫ x in (0 : ℝ)..L,
        Real.sin ((m : ℝ) * Real.pi * x / L) * Real.sin ((n : ℝ) * Real.pi * x / L) := by
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [value_dirichletSineW1p_ae hL m, value_dirichletSineW1p_ae hL n] with x hm hn
    rw [hm, hn, RCLike.inner_apply, conj_trivial, dirichletSineFun_def, dirichletSineFun_def]
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
      Real.mul_self_sqrt (div_nonneg zero_le_two hL.le)
    linear_combination
      (Real.sin ((m : ℝ) * Real.pi * x / L) * Real.sin ((n : ℝ) * Real.pi * x / L)) * hsq
  let g : ℝ → ℝ := fun θ ↦ Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)
  have hsub : (fun x : ℝ ↦ Real.sin ((m : ℝ) * Real.pi * x / L) *
      Real.sin ((n : ℝ) * Real.pi * x / L)) = fun x ↦ g ((Real.pi / L) * x) := by
    ext x; simp only [g]; congr 2 <;> ring
  rw [hint, hsub, intervalIntegral.integral_comp_mul_left g (div_ne_zero Real.pi_ne_zero hL.ne'),
    mul_zero, div_mul_cancel₀ Real.pi hL.ne', smul_eq_mul, ← mul_assoc,
    show 2 / L * (Real.pi / L)⁻¹ = 2 / Real.pi by field_simp [hL.ne', Real.pi_ne_zero]]
  have hsucc (p : ℕ+) : ((p : ℕ) : ℝ) = (((p : ℕ) - 1 : ℕ) : ℝ) + 1 := by
    have hp1 : 1 ≤ (p : ℕ) := p.pos; exact_mod_cast (Nat.sub_add_cancel hp1).symm
  have heq_iff : ((m : ℕ) - 1 = (n : ℕ) - 1) ↔ m = n := by
    have hm1 := m.pos; have hn1 := n.pos; rw [← PNat.coe_inj]; omega
  simpa only [g, hsucc m, hsucc n, heq_iff] using
    TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ ((m : ℕ) - 1) ((n : ℕ) - 1)

/-- **1D weak-derivative integration-by-parts eigenfunction identity**: for every
`w ∈ W^{1,2}_0(0, L)`,
`⟪(dirichletSineW1p hL n)', w'⟫_{L²} = (n π / L)² * ⟪dirichletSineW1p hL n, w⟫_{L²}`. -/
theorem inner_gradient_dirichletSineW1p_eq {L : ℝ} (hL : 0 < L) (n : ℕ+)
    {w : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2}
    (hw : w ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 L, isOpen_Ioo⟩ 2) :
    ⟪TauCeti.W1p.gradient (dirichletSineW1p hL n), TauCeti.W1p.gradient w⟫_ℝ =
      ((n : ℝ) * Real.pi / L) ^ 2 *
        ⟪TauCeti.W1p.value (dirichletSineW1p hL n), TauCeti.W1p.value w⟫_ℝ := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := Real.isFiniteMeasure_restrict_Ioo 0 L
  let v : ℝ → ℝ := fun t ↦ TauCeti.W1p.intervalRepresentativeL hL w (projIcc 0 L hL.le t)
  have hv : ContinuousOn v (Icc 0 L) :=
    ((TauCeti.W1p.intervalRepresentativeL hL w).continuous.comp continuous_projIcc).continuousOn
  have hae : (TauCeti.W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] v :=
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL w
  have hcd : ContDiff ℝ 1 (dirichletSineDerivFun L n) :=
    contDiff_const.mul (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const L))
  have hibp := (by simpa using (TauCeti.W1p.hasWeakFDerivOn w).hasWeakLineDerivOn 1 :
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 L, isOpen_Ioo⟩
        (TauCeti.W1p.value w) (TauCeti.W1p.gradient w) 1).integral_deriv_smul_eq_sub
    ((Lp.memLp (TauCeti.W1p.gradient w)).integrable one_le_two) hv hae hL.le hcd
  have htr0 : TauCeti.W1p.intervalTraceL hL w = 0 :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hL w).mp hw
  have hv0 : v 0 = 0 := by
    simpa [v, projIcc_left, TauCeti.W1p.intervalTraceL_apply] using congrArg Prod.fst htr0
  have hvL : v L = 0 := by
    simpa [v, projIcc_right, TauCeti.W1p.intervalTraceL_apply] using congrArg Prod.snd htr0
  rw [hv0, hvL, smul_zero, smul_zero, sub_self, zero_sub] at hibp
  have hlhs : ∫ t in (0 : ℝ)..L, deriv (dirichletSineDerivFun L n) t • v t =
      -(((n : ℝ) * Real.pi / L) ^ 2) *
        ⟪TauCeti.W1p.value (dirichletSineW1p hL n), TauCeti.W1p.value w⟫_ℝ := by
    rw [L2.inner_def]; simp only [Opens.coe_mk]
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [value_dirichletSineW1p_ae hL n, hae] with t ht_sin ht_v
    rw [deriv_dirichletSineDerivFun L n t, smul_eq_mul, ht_sin, ht_v, RCLike.inner_apply,
      conj_trivial]; ring
  have hrhs : ∫ t in (0 : ℝ)..L,
      dirichletSineDerivFun L n t • (TauCeti.W1p.gradient w : ℝ → ℝ) t =
      ⟪TauCeti.W1p.gradient (dirichletSineW1p hL n), TauCeti.W1p.gradient w⟫_ℝ := by
    rw [L2.inner_def]; simp only [Opens.coe_mk]
    rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [gradient_dirichletSineW1p_ae hL n] with t ht_cos
    rw [ht_cos, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    dsimp only [dirichletSineDerivFun]; ring
  rw [hlhs, hrhs] at hibp; linarith

/-- Complete $L^2(0, L)$ orthonormal Dirichlet sine Hilbert basis indexed by `ℕ+`. -/
noncomputable def dirichletSineHilbertBasis {L : ℝ} (hL : 0 < L) :
    HilbertBasis ℕ+ ℝ (Lp ℝ 2 (volume.restrict (Ioo 0 L))) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun n ↦ TauCeti.W1p.value (dirichletSineW1p hL n))
    (by rw [orthonormal_iff_ite]; intro m n; exact inner_value_dirichletSineW1p hL m n)
    (by
      rw [Submodule.eq_bot_iff]; intro f hf
      have hf_oc : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioc 0 L)) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f
      have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
          (hf_oc.integrable one_le_two) fun k hk ↦ by
        let n : ℕ+ := ⟨k, hk⟩
        have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨n, rfl⟩)
        rw [L2.inner_def] at hin
        have hmul0 : Real.sqrt (2 / L) * ∫ x in (0 : ℝ)..L,
            (f : ℝ → ℝ) x * Real.sin ((k : ℝ) * Real.pi * (x - 0) / (L - 0)) = 0 := by
          rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
            ← integral_const_mul]
          refine (integral_congr_ae ((value_dirichletSineW1p_ae hL n).mono fun x hx ↦ ?_)).trans
            hin
          rw [RCLike.inner_apply, conj_trivial, hx, dirichletSineFun_def]
          simp only [sub_zero, n, PNat.mk_coe]; ring
        exact (mul_eq_zero.mp hmul0).resolve_left (Real.sqrt_pos.mpr (div_pos two_pos hL)).ne'
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
      exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm))

@[simp, grind =]
lemma dirichletSineHilbertBasis_apply {L : ℝ} (hL : 0 < L) (n : ℕ+) :
    dirichletSineHilbertBasis hL n = TauCeti.W1p.value (dirichletSineW1p hL n) := by
  rw [dirichletSineHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end OneDimDirichletSine

/-! ### 3. Edgewise Dirichlet spectrum on `G.FormDomain Set.univ` -/

section EdgewiseDirichletSpectrum

variable {V BEdge : Type*}

private lemma halfEdgeTraceL_single_dirichletSineW1p_eq_zero [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (e : BEdge) (n : ℕ+) (v : V) (h : G.IncidHalfEdge v) :
    G.halfEdgeTraceL h (PiLp.single 2 e (dirichletSineW1p (G.edgeLen_pos e) n)) = 0 := by
  have htr0 := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule (p := 2) (G.edgeLen_pos e)
    (dirichletSineW1p_mem_w1p0Submodule (G.edgeLen_pos e) n)
  rw [TauCeti.W1p.intervalTraceL_apply] at htr0
  cases h with
  | outEdge e' _ =>
      rw [halfEdgeTraceL_outEdge]
      by_cases heq : e' = e
      · subst heq; rw [edgeH1RepMap_def]; simpa using congrArg Prod.fst htr0
      · simp [heq]
  | inEdge e' _ =>
      rw [halfEdgeTraceL_inEdge]
      by_cases heq : e' = e
      · subst heq; rw [edgeH1RepMap_def]; simpa using congrArg Prod.snd htr0
      · simp [heq]
  | ray r _ => exact r.elim

private lemma mem_formDomainSubmodule_single_dirichletSineW1p [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (e : BEdge) (n : ℕ+) :
    PiLp.single 2 e (dirichletSineW1p (G.edgeLen_pos e) n) ∈ G.formDomainSubmodule Set.univ := by
  rw [G.mem_formDomainSubmodule_iff]
  refine ⟨fun v h₁ h₂ ↦ ?_, fun v _ h ↦ ?_⟩
  · rw [halfEdgeTraceL_single_dirichletSineW1p_eq_zero G e n v h₁,
      halfEdgeTraceL_single_dirichletSineW1p_eq_zero G e n v h₂]
  · exact halfEdgeTraceL_single_dirichletSineW1p_eq_zero G e n v h

/-- Embed the `n`-th 1D Dirichlet sine mode on bounded edge `e` (and `0` on all other edges
`e' ≠ e`) into the pure-Dirichlet graph form domain `G.FormDomain Set.univ`. -/
noncomputable def dirichletEdgeMode (G : MetricGraph V BEdge Empty) (e : BEdge) (n : ℕ+) :
    G.FormDomain Set.univ := by
  classical
  exact ⟨PiLp.single 2 e (dirichletSineW1p (G.edgeLen_pos e) n),
    mem_formDomainSubmodule_single_dirichletSineW1p G e n⟩

lemma dirichletEdgeMode_def [DecidableEq BEdge] (G : MetricGraph V BEdge Empty)
    (e : BEdge) (n : ℕ+) :
    (dirichletEdgeMode G e n : G.GraphH1) =
      PiLp.single 2 e (dirichletSineW1p (G.edgeLen_pos e) n) := by
  classical
  rw [dirichletEdgeMode]; dsimp only; convert rfl

lemma toL2_dirichletEdgeMode_same (G : MetricGraph V BEdge Empty) (e : BEdge) (n : ℕ+) :
    FormDomain.toL2 (dirichletEdgeMode G e n) e =
      TauCeti.W1p.value (dirichletSineW1p (G.edgeLen_pos e) n) := by
  classical
  rw [FormDomain.toL2_apply, dirichletEdgeMode_def]; simp

lemma toL2_dirichletEdgeMode_of_ne (G : MetricGraph V BEdge Empty) {e e' : BEdge} (hne : e' ≠ e)
    (n : ℕ+) :
    FormDomain.toL2 (dirichletEdgeMode G e n) e' = 0 := by
  classical
  rw [FormDomain.toL2_apply, dirichletEdgeMode_def]; simp [hne]

lemma toDerivL2_dirichletEdgeMode_same (G : MetricGraph V BEdge Empty) (e : BEdge) (n : ℕ+) :
    FormDomain.toDerivL2 (dirichletEdgeMode G e n) e =
      TauCeti.W1p.gradient (dirichletSineW1p (G.edgeLen_pos e) n) := by
  classical
  rw [FormDomain.toDerivL2_apply, dirichletEdgeMode_def]; simp

lemma toDerivL2_dirichletEdgeMode_of_ne (G : MetricGraph V BEdge Empty) {e e' : BEdge}
    (hne : e' ≠ e) (n : ℕ+) :
    FormDomain.toDerivL2 (dirichletEdgeMode G e n) e' = 0 := by
  classical
  rw [FormDomain.toDerivL2_apply, dirichletEdgeMode_def]; simp [hne]

private lemma edge_mem_w1p0Submodule_of_mem_formDomain_univ (G : MetricGraph V BEdge Empty)
    (w : G.FormDomain Set.univ) (e : BEdge) :
    w.val e ∈ TauCeti.w1p0Submodule volume ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩ 2 := by
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num)
    (G.edgeLen_pos e), TauCeti.W1p.intervalTraceL_apply]
  have hmem := G.mem_formDomainSubmodule_iff.mp w.property
  have h0 := hmem.2 (G.src e) (Set.mem_univ _) (.outEdge e rfl)
  have h1 := hmem.2 (G.tgt e) (Set.mem_univ _) (.inEdge e rfl)
  rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def] at h0
  rw [halfEdgeTraceL_inEdge, edgeH1RepMap_def] at h1
  exact Prod.ext h0 h1

private noncomputable def prodPnatLeEquiv (f : BEdge → ℕ) :
    ({p : BEdge × ℕ+ | (p.2 : ℕ) ≤ f p.1} : Set (BEdge × ℕ+)) ≃ (e : BEdge) × Fin (f e) where
  toFun p := ⟨p.val.1, ⟨(p.val.2 : ℕ) - 1, by
    have hp : 1 ≤ (p.val.2 : ℕ) := p.val.2.pos; have hle : (p.val.2 : ℕ) ≤ f p.val.1 :=
        p.property; omega⟩⟩
  invFun q := ⟨(q.1, ⟨q.2.val + 1, Nat.succ_pos q.2.val⟩), q.2.isLt⟩
  left_inv := fun ⟨⟨e, n⟩, _⟩ ↦ by
    apply Subtype.ext; exact Prod.ext rfl (Subtype.ext (Nat.sub_add_cancel n.pos))
  right_inv := fun ⟨e, ⟨i, hi⟩⟩ ↦ by simp

private lemma dirichletEdgeEigval_le_iff {L K : ℝ} (hL : 0 < L) (hK : 0 ≤ K) (n : ℕ+) :
    ((n : ℝ) * Real.pi / L) ^ 2 ≤ K ^ 2 ↔ (n : ℕ) ≤ Nat.floor (K * L / Real.pi) := by
  have hpos_lhs : 0 ≤ (n : ℝ) * Real.pi / L := by positivity
  rw [sq_le_sq, abs_of_nonneg hpos_lhs, abs_of_nonneg hK, div_le_iff₀ hL,
    show ((n : ℝ) * Real.pi ≤ K * L ↔ (n : ℝ) ≤ K * L / Real.pi) from
      (le_div_iff₀ Real.pi_pos).symm]
  exact (Nat.le_floor_iff (by positivity)).symm

private lemma dirichletEdgeEigval_lt_iff {L K : ℝ} (hL : 0 < L) (hK : 0 ≤ K) (n : ℕ+) :
    ((n : ℝ) * Real.pi / L) ^ 2 < K ^ 2 ↔ (n : ℕ) < Nat.ceil (K * L / Real.pi) := by
  have hpos_lhs : 0 ≤ (n : ℝ) * Real.pi / L := by positivity
  rw [sq_lt_sq, abs_of_nonneg hpos_lhs, abs_of_nonneg hK, div_lt_iff₀ hL,
    show ((n : ℝ) * Real.pi < K * L ↔ (n : ℝ) < K * L / Real.pi) from
      (lt_div_iff₀ Real.pi_pos).symm]
  exact Nat.lt_ceil.symm

private lemma finite_setOf_dirichletEdgeEigval_le [Finite BEdge]
    (G : MetricGraph V BEdge Empty) (R : ℝ) :
    {p : BEdge × ℕ+ | ((p.2 : ℝ) * Real.pi / G.edgeLen p.1) ^ 2 ≤ R}.Finite := by
  cases nonempty_fintype BEdge
  by_cases hR : R < 0
  · exact Set.finite_empty.subset fun p (hp : ((p.2 : ℝ) * Real.pi / G.edgeLen p.1) ^ 2 ≤ R) ↦
      by linarith [sq_nonneg ((p.2 : ℝ) * Real.pi / G.edgeLen p.1)]
  · push Not at hR
    let K : ℝ := Real.sqrt R
    have hKsq : K ^ 2 = R := Real.sq_sqrt hR
    have heq : {p : BEdge × ℕ+ | ((p.2 : ℝ) * Real.pi / G.edgeLen p.1) ^ 2 ≤ R} =
        {p : BEdge × ℕ+ | (p.2 : ℕ) ≤ Nat.floor (K * G.edgeLen p.1 / Real.pi)} := by
      ext p
      rw [← hKsq]
      exact dirichletEdgeEigval_le_iff (G.edgeLen_pos p.1) (Real.sqrt_nonneg R) p.2
    rw [heq]
    have : Finite {p : BEdge × ℕ+ | (p.2 : ℕ) ≤ Nat.floor (K * G.edgeLen p.1 / Real.pi)} :=
      Finite.of_equiv _ (prodPnatLeEquiv (fun e ↦ Nat.floor (K * G.edgeLen e / Real.pi))).symm
    exact Set.toFinite _

section FintypeEdgewise

variable [Fintype BEdge]

private lemma inner_toL2_dirichletEdgeMode_left (G : MetricGraph V BEdge Empty) (e : BEdge)
    (n : ℕ+) (f : G.GraphL2) :
    ⟪FormDomain.toL2 (dirichletEdgeMode G e n), f⟫_ℝ =
      ⟪TauCeti.W1p.value (dirichletSineW1p (G.edgeLen_pos e) n), f e⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single e]
  · rw [toL2_dirichletEdgeMode_same]
  · intro e' _ hne; rw [toL2_dirichletEdgeMode_of_ne G hne n, inner_zero_left]
  · intro he; exact (he (Finset.mem_univ e)).elim

private lemma inner_toDerivL2_dirichletEdgeMode_left (G : MetricGraph V BEdge Empty) (e : BEdge)
    (n : ℕ+) (f : G.GraphL2) :
    ⟪FormDomain.toDerivL2 (dirichletEdgeMode G e n), f⟫_ℝ =
      ⟪TauCeti.W1p.gradient (dirichletSineW1p (G.edgeLen_pos e) n), f e⟫_ℝ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single e]
  · rw [toDerivL2_dirichletEdgeMode_same]
  · intro e' _ hne; rw [toDerivL2_dirichletEdgeMode_of_ne G hne n, inner_zero_left]
  · intro he; exact (he (Finset.mem_univ e)).elim

/-- Complete `(BEdge × ℕ+)`-indexed orthonormal Dirichlet sine Hilbert basis on `G.GraphL2`. -/
noncomputable def dirichletGraphHilbertBasis (G : MetricGraph V BEdge Empty) :
    HilbertBasis (BEdge × ℕ+) ℝ G.GraphL2 :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun p ↦ FormDomain.toL2 (dirichletEdgeMode G p.1 p.2))
    (by
      classical
      rw [orthonormal_iff_ite]; rintro ⟨e₁, m⟩ ⟨e₂, n⟩
      rw [inner_toL2_dirichletEdgeMode_left]
      by_cases he : e₁ = e₂
      · subst he; rw [toL2_dirichletEdgeMode_same, inner_value_dirichletSineW1p]
        by_cases hmn : m = n
        · subst hmn; simp
        · simp [hmn]
      · rw [toL2_dirichletEdgeMode_of_ne G he n, inner_zero_right]; simp [he])
    (by
      rw [Submodule.eq_bot_iff]; intro f hf; apply PiLp.ext; intro e
      have hrepr : (dirichletSineHilbertBasis (G.edgeLen_pos e)).repr (f e) = 0 := by
        ext n; rw [HilbertBasis.repr_apply_apply, FunLike.coe_zero, Pi.zero_apply]
        have hin := (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨(e, n), rfl⟩)
        rwa [inner_toL2_dirichletEdgeMode_left, ← dirichletSineHilbertBasis_apply] at hin
      exact (dirichletSineHilbertBasis (G.edgeLen_pos e)).repr.map_eq_zero_iff.mp hrepr)

@[simp, grind =]
lemma dirichletGraphHilbertBasis_apply (G : MetricGraph V BEdge Empty) (p : BEdge × ℕ+) :
    dirichletGraphHilbertBasis G p = FormDomain.toL2 (dirichletEdgeMode G p.1 p.2) := by
  rw [dirichletGraphHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- **Edgewise Dirichlet eigenfunction identity**: every edge mode `dirichletEdgeMode G e n`
is a variational eigenfunction of `G.schrodingerForm Set.univ 0 0` with eigenvalue
`((n : ℝ) * Real.pi / G.edgeLen e) ^ 2`. -/
theorem schrodingerForm_dirichletEdgeMode [Finite V] (G : MetricGraph V BEdge Empty)
    (e : BEdge) (n : ℕ+) (w : G.FormDomain Set.univ) :
    G.schrodingerForm Set.univ 0 0 (dirichletEdgeMode G e n) w =
      ((n : ℝ) * Real.pi / G.edgeLen e) ^ 2 *
        ⟪FormDomain.toL2 (dirichletEdgeMode G e n), FormDomain.toL2 w⟫_ℝ := by
  rw [schrodingerForm_zero_apply, inner_toDerivL2_dirichletEdgeMode_left,
    inner_toL2_dirichletEdgeMode_left, FormDomain.toDerivL2_apply, FormDomain.toL2_apply]
  exact inner_gradient_dirichletSineW1p_eq (G.edgeLen_pos e) n
    (edge_mem_w1p0Submodule_of_mem_formDomain_univ G w e)

private lemma ncard_prod_pnat_le_eq (f : BEdge → ℕ) :
    {p : BEdge × ℕ+ | (p.2 : ℕ) ≤ f p.1}.ncard = ∑ e : BEdge, f e := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (prodPnatLeEquiv f),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]

private lemma ncard_prod_pnat_lt_eq (g : BEdge → ℕ) :
    {p : BEdge × ℕ+ | (p.2 : ℕ) < g p.1}.ncard = ∑ e : BEdge, (g e - 1) := by
  have heq : {p : BEdge × ℕ+ | (p.2 : ℕ) < g p.1} = {p : BEdge × ℕ+ | (p.2 : ℕ) ≤ g p.1 - 1} := by
    ext ⟨e, n⟩; have hn := n.pos; change (n : ℕ) < g e ↔ (n : ℕ) ≤ g e - 1; omega
  rw [heq]; exact ncard_prod_pnat_le_eq (fun e ↦ g e - 1)

private lemma dirichlet_counting_bundle [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {K : ℝ} (hK : 0 ≤ K) :
    ({k : ℕ | G.schrodingerEigval Set.univ 0 0 k ≤ K ^ 2}.ncard =
      ∑ e : BEdge, Nat.floor (K * G.edgeLen e / Real.pi)) ∧
    ({k : ℕ | G.schrodingerEigval Set.univ 0 0 k < K ^ 2}.ncard =
      ∑ e : BEdge, (Nat.ceil (K * G.edgeLen e / Real.pi) - 1)) ∧
    (∀ k : ℕ, G.schrodingerEigval Set.univ 0 0 k ≤ K ^ 2 ↔
      k < ∑ e : BEdge, Nat.floor (K * G.edgeLen e / Real.pi)) ∧
    (∀ k : ℕ, G.schrodingerEigval Set.univ 0 0 k < K ^ 2 ↔
      k < ∑ e : BEdge, (Nat.ceil (K * G.edgeLen e / Real.pi) - 1)) := by
  let b := dirichletGraphHilbertBasis G
  let φ : BEdge × ℕ+ → G.FormDomain Set.univ := fun p ↦ dirichletEdgeMode G p.1 p.2
  let μ : BEdge × ℕ+ → ℝ := fun p ↦ ((p.2 : ℝ) * Real.pi / G.edgeLen p.1) ^ 2
  have hJ : ∀ p, FormDomain.toL2 (φ p) = b p := fun p ↦ (dirichletGraphHilbertBasis_apply G p).symm
  have heig : ∀ p w, G.schrodingerForm Set.univ 0 0 (φ p) w =
      μ p * ⟪FormDomain.toL2 (φ p), FormDomain.toL2 w⟫_ℝ :=
    fun p w ↦ G.schrodingerForm_dirichletEdgeMode p.1 p.2 w
  have hfin := finite_setOf_dirichletEdgeEigval_le G
  have hle_ncard : {p : BEdge × ℕ+ | μ p ≤ K ^ 2}.ncard =
      ∑ e : BEdge, Nat.floor (K * G.edgeLen e / Real.pi) := by
    rw [show {p : BEdge × ℕ+ | μ p ≤ K ^ 2} =
        {p : BEdge × ℕ+ | (p.2 : ℕ) ≤ Nat.floor (K * G.edgeLen p.1 / Real.pi)} from by
      ext p; exact dirichletEdgeEigval_le_iff (G.edgeLen_pos p.1) hK p.2]
    exact ncard_prod_pnat_le_eq fun e ↦ Nat.floor (K * G.edgeLen e / Real.pi)
  have hlt_ncard : {p : BEdge × ℕ+ | μ p < K ^ 2}.ncard =
      ∑ e : BEdge, (Nat.ceil (K * G.edgeLen e / Real.pi) - 1) := by
    rw [show {p : BEdge × ℕ+ | μ p < K ^ 2} =
        {p : BEdge × ℕ+ | (p.2 : ℕ) < Nat.ceil (K * G.edgeLen p.1 / Real.pi)} from by
      ext p; exact dirichletEdgeEigval_lt_iff (G.edgeLen_pos p.1) hK p.2]
    exact ncard_prod_pnat_lt_eq fun e ↦ Nat.ceil (K * G.edgeLen e / Real.pi)
  refine ⟨?_, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [G.ncard_schrodingerEigval_le_eq Set.univ b φ μ hJ heig hfin (K ^ 2), hle_ncard]
  · rw [G.ncard_schrodingerEigval_lt_eq Set.univ b φ μ hJ heig hfin (K ^ 2), hlt_ncard]
  · rw [G.schrodingerEigval_le_iff_lt_ncard Set.univ b φ μ hJ heig hfin k (K ^ 2), hle_ncard]
  · rw [G.schrodingerEigval_lt_iff_lt_ncard Set.univ b φ μ hJ heig hfin k (K ^ 2), hlt_ncard]

/-- **Exact Dirichlet spectral counting formula (`≤ K ^ 2`)**: on any compact rayless metric
multigraph `G` with `[Finite V] [Fintype BEdge] [Nonempty BEdge]` and every `K ≥ 0`,
`{k : ℕ | G.schrodingerEigval Set.univ 0 0 k ≤ K ^ 2}.ncard =
  ∑ e : BEdge, Nat.floor (K * G.edgeLen e / Real.pi)`. -/
theorem ncard_dirichlet_schrodingerEigval_le [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {K : ℝ} (hK : 0 ≤ K) :
    {k : ℕ | G.schrodingerEigval Set.univ 0 0 k ≤ K ^ 2}.ncard =
      ∑ e : BEdge, Nat.floor (K * G.edgeLen e / Real.pi) :=
  (dirichlet_counting_bundle G hK).1

/-- **Exact strict Dirichlet spectral counting formula (`< K ^ 2`)**: on any compact rayless
metric multigraph `G` with `[Finite V] [Fintype BEdge] [Nonempty BEdge]` and every `K ≥ 0`,
`{k : ℕ | G.schrodingerEigval Set.univ 0 0 k < K ^ 2}.ncard =
  ∑ e : BEdge, (Nat.ceil (K * G.edgeLen e / Real.pi) - 1)`. -/
theorem ncard_dirichlet_schrodingerEigval_lt [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {K : ℝ} (hK : 0 ≤ K) :
    {k : ℕ | G.schrodingerEigval Set.univ 0 0 k < K ^ 2}.ncard =
      ∑ e : BEdge, (Nat.ceil (K * G.edgeLen e / Real.pi) - 1) :=
  (dirichlet_counting_bundle G hK).2.1

/-- Threshold characterization for Dirichlet eigenvalues (`≤ K ^ 2`, `K ≥ 0`). -/
theorem dirichlet_schrodingerEigval_le_iff [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    G.schrodingerEigval Set.univ 0 0 k ≤ K ^ 2 ↔
      k < ∑ e : BEdge, Nat.floor (K * G.edgeLen e / Real.pi) :=
  (dirichlet_counting_bundle G hK).2.2.1 k

/-- Strict threshold characterization for Dirichlet eigenvalues (`< K ^ 2`, `K ≥ 0`). -/
theorem dirichlet_schrodingerEigval_lt_iff [Finite V] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    G.schrodingerEigval Set.univ 0 0 k < K ^ 2 ↔
      k < ∑ e : BEdge, (Nat.ceil (K * G.edgeLen e / Real.pi) - 1) :=
  (dirichlet_counting_bundle G hK).2.2.2 k

/-- Exact Dirichlet eigenvalue computation on `segmentGraph L hL` (`L > 0`):
`(segmentGraph L hL).schrodingerEigval Set.univ 0 0 k = ((k + 1 : ℝ) * Real.pi / L) ^ 2`. -/
theorem segmentGraph_dirichlet_schrodingerEigval_eq_div (L : ℝ) (hL : 0 < L) (k : ℕ) :
    (segmentGraph L hL).schrodingerEigval Set.univ 0 0 k = ((k + 1 : ℝ) * Real.pi / L) ^ 2 := by
  let G := segmentGraph L hL
  let K : ℝ := (k + 1 : ℝ) * Real.pi / L
  have hK : 0 ≤ K := by positivity
  have hKL : K * L / Real.pi = ((k + 1 : ℕ) : ℝ) := by
    dsimp only [K]; push_cast; field_simp [hL.ne', Real.pi_ne_zero]
  have hle : G.schrodingerEigval Set.univ 0 0 k ≤ K ^ 2 := by
    rw [G.dirichlet_schrodingerEigval_le_iff hK k, Fintype.sum_unique]
    change k < Nat.floor (K * G.edgeLen () / Real.pi)
    rw [show G.edgeLen () = L from segmentGraph_edgeLen L hL (), hKL, Nat.floor_natCast]
    exact Nat.lt_succ_self k
  have hnlt : ¬ G.schrodingerEigval Set.univ 0 0 k < K ^ 2 := by
    rw [G.dirichlet_schrodingerEigval_lt_iff hK k, Fintype.sum_unique]
    change ¬ k < Nat.ceil (K * G.edgeLen () / Real.pi) - 1
    rw [show G.edgeLen () = L from segmentGraph_edgeLen L hL (), hKL, Nat.ceil_natCast,
      Nat.add_sub_cancel]
    exact lt_irrefl k
  exact le_antisymm hle (not_lt.mp hnlt)

/-- Concrete Dirichlet spectrum witness on `segmentGraph 1 zero_lt_one`:
`(segmentGraph 1 zero_lt_one).schrodingerEigval Set.univ 0 0 k = ((k + 1 : ℝ) * Real.pi) ^ 2`. -/
theorem segmentGraph_dirichlet_schrodingerEigval_eq (k : ℕ) :
    (segmentGraph 1 zero_lt_one).schrodingerEigval Set.univ 0 0 k =
      ((k + 1 : ℝ) * Real.pi) ^ 2 := by
  simpa using segmentGraph_dirichlet_schrodingerEigval_eq_div 1 zero_lt_one k

end FintypeEdgewise

end EdgewiseDirichletSpectrum

end MetricGraph
