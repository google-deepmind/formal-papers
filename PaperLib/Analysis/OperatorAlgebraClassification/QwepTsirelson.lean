module

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.OperatorAlgebraClassification.QwepLiftHelper
import PaperLib.Analysis.OperatorAlgebraClassification.QwepMinimaxHelper
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.HilbertSum

/-!
# Kirchberg's QWEP Conjecture Implies Tsirelson's Problem

This module proves that Kirchberg's QWEP conjecture implies a positive solution to Tsirelson's
problem: for all finite question and answer alphabets `X, Y, A, B`,
`ApproxTensorCorrelations X Y A B = CommutingOperatorCorrelations X Y A B`.

## Main declarations
* `CStarAlgebra.approxTensorCorrelations_subset_commutingOperatorCorrelations`:
  $C_{qa}(X, Y, A, B) \subseteq C_{qc}(X, Y, A, B)$.
* `CStarAlgebra.tsirelsonProblem_of_kirchbergQWEPConjecture`: Kirchberg's QWEP conjecture implies
  Tsirelson's problem.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology
open Filter TopologicalSpace

namespace CStarAlgebra

private abbrev Espace (d : ℕ) := EuclideanSpace ℂ (Fin d)

private abbrev EndE (d : ℕ) := Espace d →L[ℂ] Espace d

/-! ### Section 1: $C_{qa} \subseteq C_{qc}$ via Sequential GNS Limit -/

section ApproxSubsetCommuting

private lemma mem_commutingOperatorCorrelations_of_state
    {B X Y A C : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [Fintype A] [Fintype C] (ω : B →ₚ[ℂ] ℂ) (hω1 : ω 1 = 1) (e : X → A → B) (f : Y → C → B)
    (he_proj : ∀ x a, IsStarProjection (e x a))
    (he_orth : ∀ x a₁ a₂, a₁ ≠ a₂ → e x a₁ * e x a₂ = 0) (he_sum : ∀ x, ∑ a : A, e x a = 1)
    (hf_proj : ∀ y c, IsStarProjection (f y c))
    (hf_orth : ∀ y c₁ c₂, c₁ ≠ c₂ → f y c₁ * f y c₂ = 0) (hf_sum : ∀ y, ∑ c : C, f y c = 1)
    (hcomm : ∀ x y a c, e x a * f y c = f y c * e x a) :
    (fun x y a c ↦ (ω (e x a * f y c)).re) ∈ CommutingOperatorCorrelations X Y A C := by
  let π := ω.gnsStarAlgHom
  have hpvm {Z D : Type} [Fintype D] (g : Z → D → B) (h1 : ∀ z d, IsStarProjection (g z d))
      (h2 : ∀ z d₁ d₂, d₁ ≠ d₂ → g z d₁ * g z d₂ = 0) (h3 : ∀ z, ∑ d : D, g z d = 1) :
      IsCompletePVMSystem ω.GNS (fun z d ↦ π (g z d)) :=
    ⟨fun z d ↦ ⟨by change π (g z d) * π (g z d) = _; rw [← map_mul, (h1 z d).isIdempotentElem.eq],
       by change star (π (g z d)) = _; rw [← map_star, (h1 z d).isSelfAdjoint.star_eq]⟩,
     fun z d₁ d₂ hne ↦ by rw [← map_mul, h2 z d₁ d₂ hne, map_zero],
     fun z ↦ by rw [← map_sum, h3 z, map_one]⟩
  exact ⟨ω.GNS, inferInstance, inferInstance, inferInstance,
    fun x a ↦ π (e x a), fun y c ↦ π (f y c), ω.gnsVector,
    hpvm e he_proj he_orth he_sum, hpvm f hf_proj hf_orth hf_sum,
    fun x y a c ↦ by rw [← map_mul, ← map_mul, hcomm x y a c],
    ω.norm_gnsVector hω1, by ext x y a c; rw [pvmCorrelationTable_apply, ← map_mul]; simp [π]⟩

/-- For finite alphabets `X, Y, A, B`, every approximate finite-dimensional tensor correlation is a
commuting-operator correlation: $C_{qa}(X, Y, A, B) \subseteq C_{qc}(X, Y, A, B)$. -/
theorem approxTensorCorrelations_subset_commutingOperatorCorrelations
    (X Y A B : Type) [Finite X] [Finite Y] [Fintype A] [Fintype B] :
    ApproxTensorCorrelations X Y A B ⊆ CommutingOperatorCorrelations X Y A B := by
  classical
  intro p hp
  rw [approxTensorCorrelations_def, mem_closure_iff_seq_limit] at hp
  obtain ⟨u, hu_mem, hu_tend⟩ := hp
  choose H hng hips hcs E F ξ hE hF hcomm hξ hu_eq using fun n ↦
    finiteTensorCorrelations_subset_commutingOperatorCorrelations X Y A B (hu_mem n)
  let Hsum : Type := lp (fun n : ℕ ↦ H n) 2
  have hE_norm (x : X) (a : A) (n : ℕ) : ‖E n x a‖ ≤ 1 := ((hE n).1 x a).norm_le
  have hF_norm (y : Y) (b : B) (n : ℕ) : ‖F n y b‖ ≤ 1 := ((hF n).1 y b).norm_le
  let Esum : X → A → Hsum →L[ℂ] Hsum :=
    fun x a ↦ lp.mapCLM 2 (fun n ↦ E n x a) zero_le_one (hE_norm x a)
  let Fsum : Y → B → Hsum →L[ℂ] Hsum :=
    fun y b ↦ lp.mapCLM 2 (fun n ↦ F n y b) zero_le_one (hF_norm y b)
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h2pos : (0 : ℝ≥0∞) < 2 := by norm_num
  have hlim_ex (T : Hsum →L[ℂ] Hsum) :
      ∃ z : ℂ, Tendsto (fun n ↦ ⟪lp.single 2 n (ξ n), T (lp.single 2 n (ξ n))⟫_ℂ)
        (𝒰 : Filter ℕ) (𝓝 z) := by
    let φ : ℕ → ℂ := fun n ↦ ⟪lp.single 2 n (ξ n), T (lp.single 2 n (ξ n))⟫_ℂ
    have hmem : Metric.closedBall (0 : ℂ) ‖T‖ ∈ 𝒰.map φ := by
      refine Ultrafilter.mem_map.mpr (Eventually.of_forall fun n ↦ ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖φ n‖ ≤ ‖lp.single 2 n (ξ n)‖ * (‖T‖ * ‖lp.single 2 n (ξ n)‖) :=
            (norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))
        _ = ‖T‖ := by simp [lp.norm_single h2pos, hξ n]
    obtain ⟨z, -, hz⟩ := (isCompact_closedBall (0 : ℂ) ‖T‖).ultrafilter_le_nhds _
      (le_principal_iff.mpr hmem)
    exact ⟨z, by rwa [Ultrafilter.coe_map] at hz⟩
  choose ωFun hω_lim using hlim_ex
  let ω : (Hsum →L[ℂ] Hsum) →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    ⟨⟨ωFun, fun S T ↦ tendsto_nhds_unique (hω_lim (S + T)) (by
      simpa [add_apply, inner_add_right] using (hω_lim S).add (hω_lim T))⟩,
     fun c T ↦ tendsto_nhds_unique (hω_lim (c • T)) (by
      simpa [smul_apply, inner_smul_right] using (hω_lim T).const_mul c)⟩
    fun T hT ↦ by
      have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
      have hcl : IsClosed {z : ℂ | 0 ≤ z} := by
        rw [show {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | 0 = z.im} by
          ext z; simp [Complex.nonneg_iff]]
        exact (isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_eq continuous_const Complex.continuous_im)
      exact hcl.mem_of_tendsto (hω_lim T) (Eventually.of_forall fun n ↦ hpos.inner_nonneg_right _)
  have hω1 : ω 1 = 1 := tendsto_nhds_unique (hω_lim 1) (by
    rw [show (fun n : ℕ ↦ ⟪lp.single 2 n (ξ n),
        (1 : Hsum →L[ℂ] Hsum) (lp.single 2 n (ξ n))⟫_ℂ) = fun _ ↦ (1 : ℂ) by
      ext n; rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, lp.norm_single h2pos, hξ n]; simp]
    exact tendsto_const_nhds)
  have hlp_sum {ι : Type} (s : Finset ι) (g : ι → Hsum) (n : ℕ) :
      (∑ i ∈ s, g i) n = ∑ i ∈ s, g i n :=
    Finset.induction_on s (by simp) fun a t hat ih ↦ by
      rw [Finset.sum_insert hat, Finset.sum_insert hat, FunLike.coe_add, Pi.add_apply, ih]
  have hmap_pvm {Z C : Type} [Fintype C] (P : (n : ℕ) → Z → C → H n →L[ℂ] H n)
      (hP : ∀ n, IsCompletePVMSystem (H n) (P n)) (hPn : ∀ z c n, ‖P n z c‖ ≤ 1) :
      IsCompletePVMSystem Hsum (fun z c ↦ lp.mapCLM 2 (fun n ↦ P n z c) zero_le_one (hPn z c)) := by
    refine ⟨fun z c ↦ ⟨?_, ?_⟩, fun z c₁ c₂ hne ↦ ?_, fun z ↦ ?_⟩
    · change lp.mapCLM 2 (fun n ↦ P n z c) zero_le_one (hPn z c) * _ = _
      ext v n; change P n z c (P n z c (v n)) = P n z c (v n)
      exact congr($(((hP n).1 z c).isIdempotentElem.eq) (v n))
    · change star (lp.mapCLM 2 (fun n ↦ P n z c) zero_le_one (hPn z c)) = _
      rw [ContinuousLinearMap.star_eq_adjoint,
        lp.adjoint_mapCLM _ zero_le_one _ zero_le_one (fun n ↦ by
          rw [LinearIsometryEquiv.norm_map]; exact hPn z c n)]
      ext v n; simp [← ContinuousLinearMap.star_eq_adjoint, ((hP n).1 z c).isSelfAdjoint.star_eq]
    · ext v n; change P n z c₁ (P n z c₂ (v n)) = 0
      simpa using congr($((hP n).2.1 z c₁ c₂ hne) (v n))
    · ext v n; change (∑ c : C, lp.mapCLM 2 (fun n ↦ P n z c) zero_le_one (hPn z c)) v n = v n
      rw [sum_apply, hlp_sum]; change ∑ c : C, P n z c (v n) = v n
      rw [← sum_apply, (hP n).2.2 z, one_apply_eq_self]
  have hEsum_pvm := hmap_pvm E hE hE_norm
  have hFsum_pvm := hmap_pvm F hF hF_norm
  have hcomm_sum (x : X) (y : Y) (a : A) (b : B) : Esum x a * Fsum y b = Fsum y b * Esum x a := by
    ext v n; change E n x a (F n y b (v n)) = F n y b (E n x a (v n))
    exact congr($(hcomm n x y a b) (v n))
  have hp_eq : p = fun x y a b ↦ (ω (Esum x a * Fsum y b)).re := by
    ext x y a b
    have hre_lim : Tendsto (fun n ↦ (⟪lp.single 2 n (ξ n),
        (Esum x a * Fsum y b) (lp.single 2 n (ξ n))⟫_ℂ).re) (𝒰 : Filter ℕ)
        (𝓝 (ω (Esum x a * Fsum y b)).re) :=
      (Complex.continuous_re.tendsto _).comp (hω_lim (Esum x a * Fsum y b))
    have hpt (n : ℕ) : (⟪lp.single 2 n (ξ n),
        (Esum x a * Fsum y b) (lp.single 2 n (ξ n))⟫_ℂ).re = u n x y a b := by
      rw [hu_eq n, pvmCorrelationTable_apply]; congr 1
      have hsingle : (Esum x a * Fsum y b) (lp.single 2 n (ξ n)) =
          lp.single 2 n ((E n x a * F n y b) (ξ n)) := by
        ext m; by_cases hm : m = n
        · subst hm; change E m x a (F m y b (lp.single 2 m (ξ m) m)) = _
          simp [lp.single_apply, mul_apply_eq_comp]
        · change E m x a (F m y b (lp.single 2 n (ξ n) m)) = _; simp [lp.single_apply, hm]
      rw [hsingle, lp.inner_eq_tsum, tsum_eq_single n]
      · simp [lp.single_apply]
      · intro m hm; simp [lp.single_apply, hm]
    have hu_coord : Tendsto (fun n ↦ u n x y a b) (𝒰 : Filter ℕ) (𝓝 (p x y a b)) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
        (tendsto_pi_nhds.mp hu_tend x) y) a) b).mono_left (Ultrafilter.of_le atTop)
    simp_rw [hpt] at hre_lim; exact tendsto_nhds_unique hu_coord hre_lim
  rw [hp_eq]
  exact mem_commutingOperatorCorrelations_of_state ω hω1 Esum Fsum
    hEsum_pvm.1 hEsum_pvm.2.1 hEsum_pvm.2.2 hFsum_pvm.1 hFsum_pvm.2.1 hFsum_pvm.2.2 hcomm_sum

end ApproxSubsetCommuting

/-! ### Section 2: Finite-Dimensional Purification and Simultaneous Naimark PVM Dilation -/

section PurificationAndNaimark

private lemma piLp_sum_apply {ι κ : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℂ κ) (k : κ) : (∑ i ∈ s, g i) k = ∑ i ∈ s, (g i) k := by
  classical
  exact Finset.induction_on s (by simp) fun a t hat ih ↦ by
    rw [Finset.sum_insert hat, Finset.sum_insert hat, PiLp.add_apply, ih]

private lemma eucl_eq_sum_single {d : ℕ} (w : Espace d) :
    w = ∑ i : Fin d, w i • (PiLp.single 2 i (1 : ℂ) : Espace d) := by
  ext j; rw [piLp_sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

private lemma trace_eq_sum_onb {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℂ (Espace d)) (X : EndE d) :
    (∑ i : Fin d, ⟪PiLp.single 2 i (1 : ℂ), X (PiLp.single 2 i (1 : ℂ))⟫_ℂ) =
      ∑ k : Fin d, ⟪b k, X (b k)⟫_ℂ := by
  let e : Fin d → Espace d := fun i ↦ PiLp.single 2 i (1 : ℂ)
  have hb_exp (k : Fin d) : b k = ∑ i : Fin d, ⟪e i, b k⟫_ℂ • e i := by
    ext j; simp [e, PiLp.inner_apply, Pi.single_apply]
  have h1 (k : Fin d) : ⟪b k, X (b k)⟫_ℂ =
      ∑ i : Fin d, ∑ j : Fin d, ⟪b k, e i⟫_ℂ * ⟪e j, b k⟫_ℂ * ⟪e i, X (e j)⟫_ℂ := by
    conv_lhs => rw [hb_exp k]
    rw [sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, inner_smul_right, inner_conj_symm]; ring
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
  have hsum_j (j : Fin d) :
      (∑ k : Fin d, ⟪b k, e i⟫_ℂ * ⟪e j, b k⟫_ℂ * ⟪e i, X (e j)⟫_ℂ) =
        ⟪e j, e i⟫_ℂ * ⟪e i, X (e j)⟫_ℂ := by
    rw [← Finset.sum_mul]; congr 1; conv_rhs => rw [(b.sum_repr' (e i)).symm]
    rw [inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right]
  simp_rw [hsum_j]; rw [Finset.sum_eq_single i]
  · simp [e]
  · intro j _ hji; simp [show ⟪e j, e i⟫_ℂ = 0 by simp [e, PiLp.inner_apply, hji]]
  · simp

private lemma nonneg_of_isSelfAdjoint_re_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (h : ∀ v : H, 0 ≤ (⟪v, A v⟫_ℂ).re) : 0 ≤ A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v; refine ⟨hA.isSymmetric.coe_re_inner_apply_self v, ?_⟩
  have heq : ⟪A v, v⟫_ℂ = ⟪v, A v⟫_ℂ := hA.isSymmetric v v
  rw [heq]; exact h v

private lemma re_inner_nonneg_of_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : 0 ≤ A) (v : H) : 0 ≤ (⟪v, A v⟫_ℂ).re := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  rw [ContinuousLinearMap.isPositive_iff_complex] at hpos
  have hv := (hpos v).2
  have heq : ⟪A v, v⟫_ℂ = ⟪v, A v⟫_ℂ := hA.isSelfAdjoint.isSymmetric v v
  rwa [heq] at hv

private lemma conjCLM_star {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂]
    (e_iso : G₁ ≃ₗᵢ[ℂ] G₂) (T : G₁ →L[ℂ] G₁) :
    star (e_iso.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        e_iso.symm.toLinearIsometry.toContinuousLinearMap) =
      e_iso.toLinearIsometry.toContinuousLinearMap ∘L star T ∘L
        e_iso.symm.toLinearIsometry.toContinuousLinearMap := by
  ext1 w; apply ext_inner_left ℂ; intro u
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change ⟪e_iso (T (e_iso.symm u)), w⟫_ℂ = ⟪u, e_iso ((star T) (e_iso.symm w))⟫_ℂ
  conv_lhs => rw [← e_iso.apply_symm_apply w]
  conv_rhs => rw [← e_iso.apply_symm_apply u]
  rw [e_iso.inner_map_map, e_iso.inner_map_map,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma conjCLM_nonneg {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂]
    (e_iso : G₁ ≃ₗᵢ[ℂ] G₂) {T : G₁ →L[ℂ] G₁} (hT : 0 ≤ T) :
    0 ≤ e_iso.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      e_iso.symm.toLinearIsometry.toContinuousLinearMap := by
  refine nonneg_of_isSelfAdjoint_re_inner
    (by rw [IsSelfAdjoint, conjCLM_star, hT.isSelfAdjoint.star_eq]) fun w ↦ ?_
  change 0 ≤ (⟪w, e_iso (T (e_iso.symm w))⟫_ℂ).re
  conv_rhs => rw [← e_iso.apply_symm_apply w]
  rw [e_iso.inner_map_map, e_iso.symm_apply_apply]
  exact re_inner_nonneg_of_nonneg hT _

private lemma conjCLM_mul {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂]
    (e_iso : G₁ ≃ₗᵢ[ℂ] G₂) (T₁ T₂ : G₁ →L[ℂ] G₁) :
    (e_iso.toLinearIsometry.toContinuousLinearMap ∘L T₁ ∘L
        e_iso.symm.toLinearIsometry.toContinuousLinearMap) *
      (e_iso.toLinearIsometry.toContinuousLinearMap ∘L T₂ ∘L
        e_iso.symm.toLinearIsometry.toContinuousLinearMap) =
      e_iso.toLinearIsometry.toContinuousLinearMap ∘L (T₁ * T₂) ∘L
        e_iso.symm.toLinearIsometry.toContinuousLinearMap := by
  ext1 w; simp [mul_apply_eq_comp]

/-- Inner purification step given an explicit orthonormal support family `(v, ν)` for `ρ_tilde`. -/
private lemma exists_finDim_povm_of_support {d d' : ℕ} {X Y A B : Type*}
    [Fintype A] [Fintype B] (A_op : X → A → EndE d) (hA_nn : ∀ x a, 0 ≤ A_op x a)
    (hA_sum : ∀ x, ∑ a : A, A_op x a = 1) (ρ_tilde : EndE d)
    (F_tilde : Y → B → EndE d) (hF_nn : ∀ y b, 0 ≤ F_tilde y b)
    (hF_sum : ∀ y, ∑ b : B, F_tilde y b = ρ_tilde)
    (v : Fin d' → Espace d) (hv_orth : Orthonormal ℂ v)
    (ν : Fin d' → ℝ) (hν_pos : ∀ i, 0 < ν i) (hν_sum : ∑ i : Fin d', ν i = 1)
    (hρ_v : ∀ i, ρ_tilde (v i) = (ν i : ℂ) • v i)
    (hF_span : ∀ y b i, ∑ j : Fin d', ⟪v j, F_tilde y b (v i)⟫_ℂ • v j = F_tilde y b (v i)) :
    ∃ (A' : X → A → EndE d') (B' : Y → B → EndE d')
      (η : EuclideanSpace ℂ (Fin d' × Fin d')),
      (∀ x a, 0 ≤ A' x a) ∧ (∀ x, ∑ a : A, A' x a = 1) ∧
      (∀ y b, 0 ≤ B' y b) ∧ (∀ y, ∑ b : B, B' y b = 1) ∧ ‖η‖ = 1 ∧
      ∀ x y a b,
        ⟪η, (tensorLeftCLM (dB := d') (A' x a) * tensorRightCLM (dA := d') (B' y b)) η⟫_ℂ =
        ∑ j : Fin d', ⟪v j, (A_op x a * F_tilde y b) (v j)⟫_ℂ := by
  classical
  let e' : Fin d' → Espace d' := fun i ↦ PiLp.single 2 i (1 : ℂ)
  let V : Espace d' →L[ℂ] Espace d := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ∑ i : Fin d', w i • v i
      map_add' := fun w₁ w₂ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl }
  have hV_single (i : Fin d') : V (e' i) = v i := by
    change ∑ j : Fin d', (e' i) j • v j = v i
    rw [Finset.sum_eq_single i]
    · simp [e']
    · intro j _ hji; simp [e', hji]
    · simp
  have hV_inner (u w : Espace d') : ⟪V u, V w⟫_ℂ = ⟪u, w⟫_ℂ := by
    change ⟪∑ i : Fin d', u i • v i, ∑ j : Fin d', w j • v j⟫_ℂ = _
    rw [sum_inner, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hv_orth.1 i]
      simp [RCLike.inner_apply, mul_comm]
    · intro j _ hji; rw [inner_smul_right, hv_orth.2 hji.symm, mul_zero]
    · simp
  have hV_adj_V : V.adjoint ∘L V = 1 := by
    ext1 u; apply ext_inner_left ℂ; intro w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self,
      hV_inner]
  let A' : X → A → EndE d' := fun x a ↦ V.adjoint ∘L A_op x a ∘L V
  let Dinv : EndE d' := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ (((Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) * w i
      map_add' := fun u w ↦ by ext i; simp [mul_add]
      map_smul' := fun c w ↦ by
        ext i; change (((Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) * (c * w i) =
          c * ((((Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) * w i); ring }
  have hDinv_inner (u w : Espace d') : ⟪Dinv u, w⟫_ℂ = ⟪u, Dinv w⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply]
    change w i * (starRingEnd ℂ) ((((Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) * u i) =
      ((((Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) * w i) * (starRingEnd ℂ) (u i)
    rw [map_mul, Complex.conj_ofReal]; ring
  have hDinv_e (i : Fin d') : Dinv (e' i) = (((Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) • e' i := by
    ext j; change (((Real.sqrt (ν j))⁻¹ : ℝ) : ℂ) * (e' i) j =
      (((Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) * (e' i) j
    by_cases hji : j = i
    · subst hji; rfl
    · simp [e', hji]
  let B_raw : Y → B → EndE d' := fun y b_o ↦ Dinv ∘L V.adjoint ∘L F_tilde y b_o ∘L V ∘L Dinv
  have hBraw_inner (y : Y) (b_o : B) (u w : Espace d') :
      ⟪u, B_raw y b_o w⟫_ℂ = ⟪V (Dinv u), F_tilde y b_o (V (Dinv w))⟫_ℂ := by
    change ⟪u, Dinv (V.adjoint (F_tilde y b_o (V (Dinv w))))⟫_ℂ = _
    rw [← hDinv_inner, ContinuousLinearMap.adjoint_inner_right V]
  have hBraw_sa (y : Y) (b_o : B) : IsSelfAdjoint (B_raw y b_o) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext1 w; apply ext_inner_left ℂ; intro u
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (B_raw y b_o u) w,
      hBraw_inner, hBraw_inner, ← inner_conj_symm, RingHomCompTriple.comp_apply, RingHom.id_apply]
    exact (hF_nn y b_o).isSelfAdjoint.isSymmetric _ _
  have hBraw_nn (y : Y) (b_o : B) : 0 ≤ B_raw y b_o :=
    nonneg_of_isSelfAdjoint_re_inner (hBraw_sa y b_o) fun u ↦ by
      rw [hBraw_inner]; exact re_inner_nonneg_of_nonneg (hF_nn y b_o) _
  have hBraw_sum (y : Y) : ∑ b_o : B, B_raw y b_o = 1 := by
    have hbasis (i : Fin d') : (∑ b_o : B, B_raw y b_o) (e' i) = e' i := by
      rw [sum_apply]
      calc ∑ b_o : B, Dinv (V.adjoint (F_tilde y b_o (V (Dinv (e' i)))))
        _ = Dinv (V.adjoint ((∑ b_o : B, F_tilde y b_o) (V (Dinv (e' i))))) := by
            simp only [← map_sum, ← sum_apply]
        _ = Dinv (V.adjoint (ρ_tilde (V ((((Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) • e' i)))) := by
            rw [hF_sum y, hDinv_e i]
        _ = (((Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) • Dinv (V.adjoint (ρ_tilde (v i))) := by
            simp only [map_smul, hV_single]
        _ = (((Real.sqrt (ν i))⁻¹ * ν i : ℝ) : ℂ) • Dinv (V.adjoint (V (e' i))) := by
            rw [hρ_v i, ← hV_single i, map_smul, map_smul, smul_smul, ← Complex.ofReal_mul]
        _ = (((Real.sqrt (ν i))⁻¹ * ν i * (Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) • e' i := by
            have hvv : V.adjoint (V (e' i)) = e' i := congr($hV_adj_V (e' i))
            rw [hvv, hDinv_e i, smul_smul, ← Complex.ofReal_mul]
        _ = e' i := by
            have hs : (Real.sqrt (ν i))⁻¹ * ν i * (Real.sqrt (ν i))⁻¹ = 1 := by
              rw [mul_assoc, mul_comm (ν i), ← mul_assoc, ← mul_inv,
                Real.mul_self_sqrt (hν_pos i).le, inv_mul_cancel₀ (hν_pos i).ne']
            rw [hs, Complex.ofReal_one, one_smul]
    ext1 w; rw [one_apply_eq_self]
    conv_lhs => rw [eucl_eq_sum_single w, map_sum]
    conv_rhs => rw [eucl_eq_sum_single w]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hbasis i]
  let conjVec : Espace d' → Espace d' := fun w ↦ WithLp.toLp 2 fun i ↦ starRingEnd ℂ (w i)
  let B' : Y → B → EndE d' := fun y b_o ↦ LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin d', ⟪e' j, B_raw y b_o (e' i)⟫_ℂ * w j
      map_add' := fun u w ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        ext i; change (∑ j : Fin d', ⟪e' j, B_raw y b_o (e' i)⟫_ℂ * (c * w j)) =
          c * ∑ j : Fin d', ⟪e' j, B_raw y b_o (e' i)⟫_ℂ * w j
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hB'_inner (y : Y) (b_o : B) (u w : Espace d') :
      ⟪u, B' y b_o w⟫_ℂ = ⟪conjVec w, B_raw y b_o (conjVec u)⟫_ℂ := by
    have hcu : conjVec u = ∑ i : Fin d', starRingEnd ℂ (u i) • e' i :=
      eucl_eq_sum_single (conjVec u)
    have hcw : conjVec w = ∑ j : Fin d', starRingEnd ℂ (w j) • e' j :=
      eucl_eq_sum_single (conjVec w)
    conv_rhs => rw [hcu, hcw, sum_inner, map_sum]
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply]
    have hL : ∑ i : Fin d', (∑ j : Fin d', ⟪e' j, B_raw y b_o (e' i)⟫_ℂ * w j) *
        (starRingEnd ℂ) (u i) =
        ∑ j : Fin d', ∑ i : Fin d', w j * (starRingEnd ℂ) (u i) *
          ⟪e' j, B_raw y b_o (e' i)⟫_ℂ := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    change ∑ i : Fin d', (∑ j : Fin d', ⟪e' j, B_raw y b_o (e' i)⟫_ℂ * w j) *
        (starRingEnd ℂ) (u i) = _
    rw [hL]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, inner_smul_right, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  have hB'_sa (y : Y) (b_o : B) : IsSelfAdjoint (B' y b_o) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext1 w; apply ext_inner_left ℂ; intro u
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (B' y b_o u) w,
      hB'_inner, hB'_inner, ← inner_conj_symm, RingHomCompTriple.comp_apply, RingHom.id_apply]
    exact (hBraw_sa y b_o).isSymmetric _ _
  let η : EuclideanSpace ℂ (Fin d' × Fin d') :=
    WithLp.toLp 2 fun p ↦ if p.1 = p.2 then ((Real.sqrt (ν p.1) : ℝ) : ℂ) else 0
  have hη_norm : ‖η‖ = 1 := by
    have hsq : ‖η‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      calc ∑ i : Fin d', ∑ j : Fin d', ‖η (i, j)‖ ^ 2
        _ = ∑ i : Fin d', ν i := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_eq_single i]
            · simp [η, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                Real.sq_sqrt (hν_pos i).le]
            · intro j _ hji; simp [η, Ne.symm hji]
            · simp
        _ = 1 := hν_sum
    nlinarith [norm_nonneg η]
  refine ⟨A', B', η, ?_, ?_, ?_, ?_, hη_norm, ?_⟩
  · intro x a
    have hsa : IsSelfAdjoint (A' x a) := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      ext1 w; apply ext_inner_left ℂ; intro u
      rw [ContinuousLinearMap.adjoint_inner_right]
      change ⟪V.adjoint (A_op x a (V u)), w⟫_ℂ = ⟪u, V.adjoint (A_op x a (V w))⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      exact (hA_nn x a).isSelfAdjoint.isSymmetric (V u) (V w)
    refine nonneg_of_isSelfAdjoint_re_inner hsa fun u ↦ ?_
    change 0 ≤ (⟪u, V.adjoint (A_op x a (V u))⟫_ℂ).re
    rw [ContinuousLinearMap.adjoint_inner_right]; exact re_inner_nonneg_of_nonneg (hA_nn x a) _
  · intro x; ext1 u; rw [sum_apply, one_apply_eq_self]
    calc ∑ a : A, V.adjoint (A_op x a (V u)) = V.adjoint ((∑ a : A, A_op x a) (V u)) := by
          rw [← map_sum, ← sum_apply]
      _ = u := by rw [hA_sum x, one_apply_eq_self]; exact congr($hV_adj_V u)
  · intro y b_o
    refine nonneg_of_isSelfAdjoint_re_inner (hB'_sa y b_o) fun w ↦ ?_
    rw [hB'_inner]; exact re_inner_nonneg_of_nonneg (hBraw_nn y b_o) _
  · intro y; ext1 w; apply ext_inner_left ℂ; intro u
    rw [sum_apply, inner_sum, one_apply_eq_self]
    calc ∑ b_o : B, ⟪u, B' y b_o w⟫_ℂ
      _ = ∑ b_o : B, ⟪conjVec w, B_raw y b_o (conjVec u)⟫_ℂ :=
          Finset.sum_congr rfl fun b_o _ ↦ hB'_inner y b_o u w
      _ = ⟪conjVec w, (∑ b_o : B, B_raw y b_o) (conjVec u)⟫_ℂ := by rw [sum_apply, inner_sum]
      _ = ⟪conjVec w, conjVec u⟫_ℂ := by rw [hBraw_sum y, one_apply_eq_self]
      _ = ⟪u, w⟫_ℂ := by
          rw [PiLp.inner_apply, PiLp.inner_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [conjVec, RCLike.inner_apply, mul_comm]
  · intro x y a b_o
    have hR (i j : Fin d') : tensorRightCLM (dA := d') (B' y b_o) η (i, j) =
        ((Real.sqrt (ν i) : ℝ) : ℂ) * ⟪e' i, B_raw y b_o (e' j)⟫_ℂ := by
      rw [tensorRightCLM_apply]
      have hslice : (WithLp.toLp 2 fun k : Fin d' ↦ η (i, k)) =
          ((Real.sqrt (ν i) : ℝ) : ℂ) • e' i := by
        ext k; simp [η, e', eq_comm]
      rw [hslice, map_smul]; change ((Real.sqrt (ν i) : ℝ) : ℂ) *
        (∑ k : Fin d', ⟪e' k, B_raw y b_o (e' j)⟫_ℂ * (e' i) k) = _
      congr 1; rw [Finset.sum_eq_single i]
      · simp [e']
      · intro k _ hki; simp [e', hki]
      · simp
    have hinner_eq : ⟪η, (tensorLeftCLM (dB := d') (A' x a) *
          tensorRightCLM (dA := d') (B' y b_o)) η⟫_ℂ =
        ∑ j : Fin d', ∑ i : Fin d',
          (((Real.sqrt (ν j) : ℝ) : ℂ) * ((Real.sqrt (ν i) : ℝ) : ℂ)) *
          ⟪e' j, A' x a (e' i)⟫_ℂ * ⟪e' i, B_raw y b_o (e' j)⟫_ℂ := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · rw [RCLike.inner_apply]
        have hηj : (starRingEnd ℂ) (η (j, j)) = ((Real.sqrt (ν j) : ℝ) : ℂ) := by simp [η]
        change tensorLeftCLM (dB := d') (A' x a) (tensorRightCLM (dA := d') (B' y b_o) η) (j, j) *
          (starRingEnd ℂ) (η (j, j)) = _
        rw [hηj, mul_comm, tensorLeftCLM_apply]
        have hcol : (WithLp.toLp 2 fun i : Fin d' ↦
              tensorRightCLM (dA := d') (B' y b_o) η (i, j)) =
            ∑ i : Fin d', (((Real.sqrt (ν i) : ℝ) : ℂ) * ⟪e' i, B_raw y b_o (e' j)⟫_ℂ) • e' i := by
          ext i; rw [piLp_sum_apply, Finset.sum_eq_single i]
          · simp [hR i j, e']
          · intro k _ hki; simp [e', hki]
          · simp
        rw [hcol, map_sum, piLp_sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, PiLp.smul_apply, smul_eq_mul,
          show (A' x a (e' i)) j = ⟪e' j, A' x a (e' i)⟫_ℂ by simp [e', PiLp.inner_apply]]
        ring
      · intro i _ hij; simp [η, hij]
      · simp
    have hBraw_ij (i j : Fin d') :
        (((Real.sqrt (ν j) : ℝ) : ℂ) * ((Real.sqrt (ν i) : ℝ) : ℂ)) *
          ⟪e' i, B_raw y b_o (e' j)⟫_ℂ = ⟪v i, F_tilde y b_o (v j)⟫_ℂ := by
      have h1 : ⟪e' i, B_raw y b_o (e' j)⟫_ℂ =
          (((Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (ν j))⁻¹ : ℝ) : ℂ) *
            ⟪v i, F_tilde y b_o (v j)⟫_ℂ := by
        rw [hBraw_inner, hDinv_e i, hDinv_e j, map_smul, map_smul, map_smul,
          hV_single i, hV_single j, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring
      rw [h1, ← mul_assoc]
      have hcancel : (((Real.sqrt (ν j) : ℝ) : ℂ) * ((Real.sqrt (ν i) : ℝ) : ℂ)) *
          ((((Real.sqrt (ν i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (ν j))⁻¹ : ℝ) : ℂ)) = 1 := by
        have hi : (Real.sqrt (ν i) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hν_pos i)).ne'
        have hj : (Real.sqrt (ν j) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hν_pos j)).ne'
        simp only [Complex.ofReal_inv]; field_simp
      rw [hcancel, one_mul]
    rw [hinner_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ i : Fin d', (((Real.sqrt (ν j) : ℝ) : ℂ) * ((Real.sqrt (ν i) : ℝ) : ℂ)) *
          ⟪e' j, A' x a (e' i)⟫_ℂ * ⟪e' i, B_raw y b_o (e' j)⟫_ℂ
      _ = ∑ i : Fin d', ⟪e' j, A' x a (e' i)⟫_ℂ * ⟪v i, F_tilde y b_o (v j)⟫_ℂ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [show (((Real.sqrt (ν j) : ℝ) : ℂ) * ((Real.sqrt (ν i) : ℝ) : ℂ)) *
              ⟪e' j, A' x a (e' i)⟫_ℂ * ⟪e' i, B_raw y b_o (e' j)⟫_ℂ =
              ⟪e' j, A' x a (e' i)⟫_ℂ *
                ((((Real.sqrt (ν j) : ℝ) : ℂ) * ((Real.sqrt (ν i) : ℝ) : ℂ)) *
                  ⟪e' i, B_raw y b_o (e' j)⟫_ℂ) by ring, hBraw_ij]
      _ = ∑ i : Fin d', ⟪v j, A_op x a (⟪v i, F_tilde y b_o (v j)⟫_ℂ • v i)⟫_ℂ :=
          Finset.sum_congr rfl fun i _ ↦ by
            change ⟪e' j, V.adjoint (A_op x a (V (e' i)))⟫_ℂ * _ = _
            rw [ContinuousLinearMap.adjoint_inner_right, hV_single j, hV_single i,
              map_smul, inner_smul_right, mul_comm]
      _ = ⟪v j, A_op x a (∑ i : Fin d', ⟪v i, F_tilde y b_o (v j)⟫_ℂ • v i)⟫_ℂ := by
          rw [map_sum, inner_sum]
      _ = ⟪v j, (A_op x a * F_tilde y b_o) (v j)⟫_ℂ := by rw [hF_span y b_o j]; rfl

/-- Purify a finite-dimensional density-matrix POVM model `(A_op, ρ_tilde, F_tilde)` into a
pure-state bipartite POVM correlation `(A', B', η)` on `Espace d' ⊗ Espace d'`. -/
private lemma exists_finDim_povm_of_density {d : ℕ} {X Y A B : Type*}
    [Fintype A] [Fintype B] (A_op : X → A → EndE d) (hA_nn : ∀ x a, 0 ≤ A_op x a)
    (hA_sum : ∀ x, ∑ a : A, A_op x a = 1) (ρ_tilde : EndE d) (hρ_nn : 0 ≤ ρ_tilde)
    (hρ_tr : (∑ i : Fin d, ⟪PiLp.single 2 i (1 : ℂ), ρ_tilde (PiLp.single 2 i (1 : ℂ))⟫_ℂ).re = 1)
    (F_tilde : Y → B → EndE d) (hF_nn : ∀ y b, 0 ≤ F_tilde y b)
    (hF_sum : ∀ y, ∑ b : B, F_tilde y b = ρ_tilde) :
    ∃ (d' : ℕ) (_ : 1 ≤ d') (A' : X → A → EndE d') (B' : Y → B → EndE d')
      (η : EuclideanSpace ℂ (Fin d' × Fin d')),
      (∀ x a, 0 ≤ A' x a) ∧ (∀ x, ∑ a : A, A' x a = 1) ∧
      (∀ y b, 0 ≤ B' y b) ∧ (∀ y, ∑ b : B, B' y b = 1) ∧ ‖η‖ = 1 ∧
      ∀ x y a b,
        (⟪η, (tensorLeftCLM (dB := d') (A' x a) * tensorRightCLM (dA := d') (B' y b)) η⟫_ℂ).re =
        (∑ i : Fin d, ⟪PiLp.single 2 i (1 : ℂ),
          (A_op x a * F_tilde y b) (PiLp.single 2 i (1 : ℂ))⟫_ℂ).re := by
  classical
  let hn : Module.finrank ℂ (Espace d) = d := finrank_euclideanSpace_fin
  let b := hρ_nn.isSelfAdjoint.isSymmetric.eigenvectorBasis hn
  let μ := hρ_nn.isSelfAdjoint.isSymmetric.eigenvalues hn
  have hρ_eig (k : Fin d) : ρ_tilde (b k) = (μ k : ℂ) • b k :=
    hρ_nn.isSelfAdjoint.isSymmetric.apply_eigenvectorBasis hn k
  have hb_self (k : Fin d) : ⟪b k, b k⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]; simp
  have hμ_nn (k : Fin d) : 0 ≤ μ k := by
    have hnn := re_inner_nonneg_of_nonneg hρ_nn (b k)
    rwa [hρ_eig k, inner_smul_right, hb_self k, mul_one, Complex.ofReal_re] at hnn
  have hμ_sum : ∑ k : Fin d, μ k = 1 := by
    rw [← hρ_tr, trace_eq_sum_onb b, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hρ_eig k, inner_smul_right, hb_self k, mul_one, Complex.ofReal_re]
  let S_pos : Finset (Fin d) := Finset.univ.filter fun k ↦ 0 < μ k
  have hS_ne : S_pos.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 (k : Fin d) : μ k = 0 := le_antisymm (by
      by_contra hlt; push Not at hlt
      have : k ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩; simp [hemp] at this)
      (hμ_nn k)
    have : ∑ k : Fin d, μ k = 0 := Finset.sum_eq_zero fun k _ ↦ h0 k; linarith
  let d' : ℕ := Fintype.card S_pos
  have hd'_pos : 1 ≤ d' := by
    have : Nonempty S_pos := hS_ne.to_subtype; exact Fintype.card_pos
  let e_pos : Fin d' ≃ S_pos := (Fintype.equivFin S_pos).symm
  let v : Fin d' → Espace d := fun i ↦ b (e_pos i).val
  let ν : Fin d' → ℝ := fun i ↦ μ (e_pos i).val
  have hν_pos (i : Fin d') : 0 < ν i := (Finset.mem_filter.mp (e_pos i).property).2
  have hν_sum : ∑ i : Fin d', ν i = 1 := by
    calc ∑ i : Fin d', ν i = ∑ k ∈ S_pos, μ k :=
          (Fintype.sum_equiv e_pos _ (fun s : S_pos ↦ μ s.val) fun _ ↦ rfl).trans
            (Finset.sum_coe_sort S_pos μ)
      _ = ∑ k : Fin d, μ k := Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
          have : ¬ 0 < μ k := fun hpos ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩)
          linarith [hμ_nn k]
      _ = 1 := hμ_sum
  have hF_ker (y : Y) (b_o : B) (k : Fin d) (hk : k ∉ S_pos) : F_tilde y b_o (b k) = 0 := by
    have hμ0 : μ k = 0 := le_antisymm (by
      by_contra hlt; push Not at hlt; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩))
      (hμ_nn k)
    have hle : F_tilde y b_o ≤ ρ_tilde := by
      rw [← hF_sum y]
      exact Finset.single_le_sum (fun b' _ ↦ hF_nn y b') (Finset.mem_univ b_o)
    obtain ⟨Q, hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hF_nn y b_o)
    have hnorm0 : ‖Q (b k)‖ ^ 2 ≤ 0 := by
      have hsub := re_inner_nonneg_of_nonneg (sub_nonneg.mpr hle) (b k)
      rw [sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg, hQ,
        show ⟪b k, (star Q * Q) (b k)⟫_ℂ = ⟪Q (b k), Q (b k)⟫_ℂ by
          change ⟪b k, (star Q) (Q (b k))⟫_ℂ = _
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right],
        inner_self_eq_norm_sq_to_K, hρ_eig k, inner_smul_right, hb_self k,
        mul_one, Complex.ofReal_re, hμ0] at hsub
      simpa [sq, Complex.mul_re] using hsub
    have hQ0 : Q (b k) = 0 :=
      norm_eq_zero.mp (by nlinarith [sq_nonneg ‖Q (b k)‖, norm_nonneg (Q (b k))])
    rw [hQ]; change (star Q) (Q (b k)) = 0; rw [hQ0, map_zero]
  have hF_span (y : Y) (b_o : B) (i : Fin d') :
      ∑ j : Fin d', ⟪v j, F_tilde y b_o (v i)⟫_ℂ • v j = F_tilde y b_o (v i) := by
    calc ∑ j : Fin d', ⟪v j, F_tilde y b_o (v i)⟫_ℂ • v j
      _ = ∑ k ∈ S_pos, ⟪b k, F_tilde y b_o (v i)⟫_ℂ • b k :=
          (Fintype.sum_equiv e_pos _ (fun s : S_pos ↦ ⟪b s.val, F_tilde y b_o (v i)⟫_ℂ • b s.val)
            (fun _ ↦ rfl)).trans
            (Finset.sum_coe_sort S_pos fun k ↦ ⟪b k, F_tilde y b_o (v i)⟫_ℂ • b k)
      _ = ∑ k : Fin d, ⟪b k, F_tilde y b_o (v i)⟫_ℂ • b k :=
          Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
            have hsym : ⟪b k, F_tilde y b_o (v i)⟫_ℂ = ⟪F_tilde y b_o (b k), v i⟫_ℂ :=
              ((hF_nn y b_o).isSelfAdjoint.isSymmetric (b k) (v i)).symm
            rw [hsym, hF_ker y b_o k hk, inner_zero_left, zero_smul]
      _ = F_tilde y b_o (v i) := b.sum_repr' (F_tilde y b_o (v i))
  obtain ⟨A', B', η, hA'_nn, hA'_sum, hB'_nn, hB'_sum, hη, hcorr⟩ :=
    exists_finDim_povm_of_support A_op hA_nn hA_sum ρ_tilde F_tilde hF_nn hF_sum v
      (b.orthonormal.comp _ (Subtype.val_injective.comp e_pos.injective)) ν hν_pos hν_sum
      (fun i ↦ hρ_eig (e_pos i).val) hF_span
  refine ⟨d', hd'_pos, A', B', η, hA'_nn, hA'_sum, hB'_nn, hB'_sum, hη, fun x y a b_o ↦ ?_⟩
  rw [hcorr x y a b_o, trace_eq_sum_onb b]; congr 1
  calc ∑ j : Fin d', ⟪v j, (A_op x a * F_tilde y b_o) (v j)⟫_ℂ
    _ = ∑ k ∈ S_pos, ⟪b k, (A_op x a * F_tilde y b_o) (b k)⟫_ℂ :=
        (Fintype.sum_equiv e_pos _
          (fun s : S_pos ↦ ⟪b s.val, (A_op x a * F_tilde y b_o) (b s.val)⟫_ℂ) fun _ ↦ rfl).trans
          (Finset.sum_coe_sort S_pos fun k ↦ ⟪b k, (A_op x a * F_tilde y b_o) (b k)⟫_ℂ)
    _ = ∑ k : Fin d, ⟪b k, (A_op x a * F_tilde y b_o) (b k)⟫_ℂ :=
        Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
          change ⟪b k, A_op x a (F_tilde y b_o (b k))⟫_ℂ = 0
          rw [hF_ker y b_o k hk, map_zero, inner_zero_right]

/-- Extend two linear isometries from `Espace d` into a finite-dimensional Hilbert space `H'`
to a unitary equivalence `U : H' ≃ₗᵢ[ℂ] H'` with `U (ι₀ v) = W v`. -/
private lemma exists_unitary_extending_isometries {d : ℕ} {H' : Type*}
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [FiniteDimensional ℂ H']
    (ι₀ W : Espace d →ₗᵢ[ℂ] H') :
    ∃ U : H' ≃ₗᵢ[ℂ] H', ∀ v : Espace d, U (ι₀ v) = W v := by
  classical
  let K₁ : Submodule ℂ H' := LinearMap.range ι₀.toLinearMap
  let K₂ : Submodule ℂ H' := LinearMap.range W.toLinearMap
  have hdim1 : Module.finrank ℂ K₁ = d := by
    rw [LinearMap.finrank_range_of_inj ι₀.injective, finrank_euclideanSpace_fin]
  have hdim2 : Module.finrank ℂ K₂ = d := by
    rw [LinearMap.finrank_range_of_inj W.injective, finrank_euclideanSpace_fin]
  have hperp : Module.finrank ℂ K₂ᗮ = Module.finrank ℂ K₁ᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal K₁
    have h2 := Submodule.finrank_add_finrank_orthogonal K₂; omega
  let m : ℕ := Module.finrank ℂ K₁ᗮ
  let p₁ : OrthonormalBasis (Fin m) ℂ K₁ᗮ := stdOrthonormalBasis ℂ K₁ᗮ
  let p₂ : OrthonormalBasis (Fin m) ℂ K₂ᗮ := (stdOrthonormalBasis ℂ K₂ᗮ).reindex (finCongr hperp)
  let e : Fin d → Espace d := fun i ↦ PiLp.single 2 i (1 : ℂ)
  have he_orth : Orthonormal ℂ e := by
    refine ⟨fun i ↦ by simp [e, PiLp.norm_single], fun i j hij ↦ by
      simp [e, PiLp.inner_apply, hij]⟩
  have hmk (T : Espace d →ₗᵢ[ℂ] H')
      (p : OrthonormalBasis (Fin m) ℂ (LinearMap.range T.toLinearMap)ᗮ) :
      ∃ B : OrthonormalBasis (Fin d ⊕ Fin m) ℂ H', ∀ i : Fin d, B (Sum.inl i) = T (e i) := by
    let f : Fin d ⊕ Fin m → H' := Sum.elim (fun i ↦ T (e i)) (fun j ↦ (p j : H'))
    have hfor : Orthonormal ℂ f := by
      refine ⟨fun s ↦ ?_, fun s₁ s₂ hne ↦ ?_⟩
      · rcases s with i | j
        · simp [f, T.norm_map, he_orth.1 i]
        · exact (Submodule.norm_coe (p j)).trans (p.orthonormal.1 j)
      · rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂
        · simp only [f, Sum.elim_inl, T.inner_map_map]
          exact he_orth.2 fun h ↦ hne (congrArg Sum.inl h)
        · exact (Submodule.mem_orthogonal _ _).mp (p j₂).property (T (e i₁)) ⟨e i₁, rfl⟩
        · exact (Submodule.mem_orthogonal' _ _).mp (p j₁).property (T (e i₂)) ⟨e i₂, rfl⟩
        · exact p.orthonormal.2 fun h ↦ hne (congrArg Sum.inr h)
    have hbot : (Submodule.span ℂ (Set.range f))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx
      have hxK : x ∈ (LinearMap.range T.toLinearMap)ᗮ := by
        rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
        rw [eucl_eq_sum_single v, map_sum, sum_inner]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : ⟪T (e i), x⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hx (T (e i)) (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
        rw [map_smul, inner_smul_left]
        change (starRingEnd ℂ) (v i) * ⟪T (e i), x⟫_ℂ = 0
        rw [h0, mul_zero]
      have hzero : (⟨x, hxK⟩ : (LinearMap.range T.toLinearMap)ᗮ) = 0 := by
        rw [← p.sum_repr' ⟨x, hxK⟩]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : ⟪p j, (⟨x, hxK⟩ : (LinearMap.range T.toLinearMap)ᗮ)⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hx (p j : H') (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
        simp [h0]
      exact congrArg Subtype.val hzero
    exact ⟨OrthonormalBasis.mkOfOrthogonalEqBot hfor hbot, fun i ↦ by
      simp [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk, f]⟩
  obtain ⟨B₁, hB₁⟩ := hmk ι₀ p₁
  obtain ⟨B₂, hB₂⟩ := hmk W p₂
  refine ⟨B₁.repr.trans B₂.repr.symm, fun v ↦ ?_⟩
  rw [eucl_eq_sum_single v, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, map_smul]; congr 1
  change (B₁.repr.trans B₂.repr.symm) (ι₀ (e i)) = W (e i)
  rw [← hB₁ i, ← hB₂ i]; simp

/-- Simultaneous finite-dimensional Naimark dilation: any finite family of POVMs
`M : X → A → EndE d` dilates via an isometry `V : Espace d →L[ℂ] Espace D` to a complete PVM
system `E` on `Espace D`. -/
private lemma exists_pvm_dilation_of_povm {X A : Type*} [Finite X] [Fintype A] [Nonempty A]
    {d : ℕ} (hd : 1 ≤ d) (M : X → A → EndE d)
    (hM_nn : ∀ x a, 0 ≤ M x a) (hM_sum : ∀ x, ∑ a : A, M x a = 1) :
    ∃ (D : ℕ) (_ : 1 ≤ D) (V : Espace d →L[ℂ] Espace D) (E : X → A → EndE D),
      (∀ u v, ⟪V u, V v⟫_ℂ = ⟪u, v⟫_ℂ) ∧ IsCompletePVMSystem (Espace D) E ∧
      ∀ x a, V.adjoint ∘L E x a ∘L V = M x a := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hstep : ∀ s : Finset X,
      ∃ (D : ℕ) (_ : 1 ≤ D) (V : Espace d →L[ℂ] Espace D) (E : X → A → EndE D),
        (∀ u v, ⟪V u, V v⟫_ℂ = ⟪u, v⟫_ℂ) ∧
        (∀ x a, 0 ≤ E x a) ∧ (∀ x, ∑ a : A, E x a = 1) ∧
        (∀ x ∈ s, ∀ a, IsStarProjection (E x a)) ∧
        (∀ x ∈ s, ∀ a₁ a₂, a₁ ≠ a₂ → E x a₁ * E x a₂ = 0) ∧
        ∀ x a, V.adjoint ∘L E x a ∘L V = M x a := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨d, hd, 1, M, fun _ _ ↦ rfl, hM_nn, hM_sum, fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun x a ↦ by ext1 u; simp [← ContinuousLinearMap.star_eq_adjoint]⟩
    | insert x₀ t hx₀ ih =>
      obtain ⟨D₁, hD₁, V₁, E₁, hV₁, hE₁_nn, hE₁_sum, hE₁_proj, hE₁_orth, hE₁_dil⟩ := ih
      let k : ℕ := Fintype.card A
      have hk : 1 ≤ k := Fintype.card_pos
      let D₂ : ℕ := D₁ * k
      have hD₂ : 1 ≤ D₂ := Nat.mul_pos hD₁ hk
      let H' := EuclideanSpace ℂ (Fin D₁ × A)
      let eProd : Fin D₁ × A ≃ Fin D₂ :=
        (Equiv.prodCongrRight fun _ ↦ Fintype.equivFin A).trans finProdFinEquiv
      let Φ : H' ≃ₗᵢ[ℂ] Espace D₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eProd
      let ι₀ : Espace D₁ →ₗᵢ[ℂ] H' :=
        { toLinearMap :=
            { toFun := fun v ↦ WithLp.toLp 2 fun p : Fin D₁ × A ↦ if p.2 = a₀ then v p.1 else 0
              map_add' := fun u v ↦ by
                ext p; change (if p.2 = a₀ then (u + v) p.1 else 0) =
                  (if p.2 = a₀ then u p.1 else 0) + (if p.2 = a₀ then v p.1 else 0)
                split_ifs <;> simp
              map_smul' := fun c v ↦ by
                ext p; change (if p.2 = a₀ then (c • v) p.1 else 0) =
                  c * (if p.2 = a₀ then v p.1 else 0)
                split_ifs <;> simp }
          norm_map' := fun v ↦ by
            refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single a₀]
            · simp
            · intro a _ ha; simp [ha]
            · simp }
      choose Q hQ using fun a : A ↦ CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hE₁_nn x₀ a)
      let W : Espace D₁ →ₗᵢ[ℂ] H' :=
        { toLinearMap :=
            { toFun := fun v ↦ WithLp.toLp 2 fun p : Fin D₁ × A ↦ (Q p.2 v) p.1
              map_add' := fun u v ↦ by
                ext p; rw [WithLp.ofLp_add]
                change ((Q p.2) (u + v)).ofLp p.1 = ((Q p.2) u).ofLp p.1 + ((Q p.2) v).ofLp p.1
                rw [map_add, WithLp.ofLp_add]; rfl
              map_smul' := fun c v ↦ by
                ext p; rw [WithLp.ofLp_smul]
                change ((Q p.2) (c • v)).ofLp p.1 = c * ((Q p.2) v).ofLp p.1
                rw [map_smul, WithLp.ofLp_smul]; rfl }
          norm_map' := fun v ↦ by
            refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
            rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
            have h1 (a : A) : ∑ i : Fin D₁, ‖(Q a v) i‖ ^ 2 = (⟪v, E₁ x₀ a v⟫_ℂ).re := by
              rw [← EuclideanSpace.norm_sq_eq, ← Complex.ofReal_re (‖Q a v‖ ^ 2),
                show ((‖Q a v‖ ^ 2 : ℝ) : ℂ) = ⟪Q a v, Q a v⟫_ℂ by
                  rw [inner_self_eq_norm_sq_to_K]; simp [sq],
                hQ a]
              congr 1
              change ⟪Q a v, Q a v⟫_ℂ = ⟪v, (star (Q a)) (Q a v)⟫_ℂ
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
            change ∑ a : A, ∑ i : Fin D₁, ‖(Q a v) i‖ ^ 2 = ‖v‖ ^ 2
            simp_rw [h1]
            rw [← Complex.re_sum, ← inner_sum, ← sum_apply, hE₁_sum x₀, one_apply_eq_self,
              inner_self_eq_norm_sq_to_K]; simp [sq, Complex.mul_re] }
      obtain ⟨U, hU⟩ := exists_unitary_extending_isometries ι₀ W
      let coordProj (a : A) : H' →L[ℂ] H' := LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ WithLp.toLp 2 fun p : Fin D₁ × A ↦ if p.2 = a then w p else 0
          map_add' := fun u w ↦ by
            ext p; rw [WithLp.ofLp_add]
            change (if p.2 = a then (u + w) p else 0) =
              (if p.2 = a then u p else 0) + (if p.2 = a then w p else 0)
            split_ifs
            · rw [WithLp.ofLp_add]; rfl
            · simp
          map_smul' := fun c w ↦ by
            ext p; rw [WithLp.ofLp_smul]
            change (if p.2 = a then (c • w) p else 0) =
              c * (if p.2 = a then w p else 0)
            split_ifs
            · rw [WithLp.ofLp_smul]; rfl
            · simp }
      have hcoord_proj (a : A) : IsStarProjection (coordProj a) := by
        refine ⟨by ext w p
                   change (if p.2 = a then (if p.2 = a then w p else 0) else 0) =
                     if p.2 = a then w p else 0
                   split_ifs <;> simp, ?_⟩
        rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
        ext1 w; apply ext_inner_left ℂ; intro u
        rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [RCLike.inner_apply]
        change w p * (starRingEnd ℂ) (if p.2 = a then u p else 0) =
          (if p.2 = a then w p else 0) * (starRingEnd ℂ) (u p)
        split_ifs <;> simp
      have hcoord_orth (a₁ a₂ : A) (hne : a₁ ≠ a₂) : coordProj a₁ * coordProj a₂ = 0 := by
        ext w p; change (if p.2 = a₁ then (if p.2 = a₂ then w p else 0) else 0) = 0
        split_ifs with h1 h2
        · exact (hne (h1.symm.trans h2)).elim
        · rfl
        · rfl
      have hcoord_sum : ∑ a : A, coordProj a = 1 := by
        ext w p; rw [sum_apply, one_apply_eq_self, piLp_sum_apply, Finset.sum_eq_single p.2]
        · simp [coordProj]
        · intro a _ ha; simp [coordProj, ha.symm]
        · simp
      let liftLeft (T : EndE D₁) : H' →L[ℂ] H' := LinearMap.toContinuousLinearMap
        { toFun := fun w ↦ WithLp.toLp 2 fun p : Fin D₁ × A ↦
            (T (WithLp.toLp 2 fun i ↦ w (i, p.2))) p.1
          map_add' := fun u w ↦ by
            ext p; change (T (WithLp.toLp 2 fun i ↦ u (i, p.2) + w (i, p.2))) p.1 = _
            rw [show (WithLp.toLp 2 fun i ↦ u (i, p.2) + w (i, p.2)) =
              (WithLp.toLp 2 fun i ↦ u (i, p.2)) + (WithLp.toLp 2 fun i ↦ w (i, p.2)) by ext; rfl,
              map_add]; rfl
          map_smul' := fun c w ↦ by
            ext p; change (T (WithLp.toLp 2 fun i ↦ c * w (i, p.2))) p.1 = _
            rw [show (WithLp.toLp 2 fun i ↦ c * w (i, p.2)) =
              c • (WithLp.toLp 2 fun i ↦ w (i, p.2)) by ext; rfl, map_smul]; rfl }
      have hlift_inner (T : EndE D₁) (u w : H') :
          ⟪u, liftLeft T w⟫_ℂ =
            ∑ a : A, ⟪(WithLp.toLp 2 fun i ↦ u (i, a) : Espace D₁),
              T (WithLp.toLp 2 fun i ↦ w (i, a))⟫_ℂ := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [PiLp.inner_apply]; rfl
      have hlift_star (T : EndE D₁) : star (liftLeft T) = liftLeft (star T) := by
        ext1 w; apply ext_inner_left ℂ; intro u
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          ← inner_conj_symm, hlift_inner, hlift_inner, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.adjoint_inner_right]
      have hlift_mul (T₁ T₂ : EndE D₁) : liftLeft (T₁ * T₂) = liftLeft T₁ * liftLeft T₂ := by
        ext w p; rfl
      have hlift_nn {T : EndE D₁} (hT : 0 ≤ T) : 0 ≤ liftLeft T := by
        refine nonneg_of_isSelfAdjoint_re_inner
          (by rw [IsSelfAdjoint, hlift_star, hT.isSelfAdjoint.star_eq]) fun w ↦ ?_
        rw [hlift_inner, Complex.re_sum]
        exact Finset.sum_nonneg fun a _ ↦ re_inner_nonneg_of_nonneg hT _
      let E_H : X → A → (H' →L[ℂ] H') := fun x a ↦
        if x = x₀ then U.symm.toLinearIsometry.toContinuousLinearMap ∘L coordProj a ∘L
          U.symm.symm.toLinearIsometry.toContinuousLinearMap
        else liftLeft (E₁ x a)
      let E₂ : X → A → EndE D₂ := fun x a ↦
        Φ.toLinearIsometry.toContinuousLinearMap ∘L E_H x a ∘L
          Φ.symm.toLinearIsometry.toContinuousLinearMap
      let V₂ : Espace d →L[ℂ] Espace D₂ :=
        Φ.toLinearIsometry.toContinuousLinearMap ∘L ι₀.toContinuousLinearMap ∘L V₁
      have hEH_proj (x : X) (hx : x ∈ insert x₀ t) (a : A) : IsStarProjection (E_H x a) := by
        dsimp only [E_H]; split_ifs with hx0
        · refine ⟨?_, by rw [IsSelfAdjoint, conjCLM_star U.symm,
            (hcoord_proj a).isSelfAdjoint.star_eq]⟩
          change (U.symm.toLinearIsometry.toContinuousLinearMap ∘L coordProj a ∘L
            U.symm.symm.toLinearIsometry.toContinuousLinearMap) * _ = _
          rw [conjCLM_mul U.symm, (hcoord_proj a).isIdempotentElem.eq]
        · have hxt : x ∈ t := (Finset.mem_insert.mp hx).resolve_left hx0
          refine ⟨by change liftLeft (E₁ x a) * liftLeft (E₁ x a) = _
                     rw [← hlift_mul, (hE₁_proj x hxt a).isIdempotentElem.eq],
            by rw [IsSelfAdjoint, hlift_star, (hE₁_proj x hxt a).isSelfAdjoint.star_eq]⟩
      refine ⟨D₂, hD₂, V₂, E₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u v
        change ⟪Φ (ι₀ (V₁ u)), Φ (ι₀ (V₁ v))⟫_ℂ = _
        rw [Φ.inner_map_map, ι₀.inner_map_map, hV₁]
      · intro x a
        refine conjCLM_nonneg Φ ?_
        dsimp only [E_H]; split_ifs
        · exact conjCLM_nonneg U.symm (hcoord_proj a).nonneg
        · exact hlift_nn (hE₁_nn x a)
      · intro x; ext1 w; rw [sum_apply, one_apply_eq_self]
        change ∑ a : A, Φ (E_H x a (Φ.symm w)) = w
        rw [← map_sum, ← sum_apply]
        have hEH_sum : ∑ a : A, E_H x a = 1 := by
          dsimp only [E_H]; split_ifs
          · ext1 u; rw [sum_apply, one_apply_eq_self]
            change ∑ a : A, U.symm (coordProj a (U u)) = u
            rw [← map_sum, ← sum_apply, hcoord_sum, one_apply_eq_self, U.symm_apply_apply]
          · ext1 u; rw [sum_apply, one_apply_eq_self]
            ext p; rw [piLp_sum_apply]
            change ∑ a : A, (E₁ x a (WithLp.toLp 2 fun i ↦ u (i, p.2))) p.1 = u p
            rw [← piLp_sum_apply, ← sum_apply, hE₁_sum x, one_apply_eq_self]
        rw [hEH_sum, one_apply_eq_self, Φ.apply_symm_apply]
      · intro x hx a
        refine ⟨?_, by rw [IsSelfAdjoint, conjCLM_star Φ, (hEH_proj x hx a).isSelfAdjoint.star_eq]⟩
        change (Φ.toLinearIsometry.toContinuousLinearMap ∘L E_H x a ∘L
          Φ.symm.toLinearIsometry.toContinuousLinearMap) * _ = _
        rw [conjCLM_mul Φ, (hEH_proj x hx a).isIdempotentElem.eq]
      · intro x hx a₁ a₂ hne
        change (Φ.toLinearIsometry.toContinuousLinearMap ∘L E_H x a₁ ∘L
          Φ.symm.toLinearIsometry.toContinuousLinearMap) * _ = 0
        rw [conjCLM_mul Φ]
        have h0 : E_H x a₁ * E_H x a₂ = 0 := by
          dsimp only [E_H]; split_ifs with hx0
          · rw [conjCLM_mul U.symm, hcoord_orth a₁ a₂ hne]; simp
          · have hxt : x ∈ t := (Finset.mem_insert.mp hx).resolve_left hx0
            rw [← hlift_mul, hE₁_orth x hxt a₁ a₂ hne]; ext w p; simp [liftLeft]
        rw [h0]; simp
      · intro x a; rw [← hE₁_dil x a]; ext1 v; apply ext_inner_left ℂ; intro u
        change ⟪u, V₂.adjoint (E₂ x a (V₂ v))⟫_ℂ = ⟪u, V₁.adjoint (E₁ x a (V₁ v))⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_right V₂, ContinuousLinearMap.adjoint_inner_right V₁]
        change ⟪Φ (ι₀ (V₁ u)), Φ (E_H x a (Φ.symm (Φ (ι₀ (V₁ v)))))⟫_ℂ = ⟪V₁ u, E₁ x a (V₁ v)⟫_ℂ
        rw [Φ.inner_map_map, Φ.symm_apply_apply]
        dsimp only [E_H]; split_ifs with hx0
        · subst hx0
          change ⟪ι₀ (V₁ u), U.symm (coordProj a (U (ι₀ (V₁ v))))⟫_ℂ = _
          rw [← U.inner_map_map, U.apply_symm_apply, hU, hU, PiLp.inner_apply,
            Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single a]
          · have hsimp : (∑ i : Fin D₁,
                ⟪(W (V₁ u)) (i, a), (coordProj a (W (V₁ v))) (i, a)⟫_ℂ) =
                ∑ i : Fin D₁, ⟪(Q a (V₁ u)) i, (Q a (V₁ v)) i⟫_ℂ :=
              Finset.sum_congr rfl fun i _ ↦ by
                simp only [coordProj, W, LinearMap.coe_toContinuousLinearMap',
                  LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ↓reduceIte]; rfl
            rw [hsimp, ← PiLp.inner_apply, hQ a]
            change ⟪Q a (V₁ u), Q a (V₁ v)⟫_ℂ = ⟪V₁ u, (star (Q a)) (Q a (V₁ v))⟫_ℂ
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
          · intro b _ hba; refine Finset.sum_eq_zero fun i _ ↦ ?_; simp [coordProj, hba]
          · simp
        · rw [hlift_inner, Finset.sum_eq_single a₀]
          · have heq (z : Espace D₁) : (WithLp.toLp 2 fun i ↦ ι₀ z (i, a₀)) = z := by
              ext i; simp [ι₀]
            rw [heq, heq]
          · intro b _ hba
            have h0 : (WithLp.toLp 2 fun i ↦ ι₀ (V₁ u) (i, b) : Espace D₁) = 0 := by
              ext i; simp [ι₀, hba]
            rw [h0, inner_zero_left]
          · simp
  obtain ⟨D, hD, V, E, hV, -, hE_sum, hE_proj, hE_orth, hE_dil⟩ := hstep Finset.univ
  exact ⟨D, hD, V, E, hV, ⟨fun x a ↦ hE_proj x (Finset.mem_univ x) a,
    fun x a₁ a₂ hne ↦ hE_orth x (Finset.mem_univ x) a₁ a₂ hne, hE_sum⟩, hE_dil⟩

/-- Every finite-dimensional bipartite pure-state POVM correlation lies in
`FiniteTensorCorrelations`. -/
private lemma mem_finiteTensorCorrelations_of_povm {X Y A B : Type}
    [Finite X] [Finite Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {dA dB : ℕ} (hdA : 1 ≤ dA) (hdB : 1 ≤ dB)
    (MA : X → A → EndE dA) (hMA_nn : ∀ x a, 0 ≤ MA x a) (hMA_sum : ∀ x, ∑ a : A, MA x a = 1)
    (MB : Y → B → EndE dB) (hMB_nn : ∀ y b, 0 ≤ MB y b) (hMB_sum : ∀ y, ∑ b : B, MB y b = 1)
    (η : EuclideanSpace ℂ (Fin dA × Fin dB)) (hη : ‖η‖ = 1) :
    (fun x y a b ↦ (⟪η, (tensorLeftCLM (dB := dB) (MA x a) *
        tensorRightCLM (dA := dA) (MB y b)) η⟫_ℂ).re) ∈
      FiniteTensorCorrelations X Y A B := by
  classical
  obtain ⟨DA, hDA, VA, EA, hVA, hEA, hVA_dil⟩ := exists_pvm_dilation_of_povm hdA MA hMA_nn hMA_sum
  obtain ⟨DB, hDB, VB, EB, hVB, hEB, hVB_dil⟩ := exists_pvm_dilation_of_povm hdB MB hMB_nn hMB_sum
  let VA_L : EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin DA × Fin dB) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ξ ↦ WithLp.toLp 2 fun p ↦ (VA (WithLp.toLp 2 fun i ↦ ξ (i, p.2))) p.1
        map_add' := fun ξ₁ ξ₂ ↦ by
          ext p; change (VA (WithLp.toLp 2 fun i ↦ ξ₁ (i, p.2) + ξ₂ (i, p.2))) p.1 = _
          rw [show (WithLp.toLp 2 fun i ↦ ξ₁ (i, p.2) + ξ₂ (i, p.2)) =
            (WithLp.toLp 2 fun i ↦ ξ₁ (i, p.2)) + (WithLp.toLp 2 fun i ↦ ξ₂ (i, p.2)) by ext; rfl,
            map_add]; rfl
        map_smul' := fun c ξ ↦ by
          ext p; change (VA (WithLp.toLp 2 fun i ↦ c * ξ (i, p.2))) p.1 = _
          rw [show (WithLp.toLp 2 fun i ↦ c * ξ (i, p.2)) =
            c • (WithLp.toLp 2 fun i ↦ ξ (i, p.2)) by ext; rfl, map_smul]; rfl }
  let VB_R : EuclideanSpace ℂ (Fin DA × Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin DA × Fin DB) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ξ ↦ WithLp.toLp 2 fun p ↦ (VB (WithLp.toLp 2 fun j ↦ ξ (p.1, j))) p.2
        map_add' := fun ξ₁ ξ₂ ↦ by
          ext p; change (VB (WithLp.toLp 2 fun j ↦ ξ₁ (p.1, j) + ξ₂ (p.1, j))) p.2 = _
          rw [show (WithLp.toLp 2 fun j ↦ ξ₁ (p.1, j) + ξ₂ (p.1, j)) =
            (WithLp.toLp 2 fun j ↦ ξ₁ (p.1, j)) + (WithLp.toLp 2 fun j ↦ ξ₂ (p.1, j)) by ext; rfl,
            map_add]; rfl
        map_smul' := fun c ξ ↦ by
          ext p; change (VB (WithLp.toLp 2 fun j ↦ c * ξ (p.1, j))) p.2 = _
          rw [show (WithLp.toLp 2 fun j ↦ c * ξ (p.1, j)) =
            c • (WithLp.toLp 2 fun j ↦ ξ (p.1, j)) by ext; rfl, map_smul]; rfl }
  have hVAL_inner (u v : EuclideanSpace ℂ (Fin dA × Fin dB)) : ⟪VA_L u, VA_L v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := hVA (WithLp.toLp 2 fun i ↦ u (i, j)) (WithLp.toLp 2 fun i ↦ v (i, j))
    rw [PiLp.inner_apply, PiLp.inner_apply] at h; exact h
  have hVBR_inner (u v : EuclideanSpace ℂ (Fin DA × Fin dB)) : ⟪VB_R u, VB_R v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := hVB (WithLp.toLp 2 fun j ↦ u (i, j)) (WithLp.toLp 2 fun j ↦ v (i, j))
    rw [PiLp.inner_apply, PiLp.inner_apply] at h; exact h
  let ξ : EuclideanSpace ℂ (Fin DA × Fin DB) := VB_R (VA_L η)
  have hξ_norm : ‖ξ‖ = 1 := by
    have hsq : ‖ξ‖ ^ 2 = 1 := by
      have h1 : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ⟪ξ, ξ⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
      have h2 : ⟪ξ, ξ⟫_ℂ = ⟪η, η⟫_ℂ := (hVBR_inner _ _).trans (hVAL_inner _ _)
      rw [h2, inner_self_eq_norm_sq_to_K, hη] at h1
      have h3 : ((‖ξ‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by simpa using h1
      exact_mod_cast h3
    nlinarith [norm_nonneg ξ]
  refine ⟨DA, DB, hDA, hDB, EA, EB, ξ, hEA, hEB, hξ_norm, ?_⟩
  ext x y a b; rw [pvmCorrelationTable_apply]; congr 1
  have hcomm_L (T : EndE DA) (u : EuclideanSpace ℂ (Fin DA × Fin dB)) :
      tensorLeftCLM (dB := DB) T (VB_R u) = VB_R (tensorLeftCLM (dB := dB) T u) := by
    ext ⟨i, j⟩
    let eA : Fin DA → Espace DA := fun k ↦ PiLp.single 2 k (1 : ℂ)
    have hT_exp (w : Espace DA) : (T w) i = ∑ k : Fin DA, w k * (T (eA k)) i := by
      conv_lhs => rw [eucl_eq_sum_single w, map_sum]
      rw [piLp_sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; rfl
    change (T (WithLp.toLp 2 fun k ↦ (VB (WithLp.toLp 2 fun r ↦ u (k, r))) j)) i =
      (VB (WithLp.toLp 2 fun r ↦ (T (WithLp.toLp 2 fun k ↦ u (k, r))) i)) j
    rw [hT_exp]
    have hvec : (WithLp.toLp 2 fun r ↦ (T (WithLp.toLp 2 fun k ↦ u (k, r))) i) =
        ∑ k : Fin DA, (T (eA k)) i • (WithLp.toLp 2 fun r ↦ u (k, r) : Espace dB) := by
      ext r; rw [hT_exp, piLp_sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [hvec, map_sum, piLp_sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; simp [mul_comm]
  have hVB_dil_inner (u v : EuclideanSpace ℂ (Fin DA × Fin dB)) :
      ⟪VB_R u, tensorRightCLM (dA := DA) (EB y b) (VB_R v)⟫_ℂ =
        ⟪u, tensorRightCLM (dA := DA) (MB y b) v⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ⟪VB (WithLp.toLp 2 fun j ↦ u (i, j)),
        EB y b (VB (WithLp.toLp 2 fun j ↦ v (i, j)))⟫_ℂ =
      ⟪(WithLp.toLp 2 fun j ↦ u (i, j)), MB y b (WithLp.toLp 2 fun j ↦ v (i, j))⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right VB, ← hVB_dil y b]; rfl
  have hVA_dil_inner (u v : EuclideanSpace ℂ (Fin dA × Fin dB)) :
      ⟪VA_L u, tensorLeftCLM (dB := dB) (EA x a) (VA_L v)⟫_ℂ =
        ⟪u, tensorLeftCLM (dB := dB) (MA x a) v⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪VA (WithLp.toLp 2 fun i ↦ u (i, j)),
        EA x a (VA (WithLp.toLp 2 fun i ↦ v (i, j)))⟫_ℂ =
      ⟪(WithLp.toLp 2 fun i ↦ u (i, j)), MA x a (WithLp.toLp 2 fun i ↦ v (i, j))⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right VA, ← hVA_dil x a]; rfl
  have hcomm_R (S : EndE dB) (u : EuclideanSpace ℂ (Fin dA × Fin dB)) :
      tensorRightCLM (dA := DA) S (VA_L u) = VA_L (tensorRightCLM (dA := dA) S u) := by
    ext ⟨i, j⟩
    let eB : Fin dB → Espace dB := fun k ↦ PiLp.single 2 k (1 : ℂ)
    have hS_exp (w : Espace dB) : (S w) j = ∑ k : Fin dB, w k * (S (eB k)) j := by
      conv_lhs => rw [eucl_eq_sum_single w, map_sum]
      rw [piLp_sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; rfl
    change (S (WithLp.toLp 2 fun k ↦ (VA (WithLp.toLp 2 fun r ↦ u (r, k))) i)) j =
      (VA (WithLp.toLp 2 fun r ↦ (S (WithLp.toLp 2 fun k ↦ u (r, k))) j)) i
    rw [hS_exp]
    have hvec : (WithLp.toLp 2 fun r ↦ (S (WithLp.toLp 2 fun k ↦ u (r, k))) j) =
        ∑ k : Fin dB, (S (eB k)) j • (WithLp.toLp 2 fun r ↦ u (r, k) : Espace dA) := by
      ext r; rw [hS_exp, piLp_sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [hvec, map_sum, piLp_sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; simp [mul_comm]
  have hEA_sa : IsSelfAdjoint (tensorLeftCLM (dB := DB) (EA x a)) := by
    rw [IsSelfAdjoint, ← tensorLeftCLM_star, (hEA.1 x a).isSelfAdjoint.star_eq]
  change ⟪η, tensorLeftCLM (dB := dB) (MA x a) (tensorRightCLM (dA := dA) (MB y b) η)⟫_ℂ =
    ⟪VB_R (VA_L η), tensorLeftCLM (dB := DB) (EA x a)
      (tensorRightCLM (dA := DA) (EB y b) (VB_R (VA_L η)))⟫_ℂ
  have hsym1 : ⟪VB_R (VA_L η), tensorLeftCLM (dB := DB) (EA x a)
        (tensorRightCLM (dA := DA) (EB y b) (VB_R (VA_L η)))⟫_ℂ =
      ⟪tensorLeftCLM (dB := DB) (EA x a) (VB_R (VA_L η)),
        tensorRightCLM (dA := DA) (EB y b) (VB_R (VA_L η))⟫_ℂ :=
    (hEA_sa.isSymmetric _ _).symm
  rw [hsym1, hcomm_L, hVB_dil_inner, hcomm_R]
  have hsym2 : ⟪tensorLeftCLM (dB := dB) (EA x a) (VA_L η),
        VA_L (tensorRightCLM (dA := dA) (MB y b) η)⟫_ℂ =
      ⟪VA_L η, tensorLeftCLM (dB := dB) (EA x a)
        (VA_L (tensorRightCLM (dA := dA) (MB y b) η))⟫_ℂ := by
    have hsa : IsSelfAdjoint (tensorLeftCLM (dB := dB) (EA x a)) := by
      rw [IsSelfAdjoint, ← tensorLeftCLM_star, (hEA.1 x a).isSelfAdjoint.star_eq]
    exact hsa.isSymmetric _ _
  rw [hsym2, hVA_dil_inner]

end PurificationAndNaimark

/-! ### Section 3: Kirchberg's QWEP Conjecture Implies Tsirelson's Problem -/

section MainTheorem

/-- **Kirchberg's QWEP Conjecture implies Tsirelson's Problem** (Fritz 2012;
Junge–Navascués–Palazuelos–Pérez-García–Scholz–Werner 2011; Ozawa 2013):
if every separable unital $C^*$-algebra has Kirchberg's QWEP, then
$C_{qa}(X, Y, A, B) = C_{qc}(X, Y, A, B)$ for all finite question and answer alphabets. -/
theorem tsirelsonProblem_of_kirchbergQWEPConjecture (hQWEP : KirchbergQWEPConjecture) :
    TsirelsonProblem := by
  classical
  intro X Y A B _ _ _ _
  refine Set.Subset.antisymm
    (approxTensorCorrelations_subset_commutingOperatorCorrelations X Y A B) ?_
  intro p hp
  by_cases hne : Nonempty X ∧ Nonempty Y ∧ Nonempty A ∧ Nonempty B
  · obtain ⟨_, _, _, _⟩ := hne
    by_contra hp_not
    obtain ⟨W, c, hW_lt, hW_gt⟩ := exists_bellHyperplane_of_not_mem_approxTensorCorrelations hp_not
    rcases hp with ⟨H, _, _, _, E, F, ξ, hE, hF, hcomm_EF, hξ, rfl⟩
    let g : X × A → H →L[ℂ] H := fun xa ↦ E xa.1 xa.2
    have hg_sa (xa : X × A) : IsSelfAdjoint (g xa) := (hE.1 xa.1 xa.2).isSelfAdjoint
    let A₁ := (StarAlgebra.adjoin ℂ (Set.range g)).topologicalClosure
    have hA₁_cl : IsClosed (A₁ : Set (H →L[ℂ] H)) := isClosed_closure
    let _ : CStarAlgebra A₁ := StarSubalgebra.cstarAlgebra A₁ (h_closed := hA₁_cl)
    have _ : SeparableSpace A₁ :=
      separableSpace_topologicalClosure_adjoin_selfAdjoint g hg_sa
    obtain ⟨D, _, I, _, hWEP, ⟨e_iso⟩⟩ := hQWEP A₁
    let _ : PartialOrder D := CStarAlgebra.spectralOrder D
    have _ : StarOrderedRing D := CStarAlgebra.spectralOrderedRing D
    let q : D →⋆ₐ[ℂ] A₁ := e_iso.toStarAlgHom.comp (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I)
    have hq_surj : Function.Surjective q := by
      refine e_iso.surjective.comp fun y ↦ ?_
      obtain ⟨x, hx⟩ := TwoSidedIdeal.Quotient.mkStarAlgHom_surjective I y
      exact ⟨x, by
        have h := congr($(TwoSidedIdeal.Quotient.toNonUnitalStarAlgHom_mkUnitalStarAlgHom I) x)
        exact h.trans hx⟩
    let e_A₁ : X → A → A₁ := fun x a ↦
      ⟨E x a, StarSubalgebra.le_topologicalClosure _
        (StarAlgebra.subset_adjoin ℂ (Set.range g) ⟨(x, a), rfl⟩)⟩
    have he_proj (x : X) (a : A) : IsStarProjection (e_A₁ x a) :=
      ⟨Subtype.ext (hE.1 x a).isIdempotentElem.eq, Subtype.ext (hE.1 x a).isSelfAdjoint.star_eq⟩
    have he_sum (x : X) : ∑ a : A, e_A₁ x a = 1 :=
      Subtype.ext (by simp [e_A₁, hE.2.2 x])
    obtain ⟨d_lift, hd_nn, hd_sum, hd_q⟩ :=
      exists_povm_lift_of_surjective q hq_surj e_A₁ he_proj he_sum
    let π_D : D →⋆ₐ[ℂ] (H →L[ℂ] H) := A₁.subtype.comp q
    have hπ_d (x : X) (a : A) : π_D (d_lift x a) = E x a := congrArg Subtype.val (hd_q x a)
    have hcomm_D (d : D) (y : Y) (b : B) : π_D d * F y b = F y b * π_D d := by
      let C_yb : StarSubalgebra ℂ (H →L[ℂ] H) :=
        { carrier := {T | T * F y b = F y b * T}
          mul_mem' := fun {S T} hS hT ↦ by
            change S * T * F y b = F y b * (S * T); rw [mul_assoc, hT, ← mul_assoc, hS, mul_assoc]
          one_mem' := by change 1 * F y b = F y b * 1; simp
          add_mem' := fun {S T} hS hT ↦ by
            change (S + T) * F y b = F y b * (S + T); rw [add_mul, mul_add, hS, hT]
          zero_mem' := by change 0 * F y b = F y b * 0; simp
          algebraMap_mem' := fun z ↦ by
            change algebraMap ℂ (H →L[ℂ] H) z * F y b = F y b * algebraMap ℂ (H →L[ℂ] H) z
            simp [Algebra.algebraMap_eq_smul_one]
          star_mem' := fun {T} hT ↦ by
            change star T * F y b = F y b * star T
            have hFsa : star (F y b) = F y b := (hF.1 y b).isSelfAdjoint.star_eq
            calc star T * F y b = star (F y b * T) := by rw [star_mul, hFsa]
              _ = star (T * F y b) := by rw [hT]
              _ = F y b * star T := by rw [star_mul, hFsa] }
      have hC_closed : IsClosed (C_yb : Set (H →L[ℂ] H)) :=
        isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
      have hA₁_le : A₁ ≤ C_yb :=
        StarSubalgebra.topologicalClosure_minimal
          (StarAlgebra.adjoin_le (by rintro _ ⟨⟨x, a⟩, rfl⟩; exact hcomm_EF x y a b)) hC_closed
      exact hA₁_le (q d).property
    have hviol : c < ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B,
        W x y a b * (⟪ξ, (π_D (d_lift x a) * F y b) ξ⟫_ℂ).re := by
      simpa only [hπ_d, pvmCorrelationTable_apply] using hW_gt
    obtain ⟨d, _, A_op, ρ_tilde, F_tilde, hA_nn, hA_sum, hρ_nn, hρ_tr, hF_nn, hF_sum, hsep⟩ :=
      exists_finDim_bell_density_of_wep hWEP π_D d_lift hd_nn hd_sum F hF ξ hξ hcomm_D W c hviol
    obtain ⟨d', hd', A', B', η, hA'_nn, hA'_sum, hB'_nn, hB'_sum, hη, hcorr⟩ :=
      exists_finDim_povm_of_density A_op hA_nn hA_sum ρ_tilde hρ_nn hρ_tr F_tilde hF_nn hF_sum
    have hmem : (fun x y a b ↦ (⟪η, (tensorLeftCLM (dB := d') (A' x a) *
          tensorRightCLM (dA := d') (B' y b)) η⟫_ℂ).re) ∈
        ApproxTensorCorrelations X Y A B :=
      finiteTensorCorrelations_subset_approxTensorCorrelations X Y A B
        (mem_finiteTensorCorrelations_of_povm hd' hd' A' hA'_nn hA'_sum B' hB'_nn hB'_sum η hη)
    have hlt := hW_lt _ hmem
    simp_rw [hcorr] at hlt
    linarith
  · rcases hp with ⟨H, _, _, _, E, F, ξ, hE, hF, -, hξ, rfl⟩
    have hξ_ne : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at hξ; norm_num at hξ
    have hX_A : Nonempty X → Nonempty A := fun ⟨x⟩ ↦ by
      by_contra hA; rw [not_nonempty_iff] at hA
      have h0 : (1 : H →L[ℂ] H) = 0 := by rw [← hE.2.2 x]; simp
      have h1 : ξ = 0 := by simpa using congr($h0 ξ)
      exact hξ_ne h1
    have hY_B : Nonempty Y → Nonempty B := fun ⟨y⟩ ↦ by
      by_contra hB; rw [not_nonempty_iff] at hB
      have h0 : (1 : H →L[ℂ] H) = 0 := by rw [← hF.2.2 y]; simp
      have h1 : ξ = 0 := by simpa using congr($h0 ξ)
      exact hξ_ne h1
    have hXY : IsEmpty X ∨ IsEmpty Y := by
      by_contra h; push Not at h
      exact hne ⟨h.1, h.2, hX_A h.1, hY_B h.2⟩
    let E0 : X → A → EndE 1 := fun x a ↦
      have _ : Nonempty A := hX_A ⟨x⟩
      if a = Classical.arbitrary A then 1 else 0
    let F0 : Y → B → EndE 1 := fun y b ↦
      have _ : Nonempty B := hY_B ⟨y⟩
      if b = Classical.arbitrary B then 1 else 0
    have hpvm0 {Z C : Type} [Fintype C] (hZC : Nonempty Z → Nonempty C) :
        IsCompletePVMSystem (Espace 1)
          (fun z c ↦ have _ : Nonempty C := hZC ⟨z⟩;
            if c = Classical.arbitrary C then 1 else 0) := by
      refine ⟨fun z c ↦ ?_, fun z c₁ c₂ hne ↦ ?_, fun z ↦ ?_⟩
      · dsimp only; have _ : Nonempty C := hZC ⟨z⟩; split_ifs <;> simp
      · dsimp only; have _ : Nonempty C := hZC ⟨z⟩
        split_ifs with h1 h2
        · exact (hne (h1.trans h2.symm)).elim
        · simp
        · simp
        · simp
      · dsimp only; have _ : Nonempty C := hZC ⟨z⟩; simp
    let ξ0 : EuclideanSpace ℂ (Fin 1 × Fin 1) := PiLp.single 2 (0, 0) (1 : ℂ)
    have hξ0 : ‖ξ0‖ = 1 := by simp [ξ0, PiLp.norm_single]
    have hmem : pvmCorrelationTable (fun x a ↦ tensorLeftCLM (E0 x a))
        (fun y b ↦ tensorRightCLM (F0 y b)) ξ0 ∈ FiniteTensorCorrelations X Y A B :=
      ⟨1, 1, le_rfl, le_rfl, E0, F0, ξ0, hpvm0 hX_A, hpvm0 hY_B, hξ0, rfl⟩
    have heq : pvmCorrelationTable E F ξ =
        pvmCorrelationTable (fun x a ↦ tensorLeftCLM (E0 x a))
          (fun y b ↦ tensorRightCLM (F0 y b)) ξ0 := by
      ext x y a b; rcases hXY with hX | hY
      · exact hX.elim x
      · exact hY.elim y
    rw [heq]; exact finiteTensorCorrelations_subset_approxTensorCorrelations X Y A B hmem

end MainTheorem

end CStarAlgebra
