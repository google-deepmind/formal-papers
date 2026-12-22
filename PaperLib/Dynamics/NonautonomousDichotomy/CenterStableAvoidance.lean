module

public import PaperLib.Dynamics.NonautonomousDichotomy.PseudoHyperbolicSaddle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Bases

/-!
# Nonautonomous Center-Stable Measure-Zero Avoidance Theorem

Unconditional formal proof of the discrete-time nonautonomous center-stable avoidance theorem
(Theorem 2.14 of Mușat and Boumal, 2026) on any finite-dimensional real normed space equipped with
an additive Haar measure, together with its specializations to `EuclideanSpace ℝ (Fin m)`,
arbitrary sets of non-uniformly pseudo-hyperbolic (NPH) unstable fixed points, arbitrary start
times, and the zero-dimensional base case.

## Main declarations

- `Dynamics.musat_avoidance_zero_dim`: unconditional zero-dimensional base case on
  `EuclideanSpace ℝ (Fin 0)`.
- `Dynamics.musat_nonautonomous_center_stable_avoidance`: if each map $h_k : E \to E$ of a
  discrete-time nonautonomous dynamical system on a finite-dimensional real normed space is $C^1$
  with bijective Fréchet derivative almost everywhere for an additive Haar measure $\mathrm{vol}$,
  then the set of initial states converging to any NPH unstable fixed point has
  $\mathrm{vol}$-measure zero.
- `Dynamics.musat_nonautonomous_center_stable_avoidance_euclidean`: Lebesgue measure-zero
  specialization to `EuclideanSpace ℝ (Fin m)`.
- `Dynamics.musat_avoidance_set_eq_zero`: avoidance of any subset of NPH unstable fixed points.
- `Dynamics.musat_avoidance_set_from_time_eq_zero`: avoidance from an arbitrary start time `k₀`.

## References

* Jiseok Chae, Donghwan Kim, *Understanding Schedule-Free Methods in Nonconvex Optimization:
  Rate Guarantees and Escaping Saddles*, arXiv:2607.09167 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Dynamics

section NullPreimage

private lemma measure_preimage_eq_zero_of_contDiff_ae_bijective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]
    {φ : E → E} (hφ : ContDiff ℝ 1 φ)
    (hbij : ∀ᵐ x ∂vol, Function.Bijective (fderiv ℝ φ x))
    {S : Set E} (hS : vol S = 0) :
    vol (φ ⁻¹' S) = 0 := by
  let U : Set E := {x : E | Function.Bijective (fderiv ℝ φ x)}
  have hU_eq : U = (fderiv ℝ φ) ⁻¹' {T : E →L[ℝ] E | T.IsInvertible} := by
    ext x
    simp only [U, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro hx
      refine ⟨(LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap hx).toContinuousLinearEquiv,
        ?_⟩
      ext v
      rfl
    · rintro ⟨e, he⟩
      rw [← he]
      exact e.bijective
  have hU_open : IsOpen U := by
    rw [hU_eq]
    exact ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
      (hφ.continuous_fderiv one_ne_zero)
  have hU_compl : vol Uᶜ = 0 := ae_iff.mp hbij
  let f' : U → E ≃L[ℝ] E := fun x ↦
    (LinearEquiv.ofBijective (fderiv ℝ φ x.val).toLinearMap x.property).toContinuousLinearEquiv
  have hf'_coe : ∀ x : U, (f' x : E →L[ℝ] E) = fderiv ℝ φ x.val := fun x ↦ by
    ext v
    rfl
  have hf_strict : ∀ x : U, HasStrictFDerivAt φ (f' x : E →L[ℝ] E) x.val := fun x ↦ by
    rw [hf'_coe x]
    exact hφ.hasStrictFDerivAt one_ne_zero
  let e : U → OpenPartialHomeomorph E E := fun x ↦ (hf_strict x).toOpenPartialHomeomorph φ
  obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U ↦ (e x).source ∩ U) (fun x ↦ (e x).open_source.inter hU_open)
  have hU_cov : U ⊆ ⋃ x ∈ T, (e x).source ∩ U := by
    intro z hz
    rw [hT_eq]
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩,
      ⟨(hf_strict ⟨z, hz⟩).mem_toOpenPartialHomeomorph_source, hz⟩⟩
  have hsymm_diff : ∀ x : U, DifferentiableOn ℝ (e x).symm ((e x).target ∩ (e x).symm ⁻¹' U) := by
    intro x y hy
    let zU : U := ⟨(e x).symm y, hy.2⟩
    exact ((e x).hasStrictFDerivAt_symm hy.1
      (hf_strict zU)).differentiableAt.differentiableWithinAt
  have hpre_U : vol (φ ⁻¹' S ∩ U) = 0 := by
    have hsub : φ ⁻¹' S ∩ U ⊆ ⋃ x ∈ T, (φ ⁻¹' S ∩ ((e x).source ∩ U)) := by
      intro z ⟨hzS, hzU⟩
      rcases Set.mem_iUnion₂.mp (hU_cov hzU) with ⟨x, hxT, hzx⟩
      exact Set.mem_iUnion₂.mpr ⟨x, hxT, hzS, hzx⟩
    refine measure_mono_null hsub ((measure_biUnion_null_iff hT_count).mpr fun x _ ↦ ?_)
    have hpiece : φ ⁻¹' S ∩ ((e x).source ∩ U) ⊆
        (e x).symm '' (S ∩ ((e x).target ∩ (e x).symm ⁻¹' U)) := by
      rintro z ⟨hzS, hz_src, hzU⟩
      have hinv : (e x).symm (φ z) = z := (e x).left_inv hz_src
      refine ⟨φ z, ⟨hzS, (e x).map_source hz_src, ?_⟩, hinv⟩
      change (e x).symm (φ z) ∈ U
      rwa [hinv]
    exact measure_mono_null hpiece
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero vol
        ((hsymm_diff x).mono Set.inter_subset_right)
        (measure_mono_null Set.inter_subset_left hS))
  have hsplit : φ ⁻¹' S = (φ ⁻¹' S ∩ Uᶜ) ∪ (φ ⁻¹' S ∩ U) := by
    ext z
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
    tauto
  rw [hsplit]
  exact measure_union_null (measure_mono_null Set.inter_subset_right hU_compl) hpre_U

private lemma measure_orbit_preimage_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]
    {h : ℕ → E → E} (hC1 : ∀ k : ℕ, ContDiff ℝ 1 (h k))
    (hBij : ∀ k : ℕ, ∀ᵐ x ∂vol, Function.Bijective (fderiv ℝ (h k) x))
    (N : ℕ) {S : Set E} (hS : vol S = 0) :
    vol ((fun x : E ↦ nonautOrbit h x N) ⁻¹' S) = 0 := by
  induction N generalizing S with
  | zero =>
    have h0 : (fun x : E ↦ nonautOrbit h x 0) ⁻¹' S = S := by
      ext x
      simp only [Set.mem_preimage, nonautOrbit_zero]
    rw [h0]
    exact hS
  | succ N ih =>
    have hpre_eq : (fun x : E ↦ nonautOrbit h x (N + 1)) ⁻¹' S =
        (fun x : E ↦ nonautOrbit h x N) ⁻¹' ((h N) ⁻¹' S) := rfl
    rw [hpre_eq]
    exact ih (measure_preimage_eq_zero_of_contDiff_ae_bijective vol (hC1 N) (hBij N) hS)

end NullPreimage

section ConeAndFubini

private lemma seminorm_le_mul_norm_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, p x ≤ C * ‖x‖ := by
  let b := Module.finBasis ℝ E
  let C : ℝ := ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i)
  refine ⟨C, Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg p _), ?_⟩
  intro x
  have hsum : ∀ (s : Finset (Fin (Module.finrank ℝ E)))
      (f : Fin (Module.finrank ℝ E) → E), p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [map_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add p _ _).trans (add_le_add le_rfl ih)
  have hx : x = ∑ i, b.coord i x • b i := by
    simp [Module.Basis.coord_apply]
  calc
    p x = p (∑ i, b.coord i x • b i) := by conv_lhs => rw [hx]
    _ ≤ ∑ i, p (b.coord i x • b i) := hsum _ _
    _ = ∑ i, ‖(b.coord i).toContinuousLinearMap x‖ * p (b i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul_eq_mul]
      rfl
    _ ≤ ∑ i, (‖(b.coord i).toContinuousLinearMap‖ * ‖x‖) * p (b i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right ((b.coord i).toContinuousLinearMap.le_opNorm x)
        (apply_nonneg p _)
    _ = C * ‖x‖ := by
      simp only [C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring

private lemma one_add_sum_le_prod_one_add {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (J : ℕ) :
    1 + ∑ i ∈ Finset.range J, a i ≤ ∏ i ∈ Finset.range J, (1 + a i) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range J, a i := Finset.sum_nonneg fun i _ ↦ ha i
    have hmul : (1 + ∑ i ∈ Finset.range J, a i) * (1 + a J) ≤
        (∏ i ∈ Finset.range J, (1 + a i)) * (1 + a J) :=
      mul_le_mul_of_nonneg_right ih (by linarith [ha J])
    have hexpand : 1 + (∑ i ∈ Finset.range J, a i + a J) ≤
        (1 + ∑ i ∈ Finset.range J, a i) * (1 + a J) := by
      nlinarith [ha J]
    exact hexpand.trans hmul

private lemma prod_unstable_expansion_unbounded
    {μ lam eps : ℕ → ℝ} {K₀ N : ℕ} (hKN : K₀ ≤ N)
    (hpos : ∀ k : ℕ, 0 < μ k ∧ 0 < lam k ∧ 0 < eps k)
    (hlam : ∀ k ≥ K₀, 1 ≤ lam k)
    (heps : ∀ k ≥ K₀, eps k < (μ k - lam k) / 4)
    (hdiv : ¬ Summable (fun k : ℕ ↦ eps (k + K₀) / (μ (k + K₀) - 2 * eps (k + K₀))))
    (M : ℝ) :
    ∃ J : ℕ, M < ∏ i ∈ Finset.range J, (μ (i + N) - eps (i + N) / 4) := by
  have hnot_sum_eps : ¬ Summable (fun j : ℕ ↦ eps (j + N)) := by
    intro hsum_eps
    have hle : ∀ j : ℕ,
        eps (j + N) / (μ (j + N) - 2 * eps (j + N)) ≤ eps (j + N) := by
      intro j
      have hj : K₀ ≤ j + N := le_trans hKN (Nat.le_add_left N j)
      have h1 : 1 ≤ lam (j + N) := hlam (j + N) hj
      have h2 : eps (j + N) < (μ (j + N) - lam (j + N)) / 4 := heps (j + N) hj
      have h3 : 0 < eps (j + N) := (hpos (j + N)).2.2
      have hden : 1 ≤ μ (j + N) - 2 * eps (j + N) := by linarith
      exact div_le_self h3.le hden
    have hsum_N : Summable (fun j : ℕ ↦ eps (j + N) / (μ (j + N) - 2 * eps (j + N))) :=
      Summable.of_nonneg_of_le
        (fun j ↦ by
          have hj : K₀ ≤ j + N := le_trans hKN (Nat.le_add_left N j)
          have h1 : 1 ≤ lam (j + N) := hlam (j + N) hj
          have h2 : eps (j + N) < (μ (j + N) - lam (j + N)) / 4 := heps (j + N) hj
          have h3 : 0 < eps (j + N) := (hpos (j + N)).2.2
          exact div_nonneg h3.le (by linarith))
        hle hsum_eps
    have hrew : (fun j : ℕ ↦ eps (j + (N - K₀) + K₀) /
          (μ (j + (N - K₀) + K₀) - 2 * eps (j + (N - K₀) + K₀))) =
        fun j : ℕ ↦ eps (j + N) / (μ (j + N) - 2 * eps (j + N)) := by
      funext j
      have hadd : j + (N - K₀) + K₀ = j + N := by omega
      simp only [hadd]
    rw [← hrew] at hsum_N
    exact hdiv ((summable_nat_add_iff (N - K₀)).mp hsum_N)
  by_contra hle_all
  push Not at hle_all
  refine hnot_sum_eps (summable_of_sum_range_le (c := M) (fun j ↦ (hpos (j + N)).2.2.le) fun J ↦ ?_)
  have hfac : ∀ i : ℕ, 1 + eps (i + N) ≤ μ (i + N) - eps (i + N) / 4 := by
    intro i
    have hi : K₀ ≤ i + N := le_trans hKN (Nat.le_add_left N i)
    have h1 := hlam (i + N) hi
    have h2 := heps (i + N) hi
    have h3 := (hpos (i + N)).2.2
    linarith
  have hprod_ge : 1 + ∑ i ∈ Finset.range J, eps (i + N) ≤
      ∏ i ∈ Finset.range J, (μ (i + N) - eps (i + N) / 4) := by
    refine (one_add_sum_le_prod_one_add (fun i ↦ (hpos (i + N)).2.2.le) J).trans ?_
    exact Finset.prod_le_prod₀ (fun i _ ↦ by linarith [(hpos (i + N)).2.2])
      (fun i _ ↦ hfac i)
  linarith [hle_all J]

private lemma cone_step_of_isPseudoHyperbolicOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → E} {T : E →ₗ[ℝ] E} {μ lam δ : ℝ} {r₀ : ℝ}
    {Ecs Eu : Submodule ℝ E} {hcomp : IsCompl Ecs Eu}
    {normCs : Seminorm ℝ Ecs} {normU : Seminorm ℝ Eu}
    (hPH : IsPseudoHyperbolicOn h T μ lam δ (Metric.ball 0 r₀) hcomp normCs normU)
    {y₁ y₂ : E} (hy₁ : y₁ ∈ Metric.ball (0 : E) r₀) (hy₂ : y₂ ∈ Metric.ball (0 : E) r₀)
    (hcone : normCs (complProjCs hcomp (y₁ - y₂)) ≤ normU (complProjU hcomp (y₁ - y₂))) :
    normCs (complProjCs hcomp (h y₁ - h y₂)) ≤ normU (complProjU hcomp (h y₁ - h y₂)) ∧
      (μ - δ) * normU (complProjU hcomp (y₁ - y₂)) ≤
        normU (complProjU hcomp (h y₁ - h y₂)) := by
  rcases hPH with ⟨hlam, hlam_lt, hδ_pos, _, _, _, _, _, hT_cs, hT_u, hδ_lt, hLip⟩
  let d : E := y₁ - y₂
  let u : Ecs := complProjCs hcomp d
  let v : Eu := complProjU hcomp d
  let R : E := (h y₁ - T y₁) - (h y₂ - T y₂)
  have hd_max : splitMaxNorm hcomp normCs normU d = normU v :=
    max_eq_right hcone
  have hR_max : splitMaxNorm hcomp normCs normU R ≤ δ * normU v := by
    have := hLip y₁ hy₁ y₂ hy₂
    rwa [hd_max] at this
  have hR_cs : normCs (complProjCs hcomp R) ≤ δ * normU v :=
    (le_splitMaxNorm_left hcomp normCs normU R).trans hR_max
  have hR_u : normU (complProjU hcomp R) ≤ δ * normU v :=
    (le_splitMaxNorm_right hcomp normCs normU R).trans hR_max
  obtain ⟨hTu, hTu_norm⟩ := hT_cs u
  obtain ⟨hTv, hTv_norm⟩ := hT_u v
  have hTd_sum : ((⟨T u, hTu⟩ : Ecs) : E) + ((⟨T v, hTv⟩ : Eu) : E) = T d := by
    dsimp only [d]
    rw [← complProjCs_add_complProjU hcomp (y₁ - y₂), map_add]
  have hT_proj := complProj_unique hcomp hTd_sum
  have hdiff_eq : h y₁ - h y₂ = T d + R := by
    dsimp only [d, R]
    rw [map_sub]
    abel
  have hcs_next : normCs (complProjCs hcomp (h y₁ - h y₂)) ≤ (lam + δ) * normU v := by
    rw [hdiff_eq, map_add, hT_proj.1]
    calc
      normCs (⟨T u, hTu⟩ + complProjCs hcomp R)
          ≤ normCs ⟨T u, hTu⟩ + normCs (complProjCs hcomp R) := map_add_le_add normCs _ _
      _ ≤ lam * normCs u + δ * normU v := add_le_add hTu_norm hR_cs
      _ ≤ lam * normU v + δ * normU v := by
        have hlam_nn : 0 ≤ lam := by linarith
        exact add_le_add (mul_le_mul_of_nonneg_left hcone hlam_nn) le_rfl
      _ = (lam + δ) * normU v := by ring
  have hu_next : (μ - δ) * normU v ≤ normU (complProjU hcomp (h y₁ - h y₂)) := by
    have htri : normU ⟨T v, hTv⟩ ≤
        normU (complProjU hcomp (h y₁ - h y₂)) + normU (complProjU hcomp R) := by
      have heq : (⟨T v, hTv⟩ : Eu) =
          complProjU hcomp (h y₁ - h y₂) - complProjU hcomp R := by
        rw [← hT_proj.2, hdiff_eq, map_add]
        abel
      rw [heq]
      exact map_sub_le_add normU _ _
    have hchain : μ * normU v ≤ normU (complProjU hcomp (h y₁ - h y₂)) + δ * normU v :=
      hTv_norm.trans (htri.trans (add_le_add le_rfl hR_u))
    linarith
  have hrate : lam + δ ≤ μ - δ := by linarith
  have hcs_le_u : (lam + δ) * normU v ≤ (μ - δ) * normU v :=
    mul_le_mul_of_nonneg_right hrate (apply_nonneg normU v)
  exact ⟨hcs_next.trans (hcs_le_u.trans hu_next), hu_next⟩

private lemma fiber_injective_of_nph_witness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {h_tilde : ℕ → E → E}
    {Ecs Eu : Submodule ℝ E} {hcomp : IsCompl Ecs Eu}
    {normCs : Seminorm ℝ Ecs} {normU : Seminorm ℝ Eu}
    {T : ℕ → E →ₗ[ℝ] E} {μ lam eps : ℕ → ℝ} {r₀ : ℝ} {K₀ N : ℕ}
    (hKN : K₀ ≤ N)
    (hpos : ∀ k : ℕ, 0 < μ k ∧ 0 < lam k ∧ 0 < eps k)
    (hPH : ∀ k ≥ K₀, IsPseudoHyperbolicOn (h_tilde k) (T k) (μ k) (lam k) (eps k / 4)
      (Metric.ball 0 r₀) hcomp normCs normU)
    (heps : ∀ k ≥ K₀, eps k < (μ k - lam k) / 4)
    (hdiv : ¬ Summable (fun k : ℕ ↦ eps (k + K₀) / (μ (k + K₀) - 2 * eps (k + K₀))))
    {x₁ x₂ : E}
    (hx₁ : ∀ j : ℕ, nonautOrbit (fun i ↦ h_tilde (i + N)) x₁ j ∈ Metric.ball (0 : E) r₀)
    (hx₂ : ∀ j : ℕ, nonautOrbit (fun i ↦ h_tilde (i + N)) x₂ j ∈ Metric.ball (0 : E) r₀)
    (hproj : complProjCs hcomp (x₁ - x₂) = 0) :
    x₁ = x₂ := by
  by_contra hne
  let y₁ : ℕ → E := nonautOrbit (fun i ↦ h_tilde (i + N)) x₁
  let y₂ : ℕ → E := nonautOrbit (fun i ↦ h_tilde (i + N)) x₂
  have hv₀_ne : complProjU hcomp (x₁ - x₂) ≠ 0 := by
    intro hv0
    have hdiff0 : x₁ - x₂ = 0 := by
      rw [← complProjCs_add_complProjU hcomp (x₁ - x₂), hproj, hv0]
      simp
    exact hne (sub_eq_zero.mp hdiff0)
  have hU_pos : ∀ v : Eu, v ≠ 0 → 0 < normU v := (hPH K₀ le_rfl).2.2.2.2.2.2.1
  have hv₀_pos : 0 < normU (complProjU hcomp (x₁ - x₂)) := hU_pos _ hv₀_ne
  have hlam : ∀ k ≥ K₀, 1 ≤ lam k := fun k hk ↦ (hPH k hk).1
  have hind : ∀ j : ℕ,
      normCs (complProjCs hcomp (y₁ j - y₂ j)) ≤ normU (complProjU hcomp (y₁ j - y₂ j)) ∧
        (∏ i ∈ Finset.range j, (μ (i + N) - eps (i + N) / 4)) *
            normU (complProjU hcomp (x₁ - x₂)) ≤
          normU (complProjU hcomp (y₁ j - y₂ j)) := by
    intro j
    induction j with
    | zero =>
      simp only [y₁, y₂, nonautOrbit_zero, hproj, map_zero, Finset.prod_range_zero, one_mul]
      exact ⟨apply_nonneg normU _, le_rfl⟩
    | succ j ih =>
      have hjN : K₀ ≤ j + N := le_trans hKN (Nat.le_add_left N j)
      have hstep := cone_step_of_isPseudoHyperbolicOn (hPH (j + N) hjN)
        (hx₁ j) (hx₂ j) ih.1
      have hfac_nn : 0 ≤ μ (j + N) - eps (j + N) / 4 := by
        have h1 := hlam (j + N) hjN
        have h2 := heps (j + N) hjN
        have h3 := (hpos (j + N)).2.2
        linarith
      refine ⟨hstep.1, ?_⟩
      rw [Finset.prod_range_succ, mul_assoc]
      calc
        (∏ i ∈ Finset.range j, (μ (i + N) - eps (i + N) / 4)) *
            ((μ (j + N) - eps (j + N) / 4) * normU (complProjU hcomp (x₁ - x₂)))
            = (μ (j + N) - eps (j + N) / 4) *
                ((∏ i ∈ Finset.range j, (μ (i + N) - eps (i + N) / 4)) *
                  normU (complProjU hcomp (x₁ - x₂))) := by ring
        _ ≤ (μ (j + N) - eps (j + N) / 4) * normU (complProjU hcomp (y₁ j - y₂ j)) :=
          mul_le_mul_of_nonneg_left ih.2 hfac_nn
        _ ≤ normU (complProjU hcomp (y₁ (j + 1) - y₂ (j + 1))) := hstep.2
  let q : Seminorm ℝ E := normU.comp (complProjU hcomp)
  obtain ⟨C, hC_nn, hC_le⟩ := seminorm_le_mul_norm_finiteDimensional q
  obtain ⟨J, hJ⟩ := prod_unstable_expansion_unbounded hKN hpos hlam heps hdiv
    ((C * (2 * r₀)) / normU (complProjU hcomp (x₁ - x₂)))
  have hnorm_y : ‖y₁ J - y₂ J‖ ≤ 2 * r₀ := by
    have h1 : ‖y₁ J‖ < r₀ := by simpa only [Metric.mem_ball, dist_zero_right] using hx₁ J
    have h2 : ‖y₂ J‖ < r₀ := by simpa only [Metric.mem_ball, dist_zero_right] using hx₂ J
    exact (norm_sub_le (y₁ J) (y₂ J)).trans (by linarith)
  have hupper : normU (complProjU hcomp (y₁ J - y₂ J)) ≤ C * (2 * r₀) := by
    change q (y₁ J - y₂ J) ≤ C * (2 * r₀)
    exact (hC_le (y₁ J - y₂ J)).trans (mul_le_mul_of_nonneg_left hnorm_y hC_nn)
  have hlower : C * (2 * r₀) < normU (complProjU hcomp (y₁ J - y₂ J)) := by
    have := (div_lt_iff₀ hv₀_pos).mp hJ
    exact this.trans_le (hind J).2
  linarith

private lemma measure_eq_zero_of_complProj_fiber_injective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]
    {Ecs Eu : Submodule ℝ E} (hcomp : IsCompl Ecs Eu) (hfin : 1 ≤ Module.finrank ℝ Eu)
    {A : Set E} (hA_meas : MeasurableSet A)
    (hA_inj : ∀ x₁ ∈ A, ∀ x₂ ∈ A, complProjCs hcomp (x₁ - x₂) = 0 → x₁ = x₂) :
    vol A = 0 := by
  let d₁ : ℕ := Module.finrank ℝ Ecs
  let d₂ : ℕ := Module.finrank ℝ Eu
  let e₁ : EuclideanSpace ℝ (Fin d₁) ≃L[ℝ] Ecs :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d₁])
  let e₂ : EuclideanSpace ℝ (Fin d₂) ≃L[ℝ] Eu :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d₂])
  let Φ₀ : (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃ₗ[ℝ] E :=
    { toFun := fun p ↦ (e₁ p.1 : E) + (e₂ p.2 : E)
      invFun := fun w ↦ (e₁.symm (complProjCs hcomp w), e₂.symm (complProjU hcomp w))
      left_inv := fun ⟨u, v⟩ ↦ by
        have hproj := complProj_unique hcomp (u := e₁ u) (v := e₂ v) rfl
        exact Prod.ext (by dsimp only; rw [hproj.1, e₁.symm_apply_apply])
          (by dsimp only; rw [hproj.2, e₂.symm_apply_apply])
      right_inv := fun w ↦ by
        simp only [e₁.apply_symm_apply, e₂.apply_symm_apply, complProjCs_add_complProjU]
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
        abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul, smul_add,
          RingHom.id_apply] }
  let Φ : (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃L[ℝ] E :=
    Φ₀.toContinuousLinearEquiv
  have : Nontrivial (EuclideanSpace ℝ (Fin d₂)) := by
    have h0 : 0 < d₂ := lt_of_lt_of_le zero_lt_one hfin
    refine ⟨⟨EuclideanSpace.single ⟨0, h0⟩ 1, 0, fun hzero ↦ ?_⟩⟩
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d₂) ↦ x ⟨0, h0⟩) hzero
    simp at this
  have hpre_meas : MeasurableSet (Φ ⁻¹' A) := Φ.continuous.measurable hA_meas
  let μ₁ : Measure (EuclideanSpace ℝ (Fin d₁)) := volume
  let μ₂ : Measure (EuclideanSpace ℝ (Fin d₂)) := volume
  have hvol_prod : (μ₁.prod μ₂) (Φ ⁻¹' A) = 0 := by
    rw [Measure.prod_apply hpre_meas]
    have hfiber_zero : ∀ u : EuclideanSpace ℝ (Fin d₁),
        μ₂ (Prod.mk u ⁻¹' (Φ ⁻¹' A)) = 0 := by
      intro u
      have hsub : (Prod.mk u ⁻¹' (Φ ⁻¹' A)).Subsingleton := by
        intro v₁ hv₁ v₂ hv₂
        have h1 : Φ (u, v₁) ∈ A := hv₁
        have h2 : Φ (u, v₂) ∈ A := hv₂
        have hdiff : Φ (u, v₁) - Φ (u, v₂) = ((e₂ v₁ - e₂ v₂ : Eu) : E) := by
          change ((e₁ u : E) + (e₂ v₁ : E)) - ((e₁ u : E) + (e₂ v₂ : E)) = (e₂ v₁ : E) - (e₂ v₂ : E)
          abel
        have hcs : complProjCs hcomp (Φ (u, v₁) - Φ (u, v₂)) = 0 := by
          rw [hdiff]
          exact complProjCs_of_mem_right hcomp (e₂ v₁ - e₂ v₂).property
        have heq := hA_inj _ h1 _ h2 hcs
        have he2_eq : e₂ v₁ = e₂ v₂ := Subtype.ext (by
          have : (e₁ u : E) + (e₂ v₁ : E) = (e₁ u : E) + (e₂ v₂ : E) := heq
          exact add_left_cancel this)
        exact e₂.injective he2_eq
      rcases hsub.eq_empty_or_singleton with hempty | ⟨v₀, hv₀⟩
      · rw [hempty, measure_empty]
      · rw [hv₀, measure_singleton]
    simp_rw [hfiber_zero, lintegral_zero]
  have hhaar : Measure.IsAddHaarMeasure (vol.map Φ.symm) :=
    Measure.MapLinearEquiv.isAddHaarMeasure vol Φ.symm.toLinearEquiv
  have hac : vol.map Φ.symm ≪ μ₁.prod μ₂ :=
    Measure.absolutelyContinuous_isAddHaarMeasure (vol.map Φ.symm) (μ₁.prod μ₂)
  have hmap_zero : (vol.map Φ.symm) (Φ ⁻¹' A) = 0 := hac hvol_prod
  rw [Measure.map_apply Φ.symm.continuous.measurable hpre_meas] at hmap_zero
  have hset : Φ.symm ⁻¹' (Φ ⁻¹' A) = A := by
    ext x
    simp only [Set.mem_preimage, Φ.apply_symm_apply]
  rwa [hset] at hmap_zero

end ConeAndFubini

section MainTheorem

private lemma continuous_nonautOrbit
    {E : Type*} [TopologicalSpace E] {h : ℕ → E → E} (hc : ∀ k : ℕ, Continuous (h k)) (j : ℕ) :
    Continuous (fun x : E ↦ nonautOrbit h x j) := by
  induction j with
  | zero => exact continuous_id
  | succ j ih => exact (hc j).comp ih

/-- Nonautonomous center-stable avoidance theorem (Mușat and Boumal, 2026, Theorem 2.14) on any
finite-dimensional real normed space equipped with an additive Haar measure `vol`: if each step
map `h k : E → E` is `C¹` and has bijective Fréchet derivative `vol`-almost everywhere, then the
set of initial states whose trajectories converge to any NPH unstable fixed point has `vol`-measure
zero. -/
theorem musat_nonautonomous_center_stable_avoidance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]
    {h : ℕ → E → E} (hC1 : ∀ k : ℕ, ContDiff ℝ 1 (h k))
    (hBij : ∀ k : ℕ, ∀ᵐ x ∂vol, Function.Bijective (fderiv ℝ (h k) x)) :
    vol {x₀ : E | ∃ wStar : E, IsNPHUnstableFixedPoint h wStar ∧
      Filter.Tendsto (nonautOrbit h x₀) Filter.atTop (nhds wStar)} = 0 := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  let trapBall (c : E) (q : ℚ) (N : ℕ) : Set E :=
    {y : E | ∀ j : ℕ, nonautOrbit (fun k ↦ h (k + N)) y j ∈ Metric.ball c (q : ℝ)}
  let Admissible (c : E) (q : ℚ) (N : ℕ) : Prop :=
    ∃ (w₀ : E) (Ecs Eu : Submodule ℝ E) (hcomp : IsCompl Ecs Eu)
      (normCs : Seminorm ℝ Ecs) (normU : Seminorm ℝ Eu)
      (T : ℕ → E →ₗ[ℝ] E) (μ lam eps : ℕ → ℝ) (r₀ : ℝ) (K₀ : ℕ),
      (∀ k : ℕ, h k w₀ = w₀) ∧ 1 ≤ Module.finrank ℝ Eu ∧ 0 < r₀ ∧
      (∀ k : ℕ, 0 < μ k ∧ 0 < lam k ∧ 0 < eps k) ∧
      (∀ k ≥ K₀, IsPseudoHyperbolicOn (shiftDynSystem h w₀ k) (T k) (μ k) (lam k) (eps k / 4)
        (Metric.ball 0 r₀) hcomp normCs normU) ∧
      (∀ k ≥ K₀, eps k < (μ k - lam k) / 4) ∧
      ¬ Summable (fun k : ℕ ↦ eps (k + K₀) / (μ (k + K₀) - 2 * eps (k + K₀))) ∧
      K₀ ≤ N ∧ Metric.ball c (q : ℝ) ⊆ Metric.ball w₀ r₀
  have htrap_meas : ∀ c q N, MeasurableSet (trapBall c q N) := by
    intro c q N
    have heq : trapBall c q N =
        ⋂ j : ℕ, (fun y : E ↦ nonautOrbit (fun k ↦ h (k + N)) y j) ⁻¹'
          Metric.ball c (q : ℝ) := by
      ext y
      simp only [trapBall, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    exact Metric.isOpen_ball.measurableSet.preimage
      (continuous_nonautOrbit (fun k ↦ (hC1 (k + N)).continuous) j).measurable
  have hpiece_null : ∀ (c : E) (q : ℚ) (N : ℕ), Admissible c q N →
      vol ((fun x₀ : E ↦ nonautOrbit h x₀ N) ⁻¹' trapBall c q N) = 0 := by
    rintro c q N ⟨w₀, Ecs, Eu, hcomp, normCs, normU, T, μ, lam, eps, r₀, K₀,
      _, hfin, hr₀, hpos, hPH, heps, hdiv, hKN, hball_sub⟩
    let A : Set E := (fun x : E ↦ x + w₀) ⁻¹' trapBall c q N
    have hA_meas : MeasurableSet A :=
      (htrap_meas c q N).preimage (continuous_id.add continuous_const).measurable
    have hA_inj : ∀ x₁ ∈ A, ∀ x₂ ∈ A, complProjCs hcomp (x₁ - x₂) = 0 → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ hcs
      have htrap_mem : ∀ {x : E}, x ∈ A → ∀ j : ℕ,
          nonautOrbit (fun i ↦ shiftDynSystem h w₀ (i + N)) x j ∈
            Metric.ball (0 : E) r₀ := by
        intro x hx j
        have hx' : nonautOrbit (fun k ↦ h (k + N)) (x + w₀) j ∈ Metric.ball c (q : ℝ) :=
          hx j
        have hmem_w₀ : nonautOrbit (fun k ↦ h (k + N)) (x + w₀) j ∈ Metric.ball w₀ r₀ :=
          hball_sub hx'
        have horb_shift :
            nonautOrbit (fun i ↦ shiftDynSystem h w₀ (i + N)) x j =
              nonautOrbit (fun k ↦ h (k + N)) (x + w₀) j - w₀ := by
          have hfn : (fun i ↦ shiftDynSystem h w₀ (i + N)) =
              shiftDynSystem (fun k ↦ h (k + N)) w₀ := rfl
          rw [hfn]
          exact nonautOrbit_shiftDynSystem (fun k ↦ h (k + N)) w₀ x j
        rw [horb_shift, Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
        exact hmem_w₀
      exact fiber_injective_of_nph_witness hKN hpos hPH heps hdiv
        (htrap_mem hx₁) (htrap_mem hx₂) hcs
    have hA_null : vol A = 0 :=
      measure_eq_zero_of_complProj_fiber_injective vol hcomp hfin hA_meas hA_inj
    have htrap_null : vol (trapBall c q N) = 0 := by
      have hshift : vol A = vol (trapBall c q N) :=
        measure_preimage_add_right vol w₀ (trapBall c q N)
      rwa [hshift] at hA_null
    exact measure_orbit_preimage_eq_zero vol hC1 hBij N htrap_null
  let I : Type _ := {p : D × ℚ × ℕ // Admissible p.1.val p.2.1 p.2.2}
  have : Countable D := hD_count.to_subtype
  have : Countable I := inferInstance
  have hcov : {x₀ : E | ∃ wStar : E, IsNPHUnstableFixedPoint h wStar ∧
      Filter.Tendsto (nonautOrbit h x₀) Filter.atTop (nhds wStar)} ⊆
      ⋃ p : I, (fun x₀ : E ↦ nonautOrbit h x₀ p.val.2.2) ⁻¹'
        trapBall p.val.1.val p.val.2.1 p.val.2.2 := by
    rintro x₀ ⟨wStar, hFP, htend⟩
    rcases hFP with ⟨hwStar_fp, _, Ecs, Eu, hcomp, normCs, normU, T, μ, lam, eps, r₀, K₀,
      hfin, hr₀, hpos, hPH, heps, hdiv⟩
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (r₀ / 4) (by linarith)
    let N : ℕ := max K₀ N₀
    obtain ⟨c, hcD, hc_dist⟩ := hD_dense.exists_dist_lt wStar (by linarith : 0 < r₀ / 8)
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (by linarith : 3 * r₀ / 8 < 7 * r₀ / 8)
    have hball_sub : Metric.ball c (q : ℝ) ⊆ Metric.ball wStar r₀ := by
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      rw [dist_comm] at hc_dist
      exact (dist_triangle y c wStar).trans_lt (by linarith)
    have hadm : Admissible c q N :=
      ⟨wStar, Ecs, Eu, hcomp, normCs, normU, T, μ, lam, eps, r₀, K₀,
        hwStar_fp, hfin, hr₀, hpos, hPH, heps, hdiv, le_max_left K₀ N₀, hball_sub⟩
    refine Set.mem_iUnion.mpr ⟨⟨(⟨c, hcD⟩, q, N), hadm⟩, ?_⟩
    intro j
    have hNj : N₀ ≤ N + j := (le_max_right K₀ N₀).trans (Nat.le_add_right N j)
    have hy_wStar : dist (nonautOrbit (fun k ↦ h (k + N)) (nonautOrbit h x₀ N) j)
        wStar < r₀ / 4 := by
      rw [← nonautOrbit_add h x₀ N j]
      exact hN₀ (N + j) hNj
    rw [Metric.mem_ball]
    calc
      dist (nonautOrbit (fun k ↦ h (k + N)) (nonautOrbit h x₀ N) j) c
          ≤ dist (nonautOrbit (fun k ↦ h (k + N)) (nonautOrbit h x₀ N) j) wStar +
              dist wStar c := dist_triangle _ _ _
      _ < q := by linarith
  exact measure_mono_null hcov
      (measure_iUnion_null fun p ↦ hpiece_null p.val.1.val p.val.2.1 p.val.2.2 p.property)

/-- Zero-dimensional base case: on `EuclideanSpace ℝ (Fin 0)`, no system admits an NPH unstable
fixed point, so the nonautonomous avoidance conclusion holds unconditionally without regularity
assumptions. -/
theorem musat_avoidance_zero_dim
    (h : ℕ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) :
    MeasureTheory.volume
      {x₀ : EuclideanSpace ℝ (Fin 0) |
        ∃ wStar : EuclideanSpace ℝ (Fin 0),
          IsNPHUnstableFixedPoint h wStar ∧
          Filter.Tendsto (nonautOrbit h x₀) Filter.atTop (nhds wStar)} = 0 := by
  have hempty :
      {x₀ : EuclideanSpace ℝ (Fin 0) |
        ∃ wStar : EuclideanSpace ℝ (Fin 0),
          IsNPHUnstableFixedPoint h wStar ∧
          Filter.Tendsto (nonautOrbit h x₀) Filter.atTop (nhds wStar)} = ∅ := by
    ext x₀
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro wStar ⟨_, _, _, Eu, _, _, _, _, _, _, _, _, hfin, _⟩ _
    have hle := Submodule.finrank_le Eu
    rw [finrank_euclideanSpace_fin] at hle
    omega
  rw [hempty, MeasureTheory.measure_empty]

/-- Nonautonomous center-stable avoidance theorem (Mușat and Boumal, 2026, Theorem 2.14) on
`EuclideanSpace ℝ (Fin m)` with Lebesgue measure. -/
theorem musat_nonautonomous_center_stable_avoidance_euclidean {m : ℕ}
    {h : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hC1 : ∀ k : ℕ, ContDiff ℝ 1 (h k))
    (hBij : ∀ k : ℕ,
      ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin m))),
        Function.Bijective (fderiv ℝ (h k) x)) :
    MeasureTheory.volume
      {x₀ : EuclideanSpace ℝ (Fin m) |
        ∃ wStar : EuclideanSpace ℝ (Fin m),
          IsNPHUnstableFixedPoint h wStar ∧
          Filter.Tendsto (nonautOrbit h x₀) Filter.atTop (nhds wStar)} = 0 :=
  musat_nonautonomous_center_stable_avoidance MeasureTheory.volume hC1 hBij

/-- Subset form of nonautonomous center-stable avoidance: for any set `S` of NPH unstable fixed
points of `h`, the set of initial states converging to an element of `S` has measure zero. -/
theorem musat_avoidance_set_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]
    {h : ℕ → E → E} (hC1 : ∀ k : ℕ, ContDiff ℝ 1 (h k))
    (hBij : ∀ k : ℕ, ∀ᵐ x ∂vol, Function.Bijective (fderiv ℝ (h k) x))
    {S : Set E} (hS : ∀ wStar ∈ S, IsNPHUnstableFixedPoint h wStar) :
    vol {x₀ : E | ∃ wStar ∈ S,
      Filter.Tendsto (nonautOrbit h x₀) Filter.atTop (nhds wStar)} = 0 := by
  refine MeasureTheory.measure_mono_null ?_
    (musat_nonautonomous_center_stable_avoidance vol hC1 hBij)
  rintro x₀ ⟨wStar, hwStar, htend⟩
  exact ⟨wStar, hS wStar hwStar, htend⟩

/-- Time-shifted form of nonautonomous center-stable avoidance: for any start time `k₀ : ℕ` and
any set `S` of NPH unstable fixed points of `h`, the set of states at time `k₀` whose forward
trajectories under `fun j ↦ h (j + k₀)` converge to an element of `S` has measure zero. -/
theorem musat_avoidance_set_from_time_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]
    {h : ℕ → E → E} (hC1 : ∀ k : ℕ, ContDiff ℝ 1 (h k))
    (hBij : ∀ k : ℕ, ∀ᵐ x ∂vol, Function.Bijective (fderiv ℝ (h k) x))
    (k₀ : ℕ) {S : Set E} (hS : ∀ wStar ∈ S, IsNPHUnstableFixedPoint h wStar) :
    vol {x₀ : E | ∃ wStar ∈ S,
      Filter.Tendsto (nonautOrbit (fun j ↦ h (j + k₀)) x₀)
        Filter.atTop (nhds wStar)} = 0 :=
  musat_avoidance_set_eq_zero vol (fun j ↦ hC1 (j + k₀)) (fun j ↦ hBij (j + k₀))
    (fun wStar hwStar ↦ (hS wStar hwStar).shiftTime k₀)

end MainTheorem

end Dynamics

end
