module

public import PaperLib.Analysis.Distribution.Lizorkin
public import PaperLib.Analysis.Distribution.SphereRadialDeriv

import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Multi-Layer Distributions on the Unit Sphere

This module develops multi-layer tempered distributions `TemperedDistribution.IsMultiLayer`
supported on `Metric.sphere (0 : E) 1`, proves the annular bump scaling exhaustion theorem and
radial-spherical product uniqueness on the sphere, establishes the equivalence of the multi-layer
representation with classical test-function pairing, spherical jet vanishing, radial Taylor jet
extension, Schwartz's poly-Helmholtz division equation `(‖ξ‖² - 1)^(N + 1) T = 0`, and the
Fourier-Laplacian equation `(1 + Δ)^(N + 1) u = 0`, and proves uniqueness of single-layer
coefficients together with strict filtration sharpness witnesses.

## Main declarations

* `TemperedDistribution.IsMultiLayer`, `TemperedDistribution.multiLayerSubmodule`: multi-layer
  predicate and filtration of `ℂ`-linear submodules `𝓜𝓛_N(S^{d-1}) ⊆ 𝓢'(E, ℂ)`.
* `TemperedDistribution.apply_eq_zero_of_dsupport_subset_sphere_of_eq_norm_sub_one_pow_mul`,
  `TemperedDistribution.exists_isMultiLayer_of_dsupport_subset_sphere`,
  `TemperedDistribution.eq_of_dsupport_subset_sphere_of_radial_product_eq`: annular bump scaling,
  exhaustion of sphere-supported tempered distributions, and radial-spherical product uniqueness.
* `TemperedDistribution.isMultiLayer_iff_toDistribution`,
  `TemperedDistribution.isMultiLayer_iff_forall_eq_zero_of_radialDeriv_eq_zero_on_sphere`,
  `TemperedDistribution.isMultiLayer_iff_eq_jetExtendCLM`,
  `TemperedDistribution.isMultiLayer_iff_smulLeftCLM_normSq_sub_one_pow_eq_zero`,
  `TemperedDistribution.isMultiLayer_fourierPhysCLM_iff_one_add_laplacian_iterate_eq_zero`:
  classical, jet-vanishing, jet-extension, poly-Helmholtz division, and Fourier-Laplacian
  characterizations.
* `TemperedDistribution.eq_of_sum_iterate_sphereRadialDerivCLM_eq`,
  `TemperedDistribution.isMultiLayer_iterate_sphereRadialDerivCLM_delta`,
  `TemperedDistribution.not_isMultiLayer_succ_iterate_sphereRadialDerivCLM_delta`: uniqueness of
  single-layer coefficients and strict filtration sharpness witnesses.

## References

* David Lee, *A generalized Liouville theorem via division*, arXiv:2607.00863 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Laplacian NNReal RealInnerProductSpace SchwartzMap Topology

namespace TemperedDistribution
section MultiLayer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Predicate characterizing multi-layer tempered distributions on `Metric.sphere (0 : E) 1` of
order at most `N`: `T = ∑ k : Fin (N + 1), (sphereRadialDerivCLM E)^[k.1] (S k)` with each `S k`
single-layer on `Metric.sphere (0 : E) 1`. -/
@[expose]
def IsMultiLayer (N : ℕ) (T : 𝓢'(E, ℂ)) : Prop :=
  ∃ S : Fin (N + 1) → 𝓢'(E, ℂ),
    (∀ k, (S k).IsSingleLayer) ∧ T = ∑ k : Fin (N + 1), (sphereRadialDerivCLM E)^[k.val] (S k)

/-- Definitional unfolding of `TemperedDistribution.IsMultiLayer`. -/
theorem isMultiLayer_def (N : ℕ) (T : 𝓢'(E, ℂ)) :
    T.IsMultiLayer N ↔ ∃ S : Fin (N + 1) → 𝓢'(E, ℂ),
      (∀ k, (S k).IsSingleLayer) ∧
        T = ∑ k : Fin (N + 1), (sphereRadialDerivCLM E)^[k.val] (S k) := Iff.rfl

theorem isMultiLayer_iff (N : ℕ) (T : 𝓢'(E, ℂ)) :
    T.IsMultiLayer N ↔ ∃ S : Fin (N + 1) → 𝓢'(E, ℂ),
      (∀ k, (S k).IsSingleLayer) ∧
        T = ∑ k : Fin (N + 1), (sphereRadialDerivCLM E)^[k.val] (S k) := Iff.rfl

/-- The zero tempered distribution is single-layer on `Metric.sphere (0 : E) 1`. -/
theorem isSingleLayer_zero : (0 : 𝓢'(E, ℂ)).IsSingleLayer := ⟨0, fun _ ↦ by simp⟩

/-- Single-layer distributions on `Metric.sphere (0 : E) 1` are closed under addition. -/
theorem IsSingleLayer.add {T₁ T₂ : 𝓢'(E, ℂ)} (h₁ : T₁.IsSingleLayer)
    (h₂ : T₂.IsSingleLayer) : (T₁ + T₂).IsSingleLayer := by
  rcases h₁ with ⟨S₁, hS₁⟩; rcases h₂ with ⟨S₂, hS₂⟩
  exact ⟨S₁ + S₂, fun φ ↦ by simp [hS₁ φ, hS₂ φ]⟩

/-- Single-layer distributions on `Metric.sphere (0 : E) 1` are closed under scalar
multiplication. -/
theorem IsSingleLayer.smul (c : ℂ) {T : 𝓢'(E, ℂ)} (hT : T.IsSingleLayer) :
    (c • T).IsSingleLayer := by rcases hT with ⟨S, hS⟩; exact ⟨c • S, fun φ ↦ by simp [hS φ]⟩

/-- Single-layer distributions on `Metric.sphere (0 : E) 1` are closed under subtraction. -/
theorem IsSingleLayer.sub {T₁ T₂ : 𝓢'(E, ℂ)} (h₁ : T₁.IsSingleLayer)
    (h₂ : T₂.IsSingleLayer) : (T₁ - T₂).IsSingleLayer := by
  rcases h₁ with ⟨S₁, hS₁⟩; rcases h₂ with ⟨S₂, hS₂⟩
  exact ⟨S₁ - S₂, fun φ ↦ by simp [hS₁ φ, hS₂ φ]⟩

variable (E) in
/-- `ℂ`-linear submodule `𝓜𝓛_N(S^{d-1}) ⊆ 𝓢'(E, ℂ)` of multi-layer distributions of order at most
`N`. -/
@[expose]
def multiLayerSubmodule (N : ℕ) : Submodule ℂ 𝓢'(E, ℂ) where
  carrier := {T : 𝓢'(E, ℂ) | T.IsMultiLayer N}
  zero_mem' := ⟨0, fun _ ↦ isSingleLayer_zero,
    (Finset.sum_eq_zero fun k _ ↦ by
      rw [← FunLike.coe_pow_eq_iterate]; exact map_zero ((sphereRadialDerivCLM E) ^ k.val)).symm⟩
  add_mem' {T₁ T₂} h₁ h₂ := by
    rcases h₁ with ⟨S₁, hS₁, rfl⟩; rcases h₂ with ⟨S₂, hS₂, rfl⟩
    refine ⟨fun k ↦ S₁ k + S₂ k, fun k ↦ (hS₁ k).add (hS₂ k), ?_⟩
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← FunLike.coe_pow_eq_iterate]
    exact (map_add ((sphereRadialDerivCLM E) ^ k.val) _ _).symm
  smul_mem' c {T} hT := by
    rcases hT with ⟨S, hS, rfl⟩
    refine ⟨fun k ↦ c • S k, fun k ↦ (hS k).smul c, ?_⟩
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← FunLike.coe_pow_eq_iterate]
    exact (map_smul ((sphereRadialDerivCLM E) ^ k.val) c _).symm

@[simp, grind =]
theorem mem_multiLayerSubmodule_iff (N : ℕ) (T : 𝓢'(E, ℂ)) :
    T ∈ multiLayerSubmodule E N ↔ T.IsMultiLayer N := Iff.rfl

/-- Order-`0` multi-layer distributions coincide with single-layer distributions on the sphere. -/
theorem isMultiLayer_zero_iff_isSingleLayer (T : 𝓢'(E, ℂ)) :
    T.IsMultiLayer 0 ↔ T.IsSingleLayer :=
  ⟨fun ⟨S, hS, hEq⟩ ↦ hEq ▸ by simpa [Fin.sum_univ_one] using hS 0,
    fun hT ↦ ⟨fun _ ↦ T, fun _ ↦ hT, by simp⟩⟩

/-- Monotonicity of the multi-layer filtration: if `N ≤ M` and `T.IsMultiLayer N`, then
`T.IsMultiLayer M`. -/
theorem IsMultiLayer.mono {N M : ℕ} {T : 𝓢'(E, ℂ)} (hT : T.IsMultiLayer N) (hNM : N ≤ M) :
    T.IsMultiLayer M := by
  rcases hT with ⟨S, hS, rfl⟩
  let S' : Fin (M + 1) → 𝓢'(E, ℂ) := fun k ↦ if hk : k.val < N + 1 then S ⟨k.val, hk⟩ else 0
  refine ⟨S', fun k ↦ by dsimp [S']; split_ifs with hk; exacts [hS ⟨k.val, hk⟩, isSingleLayer_zero],
    ?_⟩
  have hsplit : (∑ k : Fin (M + 1), (sphereRadialDerivCLM E)^[k.val] (S' k)) =
      ∑ i ∈ Finset.range (M + 1),
        if hi : i < N + 1 then (sphereRadialDerivCLM E)^[i] (S ⟨i, hi⟩) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun i ↦ if hi : i < N + 1 then (sphereRadialDerivCLM E)^[i] (S ⟨i, hi⟩) else 0) (M + 1)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [S']; split_ifs with hk
    · rfl
    · rw [← FunLike.coe_pow_eq_iterate]; exact map_zero ((sphereRadialDerivCLM E) ^ k.val)
  rw [hsplit, ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hNM 1))
    (fun i _ hi ↦ by rw [Finset.mem_range] at hi; simp [hi]),
    ← Fin.sum_univ_eq_sum_range
      (fun i ↦ if hi : i < N + 1 then (sphereRadialDerivCLM E)^[i] (S ⟨i, hi⟩) else 0) (N + 1)]
  refine Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]

private theorem dsupport_add_subset {T₁ T₂ : 𝓢'(E, ℂ)} {K : Set E} (hK : IsClosed K)
    (h₁ : Distribution.dsupport T₁ ⊆ K) (h₂ : Distribution.dsupport T₂ ⊆ K) :
    Distribution.dsupport (T₁ + T₂) ⊆ K := by
  have hvan : Distribution.IsVanishingOn (T₁ + T₂) Kᶜ := fun φ hφ ↦ by
    simp [isVanishingOn_of_dsupport_subset h₁ Subset.rfl φ hφ,
      isVanishingOn_of_dsupport_subset h₂ Subset.rfl φ hφ]
  simpa using ((Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _
    hK.isOpen_compl).mp hvan).symm.subset_compl_left

private theorem dsupport_sum_subset {ι : Type*} (s : Finset ι) (f : ι → 𝓢'(E, ℂ)) {K : Set E}
    (hK : IsClosed K) (hf : ∀ i ∈ s, Distribution.dsupport (f i) ⊆ K) :
    Distribution.dsupport ((∑ i ∈ s, f i : 𝓢'(E, ℂ))) ⊆ K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,
      (Distribution.TemperedDistribution.dsupport_eq_empty_iff (T := (0 : 𝓢'(E, ℂ)))).mpr rfl]
    exact Set.empty_subset K
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dsupport_add_subset hK (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every multi-layer distribution on `E` has distributional support contained in
`Metric.sphere (0 : E) 1`. -/
theorem IsMultiLayer.dsupport_subset_sphere {N : ℕ} {T : 𝓢'(E, ℂ)} (hT : T.IsMultiLayer N) :
    Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1 := by
  rcases hT with ⟨S, hS, rfl⟩
  refine dsupport_sum_subset (Finset.univ : Finset (Fin (N + 1))) _ isClosed_sphere fun k _ ↦ ?_
  exact (dsupport_iterate_sphereRadialDerivCLM_subset k.val (S k)).trans
    ((isSingleLayer_iff_dsupport_subset_and_forall_eq_zero (S k)).mp (hS k)).1

/-- The origin `0` never belongs to the distributional support of a multi-layer distribution. -/
theorem IsMultiLayer.zero_notMem_dsupport {N : ℕ} {T : 𝓢'(E, ℂ)} (hT : T.IsMultiLayer N) :
    (0 : E) ∉ Distribution.dsupport T := fun h0 ↦ by
  have hmem := hT.dsupport_subset_sphere h0; simp at hmem

/-- **Classical test-function characterization of `IsMultiLayer`**: `T.IsMultiLayer N` if and only
if `toDistribution (⊤ : Opens E) T` agrees on `𝓓((⊤ : Opens E), ℝ)` with a sum of iterated radial
derivatives of pushed-forward sphere distributions. -/
theorem isMultiLayer_iff_toDistribution (N : ℕ) (T : 𝓢'(E, ℂ)) :
    T.IsMultiLayer N ↔
      ∃ S : Fin (N + 1) → SphereDistribution E, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        toDistribution (⊤ : Opens E) T φ =
          ∑ k : Fin (N + 1),
            toDistribution (⊤ : Opens E)
              ((sphereRadialDerivCLM E)^[k.val] (S k).toTemperedDistribution) φ := by
  constructor
  · rintro ⟨U, hU, rfl⟩; choose S hS using hU
    have hU_eq : ∀ k, U k = (S k).toTemperedDistribution := fun k ↦ by ext ψ; exact hS k ψ
    refine ⟨S, fun φ ↦ ?_⟩; simp_rw [← hU_eq, map_sum, sum_apply]
  · rintro ⟨S, hS⟩
    refine ⟨fun k ↦ (S k).toTemperedDistribution,
      fun k ↦ (S k).isSingleLayer_toTemperedDistribution, ?_⟩
    apply toDistribution_injective; ext φ; rw [hS φ, map_sum, sum_apply]

/-- Euclidean standard-coordinate classical test-function characterization of `IsMultiLayer` on
`EuclideanSpace ℝ (Fin d)` via `euclideanRadialDerivCLM d`. -/
theorem isMultiLayer_euclidean_iff_toDistribution {d : ℕ} (N : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    T.IsMultiLayer N ↔
      ∃ S : Fin (N + 1) → SphereDistribution (EuclideanSpace ℝ (Fin d)),
        ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
          toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) T φ =
            ∑ k : Fin (N + 1),
              toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
                ((euclideanRadialDerivCLM d)^[k.val] (S k).toTemperedDistribution) φ := by
  rw [isMultiLayer_iff_toDistribution]
  refine exists_congr fun S ↦ forall_congr' fun φ ↦
    Iff.of_eq (congrArg (toDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) T φ = ·) ?_)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iterate_euclideanRadialDerivCLM_eq_of_dsupport_subset_annulus
    ((S k).dsupport_toTemperedDistribution_subset.trans fun ξ hξ ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hξ; exact ⟨by linarith, by linarith⟩) k.val]

end MultiLayer
end TemperedDistribution

section SharedHelpers

private theorem iteratedDeriv_ofReal_comp_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ (f s : ℂ)) t = ((iteratedDeriv m f t : ℝ) : ℂ) := by
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
    have hd : DifferentiableAt ℝ (iteratedDeriv m f) t :=
      (hf.differentiable_iteratedDeriv m (by
        exact_mod_cast (ENat.natCast_lt_top m : (m : ℕ∞) < ⊤))).differentiableAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv

private theorem iteratedDeriv_sub_one_pow_complex (m k : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ ((s - 1 : ℂ) ^ k)) t =
      ((k.descFactorial m : ℂ) * (t - 1 : ℂ) ^ (k - m)) := by
  have hreal : (fun s : ℝ ↦ ((s - 1 : ℂ) ^ k)) =
      fun s : ℝ ↦ (((s - 1) ^ k : ℝ) : ℂ) := by ext s; push_cast; rfl
  have hf : ContDiff ℝ ∞ (fun s : ℝ ↦ (s - 1) ^ k) := (contDiff_id.sub contDiff_const).pow k
  rw [hreal, iteratedDeriv_ofReal_comp_eq hf m t]
  have hsub : iteratedDeriv m (fun s : ℝ ↦ (s - 1) ^ k) t =
      (k.descFactorial m : ℝ) * (t - 1) ^ (k - m) := by
    have h1 := congrFun (iteratedDeriv_comp_sub_const (f := fun u : ℝ ↦ u ^ k) (n := m) (s := 1)) t
    change iteratedDeriv m (fun s : ℝ ↦ (s - 1) ^ k) t =
      iteratedDeriv m (fun u : ℝ ↦ u ^ k) (t - 1) at h1
    rw [h1]
    exact iteratedDeriv_pow k m
  rw [hsub]; push_cast; rfl

private theorem iteratedDeriv_sub_one_pow_div_factorial_one (j k : ℕ) :
    iteratedDeriv j (fun s : ℝ ↦ (((s - 1) ^ k / k.factorial : ℝ) : ℂ)) 1 =
      if j = k then 1 else 0 := by
  have hfun : (fun s : ℝ ↦ (((s - 1) ^ k / k.factorial : ℝ) : ℂ)) =
      fun s : ℝ ↦ ((s - 1 : ℂ) ^ k) / (k.factorial : ℂ) := by ext s; push_cast; rfl
  rw [hfun, iteratedDeriv_div_const, iteratedDeriv_sub_one_pow_complex]
  have hsub0 : ((1 : ℝ) : ℂ) - 1 = 0 := by norm_num
  rw [hsub0]
  by_cases hjk : j = k
  · subst hjk; simp [Nat.descFactorial_self, Nat.factorial_ne_zero j]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim)]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]

private def sphereCutoffMulSmooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℂ} (hF : ContDiffOn ℝ ∞ F ({0}ᶜ)) : 𝓢(E, ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun ξ : E ↦ (sphereCutoff E ξ : ℂ) * F ξ)
    (hasCompactSupport_sphereCutoff.mono fun _ hξ h0 ↦ hξ (by simp [h0]))
    (contDiff_iff_contDiffAt.mpr fun ξ ↦ by
      by_cases hξ : ξ = 0
      · subst hξ
        exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
            fun _ hη ↦ by simp [sphereCutoff_eq_zero_of_norm_le (mem_ball_zero_iff.mp hη).le])
      · exact ((Complex.ofRealCLM.contDiff.comp contDiff_sphereCutoff).contDiffAt.mul
          (hF.contDiffAt (isOpen_compl_singleton.mem_nhds hξ))))

@[simp]
private theorem sphereCutoffMulSmooth_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℂ}
    (hF : ContDiffOn ℝ ∞ F ({0}ᶜ)) (ξ : E) :
    sphereCutoffMulSmooth hF ξ = (sphereCutoff E ξ : ℂ) * F ξ :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

end SharedHelpers
private theorem contDiffOn_norm_compl_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ContDiffOn ℝ ∞ (fun ξ : E ↦ ‖ξ‖) ({0}ᶜ) :=
  fun _ hξ ↦ (contDiffAt_norm ℝ hξ).contDiffWithinAt

namespace TemperedDistribution
section ScalingAndEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_bound_on_compact_set {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, f x ≤ C := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  · obtain ⟨x₀, -, hx₀⟩ := hK.exists_isMaxOn hne hf
    exact ⟨max 0 (f x₀), le_max_left _ _, fun x hx ↦ (hx₀ hx).trans (le_max_right _ _)⟩

/-- **Annular bump scaling lemma**: every `T : 𝓢'(E, ℂ)` with
`Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1` admits an order `M : ℕ` such that `T φ = 0`
whenever `φ` factors on `{ξ | 3 / 4 < ‖ξ‖ ∧ ‖ξ‖ < 5 / 4}` as `(‖ξ‖ - 1)^(M + 1) * H ξ` with `H`
smooth away from `0`. -/
theorem apply_eq_zero_of_dsupport_subset_sphere_of_eq_norm_sub_one_pow_mul {T : 𝓢'(E, ℂ)}
    (hT : Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1) :
    ∃ M : ℕ, ∀ (φ : 𝓢(E, ℂ)) {H : E → ℂ}, ContDiffOn ℝ ∞ H ({0}ᶜ) →
      (∀ ξ : E, 3 / 4 < ‖ξ‖ → ‖ξ‖ < 5 / 4 →
        φ ξ = ((‖ξ‖ - 1 : ℝ) : ℂ) ^ (M + 1) * H ξ) →
      T φ = 0 := by
  obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ)
    ((normSeminorm ℂ ℂ).comp (T : 𝓢(E, ℂ) →L[ℂ] ℂ).toLinearMap)
    (continuous_norm.comp (T : 𝓢(E, ℂ) →L[ℂ] ℂ).continuous)
  let M : ℕ := s.sup Prod.snd
  refine ⟨M, fun φ {H} hH hφH ↦ ?_⟩
  let H₀ : 𝓢(E, ℂ) := sphereCutoffMulSmooth hH
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let Θ : ℝ → ℝ := fun u ↦ b u * u ^ (M + 1)
  have hΘ_smooth : ContDiff ℝ ∞ Θ := b.contDiff.mul (contDiff_id.pow (M + 1))
  have hΘ_comp : HasCompactSupport Θ := b.hasCompactSupport.mono fun u hu h0 ↦
    hu (by dsimp [Θ]; rw [h0, zero_mul])
  have hΘ_bound : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, ‖iteratedDeriv j Θ u‖ ≤ B := fun j ↦ by
    have hsupp_j : Function.support (iteratedDeriv j Θ) ⊆ tsupport Θ := fun u hu ↦ by
      by_contra hnot
      have hev : Θ =ᶠ[𝓝 u] 0 := Filter.eventually_of_mem
        (isClosed_closure.isOpen_compl.mem_nhds hnot) fun _ hv ↦ image_eq_zero_of_notMem_tsupport hv
      exact hu (by simpa using hev.iteratedDeriv_eq j)
    have hcomp_j : HasCompactSupport (iteratedDeriv j Θ) :=
      HasCompactSupport.of_support_subset_isCompact hΘ_comp.isCompact hsupp_j
    obtain ⟨B, hB⟩ := (hΘ_smooth.continuous_iteratedDeriv j
      (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport (hcomp_j.comp_left norm_zero)
    exact ⟨max 0 B, le_max_left _ _, fun u ↦ (hB (mem_range_self u)).trans (le_max_right _ _)⟩
  choose BΘ hBΘ0 hBΘ using hΘ_bound
  let CΘ : ℝ := ∑ j ∈ Finset.range (M + 1), BΘ j
  have hCΘ0 : 0 ≤ CΘ := Finset.sum_nonneg fun j _ ↦ hBΘ0 j
  have hBΘ_le : ∀ j ≤ M, ∀ u : ℝ, ‖iteratedDeriv j Θ u‖ ≤ CΘ := fun j hj u ↦
    (hBΘ j u).trans (Finset.single_le_sum (fun i _ ↦ hBΘ0 i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  let ν : E → ℝ := fun ξ ↦ ‖ξ‖ - 1
  have hν_smooth : ContDiffOn ℝ ∞ ν ({0}ᶜ) := contDiffOn_norm_compl_zero.sub contDiffOn_const
  let K_ann : Set E := {ξ : E | 1 / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 3 / 2}
  have hK_ann : IsCompact K_ann :=
    (isCompact_closedBall (0 : E) (3 / 2)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun _ hξ ↦ mem_closedBall_zero_iff.mpr hξ.2
  have hK_sub : K_ann ⊆ ({0}ᶜ : Set E) := fun ξ hξ h0 ↦ by
    rw [mem_singleton_iff] at h0; subst h0; have := hξ.1; norm_num at this
  choose Dν _ hDν using fun j : ℕ ↦ exists_bound_on_compact_set hK_ann
    (((hν_smooth.continuousOn_iteratedFDerivWithin (m := j) (mod_cast le_top)
      isOpen_compl_singleton.uniqueDiffOn).norm).mono hK_sub)
  let S_D : Finset ℝ := insert 1 ((Finset.Icc 1 M).image Dν)
  let D : ℝ := S_D.max' (Finset.insert_nonempty _ _)
  have hD1 : 1 ≤ D := Finset.le_max' S_D 1 (Finset.mem_insert_self _ _)
  let θ : ℝ → ℝ → ℝ := fun δ u ↦ b (δ⁻¹ * u) * u ^ (M + 1)
  have hθ_eq : ∀ {δ : ℝ}, 0 < δ → ∀ u : ℝ, θ δ u = δ ^ (M + 1) * Θ (δ⁻¹ * u) := by
    intro δ hδ u; dsimp [θ, Θ]
    have hu : u = δ * (δ⁻¹ * u) := (mul_inv_cancel_left₀ hδ.ne' u).symm
    conv_lhs => rhs; rw [hu]
    rw [mul_pow]; ring
  have hθ_deriv_le : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ j ≤ M, ∀ u : ℝ,
      ‖iteratedFDeriv ℝ j (θ δ) u‖ ≤ CΘ * δ := by
    intro δ hδ hδ1 j hj u
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hfun : θ δ = fun v : ℝ ↦ δ ^ (M + 1) * Θ (δ⁻¹ * v) := funext (hθ_eq hδ)
    rw [hfun, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul (hΘ_smooth.of_le (mod_cast le_top)) δ⁻¹,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hδ _),
      abs_of_pos (pow_pos (inv_pos.mpr hδ) _), ← Real.norm_eq_abs]
    have hpow_δ : δ ^ (M + 1) * ((δ⁻¹) ^ j * ‖iteratedDeriv j Θ (δ⁻¹ * u)‖) =
        δ ^ (M + 1 - j) * ‖iteratedDeriv j Θ (δ⁻¹ * u)‖ := by
      have hsplit : M + 1 = (M + 1 - j) + j := (Nat.sub_add_cancel (by omega)).symm
      rw [hsplit, pow_add]
      have hsubj : M + 1 - j + j - j = M + 1 - j := Nat.add_sub_cancel _ _
      rw [hsubj]
      calc δ ^ (M + 1 - j) * δ ^ j * ((δ⁻¹) ^ j * ‖iteratedDeriv j Θ (δ⁻¹ * u)‖)
          = δ ^ (M + 1 - j) * ((δ * δ⁻¹) ^ j * ‖iteratedDeriv j Θ (δ⁻¹ * u)‖) := by
            rw [mul_pow]; ring
        _ = δ ^ (M + 1 - j) * ‖iteratedDeriv j Θ (δ⁻¹ * u)‖ := by
            rw [mul_inv_cancel₀ hδ.ne', one_pow, one_mul]
    rw [hpow_δ]
    have hpow_le : δ ^ (M + 1 - j) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ.le hδ1 (by omega)
    calc δ ^ (M + 1 - j) * ‖iteratedDeriv j Θ (δ⁻¹ * u)‖
        ≤ δ ^ 1 * CΘ := mul_le_mul hpow_le (hBΘ_le j hj _) (norm_nonneg _) (by positivity)
      _ = CΘ * δ := by ring
  let Km : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * (((i.factorial : ℝ) * CΘ * D ^ i) * SchwartzMap.seminorm ℂ 0 (m - i) H₀)
  have hKm0 : ∀ m, 0 ≤ Km m := fun m ↦ Finset.sum_nonneg fun i _ ↦ by
    have := apply_nonneg (SchwartzMap.seminorm ℂ 0 (m - i)) H₀; positivity
  let Ktot : ℝ := ∑ p ∈ s, 2 ^ p.1 * Km p.2
  have hKtot0 : 0 ≤ Ktot := Finset.sum_nonneg fun p _ ↦ mul_nonneg (by positivity) (hKm0 p.2)
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_); rw [zero_add]
  let denom : ℝ := (C : ℝ) * Ktot + 1
  have hdenom : 0 < denom := by positivity
  let δ : ℝ := min (1 / 8) (ε / denom)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hdenom)
  have hδ_le_eighth : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := hδ_le_eighth.trans (by norm_num)
  let gδ : E → ℂ := fun ξ ↦ ((θ δ (ν ξ) : ℝ) : ℂ)
  have hgδ_zero_ann : ∀ ξ : E, |‖ξ‖ - 1| ≥ δ → gδ ξ = 0 := fun ξ hξ ↦ by
    dsimp [gδ, θ, ν]
    have hb0 : b (δ⁻¹ * (‖ξ‖ - 1)) = 0 := b.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hδ_pos),
        show b.rOut = 1 by rfl]
      exact (le_inv_mul_iff₀ hδ_pos).mpr (by linarith))
    simp [hb0]
  have hgδ_smooth : ContDiff ℝ ∞ gδ := by
    rw [contDiff_iff_contDiffAt]; intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)] with η hη
      have hlt : ‖η‖ < 1 / 2 := mem_ball_zero_iff.mp hη
      exact hgδ_zero_ann η (by rw [abs_of_nonpos (by linarith)]; linarith)
    · have hθ_s : ContDiff ℝ ∞ (θ δ) :=
        (b.contDiff.comp (contDiff_const.mul contDiff_id)).mul (contDiff_id.pow (M + 1))
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
        (hθ_s.contDiffAt.comp ξ ((contDiffAt_norm ℝ hξ).sub contDiffAt_const))
  have hgδ_comp : HasCompactSupport gδ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (3 / 2))
      fun ξ hξ ↦ mem_closedBall_zero_iff.mpr <| by
        by_contra hlt; exact hξ (hgδ_zero_ann ξ (by rw [abs_of_nonneg (by linarith)]; linarith))
  let ψδ : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ gδ H₀
  have hψδ_eq : T φ = T ψδ := by
    refine apply_eq_apply_of_eventuallyEq (Filter.eventuallyEq_of_mem
      ((isOpen_lt (continuous_abs.comp (continuous_norm.sub continuous_const))
        continuous_const).mem_nhdsSet.mpr (hT.trans fun ξ hξ ↦ by
          rw [Metric.mem_sphere, dist_zero_right] at hξ
          change |‖ξ‖ - 1| < δ / 2; rw [hξ, sub_self, abs_zero]; positivity)) fun ξ hξ ↦ ?_)
    have habs : |‖ξ‖ - 1| < δ / 2 := hξ; rw [abs_lt] at habs
    have h1 : 3 / 4 < ‖ξ‖ := by linarith
    have h2 : ‖ξ‖ < 5 / 4 := by linarith
    rw [hφH ξ h1 h2, SchwartzMap.smulLeftCLM_apply_apply (hgδ_comp.hasTemperateGrowth hgδ_smooth),
      smul_eq_mul]
    have hb1 : b (δ⁻¹ * (‖ξ‖ - 1)) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul,
        abs_of_pos (inv_pos.mpr hδ_pos), show b.rIn = 1 / 2 by rfl]
      refine (inv_mul_le_iff₀ hδ_pos).mpr ?_
      rw [abs_le]; exact ⟨by linarith, by linarith⟩)
    dsimp [gδ, θ, ν, H₀]
    rw [sphereCutoffMulSmooth_apply, sphereCutoff_eq_one_of_norm_mem_Icc h1.le h2.le, hb1]
    push_cast; simp
  have hψδ_sem : ∀ (k m : ℕ), m ≤ M →
      SchwartzMap.seminorm ℂ k m ψδ ≤ (2 ^ k * Km m) * δ := by
    intro k m hm
    have hcoe : (ψδ : E → ℂ) = fun ξ ↦ gδ ξ * H₀ ξ := funext fun ξ ↦ by
      rw [SchwartzMap.smulLeftCLM_apply_apply (hgδ_comp.hasTemperateGrowth hgδ_smooth),
        smul_eq_mul]
    have htsupp_ball : tsupport (ψδ : E → ℂ) ⊆ Metric.ball (0 : E) 2 := by
      rw [hcoe]
      have hH₀_sc : tsupport (H₀ : E → ℂ) ⊆ tsupport (sphereCutoff E) :=
        closure_minimal (fun ξ hξ ↦ subset_closure fun hc0 ↦ hξ (by
          dsimp [H₀]; rw [sphereCutoffMulSmooth_apply, hc0, Complex.ofReal_zero, zero_mul]))
          isClosed_closure
      have hmul_sub : tsupport (fun ξ : E ↦ gδ ξ * H₀ ξ) ⊆ tsupport (H₀ : E → ℂ) :=
        tsupport_mul_subset_right (f := gδ) (g := (H₀ : E → ℂ))
      exact ((hmul_sub.trans hH₀_sc).trans tsupport_sphereCutoff_subset_annulus).trans fun ξ hξ ↦
        mem_ball_zero_iff.mpr (by linarith [hξ.2])
    have h0m : SchwartzMap.seminorm ℂ 0 m ψδ ≤ Km m * δ := by
      refine SchwartzMap.seminorm_le_bound ℂ 0 m ψδ (mul_nonneg (hKm0 m) hδ_pos.le) fun ξ ↦ ?_
      simp only [pow_zero, one_mul, hcoe]
      by_cases hξ_ann : ξ ∈ K_ann
      · have hξ0 : ξ ∈ ({0}ᶜ : Set E) := hK_sub hξ_ann
        rw [← iteratedFDerivWithin_of_isOpen m isOpen_compl_singleton hξ0]
        refine (norm_iteratedFDerivWithin_mul_le hgδ_smooth.contDiffOn
          (H₀.smooth ⊤).contDiffOn isOpen_compl_singleton.uniqueDiffOn hξ0
          (mod_cast le_top)).trans ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i ≤ m := Finset.mem_range_succ_iff.mp hi
        have hiM : i ≤ M := him.trans hm
        have h_gδ : ‖iteratedFDerivWithin ℝ i gδ ({0}ᶜ) ξ‖ ≤
            ((i.factorial : ℝ) * CΘ * D ^ i) * δ := by
          have hθ_s : ContDiff ℝ ∞ (θ δ) :=
            (b.contDiff.comp (contDiff_const.mul contDiff_id)).mul (contDiff_id.pow (M + 1))
          have hofR : gδ = Complex.ofRealCLM ∘ ((θ δ) ∘ ν) := rfl
          have hcomp_s : ContDiffOn ℝ ∞ ((θ δ) ∘ ν) ({0}ᶜ) :=
            hθ_s.contDiffOn.comp hν_smooth (Set.mapsTo_univ _ _)
          have h1 : ‖iteratedFDerivWithin ℝ i gδ ({0}ᶜ) ξ‖ ≤
              ‖iteratedFDerivWithin ℝ i ((θ δ) ∘ ν) ({0}ᶜ) ξ‖ := by
            rw [hofR]
            have hle := Complex.ofRealCLM.norm_iteratedFDerivWithin_comp_left (n := i)
              (hcomp_s ξ hξ0) isOpen_compl_singleton.uniqueDiffOn hξ0 (mod_cast le_top)
            have hop : ‖Complex.ofRealCLM‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
            exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) hop)
          have h2 : ‖iteratedFDerivWithin ℝ i ((θ δ) ∘ ν) ({0}ᶜ) ξ‖ ≤
              (i.factorial : ℝ) * (CΘ * δ) * D ^ i := by
            refine norm_iteratedFDerivWithin_comp_le hθ_s.contDiffOn hν_smooth (by simp)
              uniqueDiffOn_univ isOpen_compl_singleton.uniqueDiffOn (Set.mapsTo_univ _ _) hξ0
              (fun j hj ↦ ?_) (fun j hj1 hji ↦ ?_)
            · rw [iteratedFDerivWithin_univ]
              exact hθ_deriv_le hδ_pos hδ_le_one j (hj.trans hiM) (ν ξ)
            · exact ((hDν j ξ hξ_ann).trans
                (Finset.le_max' S_D (Dν j) (Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem Dν (Finset.mem_Icc.mpr ⟨hj1, hji.trans hiM⟩))))).trans
                (le_self_pow₀ hD1 (Nat.ne_of_gt hj1))
          exact (h1.trans h2).trans_eq (by ring)
        have h_H₀ : ‖iteratedFDerivWithin ℝ (m - i) (H₀ : E → ℂ) ({0}ᶜ) ξ‖ ≤
            SchwartzMap.seminorm ℂ 0 (m - i) H₀ := by
          rw [iteratedFDerivWithin_of_isOpen (m - i) isOpen_compl_singleton hξ0]
          simpa using H₀.le_seminorm ℂ 0 (m - i) ξ
        exact (mul_le_mul (mul_le_mul_of_nonneg_left h_gδ (Nat.cast_nonneg _)) h_H₀
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by positivity))).trans_eq (by ring)
      · have hnot : ξ ∉ tsupport (sphereCutoff E) :=
          fun hm_sc ↦ hξ_ann (tsupport_sphereCutoff_subset_annulus hm_sc)
        have hev0 : (fun η : E ↦ gδ η * H₀ η) =ᶠ[𝓝 ξ] 0 :=
          Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hnot) fun η hη ↦ by
            dsimp [H₀]; rw [sphereCutoffMulSmooth_apply,
              image_eq_zero_of_notMem_tsupport hη, Complex.ofReal_zero, zero_mul, mul_zero]
        rw [(hev0.iteratedFDeriv ℝ m).eq_of_nhds]
        cases m <;> simp [mul_nonneg (hKm0 _) hδ_pos.le]
    have hpow2 : SchwartzMap.seminorm ℂ k m ψδ ≤ 2 ^ k * SchwartzMap.seminorm ℂ 0 m ψδ := by
      refine SchwartzMap.seminorm_le_bound ℂ k m ψδ (by positivity) fun ξ ↦ ?_
      by_cases hξ : ξ ∈ Metric.ball (0 : E) 2
      · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hξ).le k)
          (by simpa using ψδ.le_seminorm ℂ 0 m ξ) (norm_nonneg _) (by positivity)
      · have h0 : iteratedFDeriv ℝ m (ψδ : E → ℂ) ξ = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm' ↦
            hξ (htsupp_ball (tsupport_iteratedFDeriv_subset m hm'))
        rw [h0, norm_zero, mul_zero]; positivity
    exact (hpow2.trans (mul_le_mul_of_nonneg_left h0m (by positivity))).trans_eq (by ring)
  have hsup : (s.sup (schwartzSeminormFamily ℂ E ℂ)) ψδ ≤ Ktot * δ :=
    Seminorm.finset_sup_apply_le (mul_nonneg hKtot0 hδ_pos.le) fun p hp ↦
      (hψδ_sem p.1 p.2 (Finset.le_sup (f := Prod.snd) hp)).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun q : ℕ × ℕ ↦ 2 ^ q.1 * Km q.2)
          (fun q _ ↦ mul_nonneg (by positivity) (hKm0 q.2)) hp) hδ_pos.le)
  have hT_le : ‖T ψδ‖ ≤ (C : ℝ) * (Ktot * δ) :=
    (hs ψδ).trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)
  rw [hψδ_eq]
  calc ‖T ψδ‖ ≤ ((C : ℝ) * Ktot) * δ := by linarith
    _ ≤ denom * δ := by dsimp [denom]; nlinarith
    _ ≤ denom * (ε / denom) := mul_le_mul_of_nonneg_left (min_le_right _ _) hdenom.le
    _ = ε := mul_div_cancel₀ ε hdenom.ne'

private theorem isMultiLayer_of_eq_jetExtendWithCLM {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ) (N : ℕ)
    {T : 𝓢'(E, ℂ)}
    (hT : ∀ φ : 𝓢(E, ℂ),
      T φ = T (SphereTestFunction.jetExtendWithCLM hΛ N
        (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ))) :
    T.IsMultiLayer N := by
  by_cases hnt : Nontrivial E
  · let m : ℕ := Module.finrank ℝ E - 1
    let invPow : ℝ → ℂ := fun r ↦ ((r ^ m : ℝ) : ℂ)⁻¹
    have hinvPow_smooth : ∀ k : ℕ, ContDiffAt ℝ k invPow 1 := fun k ↦
      (Complex.ofRealCLM.contDiff.contDiffAt.comp 1 (contDiff_id.pow m).contDiffAt).inv (by simp)
    let uCoeff : ℕ → ℂ := fun q ↦ iteratedDeriv q invPow 1
    have hleibniz_sphere : ∀ (φ : 𝓢(E, ℂ)) (j : ℕ) (u : Metric.sphere (0 : E) 1),
        (radialDeriv^[j] (φ : E → ℂ)) u.val =
          ∑ i ∈ Finset.range (j + 1),
            ((j.choose i : ℂ) * uCoeff (j - i) * (-1 : ℂ) ^ i) *
              ((radialDerivAdjoint E)^[i] (φ : E → ℂ)) u.val := by
      intro φ j ⟨u, hu⟩
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hu_ne : u ≠ 0 := by rintro rfl; norm_num at hu_norm
      have hray := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
        (φ.smooth ⊤).contDiffOn hu j one_pos
      rw [one_smul] at hray; rw [← hray]
      let g : ℝ → ℂ := fun r ↦ ((r ^ m : ℝ) : ℂ) * φ (r • u)
      have hg_smooth : ContDiff ℝ ∞ g :=
        (Complex.ofRealCLM.contDiff.comp (contDiff_id.pow m)).mul
          ((φ.smooth ⊤).comp (contDiff_id.smul contDiff_const))
      have hev : (fun s : ℝ ↦ φ (s • u)) =ᶠ[𝓝 (1 : ℝ)] invPow * g := by
        filter_upwards [isOpen_Ioi.mem_nhds one_pos] with s (hs : 0 < s)
        dsimp [invPow, g]
        exact (inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero m hs.ne')) _).symm
      rw [hev.iteratedDeriv_eq j,
        iteratedDeriv_mul (hinvPow_smooth j) (hg_smooth.contDiffAt.of_le (mod_cast le_top)),
        ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [show j + 1 - 1 - i = j - i by omega, Nat.sub_sub_self hij, Nat.choose_symm hij]
      have hg_eq : g =ᶠ[𝓝 (1 : ℝ)]
          fun s : ℝ ↦ (((‖s • u‖ : ℝ) ^ m : ℝ) : ℂ) * φ (s • u) := by
        filter_upwards [isOpen_Ioi.mem_nhds one_pos] with s (hs : 0 < s)
        dsimp [g]; rw [norm_smul, Real.norm_of_nonneg hs.le, hu_norm, mul_one]
      have hpow_smooth : ContDiffOn ℝ ∞ (fun ζ : E ↦ (((‖ζ‖ : ℝ) ^ m : ℝ) : ℂ)) ({0}ᶜ) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_norm_compl_zero.pow m)
      have hg_ray := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
        (hpow_smooth.mul (φ.smooth ⊤).contDiffOn) hu i one_pos
      rw [one_smul] at hg_ray
      have htel := iterate_radialDerivAdjoint_eq (φ.smooth ⊤).contDiffOn i hu_ne
      rw [hu_norm, Complex.ofReal_one, one_pow, inv_one, mul_one] at htel
      have htel' : (radialDeriv^[i]
          (fun η : E ↦ (((‖η‖ : ℝ) ^ m : ℝ) : ℂ) * φ η)) u =
          (-1 : ℂ) ^ i * ((radialDerivAdjoint E)^[i] (φ : E → ℂ)) u := by
        dsimp [m] at htel ⊢
        rw [htel, ← mul_assoc, ← mul_pow, mul_neg, mul_one, neg_neg, one_pow, one_mul]
      rw [hg_eq.iteratedDeriv_eq i, hg_ray, htel']; dsimp [uCoeff]; ring
    let singleSlot : Fin (N + 1) → SphereTestFunction E →L[ℂ]
        (Fin (N + 1) → SphereTestFunction E) := fun j ↦
      ContinuousLinearMap.pi fun k ↦
        if k = j then ContinuousLinearMap.id ℂ (SphereTestFunction E) else 0
    let L : Fin (N + 1) → SphereDistribution E := fun j ↦
      (T : 𝓢(E, ℂ) →L[ℂ] ℂ).comp ((SphereTestFunction.jetExtendWithCLM hΛ N).comp (singleSlot j))
    have hdecomp_jet : ∀ τ : Fin (N + 1) → SphereTestFunction E,
        τ = ∑ j : Fin (N + 1), singleSlot j (τ j) := by
      intro τ; ext k u
      have hsum_eval : (∑ j : Fin (N + 1), singleSlot j (τ j)) k u =
          ∑ j : Fin (N + 1), (singleSlot j (τ j) k) u := by
        have h1 : (∑ j : Fin (N + 1), singleSlot j (τ j)) k =
            ∑ j : Fin (N + 1), singleSlot j (τ j) k := Finset.sum_apply k Finset.univ _
        have hcoe : ∀ (s : Finset (Fin (N + 1)))
            (g : Fin (N + 1) → SphereTestFunction E),
            (∑ j ∈ s, g j) u = ∑ j ∈ s, g j u := fun s g ↦ by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [h1, hcoe]
      rw [hsum_eval]
      have hsingle : ∀ j : Fin (N + 1),
          (singleSlot j (τ j) k) u = if j = k then τ k u else 0 := fun j ↦ by
        dsimp [singleSlot]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hjk : j ≠ k := fun h ↦ hkj h.symm
          simp [hkj, hjk]
      simp [hsingle]
    let αCoeff : ℕ → ℕ → ℂ := fun j k ↦
      if k ≤ j then (j.choose k : ℂ) * uCoeff (j - k) * (-1 : ℂ) ^ k else 0
    let S : Fin (N + 1) → SphereDistribution E := fun k ↦
      ∑ j : Fin (N + 1), αCoeff j.val k.val • L j
    refine ⟨fun k ↦ (S k).toTemperedDistribution,
      fun k ↦ (S k).isSingleLayer_toTemperedDistribution, ?_⟩
    ext φ; rw [hT φ]
    conv_lhs =>
      rw [hdecomp_jet (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ), map_sum, map_sum]
    rw [sum_apply]
    have hlhs : (∑ j : Fin (N + 1),
        T (SphereTestFunction.jetExtendWithCLM hΛ N
          (singleSlot j (SchwartzMap.radialDerivSphereRestrictCLM j.val φ)))) =
        ∑ j : Fin (N + 1),
          L j (∑ k : Fin (N + 1), αCoeff j.val k.val •
            SchwartzMap.radialDerivAdjointSphereRestrictCLM k.val φ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change L j (SchwartzMap.radialDerivSphereRestrictCLM j.val φ) = _
      congr 1; ext u
      rw [SchwartzMap.radialDerivSphereRestrictCLM_apply, hleibniz_sphere φ j.val u]
      have hsum_eval : (∑ k : Fin (N + 1), αCoeff j.val k.val •
          SchwartzMap.radialDerivAdjointSphereRestrictCLM k.val φ) u =
          ∑ k : Fin (N + 1), αCoeff j.val k.val *
            ((radialDerivAdjoint E)^[k.val] (φ : E → ℂ)) u.val := by
        have hcoe : ∀ (s : Finset (Fin (N + 1))) (g : Fin (N + 1) → SphereTestFunction E),
            (∑ k ∈ s, g k) u = ∑ k ∈ s, g k u := fun s g ↦ by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hcoe]; exact Finset.sum_congr rfl fun k _ ↦ by simp
      rw [hsum_eval]
      have hsub_rng : Finset.range (j.val + 1) ⊆ Finset.range (N + 1) :=
        Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))
      have hpad : (∑ i ∈ Finset.range (j.val + 1),
          ((j.val.choose i : ℂ) * uCoeff (j.val - i) * (-1 : ℂ) ^ i) *
            ((radialDerivAdjoint E)^[i] (φ : E → ℂ)) u.val) =
          ∑ i ∈ Finset.range (N + 1),
            αCoeff j.val i * ((radialDerivAdjoint E)^[i] (φ : E → ℂ)) u.val := by
        rw [← Finset.sum_subset hsub_rng (fun i _ hi ↦ by
          rw [Finset.mem_range, not_lt] at hi
          dsimp [αCoeff]; rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_mul])]
        exact Finset.sum_congr rfl fun i hi ↦ by
          dsimp [αCoeff]; rw [ite_eq_left_iff.mpr (fun h ↦
            (h (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).elim)]
      rw [hpad, ← Fin.sum_univ_eq_sum_range
        (fun i ↦ αCoeff j.val i * ((radialDerivAdjoint E)^[i] (φ : E → ℂ)) u.val) (N + 1)]
    rw [hlhs]; simp_rw [map_sum, map_smul, smul_eq_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iterate_sphereRadialDerivCLM_toTemperedDistribution_apply]
    simp [S, sum_apply, smul_eq_mul]
  · have hsub_E : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hsphere_empty : Metric.sphere (0 : E) 1 = ∅ := by ext x; simp [hsub_E.elim x 0]
    have hT0 : T = 0 := by
      ext φ; rw [hT φ]
      have hjet0 : SphereTestFunction.jetExtendWithCLM hΛ N
          (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ) = 0 := by
        ext ξ; rw [SphereTestFunction.jetExtendWithCLM_apply]; simp only [zero_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hτ0 : SchwartzMap.radialDerivSphereRestrictCLM k.val φ = 0 := by
          ext ⟨u, hu⟩; rw [hsphere_empty] at hu; exact hu.elim
        rw [hτ0, map_zero, zero_apply, mul_zero]
      rw [hjet0, map_zero]; rfl
    rw [hT0]; exact (multiLayerSubmodule E N).zero_mem

/-- **Multi-layer exhaustion of sphere-supported distributions**: every tempered distribution
`T : 𝓢'(E, ℂ)` with `Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1` belongs to `IsMultiLayer M`
for some finite order `M : ℕ`. -/
theorem exists_isMultiLayer_of_dsupport_subset_sphere {T : 𝓢'(E, ℂ)}
    (hT : Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1) :
    ∃ M : ℕ, T.IsMultiLayer M := by
  obtain ⟨M, hM⟩ := apply_eq_zero_of_dsupport_subset_sphere_of_eq_norm_sub_one_pow_mul hT
  refine ⟨M, isMultiLayer_of_eq_jetExtendWithCLM isSphereCutoff_sphereCutoff M fun φ ↦ ?_⟩
  rw [← sub_eq_zero, ← map_sub]
  exact hM _ (contDiffOn_radialJetRemainder M φ) fun ξ h1 h2 ↦
    sub_jetExtendCLM_eq_norm_sub_one_pow_mul M φ h1.le h2.le

private def radialProductSchwartz {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ_supp : tsupport ρ ⊆ Set.Ioo (1 / 2 : ℝ) (3 / 2)) (τ : SphereTestFunction E) : 𝓢(E, ℂ) :=
  let g : E → ℂ := fun ξ ↦ (ρ ‖ξ‖ : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro ξ
    by_cases hξ : ξ = 0
    · subst hξ; refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
          fun η hη ↦ by
            have hnot : ‖η‖ ∉ tsupport ρ := fun hm ↦ by
              linarith [(hρ_supp hm).1, mem_ball_zero_iff.mp hη]
            simp [g, image_eq_zero_of_notMem_tsupport hnot])
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
        (hρ.contDiffAt.comp ξ (contDiffAt_norm ℝ hξ))
  have hg_comp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (3 / 2))
      fun ξ hξ ↦ mem_closedBall_zero_iff.mpr <| by
        by_contra hlt
        have hnot : ‖ξ‖ ∉ tsupport ρ := fun hm ↦ by linarith [(hρ_supp hm).2]
        exact hξ (by simp [g, image_eq_zero_of_notMem_tsupport hnot])
  SchwartzMap.smulLeftCLM ℂ g (SphereTestFunction.extendCLM τ)

@[simp]
private theorem radialProductSchwartz_apply {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ_supp : tsupport ρ ⊆ Set.Ioo (1 / 2 : ℝ) (3 / 2)) (τ : SphereTestFunction E) (ξ : E) :
    radialProductSchwartz hρ hρ_supp τ ξ = (ρ ‖ξ‖ : ℂ) * SphereTestFunction.extendCLM τ ξ := by
  let g : E → ℂ := fun η ↦ (ρ ‖η‖ : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro η
    by_cases hη : η = 0
    · subst hη; refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
          fun ζ hζ ↦ by
            have hnot : ‖ζ‖ ∉ tsupport ρ := fun hm ↦ by
              linarith [(hρ_supp hm).1, mem_ball_zero_iff.mp hζ]
            simp [g, image_eq_zero_of_notMem_tsupport hnot])
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp η
        (hρ.contDiffAt.comp η (contDiffAt_norm ℝ hη))
  have hg_comp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (3 / 2))
      fun η hη ↦ mem_closedBall_zero_iff.mpr <| by
        by_contra hlt
        have hnot : ‖η‖ ∉ tsupport ρ := fun hm ↦ by linarith [(hρ_supp hm).2]
        exact hη (by simp [g, image_eq_zero_of_notMem_tsupport hnot])
  rw [radialProductSchwartz, SchwartzMap.smulLeftCLM_apply_apply
    (hg_comp.hasTemperateGrowth hg_smooth), smul_eq_mul]

/-- **Radial-spherical product uniqueness on the unit sphere**: if `T₁, T₂ : 𝓢'(E, ℂ)` have
distributional support contained in `Metric.sphere 0 1` and agree on every radial-spherical product
`ξ ↦ (ρ ‖ξ‖ : ℂ) * extendCLM τ ξ` with `ρ` smooth and supported in `Ioo (1 / 2) (3 / 2)` and
`τ : SphereTestFunction E`, then `T₁ = T₂`. -/
theorem eq_of_dsupport_subset_sphere_of_radial_product_eq {T₁ T₂ : 𝓢'(E, ℂ)}
    (hT₁ : Distribution.dsupport T₁ ⊆ Metric.sphere (0 : E) 1)
    (hT₂ : Distribution.dsupport T₂ ⊆ Metric.sphere (0 : E) 1)
    (hprod : ∀ (ρ : ℝ → ℝ), ContDiff ℝ ∞ ρ →
      tsupport ρ ⊆ Set.Ioo (1 / 2 : ℝ) (3 / 2) → ∀ (τ : SphereTestFunction E)
      (ψ : 𝓢(E, ℂ)),
      (∀ ξ : E, ψ ξ = (ρ ‖ξ‖ : ℂ) * SphereTestFunction.extendCLM τ ξ) →
      T₁ ψ = T₂ ψ) :
    T₁ = T₂ := by
  let T : 𝓢'(E, ℂ) := T₁ - T₂
  have hT_supp : Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1 := by
    rw [show T = T₁ + (-1 : ℂ) • T₂ by ext φ; simp [T, sub_eq_add_neg]]
    refine dsupport_add_subset isClosed_sphere hT₁ ?_
    have hvan : Distribution.IsVanishingOn ((-1 : ℂ) • T₂) (Metric.sphere (0 : E) 1)ᶜ :=
      fun φ hφ ↦ by simp [isVanishingOn_of_dsupport_subset hT₂ Subset.rfl φ hφ]
    simpa using ((Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _
      isClosed_sphere.isOpen_compl).mp hvan).symm.subset_compl_left
  obtain ⟨M, hM⟩ := apply_eq_zero_of_dsupport_subset_sphere_of_eq_norm_sub_one_pow_mul hT_supp
  suffices hzero : T = 0 from sub_eq_zero.mp hzero
  ext φ
  have hjet : T φ = T (SphereTestFunction.jetExtendCLM M
      (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ)) := by
    rw [← sub_eq_zero, ← map_sub]
    exact hM _ (contDiffOn_radialJetRemainder M φ) fun ξ h1 h2 ↦
      sub_jetExtendCLM_eq_norm_sub_one_pow_mul M φ h1.le h2.le
  rw [hjet]
  let χ1 : ContDiffBump (1 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ρ : Fin (M + 1) → ℝ → ℝ := fun k r ↦ χ1 r * ((r - 1) ^ k.val / k.val.factorial)
  have hρ_smooth : ∀ k, ContDiff ℝ ∞ (ρ k) := fun k ↦
    χ1.contDiff.mul (((contDiff_id.sub contDiff_const).pow k.val).div_const _)
  have hρ_supp : ∀ k, tsupport (ρ k) ⊆ Set.Ioo (1 / 2 : ℝ) (3 / 2) := fun k ↦ by
    refine (tsupport_mul_subset_left (f := (χ1 : ℝ → ℝ))
      (g := fun r : ℝ ↦ (r - 1) ^ k.val / k.val.factorial)).trans ?_
    rw [χ1.tsupport_eq]; intro r hr
    rw [Metric.mem_closedBall, Real.dist_eq, show χ1.rOut = 1 / 4 by rfl, abs_le] at hr
    exact ⟨by linarith, by linarith⟩
  let ψ_sum : 𝓢(E, ℂ) := ∑ k : Fin (M + 1),
    radialProductSchwartz (hρ_smooth k) (hρ_supp k)
      (SchwartzMap.radialDerivSphereRestrictCLM k.val φ)
  have hev_sum : (SphereTestFunction.jetExtendCLM M
      (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ) : E → ℂ) =ᶠ[
      𝓝ˢ (Distribution.dsupport T)] (ψ_sum : E → ℂ) := by
    let U : Set E := {ξ : E | 7 / 8 < ‖ξ‖ ∧ ‖ξ‖ < 9 / 8}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hTU : Distribution.dsupport T ⊆ U := hT_supp.trans fun ξ hξ ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hξ
      exact ⟨by linarith, by linarith⟩
    refine Filter.eventuallyEq_of_mem (hU_open.mem_nhdsSet.mpr hTU) fun ξ ⟨h1, h2⟩ ↦ ?_
    rw [SphereTestFunction.jetExtendCLM_apply]; dsimp only [ψ_sum]; rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [radialProductSchwartz_apply]
    have hχ1 : χ1 ‖ξ‖ = 1 := χ1.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, show χ1.rIn = 1 / 8 by rfl, abs_le]
      exact ⟨by linarith, by linarith⟩)
    dsimp only [ρ]; rw [hχ1, one_mul]
  rw [apply_eq_apply_of_eventuallyEq hev_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  change T₁ _ - T₂ _ = 0; rw [sub_eq_zero]
  exact hprod (ρ k) (hρ_smooth k) (hρ_supp k) (SchwartzMap.radialDerivSphereRestrictCLM k.val φ) _
    (radialProductSchwartz_apply (hρ_smooth k) (hρ_supp k) _)

private theorem radialDerivAdjoint_eq_zero_on_sphere_of_radialDeriv_eq_zero {N : ℕ}
    {φ : 𝓢(E, ℂ)}
    (hφ : ∀ j ≤ N, ∀ u ∈ Metric.sphere (0 : E) 1, (radialDeriv^[j] (φ : E → ℂ)) u = 0) :
    ∀ k ≤ N, SchwartzMap.radialDerivAdjointSphereRestrictCLM k φ = 0 := by
  intro k hk; ext ⟨u, hu⟩; rw [SchwartzMap.radialDerivAdjointSphereRestrictCLM_apply]
  change ((radialDerivAdjoint E)^[k] (φ : E → ℂ)) u = 0
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu_ne : u ≠ 0 := by rintro rfl; norm_num at hu_norm
  have hnt : Nontrivial E := ⟨⟨u, 0, hu_ne⟩⟩
  let m : ℕ := Module.finrank ℝ E - 1
  have htel := iterate_radialDerivAdjoint_eq (φ.smooth ⊤).contDiffOn k hu_ne
  rw [hu_norm, Complex.ofReal_one, one_pow, inv_one, mul_one] at htel; rw [htel]
  have hpow_smooth : ContDiffOn ℝ ∞ (fun ζ : E ↦ (((‖ζ‖ : ℝ) ^ m : ℝ) : ℂ)) ({0}ᶜ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_norm_compl_zero.pow m)
  have hray := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
    (hpow_smooth.mul (φ.smooth ⊤).contDiffOn) hu k one_pos
  rw [one_smul] at hray
  change (-1 : ℂ) ^ k * (radialDeriv^[k]
    (fun η : E ↦ (((‖η‖ : ℝ) ^ m : ℝ) : ℂ) * φ η)) u = 0
  rw [← hray]
  have hev : (fun s : ℝ ↦ (((‖s • u‖ : ℝ) ^ m : ℝ) : ℂ) * φ (s • u)) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ) * φ (s • u) := by
    filter_upwards [isOpen_Ioi.mem_nhds one_pos] with s (hs : 0 < s)
    rw [norm_smul, Real.norm_of_nonneg hs.le, hu_norm, mul_one]
  have hpow_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.pow m)
  have hphi_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ φ (s • u)) :=
    (φ.smooth ⊤).comp (contDiff_id.smul contDiff_const)
  rw [hev.iteratedDeriv_eq k]
  change (-1 : ℂ) ^ k *
    iteratedDeriv k ((fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ)) * (fun s : ℝ ↦ φ (s • u))) 1 = 0
  rw [iteratedDeriv_mul (hpow_cd.contDiffAt.of_le (mod_cast le_top))
    (hphi_cd.contDiffAt.of_le (mod_cast le_top))]
  have hsum0 : (∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℂ) * iteratedDeriv i (fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ)) 1 *
        iteratedDeriv (k - i) (fun s : ℝ ↦ φ (s • u)) 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedDeriv_comp_smul_eq_iterate_radialDeriv (φ.smooth ⊤).contDiffOn hu (k - i) one_pos,
      one_smul, hφ (k - i) ((Nat.sub_le k i).trans hk) u hu, mul_zero]
  rw [hsum0, mul_zero]

/-- **Spherical jet-vanishing characterization of `IsMultiLayer`**: `T.IsMultiLayer N` if and only
if `T φ = 0` for every Schwartz function `φ` whose radial derivatives of order `≤ N` vanish on
`Metric.sphere (0 : E) 1`. -/
theorem isMultiLayer_iff_forall_eq_zero_of_radialDeriv_eq_zero_on_sphere (N : ℕ) (T : 𝓢'(E, ℂ)) :
    T.IsMultiLayer N ↔
      ∀ φ : 𝓢(E, ℂ),
        (∀ k ≤ N, ∀ u ∈ Metric.sphere (0 : E) 1, (radialDeriv^[k] (φ : E → ℂ)) u = 0) →
        T φ = 0 := by
  constructor
  · rintro ⟨U, hU, rfl⟩ φ hφ; choose S hS using hU
    have hU_eq : ∀ k, U k = (S k).toTemperedDistribution := fun k ↦ by ext ψ; exact hS k ψ
    rw [sum_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hU_eq k, iterate_sphereRadialDerivCLM_toTemperedDistribution_apply,
      radialDerivAdjoint_eq_zero_on_sphere_of_radialDeriv_eq_zero hφ k.val
        (Nat.le_of_lt_succ k.isLt),
      map_zero]
  · intro hvan
    refine isMultiLayer_of_eq_jetExtendWithCLM isSphereCutoff_sphereCutoff N fun φ ↦ ?_
    rw [← sub_eq_zero, ← map_sub]
    refine hvan _ fun j hj u hu ↦ ?_
    let ψ₂ := SphereTestFunction.jetExtendWithCLM isSphereCutoff_sphereCutoff N
      (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ)
    have h1 := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
      ((φ - ψ₂).smooth ⊤).contDiffOn hu j one_pos
    have h2 := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
      (φ.smooth ⊤).contDiffOn hu j one_pos
    have h3 := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
      (ψ₂.smooth ⊤).contDiffOn hu j one_pos
    rw [one_smul] at h1 h2 h3; rw [← h1]
    have hsub_cd1 : ContDiff ℝ ∞ (fun s : ℝ ↦ φ (s • u)) :=
      (φ.smooth ⊤).comp (contDiff_id.smul contDiff_const)
    have hsub_cd2 : ContDiff ℝ ∞ (fun s : ℝ ↦ ψ₂ (s • u)) :=
      (ψ₂.smooth ⊤).comp (contDiff_id.smul contDiff_const)
    change iteratedDeriv j ((fun s : ℝ ↦ φ (s • u)) - (fun s : ℝ ↦ ψ₂ (s • u))) 1 = 0
    rw [iteratedDeriv_sub (hsub_cd1.contDiffAt.of_le (mod_cast le_top))
      (hsub_cd2.contDiffAt.of_le (mod_cast le_top)), h2, h3]
    change (radialDeriv^[j] (φ : E → ℂ)) u -
      (radialDeriv^[j] (SphereTestFunction.jetExtendCLM N
        (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ) : E → ℂ)) u = 0
    rw [SphereTestFunction.iterate_radialDeriv_jetExtendCLM_of_mem_sphere N _
        (Nat.lt_succ_of_le hj) hu,
      SchwartzMap.radialDerivSphereRestrictCLM_apply, sub_self]

/-- **Cutoff-parametrized jet-extension characterization of `IsMultiLayer`**: for any admissible
sphere cutoff `Λ` equal to `1` on a neighborhood of `Metric.sphere 0 1`, `T.IsMultiLayer N` iff
`T φ = T (jetExtendWithCLM hΛ N (fun k ↦ radialDerivSphereRestrictCLM k.1 φ))` for all `φ`. -/
theorem isMultiLayer_iff_eq_jetExtendWithCLM {Λ : E → ℝ} (hΛ : IsSphereCutoff Λ)
    (hΛ_nhds : Λ =ᶠ[𝓝ˢ (Metric.sphere (0 : E) 1)] 1) (N : ℕ) (T : 𝓢'(E, ℂ)) :
    T.IsMultiLayer N ↔
      ∀ φ : 𝓢(E, ℂ),
        T φ = T (SphereTestFunction.jetExtendWithCLM hΛ N
          (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ)) := by
  constructor
  · intro hT φ; rw [← sub_eq_zero, ← map_sub]
    refine (isMultiLayer_iff_forall_eq_zero_of_radialDeriv_eq_zero_on_sphere N T).mp hT _
      fun j hj u hu ↦ ?_
    let ψ₂ := SphereTestFunction.jetExtendWithCLM hΛ N
      (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ)
    have h1 := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
      ((φ - ψ₂).smooth ⊤).contDiffOn hu j one_pos
    have h2 := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
      (φ.smooth ⊤).contDiffOn hu j one_pos
    have h3 := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
      (ψ₂.smooth ⊤).contDiffOn hu j one_pos
    rw [one_smul] at h1 h2 h3; rw [← h1]
    have hsub_cd1 : ContDiff ℝ ∞ (fun s : ℝ ↦ φ (s • u)) :=
      (φ.smooth ⊤).comp (contDiff_id.smul contDiff_const)
    have hsub_cd2 : ContDiff ℝ ∞ (fun s : ℝ ↦ ψ₂ (s • u)) :=
      (ψ₂.smooth ⊤).comp (contDiff_id.smul contDiff_const)
    change iteratedDeriv j ((fun s : ℝ ↦ φ (s • u)) - (fun s : ℝ ↦ ψ₂ (s • u))) 1 = 0
    rw [iteratedDeriv_sub (hsub_cd1.contDiffAt.of_le (mod_cast le_top))
      (hsub_cd2.contDiffAt.of_le (mod_cast le_top)), h2, h3,
      SphereTestFunction.iterate_radialDeriv_jetExtendWithCLM_of_mem_sphere hΛ hΛ_nhds N _
        (Nat.lt_succ_of_le hj) hu,
      SchwartzMap.radialDerivSphereRestrictCLM_apply, sub_self]
  · exact isMultiLayer_of_eq_jetExtendWithCLM hΛ N

/-- **Radial Taylor jet-extension characterization of `IsMultiLayer`**: `T.IsMultiLayer N` if and
only if `T φ = T (jetExtendCLM N (fun k ↦ radialDerivSphereRestrictCLM k.1 φ))` for all `φ`. -/
theorem isMultiLayer_iff_eq_jetExtendCLM (N : ℕ) (T : 𝓢'(E, ℂ)) :
    T.IsMultiLayer N ↔
      ∀ φ : 𝓢(E, ℂ),
        T φ = T (SphereTestFunction.jetExtendCLM N
          (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ)) := by
  refine isMultiLayer_iff_eq_jetExtendWithCLM isSphereCutoff_sphereCutoff ?_ N T
  refine Filter.eventuallyEq_of_mem
    (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhdsSet.mpr fun ξ hξ ↦ by
      rw [Metric.mem_sphere, dist_zero_right] at hξ
      exact ⟨by dsimp; linarith, by dsimp; linarith⟩)
    fun ξ hξ ↦ sphereCutoff_eq_one_of_norm_mem_Icc hξ.1.le hξ.2.le

omit [FiniteDimensional ℝ E] in
private theorem hasTemperateGrowth_normSq_sub_one_pow (m : ℕ) :
    (fun ξ : E ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ m).HasTemperateGrowth :=
  (Complex.hasTemperateGrowth_ofReal.comp
    ((Function.hasTemperateGrowth_norm_sq E).sub (Function.HasTemperateGrowth.const 1))).pow m

omit [FiniteDimensional ℝ E] in
private theorem hasTemperateGrowth_one_sub_normSq_pow (m : ℕ) :
    (fun ξ : E ↦ ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ m).HasTemperateGrowth :=
  (Complex.hasTemperateGrowth_ofReal.comp
    ((Function.HasTemperateGrowth.const 1).sub (Function.hasTemperateGrowth_norm_sq E))).pow m

/-- **Schwartz's poly-Helmholtz division characterization of `IsMultiLayer`**: a tempered
distribution `T : 𝓢'(E, ℂ)` belongs to `IsMultiLayer N` if and only if
`((‖ξ‖ ^ 2 - 1) ^ (N + 1)) • T = 0` in `𝓢'(E, ℂ)`. -/
theorem isMultiLayer_iff_smulLeftCLM_normSq_sub_one_pow_eq_zero (N : ℕ) (T : 𝓢'(E, ℂ)) :
    T.IsMultiLayer N ↔
      smulLeftCLM ℂ (fun ξ : E ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ (N + 1)) T = 0 := by
  let g : E → ℂ := fun ξ ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ (N + 1)
  have hg : g.HasTemperateGrowth := hasTemperateGrowth_normSq_sub_one_pow (N + 1)
  have hg_ne : ∀ {ξ : E}, ‖ξ‖ ≠ 1 → g ξ ≠ 0 := fun {ξ} hξ h0 ↦
    hξ (by nlinarith [Complex.ofReal_eq_zero.mp (eq_zero_of_pow_eq_zero h0), norm_nonneg ξ])
  rw [isMultiLayer_iff_forall_eq_zero_of_radialDeriv_eq_zero_on_sphere]
  constructor
  · intro hvan; ext φ; rw [smulLeftCLM_apply_apply, zero_apply]
    refine hvan _ fun j hj u hu ↦ ?_
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hray := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
      ((SchwartzMap.smulLeftCLM ℂ g φ).smooth ⊤).contDiffOn hu j one_pos
    rw [one_smul] at hray; rw [← hray]
    have hev : (fun s : ℝ ↦ SchwartzMap.smulLeftCLM ℂ g φ (s • u)) =ᶠ[𝓝 (1 : ℝ)]
        (fun s : ℝ ↦ ((s - 1 : ℂ) ^ (N + 1))) *
          (fun s : ℝ ↦ ((s + 1 : ℂ) ^ (N + 1)) * φ (s • u)) := by
      filter_upwards [isOpen_Ioi.mem_nhds one_pos] with s (hs : 0 < s)
      rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
      dsimp [g]; rw [norm_smul, Real.norm_of_nonneg hs.le, hu_norm, mul_one]
      have hsq : ((s ^ 2 - 1 : ℝ) : ℂ) = ((s - 1 : ℝ) : ℂ) * ((s + 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsq, mul_pow]; push_cast; ring
    have hpow_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s - 1 : ℂ) ^ (N + 1))) := by
      have hreal : (fun s : ℝ ↦ (s - 1 : ℂ) ^ (N + 1)) =
          fun s : ℝ ↦ (((s - 1) ^ (N + 1) : ℝ) : ℂ) := by ext s; push_cast; rfl
      rw [hreal]
      exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.sub contDiff_const).pow (N + 1))
    have hrest_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s + 1 : ℂ) ^ (N + 1)) * φ (s • u)) := by
      have h1 : ContDiff ℝ ∞ (fun s : ℝ ↦ (s + 1 : ℂ) ^ (N + 1)) := by
        have hreal : (fun s : ℝ ↦ (s + 1 : ℂ) ^ (N + 1)) =
            fun s : ℝ ↦ (((s + 1) ^ (N + 1) : ℝ) : ℂ) := by ext s; push_cast; rfl
        rw [hreal]
        exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.add contDiff_const).pow (N + 1))
      exact h1.mul ((φ.smooth ⊤).comp (contDiff_id.smul contDiff_const))
    rw [hev.iteratedDeriv_eq j,
      iteratedDeriv_mul (hpow_cd.contDiffAt.of_le (mod_cast le_top))
        (hrest_cd.contDiffAt.of_le (mod_cast le_top))]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiN : i ≤ N := (Finset.mem_range_succ_iff.mp hi).trans hj
    rw [iteratedDeriv_sub_one_pow_complex]
    have hsub0 : ((1 : ℝ) : ℂ) - 1 = 0 := by norm_num
    rw [hsub0, zero_pow (Nat.sub_ne_zero_of_lt (Nat.lt_succ_of_le hiN)), mul_zero, mul_zero,
      zero_mul]
  · intro hT φ hφ
    have hmult : ∀ ψ : 𝓢(E, ℂ), T (SchwartzMap.smulLeftCLM ℂ g ψ) = 0 := fun ψ ↦ by
      have h := congrArg (fun S : 𝓢'(E, ℂ) ↦ S ψ) hT
      rwa [smulLeftCLM_apply_apply, zero_apply] at h
    have hsupp : Distribution.dsupport T ⊆ Metric.sphere (0 : E) 1 := by
      have hvan : Distribution.IsVanishingOn T (Metric.sphere (0 : E) 1)ᶜ := by
        rw [isVanishingOn_iff_toDistribution]; intro ψ hψ
        let χFun : E → ℂ := fun ξ ↦ if ‖ξ‖ = 1 then 0 else (g ξ)⁻¹ * (ψ ξ : ℂ)
        have hχ_smooth : ContDiff ℝ ∞ χFun := contDiff_iff_contDiffAt.mpr fun ξ ↦ by
          by_cases hξ : ‖ξ‖ = 1
          · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
              (Filter.eventually_of_mem
                (isClosed_closure.isOpen_compl.mem_nhds fun hm ↦ hψ hm (by simpa using hξ))
                fun η hη ↦ by
                  dsimp only [χFun]; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hη])
          · exact ((hg.1.contDiffAt.inv (hg_ne hξ)).mul
              (Complex.ofRealCLM.contDiff.comp ψ.contDiff).contDiffAt).congr_of_eventuallyEq
              (Filter.eventually_of_mem
                ((isClosed_sphere (x := (0 : E)) (ε := 1)).isOpen_compl.mem_nhds
                  (by simpa using hξ))
                fun η hη ↦ by simp [χFun, show ‖η‖ ≠ 1 by simpa using hη])
        let χ : 𝓢(E, ℂ) := (ψ.hasCompactSupport.mono fun _ hξ h0 ↦
          hξ (by simp [χFun, h0])).toSchwartzMap hχ_smooth
        have hmul_eq : SchwartzMap.smulLeftCLM ℂ g χ =
            TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM Complex.ofRealCLM ψ) := by
          ext ξ
          rw [SchwartzMap.smulLeftCLM_apply_apply hg, HasCompactSupport.toSchwartzMap_toFun,
            TestFunction.toSchwartzMapCLM_apply, TestFunction.postcompCLM_apply]
          by_cases hξ : ‖ξ‖ = 1
          · simp [g, χFun, hξ, image_eq_zero_of_notMem_tsupport fun hm ↦ hψ hm (by simpa using hξ)]
          · simp [χFun, hξ, smul_eq_mul, mul_inv_cancel_left₀ (hg_ne hξ)]
        rw [toDistribution_apply, ← hmul_eq, hmult χ]
      simpa using ((Distribution.TemperedDistribution.isVanishingOn_iff_disjoint_dsupport _
        isClosed_sphere.isOpen_compl).mp hvan).symm.subset_compl_left
    have hjet0 : SphereTestFunction.jetExtendCLM N
        (fun k ↦ SchwartzMap.radialDerivSphereRestrictCLM k.val φ) = 0 := by
      ext ξ; rw [SphereTestFunction.jetExtendCLM_apply, zero_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hτ0 : SchwartzMap.radialDerivSphereRestrictCLM k.val φ = 0 := by
        ext ⟨u, hu⟩; rw [SchwartzMap.radialDerivSphereRestrictCLM_apply]
        exact hφ k.val (Nat.le_of_lt_succ k.isLt) u hu
      rw [hτ0, map_zero, zero_apply, mul_zero]
    have hF : ContDiffOn ℝ ∞
        (fun ξ : E ↦ (((‖ξ‖ + 1 : ℝ) : ℂ) ^ (N + 1))⁻¹ * radialJetRemainder N φ ξ) ({0}ᶜ) :=
      fun ξ hξ ↦ (((((Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
          ((contDiffAt_norm ℝ hξ).add contDiffAt_const)).pow (N + 1)).inv
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))))).mul
        ((contDiffOn_radialJetRemainder N φ).contDiffAt
          (isOpen_compl_singleton.mem_nhds hξ))).contDiffWithinAt
    let χ₁ : 𝓢(E, ℂ) := sphereCutoffMulSmooth hF
    have hev : (φ : E → ℂ) =ᶠ[𝓝ˢ (Distribution.dsupport T)]
        (SchwartzMap.smulLeftCLM ℂ g χ₁ : E → ℂ) := by
      let U : Set E := {ξ : E | 3 / 4 < ‖ξ‖ ∧ ‖ξ‖ < 5 / 4}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hTU : Distribution.dsupport T ⊆ U := hsupp.trans fun ξ hξ ↦ by
        rw [Metric.mem_sphere, dist_zero_right] at hξ
        exact ⟨by linarith, by linarith⟩
      refine Filter.eventuallyEq_of_mem (hU_open.mem_nhdsSet.mpr hTU) fun ξ ⟨h1, h2⟩ ↦ ?_
      have hrem := sub_jetExtendCLM_eq_norm_sub_one_pow_mul N φ h1.le h2.le
      rw [hjet0, zero_apply, sub_zero] at hrem
      rw [hrem, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
      dsimp only [χ₁]; rw [sphereCutoffMulSmooth_apply,
        sphereCutoff_eq_one_of_norm_mem_Icc h1.le h2.le, Complex.ofReal_one, one_mul]
      have hplus_ne : (((‖ξ‖ + 1 : ℝ) : ℂ) ^ (N + 1)) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (by positivity))
      have hprod_pow : g ξ * (((‖ξ‖ + 1 : ℝ) : ℂ) ^ (N + 1))⁻¹ =
          ((‖ξ‖ - 1 : ℝ) : ℂ) ^ (N + 1) := by
        dsimp [g]
        rw [show ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) =
          ((‖ξ‖ - 1 : ℝ) : ℂ) * ((‖ξ‖ + 1 : ℝ) : ℂ) by push_cast; ring,
          mul_pow, mul_inv_cancel_right₀ hplus_ne]
      rw [← mul_assoc, hprod_pow]
    rw [apply_eq_apply_of_eventuallyEq hev, hmult χ₁]

/-- Sign-flipped poly-Helmholtz division characterization: `T.IsMultiLayer N` iff
`((1 - ‖ξ‖ ^ 2) ^ (N + 1)) • T = 0`. -/
theorem isMultiLayer_iff_smulLeftCLM_one_sub_normSq_pow_eq_zero (N : ℕ) (T : 𝓢'(E, ℂ)) :
    T.IsMultiLayer N ↔
      smulLeftCLM ℂ (fun ξ : E ↦ ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (N + 1)) T = 0 := by
  rw [isMultiLayer_iff_smulLeftCLM_normSq_sub_one_pow_eq_zero]
  have hrel : (fun ξ : E ↦ ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ (N + 1)) =
      ((-1 : ℂ) ^ (N + 1)) • (fun ξ : E ↦ ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) ^ (N + 1)) := by
    ext ξ; dsimp
    rw [show ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ) = (-1 : ℂ) * ((‖ξ‖ ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
      mul_pow]
  rw [hrel, smulLeftCLM_smul (hasTemperateGrowth_normSq_sub_one_pow (N + 1)), smul_apply]
  exact (smul_eq_zero_iff_right (pow_ne_zero (N + 1) (by norm_num))).symm

/-- **Fourier-Laplacian poly-Helmholtz characterization**: on `[MeasurableSpace E] [BorelSpace E]`,
`((id + Δ)^[N + 1]) u = 0` in `𝓢'(E, ℂ)` if and only if `(fourierPhysCLM E ℂ u).IsMultiLayer N`. -/
theorem isMultiLayer_fourierPhysCLM_iff_one_add_laplacian_iterate_eq_zero
    [MeasurableSpace E] [BorelSpace E] (N : ℕ) (u : 𝓢'(E, ℂ)) :
    (((ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) +
      LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ))^[N + 1]) u = 0) ↔
      (fourierPhysCLM E ℂ u).IsMultiLayer N := by
  let P : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ) :=
    ContinuousLinearMap.id ℂ 𝓢'(E, ℂ) + LineDeriv.laplacianCLM ℂ E 𝓢'(E, ℂ)
  let g1 : E → ℂ := fun ξ ↦ ((1 - ‖ξ‖ ^ 2 : ℝ) : ℂ)
  have hg1 : g1.HasTemperateGrowth := by
    simpa [g1] using hasTemperateGrowth_one_sub_normSq_pow (E := E) 1
  have hstep : ∀ v : 𝓢'(E, ℂ),
      fourierPhysCLM E ℂ (P v) = smulLeftCLM ℂ g1 (fourierPhysCLM E ℂ v) := by
    intro v; dsimp [P]
    rw [add_apply, ContinuousLinearMap.id_apply, laplacianCLM_apply,
      show v + Δ v = v - (-Δ v) by abel, map_sub, fourierPhysCLM_neg_laplacian]
    ext ψ; have hnorm_tg : (fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
    rw [sub_apply, smulLeftCLM_apply_apply, smulLeftCLM_apply_apply,
      ← map_sub (fourierPhysCLM E ℂ v)]
    congr 1; ext ξ
    rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply hnorm_tg,
      SchwartzMap.smulLeftCLM_apply_apply hg1, smul_eq_mul, smul_eq_mul]
    dsimp [g1]; push_cast; ring
  have hiter : ∀ m : ℕ,
      fourierPhysCLM E ℂ ((P^[m]) u) =
        smulLeftCLM ℂ (fun ξ : E ↦ g1 ξ ^ m) (fourierPhysCLM E ℂ u) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', hstep, ih]
      ext ψ
      rw [smulLeftCLM_apply_apply, smulLeftCLM_apply_apply, smulLeftCLM_apply_apply]
      have hgm : (fun ξ : E ↦ g1 ξ ^ m).HasTemperateGrowth :=
        hasTemperateGrowth_one_sub_normSq_pow m
      have hgm1 : (fun ξ : E ↦ g1 ξ ^ (m + 1)).HasTemperateGrowth :=
        hasTemperateGrowth_one_sub_normSq_pow (m + 1)
      have hsch : SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ g1 ξ ^ m)
          (SchwartzMap.smulLeftCLM ℂ g1 ψ) =
          SchwartzMap.smulLeftCLM ℂ (fun ξ : E ↦ g1 ξ ^ (m + 1)) ψ := by
        ext ξ
        rw [SchwartzMap.smulLeftCLM_apply_apply hgm,
          SchwartzMap.smulLeftCLM_apply_apply hg1,
          SchwartzMap.smulLeftCLM_apply_apply hgm1,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        change (g1 ξ) ^ m * (g1 ξ * ψ ξ) = (g1 ξ) ^ (m + 1) * ψ ξ
        rw [← mul_assoc, ← pow_succ]
      rw [hsch]
  rw [isMultiLayer_iff_smulLeftCLM_one_sub_normSq_pow_eq_zero]
  refine ⟨fun hu0 ↦ by have h := hiter (N + 1); rw [hu0, map_zero] at h; exact h.symm,
    fun hmul ↦ ?_⟩
  have h := hiter (N + 1); rw [hmul] at h
  have hinj : Function.Injective (fourierPhysCLM E ℂ) := fun v₁ v₂ hv ↦ by
    have := congrArg (fourierPhysInvCLM E ℂ) hv; simpa using this
  exact hinj (h.trans (map_zero _).symm)

end ScalingAndEquiv
end TemperedDistribution

/-! ### Uniqueness of single-layer coefficients and strict filtration witnesses -/

namespace TemperedDistribution
section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniqueness of single-layer coefficients**: if two multi-layer expansions of order at most `N`
with single-layer coefficients `S` and `U` represent the same tempered distribution, then
`S = U`. -/
theorem eq_of_sum_iterate_sphereRadialDerivCLM_eq {N : ℕ}
    {S U : Fin (N + 1) → 𝓢'(E, ℂ)}
    (hS : ∀ k, (S k).IsSingleLayer) (hU : ∀ k, (U k).IsSingleLayer)
    (heq : ∑ k : Fin (N + 1), (sphereRadialDerivCLM E)^[k.val] (S k) =
      ∑ k : Fin (N + 1), (sphereRadialDerivCLM E)^[k.val] (U k)) :
    S = U := by
  choose S' hS' using hS; choose U' hU' using hU
  have hS_eq : ∀ k, S k = (S' k).toTemperedDistribution := fun k ↦ by ext φ; exact hS' k φ
  have hU_eq : ∀ k, U k = (U' k).toTemperedDistribution := fun k ↦ by ext φ; exact hU' k φ
  let W : Fin (N + 1) → SphereDistribution E := fun k ↦ S' k - U' k
  have hW_sum : ∀ φ : 𝓢(E, ℂ),
      ∑ k : Fin (N + 1), W k (SchwartzMap.radialDerivAdjointSphereRestrictCLM k.val φ) = 0 := by
    intro φ
    have h0 := congrArg (fun T : 𝓢'(E, ℂ) ↦ T φ) (sub_eq_zero.mpr heq)
    simp only [sub_apply, sum_apply, zero_apply, hS_eq, hU_eq,
      iterate_sphereRadialDerivCLM_toTemperedDistribution_apply] at h0
    rw [← Finset.sum_sub_distrib] at h0; simpa [W] using h0
  suffices hW0 : ∀ j : Fin (N + 1), W j = 0 by
    ext k φ
    have hk := congrArg (fun L : SphereDistribution E ↦
      L (SchwartzMap.restrictToSphereCLM φ)) (hW0 k)
    rw [hS_eq k, hU_eq k, SphereDistribution.toTemperedDistribution_apply,
      SphereDistribution.toTemperedDistribution_apply]
    exact sub_eq_zero.mp hk
  intro j; by_cases hnt : Nontrivial E
  · ext τ; let m : ℕ := Module.finrank ℝ E - 1
    have hF : ContDiffOn ℝ ∞ (fun ξ : E ↦
        (((‖ξ‖ : ℝ) ^ m : ℝ) : ℂ)⁻¹ *
          (((‖ξ‖ - 1) ^ j.val / j.val.factorial : ℝ) : ℂ) *
            SphereTestFunction.extendCLM τ ξ) ({0}ᶜ) := by
      intro ξ hξ
      have h1 : ContDiffAt ℝ ∞ (fun η : E ↦ (((‖η‖ : ℝ) ^ m : ℝ) : ℂ)) ξ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp ξ ((contDiffAt_norm ℝ hξ).pow m)
      have h1_ne : (((‖ξ‖ : ℝ) ^ m : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero m (norm_ne_zero_iff.mpr hξ))
      have h2 : ContDiffAt ℝ ∞ (fun η : E ↦ (((‖η‖ - 1) ^ j.val / j.val.factorial : ℝ) : ℂ)) ξ :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
          ((((contDiffAt_norm ℝ hξ).sub contDiffAt_const).pow j.val).div_const _)
      exact (((h1.inv h1_ne).mul h2).mul
        (SphereTestFunction.extendCLM τ).smooth'.contDiffAt).contDiffWithinAt
    let φ : 𝓢(E, ℂ) := sphereCutoffMulSmooth hF
    have hval : ∀ k : Fin (N + 1),
        SchwartzMap.radialDerivAdjointSphereRestrictCLM k.val φ =
          if k = j then ((-1 : ℂ) ^ j.val) • τ else 0 := by
      intro k; ext ⟨u, hu⟩; rw [SchwartzMap.radialDerivAdjointSphereRestrictCLM_apply]
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hu_ne : u ≠ 0 := by rintro rfl; norm_num at hu_norm
      have htel := iterate_radialDerivAdjoint_eq (φ.smooth ⊤).contDiffOn k.val hu_ne
      rw [hu_norm, Complex.ofReal_one, one_pow, inv_one, mul_one] at htel
      change ((radialDerivAdjoint E)^[k.val] (φ : E → ℂ)) u = _; rw [htel]
      have hpow_smooth : ContDiffOn ℝ ∞ (fun ζ : E ↦ (((‖ζ‖ : ℝ) ^ m : ℝ) : ℂ)) ({0}ᶜ) :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_norm_compl_zero.pow m)
      have hray := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
        (hpow_smooth.mul (φ.smooth ⊤).contDiffOn) hu k.val one_pos
      rw [one_smul] at hray
      change (-1 : ℂ) ^ k.val *
        (radialDeriv^[k.val] (fun η : E ↦ (((‖η‖ : ℝ) ^ m : ℝ) : ℂ) * φ η)) u = _
      rw [← hray]
      have hev : (fun s : ℝ ↦ (((‖s • u‖ : ℝ) ^ m : ℝ) : ℂ) * φ (s • u)) =ᶠ[𝓝 (1 : ℝ)]
          fun s : ℝ ↦ (((s - 1) ^ j.val / j.val.factorial : ℝ) : ℂ) * τ ⟨u, hu⟩ := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)
          (by norm_num : (1 : ℝ) < 5 / 4)] with s ⟨hs1, hs2⟩
        have hs_pos : 0 < s := by linarith
        have hsu_norm : ‖s • u‖ = s := by
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le, hu_norm, mul_one]
        have hsu_ne : s • u ≠ 0 := smul_ne_zero hs_pos.ne' hu_ne
        dsimp [φ]
        rw [sphereCutoffMulSmooth_apply,
          sphereCutoff_eq_one_of_norm_mem_Icc (by rw [hsu_norm]; exact hs1.le)
            (by rw [hsu_norm]; exact hs2.le),
          Complex.ofReal_one, one_mul, hsu_norm, SphereTestFunction.extendCLM_apply,
          sphereRadialExtend_of_ne (sphereCutoff E) τ hsu_ne,
          sphereCutoff_eq_one_of_norm_mem_Icc (by rw [hsu_norm]; exact hs1.le)
            (by rw [hsu_norm]; exact hs2.le),
          Complex.ofReal_one, one_mul]
        have hproj_su : (⟨‖s • u‖⁻¹ • (s • u), radialProj_mem_sphere hsu_ne⟩ :
            Metric.sphere (0 : E) 1) = ⟨u, hu⟩ := by
          ext; dsimp; rw [hsu_norm, inv_smul_smul₀ hs_pos.ne']
        rw [hproj_su, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero m hs_pos.ne')), one_mul]
      rw [hev.iteratedDeriv_eq k.val, iteratedDeriv_mul_const_field,
        iteratedDeriv_sub_one_pow_div_factorial_one]
      by_cases hkj : k = j
      · subst hkj; simp
      · have hne : k.val ≠ j.val := fun he ↦ hkj (Fin.ext he)
        simp [hkj, hne]
    have h0 := hW_sum φ; simp_rw [hval] at h0
    have hsingle : (∑ k : Fin (N + 1),
        W k (if k = j then ((-1 : ℂ) ^ j.val) • τ else 0)) = ((-1 : ℂ) ^ j.val) * W j τ := by
      calc (∑ k : Fin (N + 1), W k (if k = j then ((-1 : ℂ) ^ j.val) • τ else 0))
          = ∑ k : Fin (N + 1), if k = j then ((-1 : ℂ) ^ j.val) * W k τ else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
        _ = ((-1 : ℂ) ^ j.val) * W j τ := by simp
    rw [hsingle] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero j.val (by norm_num))
  · have hsub_E : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    ext τ; obtain ⟨u, hu⟩ := τ
    have : Metric.sphere (0 : E) 1 = ∅ := by ext x; simp [hsub_E.elim x 0]
    have hcon : Subsingleton (SphereTestFunction E) := ⟨fun a b ↦ by
      ext ⟨x, hx⟩; rw [this] at hx; exact hx.elim⟩
    rw [hcon.elim ⟨u, hu⟩ 0, map_zero, zero_apply]

/-- **Positive filtration witness**: for every `e ∈ Metric.sphere (0 : E) 1` and `N : ℕ`,
`(sphereRadialDerivCLM E)^[N] (delta e)` belongs to `IsMultiLayer N`. -/
theorem isMultiLayer_iterate_sphereRadialDerivCLM_delta {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    ((sphereRadialDerivCLM E)^[N] (delta e)).IsMultiLayer N := by
  let S : Fin (N + 1) → 𝓢'(E, ℂ) := fun k ↦ if k = Fin.last N then delta e else 0
  refine ⟨S, fun k ↦ ?_, ?_⟩
  · dsimp [S]; split_ifs; exacts [isSingleLayer_delta_of_mem_sphere he, isSingleLayer_zero]
  · have hsum : (∑ k : Fin (N + 1), (sphereRadialDerivCLM E)^[k.val] (S k)) =
        ∑ k : Fin (N + 1),
          if k = Fin.last N then (sphereRadialDerivCLM E)^[N] (delta e) else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [S]; split_ifs with hk
      · subst hk; rfl
      · rw [← FunLike.coe_pow_eq_iterate]; exact map_zero _
    rw [hsum]; simp

/-- **Strict filtration sharpness witness**: for every `e ∈ Metric.sphere (0 : E) 1` and `N : ℕ`,
`(sphereRadialDerivCLM E)^[N + 1] (delta e)` belongs to `IsMultiLayer (N + 1)` but does NOT belong
to `IsMultiLayer N`. -/
theorem not_isMultiLayer_succ_iterate_sphereRadialDerivCLM_delta {e : E}
    (he : e ∈ Metric.sphere (0 : E) 1) (N : ℕ) :
    ¬ ((sphereRadialDerivCLM E)^[N + 1] (delta e)).IsMultiLayer N := by
  intro hml
  have he_norm : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp he
  have he_ne : e ≠ 0 := by rintro rfl; norm_num at he_norm
  have hnt : Nontrivial E := ⟨⟨e, 0, he_ne⟩⟩
  let b_e : ContDiffBump e := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ψFun : E → ℂ := fun ξ ↦ (((‖ξ‖ - 1) ^ (N + 1) : ℝ) : ℂ) * (b_e ξ : ℂ)
  have hψ_zero_orig : ∀ ξ : E, ‖ξ‖ < 1 / 2 → ψFun ξ = 0 := fun ξ hξ ↦ by
    have hdist : b_e.rOut ≤ dist ξ e := by
      rw [show b_e.rOut = 1 / 2 by rfl, dist_eq_norm, norm_sub_rev]
      have htri : ‖e‖ ≤ ‖e - ξ‖ + ‖ξ‖ := by
        simpa [sub_add_cancel] using norm_add_le (e - ξ) ξ
      linarith
    dsimp [ψFun]; rw [b_e.zero_of_le_dist hdist, Complex.ofReal_zero, mul_zero]
  have hψ_smooth : ContDiff ℝ ∞ ψFun := by
    rw [contDiff_iff_contDiffAt]; intro ξ
    by_cases hξ : ξ = 0
    · subst hξ; exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
          fun η hη ↦ hψ_zero_orig η (mem_ball_zero_iff.mp hη))
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
        (((contDiffAt_norm ℝ hξ).sub contDiffAt_const).pow (N + 1))).mul
        (Complex.ofRealCLM.contDiff.comp b_e.contDiff).contDiffAt
  let ψ : 𝓢(E, ℂ) := ((b_e.hasCompactSupport.comp_left Complex.ofReal_zero).mono fun ξ hξ h0 ↦
    hξ (by dsimp [ψFun]; have hb0 : (b_e ξ : ℂ) = 0 := h0; rw [hb0, mul_zero])).toSchwartzMap
    hψ_smooth
  have hvan_sphere : ∀ j ≤ N, ∀ u ∈ Metric.sphere (0 : E) 1,
      (radialDeriv^[j] (ψ : E → ℂ)) u = 0 := by
    intro j hj u hu; have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hray := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
      (ψ.smooth ⊤).contDiffOn hu j one_pos
    rw [one_smul] at hray; rw [← hray]
    have hev : (fun s : ℝ ↦ ψ (s • u)) =ᶠ[𝓝 (1 : ℝ)]
        (fun s : ℝ ↦ ((s - 1 : ℂ) ^ (N + 1))) * (fun s : ℝ ↦ (b_e (s • u) : ℂ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds one_pos] with s (hs : 0 < s)
      dsimp [ψ, ψFun]; rw [HasCompactSupport.toSchwartzMap_toFun, norm_smul,
        Real.norm_of_nonneg hs.le, hu_norm, mul_one]; push_cast; rfl
    have hpow_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ (s - 1 : ℂ) ^ (N + 1)) := by
      have hreal : (fun s : ℝ ↦ (s - 1 : ℂ) ^ (N + 1)) =
          fun s : ℝ ↦ (((s - 1) ^ (N + 1) : ℝ) : ℂ) := by ext s; push_cast; rfl
      rw [hreal]
      exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.sub contDiff_const).pow (N + 1))
    have hb_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ (b_e (s • u) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (b_e.contDiff.comp (contDiff_id.smul contDiff_const))
    rw [hev.iteratedDeriv_eq j,
      iteratedDeriv_mul (hpow_cd.contDiffAt.of_le (mod_cast le_top))
        (hb_cd.contDiffAt.of_le (mod_cast le_top))]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiN : i ≤ N := (Finset.mem_range_succ_iff.mp hi).trans hj
    rw [iteratedDeriv_sub_one_pow_complex]
    have hsub0 : ((1 : ℝ) : ℂ) - 1 = 0 := by norm_num
    rw [hsub0, zero_pow (Nat.sub_ne_zero_of_lt (Nat.lt_succ_of_le hiN)), mul_zero, mul_zero,
      zero_mul]
  have hzero : ((sphereRadialDerivCLM E)^[N + 1] (delta e)) ψ = 0 :=
    (isMultiLayer_iff_forall_eq_zero_of_radialDeriv_eq_zero_on_sphere N _).mp hml ψ hvan_sphere
  have hsupp_delta : Distribution.dsupport (delta e : 𝓢'(E, ℂ)) ⊆ Metric.sphere (0 : E) 1 :=
    (Distribution.TemperedDistribution.dsupport_delta e).subset.trans (by simpa using he)
  have hpair := iterate_sphereRadialDerivCLM_apply_of_dsupport_subset_sphere hsupp_delta (N + 1) ψ
  rw [delta_apply, SchwartzMap.sphereCutoffRadialDerivAdjointCLM_apply,
    sphereCutoff_eq_one_of_mem_sphere he, Complex.ofReal_one, one_mul] at hpair
  let m : ℕ := Module.finrank ℝ E - 1
  have htel := iterate_radialDerivAdjoint_eq (ψ.smooth ⊤).contDiffOn (N + 1) he_ne
  rw [he_norm, Complex.ofReal_one, one_pow, inv_one, mul_one] at htel
  have hpow_smooth : ContDiffOn ℝ ∞ (fun ζ : E ↦ (((‖ζ‖ : ℝ) ^ m : ℝ) : ℂ)) ({0}ᶜ) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_norm_compl_zero.pow m)
  have hray := iteratedDeriv_comp_smul_eq_iterate_radialDeriv
    (hpow_smooth.mul (ψ.smooth ⊤).contDiffOn) he (N + 1) one_pos
  rw [one_smul] at hray
  have hev_e : (fun s : ℝ ↦ (((‖s • e‖ : ℝ) ^ m : ℝ) : ℂ) * ψ (s • e)) =ᶠ[𝓝 (1 : ℝ)]
      fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ) * ((s - 1 : ℂ) ^ (N + 1)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 5 / 4)] with s ⟨hs1, hs2⟩
    have hs_pos : 0 < s := by linarith
    dsimp [ψ, ψFun]
    rw [HasCompactSupport.toSchwartzMap_toFun, norm_smul, Real.norm_of_nonneg hs_pos.le,
      he_norm, mul_one]
    have hb1 : b_e (s • e) = 1 := b_e.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show s • e - e = (s - 1) • e by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, he_norm, mul_one, show b_e.rIn = 1 / 4 by rfl, abs_le]
      exact ⟨by linarith, by linarith⟩)
    rw [hb1, Complex.ofReal_one, mul_one]; push_cast; rfl
  have hderiv_e : iteratedDeriv (N + 1)
      ((fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ)) * (fun s : ℝ ↦ ((s - 1 : ℂ) ^ (N + 1)))) 1 =
      ((N + 1).factorial : ℂ) := by
    have hpow_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ (s - 1 : ℂ) ^ (N + 1)) := by
      have hreal : (fun s : ℝ ↦ (s - 1 : ℂ) ^ (N + 1)) =
          fun s : ℝ ↦ (((s - 1) ^ (N + 1) : ℝ) : ℂ) := by ext s; push_cast; rfl
      rw [hreal]
      exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.sub contDiff_const).pow (N + 1))
    have hsm_cd : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_id.pow m)
    rw [iteratedDeriv_mul (hsm_cd.contDiffAt.of_le (mod_cast le_top))
      (hpow_cd.contDiffAt.of_le (mod_cast le_top))]
    have hterm : ∀ i ∈ Finset.range (N + 2),
        ((N + 1).choose i : ℂ) * iteratedDeriv i (fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ)) 1 *
          iteratedDeriv (N + 1 - i) (fun s : ℝ ↦ (s - 1 : ℂ) ^ (N + 1)) 1 =
        if i = 0 then ((N + 1).factorial : ℂ) else 0 := by
      intro i hi; by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, one_pow,
          Complex.ofReal_one, Nat.sub_zero, ↓reduceIte]
        rw [iteratedDeriv_sub_one_pow_complex, Nat.descFactorial_self, Nat.sub_self, pow_zero,
          mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hi0 h).elim), iteratedDeriv_sub_one_pow_complex]
        have hsub0 : ((1 : ℝ) : ℂ) - 1 = 0 := by norm_num
        rw [hsub0, zero_pow (Nat.sub_ne_zero_of_lt
          (Nat.sub_lt (Nat.succ_pos N) (Nat.pos_of_ne_zero hi0))), mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm]; simp
  have hval_ne : ((sphereRadialDerivCLM E)^[N + 1] (delta e)) ψ ≠ 0 := by
    rw [hpair, htel]
    change (-1 : ℂ) ^ (N + 1) *
      (radialDeriv^[N + 1] (fun η : E ↦ (((‖η‖ : ℝ) ^ m : ℝ) : ℂ) * ψ η)) e ≠ 0
    rw [← hray, hev_e.iteratedDeriv_eq (N + 1)]
    change (-1 : ℂ) ^ (N + 1) * iteratedDeriv (N + 1)
      ((fun s : ℝ ↦ ((s ^ m : ℝ) : ℂ)) * (fun s : ℝ ↦ (s - 1 : ℂ) ^ (N + 1))) 1 ≠ 0
    rw [hderiv_e]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + 1)))
  exact hval_ne hzero

end Witnesses
end TemperedDistribution
