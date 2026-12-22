module

public import PaperLib.Analysis.HarmonicAnalysis.LocalField.FourierDuality
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Riemann--Lebesgue Lemma and $L^1 \cap L^2$ Fourier Compatibility on $K^n$

This module establishes the $L^1$ uniform bounds, continuity, and $L^1 \cap L^2$ compatibility and
inversion identities for `LocalFieldAnalysis.localVecFourier` and
`LocalFieldAnalysis.localVecFourierInv` on $K^n = (\mathrm{Fin}\,n \to K)$ over any nonarchimedean
local field $K$, proves the Riemann--Lebesgue lemma (`Tendsto ... (cocompact _) (𝓝 0)`), and
constructs the contractive $\mathbb{C}$-linear operators
`LocalFieldAnalysis.localVecFourierC0` and `LocalFieldAnalysis.localVecFourierInvC0` from
$L^1(K^n, \mu_{K^n})$ into $C_0(K^n, \mathbb{C})$, together with a concrete witness on
$\mathbb{Q}_2^2$. All declarations are proved under standard Lean axioms.

## Main declarations

* `LocalFieldAnalysis.norm_localVecFourier_le_integral_norm`,
  `LocalFieldAnalysis.norm_localVecFourierInv_le_integral_norm`,
  `LocalFieldAnalysis.integrable_mul_addChar_dotBilin`,
  `LocalFieldAnalysis.continuous_localVecFourier`,
  `LocalFieldAnalysis.continuous_localVecFourierInv`: $L^1$ uniform bounds, integrability of
  character twists, and continuity of the forward and inverse transforms on $L^1(K^n)$.
* `LocalFieldAnalysis.localVecFourierLp_eq_localVecFourier_of_memLp_integrable`,
  `LocalFieldAnalysis.localVecFourierLp_symm_eq_localVecFourierInv_of_memLp_integrable`,
  `LocalFieldAnalysis.localVecFourierInv_localVecFourierLp_ae`,
  `LocalFieldAnalysis.localVecFourier_localVecFourierLp_symm_ae`,
  `LocalFieldAnalysis.localVecFourier_localVecFourierLp_ae`: compatibility of $L^2$ Plancherel
  with $L^1$ integral transforms and $L^1 \cap L^2$ Fourier inversion almost everywhere.
* `LocalFieldAnalysis.localVecFourier_zeroAtInfty`,
  `LocalFieldAnalysis.localVecFourierInv_zeroAtInfty`,
  `LocalFieldAnalysis.localVecFourierZeroAtInfty`,
  `LocalFieldAnalysis.localVecFourierZeroAtInfty_def`,
  `LocalFieldAnalysis.localVecFourierZeroAtInfty_apply`,
  `LocalFieldAnalysis.norm_localVecFourierZeroAtInfty_le`,
  `LocalFieldAnalysis.localVecFourierInvZeroAtInfty`,
  `LocalFieldAnalysis.localVecFourierInvZeroAtInfty_def`,
  `LocalFieldAnalysis.localVecFourierInvZeroAtInfty_apply`,
  `LocalFieldAnalysis.norm_localVecFourierInvZeroAtInfty_le`,
  `LocalFieldAnalysis.L1_norm_eq_integral_norm`,
  `LocalFieldAnalysis.localVecFourierC0`, `LocalFieldAnalysis.localVecFourierC0_def`,
  `LocalFieldAnalysis.localVecFourierC0_apply`, `LocalFieldAnalysis.norm_localVecFourierC0_le`,
  `LocalFieldAnalysis.localVecFourierInvC0`, `LocalFieldAnalysis.localVecFourierInvC0_def`,
  `LocalFieldAnalysis.localVecFourierInvC0_apply`,
  `LocalFieldAnalysis.norm_localVecFourierInvC0_le`: Riemann--Lebesgue lemma and contractive
  linear operators $L^1(K^n, \mu_{K^n}) \to C_0(K^n, \mathbb{C})$.
* `LocalFieldAnalysis.localVecFourier_padic_two_witness`: concrete non-vacuity witness on
  $\mathbb{Q}_2^2$.

## References

* Alexandra V. Antoniouk, Anatoly N. Kochubei, *Non-Archimedean Kelvin Transformation*,
  arXiv:2511.02858 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LocalFieldAnalysis

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel
open scoped ComplexInnerProductSpace ENNReal NNRat NNReal Pointwise ZeroAtInfty

/-! ### $L^1$ Bounds, Continuity, and $L^1 \cap L^2$ Compatibility -/

section FourierL1AndCompatibility

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]

/-- Uniform $L^1$ bound for `localVecFourier`: $\|\mathcal{F}_\chi f(y)\| \le \|f\|_{L^1}$. -/
theorem norm_localVecFourier_le_integral_norm {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (f : (Fin n → K) → ℂ) (y : Fin n → K) :
    ‖localVecFourier K n χ f y‖ ≤ ∫ x, ‖f x‖ ∂(localVecHaar K n) := by
  rw [localVecFourier_apply]
  exact (norm_integral_le_integral_norm _).trans_eq (by
    simp_rw [norm_mul, hχ.norm_apply_eq_one, mul_one])

/-- Uniform $L^1$ bound for `localVecFourierInv`:
$\|\mathcal{F}_\chi^{-1} g(x)\| \le \|g\|_{L^1}$. -/
theorem norm_localVecFourierInv_le_integral_norm {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (g : (Fin n → K) → ℂ) (x : Fin n → K) :
    ‖localVecFourierInv K n χ g x‖ ≤ ∫ ξ, ‖g ξ‖ ∂(localVecHaar K n) := by
  rw [localVecFourierInv_eq_localVecFourier_neg]
  exact norm_localVecFourier_le_integral_norm hχ g (-x)

/-- Twisting an integrable function on $K^n$ by $x \mapsto \chi(\langle x, y \rangle)$ preserves
integrability. -/
theorem integrable_mul_addChar_dotBilin {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {g : (Fin n → K) → ℂ} (hg : Integrable g (localVecHaar K n)) (y : Fin n → K) :
    Integrable (fun x ↦ g x * χ (dotBilin K n x y)) (localVecHaar K n) := by
  have hcont : Continuous (fun x : Fin n → K ↦ χ (dotBilin K n x y)) := by
    refine hχ.continuous.comp ?_; simp_rw [dotBilin_apply]; fun_prop
  exact hg.norm.mono (hg.1.mul hcont.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
    rw [norm_mul, hχ.norm_apply_eq_one, mul_one, norm_norm])

/-- Continuity of `localVecFourier K n χ f` for any $f \in L^1(K^n)$. -/
@[fun_prop]
theorem continuous_localVecFourier {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : Integrable f (localVecHaar K n)) :
    Continuous (localVecFourier K n χ f) := by
  have hcont_dot (x : Fin n → K) : Continuous (fun y : Fin n → K ↦ dotBilin K n x y) := by
    simp_rw [dotBilin_apply]; fun_prop
  rw [funext (localVecFourier_apply χ f)]
  refine continuous_of_dominated (F := fun y x ↦ f x * χ (dotBilin K n x y))
    (bound := fun x ↦ ‖f x‖) (fun y ↦ (integrable_mul_addChar_dotBilin hχ hf y).1)
    (fun y ↦ Eventually.of_forall fun x ↦ by rw [norm_mul, hχ.norm_apply_eq_one, mul_one])
    hf.norm (Eventually.of_forall fun x ↦ continuous_const.mul (hχ.continuous.comp (hcont_dot x)))

/-- Continuity of `localVecFourierInv K n χ g` for any $g \in L^1(K^n)$. -/
@[fun_prop]
theorem continuous_localVecFourierInv {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {g : (Fin n → K) → ℂ} (hg : Integrable g (localVecHaar K n)) :
    Continuous (localVecFourierInv K n χ g) := by
  have hfn : localVecFourierInv K n χ g = (localVecFourier K n χ g) ∘ Neg.neg :=
    funext (localVecFourierInv_eq_localVecFourier_neg χ g)
  rw [hfn]; exact (continuous_localVecFourier hχ hg).comp continuous_neg

omit [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] in
private lemma mem_localSchwartz_indicator_mul (U : Set (Fin n → K)) (hUo : IsOpen U)
    (hUc : IsCompact U) {φ : (Fin n → K) → ℂ} (hφ : φ ∈ localSchwartz (Fin n → K)) :
    U.indicator φ ∈ localSchwartz (Fin n → K) := by
  have hind := localSchwartz_indicator_isCompact_isOpen hUc hUo (1 : ℂ)
  have heq : U.indicator φ = (U.indicator fun _ ↦ (1 : ℂ)) * φ := by
    ext x; by_cases hx : x ∈ U <;> simp [hx]
  rw [heq, mem_localSchwartz_iff]; exact ⟨hind.1.mul hφ.1, hφ.2.mul_left⟩

private lemma ae_eq_of_memLp_bounded_forall_integral_mul_star {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {u : Lp ℂ 2 (localVecHaar K n)} {v : (Fin n → K) → ℂ}
    (hv_cont : Continuous v) {C : ℝ} (hv_bdd : ∀ x, ‖v x‖ ≤ C)
    (hint : ∀ φ ∈ localSchwartz (Fin n → K),
      ∫ x, u x * star (φ x) ∂(localVecHaar K n) =
        ∫ x, v x * star (φ x) ∂(localVecHaar K n)) :
    (u : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] v := by
  let μ := localVecHaar K n
  have hC0 : 0 ≤ C := (norm_nonneg (v 0)).trans (hv_bdd 0)
  have hN (N : ℕ) : ∀ᵐ x ∂μ, x ∈ (localLatticeBox K n (-(N : ℤ)) : Set (Fin n → K)) →
      u x = v x := by
    let U : Set (Fin n → K) := localLatticeBox K n (-(N : ℤ))
    have hUo := isOpen_localLatticeBox (F := K) n (-(N : ℤ))
    have hUc := isCompact_localLatticeBox (F := K) n (-(N : ℤ))
    have hvU : MemLp (U.indicator v) 2 μ := by
      rw [memLp_two_iff_integrable_sq_norm
        (hv_cont.aestronglyMeasurable.indicator hUo.measurableSet)]
      refine ((integrableOn_const (C := C ^ 2) hUc.measure_ne_top).integrable_indicator
        hUo.measurableSet).mono'
        ((hv_cont.aestronglyMeasurable.indicator hUo.measurableSet).norm.pow 2)
        (Eventually.of_forall fun x ↦ ?_)
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        exact sq_le_sq' (by linarith [norm_nonneg (v x)]) (hv_bdd x)
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]; norm_num
    let Δ : (Fin n → K) → ℂ := U.indicator (u : (Fin n → K) → ℂ) - U.indicator v
    have hΔ : MemLp Δ 2 μ := ((Lp.memLp u).indicator hUo.measurableSet.nullMeasurableSet).sub hvU
    have horth : ∀ (φ : (Fin n → K) → ℂ) (hφ : φ ∈ localSchwartz (Fin n → K)),
        ⟪(localSchwartz_memLp μ hφ).toLp φ, hΔ.toLp Δ⟫ = 0 := by
      intro φ hφ
      have hUφ := mem_localSchwartz_indicator_mul U hUo hUc hφ
      have hae : (fun x ↦ inner ℂ (((localSchwartz_memLp μ hφ).toLp φ) x) ((hΔ.toLp Δ) x)) =ᵐ[μ]
          fun x ↦ u x * star ((U.indicator φ) x) - v x * star ((U.indicator φ) x) := by
        filter_upwards [(localSchwartz_memLp μ hφ).coeFn_toLp, hΔ.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply']; dsimp only [Δ, Pi.sub_apply]
        by_cases hx : x ∈ U
        · simp [hx, RCLike.star_def, mul_comm]; ring
        · simp [hx]
      have hu_int : Integrable (fun x ↦ u x * star ((U.indicator φ) x)) μ :=
        (Lp.memLp u).integrable_mul (localSchwartz_memLp μ hUφ).star
      have hv_int : Integrable (fun x ↦ v x * star ((U.indicator φ) x)) μ :=
        ((localSchwartz_integrable μ hUφ).norm.const_mul C).mono'
          (hv_cont.aestronglyMeasurable.mul
            (localSchwartz_memLp μ hUφ).star.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_right (hv_bdd x) (norm_nonneg _))
      rw [L2.inner_def, integral_congr_ae hae, integral_sub hu_int hv_int, sub_eq_zero]
      exact hint (U.indicator φ) hUφ
    have hclosed : IsClosed {w : Lp ℂ 2 μ | ⟪w, hΔ.toLp Δ⟫ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : Set.range (localSchwartzToLp K n) ⊆ {w : Lp ℂ 2 μ | ⟪w, hΔ.toLp Δ⟫ = 0} := by
      rintro _ ⟨⟨φ, hφ⟩, rfl⟩; rw [localSchwartzToLp_apply]; exact horth φ hφ
    have hzero_all : ∀ w : Lp ℂ 2 μ, ⟪w, hΔ.toLp Δ⟫ = 0 := fun w ↦
      (hclosed.closure_subset_iff.mpr hsub) (denseRange_localSchwartzToLp (K := K) (n := n) hχ w)
    have hnorm0 : ‖hΔ.toLp Δ‖ ^ 2 = 0 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (hΔ.toLp Δ), hzero_all (hΔ.toLp Δ),
        map_zero]
    have hΔ0 : hΔ.toLp Δ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    filter_upwards [hΔ.coeFn_toLp.symm.trans (hΔ0 ▸ Lp.coeFn_zero ℂ 2 μ)] with x hx hxU
    dsimp only [Δ, Pi.sub_apply, Pi.zero_apply] at hx
    rwa [Set.indicator_of_mem hxU, Set.indicator_of_mem hxU, sub_eq_zero] at hx
  filter_upwards [ae_all_iff.mpr hN] with x hx
  obtain ⟨m, hm⟩ := exists_mem_localLatticeBox x
  exact hx (-m).toNat (localLatticeBox_antitone n (by omega) hm)

private lemma integral_mul_star_eq_inner {w : Lp ℂ 2 (localVecHaar K n)} {ψ : (Fin n → K) → ℂ}
    (hψ : ψ ∈ localSchwartz (Fin n → K)) :
    ∫ x, w x * star (ψ x) ∂(localVecHaar K n) =
      ⟪(localSchwartz_memLp (localVecHaar K n) hψ).toLp ψ, w⟫ := by
  rw [L2.inner_def]
  exact integral_congr_ae
    ((localSchwartz_memLp (localVecHaar K n) hψ).coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply', mul_comm, RCLike.star_def])

/-- Compatibility between $L^2$ Plancherel and $L^1$ forward Fourier transforms for
$f \in L^1(K^n) \cap L^2(K^n)$. -/
theorem localVecFourierLp_eq_localVecFourier_of_memLp_integrable {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {f : (Fin n → K) → ℂ}
    (hf₁ : Integrable f (localVecHaar K n)) (hf₂ : MemLp f 2 (localVecHaar K n)) :
    (localVecFourierLp K n χ hχ (hf₂.toLp f) : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n]
      localVecFourier K n χ f := by
  let μ := localVecHaar K n
  refine ae_eq_of_memLp_bounded_forall_integral_mul_star hχ
    (continuous_localVecFourier hχ hf₁) (norm_localVecFourier_le_integral_norm hχ f) fun φ hφ ↦ ?_
  have hinv_s := localVecFourierInv_mem_localSchwartz hχ hφ
  have hfl : (localSchwartz_memLp μ hφ).toLp φ = localVecFourierLp K n χ hχ
      ((localSchwartz_memLp μ hinv_s).toLp (localVecFourierInv K n χ φ)) := by
    rw [localVecFourierLp_of_mem_localSchwartz hχ hinv_s]
    exact MemLp.toLp_congr _ _
      (Eventually.of_forall (congrFun (localVecFourier_localVecFourierInv hχ hφ).symm))
  have h2 : ⟪(localSchwartz_memLp μ hφ).toLp φ, localVecFourierLp K n χ hχ (hf₂.toLp f)⟫ =
      ∫ x, f x * star (localVecFourierInv K n χ φ x) ∂μ := by
    rw [hfl, localVecFourierLp_inner, L2.inner_def]
    exact integral_congr_ae (((localSchwartz_memLp μ hinv_s).coeFn_toLp.and hf₂.coeFn_toLp).mono
      fun x ⟨hx1, hx2⟩ ↦ by
        dsimp only; rw [hx1, hx2, RCLike.inner_apply', mul_comm, RCLike.star_def])
  rw [integral_mul_star_eq_inner hφ, h2,
    ← integral_localVecFourier_mul_star hχ hf₁ (localSchwartz_integrable μ hφ)]

/-- $L^1 \cap L^2$ inversion identity: if $u \in L^2(K^n)$ has $\mathcal{F}_\chi u \in L^1(K^n)$,
then $u = \mathcal{F}_\chi^{-1}(\mathcal{F}_\chi u)$ almost everywhere. -/
theorem localVecFourierInv_localVecFourierLp_ae {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {u : Lp ℂ 2 (localVecHaar K n)}
    (hg : Integrable (localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ) (localVecHaar K n)) :
    (u : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n]
      localVecFourierInv K n χ (localVecFourierLp K n χ hχ u) := by
  let μ := localVecHaar K n
  refine ae_eq_of_memLp_bounded_forall_integral_mul_star hχ
    (continuous_localVecFourierInv hχ hg)
    (norm_localVecFourierInv_le_integral_norm hχ (localVecFourierLp K n χ hχ u)) fun φ hφ ↦ ?_
  have h2 : ⟪(localSchwartz_memLp μ hφ).toLp φ, u⟫ =
      ∫ y, (localVecFourierLp K n χ hχ u) y * star (localVecFourier K n χ φ y) ∂μ := by
    rw [← localVecFourierLp_inner hχ ((localSchwartz_memLp μ hφ).toLp φ) u,
      localVecFourierLp_of_mem_localSchwartz hχ hφ,
      ← integral_mul_star_eq_inner (localVecFourier_mem_localSchwartz hχ hφ)]
  rw [integral_mul_star_eq_inner hφ, h2,
    ← integral_localVecFourierInv_mul_star hχ hg (localSchwartz_integrable μ hφ)]

/-- Compatibility between the inverse $L^2$ Plancherel operator and the $L^1$ inverse Fourier
transform for $g \in L^1(K^n) \cap L^2(K^n)$. -/
theorem localVecFourierLp_symm_eq_localVecFourierInv_of_memLp_integrable {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {g : (Fin n → K) → ℂ}
    (hg₁ : Integrable g (localVecHaar K n)) (hg₂ : MemLp g 2 (localVecHaar K n)) :
    ((localVecFourierLp K n χ hχ).symm (hg₂.toLp g) : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n]
      localVecFourierInv K n χ g := by
  let u : Lp ℂ 2 (localVecHaar K n) := (localVecFourierLp K n χ hχ).symm (hg₂.toLp g)
  have hu : (localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] g := by
    change (localVecFourierLp K n χ hχ ((localVecFourierLp K n χ hχ).symm (hg₂.toLp g)) :
      (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] g
    rw [(localVecFourierLp K n χ hχ).apply_symm_apply]; exact hg₂.coeFn_toLp
  have hinv := localVecFourierInv_localVecFourierLp_ae hχ (hg₁.congr hu.symm)
  refine hinv.trans (Eventually.of_forall fun x ↦ ?_)
  rw [localVecFourierInv_apply, localVecFourierInv_apply]
  exact integral_congr_ae (hu.mono fun ξ hξ ↦ by dsimp only; rw [hξ])

/-- Symmetric $L^1 \cap L^2$ inversion identity: if $u \in L^2(K^n)$ has
$\mathcal{F}_\chi^{-1} u \in L^1(K^n)$, then $u = \mathcal{F}_\chi(\mathcal{F}_\chi^{-1} u)$
almost everywhere. -/
theorem localVecFourier_localVecFourierLp_symm_ae {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {u : Lp ℂ 2 (localVecHaar K n)}
    (hg : Integrable ((localVecFourierLp K n χ hχ).symm u : (Fin n → K) → ℂ)
      (localVecHaar K n)) :
    (u : (Fin n → K) → ℂ) =ᵐ[localVecHaar K n]
      localVecFourier K n χ ((localVecFourierLp K n χ hχ).symm u) := by
  have h := localVecFourierLp_eq_localVecFourier_of_memLp_integrable hχ hg
    (Lp.memLp ((localVecFourierLp K n χ hχ).symm u))
  rwa [Lp.toLp_coeFn, (localVecFourierLp K n χ hχ).apply_symm_apply] at h

/-- Reflected $L^1 \cap L^2$ Fourier relation: if $u \in L^2(K^n)$ has
$\mathcal{F}_\chi u \in L^1(K^n)$, then $u(-x) = \mathcal{F}_\chi(\mathcal{F}_\chi u)(x)$
almost everywhere. -/
theorem localVecFourier_localVecFourierLp_ae {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {u : Lp ℂ 2 (localVecHaar K n)}
    (hg : Integrable (localVecFourierLp K n χ hχ u : (Fin n → K) → ℂ) (localVecHaar K n)) :
    (fun x ↦ (u : (Fin n → K) → ℂ) (-x)) =ᵐ[localVecHaar K n]
      localVecFourier K n χ (localVecFourierLp K n χ hχ u) := by
  have hcomp := (localVecFourierInv_localVecFourierLp_ae hχ hg).comp_tendsto
    (Measure.measurePreserving_neg (localVecHaar K n)).quasiMeasurePreserving.tendsto_ae
  refine hcomp.trans (Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, localVecFourierInv_eq_localVecFourier_neg, neg_neg]

end FourierL1AndCompatibility

/-! ### Riemann--Lebesgue Lemma and Contractive $C_0$ Operators -/

section RiemannLebesgue

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

section RiemannLebesgueZeroAtInfty

variable {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]

private lemma exists_localSchwartz_integral_norm_sub_le {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {g : (Fin n → K) → ℂ} (hg : Integrable g (localVecHaar K n))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h ∈ localSchwartz (Fin n → K), ∫ x, ‖g x - h x‖ ∂(localVecHaar K n) ≤ δ := by
  classical
  let μ := localVecHaar K n
  obtain ⟨gc, hgc_supp, hgc_int, hgc_cont, _⟩ :=
    hg.exists_hasCompactSupport_integral_sub_le (half_pos hδ)
  let rad : (Fin n → K) → ℕ := fun x ↦ (-((exists_mem_localLatticeBox x).choose)).toNat
  obtain ⟨M₀, hM₀⟩ :
      ∃ M : ℕ, tsupport gc ⊆ (localLatticeBox K n (-(M : ℤ)) : Set (Fin n → K)) := by
    obtain ⟨t, _, ht⟩ := hgc_supp.isCompact.elim_nhds_subcover
      (fun x ↦ (localLatticeBox K n (-(rad x : ℤ)) : Set (Fin n → K)))
      fun x _ ↦ (isOpen_localLatticeBox n _).mem_nhds
        (localLatticeBox_antitone n (by dsimp only [rad]; omega)
          (exists_mem_localLatticeBox x).choose_spec)
    refine ⟨t.sup rad, ht.trans (Set.iUnion₂_subset fun x hx ↦ localLatticeBox_antitone n (by
      have hle := Finset.le_sup (f := rad) hx; omega))⟩
  let U : Set (Fin n → K) := localLatticeBox K n (-(M₀ : ℤ))
  have hUo := isOpen_localLatticeBox (F := K) n (-(M₀ : ℤ))
  have hUc := isCompact_localLatticeBox (F := K) n (-(M₀ : ℤ))
  have hgc_lp : MemLp gc 2 μ := hgc_cont.memLp_of_hasCompactSupport hgc_supp
  set V : ℝ := Real.sqrt (μ.real U) + 1
  have hV_pos : 0 < V := by positivity
  set η : ℝ := (δ / 2) / V
  obtain ⟨_, hdist, ⟨⟨h₀, hh₀⟩, rfl⟩⟩ := Metric.dense_iff.mp
    (denseRange_localSchwartzToLp (K := K) (n := n) hχ)
    (hgc_lp.toLp gc) η (div_pos (half_pos hδ) hV_pos)
  rw [localSchwartzToLp_apply] at hdist
  refine ⟨U.indicator h₀, mem_localSchwartz_indicator_mul U hUo hUc hh₀, ?_⟩
  have h1_mem : MemLp (U.indicator fun _ ↦ (1 : ℝ)) 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_const.indicator hUo.measurableSet)]
    have hsq_eq :
        (fun x ↦ ‖U.indicator (fun _ ↦ (1 : ℝ)) x‖ ^ 2) = U.indicator (fun _ ↦ 1) := by
      ext x; by_cases hx : x ∈ U <;> simp [hx]
    rw [hsq_eq]
    exact (integrableOn_const (C := (1 : ℝ)) hUc.measure_ne_top).integrable_indicator
      hUo.measurableSet
  have h2_mem : MemLp (fun x ↦ ‖gc x - h₀ x‖) 2 μ := (hgc_lp.sub (localSchwartz_memLp μ hh₀)).norm
  have h1_norm : ‖h1_mem.toLp (U.indicator fun _ ↦ (1 : ℝ))‖ = Real.sqrt (μ.real U) := by
    have hsq : ‖h1_mem.toLp (U.indicator fun _ ↦ (1 : ℝ))‖ ^ 2 = μ.real U := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) (h1_mem.toLp _), L2.inner_def]
      have hae : (fun x ↦ inner ℝ ((h1_mem.toLp _) x) ((h1_mem.toLp _) x)) =ᵐ[μ]
          U.indicator (fun _ ↦ (1 : ℝ)) :=
        h1_mem.coeFn_toLp.mono fun x hx ↦ by
          dsimp only; rw [hx]; by_cases hxu : x ∈ U <;> simp [hxu]
      rw [integral_congr_ae hae, integral_indicator_const _ hUo.measurableSet, smul_eq_mul,
        mul_one]
      rfl
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hsq)
  have h2_norm : ‖h2_mem.toLp (fun x ↦ ‖gc x - h₀ x‖)‖ ≤ η := by
    rw [Lp.norm_toLp, show eLpNorm (fun x ↦ ‖gc x - h₀ x‖) 2 μ = eLpNorm (gc - h₀) 2 μ from
      eLpNorm_norm (gc - h₀) (hgc_lp.sub (localSchwartz_memLp μ hh₀)).aestronglyMeasurable,
      ← Lp.norm_toLp (gc - h₀) (hgc_lp.sub (localSchwartz_memLp μ hh₀)),
      MemLp.toLp_sub, ← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.mp hdist).le
  have hcs : ∫ x, ‖gc x - U.indicator h₀ x‖ ∂μ ≤ Real.sqrt (μ.real U) * η := by
    have hae : (fun x ↦ ‖gc x - U.indicator h₀ x‖) =ᵐ[μ]
        fun x ↦ inner ℝ ((h1_mem.toLp _) x) ((h2_mem.toLp _) x) :=
      (h1_mem.coeFn_toLp.and h2_mem.coeFn_toLp).mono fun x ⟨hx1, hx2⟩ ↦ by
        simp only [hx1, hx2, RCLike.inner_apply', conj_trivial, mul_comm]
        by_cases hxU : x ∈ U
        · simp [hxU]
        · simp [hxU, image_eq_zero_of_notMem_tsupport fun htx ↦ hxU (hM₀ htx)]
    rw [integral_congr_ae hae, ← L2.inner_def]
    exact (real_inner_le_norm _ _).trans (mul_le_mul h1_norm.le h2_norm (norm_nonneg _)
      (Real.sqrt_nonneg _))
  have hgc_le : ∫ x, ‖gc x - U.indicator h₀ x‖ ∂μ ≤ δ / 2 :=
    hcs.trans ((mul_le_mul_of_nonneg_right (show Real.sqrt (μ.real U) ≤ V by linarith)
      (div_pos (half_pos hδ) hV_pos).le).trans_eq
      (by rw [mul_comm, div_mul_cancel₀ _ hV_pos.ne']))
  have hint_diff : Integrable (fun x ↦ ‖gc x - U.indicator h₀ x‖) μ :=
    ((hgc_cont.integrable_of_hasCompactSupport hgc_supp).sub
      (localSchwartz_integrable μ (mem_localSchwartz_indicator_mul U hUo hUc hh₀))).norm
  have hint_gc : Integrable (fun x ↦ ‖g x - gc x‖) μ :=
    (hg.sub (hgc_cont.integrable_of_hasCompactSupport hgc_supp)).norm
  have htri : ∫ x, ‖g x - U.indicator h₀ x‖ ∂μ ≤
      ∫ x, (‖g x - gc x‖ + ‖gc x - U.indicator h₀ x‖) ∂μ :=
    integral_mono (hg.sub (localSchwartz_integrable μ
      (mem_localSchwartz_indicator_mul U hUo hUc hh₀))).norm
      (hint_gc.add hint_diff) fun x ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [integral_add hint_gc hint_diff] at htri
  change ∫ x, ‖g x - gc x‖ ∂μ ≤ δ / 2 at hgc_int
  linarith [hgc_int, hgc_le, htri]

/-- **Riemann--Lebesgue lemma for `localVecFourier`:** for any $f \in L^1(K^n)$,
`localVecFourier K n χ f` tends to $0$ along `cocompact (Fin n → K)`. -/
theorem localVecFourier_zeroAtInfty {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : Integrable f (localVecHaar K n)) :
    Tendsto (localVecFourier K n χ f) (cocompact (Fin n → K)) (𝓝 0) := by
  let μ := localVecHaar K n
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨h, hh_mem, hh_int⟩ := exists_localSchwartz_integral_norm_sub_le hχ hf (half_pos hε)
  filter_upwards [(localVecFourier_mem_localSchwartz hχ hh_mem).2.isCompact.compl_mem_cocompact]
    with y hy
  have hy0 : localVecFourier K n χ h y = 0 := image_eq_zero_of_notMem_tsupport hy
  have hsub : localVecFourier K n χ f y = localVecFourier K n χ (f - h) y := by
    rw [localVecFourier_apply, localVecFourier_apply]
    simp_rw [Pi.sub_apply, sub_mul]
    rw [integral_sub (integrable_mul_addChar_dotBilin hχ hf y)
      (integrable_mul_addChar_dotBilin hχ (localSchwartz_integrable μ hh_mem) y),
      ← localVecFourier_apply χ h y, hy0, sub_zero]
  rw [dist_zero_right, hsub]
  exact (norm_localVecFourier_le_integral_norm hχ (f - h) y).trans_lt
    (hh_int.trans_lt (half_lt_self hε))

/-- **Riemann--Lebesgue lemma for `localVecFourierInv`:** for any $g \in L^1(K^n)$,
`localVecFourierInv K n χ g` tends to $0$ along `cocompact (Fin n → K)`. -/
theorem localVecFourierInv_zeroAtInfty {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {g : (Fin n → K) → ℂ} (hg : Integrable g (localVecHaar K n)) :
    Tendsto (localVecFourierInv K n χ g) (cocompact (Fin n → K)) (𝓝 0) := by
  have hfn : localVecFourierInv K n χ g = (localVecFourier K n χ g) ∘ Neg.neg :=
    funext (localVecFourierInv_eq_localVecFourier_neg χ g)
  rw [hfn]
  exact (localVecFourier_zeroAtInfty hχ hg).comp
    (Homeomorph.neg (Fin n → K)).toCocompactMap.cocompact_tendsto'

end RiemannLebesgueZeroAtInfty

variable (K) in
/-- The forward Fourier transform of $f \in L^1(K^n)$ bundled in $C_0(K^n, \mathbb{C})$. -/
noncomputable def localVecFourierZeroAtInfty (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : Integrable f (localVecHaar K n)) :
    C₀(Fin n → K, ℂ) where
  toFun := localVecFourier K n χ f
  continuous_toFun := continuous_localVecFourier hχ hf
  zero_at_infty' := localVecFourier_zeroAtInfty hχ hf

variable (K) in
/-- Defining formula for `localVecFourierZeroAtInfty`. -/
theorem localVecFourierZeroAtInfty_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : Integrable f (localVecHaar K n)) :
    localVecFourierZeroAtInfty K n χ hχ hf =
      ⟨⟨localVecFourier K n χ f, continuous_localVecFourier hχ hf⟩,
        localVecFourier_zeroAtInfty hχ hf⟩ := by rfl

/-- Pointwise evaluation of `localVecFourierZeroAtInfty`. -/
@[simp, grind =]
theorem localVecFourierZeroAtInfty_apply {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : Integrable f (localVecHaar K n)) (y : Fin n → K) :
    localVecFourierZeroAtInfty K n χ hχ hf y = localVecFourier K n χ f y := by rfl

/-- Uniform norm bound for `localVecFourierZeroAtInfty`. -/
theorem norm_localVecFourierZeroAtInfty_le {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {f : (Fin n → K) → ℂ} (hf : Integrable f (localVecHaar K n)) :
    ‖localVecFourierZeroAtInfty K n χ hχ hf‖ ≤ ∫ x, ‖f x‖ ∂(localVecHaar K n) := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact norm_localVecFourier_le_integral_norm hχ f

variable (K) in
/-- The inverse Fourier transform of $g \in L^1(K^n)$ bundled in $C_0(K^n, \mathbb{C})$. -/
noncomputable def localVecFourierInvZeroAtInfty (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ)
    {g : (Fin n → K) → ℂ} (hg : Integrable g (localVecHaar K n)) :
    C₀(Fin n → K, ℂ) where
  toFun := localVecFourierInv K n χ g
  continuous_toFun := continuous_localVecFourierInv hχ hg
  zero_at_infty' := localVecFourierInv_zeroAtInfty hχ hg

variable (K) in
/-- Defining formula for `localVecFourierInvZeroAtInfty`. -/
theorem localVecFourierInvZeroAtInfty_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ)
    {g : (Fin n → K) → ℂ} (hg : Integrable g (localVecHaar K n)) :
    localVecFourierInvZeroAtInfty K n χ hχ hg =
      ⟨⟨localVecFourierInv K n χ g, continuous_localVecFourierInv hχ hg⟩,
        localVecFourierInv_zeroAtInfty hχ hg⟩ := by rfl

/-- Pointwise evaluation of `localVecFourierInvZeroAtInfty`. -/
@[simp, grind =]
theorem localVecFourierInvZeroAtInfty_apply {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {g : (Fin n → K) → ℂ} (hg : Integrable g (localVecHaar K n)) (x : Fin n → K) :
    localVecFourierInvZeroAtInfty K n χ hχ hg x = localVecFourierInv K n χ g x := by rfl

/-- Uniform norm bound for `localVecFourierInvZeroAtInfty`. -/
theorem norm_localVecFourierInvZeroAtInfty_le {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {g : (Fin n → K) → ℂ} (hg : Integrable g (localVecHaar K n)) :
    ‖localVecFourierInvZeroAtInfty K n χ hχ hg‖ ≤ ∫ ξ, ‖g ξ‖ ∂(localVecHaar K n) := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact norm_localVecFourierInv_le_integral_norm hχ g

/-- Equality of the $L^1$ norm and Bochner norm integral on `Lp ℂ 1 (localVecHaar K n)`. -/
theorem L1_norm_eq_integral_norm {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (g : Lp ℂ 1 (localVecHaar K n)) :
    ‖g‖ = ∫ ξ, ‖g ξ‖ ∂(localVecHaar K n) := by
  rw [L1.norm_def, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (L1.aestronglyMeasurable_coeFn g).norm]
  congr 1; exact lintegral_congr_ae (Eventually.of_forall fun ξ ↦ (ofReal_norm (g ξ)).symm)

variable (K) in
/-- **Riemann--Lebesgue continuous linear map (forward):** the contractive $\mathbb{C}$-linear
operator $\mathcal{F}_\chi : L^1(K^n, \mu_{K^n}) \to C_0(K^n, \mathbb{C})$. -/
noncomputable def localVecFourierC0 (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    Lp ℂ 1 (localVecHaar K n) →L[ℂ] C₀(Fin n → K, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ localVecFourierZeroAtInfty K n χ hχ (L1.integrable_coeFn f)
      map_add' := fun f₁ f₂ ↦ by
        ext y
        simp only [add_apply, localVecFourierZeroAtInfty_apply, localVecFourier_apply]
        have hae : (fun x ↦ (f₁ + f₂ : Lp ℂ 1 (localVecHaar K n)) x * χ (dotBilin K n x y)) =ᵐ[
            localVecHaar K n]
            fun x ↦ f₁ x * χ (dotBilin K n x y) + f₂ x * χ (dotBilin K n x y) :=
          (Lp.coeFn_add f₁ f₂).mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply, add_mul]
        rw [integral_congr_ae hae,
          integral_add (integrable_mul_addChar_dotBilin hχ (L1.integrable_coeFn f₁) y)
            (integrable_mul_addChar_dotBilin hχ (L1.integrable_coeFn f₂) y)]
      map_smul' := fun c f ↦ by
        ext y
        simp only [RingHom.id_apply, smul_apply, localVecFourierZeroAtInfty_apply,
          localVecFourier_apply, smul_eq_mul]
        have hae : (fun x ↦ (c • f : Lp ℂ 1 (localVecHaar K n)) x * χ (dotBilin K n x y)) =ᵐ[
            localVecHaar K n]
            fun x ↦ c * (f x * χ (dotBilin K n x y)) :=
          (Lp.coeFn_smul c f).mono fun x hx ↦ by
            dsimp only; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hae, integral_const_mul] }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, L1_norm_eq_integral_norm f]
      exact norm_localVecFourierZeroAtInfty_le hχ (L1.integrable_coeFn f)

/-- Defining formula for `localVecFourierC0` in terms of `localVecFourierZeroAtInfty`. -/
theorem localVecFourierC0_def {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) (f : Lp ℂ 1 (localVecHaar K n)) :
    localVecFourierC0 K n χ hχ f =
      localVecFourierZeroAtInfty K n χ hχ (L1.integrable_coeFn f) := by rfl

/-- Evaluation of `localVecFourierC0` at a point $y \in K^n$. -/
@[simp, grind =]
theorem localVecFourierC0_apply {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) (f : Lp ℂ 1 (localVecHaar K n))
    (y : Fin n → K) :
    localVecFourierC0 K n χ hχ f y = localVecFourier K n χ f y := by rfl

/-- Contraction bound: $\|\mathcal{F}_\chi f\|_{C_0} \le \|f\|_{L^1}$. -/
theorem norm_localVecFourierC0_le {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) (f : Lp ℂ 1 (localVecHaar K n)) :
    ‖localVecFourierC0 K n χ hχ f‖ ≤ ‖f‖ := by
  rw [localVecFourierC0_def, L1_norm_eq_integral_norm f]
  exact norm_localVecFourierZeroAtInfty_le hχ (L1.integrable_coeFn f)

variable (K) in
/-- **Riemann--Lebesgue continuous linear map (inverse):** the contractive $\mathbb{C}$-linear
operator $\mathcal{F}_\chi^{-1} : L^1(K^n, \mu_{K^n}) \to C_0(K^n, \mathbb{C})$. -/
noncomputable def localVecFourierInvC0 (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    Lp ℂ 1 (localVecHaar K n) →L[ℂ] C₀(Fin n → K, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ localVecFourierInvZeroAtInfty K n χ hχ (L1.integrable_coeFn g)
      map_add' := fun g₁ g₂ ↦ by
        ext x
        simp only [add_apply, localVecFourierInvZeroAtInfty_apply, localVecFourierInv_apply]
        have hae : (fun ξ ↦ (g₁ + g₂ : Lp ℂ 1 (localVecHaar K n)) ξ * χ (-(dotBilin K n ξ x))) =ᵐ[
            localVecHaar K n]
            fun ξ ↦ g₁ ξ * χ (-(dotBilin K n ξ x)) + g₂ ξ * χ (-(dotBilin K n ξ x)) :=
          (Lp.coeFn_add g₁ g₂).mono fun ξ hξ ↦ by dsimp only; rw [hξ, Pi.add_apply, add_mul]
        have hi (g : Lp ℂ 1 (localVecHaar K n)) :
            Integrable (fun ξ ↦ g ξ * χ (-(dotBilin K n ξ x))) (localVecHaar K n) := by
          simpa only [← dotBilin_apply] using by
            convert integrable_mul_addChar_dotBilin hχ (L1.integrable_coeFn g) (-x) using 3
            simp [map_neg]
        rw [integral_congr_ae hae, integral_add (hi g₁) (hi g₂)]
      map_smul' := fun c g ↦ by
        ext x
        simp only [RingHom.id_apply, smul_apply, localVecFourierInvZeroAtInfty_apply,
          localVecFourierInv_apply, smul_eq_mul]
        have hae : (fun ξ ↦ (c • g : Lp ℂ 1 (localVecHaar K n)) ξ * χ (-(dotBilin K n ξ x))) =ᵐ[
            localVecHaar K n]
            fun ξ ↦ c * (g ξ * χ (-(dotBilin K n ξ x))) :=
          (Lp.coeFn_smul c g).mono fun ξ hξ ↦ by
            dsimp only; rw [hξ, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_congr_ae hae, integral_const_mul] }
    1
    fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, L1_norm_eq_integral_norm g]
      exact norm_localVecFourierInvZeroAtInfty_le hχ (L1.integrable_coeFn g)

/-- Defining formula for `localVecFourierInvC0` in terms of `localVecFourierInvZeroAtInfty`. -/
theorem localVecFourierInvC0_def {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) (g : Lp ℂ 1 (localVecHaar K n)) :
    localVecFourierInvC0 K n χ hχ g =
      localVecFourierInvZeroAtInfty K n χ hχ (L1.integrable_coeFn g) := by rfl

/-- Evaluation of `localVecFourierInvC0` at a point $x \in K^n$. -/
@[simp, grind =]
theorem localVecFourierInvC0_apply {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ) (g : Lp ℂ 1 (localVecHaar K n))
    (x : Fin n → K) :
    localVecFourierInvC0 K n χ hχ g x = localVecFourierInv K n χ g x := by rfl

/-- Contraction bound: $\|\mathcal{F}_\chi^{-1} g\|_{C_0} \le \|g\|_{L^1}$. -/
theorem norm_localVecFourierInvC0_le {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    (g : Lp ℂ 1 (localVecHaar K n)) :
    ‖localVecFourierInvC0 K n χ hχ g‖ ≤ ‖g‖ := by
  rw [localVecFourierInvC0_def, L1_norm_eq_integral_norm g]
  exact norm_localVecFourierInvZeroAtInfty_le hχ (L1.integrable_coeFn g)

end RiemannLebesgue

/-! ### Concrete Non-Vacuity Witness on $\mathbb{Q}_2^2$ -/

section ConcreteWitnesses

private lemma norm_sq_toLp_eq_integral {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {f : (Fin n → K) → ℂ} (hf : MemLp f 2 (localVecHaar K n)) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂(localVecHaar K n) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (hf.toLp f), L2.inner_def]
  have hae : (fun x ↦ inner ℂ ((hf.toLp f) x) ((hf.toLp f) x)) =ᵐ[localVecHaar K n]
      fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) :=
    hf.coeFn_toLp.mono fun x hx ↦ by
      dsimp only; rw [hx, RCLike.inner_apply', Complex.conj_mul']; simp
  rw [integral_congr_ae hae, integral_complex_ofReal, RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- Concrete non-vacuity and Riemann--Lebesgue witness on $\mathbb{Q}_2^2$ with
`padicStdAddChar 2`. -/
theorem localVecFourier_padic_two_witness :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let χ := padicStdAddChar 2
    let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
    let f₁ : (Fin 2 → ℚ_[2]) → ℂ :=
      (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2])).indicator 1
    have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
    have hf₀ : f₀ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
      localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
    have hf₁ : f₁ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
      localSchwartz_indicator_isCompact_isOpen (isCompact_localLatticeBox 2 1)
        (isOpen_localLatticeBox 2 1) 1
    Nontrivial (Fin 2 → ℚ_[2]) ∧ IsRankZeroAddChar ℚ_[2] χ ∧ χ 1 = 1 ∧ χ ((2 : ℚ_[2])⁻¹) = -1 ∧
      localVecFourier ℚ_[2] 2 χ f₀ = f₀ ∧
      localVecFourierInv ℚ_[2] 2 χ (localVecFourier ℚ_[2] 2 χ f₁) = f₁ ∧
      ‖localVecFourierLp ℚ_[2] 2 χ hχ
        ((localSchwartz_memLp (localVecHaar ℚ_[2] 2) hf₁).toLp f₁)‖ = 1 / 2 ∧
      localVecFourierInvC0 ℚ_[2] 2 χ hχ
        ((localSchwartz_integrable (localVecHaar ℚ_[2] 2) hf₀).toL1 f₀) 0 = 1 ∧
      Tendsto (localVecFourierInv ℚ_[2] 2 χ f₀) (cocompact (Fin 2 → ℚ_[2])) (𝓝 0) := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let χ := padicStdAddChar 2
  let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
  let f₁ : (Fin 2 → ℚ_[2]) → ℂ :=
    (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2])).indicator 1
  have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
  have hf₀ : f₀ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
  have hf₁ : f₁ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen (isCompact_localLatticeBox 2 1)
      (isOpen_localLatticeBox 2 1) 1
  have h1 : χ 1 = 1 := by simpa [χ] using padicStdAddChar_coe_padicInt 2 (1 : ℤ_[2])
  have hinv2 : χ ((2 : ℚ_[2])⁻¹) = -1 := by
    dsimp only [χ]
    rw [show (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) by norm_num, padicStdAddChar_inv_p 2,
      show 2 * Real.pi * Complex.I / (2 : ℕ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  have hnorm_f₁ :
      ‖localVecFourierLp ℚ_[2] 2 χ hχ
        ((localSchwartz_memLp (localVecHaar ℚ_[2] 2) hf₁).toLp f₁)‖ = 1 / 2 := by
    rw [localVecFourierLp_norm]
    have hsq : ‖(localSchwartz_memLp (localVecHaar ℚ_[2] 2) hf₁).toLp f₁‖ ^ 2 = 1 / 4 := by
      rw [norm_sq_toLp_eq_integral]
      have hint : (fun x : Fin 2 → ℚ_[2] ↦ ‖f₁ x‖ ^ 2) =
          (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2])).indicator (fun _ ↦ (1 : ℝ)) := by
        ext x
        by_cases hx : x ∈ (localLatticeBox ℚ_[2] 2 1 : Set (Fin 2 → ℚ_[2])) <;> simp [f₁, hx]
      rw [hint, integral_indicator_const _ (isOpen_localLatticeBox 2 1).measurableSet,
        smul_eq_mul, mul_one, localVecHaar_real_localLatticeBox, Padic.natCard_residueField 2]
      norm_num
    nlinarith [norm_nonneg ((localSchwartz_memLp (localVecHaar ℚ_[2] 2) hf₁).toLp f₁)]
  have hc0_zero :
      localVecFourierInvC0 ℚ_[2] 2 χ hχ
        ((localSchwartz_integrable (localVecHaar ℚ_[2] 2) hf₀).toL1 f₀) 0 = 1 := by
    rw [localVecFourierInvC0_apply, localVecFourierInv_zero_right]
    rw [integral_congr_ae ((localSchwartz_integrable (localVecHaar ℚ_[2] 2) hf₀).coeFn_toL1),
      ← localVecFourierInv_zero_right χ f₀, localVecFourierInv_indicator_integerBox hχ]
    exact Set.indicator_of_mem (mem_integerBox.mpr fun _ ↦ zero_mem _) _
  refine ⟨inferInstance, hχ, h1, hinv2, localVecFourier_indicator_integerBox hχ,
    localVecFourierInv_localVecFourier hχ hf₁, hnorm_f₁, hc0_zero,
    localVecFourierInv_zeroAtInfty hχ (localSchwartz_integrable (localVecHaar ℚ_[2] 2) hf₀)⟩

end ConcreteWitnesses

end LocalFieldAnalysis
