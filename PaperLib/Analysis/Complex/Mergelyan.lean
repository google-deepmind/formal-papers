module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Topology.FilledHull

import PaperLib.Analysis.Complex.MergelyanKernel
import PaperLib.Analysis.Complex.RationalApproximation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Contour.Primitive

/-!
# Mergelyan's Polynomial and Exponential-Polynomial Approximation Theorems

This module completes Mergelyan's polynomial approximation theorem on compact planar sets without
bounded complementary components, derives uniform approximation of nowhere-vanishing
boundary-regular functions by exponentials of polynomials, and provides sharpness and non-vacuity
witnesses:

1. **Mergelyan's polynomial approximation theorem**:
   `Complex.mergelyan_polynomial_approx` (and its connected-complement specialization
   `Complex.mergelyan_polynomial_approx_of_isConnected_compl`) combines Cauchy--Pompeiu neighborhood
   holomorphization (`Complex.exists_differentiableOn_open_nhds_norm_sub_lt`) with Runge's
   polynomial approximation theorem (`Complex.runge_polynomial_approx`), yielding the full
   topological characterization `Complex.filledHull_eq_self_iff_mergelyan_polynomial_approx`.
2. **Nonvanishing exponential-of-polynomial approximation**:
   `Complex.mergelyan_exp_polynomial_approx` (and its connected-complement version
   `Complex.mergelyan_exp_polynomial_approx_of_isConnected_compl`) approximates any
   nowhere-vanishing function continuous on $K$ and holomorphic on $\mathrm{int}(K)$ uniformly on
   $K$ by $z \mapsto \exp(P(z))$ with $P \in \mathbb{C}[X]$, via polynomial approximation, root
   splitting over $\mathbb{C}$, holomorphic logarithms on slit neighborhoods avoiding each root,
   and Runge approximation of the resulting logarithm.
3. **Sharpness and non-vacuity witnesses**:
   * `Complex.not_forall_exists_polynomial_norm_conj_sub_lt` and
     `Complex.not_exists_polynomial_norm_conj_lt_one_closedBall` show that interior holomorphy is
     necessary ($\bar{z}$ on $\overline{B}(0, 1)$ cannot be approximated within $1$ by
     polynomials).
   * `Complex.not_forall_exists_polynomial_norm_inv_sub_lt_sphere` shows that $\widehat{K} = K$ is
     necessary ($z^{-1}$ on $\partial B(0, 1)$ cannot be approximated within $1$ by polynomials).
   * `Complex.mergelyan_cpow_three_halves_witness` shows that $z \mapsto z^{3/2}$ on
     $\overline{B}(1, 1)$ is uniformly approximable by polynomials via Mergelyan's theorem while
     admitting no holomorphic extension to any open neighborhood of $\overline{B}(1, 1)$.

## Main declarations

* `Complex.mergelyan_polynomial_approx`,
  `Complex.mergelyan_polynomial_approx_of_isConnected_compl`,
  `Complex.filledHull_eq_self_iff_mergelyan_polynomial_approx`.
* `Complex.mergelyan_exp_polynomial_approx`,
  `Complex.mergelyan_exp_polynomial_approx_of_isConnected_compl`.
* `Complex.not_forall_exists_polynomial_norm_conj_sub_lt`,
  `Complex.not_exists_polynomial_norm_conj_lt_one_closedBall`,
  `Complex.not_forall_exists_polynomial_norm_inv_sub_lt_sphere`,
  `Complex.mergelyan_cpow_three_halves_witness`.

## References

* Łukasz Pańkowski, *Joint universality of the Riemann zeta-function with arbitrary real shift
  parameters*, arXiv:2610.41600 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Complex Filter Metric Polynomial Set Topology

namespace Complex

/-! ### 1. Mergelyan's Polynomial Approximation Theorem -/

private lemma filledHull_eq_self_of_isCompact_isConnected_compl {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) : TauCeti.filledHull K = K :=
  TauCeti.filledHull_eq_self hKc.isPreconnected fun hb ↦
    NormedSpace.unbounded_univ ℝ ℂ (union_compl_self K ▸ hK.isBounded.union hb)

/-- **Mergelyan's polynomial approximation theorem**: if $K \subseteq \mathbb{C}$ is compact with
no bounded complementary components (`TauCeti.filledHull K = K`), then every function continuous on
$K$ and complex differentiable on $\mathrm{int}(K)$ can be approximated uniformly on $K$ by complex
polynomials. -/
theorem mergelyan_polynomial_approx {K : Set ℂ} (hK : IsCompact K)
    (hK_fill : TauCeti.filledHull K = K) {f : ℂ → ℂ} (hfc : ContinuousOn f K)
    (hfd : DifferentiableOn ℂ f (interior K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], ∀ z ∈ K, ‖f z - P.eval z‖ < ε := by
  obtain ⟨Ω, g, hΩ, hKΩ, hgd, hfg⟩ :=
    exists_differentiableOn_open_nhds_norm_sub_lt hK hK_fill hfc hfd (half_pos hε)
  obtain ⟨P, hP⟩ := runge_polynomial_approx hK hK_fill hΩ hKΩ hgd (half_pos hε)
  refine ⟨P, fun z hz ↦ ?_⟩
  calc ‖f z - P.eval z‖
      = ‖(f z - g z) + (g z - P.eval z)‖ := by ring_nf
    _ ≤ ‖f z - g z‖ + ‖g z - P.eval z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hfg z hz) (hP z hz)
    _ = ε := add_halves ε

/-- **Mergelyan's polynomial approximation theorem (connected-complement form)**: if
$K \subseteq \mathbb{C}$ is compact with connected complement $K^c$, then every function continuous
on $K$ and complex differentiable on $\mathrm{int}(K)$ can be approximated uniformly on $K$ by
complex polynomials. -/
theorem mergelyan_polynomial_approx_of_isConnected_compl {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) {f : ℂ → ℂ} (hfc : ContinuousOn f K)
    (hfd : DifferentiableOn ℂ f (interior K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], ∀ z ∈ K, ‖f z - P.eval z‖ < ε :=
  mergelyan_polynomial_approx hK (filledHull_eq_self_of_isCompact_isConnected_compl hK hKc)
    hfc hfd hε

/-- **Topological characterization for Mergelyan polynomial approximation**: for a compact set
$K \subseteq \mathbb{C}$, every function continuous on $K$ and complex differentiable on
$\mathrm{int}(K)$ is uniformly approximable on $K$ by complex polynomials if and only if
`TauCeti.filledHull K = K`. -/
theorem filledHull_eq_self_iff_mergelyan_polynomial_approx {K : Set ℂ} (hK : IsCompact K) :
    TauCeti.filledHull K = K ↔
      ∀ f : ℂ → ℂ, ContinuousOn f K → DifferentiableOn ℂ f (interior K) →
        ∀ ε > 0, ∃ P : ℂ[X], ∀ z ∈ K, ‖f z - P.eval z‖ < ε := by
  refine ⟨fun hfill f hfc hfd ε hε ↦ mergelyan_polynomial_approx hK hfill hfc hfd hε,
    fun h ↦ ?_⟩
  exact (filledHull_eq_self_iff_polynomial_approx hK).mpr fun U _ hKU f hf ε hε ↦
    h f (hf.continuousOn.mono hKU) (hf.mono (interior_subset.trans hKU)) ε hε

/-! ### 2. Nonvanishing Exponential-of-Polynomial Approximation -/

private lemma exists_differentiableOn_exp_eq_sub_of_notMem_filledHull {K : Set ℂ}
    (hK : IsCompact K) {r : ℂ} (hr : r ∉ TauCeti.filledHull K) :
    ∃ (V : Set ℂ) (L : ℂ → ℂ), IsOpen V ∧ K ⊆ V ∧ DifferentiableOn ℂ L V ∧
      ∀ z ∈ V, Complex.exp (L z) = z - r := by
  have hrK : r ∈ Kᶜ := fun h ↦ hr (TauCeti.subset_filledHull h)
  let C : Set ℂ := connectedComponentIn Kᶜ r
  have hCo : IsOpen C := hK.isClosed.isOpen_compl.connectedComponentIn
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.mpr hrK
  have hCub : ¬ IsBounded C := TauCeti.mem_filledHull_iff.not.mp hr
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨w, hwC, hwR⟩ : ∃ w ∈ C, R < ‖w‖ := by
    by_contra hcon
    push Not at hcon
    exact hCub (isBounded_closedBall.subset fun z hz ↦ mem_closedBall_zero_iff.mpr (hcon z hz))
  have hw_pos : 0 < ‖w‖ := hR_pos.trans hwR
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hjoined : JoinedIn C r w :=
    (hCo.isConnected_iff_isPathConnected.mp hCc).joinedIn r (mem_connectedComponentIn hrK) w hwC
  obtain ⟨γ, hγC⟩ := hjoined
  let ray : Set ℂ := (fun t : ℝ ↦ (t : ℂ) * w) '' Ici (1 : ℝ)
  have hray_eq : ray = {z : ℂ | (z / w).im = 0 ∧ 1 ≤ (z / w).re} := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      simp [mul_div_cancel_right₀ _ hw_ne, mem_Ici.mp ht]
    · rintro ⟨him, hre⟩
      refine ⟨(z / w).re, hre, ?_⟩
      have hzw : ((z / w).re : ℂ) = z / w := Complex.ext rfl (by simp [him])
      dsimp only
      rw [hzw, div_mul_cancel₀ _ hw_ne]
  have hray_closed : IsClosed ray := by
    rw [hray_eq]
    exact (isClosed_eq (Complex.continuous_im.comp (continuous_id.div_const w))
      continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp (continuous_id.div_const w)))
  have hray_conn : IsConnected ray :=
    isConnected_Ici.image _ (by fun_prop)
  have hray_unbdd : ¬ IsBounded ray := by
    intro hb
    obtain ⟨B, hB⟩ := hb.subset_closedBall 0
    let t : ℝ := max 1 ((B + 1) / ‖w‖)
    have ht1 : (1 : ℝ) ≤ t := le_max_left _ _
    have hmem : (t : ℂ) * w ∈ ray := ⟨t, ht1, rfl⟩
    have hle : ‖(t : ℂ) * w‖ ≤ B := mem_closedBall_zero_iff.mp (hB hmem)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle
    have hge : B + 1 ≤ t * ‖w‖ := by
      have := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((B + 1) / ‖w‖)) hw_pos.le
      rwa [div_mul_cancel₀ _ hw_pos.ne'] at this
    linarith
  have hray_compl : ray ⊆ Kᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hmem
    have ht1 : (1 : ℝ) ≤ t := mem_Ici.mp ht
    have hle : ‖(t : ℂ) * w‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hR₀ hmem)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle
    have hge : ‖w‖ ≤ t * ‖w‖ := by nlinarith
    have : R₀ ≤ R := by dsimp [R]; linarith [le_max_left R₀ 0]
    linarith
  have hw_ray : w ∈ ray := ⟨1, le_rfl, by simp⟩
  let E : Set ℂ := range γ ∪ ray
  have hE_closed : IsClosed E := (isCompact_range γ.continuous).isClosed.union hray_closed
  have hE_conn : IsConnected E :=
    IsConnected.union ⟨w, ⟨1, γ.target⟩, hw_ray⟩ (isConnected_range γ.continuous)
      hray_conn
  have hE_unbdd : ¬ IsBounded E := fun hb ↦ hray_unbdd (hb.subset subset_union_right)
  have hE_compl : E ⊆ Kᶜ :=
    union_subset (fun _ ⟨t, ht⟩ ↦ ht ▸ connectedComponentIn_subset Kᶜ r (hγC t))
      hray_compl
  have hrE : r ∈ E := Or.inl ⟨0, γ.source⟩
  let V : Set ℂ := Eᶜ
  have hV_open : IsOpen V := hE_closed.isOpen_compl
  have hKV : K ⊆ V := subset_compl_comm.mp hE_compl
  have hV_fill : TauCeti.filledHull V ⊆ V := by
    rw [TauCeti.filledHull_eq_self (by simpa [V] using hE_conn.isPreconnected)
      (by simpa [V] using hE_unbdd)]
  have hsub_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z - r) V :=
    differentiableOn_id.sub (differentiableOn_const r)
  have hsub_ne : (0 : ℂ) ∉ (fun z : ℂ ↦ z - r) '' V := by
    rintro ⟨z, hzV, hzr⟩
    exact hzV (sub_eq_zero.mp hzr ▸ hrE)
  obtain ⟨L, hLd, hLeq⟩ :=
    TauCeti.Contour.exists_differentiableOn_eqOn_exp_comp_of_filledHull_subset
      hV_open hV_fill hsub_diff hsub_ne
  exact ⟨V, L, hV_open, hKV, hLd, fun z hz ↦ hLeq hz⟩

private lemma exists_differentiableOn_exp_eq_prod_sub {K : Set ℂ} (hK : IsCompact K)
    (hK_fill : TauCeti.filledHull K = K) (S : Multiset ℂ) (hS : ∀ r ∈ S, r ∉ K) :
    ∃ (V : Set ℂ) (L : ℂ → ℂ), IsOpen V ∧ K ⊆ V ∧ DifferentiableOn ℂ L V ∧
      ∀ z ∈ V, Complex.exp (L z) = (S.map fun r ↦ z - r).prod := by
  induction S using Multiset.induction_on with
  | empty =>
    exact ⟨univ, fun _ ↦ 0, isOpen_univ, subset_univ K, differentiableOn_const 0, by simp⟩
  | @cons r S ih =>
    have hr : r ∉ TauCeti.filledHull K := by
      rw [hK_fill]; exact hS r (Multiset.mem_cons_self r S)
    obtain ⟨V₁, L₁, hV₁, hKV₁, hL₁d, hL₁eq⟩ :=
      exists_differentiableOn_exp_eq_sub_of_notMem_filledHull hK hr
    obtain ⟨V₂, L₂, hV₂, hKV₂, hL₂d, hL₂eq⟩ :=
      ih fun a ha ↦ hS a (Multiset.mem_cons_of_mem ha)
    refine ⟨V₁ ∩ V₂, fun z ↦ L₁ z + L₂ z, hV₁.inter hV₂,
      subset_inter hKV₁ hKV₂,
      (hL₁d.mono inter_subset_left).add (hL₂d.mono inter_subset_right), fun z hz ↦ ?_⟩
    rw [Complex.exp_add, hL₁eq z hz.1, hL₂eq z hz.2, Multiset.map_cons, Multiset.prod_cons]

/-- **Mergelyan approximation by exponentials of polynomials**: if $K \subseteq \mathbb{C}$ is
compact with no bounded complementary components (`TauCeti.filledHull K = K`), and $f : \mathbb{C}
\to \mathbb{C}$ is continuous on $K$, complex differentiable on $\mathrm{int}(K)$, and nowhere
vanishing on $K$, then for every $\varepsilon > 0$ there exists a complex polynomial $P \in
\mathbb{C}[X]$ such that $\|f(z) - \exp(P(z))\| < \varepsilon$ for all $z \in K$. -/
theorem mergelyan_exp_polynomial_approx {K : Set ℂ} (hK : IsCompact K)
    (hK_fill : TauCeti.filledHull K = K) {f : ℂ → ℂ} (hfc : ContinuousOn f K)
    (hfd : DifferentiableOn ℂ f (interior K)) (hf₀ : ∀ z ∈ K, f z ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], ∀ z ∈ K, ‖f z - Complex.exp (P.eval z)‖ < ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ h ↦ h.elim⟩
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK.exists_isMinOn hKne hfc.norm
  set m : ℝ := ‖f z₀‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hf₀ z₀ hz₀K)
  set η : ℝ := min (m / 2) (ε / 2)
  have hη_pos : 0 < η := lt_min (half_pos hm_pos) (half_pos hε)
  obtain ⟨Q, hQ⟩ := mergelyan_polynomial_approx hK hK_fill hfc hfd hη_pos
  have hQ_ne_on : ∀ z ∈ K, Q.eval z ≠ 0 := fun z hz h0 ↦ by
    have hfz_ge : m ≤ ‖f z‖ := hz₀_min hz
    have hlt : ‖f z - Q.eval z‖ < m / 2 := (hQ z hz).trans_le (min_le_left _ _)
    rw [h0, sub_zero] at hlt
    linarith
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hQ_ne_on z₀ hz₀K (by simp [h0])
  have hQ_lc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  have hroots : ∀ r ∈ Q.roots, r ∉ K := fun r hr hrK ↦
    hQ_ne_on r hrK ((Polynomial.mem_roots hQ_ne).mp hr)
  obtain ⟨V, L₀, hV, hKV, hL₀d, hL₀eq⟩ :=
    exists_differentiableOn_exp_eq_prod_sub hK hK_fill Q.roots hroots
  let L : ℂ → ℂ := fun z ↦ Complex.log Q.leadingCoeff + L₀ z
  have hLd : DifferentiableOn ℂ L V := (differentiableOn_const _).add hL₀d
  have hLeq : ∀ z ∈ V, Complex.exp (L z) = Q.eval z := fun z hz ↦ by
    have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := Q))
    have hev := congrArg (Polynomial.eval z) hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X] at hev
    rw [Complex.exp_add, Complex.exp_log hQ_lc, hL₀eq z hz, hev]
  obtain ⟨R, hR⟩ :=
    (hK.image_of_continuousOn (hLd.continuousOn.mono hKV)).isBounded.subset_closedBall 0
  have hexp_uc : UniformContinuousOn Complex.exp (closedBall (0 : ℂ) (R + 1)) :=
    (isCompact_closedBall (0 : ℂ) (R + 1)).uniformContinuousOn_of_continuous
      Complex.continuous_exp.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hexp_uc (ε / 2) (half_pos hε)
  obtain ⟨P, hP⟩ := runge_polynomial_approx hK hK_fill hV hKV hLd (lt_min hδ_pos one_pos)
  refine ⟨P, fun z hz ↦ ?_⟩
  have hLz_R : ‖L z‖ ≤ R := mem_closedBall_zero_iff.mp (hR (mem_image_of_mem L hz))
  have hLz_mem : L z ∈ closedBall (0 : ℂ) (R + 1) := mem_closedBall_zero_iff.mpr (by linarith)
  have hPz_mem : P.eval z ∈ closedBall (0 : ℂ) (R + 1) := by
    rw [mem_closedBall_zero_iff]
    have htri := norm_sub_le (L z) (L z - P.eval z)
    rw [sub_sub_cancel] at htri
    linarith [(hP z hz).trans_le (min_le_right _ _)]
  have hexp_lt : ‖Q.eval z - Complex.exp (P.eval z)‖ < ε / 2 := by
    rw [← hLeq z (hKV hz)]
    have hdist := hδ (L z) hLz_mem (P.eval z) hPz_mem
      (by rw [dist_eq_norm]; exact (hP z hz).trans_le (min_le_left _ _))
    rwa [dist_eq_norm] at hdist
  have hfQ_lt : ‖f z - Q.eval z‖ < ε / 2 := (hQ z hz).trans_le (min_le_right _ _)
  calc ‖f z - Complex.exp (P.eval z)‖
      = ‖(f z - Q.eval z) + (Q.eval z - Complex.exp (P.eval z))‖ := by ring_nf
    _ ≤ ‖f z - Q.eval z‖ + ‖Q.eval z - Complex.exp (P.eval z)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfQ_lt hexp_lt
    _ = ε := add_halves ε

/-- **Mergelyan approximation by exponentials of polynomials (connected-complement form)**: if
$K \subseteq \mathbb{C}$ is compact with connected complement $K^c$, and $f : \mathbb{C} \to
\mathbb{C}$ is continuous on $K$, complex differentiable on $\mathrm{int}(K)$, and nowhere
vanishing on $K$, then $f$ can be approximated uniformly on $K$ by exponentials of complex
polynomials. -/
theorem mergelyan_exp_polynomial_approx_of_isConnected_compl {K : Set ℂ} (hK : IsCompact K)
    (hKc : IsConnected Kᶜ) {f : ℂ → ℂ} (hfc : ContinuousOn f K)
    (hfd : DifferentiableOn ℂ f (interior K)) (hf₀ : ∀ z ∈ K, f z ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], ∀ z ∈ K, ‖f z - Complex.exp (P.eval z)‖ < ε :=
  mergelyan_exp_polynomial_approx hK (filledHull_eq_self_of_isCompact_isConnected_compl hK hKc)
    hfc hfd hf₀ hε

/-! ### 3. Sharpness and Non-Vacuity Witnesses -/

/-- **Necessity of interior holomorphy**: on the closed unit disc $\overline{B}(0, 1)$, complex
conjugation $z \mapsto \bar{z}$ is continuous (and $\overline{B}(0, 1)$ has no holes), yet cannot
be uniformly approximated within error $1$ by any complex polynomial. -/
theorem not_exists_polynomial_norm_conj_lt_one_closedBall :
    ¬ ∃ P : ℂ[X],
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖starRingEnd ℂ z - P.eval z‖ < 1 := by
  rintro ⟨P, hP⟩
  refine not_exists_polynomial_norm_inv_lt_one_sphere ⟨P, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hconj : starRingEnd ℂ z = z⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]
    simp
  rw [← hconj]
  exact hP z (sphere_subset_closedBall hz)

/-- **Necessity of interior holomorphy (existential witness form)**: on the closed unit disc
$\overline{B}(0, 1)$, complex conjugation $z \mapsto \bar{z}$ cannot be uniformly approximated by
complex polynomials. -/
theorem not_forall_exists_polynomial_norm_conj_sub_lt :
    ∃ ε > 0, ∀ P : ℂ[X],
      ∃ z ∈ closedBall (0 : ℂ) 1, ε ≤ ‖starRingEnd ℂ z - P.eval z‖ :=
  ⟨1, one_pos, fun P ↦ by
    by_contra hcon
    push Not at hcon
    exact not_exists_polynomial_norm_conj_lt_one_closedBall ⟨P, hcon⟩⟩

/-- **Necessity of no-holes topology**: on the unit circle $\partial B(0, 1)$, $z \mapsto z^{-1}$
is continuous (and vacuously holomorphic on the empty interior), yet cannot be uniformly
approximated by complex polynomials. -/
theorem not_forall_exists_polynomial_norm_inv_sub_lt_sphere :
    ∃ ε > 0, ∀ P : ℂ[X], ∃ z ∈ sphere (0 : ℂ) 1, ε ≤ ‖z⁻¹ - P.eval z‖ :=
  ⟨1, one_pos, fun P ↦ by
    by_contra hcon
    push Not at hcon
    exact not_exists_polynomial_norm_inv_lt_one_sphere ⟨P, hcon⟩⟩

private lemma isConnected_compl_closedBall_complex (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (closedBall c r)ᶜ := by
  let φ : ℝ × ℝ → ℂ := fun p ↦ c + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
  have hEq : φ '' (Ioi r ×ˢ (univ : Set ℝ)) = (closedBall c r)ᶜ := by
    ext z
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩
      simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, φ, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.trans_lt hρ),
        Complex.norm_exp_ofReal_mul_I, mul_one, not_le]
      exact hρ
    · intro hz
      have hgt : r < ‖z - c‖ := by
        simpa only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] using hz
      refine ⟨(‖z - c‖, Complex.arg (z - c)), ⟨hgt, trivial⟩, ?_⟩
      dsimp [φ]
      rw [Complex.norm_mul_exp_arg_mul_I]
      ring
  rw [← hEq]
  exact (isConnected_Ioi.prod isConnected_univ).image φ (by fun_prop)

/-- **Non-entire boundary-continuous witness**: on the shifted closed disc $\overline{B}(1, 1)$,
the principal power function $z \mapsto z^{3/2}$ is uniformly approximable by complex polynomials
via Mergelyan's theorem, yet admits no holomorphic extension to any open neighborhood of
$\overline{B}(1, 1)$. -/
theorem mergelyan_cpow_three_halves_witness :
    (∀ ε > 0, ∃ P : ℂ[X],
      ∀ z ∈ closedBall (1 : ℂ) 1, ‖z ^ ((3 : ℂ) / 2) - P.eval z‖ < ε) ∧
      ¬ ∃ (U : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ closedBall (1 : ℂ) 1 ⊆ U ∧
        DifferentiableOn ℂ g U ∧
          EqOn g (fun z : ℂ ↦ z ^ ((3 : ℂ) / 2)) (closedBall (1 : ℂ) 1) := by
  have hre_pos : ∀ z ∈ closedBall (1 : ℂ) 1, z ≠ 0 → 0 < z.re := fun z hz hzne ↦ by
    have hsq : ‖z - 1‖ ^ 2 ≤ 1 := by
      have h1 : ‖z - 1‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hz
      nlinarith [norm_nonneg (z - 1)]
    have hnorm_pos : 0 < z.re ^ 2 + z.im ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hzne)
    have hsub : ‖z - 1‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    nlinarith
  have hfc : ContinuousOn (fun z : ℂ ↦ z ^ ((3 : ℂ) / 2)) (closedBall (1 : ℂ) 1) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      have h0 : (0 : ℂ) ^ ((3 : ℂ) / 2) = 0 := Complex.zero_cpow (by norm_num)
      rw [ContinuousWithinAt, h0]
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hlim :
          Tendsto (fun w : ℂ ↦ ‖w‖ ^ ((3 : ℝ) / 2)) (𝓝 (0 : ℂ)) (𝓝 0) := by
        have hcont : Continuous (fun w : ℂ ↦ ‖w‖ ^ ((3 : ℝ) / 2)) :=
          continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num)
        simpa [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)] using
          (hcont.continuousAt (x := (0 : ℂ))).tendsto
      filter_upwards [nhdsWithin_le_nhds (Metric.tendsto_nhds.mp hlim ε hε)] with w hw
      rw [dist_zero_right] at hw ⊢
      have hnorm_w : ‖w ^ ((3 : ℂ) / 2)‖ = ‖w‖ ^ ((3 : ℝ) / 2) := by
        rw [show ((3 : ℂ) / 2) = (((3 / 2 : ℝ) : ℂ)) by norm_num, Complex.norm_cpow_real]
      rw [hnorm_w]
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) _)] using hw
    · exact (differentiableAt_id.cpow_const
        (Or.inl (hre_pos z hz hz0))).continuousAt.continuousWithinAt
  have hfd :
      DifferentiableOn ℂ (fun z : ℂ ↦ z ^ ((3 : ℂ) / 2))
        (interior (closedBall (1 : ℂ) 1)) := by
    intro z hz
    have hz_ball : z ∈ ball (1 : ℂ) 1 := by
      rwa [interior_closedBall (1 : ℂ) one_ne_zero] at hz
    have hzne : z ≠ 0 := by
      intro h0
      have hlt : ‖z - 1‖ < 1 := mem_ball_iff_norm.mp hz_ball
      simp [h0] at hlt
    exact (differentiableAt_id.cpow_const
      (Or.inl (hre_pos z (ball_subset_closedBall hz_ball) hzne))).differentiableWithinAt
  refine ⟨fun ε hε ↦ mergelyan_polynomial_approx_of_isConnected_compl
    (isCompact_closedBall 1 1) (isConnected_compl_closedBall_complex 1 zero_le_one) hfc hfd hε,
    ?_⟩
  rintro ⟨U, g, hU, hKU, hgd, hgeq⟩
  have h0K : (0 : ℂ) ∈ closedBall (1 : ℂ) 1 := by simp [mem_closedBall]
  have hgan : AnalyticAt ℂ g 0 := hgd.analyticAt (hU.mem_nhds (hKU h0K))
  have hG_an : AnalyticAt ℂ (fun z : ℂ ↦ g z ^ 2 - z ^ 3) 0 :=
    (hgan.pow 2).sub (analyticAt_id.pow 3)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z ^ 2 - z ^ 3 = 0 := by
    let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    have htend : Tendsto (fun n : ℕ ↦ (seq n : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall fun n ↦ ?_)
      · have hr : Tendsto seq atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hc : Tendsto (fun n : ℕ ↦ (seq n : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).comp hr
        simpa using hc
      · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero, seq]
        positivity
    refine htend.frequently (.of_forall fun n ↦ ?_)
    have ht_pos : 0 < seq n := by dsimp [seq]; positivity
    have ht_le : seq n ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have ht_mem : (seq n : ℂ) ∈ closedBall (1 : ℂ) 1 := by
      rw [mem_closedBall, dist_eq_norm,
        show (seq n : ℂ) - 1 = ((seq n - 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    rw [hgeq ht_mem, ← Complex.cpow_nat_mul,
      show ((2 : ℕ) : ℂ) * ((3 : ℂ) / 2) = (3 : ℂ) by ring,
      show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, sub_self]
  have hev_zero : ∀ᶠ z in 𝓝 (0 : ℂ), g z ^ 2 - z ^ 3 = 0 :=
    (hG_an.eventually_eq_zero_or_eventually_ne_zero).resolve_right
      (Filter.not_eventually.mpr (hfreq.mono fun _ hz ↦ not_not.mpr hz))
  have hev_eq : (g ^ 2 : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] ((id : ℂ → ℂ) ^ 3) :=
    hev_zero.mono fun z hz ↦ sub_eq_zero.mp hz
  have hord := analyticOrderAt_congr hev_eq
  rw [analyticOrderAt_pow hgan 2, analyticOrderAt_pow analyticAt_id 3,
    show analyticOrderAt (id : ℂ → ℂ) (0 : ℂ) = 1 from by simp] at hord
  cases h : analyticOrderAt g (0 : ℂ) with
  | top => simp [h] at hord
  | coe k =>
    rw [h] at hord
    simp only [nsmul_eq_mul, mul_one] at hord
    norm_cast at hord
    omega

end Complex
