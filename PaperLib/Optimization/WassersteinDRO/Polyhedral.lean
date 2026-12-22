/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Analysis.Convex.NormPowerConjugate
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.WassersteinDRO.DualNorm
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Polyhedral Support Reformulation and LP Duality for 1-Wasserstein DRO

Reusable polyhedral Fenchel–Rockafellar dual reformulation for 1-Wasserstein
distributionally robust optimization over arbitrary finite-dimensional real normed spaces
`(E, ‖·‖)` identified with `d → ℝ` via `e : E ≃ₗ[ℝ] (d → ℝ)` (and specialized to
`PiLp p (fun _ : d ↦ ℝ)` with dual norm `‖WithLp.toLp q ·‖`), over nonempty half-space
matrix polyhedra `Matrix.matrixPolyhedron C dVec`:

1. **Single-piece polyhedral Fenchel–Rockafellar reformulation**: combining
   `TauCeti.fenchel_rockafellar_duality_id`, `TauCeti.fenchelConjugate_mul_norm_sub`, and affine
   Farkas duality (`Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff`) reduces
   `sup_{ξ ∈ Ξ} (a ⬝ᵥ ξ + b - lam * ‖e.symm (ξ - ξ₀)‖) ≤ s` to dual multipliers `γ ≥ 0`,
   `a ⬝ᵥ ξ₀ + b + γ ⬝ᵥ (dVec - C *ᵥ ξ₀) ≤ s`, and `‖coordDotFunctional e (Cᵀ *ᵥ γ - a)‖ ≤ lam`,
   specializing on `PiLp p` to `‖WithLp.toLp q (Cᵀ *ᵥ γ - a)‖ ≤ lam`.
2. **Finite-max convex and linear programming reformulations (Mohajerin Esfahani–Kuhn Corollary
   5.1(i))**: exact equivalence between worst-case expectation bounds over `1`-Wasserstein
   ambiguity balls on polyhedral supports for pointwise finite maxima of affine functions and
   finite-dimensional convex programs (`of_linearEquiv` for arbitrary finite-dimensional norms,
   `PiLp p` conjugate norms, and `p = 1`, `q = ∞` linear programs), together with expected utility /
   profit infima.
3. **Non-vacuity and sharpness witnesses**: an active `PiLp 1 (Fin 2 → ℝ)` LP witness, a sup-norm
   `(Fin 2 → ℝ)` witness exercising `of_linearEquiv` outside `PiLp 1`, and an empty-polyhedron
   separation counterexample showing `Ξ.Nonempty` is essential.

## Main declarations

- `Optimization.bddAbove_and_sSup_dotProduct_add_sub_norm_matrixPolyhedron_le_iff_of_linearEquiv`,
  `Optimization.bddAbove_and_sSup_dotProduct_add_sub_norm_matrixPolyhedron_le_iff`,
  `Optimization.bddAbove_and_sSup_finsetSup_sub_norm_matrixPolyhedron_le_iff_of_linearEquiv`,
  `Optimization.bddAbove_and_sSup_finsetSup_sub_norm_matrixPolyhedron_le_iff`.
- `Optimization.lipschitzWith_finsetSup_dotProduct_of_linearEquiv`,
  `Optimization.lipschitzWith_finsetSup_dotProduct`,
  `Optimization.wassersteinDualObj_finsetSup_matrixPolyhedron_le_iff_of_linearEquiv`,
  `Optimization.wassersteinDualObj_finsetSup_matrixPolyhedron_le_iff`,
  `Optimization.sSup_integral_finsetSup_wassersteinAmbiguityBall_le_iff_of_linearEquiv`,
  `Optimization.sSup_integral_finsetSup_wassersteinAmbiguityBall_le_iff`,
  `Optimization.sSup_integral_finsetSup_wassersteinAmbiguityBall_l1_le_iff`,
  `Optimization.le_sInf_integral_neg_finsetSup_wassersteinAmbiguityBall_iff_of_linearEquiv`,
  `Optimization.le_sInf_integral_neg_finsetSup_wassersteinAmbiguityBall_iff`,
  `Optimization.le_sInf_integral_neg_finsetSup_wassersteinAmbiguityBall_l1_iff`.
- `Optimization.polyhedral_wdro_l1_fin2_witness`,
  `Optimization.polyhedral_wdro_sup_fin2_witness`,
  `Optimization.empty_matrixPolyhedron_singlePiece_not_iff_witness`.

## References

* Liviu Aolaritei, Boubacar Bangoura, Saverio Bolognani, Nicolas Lanzetti, Florian Dörfler,
  *Hedging against Black Swans in Day-Ahead Energy Markets*, arXiv:2510.14328 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix

namespace Optimization

/-! ### 1. Single-piece polyhedral Fenchel–Rockafellar reformulation -/

section SinglePiece

private lemma convexOn_sub_affine_norm_of_linearEquiv {d E : Type*} [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (d → ℝ))
    (ξ₀ : E) (a : d → ℝ) (b lam : ℝ) (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ
      (fun v : E ↦ lam * ‖v - ξ₀‖ - (a ⬝ᵥ e v + b)) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have hshift : s • x + t • y - ξ₀ = s • (x - ξ₀) + t • (y - ξ₀) := by
    have hξ : ξ₀ = (s + t) • ξ₀ := by rw [hst, one_smul]
    calc
      s • x + t • y - ξ₀ = s • x + t • y - (s • ξ₀ + t • ξ₀) := by
        nth_rw 1 [hξ, add_smul]
      _ = s • (x - ξ₀) + t • (y - ξ₀) := by
        simp only [smul_sub]
        abel
  have hnorm : ‖s • x + t • y - ξ₀‖ ≤ s * ‖x - ξ₀‖ + t * ‖y - ξ₀‖ := by
    rw [hshift]
    calc
      ‖s • (x - ξ₀) + t • (y - ξ₀)‖
          ≤ ‖s • (x - ξ₀)‖ + ‖t • (y - ξ₀)‖ := norm_add_le _ _
      _ = s * ‖x - ξ₀‖ + t * ‖y - ξ₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  have hdot : a ⬝ᵥ e (s • x + t • y) + b =
      s * (a ⬝ᵥ e x + b) + t * (a ⬝ᵥ e y + b) := by
    calc
      a ⬝ᵥ e (s • x + t • y) + b
          = s * (a ⬝ᵥ e x) + t * (a ⬝ᵥ e y) + 1 * b := by
            simp only [map_add, map_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, one_mul]
      _ = s * (a ⬝ᵥ e x) + t * (a ⬝ᵥ e y) + (s + t) * b := by rw [hst]
      _ = s * (a ⬝ᵥ e x + b) + t * (a ⬝ᵥ e y + b) := by ring
  rw [hdot]
  nlinarith [mul_le_mul_of_nonneg_left hnorm hlam]

private lemma singlePiece_dual_weak_of_linearEquiv {m d E : Type*} [Fintype m] [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (d → ℝ))
    {C : Matrix m d ℝ} {dVec : m → ℝ} {ξ₀ a : d → ℝ} {b lam s : ℝ} {γ : m → ℝ}
    (hγ0 : 0 ≤ γ) (hγ_val : a ⬝ᵥ ξ₀ + b + γ ⬝ᵥ (dVec - C *ᵥ ξ₀) ≤ s)
    (hγ_norm : ‖coordDotFunctional e (Cᵀ *ᵥ γ - a)‖ ≤ lam)
    {ξ : d → ℝ} (hξ : ξ ∈ Matrix.matrixPolyhedron C dVec) :
    a ⬝ᵥ ξ + b - lam * ‖e.symm (ξ - ξ₀)‖ ≤ s := by
  have hsplit : a ⬝ᵥ ξ = a ⬝ᵥ ξ₀ - (Cᵀ *ᵥ γ - a) ⬝ᵥ (ξ - ξ₀) + (Cᵀ *ᵥ γ) ⬝ᵥ (ξ - ξ₀) := by
    simp only [sub_dotProduct, dotProduct_sub]
    ring
  have hdual : -((Cᵀ *ᵥ γ - a) ⬝ᵥ (ξ - ξ₀)) ≤ lam * ‖e.symm (ξ - ξ₀)‖ := by
    have hev : (Cᵀ *ᵥ γ - a) ⬝ᵥ (ξ - ξ₀) =
        coordDotFunctional e (Cᵀ *ᵥ γ - a) (e.symm (ξ - ξ₀)) := by
      simp [coordDotFunctional_apply]
    calc
      -((Cᵀ *ᵥ γ - a) ⬝ᵥ (ξ - ξ₀))
          ≤ |(Cᵀ *ᵥ γ - a) ⬝ᵥ (ξ - ξ₀)| := neg_le_abs _
      _ = ‖coordDotFunctional e (Cᵀ *ᵥ γ - a) (e.symm (ξ - ξ₀))‖ := by
            rw [hev, Real.norm_eq_abs]
      _ ≤ ‖coordDotFunctional e (Cᵀ *ᵥ γ - a)‖ * ‖e.symm (ξ - ξ₀)‖ :=
            (coordDotFunctional e (Cᵀ *ᵥ γ - a)).le_opNorm _
      _ ≤ lam * ‖e.symm (ξ - ξ₀)‖ :=
            mul_le_mul_of_nonneg_right hγ_norm (norm_nonneg _)
  have hpair : (Cᵀ *ᵥ γ) ⬝ᵥ (ξ - ξ₀) = γ ⬝ᵥ (C *ᵥ ξ - C *ᵥ ξ₀) := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_sub]
  have hpoly : γ ⬝ᵥ (C *ᵥ ξ - C *ᵥ ξ₀) ≤ γ ⬝ᵥ (dVec - C *ᵥ ξ₀) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hξ i) _) (hγ0 i)
  linarith

private lemma norm_sub_le_of_fenchelConjugate_sub_affine_ne_top_of_linearEquiv {d E : Type*}
    [Fintype d] [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (d → ℝ))
    {ξ₀ a y : d → ℝ} {b lam : ℝ} (hlam : 0 ≤ lam)
    (hg_top : TauCeti.fenchelConjugate (topDualPairing ℝ E).flip
      (fun v : E ↦ ((lam * ‖v - e.symm ξ₀‖ - (a ⬝ᵥ e v + b) : ℝ) : EReal))
      (-coordDotFunctional e y) ≠ ⊤) :
    ‖coordDotFunctional e (y - a)‖ ≤ lam := by
  let v₀ : E := e.symm ξ₀
  let g : E → EReal := fun v ↦ ((lam * ‖v - v₀‖ - (a ⬝ᵥ e v + b) : ℝ) : EReal)
  have hv₀_ne_top : g v₀ ≠ ⊤ := EReal.coe_ne_top _
  have hg_bot' := TauCeti.fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hv₀_ne_top
    (-coordDotFunctional e y)
  let K : ℝ :=
    (TauCeti.fenchelConjugate (topDualPairing ℝ E).flip g (-coordDotFunctional e y)).toReal
  have hK_eq : TauCeti.fenchelConjugate (topDualPairing ℝ E).flip g (-coordDotFunctional e y) =
      (K : EReal) := (EReal.coe_toReal hg_top hg_bot').symm
  have hconj_bound : TauCeti.fenchelConjugate (topDualPairing ℝ E).flip
      (fun v : E ↦ ((lam * ‖v - v₀‖ : ℝ) : EReal)) (coordDotFunctional e (a - y)) ≤
      ((K - b : ℝ) : EReal) := by
    refine TauCeti.fenchelConjugate_le _ fun v ↦ ?_
    have hpair1 : (topDualPairing ℝ E).flip v (coordDotFunctional e (a - y)) =
        (a - y) ⬝ᵥ e v := rfl
    rw [hpair1, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hterm := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ E).flip g v
      (-coordDotFunctional e y)
    have hpair2 : (topDualPairing ℝ E).flip v (-coordDotFunctional e y) = -(y ⬝ᵥ e v) := rfl
    rw [hK_eq, hpair2] at hterm
    simp only [g, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hterm
    rw [sub_dotProduct]
    linarith
  rw [TauCeti.fenchelConjugate_mul_norm_sub hlam v₀ (coordDotFunctional e (a - y))] at hconj_bound
  have hind_ne_top : TauCeti.erealIndicator {φ : StrongDual ℝ E | ‖φ‖ ≤ lam}
      (coordDotFunctional e (a - y)) ≠ ⊤ := by
    intro htop
    rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hconj_bound
    exact not_le_of_gt (EReal.coe_lt_top (K - b)) hconj_bound
  have hmem : ‖coordDotFunctional e (a - y)‖ ≤ lam := by
    by_contra hnot
    exact hind_ne_top (TauCeti.erealIndicator_of_notMem hnot)
  have hneg : coordDotFunctional e (y - a) = -coordDotFunctional e (a - y) := by
    rw [← coordDotFunctional_neg_eq, neg_sub]
  rw [hneg, norm_neg]
  exact hmem

private lemma singlePiece_primal_imp_dual_of_linearEquiv {m d E : Type*} [Fintype m] [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (d → ℝ))
    {C : Matrix m d ℝ} {dVec : m → ℝ} (hΞ : (Matrix.matrixPolyhedron C dVec).Nonempty)
    (ξ₀ a : d → ℝ) (b : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ)
    (hbdd : BddAbove ((fun ξ : d → ℝ ↦ a ⬝ᵥ ξ + b - lam * ‖e.symm (ξ - ξ₀)‖) ''
      Matrix.matrixPolyhedron C dVec))
    (hsup : sSup ((fun ξ : d → ℝ ↦ a ⬝ᵥ ξ + b - lam * ‖e.symm (ξ - ξ₀)‖) ''
      Matrix.matrixPolyhedron C dVec) ≤ s) :
    ∃ γ : m → ℝ,
      0 ≤ γ ∧ a ⬝ᵥ ξ₀ + b + γ ⬝ᵥ (dVec - C *ᵥ ξ₀) ≤ s ∧
        ‖coordDotFunctional e (Cᵀ *ᵥ γ - a)‖ ≤ lam := by
  let S : Set E := e ⁻¹' Matrix.matrixPolyhedron C dVec
  let v₀ : E := e.symm ξ₀
  let f : E → EReal := TauCeti.erealIndicator S
  let h : E → ℝ := fun v ↦ lam * ‖v - v₀‖ - (a ⬝ᵥ e v + b)
  let g : E → EReal := fun v ↦ (h v : EReal)
  have hS_conv : Convex ℝ S :=
    (Matrix.convex_matrixPolyhedron C dVec).linear_preimage e.toLinearMap
  have hf_conv : Convex ℝ {z : E × ℝ | f z.1 ≤ z.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.mpr hS_conv
  have hg_conv : Convex ℝ {z : E × ℝ | g z.1 ≤ z.2} := by
    simpa only [g, EReal.coe_le_coe_iff, Set.mem_univ, true_and] using
      (convexOn_sub_affine_norm_of_linearEquiv e v₀ a b lam hlam).convex_epigraph
  have hf_bot : ∀ v, f v ≠ ⊥ := TauCeti.erealIndicator_ne_bot S
  have hg_bot : ∀ v, g v ≠ ⊥ := fun v ↦ EReal.coe_ne_bot (h v)
  have ⟨ξ₁, hξ₁⟩ := hΞ
  let v₁ : E := e.symm ξ₁
  have hv₁_mem : v₁ ∈ S := by simpa [S, v₁] using hξ₁
  have hh_cont : Continuous h :=
    (continuous_const.mul (continuous_id.sub continuous_const).norm).sub
      ((coordDotFunctional e a).continuous.add continuous_const)
  have hqual : ∃ w : E, f w ≠ ⊤ ∧ g w ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ z in 𝓝 w, g z ≤ M := by
    refine ⟨v₁, by simp [f, hv₁_mem], EReal.coe_ne_top (h v₁), h v₁ + 1, ?_⟩
    exact (hh_cont.continuousAt.tendsto.eventually (gt_mem_nhds (lt_add_one (h v₁)))).mono
      fun z hz ↦ EReal.coe_le_coe_iff.mpr hz.le
  have hprimal_ge : ((-s : ℝ) : EReal) ≤ ⨅ v : E, (f v + g v) := by
    refine le_iInf fun v ↦ ?_
    by_cases hv : v ∈ S
    · have hmem_img : a ⬝ᵥ e v + b - lam * ‖e.symm (e v - ξ₀)‖ ∈
          (fun ξ : d → ℝ ↦ a ⬝ᵥ ξ + b - lam * ‖e.symm (ξ - ξ₀)‖) ''
            Matrix.matrixPolyhedron C dVec := ⟨e v, hv, rfl⟩
      have hle_s := (le_csSup hbdd hmem_img).trans hsup
      have hv_eq : f v + g v = (h v : EReal) := by simp [f, g, hv]
      rw [hv_eq, EReal.coe_le_coe_iff]
      have hsub_eq : e.symm (e v - ξ₀) = v - v₀ := by
        simp [v₀, map_sub]
      rw [hsub_eq] at hle_s
      dsimp [h]
      linarith
    · dsimp only [f]
      rw [TauCeti.erealIndicator_of_notMem hv, EReal.top_add_of_ne_bot (hg_bot v)]
      exact le_top
  have hμ_bot : (⨅ v : E, (f v + g v)) ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hprimal_ge
  obtain ⟨_, ⟨ψ, hf_top, hg_top, hgap⟩, _⟩ :=
    TauCeti.fenchel_rockafellar_duality_id hf_conv hg_conv hf_bot hg_bot hqual hμ_bot
  obtain ⟨y, rfl⟩ := eq_coordDotFunctional e ψ
  have hg_conj_norm : ‖coordDotFunctional e (y - a)‖ ≤ lam :=
    norm_sub_le_of_fenchelConjugate_sub_affine_ne_top_of_linearEquiv e hlam hg_top
  have hg_conj_ge : ((b + (a - y) ⬝ᵥ ξ₀ : ℝ) : EReal) ≤
      TauCeti.fenchelConjugate (topDualPairing ℝ E).flip g (-coordDotFunctional e y) := by
    have hv0 := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ E).flip g v₀
      (-coordDotFunctional e y)
    have heq_left : ((topDualPairing ℝ E).flip v₀ (-coordDotFunctional e y) : EReal) - g v₀ =
        ((b + (a - y) ⬝ᵥ ξ₀ : ℝ) : EReal) := by
      have hpair0 : (topDualPairing ℝ E).flip v₀ (-coordDotFunctional e y) = -(y ⬝ᵥ ξ₀) := by
        change (-coordDotFunctional e y) v₀ = -(y ⬝ᵥ ξ₀)
        simp [v₀]
      simp only [g, h, hpair0, ← EReal.coe_sub]
      congr 1
      simp only [v₀, LinearEquiv.apply_symm_apply, sub_self, norm_zero, mul_zero, sub_dotProduct]
      ring
    rwa [heq_left] at hv0
  have hconj_eq : TauCeti.fenchelConjugate (topDualPairing ℝ E).flip g (-coordDotFunctional e y) =
      ((b + (a - y) ⬝ᵥ ξ₀ : ℝ) : EReal) := by
    refine le_antisymm ?_ hg_conj_ge
    refine TauCeti.fenchelConjugate_le _ fun v ↦ ?_
    have hpair_v : (topDualPairing ℝ E).flip v (-coordDotFunctional e y) = -(y ⬝ᵥ e v) := by
      change (-coordDotFunctional e y) v = -(y ⬝ᵥ e v)
      simp
    rw [hpair_v]
    simp only [g, h, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hnorm_le : ‖coordDotFunctional e (a - y)‖ ≤ lam := by
      rw [← neg_sub y a, coordDotFunctional_neg_eq, norm_neg]
      exact hg_conj_norm
    have hhold : (a - y) ⬝ᵥ (e v - ξ₀) ≤ lam * ‖v - v₀‖ := by
      have hev : (a - y) ⬝ᵥ (e v - ξ₀) = coordDotFunctional e (a - y) (v - v₀) := by
        simp [v₀, map_sub]
      calc
        (a - y) ⬝ᵥ (e v - ξ₀)
            ≤ ‖coordDotFunctional e (a - y) (v - v₀)‖ := by rw [hev]; exact Real.le_norm_self _
        _ ≤ ‖coordDotFunctional e (a - y)‖ * ‖v - v₀‖ :=
              (coordDotFunctional e (a - y)).le_opNorm _
        _ ≤ lam * ‖v - v₀‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub] at hhold
    rw [sub_dotProduct]
    linarith
  have hpoly_all : ∀ ξ ∈ Matrix.matrixPolyhedron C dVec, y ⬝ᵥ ξ ≤ s - b - (a - y) ⬝ᵥ ξ₀ := by
    intro ξ hξ
    have hf_term : ((y ⬝ᵥ ξ : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (topDualPairing ℝ E).flip f (coordDotFunctional e y) := by
      have hf_zero : f (e.symm ξ) = 0 := TauCeti.erealIndicator_of_mem (by simpa [S] using hξ)
      have hsub := TauCeti.sub_le_fenchelConjugate (topDualPairing ℝ E).flip f
        (e.symm ξ) (coordDotFunctional e y)
      have hpair_ξ : (topDualPairing ℝ E).flip (e.symm ξ) (coordDotFunctional e y) = y ⬝ᵥ ξ := by
        change coordDotFunctional e y (e.symm ξ) = y ⬝ᵥ ξ
        simp
      rwa [hf_zero, hpair_ξ, sub_zero] at hsub
    have hle_gap : TauCeti.fenchelConjugate (topDualPairing ℝ E).flip f (coordDotFunctional e y) ≤
        ((s - (b + (a - y) ⬝ᵥ ξ₀) : ℝ) : EReal) := by
      have h1 : ((-s : ℝ) : EReal) ≤
          -TauCeti.fenchelConjugate (topDualPairing ℝ E).flip f (coordDotFunctional e y) -
            ((b + (a - y) ⬝ᵥ ξ₀ : ℝ) : EReal) := by
        rw [← hconj_eq, ← hgap]; exact hprimal_ge
      have hv₁_ne_top : f v₁ ≠ ⊤ := by simp [f, hv₁_mem]
      have hf_bot' := TauCeti.fenchelConjugate_ne_bot (topDualPairing ℝ E).flip hv₁_ne_top
        (coordDotFunctional e y)
      lift TauCeti.fenchelConjugate (topDualPairing ℝ E).flip f (coordDotFunctional e y) to ℝ
        using ⟨hf_top, hf_bot'⟩ with K
      norm_cast at h1 ⊢; linarith
    exact EReal.coe_le_coe_iff.mp (hf_term.trans hle_gap) |>.trans_eq (by ring)
  obtain ⟨γ, hγ0, hγ_eq, hγ_dot⟩ :=
    (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hΞ y (s - b - (a - y) ⬝ᵥ ξ₀)).mp hpoly_all
  refine ⟨γ, hγ0, ?_, ?_⟩
  · have hpair : (Cᵀ *ᵥ γ) ⬝ᵥ ξ₀ = γ ⬝ᵥ (C *ᵥ ξ₀) := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
    rw [sub_dotProduct] at hγ_dot
    rw [dotProduct_sub, ← hpair, hγ_eq]
    linarith
  · rwa [hγ_eq]

/-- **Single-piece polyhedral Fenchel–Rockafellar reformulation (arbitrary finite-dimensional
norm)**: for any nonempty matrix polyhedron `Ξ = Matrix.matrixPolyhedron C dVec`, finite-dimensional
normed space `(E, ‖·‖)` identified via `e : E ≃ₗ[ℝ] (d → ℝ)`, and `0 ≤ lam`, the inner worst-case
supremum is bounded above by `s` if and only if there exists `γ ≥ 0` satisfying the linear
inequality and dual-norm constraint `‖coordDotFunctional e (Cᵀ *ᵥ γ - a)‖ ≤ lam`. -/
theorem bddAbove_and_sSup_dotProduct_add_sub_norm_matrixPolyhedron_le_iff_of_linearEquiv
    {m d E : Type*} [Fintype m] [Fintype d] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (d → ℝ)) {C : Matrix m d ℝ} {dVec : m → ℝ}
    (hΞ : (Matrix.matrixPolyhedron C dVec).Nonempty)
    (ξ₀ a : d → ℝ) (b : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) :
    BddAbove ((fun ξ : d → ℝ ↦ a ⬝ᵥ ξ + b - lam * ‖e.symm (ξ - ξ₀)‖) ''
        Matrix.matrixPolyhedron C dVec) ∧
      sSup ((fun ξ : d → ℝ ↦ a ⬝ᵥ ξ + b - lam * ‖e.symm (ξ - ξ₀)‖) ''
          Matrix.matrixPolyhedron C dVec) ≤ s ↔
      ∃ γ : m → ℝ,
        0 ≤ γ ∧
        a ⬝ᵥ ξ₀ + b + γ ⬝ᵥ (dVec - C *ᵥ ξ₀) ≤ s ∧
        ‖coordDotFunctional e (Cᵀ *ᵥ γ - a)‖ ≤ lam := by
  constructor
  · rintro ⟨hbdd, hsup⟩
    exact singlePiece_primal_imp_dual_of_linearEquiv e hΞ ξ₀ a b hlam s hbdd hsup
  · rintro ⟨γ, hγ0, hγ_val, hγ_norm⟩
    have hupper : ∀ x ∈ (fun ξ : d → ℝ ↦ a ⬝ᵥ ξ + b - lam * ‖e.symm (ξ - ξ₀)‖) ''
        Matrix.matrixPolyhedron C dVec, x ≤ s := by
      rintro _ ⟨ξ, hξ, rfl⟩
      exact singlePiece_dual_weak_of_linearEquiv e hγ0 hγ_val hγ_norm hξ
    refine ⟨⟨s, hupper⟩, csSup_le ?_ hupper⟩
    obtain ⟨ξ₁, hξ₁⟩ := hΞ
    exact ⟨_, ⟨ξ₁, hξ₁, rfl⟩⟩

/-- **Single-piece polyhedral Fenchel–Rockafellar reformulation (`PiLp p`)**: for conjugate pairs
`[p.HolderConjugate q]`, specializes the general dual-norm bound to
`‖WithLp.toLp q (Cᵀ *ᵥ γ - a)‖ ≤ lam`. -/
theorem bddAbove_and_sSup_dotProduct_add_sub_norm_matrixPolyhedron_le_iff
    {m d : Type*} [Fintype m] [Fintype d] {C : Matrix m d ℝ} {dVec : m → ℝ}
    (hΞ : (Matrix.matrixPolyhedron C dVec).Nonempty)
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    (ξ₀ a : d → ℝ) (b : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) :
    BddAbove ((fun ξ : d → ℝ ↦ a ⬝ᵥ ξ + b - lam * ‖WithLp.toLp p (ξ - ξ₀)‖) ''
        Matrix.matrixPolyhedron C dVec) ∧
      sSup ((fun ξ : d → ℝ ↦ a ⬝ᵥ ξ + b - lam * ‖WithLp.toLp p (ξ - ξ₀)‖) ''
          Matrix.matrixPolyhedron C dVec) ≤ s ↔
      ∃ γ : m → ℝ,
        0 ≤ γ ∧
        a ⬝ᵥ ξ₀ + b + γ ⬝ᵥ (dVec - C *ᵥ ξ₀) ≤ s ∧
        ‖WithLp.toLp q (Cᵀ *ᵥ γ - a)‖ ≤ lam := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  simpa only [WithLp.coe_symm_linearEquiv, piLpDotFunctional_def,
    ← show piLpDotFunctional p _ =
        coordDotFunctional (WithLp.linearEquiv p ℝ (d → ℝ)) _ from rfl,
    norm_piLpDotFunctional_eq (q := q)] using
    bddAbove_and_sSup_dotProduct_add_sub_norm_matrixPolyhedron_le_iff_of_linearEquiv
      (WithLp.linearEquiv p ℝ (d → ℝ)) hΞ ξ₀ a b hlam s

end SinglePiece

/-! ### 2. Finite-max polyhedral DRO convex and LP reformulations (Mohajerin Esfahani–Kuhn) -/

section FiniteMaxPolyhedralDRO

/-- Pointwise finite maximum of affine functionals on a finite-dimensional normed space `E`
identified via `e : E ≃ₗ[ℝ] (d → ℝ)` is globally Lipschitz. -/
theorem lipschitzWith_finsetSup_dotProduct_of_linearEquiv {k d E : Type*} [Fintype k] [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (d → ℝ))
    (hkne : (Finset.univ : Finset k).Nonempty) (a : k → d → ℝ) (b : k → ℝ) :
    LipschitzWith (Finset.univ.sup fun j ↦ ‖coordDotFunctional e (a j)‖₊)
      (fun v : E ↦ Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ e v + b j) := by
  let L : NNReal := Finset.univ.sup fun j ↦ ‖coordDotFunctional e (a j)‖₊
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hpiece : ∀ (x y : E) (j : k),
      (a j ⬝ᵥ e x + b j) - (a j ⬝ᵥ e y + b j) ≤ (L : ℝ) * dist x y := by
    intro x y j
    have hlin : (a j ⬝ᵥ e x + b j) - (a j ⬝ᵥ e y + b j) = coordDotFunctional e (a j) (x - y) := by
      rw [map_sub, coordDotFunctional_apply, coordDotFunctional_apply]
      ring
    rw [hlin]
    calc
      coordDotFunctional e (a j) (x - y)
          ≤ ‖coordDotFunctional e (a j) (x - y)‖ := Real.le_norm_self _
      _ ≤ ‖coordDotFunctional e (a j)‖ * ‖x - y‖ := (coordDotFunctional e (a j)).le_opNorm (x - y)
      _ ≤ (L : ℝ) * dist x y := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_right
              (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i ↦ ‖coordDotFunctional e (a i)‖₊)
                (Finset.mem_univ j)))
              (norm_nonneg _)
  have hdir : ∀ x y : E,
      (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ e x + b j) -
        (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ e y + b j) ≤ (L : ℝ) * dist x y := by
    intro x y
    rw [sub_le_iff_le_add, Finset.sup'_le_iff]
    intro j _
    have hsup : a j ⬝ᵥ e y + b j ≤ Finset.univ.sup' hkne fun i ↦ a i ⬝ᵥ e y + b i :=
      Finset.le_sup' (fun i ↦ a i ⬝ᵥ e y + b i) (Finset.mem_univ j)
    linarith [hpiece x y j]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hdir u v, by simpa [dist_comm] using hdir v u⟩

/-- Pointwise finite maximum of affine functionals on `PiLp p (fun _ : d ↦ ℝ)` is globally
Lipschitz. -/
theorem lipschitzWith_finsetSup_dotProduct {k d : Type*} [Fintype k] [Fintype d]
    (hkne : (Finset.univ : Finset k).Nonempty) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : k → d → ℝ) (b : k → ℝ) :
    LipschitzWith (Finset.univ.sup fun j ↦ ‖piLpDotFunctional p (a j)‖₊)
      (fun v : PiLp p (fun _ : d ↦ ℝ) ↦
        Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ WithLp.ofLp v + b j) :=
  lipschitzWith_finsetSup_dotProduct_of_linearEquiv (WithLp.linearEquiv p ℝ (d → ℝ)) hkne a b

/-- Polyhedral dual characterization of a single sample supremum for a pointwise finite maximum of
affine functionals under an arbitrary finite-dimensional norm `e : E ≃ₗ[ℝ] (d → ℝ)`. -/
theorem bddAbove_and_sSup_finsetSup_sub_norm_matrixPolyhedron_le_iff_of_linearEquiv
    {m k d E : Type*} [Fintype m] [Fintype k] [Fintype d] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗ[ℝ] (d → ℝ)) (hkne : (Finset.univ : Finset k).Nonempty)
    {C : Matrix m d ℝ} {dVec : m → ℝ} (hΞ : (Matrix.matrixPolyhedron C dVec).Nonempty)
    (ξ₀ : d → ℝ) (a : k → d → ℝ) (b : k → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) :
    BddAbove ((fun ξ : d → ℝ ↦
          (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j) - lam * ‖e.symm (ξ - ξ₀)‖) ''
        Matrix.matrixPolyhedron C dVec) ∧
      sSup ((fun ξ : d → ℝ ↦
            (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j) - lam * ‖e.symm (ξ - ξ₀)‖) ''
          Matrix.matrixPolyhedron C dVec) ≤ s ↔
      ∃ γ : k → m → ℝ,
        ∀ j : k,
          0 ≤ γ j ∧
          a j ⬝ᵥ ξ₀ + b j + γ j ⬝ᵥ (dVec - C *ᵥ ξ₀) ≤ s ∧
          ‖coordDotFunctional e (Cᵀ *ᵥ γ j - a j)‖ ≤ lam := by
  have hpiece :
      (BddAbove ((fun ξ : d → ℝ ↦
            (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j) - lam * ‖e.symm (ξ - ξ₀)‖) ''
          Matrix.matrixPolyhedron C dVec) ∧
        sSup ((fun ξ : d → ℝ ↦
              (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j) - lam * ‖e.symm (ξ - ξ₀)‖) ''
            Matrix.matrixPolyhedron C dVec) ≤ s) ↔
      ∀ j : k,
        BddAbove ((fun ξ : d → ℝ ↦ a j ⬝ᵥ ξ + b j - lam * ‖e.symm (ξ - ξ₀)‖) ''
          Matrix.matrixPolyhedron C dVec) ∧
        sSup ((fun ξ : d → ℝ ↦ a j ⬝ᵥ ξ + b j - lam * ‖e.symm (ξ - ξ₀)‖) ''
          Matrix.matrixPolyhedron C dVec) ≤ s := by
    obtain ⟨ξ₁, hξ₁⟩ := hΞ
    constructor
    · rintro ⟨hbdd, hle⟩ j
      have hle_j : ∀ y ∈ (fun ξ : d → ℝ ↦
            a j ⬝ᵥ ξ + b j - lam * ‖e.symm (ξ - ξ₀)‖) ''
          Matrix.matrixPolyhedron C dVec, y ≤ s := by
        rintro _ ⟨ξ, hξ, rfl⟩
        have hmem :
            (Finset.univ.sup' hkne fun i ↦ a i ⬝ᵥ ξ + b i) - lam * ‖e.symm (ξ - ξ₀)‖ ∈
            (fun ξ' : d → ℝ ↦
              (Finset.univ.sup' hkne fun i ↦ a i ⬝ᵥ ξ' + b i) - lam * ‖e.symm (ξ' - ξ₀)‖) ''
            Matrix.matrixPolyhedron C dVec := ⟨ξ, hξ, rfl⟩
        have hj_le : a j ⬝ᵥ ξ + b j ≤ Finset.univ.sup' hkne fun i ↦ a i ⬝ᵥ ξ + b i :=
          Finset.le_sup' (fun i ↦ a i ⬝ᵥ ξ + b i) (Finset.mem_univ j)
        have hsup_le := (le_csSup hbdd hmem).trans hle
        linarith
      exact ⟨⟨s, hle_j⟩, csSup_le ⟨_, ⟨ξ₁, hξ₁, rfl⟩⟩ hle_j⟩
    · intro hj
      have hle_all : ∀ y ∈ (fun ξ : d → ℝ ↦
            (Finset.univ.sup' hkne fun i ↦ a i ⬝ᵥ ξ + b i) - lam * ‖e.symm (ξ - ξ₀)‖) ''
          Matrix.matrixPolyhedron C dVec, y ≤ s := by
        rintro _ ⟨ξ, hξ, rfl⟩
        rw [sub_le_iff_le_add, Finset.sup'_le_iff]
        intro j _
        have hj_le := (le_csSup (hj j).1 ⟨ξ, hξ, rfl⟩).trans (hj j).2
        linarith
      exact ⟨⟨s, hle_all⟩, csSup_le ⟨_, ⟨ξ₁, hξ₁, rfl⟩⟩ hle_all⟩
  rw [hpiece]
  refine (forall_congr' fun j ↦
    bddAbove_and_sSup_dotProduct_add_sub_norm_matrixPolyhedron_le_iff_of_linearEquiv e hΞ ξ₀
      (a j) (b j) hlam s).trans ?_
  exact Classical.skolem

/-- Polyhedral dual characterization of a single sample supremum for a pointwise finite maximum of
affine functionals on `PiLp p (fun _ : d ↦ ℝ)`. -/
theorem bddAbove_and_sSup_finsetSup_sub_norm_matrixPolyhedron_le_iff
    {m k d : Type*} [Fintype m] [Fintype k] [Fintype d]
    (hkne : (Finset.univ : Finset k).Nonempty) {C : Matrix m d ℝ} {dVec : m → ℝ}
    (hΞ : (Matrix.matrixPolyhedron C dVec).Nonempty)
    {p q : ℝ≥0∞} [p.HolderConjugate q]
    (ξ₀ : d → ℝ) (a : k → d → ℝ) (b : k → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (s : ℝ) :
    BddAbove ((fun ξ : d → ℝ ↦
          (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j) - lam * ‖WithLp.toLp p (ξ - ξ₀)‖) ''
        Matrix.matrixPolyhedron C dVec) ∧
      sSup ((fun ξ : d → ℝ ↦
            (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j) - lam * ‖WithLp.toLp p (ξ - ξ₀)‖) ''
          Matrix.matrixPolyhedron C dVec) ≤ s ↔
      ∃ γ : k → m → ℝ,
        ∀ j : k,
          0 ≤ γ j ∧
          a j ⬝ᵥ ξ₀ + b j + γ j ⬝ᵥ (dVec - C *ᵥ ξ₀) ≤ s ∧
          ‖WithLp.toLp q (Cᵀ *ᵥ γ j - a j)‖ ≤ lam := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  simpa only [WithLp.coe_symm_linearEquiv,
    ← show piLpDotFunctional p _ =
        coordDotFunctional (WithLp.linearEquiv p ℝ (d → ℝ)) _ from rfl,
    norm_piLpDotFunctional_eq (q := q)] using
    bddAbove_and_sSup_finsetSup_sub_norm_matrixPolyhedron_le_iff_of_linearEquiv
      (WithLp.linearEquiv p ℝ (d → ℝ)) hkne hΞ ξ₀ a b hlam s

/-- Polyhedral dual objective epigraph equivalence for finite-max affine functions under an
arbitrary finite-dimensional norm `e : E ≃ₗ[ℝ] (d → ℝ)`. -/
theorem wassersteinDualObj_finsetSup_matrixPolyhedron_le_iff_of_linearEquiv
    {κ m k d E : Type*} [Fintype κ] [Fintype m] [Fintype k] [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E ≃ₗ[ℝ] (d → ℝ))
    (hkne : (Finset.univ : Finset k).Nonempty) {C : Matrix m d ℝ} {dVec : m → ℝ}
    (hΞ : (Matrix.matrixPolyhedron C dVec).Nonempty)
    (ξHat : κ → d → ℝ) {w : κ → ℝ} (hw : IsWeightVec w) (ε : ℝ)
    (a : k → d → ℝ) (b : k → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (obj : ℝ) :
    ((∀ i : κ, BddAbove ((fun v : E ↦
          (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ e v + b j) -
            lam * ‖v - e.symm (ξHat i)‖) ''
        (e.symm '' Matrix.matrixPolyhedron C dVec))) ∧
      wassersteinDualObj (e.symm '' Matrix.matrixPolyhedron C dVec)
          (e.symm ∘ ξHat) w ε
          (fun v : E ↦ Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ e v + b j) lam ≤ obj) ↔
      ∃ (s : κ → ℝ) (γ : κ → k → m → ℝ),
        lam * ε + ∑ i : κ, w i * s i ≤ obj ∧
        ∀ (i : κ) (j : k),
          0 ≤ γ i j ∧
          a j ⬝ᵥ ξHat i + b j + γ i j ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          ‖coordDotFunctional e (Cᵀ *ᵥ γ i j - a j)‖ ≤ lam := by
  have himg : ∀ i : κ,
      (fun v : E ↦
          (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ e v + b j) -
            lam * ‖v - e.symm (ξHat i)‖) ''
        (e.symm '' Matrix.matrixPolyhedron C dVec) =
      (fun ξ : d → ℝ ↦
          (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j) - lam * ‖e.symm (ξ - ξHat i)‖) ''
        Matrix.matrixPolyhedron C dVec := fun i ↦ by
    ext y
    constructor
    · rintro ⟨v, ⟨ξ, hξ, rfl⟩, rfl⟩
      refine ⟨ξ, hξ, ?_⟩
      simp [map_sub]
    · rintro ⟨ξ, hξ, rfl⟩
      refine ⟨e.symm ξ, ⟨ξ, hξ, rfl⟩, ?_⟩
      simp [map_sub]
  simp_rw [wassersteinDualObj_apply, Function.comp_apply, himg]
  constructor
  · rintro ⟨hbdd, hle⟩
    let s : κ → ℝ := fun i ↦
      sSup ((fun ξ : d → ℝ ↦
          (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j) - lam * ‖e.symm (ξ - ξHat i)‖) ''
        Matrix.matrixPolyhedron C dVec)
    have hpart : ∀ i : κ, ∃ γ : k → m → ℝ, ∀ j : k,
        0 ≤ γ j ∧
        a j ⬝ᵥ ξHat i + b j + γ j ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
        ‖coordDotFunctional e (Cᵀ *ᵥ γ j - a j)‖ ≤ lam := fun i ↦
      (bddAbove_and_sSup_finsetSup_sub_norm_matrixPolyhedron_le_iff_of_linearEquiv e hkne hΞ
        (ξHat i) a b hlam (s i)).mp ⟨hbdd i, le_rfl⟩
    choose γ hγ using hpart
    exact ⟨s, γ, hle, hγ⟩
  · rintro ⟨s, γ, hle, hγ⟩
    have hsingle : ∀ i : κ,
        BddAbove ((fun ξ : d → ℝ ↦
            (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j) - lam * ‖e.symm (ξ - ξHat i)‖) ''
          Matrix.matrixPolyhedron C dVec) ∧
        sSup ((fun ξ : d → ℝ ↦
            (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j) - lam * ‖e.symm (ξ - ξHat i)‖) ''
          Matrix.matrixPolyhedron C dVec) ≤ s i := fun i ↦
      (bddAbove_and_sSup_finsetSup_sub_norm_matrixPolyhedron_le_iff_of_linearEquiv e hkne hΞ
        (ξHat i) a b hlam (s i)).mpr ⟨γ i, hγ i⟩
    refine ⟨fun i ↦ (hsingle i).1, ?_⟩
    have hsum_le : ∑ i : κ, w i * sSup ((fun ξ : d → ℝ ↦
          (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j) - lam * ‖e.symm (ξ - ξHat i)‖) ''
        Matrix.matrixPolyhedron C dVec) ≤ ∑ i : κ, w i * s i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsingle i).2 (hw.nonneg i)
    linarith

/-- Polyhedral dual objective epigraph equivalence for finite-max affine functions on
`PiLp p (fun _ : d ↦ ℝ)`. -/
theorem wassersteinDualObj_finsetSup_matrixPolyhedron_le_iff
    {κ m k d : Type*} [Fintype κ] [Fintype m] [Fintype k] [Fintype d]
    (hkne : (Finset.univ : Finset k).Nonempty) {C : Matrix m d ℝ} {dVec : m → ℝ}
    (hΞ : (Matrix.matrixPolyhedron C dVec).Nonempty)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    (ξHat : κ → d → ℝ) {w : κ → ℝ} (hw : IsWeightVec w) (ε : ℝ)
    (a : k → d → ℝ) (b : k → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (obj : ℝ) :
    ((∀ i : κ, BddAbove ((fun v : PiLp p (fun _ : d ↦ ℝ) ↦
          (Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ WithLp.ofLp v + b j) -
            lam * ‖v - WithLp.toLp p (ξHat i)‖) ''
        (WithLp.toLp p '' Matrix.matrixPolyhedron C dVec))) ∧
      wassersteinDualObj (WithLp.toLp p '' Matrix.matrixPolyhedron C dVec)
          (WithLp.toLp p ∘ ξHat) w ε
          (fun v : PiLp p (fun _ : d ↦ ℝ) ↦
            Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ WithLp.ofLp v + b j) lam ≤ obj) ↔
      ∃ (s : κ → ℝ) (γ : κ → k → m → ℝ),
        lam * ε + ∑ i : κ, w i * s i ≤ obj ∧
        ∀ (i : κ) (j : k),
          0 ≤ γ i j ∧
          a j ⬝ᵥ ξHat i + b j + γ i j ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          ‖WithLp.toLp q (Cᵀ *ᵥ γ i j - a j)‖ ≤ lam := by
  simpa only [WithLp.coe_linearEquiv, WithLp.coe_symm_linearEquiv,
    ← show piLpDotFunctional p _ =
        coordDotFunctional (WithLp.linearEquiv p ℝ (d → ℝ)) _ from rfl,
    norm_piLpDotFunctional_eq (q := q)] using
    wassersteinDualObj_finsetSup_matrixPolyhedron_le_iff_of_linearEquiv
      (WithLp.linearEquiv p ℝ (d → ℝ)) hkne hΞ ξHat hw ε a b hlam obj

/-- **Polyhedral Wasserstein DRO strong duality reformulation (arbitrary finite-dimensional norm)**:
for any finite-dimensional real normed space `(E, ‖·‖)` identified with `d → ℝ` via
`e : E ≃ₗ[ℝ] (d → ℝ)`, sample points `ξHat i` in `Matrix.matrixPolyhedron C dVec`, `IsWeightVec w`,
and `0 ≤ ε`, the worst-case expected finite-max affine loss is `≤ obj` if and only if there exist
`lam ≥ 0`, `s : κ → ℝ`, and `γ : κ → k → m → ℝ` solving the dual convex program with dual-norm
constraints `‖coordDotFunctional e (Cᵀ *ᵥ γ i j - a j)‖ ≤ lam`. -/
theorem sSup_integral_finsetSup_wassersteinAmbiguityBall_le_iff_of_linearEquiv
    {κ m k d E : Type*} [Fintype κ] [Fintype m] [Fintype k] [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (d → ℝ))
    (hkne : (Finset.univ : Finset k).Nonempty) {C : Matrix m d ℝ} {dVec : m → ℝ}
    {ξHat : κ → d → ℝ} (hξ : ∀ i : κ, ξHat i ∈ Matrix.matrixPolyhedron C dVec)
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    (a : k → d → ℝ) (b : k → ℝ) (obj : ℝ) :
    sSup ((fun Q ↦ ∫ v : E,
          Finset.univ.sup' hkne (fun j ↦ a j ⬝ᵥ e v + b j) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (e.symm '' Matrix.matrixPolyhedron C dVec)
          (finiteProbMeasure (e.symm ∘ ξHat) w) ε) ≤ obj ↔
      ∃ (lam : ℝ) (s : κ → ℝ) (γ : κ → k → m → ℝ),
        0 ≤ lam ∧
        lam * ε + ∑ i : κ, w i * s i ≤ obj ∧
        ∀ (i : κ) (j : k),
          0 ≤ γ i j ∧
          a j ⬝ᵥ ξHat i + b j + γ i j ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          ‖coordDotFunctional e (Cᵀ *ᵥ γ i j - a j)‖ ≤ lam := by
  have : SecondCountableTopology E := by
    have : FiniteDimensional ℝ E := e.symm.finiteDimensional
    infer_instance
  obtain ⟨i₀⟩ := hw.nonempty
  have hΞ : (Matrix.matrixPolyhedron C dVec).Nonempty := ⟨ξHat i₀, hξ i₀⟩
  let S : Set E := e.symm '' Matrix.matrixPolyhedron C dVec
  let ξHat' : κ → E := e.symm ∘ ξHat
  let f : E → ℝ := fun v ↦ Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ e v + b j
  have hξ' : ∀ i : κ, ξHat' i ∈ S := fun i ↦ ⟨ξHat i, hξ i, rfl⟩
  change sSup ((fun Q ↦ ∫ v, f v ∂Q) ''
      ChanceConstrained.wassersteinAmbiguityBall 1 S (finiteProbMeasure ξHat' w) ε) ≤ obj ↔ _
  have hf_lip := lipschitzWith_finsetSup_dotProduct_of_linearEquiv e hkne a b
  rw [sSup_integral_wassersteinAmbiguityBall_eq_sInf_of_lipschitz hξ' hw hε hf_lip]
  have hdual_iff :
      sInf (wassersteinDualObj S ξHat' w ε f ''
          {lam : ℝ | 0 ≤ lam ∧ ∀ i, BddAbove ((fun v ↦ f v - lam * ‖v - ξHat' i‖) '' S)}) ≤
          obj ↔
        ∃ lam : ℝ, 0 ≤ lam ∧
          (∀ i, BddAbove ((fun v ↦ f v - lam * ‖v - ξHat' i‖) '' S)) ∧
          wassersteinDualObj S ξHat' w ε f lam ≤ obj := by
    obtain ⟨lamStar, hlam0, hlamBdd, hleast, _⟩ :=
      exists_isLeast_wassersteinDualObj_of_lipschitz hξ' hw hε hf_lip
    constructor
    · intro hle
      rw [hleast.csInf_eq] at hle
      exact ⟨lamStar, hlam0, hlamBdd, hle⟩
    · rintro ⟨lam, hlam0', hbdd, hle⟩
      exact (csInf_le hleast.bddBelow ⟨lam, ⟨hlam0', hbdd⟩, rfl⟩).trans hle
  rw [hdual_iff]
  constructor
  · rintro ⟨lam, hlam, hbdd, hle⟩
    obtain ⟨s, γ, hobj, hγ⟩ :=
      (wassersteinDualObj_finsetSup_matrixPolyhedron_le_iff_of_linearEquiv e hkne hΞ ξHat hw ε
        a b hlam obj).mp ⟨hbdd, hle⟩
    exact ⟨lam, s, γ, hlam, hobj, hγ⟩
  · rintro ⟨lam, s, γ, hlam, hobj, hγ⟩
    obtain ⟨hbdd, hle⟩ :=
      (wassersteinDualObj_finsetSup_matrixPolyhedron_le_iff_of_linearEquiv e hkne hΞ ξHat hw ε
        a b hlam obj).mpr ⟨s, γ, hobj, hγ⟩
    exact ⟨lam, hlam, hbdd, hle⟩

/-- **Polyhedral Wasserstein DRO strong duality reformulation (`PiLp p`)**:
for conjugate norms `[p.HolderConjugate q]`, sample points `ξHat i` in
`Matrix.matrixPolyhedron C dVec`, `IsWeightVec w`, and `0 ≤ ε`, the worst-case expected finite-max
affine loss is `≤ obj` if and only if there exist `lam ≥ 0`, `s : κ → ℝ`, and `γ : κ → k → m → ℝ`
solving the dual convex program. -/
theorem sSup_integral_finsetSup_wassersteinAmbiguityBall_le_iff
    {κ m k d : Type*} [Fintype κ] [Fintype m] [Fintype k] [Fintype d]
    (hkne : (Finset.univ : Finset k).Nonempty) {C : Matrix m d ℝ} {dVec : m → ℝ}
    {ξHat : κ → d → ℝ} (hξ : ∀ i : κ, ξHat i ∈ Matrix.matrixPolyhedron C dVec)
    {w : κ → ℝ} (hw : IsWeightVec w) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ε : ℝ} (hε : 0 ≤ ε) (a : k → d → ℝ) (b : k → ℝ) (obj : ℝ) :
    sSup ((fun Q ↦ ∫ v : PiLp p (fun _ : d ↦ ℝ),
          Finset.univ.sup' hkne (fun j ↦ a j ⬝ᵥ WithLp.ofLp v + b j) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (WithLp.toLp p '' Matrix.matrixPolyhedron C dVec)
          (finiteProbMeasure (WithLp.toLp p ∘ ξHat) w) ε) ≤ obj ↔
      ∃ (lam : ℝ) (s : κ → ℝ) (γ : κ → k → m → ℝ),
        0 ≤ lam ∧
        lam * ε + ∑ i : κ, w i * s i ≤ obj ∧
        ∀ (i : κ) (j : k),
          0 ≤ γ i j ∧
          a j ⬝ᵥ ξHat i + b j + γ i j ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          ‖WithLp.toLp q (Cᵀ *ᵥ γ i j - a j)‖ ≤ lam := by
  simpa only [WithLp.coe_linearEquiv, WithLp.coe_symm_linearEquiv,
    ← show piLpDotFunctional p _ =
        coordDotFunctional (WithLp.linearEquiv p ℝ (d → ℝ)) _ from rfl,
    norm_piLpDotFunctional_eq (q := q)] using
    sSup_integral_finsetSup_wassersteinAmbiguityBall_le_iff_of_linearEquiv
      (WithLp.linearEquiv p ℝ (d → ℝ)) hkne hξ hw hε a b obj

/-- **Exact Linear Programming reformulation for `1`-Wasserstein (`p = 1`, `q = ∞`)**: replaces the
dual norm constraint `‖WithLp.toLp ⊤ (Cᵀ *ᵥ γ i j - a j)‖ ≤ lam` by the coordinatewise linear
box inequalities `-lam ≤ (Cᵀ *ᵥ γ i j - a j) r ∧ (Cᵀ *ᵥ γ i j - a j) r ≤ lam`. -/
theorem sSup_integral_finsetSup_wassersteinAmbiguityBall_l1_le_iff
    {κ m k d : Type*} [Fintype κ] [Fintype m] [Fintype k] [Fintype d]
    (hkne : (Finset.univ : Finset k).Nonempty) {C : Matrix m d ℝ} {dVec : m → ℝ}
    {ξHat : κ → d → ℝ} (hξ : ∀ i : κ, ξHat i ∈ Matrix.matrixPolyhedron C dVec)
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    (a : k → d → ℝ) (b : k → ℝ) (obj : ℝ) :
    sSup ((fun Q ↦ ∫ v : PiLp 1 (fun _ : d ↦ ℝ),
          Finset.univ.sup' hkne (fun j ↦ a j ⬝ᵥ WithLp.ofLp v + b j) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (WithLp.toLp 1 '' Matrix.matrixPolyhedron C dVec)
          (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) w) ε) ≤ obj ↔
      ∃ (lam : ℝ) (s : κ → ℝ) (γ : κ → k → m → ℝ),
        0 ≤ lam ∧
        lam * ε + ∑ i : κ, w i * s i ≤ obj ∧
        ∀ (i : κ) (j : k),
          0 ≤ γ i j ∧
          a j ⬝ᵥ ξHat i + b j + γ i j ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          ∀ r : d, -lam ≤ (Cᵀ *ᵥ γ i j - a j) r ∧ (Cᵀ *ᵥ γ i j - a j) r ≤ lam := by
  rw [sSup_integral_finsetSup_wassersteinAmbiguityBall_le_iff (q := ∞) hkne hξ hw hε a b obj]
  refine exists_congr fun lam ↦ exists_congr fun s ↦ exists_congr fun γ ↦
    and_congr_right fun hlam ↦ and_congr_right fun _ ↦
      forall₂_congr fun i j ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hlam]
  refine forall_congr' fun r ↦ ?_
  rw [Real.norm_eq_abs, abs_le]

/-- **Worst-case expected utility / profit lower-bound reformulation (arbitrary finite-dimensional
norm)**: for `u v = -(Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ e v + b j)` on `(E, ‖·‖)` identified
via `e : E ≃ₗ[ℝ] (d → ℝ)`, `obj ≤ sInf_{Q ∈ B_ε} ∫ u dQ` holds iff there exist `lam ≥ 0`, `s`, and
`γ ≥ 0` satisfying `obj ≤ -(lam * ε + ∑ i, w i * s i)` and the dual-norm constraints. -/
theorem le_sInf_integral_neg_finsetSup_wassersteinAmbiguityBall_iff_of_linearEquiv
    {κ m k d E : Type*} [Fintype κ] [Fintype m] [Fintype k] [Fintype d]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ₗ[ℝ] (d → ℝ))
    (hkne : (Finset.univ : Finset k).Nonempty) {C : Matrix m d ℝ} {dVec : m → ℝ}
    {ξHat : κ → d → ℝ} (hξ : ∀ i : κ, ξHat i ∈ Matrix.matrixPolyhedron C dVec)
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    (a : k → d → ℝ) (b : k → ℝ) (obj : ℝ) :
    obj ≤ sInf ((fun Q ↦ ∫ v : E,
          -(Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ e v + b j) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (e.symm '' Matrix.matrixPolyhedron C dVec)
          (finiteProbMeasure (e.symm ∘ ξHat) w) ε) ↔
      ∃ (lam : ℝ) (s : κ → ℝ) (γ : κ → k → m → ℝ),
        0 ≤ lam ∧
        obj ≤ -(lam * ε + ∑ i : κ, w i * s i) ∧
        ∀ (i : κ) (j : k),
          0 ≤ γ i j ∧
          a j ⬝ᵥ ξHat i + b j + γ i j ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          ‖coordDotFunctional e (Cᵀ *ᵥ γ i j - a j)‖ ≤ lam := by
  have himg :
      (fun Q ↦ ∫ v : E, -(Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ e v + b j) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (e.symm '' Matrix.matrixPolyhedron C dVec)
          (finiteProbMeasure (e.symm ∘ ξHat) w) ε =
      Neg.neg '' ((fun Q ↦ ∫ v : E,
            Finset.univ.sup' hkne (fun j ↦ a j ⬝ᵥ e v + b j) ∂Q) ''
          ChanceConstrained.wassersteinAmbiguityBall 1
            (e.symm '' Matrix.matrixPolyhedron C dVec)
            (finiteProbMeasure (e.symm ∘ ξHat) w) ε) := by
    ext y
    simp [integral_neg, neg_eq_iff_eq_neg]
  rw [himg, Set.image_neg_eq_neg, Real.sInf_neg, le_neg]
  rw [sSup_integral_finsetSup_wassersteinAmbiguityBall_le_iff_of_linearEquiv e hkne hξ hw hε a b
    (-obj)]
  refine exists_congr fun lam ↦ exists_congr fun s ↦ exists_congr fun γ ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact le_neg

/-- **Worst-case expected utility / profit lower-bound reformulation (`PiLp p`)**: for
`u ξ = -(Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ ξ + b j)` and `[p.HolderConjugate q]`,
`obj ≤ sInf_{Q ∈ B_ε} ∫ u dQ` holds iff there exist `lam ≥ 0`, `s`, and `γ ≥ 0` satisfying
`obj ≤ -(lam * ε + ∑ i, w i * s i)` and the dual polyhedral constraints. -/
theorem le_sInf_integral_neg_finsetSup_wassersteinAmbiguityBall_iff
    {κ m k d : Type*} [Fintype κ] [Fintype m] [Fintype k] [Fintype d]
    (hkne : (Finset.univ : Finset k).Nonempty) {C : Matrix m d ℝ} {dVec : m → ℝ}
    {ξHat : κ → d → ℝ} (hξ : ∀ i : κ, ξHat i ∈ Matrix.matrixPolyhedron C dVec)
    {w : κ → ℝ} (hw : IsWeightVec w) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [p.HolderConjugate q]
    {ε : ℝ} (hε : 0 ≤ ε) (a : k → d → ℝ) (b : k → ℝ) (obj : ℝ) :
    obj ≤ sInf ((fun Q ↦ ∫ v : PiLp p (fun _ : d ↦ ℝ),
          -(Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ WithLp.ofLp v + b j) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (WithLp.toLp p '' Matrix.matrixPolyhedron C dVec)
          (finiteProbMeasure (WithLp.toLp p ∘ ξHat) w) ε) ↔
      ∃ (lam : ℝ) (s : κ → ℝ) (γ : κ → k → m → ℝ),
        0 ≤ lam ∧
        obj ≤ -(lam * ε + ∑ i : κ, w i * s i) ∧
        ∀ (i : κ) (j : k),
          0 ≤ γ i j ∧
          a j ⬝ᵥ ξHat i + b j + γ i j ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          ‖WithLp.toLp q (Cᵀ *ᵥ γ i j - a j)‖ ≤ lam := by
  simpa only [WithLp.coe_linearEquiv, WithLp.coe_symm_linearEquiv,
    ← show piLpDotFunctional p _ =
        coordDotFunctional (WithLp.linearEquiv p ℝ (d → ℝ)) _ from rfl,
    norm_piLpDotFunctional_eq (q := q)] using
    le_sInf_integral_neg_finsetSup_wassersteinAmbiguityBall_iff_of_linearEquiv
      (WithLp.linearEquiv p ℝ (d → ℝ)) hkne hξ hw hε a b obj

/-- **Exact Linear Programming reformulation of worst-case expected utility / profit lower bounds**
(`p = 1`, `q = ∞`). -/
theorem le_sInf_integral_neg_finsetSup_wassersteinAmbiguityBall_l1_iff
    {κ m k d : Type*} [Fintype κ] [Fintype m] [Fintype k] [Fintype d]
    (hkne : (Finset.univ : Finset k).Nonempty) {C : Matrix m d ℝ} {dVec : m → ℝ}
    {ξHat : κ → d → ℝ} (hξ : ∀ i : κ, ξHat i ∈ Matrix.matrixPolyhedron C dVec)
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε)
    (a : k → d → ℝ) (b : k → ℝ) (obj : ℝ) :
    obj ≤ sInf ((fun Q ↦ ∫ v : PiLp 1 (fun _ : d ↦ ℝ),
          -(Finset.univ.sup' hkne fun j ↦ a j ⬝ᵥ WithLp.ofLp v + b j) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (WithLp.toLp 1 '' Matrix.matrixPolyhedron C dVec)
          (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) w) ε) ↔
      ∃ (lam : ℝ) (s : κ → ℝ) (γ : κ → k → m → ℝ),
        0 ≤ lam ∧
        obj ≤ -(lam * ε + ∑ i : κ, w i * s i) ∧
        ∀ (i : κ) (j : k),
          0 ≤ γ i j ∧
          a j ⬝ᵥ ξHat i + b j + γ i j ⬝ᵥ (dVec - C *ᵥ ξHat i) ≤ s i ∧
          ∀ r : d, -lam ≤ (Cᵀ *ᵥ γ i j - a j) r ∧ (Cᵀ *ᵥ γ i j - a j) r ≤ lam := by
  rw [le_sInf_integral_neg_finsetSup_wassersteinAmbiguityBall_iff (q := ∞) hkne hξ hw hε a b obj]
  refine exists_congr fun lam ↦ exists_congr fun s ↦ exists_congr fun γ ↦
    and_congr_right fun hlam ↦ and_congr_right fun _ ↦
      forall₂_congr fun i j ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hlam]
  refine forall_congr' fun r ↦ ?_
  rw [Real.norm_eq_abs, abs_le]

end FiniteMaxPolyhedralDRO

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active polyhedral LP duality witness on `PiLp 1 (Fin 2 → ℝ)`: on the unit square
`Ξ = [0, 1] × [0, 1]`, with empirical points `![0, 0]` and `![1, 1]`, uniform weights,
`ε = 1 / 2`, and two-piece objective `max (ξ 0 - ξ 1) (ξ 1)`, the worst-case expectation over the
1-Wasserstein ball is bounded above by `1`. -/
theorem polyhedral_wdro_l1_fin2_witness :
    let C : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun r c ↦
        if r = 0 then (if c = 0 then 1 else 0)
        else if r = 1 then (if c = 0 then -1 else 0)
        else if r = 2 then (if c = 1 then 1 else 0)
        else (if c = 1 then -1 else 0)
    let dVec : Fin 4 → ℝ := ![1, 0, 1, 0]
    let ξHat : Fin 2 → Fin 2 → ℝ := ![ ![0, 0], ![1, 1] ]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a : Fin 2 → Fin 2 → ℝ := ![ ![1, -1], ![0, 1] ]
    let b : Fin 2 → ℝ := ![0, 0]
    sSup ((fun Q ↦ ∫ v : PiLp 1 (fun _ : Fin 2 ↦ ℝ),
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ a j ⬝ᵥ WithLp.ofLp v + b j) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (WithLp.toLp 1 '' Matrix.matrixPolyhedron C dVec)
          (finiteProbMeasure (WithLp.toLp 1 ∘ ξHat) w) (1 / 2)) ≤ 1 := by
  intro C dVec ξHat w a b
  have hξ : ∀ i : Fin 2, ξHat i ∈ Matrix.matrixPolyhedron C dVec := fun i r ↦ by
    fin_cases i <;> fin_cases r <;>
      simp [C, dVec, ξHat, Matrix.mulVec, dotProduct]
  have hw : IsWeightVec w := ⟨fun i ↦ by fin_cases i <;> norm_num [w],
    by simp [w, Fin.sum_univ_two]; norm_num⟩
  rw [sSup_integral_finsetSup_wassersteinAmbiguityBall_l1_le_iff Finset.univ_nonempty hξ hw
    (by norm_num) a b 1]
  refine ⟨1, ![0, 1], fun _ _ ↦ 0, zero_le_one, ?_, ?_⟩
  · simp [w, Fin.sum_univ_two]; norm_num
  · intro i j
    refine ⟨le_rfl, ?_, fun r ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp [C, dVec, ξHat, a, b, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> fin_cases r <;>
        simp [a]

/-- Active sup-norm polyhedral witness on `Fin 2 → ℝ` (`e = LinearEquiv.refl ℝ (Fin 2 → ℝ)`),
verifying `sSup_integral_finsetSup_wassersteinAmbiguityBall_le_iff_of_linearEquiv` outside `PiLp 1`:
on `[0, 1]^2` with empirical points `![0, 0]`, `![1, 1]`, `ε = 1 / 2`, and objective
`max (ξ 0 - ξ 1) (ξ 1)`, `λ = 2` (bounding the `ℓ₁` dual norm `|(1, -1)|₁ = 2`) certifies worst-case
expectation at most `3 / 2`. -/
theorem polyhedral_wdro_sup_fin2_witness :
    let e := LinearEquiv.refl ℝ (Fin 2 → ℝ)
    let C : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun r c ↦
        if r = 0 then (if c = 0 then 1 else 0)
        else if r = 1 then (if c = 0 then -1 else 0)
        else if r = 2 then (if c = 1 then 1 else 0)
        else (if c = 1 then -1 else 0)
    let dVec : Fin 4 → ℝ := ![1, 0, 1, 0]
    let ξHat : Fin 2 → Fin 2 → ℝ := ![ ![0, 0], ![1, 1] ]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let a : Fin 2 → Fin 2 → ℝ := ![ ![1, -1], ![0, 1] ]
    let b : Fin 2 → ℝ := ![0, 0]
    sSup ((fun Q ↦ ∫ v : Fin 2 → ℝ,
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ a j ⬝ᵥ e v + b j) ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 1
          (e.symm '' Matrix.matrixPolyhedron C dVec)
          (finiteProbMeasure (e.symm ∘ ξHat) w) (1 / 2)) ≤ (3 / 2 : ℝ) := by
  intro e C dVec ξHat w a b
  have hξ : ∀ i : Fin 2, ξHat i ∈ Matrix.matrixPolyhedron C dVec := fun i r ↦ by
    fin_cases i <;> fin_cases r <;> simp [C, dVec, ξHat, Matrix.mulVec, dotProduct]
  have hw : IsWeightVec w := ⟨fun i ↦ by fin_cases i <;> norm_num [w],
    by simp [w, Fin.sum_univ_two]; norm_num⟩
  rw [sSup_integral_finsetSup_wassersteinAmbiguityBall_le_iff_of_linearEquiv e Finset.univ_nonempty
    hξ hw (by norm_num) a b (3 / 2)]
  refine ⟨2, ![0, 1], fun _ _ ↦ 0, by norm_num, ?_, ?_⟩
  · simp [w, Fin.sum_univ_two]; norm_num
  · intro i j
    refine ⟨le_rfl, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp [C, dVec, ξHat, a, b, dotProduct, Fin.sum_univ_two]
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      rw [Real.norm_eq_abs, coordDotFunctional_apply]
      have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
      have hv1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
      fin_cases j <;> dsimp only [Fin.isValue]
      · have hdot : (Cᵀ *ᵥ (0 : Fin 4 → ℝ) - a 0) ⬝ᵥ e v = -(v 0 - v 1) := by
          simp [a, e, dotProduct, Fin.sum_univ_two]
          ring
        change |(Cᵀ *ᵥ (0 : Fin 4 → ℝ) - a 0) ⬝ᵥ e v| ≤ 2 * ‖v‖
        rw [hdot, abs_neg]
        linarith [(abs_sub (v 0) (v 1)).trans (add_le_add hv0 hv1)]
      · have hdot : (Cᵀ *ᵥ (0 : Fin 4 → ℝ) - a 1) ⬝ᵥ e v = -v 1 := by
          simp [a, e, dotProduct, Fin.sum_univ_two]
        change |(Cᵀ *ᵥ (0 : Fin 4 → ℝ) - a 1) ⬝ᵥ e v| ≤ 2 * ‖v‖
        rw [hdot, abs_neg]
        linarith [hv1, norm_nonneg v]

/-- Sharpness witness for nonemptiness: when `Matrix.matrixPolyhedron C dVec = ∅`
(`ξ 0 ≤ -1 ∧ -ξ 0 ≤ 0`), the dual feasibility certificate holds at `lam = 1`, `s = -1`,
`γ = ![1, 0]` even though the primal empty-set supremum `sSup ∅ = 0 > -1`. -/
theorem empty_matrixPolyhedron_singlePiece_not_iff_witness :
    let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun r _ ↦ if r = 0 then 1 else -1
    let dVec : Fin 2 → ℝ := ![-1, 0]
    let ξ₀ : Fin 1 → ℝ := ![0]
    let a : Fin 1 → ℝ := ![0]
    let γ : Fin 2 → ℝ := ![1, 0]
    Matrix.matrixPolyhedron C dVec = ∅ ∧
      0 ≤ γ ∧
      a ⬝ᵥ ξ₀ + 0 + γ ⬝ᵥ (dVec - C *ᵥ ξ₀) ≤ -1 ∧
      ‖WithLp.toLp ⊤ (Cᵀ *ᵥ γ - a)‖ ≤ (1 : ℝ) ∧
      ¬ (sSup ((fun ξ : Fin 1 → ℝ ↦
            a ⬝ᵥ ξ + 0 - (1 : ℝ) * ‖WithLp.toLp 1 (ξ - ξ₀)‖) ''
          Matrix.matrixPolyhedron C dVec) ≤ -1) := by
  intro C dVec ξ₀ a γ
  have hEmpty : Matrix.matrixPolyhedron C dVec = ∅ := by
    ext ξ
    simp only [Matrix.mem_matrixPolyhedron_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 := h 0
    have h1 := h 1
    simp [C, dVec, Matrix.mulVec, dotProduct] at h0 h1
    linarith
  refine ⟨hEmpty, fun i ↦ by fin_cases i <;> norm_num [γ], ?_, ?_, ?_⟩
  · simp [C, dVec, ξ₀, a, γ, dotProduct, Fin.sum_univ_two]
  · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]
    intro r
    fin_cases r
    simp [C, a, γ, Matrix.vecHead, Function.swap]
  · rw [hEmpty, Set.image_empty, Real.sSup_empty]
    norm_num

end Witnesses

end Optimization
