module

public import PaperLib.Analysis.Quasiconformal.QuasiconformalMap
public import PaperLib.Analysis.Quasiconformal.SphericalRing

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Sharp Planar Stretch, Annulus Dilatation Bounds, and Higher-Dimensional Schottky Rigidity

This module establishes the sharp planar stretch dilatation witness, the intrinsic
Grötzsch–Teichmüller conformal modulus dilatation inequality for $K$-quasiconformal mappings
between concentric open spherical rings in $\mathbb{R}^n$ ($n \ge 2$) without boundary continuity
assumptions, and higher-dimensional Schottky conformal rigidity characterizing the existence of a
$1$-quasiconformal mapping between open spherical rings by equality of their radial aspect ratios
(J. Väisälä, *Lectures on $n$-Dimensional Quasiconformal Mappings*, §§15–16).

## Main declarations

- `MeasureTheory.isQuasiconformalMapOn_planarStretchEquiv`,
  `MeasureTheory.not_isQuasiconformalMapOn_planarStretchEquiv_of_lt`: sharp $K$-quasiconformality
  of the planar stretch $(x_1, x_2) \mapsto (K x_1, x_2)$ on $\mathbb{R}^2$.
- `MeasureTheory.pow_log_div_le_of_isQuasiconformalMapOn_sphericalRing`,
  `MeasureTheory.inv_le_pow_log_div_of_isQuasiconformalMapOn_sphericalRing`,
  `MeasureTheory.annulus_dilatation_bounds_of_isQuasiconformalMapOn`: intrinsic two-sided
  Grötzsch–Teichmüller annulus dilatation bounds.
- `MeasureTheory.exists_isQuasiconformalMapOn_one_sphericalRing_iff`: higher-dimensional Schottky
  conformal rigidity for open spherical rings in $\mathbb{R}^n$ ($n \ge 2$).

## References

* Volker Mayer, Mariusz Urbański, *The exact value of Hausdorff dimension of escaping sets of
  class $\mathcal{B}$ meromorphic functions*, arXiv:2103.02254 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Set Filter
open PaperLib.MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

open Metric

section PlanarStretchSharpness

/-- For every $K \ge 1$, the planar stretch $(x_1, x_2) \mapsto (K x_1, x_2)$ is globally
$K$-quasiconformal on $\mathbb{R}^2$. -/
theorem isQuasiconformalMapOn_planarStretchEquiv {K : ℝ} (hK : 1 ≤ K) :
    IsQuasiconformalMapOn K
      (ContinuousLinearEquiv.planarStretchEquiv K (zero_lt_one.trans_le hK)) univ univ := by
  let e := ContinuousLinearEquiv.planarStretchEquiv K (zero_lt_one.trans_le hK)
  have hmax : e.maxDilatation = K := ContinuousLinearEquiv.maxDilatation_planarStretchEquiv hK
  have h0 : EqOn (fun x ↦ 0 + e x) e univ := fun x _ ↦ zero_add (e x)
  exact (hmax ▸ isQuasiconformalMapOn_add_continuousLinearEquiv Nat.two_pos 0 e).congr h0

/-- Sharpness of the planar stretch dilatation: for $K \ge 1$ and $K' < K$, the planar stretch
$(x_1, x_2) \mapsto (K x_1, x_2)$ is not $K'$-quasiconformal on $\mathbb{R}^2$. -/
theorem not_isQuasiconformalMapOn_planarStretchEquiv_of_lt {K K' : ℝ} (hK : 1 ≤ K)
    (hK' : K' < K) :
    ¬ IsQuasiconformalMapOn K'
      (ContinuousLinearEquiv.planarStretchEquiv K (zero_lt_one.trans_le hK)) univ univ := by
  intro hf
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  let e := ContinuousLinearEquiv.planarStretchEquiv K hK_pos
  rcases isQuasiconformalMapOn_iff.mp hf with ⟨hK'1, _, _, _, _, _, hmod⟩
  have h1 : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' planarRectLeftEdge 1 =
      planarRectLeftEdge 1 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases mem_planarRectLeftEdge_iff.mp hx with ⟨hx0, hx1⟩
      exact mem_planarRectLeftEdge_iff.mpr ⟨by simp [e, hx0], by simpa [e] using hx1⟩
    · intro hy
      rcases mem_planarRectLeftEdge_iff.mp hy with ⟨hy0, hy1⟩
      refine ⟨e.symm y, mem_planarRectLeftEdge_iff.mpr ⟨by simp [e, hy0], by simpa [e] using hy1⟩,
        e.apply_symm_apply y⟩
  have h2 : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' planarRectRightEdge 1 1 =
      planarRectRightEdge K 1 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases mem_planarRectRightEdge_iff.mp hx with ⟨hx0, hx1⟩
      exact mem_planarRectRightEdge_iff.mpr ⟨by simp [e, hx0], by simpa [e] using hx1⟩
    · intro hy
      rcases mem_planarRectRightEdge_iff.mp hy with ⟨hy0, hy1⟩
      refine ⟨e.symm y, mem_planarRectRightEdge_iff.mpr
        ⟨by simp [e, hy0, hK_pos.ne'], by simpa [e] using hy1⟩, e.apply_symm_apply y⟩
  have h3 : (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) '' planarRect 1 1 =
      planarRect K 1 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases mem_planarRect_iff.mp hx with ⟨hx0, hx1⟩
      refine mem_planarRect_iff.mpr ⟨?_, by simpa [e] using hx1⟩
      simp only [e, ContinuousLinearEquiv.planarStretchEquiv_apply, Matrix.cons_val_zero]
      exact ⟨mul_nonneg hK_pos.le hx0.1, by nlinarith [hx0.2]⟩
    · intro hy
      rcases mem_planarRect_iff.mp hy with ⟨hy0, hy1⟩
      refine ⟨e.symm y, mem_planarRect_iff.mpr ⟨?_, by simpa [e] using hy1⟩, e.apply_symm_apply y⟩
      simp only [e, ContinuousLinearEquiv.planarStretchEquiv_symm_apply, Matrix.cons_val_zero]
      exact ⟨mul_nonneg (inv_nonneg.mpr hK_pos.le) hy0.1,
        (inv_mul_le_iff₀ hK_pos).mpr (by linarith [hy0.2])⟩
  have hpush : pushforwardCurveFamily (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (planarRectCurves 1 1) = planarRectCurves K 1 := by
    have hhom := pushforwardCurveFamily_connectingCurves_homeomorph e.toHomeomorph
      (planarRectLeftEdge 1) (planarRectRightEdge 1 1) (planarRect 1 1)
    change pushforwardCurveFamily (e : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) _ =
      connectingCurves ((e : EuclideanSpace ℝ (Fin 2) → _) '' _)
        ((e : EuclideanSpace ℝ (Fin 2) → _) '' _) ((e : EuclideanSpace ℝ (Fin 2) → _) '' _) at hhom
    rw [planarRectCurves_def, planarRectCurves_def, hhom, h1, h2, h3]
  have hle := (hmod (planarRectCurves 1 1) (isCurveFamilySupportedIn_univ _)).1
  rw [conformalModulusExt_unitSquare, hpush, conformalModulusExt_planarRectCurves hK_pos,
    ← ENNReal.ofReal_mul (zero_le_one.trans hK'1), ← ENNReal.ofReal_one] at hle
  have hreal := ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans hK'1)
    (div_nonneg zero_le_one hK_pos.le)) |>.mp hle
  have hdiv : 1 ≤ K' / K := by simpa only [mul_one_div] using hreal
  exact hK'.not_ge ((one_le_div hK_pos).mp hdiv)

end PlanarStretchSharpness

section AnnulusDilatationAndRigidity

private lemma isPreconnected_radialShell {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {I : Set ℝ} (hI : IsPreconnected I)
    (hI_pos : ∀ r ∈ I, 0 < r) :
    IsPreconnected {x : EuclideanSpace ℝ (Fin n) | ‖x - x₀‖ ∈ I} := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  have hS : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (isConnected_sphere hrank 0 zero_le_one).isPreconnected
  let φ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ x₀ + p.1 • p.2
  have hφ : Continuous φ := continuous_const.add (continuous_fst.smul continuous_snd)
  have himg : φ '' (I ×ˢ sphere 0 1) = {x | ‖x - x₀‖ ∈ I} := by
    ext x; constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      have hr0 : 0 < r := hI_pos r hr
      simpa [φ, norm_smul, mem_sphere_zero_iff_norm.mp hu, abs_of_pos hr0] using hr
    · intro hx
      have hx_pos : 0 < ‖x - x₀‖ := hI_pos _ hx
      refine ⟨(‖x - x₀‖, ‖x - x₀‖⁻¹ • (x - x₀)), ⟨hx, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx_pos.ne']
      · dsimp [φ]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul, add_sub_cancel]
  rw [← himg]
  exact (hI.prod hS).image φ hφ.continuousOn

private lemma tendsto_add_div_natCast_add_two (s c : ℝ) :
    Tendsto (fun k : ℕ ↦ s + c / ((k : ℝ) + 2)) atTop (𝓝 s) := by
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))

private lemma not_sphericalRing_subset_closed {n : ℕ} (hn : 0 < n)
    {y₀ : EuclideanSpace ℝ (Fin n)} {s₁ s₂ t₁ t₂ : ℝ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_closed : IsClosed C) (hC_sub : C ⊆ sphericalRing s₁ s₂ y₀)
    (ht₁ : 0 < t₁) (ht : t₁ < t₂) (hbdry : t₁ = s₁ ∨ t₂ = s₂) :
    ¬ sphericalRing t₁ t₂ y₀ ⊆ C := by
  intro hsub
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  rcases hbdry with rfl | rfl
  · let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ y₀ + (t₁ + (t₂ - t₁) / ((k : ℝ) + 2)) • u
    have hmem : ∀ k, seq k ∈ C := fun k ↦ hsub <| mem_sphericalRing_iff_norm.mpr <| by
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hd : 0 < (t₂ - t₁) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr ht) (by linarith)
      have hlt : (t₂ - t₁) / ((k : ℝ) + 2) < t₂ - t₁ := div_lt_self (sub_pos.mpr ht) hk
      have hpos : 0 < t₁ + (t₂ - t₁) / ((k : ℝ) + 2) := by linarith
      simp only [seq, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_pos hpos]
      exact ⟨by linarith, by linarith⟩
    have htend : Tendsto seq atTop (𝓝 (y₀ + t₁ • u)) :=
      tendsto_const_nhds.add
        ((tendsto_add_div_natCast_add_two t₁ (t₂ - t₁)).smul tendsto_const_nhds)
    have hlim := mem_sphericalRing_iff_norm.mp (hC_sub (hC_closed.mem_of_tendsto htend
      (Eventually.of_forall hmem)))
    rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg ht₁.le] at hlim
    exact lt_irrefl t₁ hlim.1
  · let seq : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ y₀ + (t₂ + (t₁ - t₂) / ((k : ℝ) + 2)) • u
    have hmem : ∀ k, seq k ∈ C := fun k ↦ hsub <| mem_sphericalRing_iff_norm.mpr <| by
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hlt : (t₂ - t₁) / ((k : ℝ) + 2) < t₂ - t₁ := div_lt_self (sub_pos.mpr ht) hk
      have hd : 0 < (t₂ - t₁) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr ht) (by linarith)
      have heq : t₂ + (t₁ - t₂) / ((k : ℝ) + 2) = t₂ - (t₂ - t₁) / ((k : ℝ) + 2) := by ring
      have hpos : 0 < t₂ + (t₁ - t₂) / ((k : ℝ) + 2) := by linarith
      simp only [seq, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_pos hpos]
      exact ⟨by linarith, by linarith⟩
    have htend : Tendsto seq atTop (𝓝 (y₀ + t₂ • u)) :=
      tendsto_const_nhds.add
        ((tendsto_add_div_natCast_add_two t₂ (t₁ - t₂)).smul tendsto_const_nhds)
    have hlim := mem_sphericalRing_iff_norm.mp (hC_sub (hC_closed.mem_of_tendsto htend
      (Eventually.of_forall hmem)))
    rw [add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg (ht₁.trans ht).le] at hlim
    exact lt_irrefl t₂ hlim.2

private lemma curveFamilyMinorized_collar_separation {n : ℕ} (hn : 0 < n)
    {y₀ : EuclideanSpace ℝ (Fin n)} {s₁ s₂ ε : ℝ} (hs₁ : 0 < s₁)
    (hε : ε ∈ Ioo 0 ((s₂ - s₁) / 2)) {P_in P_out D : Set (EuclideanSpace ℝ (Fin n))}
    (hPin : P_in ⊆ sphericalRing s₁ (s₁ + ε) y₀)
    (hPout : P_out ⊆ sphericalRing (s₂ - ε) s₂ y₀)
    (hD : D ⊆ sphericalRing s₁ s₂ y₀) :
    CurveFamilyMinorized (connectingCurves P_in P_out D)
      (connectingCurves (sphere y₀ (s₁ + ε)) (sphere y₀ (s₂ - ε))
        (sphericalRing (s₁ + ε) (s₂ - ε) y₀)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hn)
  have hs1e : 0 < s₁ + ε := add_pos hs₁ hε.1
  have hs2e : s₁ + ε < s₂ - ε := by linarith [hε.2]
  have h1 : CurveFamilyMinorized (connectingCurves P_in P_out D)
      (connectingCurves P_in P_out (sphericalRing s₁ s₂ y₀)) :=
    curveFamilyMinorized_connectingCurves_mono Subset.rfl Subset.rfl hD
  let A₁ : Set (EuclideanSpace ℝ (Fin n)) := (closedBall y₀ (s₁ + ε))ᶜ
  have hPin_disj : Disjoint P_in A₁ := disjoint_left.mpr fun y hy hyA ↦
    hyA (mem_closedBall.mpr (dist_eq_norm y y₀ ▸ (mem_sphericalRing_iff_norm.mp (hPin hy)).2.le))
  have hPout_A₁ : P_out ⊆ A₁ := fun y hy ↦ mem_compl <| by
    rw [mem_closedBall, dist_eq_norm]
    linarith [(mem_sphericalRing_iff_norm.mp (hPout hy)).1]
  have hent := curveFamilyMinorized_connectingCurves_entrance
    (E := P_in) (F := P_out) (D := sphericalRing s₁ s₂ y₀) (A := A₁)
    isClosed_closedBall.isOpen_compl hPin_disj hPout_A₁
  have hfront₁ : frontier A₁ = sphere y₀ (s₁ + ε) := by
    rw [frontier_compl, frontier_closedBall y₀ hs1e.ne']
  rw [hfront₁] at hent
  let A₂ : Set (EuclideanSpace ℝ (Fin n)) := ball y₀ (s₂ - ε)
  have hS_A₂ : sphere y₀ (s₁ + ε) ⊆ A₂ := fun y hy ↦
    mem_ball.mpr (by rw [mem_sphere.mp hy]; exact hs2e)
  have hPout_disj : Disjoint P_out A₂ := disjoint_left.mpr fun y hy hyA ↦
    (not_lt_of_ge (mem_sphericalRing_iff_norm.mp (hPout hy)).1.le)
      (dist_eq_norm y y₀ ▸ mem_ball.mp hyA)
  have hexit := curveFamilyMinorized_connectingCurves_exit
    (E := sphere y₀ (s₁ + ε)) (F := P_out) (D := A₁ ∩ sphericalRing s₁ s₂ y₀) (A := A₂)
    isOpen_ball hS_A₂ hPout_disj
  have hfront₂ : frontier A₂ = sphere y₀ (s₂ - ε) := frontier_ball y₀ (hs1e.trans hs2e).ne'
  have hinter : A₂ ∩ (A₁ ∩ sphericalRing s₁ s₂ y₀) = sphericalRing (s₁ + ε) (s₂ - ε) y₀ := by
    ext y
    simp only [A₁, A₂, mem_inter_iff, mem_ball, mem_compl_iff, mem_closedBall, dist_eq_norm,
      mem_sphericalRing_iff_norm, not_le]
    exact ⟨fun ⟨h2, h1', _⟩ ↦ ⟨h1', h2⟩, fun ⟨h1', h2⟩ ↦ ⟨h2, h1', by linarith [hε.1],
      by linarith [hε.1]⟩⟩
  rw [hfront₂, hinter] at hexit
  exact h1.trans (hent.trans hexit)

/-- Intrinsic Grötzsch–Teichmüller upper dilatation bound for spherical rings: for $n \ge 2$,
$0 < r_1 < r_2$, $0 < s_1 < s_2$, and any $K$-quasiconformal mapping $f$ of
$R(r_1, r_2, x_0)$ onto $R(s_1, s_2, y_0)$ (with no boundary continuity assumptions),
$(\log(s_2 / s_1) / \log(r_2 / r_1))^{n - 1} \le K$. -/
theorem pow_log_div_le_of_isQuasiconformalMapOn_sphericalRing {n : ℕ} (hn : 2 ≤ n)
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ s₁ s₂ K : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsQuasiconformalMapOn K f (sphericalRing r₁ r₂ x₀) (sphericalRing s₁ s₂ y₀)) :
    (Real.log (s₂ / s₁) / Real.log (r₂ / r₁)) ^ (n - 1) ≤ K := by
  have hn_pos : 0 < n := Nat.zero_lt_two.trans_le hn
  let R₁ := sphericalRing r₁ r₂ x₀
  let R₂ := sphericalRing s₁ s₂ y₀
  rcases isQuasiconformalMapOn_iff.mp hf with ⟨hK1, _, _, hbij, hcf, hcg, hmod⟩
  have hstep_eps : ∀ ε ∈ Ioo 0 ((s₂ - s₁) / 2),
      (Real.log ((s₂ - ε) / (s₁ + ε)) / Real.log (r₂ / r₁)) ^ (n - 1) ≤ K := by
    intro ε hε
    let Lε : Set (EuclideanSpace ℝ (Fin n)) := closedBall y₀ (s₂ - ε) \ ball y₀ (s₁ + ε)
    have hLε_comp : IsCompact Lε := (isCompact_closedBall y₀ (s₂ - ε)).diff isOpen_ball
    have hLε_sub : Lε ⊆ R₂ := fun y ⟨hy1, hy2⟩ ↦ by
      have h1 : s₁ + ε ≤ ‖y - y₀‖ := dist_eq_norm y y₀ ▸ not_lt.mp (mem_ball.not.mp hy2)
      have h2 : ‖y - y₀‖ ≤ s₂ - ε := dist_eq_norm y y₀ ▸ mem_closedBall.mp hy1
      exact mem_sphericalRing_iff_norm.mpr ⟨by linarith [hε.1], by linarith [hε.1]⟩
    let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn_pos⟩ 1
    have hu : ‖u‖ = 1 := by simp [u]
    have hLε_ne : Lε.Nonempty := ⟨y₀ + ((s₁ + s₂) / 2) • u, by
      have hmid_pos : 0 < (s₁ + s₂) / 2 := by linarith
      refine ⟨mem_closedBall.mpr ?_, mem_ball.not.mpr (not_lt.mpr ?_)⟩ <;>
        simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs,
          abs_of_pos hmid_pos] <;> linarith [hε.2]⟩
    let Kε : Set (EuclideanSpace ℝ (Fin n)) := Function.invFunOn f R₁ '' Lε
    have hKε_comp : IsCompact Kε := hLε_comp.image_of_continuousOn (hcg.mono hLε_sub)
    have hKε_ne : Kε.Nonempty := hLε_ne.image _
    have hKε_sub : Kε ⊆ R₁ := (hbij.surjOn.mapsTo_invFunOn.mono_left hLε_sub).image_subset
    have hnorm_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - x₀‖) :=
      (continuous_id.sub continuous_const).norm
    obtain ⟨x_min, hx_min, hmin⟩ := hKε_comp.exists_isMinOn hKε_ne hnorm_cont.continuousOn
    obtain ⟨x_max, hx_max, hmax⟩ := hKε_comp.exists_isMaxOn hKε_ne hnorm_cont.continuousOn
    set m₀ := ‖x_min - x₀‖
    set M₀ := ‖x_max - x₀‖
    have hm₀_gt : r₁ < m₀ := (mem_sphericalRing_iff_norm.mp (hKε_sub hx_min)).1
    have hM₀_lt : M₀ < r₂ := (mem_sphericalRing_iff_norm.mp (hKε_sub hx_max)).2
    have hmM : m₀ ≤ M₀ := isMinOn_iff.mp hmin x_max hx_max
    have hab_bound : ∀ a ∈ Ioo r₁ m₀, ∀ b ∈ Ioo M₀ r₂,
        (Real.log ((s₂ - ε) / (s₁ + ε)) / Real.log (b / a)) ^ (n - 1) ≤ K := by
      intro a ha b hb
      have ha_pos : 0 < a := hr₁.trans ha.1
      have hab : a < b := ha.2.trans_le (hmM.trans hb.1.le)
      let E₁ : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x - x₀‖ ∈ Ioc r₁ a}
      let E₂ : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x - x₀‖ ∈ Ico b r₂}
      have hE₁_sub : E₁ ⊆ R₁ := fun x hx ↦
        mem_sphericalRing_iff_norm.mpr ⟨hx.1, hx.2.trans_lt (hab.trans hb.2)⟩
      have hE₂_sub : E₂ ⊆ R₁ := fun x hx ↦
        mem_sphericalRing_iff_norm.mpr ⟨(ha.1.trans hab).trans_le hx.1, hx.2⟩
      have hE₁_pre : IsPreconnected (f '' E₁) :=
        (isPreconnected_radialShell hn x₀ isPreconnected_Ioc
          (fun _ hr' ↦ hr₁.trans hr'.1)).image f (hcf.mono hE₁_sub)
      have hE₂_pre : IsPreconnected (f '' E₂) :=
        (isPreconnected_radialShell hn x₀ isPreconnected_Ico
          (fun _ hr' ↦ (ha_pos.trans hab).trans_le hr'.1)).image f (hcf.mono hE₂_sub)
      let V_in := sphericalRing s₁ (s₁ + ε) y₀
      let V_out := sphericalRing (s₂ - ε) s₂ y₀
      have hV_disj : Disjoint V_in V_out := disjoint_left.mpr fun y hy1 hy2 ↦ by
        linarith [(mem_sphericalRing_iff_norm.mp hy1).2, (mem_sphericalRing_iff_norm.mp hy2).1,
          hε.2]
      have hfE_collar : ∀ {E : Set (EuclideanSpace ℝ (Fin n))}, E ⊆ R₁ → Disjoint E Kε →
          f '' E ⊆ V_in ∪ V_out := by
        rintro E hER hEK _ ⟨x, hxE, rfl⟩
        have hfxR : f x ∈ R₂ := hbij.mapsTo (hER hxE)
        have hfxL : f x ∉ Lε := fun hL ↦ disjoint_left.mp hEK hxE
          ⟨f x, hL, hbij.injOn.leftInvOn_invFunOn (hER hxE)⟩
        rcases mem_sphericalRing_iff_norm.mp hfxR with ⟨h1, h2⟩
        by_cases hlt : ‖f x - y₀‖ < s₁ + ε
        · exact Or.inl (mem_sphericalRing_iff_norm.mpr ⟨h1, hlt⟩)
        · refine Or.inr (mem_sphericalRing_iff_norm.mpr ⟨?_, h2⟩)
          by_contra hge
          exact hfxL ⟨mem_closedBall.mpr (dist_eq_norm (f x) y₀ ▸ not_lt.mp hge),
            mem_ball.not.mpr (dist_eq_norm (f x) y₀ ▸ hlt)⟩
      have hE₁_disj : Disjoint E₁ Kε := disjoint_left.mpr fun x hx1 hxK ↦
        (ha.2.trans_le (isMinOn_iff.mp hmin x hxK)).not_ge hx1.2
      have hE₂_disj : Disjoint E₂ Kε := disjoint_left.mpr fun x hx2 hxK ↦
        ((isMaxOn_iff.mp hmax x hxK).trans_lt hb.1).not_ge hx2.1
      have hE₁_or := hE₁_pre.subset_or_subset (isOpen_sphericalRing _ _ _)
        (isOpen_sphericalRing _ _ _) hV_disj (hfE_collar hE₁_sub hE₁_disj)
      have hE₂_or := hE₂_pre.subset_or_subset (isOpen_sphericalRing _ _ _)
        (isOpen_sphericalRing _ _ _) hV_disj (hfE_collar hE₂_sub hE₂_disj)
      let M_mid : Set (EuclideanSpace ℝ (Fin n)) := closedBall x₀ b \ ball x₀ a
      have hM_sub : M_mid ⊆ R₁ := fun x ⟨hx1, hx2⟩ ↦ mem_sphericalRing_iff_norm.mpr
        ⟨ha.1.trans_le (dist_eq_norm x x₀ ▸ not_lt.mp (mem_ball.not.mp hx2)),
         (dist_eq_norm x x₀ ▸ mem_closedBall.mp hx1).trans_lt hb.2⟩
      have hC_closed : IsClosed (f '' M_mid) :=
        (((isCompact_closedBall x₀ b).diff isOpen_ball).image_of_continuousOn
          (hcf.mono hM_sub)).isClosed
      have hC_sub : f '' M_mid ⊆ R₂ := (hbij.mapsTo.mono_left hM_sub).image_subset
      have hcov : ∀ y ∈ R₂, y ∉ f '' E₁ → y ∉ f '' E₂ → y ∈ f '' M_mid := fun y hy h1 h2 ↦ by
        obtain ⟨x, hxR, rfl⟩ := hbij.surjOn hy
        rcases mem_sphericalRing_iff_norm.mp hxR with ⟨hxr1, hxr2⟩
        have hxa : a ≤ ‖x - x₀‖ := by
          by_contra hlt; exact h1 ⟨x, ⟨hxr1, (not_le.mp hlt).le⟩, rfl⟩
        have hxb : ‖x - x₀‖ ≤ b := by
          by_contra hgt; exact h2 ⟨x, ⟨(not_le.mp hgt).le, hxr2⟩, rfl⟩
        exact ⟨x, ⟨mem_closedBall.mpr (dist_eq_norm x x₀ ▸ hxb),
          mem_ball.not.mpr (dist_eq_norm x x₀ ▸ not_lt.mpr hxa)⟩, rfl⟩
      have hnot_both_in : ¬ (f '' E₁ ⊆ V_in ∧ f '' E₂ ⊆ V_in) := fun ⟨h1, h2⟩ ↦
        not_sphericalRing_subset_closed hn_pos hC_closed hC_sub
          (by linarith [hs₁, hε.2] : 0 < s₂ - ε) (by linarith [hε.1] : s₂ - ε < s₂) (.inr rfl)
          fun y hy ↦ hcov y (mem_sphericalRing_iff_norm.mpr
            ⟨by linarith [(mem_sphericalRing_iff_norm.mp hy).1, hε.2],
             (mem_sphericalRing_iff_norm.mp hy).2⟩)
            (fun hy1 ↦ disjoint_left.mp hV_disj (h1 hy1) hy)
            (fun hy2 ↦ disjoint_left.mp hV_disj (h2 hy2) hy)
      have hnot_both_out : ¬ (f '' E₁ ⊆ V_out ∧ f '' E₂ ⊆ V_out) := fun ⟨h1, h2⟩ ↦
        not_sphericalRing_subset_closed hn_pos hC_closed hC_sub hs₁
          (by linarith [hε.1] : s₁ < s₁ + ε) (.inl rfl)
          fun y hy ↦ hcov y (mem_sphericalRing_iff_norm.mpr
            ⟨(mem_sphericalRing_iff_norm.mp hy).1,
             by linarith [(mem_sphericalRing_iff_norm.mp hy).2, hε.2]⟩)
            (fun hy1 ↦ disjoint_right.mp hV_disj (h1 hy1) hy)
            (fun hy2 ↦ disjoint_right.mp hV_disj (h2 hy2) hy)
      have hSa_E₁ : sphere x₀ a ⊆ E₁ := fun x hx ↦
        ⟨dist_eq_norm x x₀ ▸ (mem_sphere.mp hx).symm ▸ ha.1,
         dist_eq_norm x x₀ ▸ (mem_sphere.mp hx).le⟩
      have hSb_E₂ : sphere x₀ b ⊆ E₂ := fun x hx ↦
        ⟨dist_eq_norm x x₀ ▸ (mem_sphere.mp hx).ge,
         dist_eq_norm x x₀ ▸ (mem_sphere.mp hx).symm ▸ hb.2⟩
      have hRab_sub : sphericalRing a b x₀ ⊆ R₁ := fun x hx ↦
        mem_sphericalRing_iff_norm.mpr
          ⟨ha.1.trans (mem_sphericalRing_iff_norm.mp hx).1,
           (mem_sphericalRing_iff_norm.mp hx).2.trans hb.2⟩
      let Γab := connectingCurves (sphere x₀ a) (sphere x₀ b) (sphericalRing a b x₀)
      have hsupp : IsCurveFamilySupportedIn R₁ Γab :=
        isCurveFamilySupportedIn_connectingCurves (hSa_E₁.trans hE₁_sub)
          (hSb_E₂.trans hE₂_sub) hRab_sub
      have hpush_eq := conformalModulusExt_pushforward_connectingCurves hbij hcf hcg
        (hSa_E₁.trans hE₁_sub) (hSb_E₂.trans hE₂_sub) hRab_sub
      have hfRab_R₂ : f '' sphericalRing a b x₀ ⊆ R₂ :=
        (hbij.mapsTo.mono_left hRab_sub).image_subset
      have hmod_push_le : conformalModulusExt n (pushforwardCurveFamily f Γab) ≤
          conformalModulusExt n (connectingCurves (sphere y₀ (s₁ + ε)) (sphere y₀ (s₂ - ε))
            (sphericalRing (s₁ + ε) (s₂ - ε) y₀)) := by
        rw [hpush_eq]
        rcases hE₁_or with h1_in | h1_out <;> rcases hE₂_or with h2_in | h2_out
        · exact absurd ⟨h1_in, h2_in⟩ hnot_both_in
        · exact conformalModulusExt_le_of_minorized (curveFamilyMinorized_collar_separation
            hn_pos hs₁ hε ((image_mono hSa_E₁).trans h1_in)
            ((image_mono hSb_E₂).trans h2_out) hfRab_R₂)
        · rw [conformalModulusExt_connectingCurves_symm]
          exact conformalModulusExt_le_of_minorized (curveFamilyMinorized_collar_separation
            hn_pos hs₁ hε ((image_mono hSb_E₂).trans h2_in)
            ((image_mono hSa_E₁).trans h1_out) hfRab_R₂)
        · exact absurd ⟨h1_out, h2_out⟩ hnot_both_out
      have hqc := (hmod Γab hsupp).1.trans (mul_le_mul_right hmod_push_le (ENNReal.ofReal K))
      have hs1e : 0 < s₁ + ε := add_pos hs₁ hε.1
      have hs2e : s₁ + ε < s₂ - ε := by linarith [hε.2]
      rw [conformalModulusExt_sphericalRing hn x₀ ha_pos hab,
        conformalModulusExt_sphericalRing hn y₀ hs1e hs2e,
        ← ENNReal.ofReal_mul (zero_le_one.trans hK1)] at hqc
      have hlog_ba : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha_pos).mpr hab)
      have hlog_se : 0 < Real.log ((s₂ - ε) / (s₁ + ε)) :=
        Real.log_pos ((one_lt_div hs1e).mpr hs2e)
      have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans hK1)
        (div_nonneg (unitSphereArea_nonneg n) (pow_nonneg hlog_se.le _)))).mp hqc
      have hω : 0 < unitSphereArea n := unitSphereArea_pos hn_pos
      rw [div_pow]
      rw [div_le_iff₀ (pow_pos hlog_ba _)]
      have hclear : unitSphereArea n * Real.log ((s₂ - ε) / (s₁ + ε)) ^ (n - 1) ≤
          unitSphereArea n * (K * Real.log (b / a) ^ (n - 1)) := by
        have h1 : unitSphereArea n / Real.log (b / a) ^ (n - 1) ≤
            (K * unitSphereArea n) / Real.log ((s₂ - ε) / (s₁ + ε)) ^ (n - 1) := by
          simpa [mul_div_assoc] using hreal
        have h2 := (div_le_div_iff₀ (pow_pos hlog_ba _) (pow_pos hlog_se _)).mp h1
        linarith
      exact le_of_mul_le_mul_left hclear hω
    let a : ℕ → ℝ := fun k ↦ r₁ + (m₀ - r₁) / ((k : ℝ) + 2)
    let b : ℕ → ℝ := fun k ↦ r₂ + (M₀ - r₂) / ((k : ℝ) + 2)
    have ha_mem : ∀ k, a k ∈ Ioo r₁ m₀ := fun k ↦ by
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hd : 0 < (m₀ - r₁) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hm₀_gt) (by linarith)
      have hlt : (m₀ - r₁) / ((k : ℝ) + 2) < m₀ - r₁ := div_lt_self (sub_pos.mpr hm₀_gt) hk
      exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    have hb_mem : ∀ k, b k ∈ Ioo M₀ r₂ := fun k ↦ by
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hd : 0 < (r₂ - M₀) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hM₀_lt) (by linarith)
      have hlt : (r₂ - M₀) / ((k : ℝ) + 2) < r₂ - M₀ := div_lt_self (sub_pos.mpr hM₀_lt) hk
      have heq : b k = r₂ - (r₂ - M₀) / ((k : ℝ) + 2) := by dsimp [b]; ring
      exact ⟨by linarith, by linarith⟩
    have hlog_ne : Real.log (r₂ / r₁) ≠ 0 := (Real.log_pos ((one_lt_div hr₁).mpr hr)).ne'
    have hba : Tendsto (fun k ↦ b k / a k) atTop (𝓝 (r₂ / r₁)) :=
      (tendsto_add_div_natCast_add_two r₂ (M₀ - r₂)).div
        (tendsto_add_div_natCast_add_two r₁ (m₀ - r₁)) hr₁.ne'
    have hlog : Tendsto (fun k ↦ Real.log (b k / a k)) atTop (𝓝 (Real.log (r₂ / r₁))) :=
      (Real.continuousAt_log (div_pos (hr₁.trans hr) hr₁).ne').tendsto.comp hba
    have htend : Tendsto
        (fun k ↦ (Real.log ((s₂ - ε) / (s₁ + ε)) / Real.log (b k / a k)) ^ (n - 1))
        atTop (𝓝 ((Real.log ((s₂ - ε) / (s₁ + ε)) / Real.log (r₂ / r₁)) ^ (n - 1))) :=
      (tendsto_const_nhds.div hlog hlog_ne).pow (n - 1)
    exact le_of_tendsto' htend fun k ↦ hab_bound (a k) (ha_mem k) (b k) (hb_mem k)
  let ε : ℕ → ℝ := fun k ↦ 0 + ((s₂ - s₁) / 2) / ((k : ℝ) + 2)
  have hε_mem : ∀ k, ε k ∈ Ioo 0 ((s₂ - s₁) / 2) := fun k ↦ by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hhalf : 0 < (s₂ - s₁) / 2 := half_pos (sub_pos.mpr hs)
    exact ⟨by dsimp [ε]; positivity, by dsimp [ε]; linarith [div_lt_self hhalf hk]⟩
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_add_div_natCast_add_two 0 ((s₂ - s₁) / 2)
  have hs_div : Tendsto (fun k ↦ (s₂ - ε k) / (s₁ + ε k)) atTop (𝓝 (s₂ / s₁)) :=
    (by simpa using tendsto_const_nhds.sub hε_tend : Tendsto _ atTop (𝓝 s₂)).div
      (by simpa using tendsto_const_nhds.add hε_tend : Tendsto _ atTop (𝓝 s₁)) hs₁.ne'
  have hs_log : Tendsto (fun k ↦ Real.log ((s₂ - ε k) / (s₁ + ε k))) atTop
      (𝓝 (Real.log (s₂ / s₁))) :=
    (Real.continuousAt_log (div_pos (hs₁.trans hs) hs₁).ne').tendsto.comp hs_div
  have htend2 : Tendsto
      (fun k ↦ (Real.log ((s₂ - ε k) / (s₁ + ε k)) / Real.log (r₂ / r₁)) ^ (n - 1))
      atTop (𝓝 ((Real.log (s₂ / s₁) / Real.log (r₂ / r₁)) ^ (n - 1))) :=
    (hs_log.div_const (Real.log (r₂ / r₁))).pow (n - 1)
  exact le_of_tendsto' htend2 fun k ↦ hstep_eps (ε k) (hε_mem k)

/-- Intrinsic Grötzsch–Teichmüller lower dilatation bound for spherical rings: for $n \ge 2$,
$0 < r_1 < r_2$, $0 < s_1 < s_2$, and any $K$-quasiconformal mapping $f$ of
$R(r_1, r_2, x_0)$ onto $R(s_1, s_2, y_0)$,
$K^{-1} \le (\log(s_2 / s_1) / \log(r_2 / r_1))^{n - 1}$. -/
theorem inv_le_pow_log_div_of_isQuasiconformalMapOn_sphericalRing {n : ℕ} (hn : 2 ≤ n)
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ s₁ s₂ K : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsQuasiconformalMapOn K f (sphericalRing r₁ r₂ x₀) (sphericalRing s₁ s₂ y₀)) :
    K⁻¹ ≤ (Real.log (s₂ / s₁) / Real.log (r₂ / r₁)) ^ (n - 1) := by
  have hK_pos : 0 < K := zero_lt_one.trans_le (isQuasiconformalMapOn_iff.mp hf).1
  have hinv := pow_log_div_le_of_isQuasiconformalMapOn_sphericalRing hn hs₁ hs hr₁ hr hf.invFunOn
  have hlog_r : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr)
  have hlog_s : 0 < Real.log (s₂ / s₁) := Real.log_pos ((one_lt_div hs₁).mpr hs)
  have hpow_pos : 0 < (Real.log (s₂ / s₁) / Real.log (r₂ / r₁)) ^ (n - 1) :=
    pow_pos (div_pos hlog_s hlog_r) _
  have heq : (Real.log (r₂ / r₁) / Real.log (s₂ / s₁)) ^ (n - 1) =
      ((Real.log (s₂ / s₁) / Real.log (r₂ / r₁)) ^ (n - 1))⁻¹ := by
    rw [← inv_pow, inv_div]
  exact (inv_le_comm₀ hK_pos hpow_pos).mpr (heq ▸ hinv)

/-- Intrinsic two-sided Grötzsch–Teichmüller annulus dilatation inequality for $K$-quasiconformal
mappings between open spherical rings in $\mathbb{R}^n$ ($n \ge 2$). -/
theorem annulus_dilatation_bounds_of_isQuasiconformalMapOn {n : ℕ} (hn : 2 ≤ n)
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ s₁ s₂ K : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsQuasiconformalMapOn K f (sphericalRing r₁ r₂ x₀) (sphericalRing s₁ s₂ y₀)) :
    K⁻¹ ≤ (Real.log (s₂ / s₁) / Real.log (r₂ / r₁)) ^ (n - 1) ∧
      (Real.log (s₂ / s₁) / Real.log (r₂ / r₁)) ^ (n - 1) ≤ K :=
  ⟨inv_le_pow_log_div_of_isQuasiconformalMapOn_sphericalRing hn hr₁ hr hs₁ hs hf,
    pow_log_div_le_of_isQuasiconformalMapOn_sphericalRing hn hr₁ hr hs₁ hs hf⟩

/-- Higher-dimensional Schottky conformal rigidity: for $n \ge 2$, $x_0, y_0 \in \mathbb{R}^n$,
$0 < r_1 < r_2$, and $0 < s_1 < s_2$, there exists a $1$-quasiconformal mapping of
$R(r_1, r_2, x_0)$ onto $R(s_1, s_2, y_0)$ if and only if $r_2 / r_1 = s_2 / s_1$. -/
theorem exists_isQuasiconformalMapOn_one_sphericalRing_iff {n : ℕ} (hn : 2 ≤ n)
    {x₀ y₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ s₁ s₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hs₁ : 0 < s₁) (hs : s₁ < s₂) :
    (∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsQuasiconformalMapOn 1 f (sphericalRing r₁ r₂ x₀) (sphericalRing s₁ s₂ y₀)) ↔
      r₂ / r₁ = s₂ / s₁ := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hlow, hupp⟩ := annulus_dilatation_bounds_of_isQuasiconformalMapOn hn hr₁ hr hs₁ hs hf
    rw [inv_one] at hlow
    have hpow_eq : (Real.log (s₂ / s₁) / Real.log (r₂ / r₁)) ^ (n - 1) = 1 :=
      le_antisymm hupp hlow
    have hlog_r : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr)
    have hlog_s : 0 < Real.log (s₂ / s₁) := Real.log_pos ((one_lt_div hs₁).mpr hs)
    have hdiv_eq : Real.log (s₂ / s₁) / Real.log (r₂ / r₁) = 1 :=
      (pow_eq_one_iff_of_nonneg (div_nonneg hlog_s.le hlog_r.le) (by omega)).mp hpow_eq
    have hlog_eq : Real.log (r₂ / r₁) = Real.log (s₂ / s₁) :=
      ((div_eq_one_iff_eq hlog_r.ne').mp hdiv_eq).symm
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos (hr₁.trans hr) hr₁))
      (Set.mem_Ioi.mpr (div_pos (hs₁.trans hs) hs₁)) hlog_eq
  · intro hratio
    have hn_pos : 0 < n := Nat.zero_lt_two.trans_le hn
    let c : ℝ := s₁ / r₁
    have hc_pos : 0 < c := div_pos hs₁ hr₁
    have hc_r1 : c * r₁ = s₁ := div_mul_cancel₀ s₁ hr₁.ne'
    have hc_r2 : c * r₂ = s₂ := by
      have h1 : s₂ = r₂ / r₁ * s₁ := by rw [hratio, div_mul_cancel₀ _ hs₁.ne']
      rw [h1]; dsimp [c]; ring
    let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      (fun z ↦ (y₀ - c • x₀) + c • LinearIsometryEquiv.refl ℝ _ z)
    have himg : f '' sphericalRing r₁ r₂ x₀ = sphericalRing s₁ s₂ y₀ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        rcases mem_sphericalRing_iff_norm.mp hx with ⟨hx1, hx2⟩
        have hsub : f x - y₀ = c • (x - x₀) := by dsimp [f]; rw [smul_sub]; abel
        rw [mem_sphericalRing_iff_norm, hsub, norm_smul, Real.norm_of_nonneg hc_pos.le]
        exact ⟨by nlinarith [hc_r1], by nlinarith [hc_r2]⟩
      · intro hy
        rcases mem_sphericalRing_iff_norm.mp hy with ⟨hy1, hy2⟩
        let x := x₀ + c⁻¹ • (y - y₀)
        have hx : x ∈ sphericalRing r₁ r₂ x₀ := by
          rw [mem_sphericalRing_iff_norm]
          have hsub : x - x₀ = c⁻¹ • (y - y₀) := add_sub_cancel_left _ _
          rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
          exact ⟨(lt_inv_mul_iff₀ hc_pos).mpr (by linarith [hc_r1]),
            (inv_mul_lt_iff₀ hc_pos).mpr (by linarith [hc_r2])⟩
        refine ⟨x, hx, ?_⟩
        dsimp [f, x]
        rw [smul_add, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
        abel
    refine ⟨f, himg ▸ isQuasiconformalMapOn_similarity_image hn_pos (y₀ - c • x₀) hc_pos.ne'
      (LinearIsometryEquiv.refl ℝ _) (isOpen_sphericalRing r₁ r₂ x₀)⟩

end AnnulusDilatationAndRigidity

end MeasureTheory
