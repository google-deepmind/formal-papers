module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovEntropy
public import PaperLib.Analysis.PDE.ScalarLaxOleinik.FiniteMinInterfaces

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Minimum Hopf–Lax Smooth Convex Entropy Inequality

Proves that any finite-minimum Hopf–Lax profile
$$u_S(t, x) = (f^*)'\!\left(\frac{x - y_{i^*(t, x)}}{t}\right)$$
for a uniformly strictly convex superlinear $C^2$ flux $f$ ($f'' > 0$ everywhere) satisfies every
smooth convex entropy inequality on $(0, \infty) \times \mathbb{R}$.

## Main declarations

* `TauCeti.PDE.finiteMinSol_smooth_entropy_ineq`: smooth convex entropy inequality for
  `finiteMinSol` via Lipschitz dividing interfaces, moving-boundary Leibniz differentiation, and
  block-telescoping Rankine–Hugoniot cancellation.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

/-! ### Section 1: Smooth Convex Entropy Inequality for `finiteMinSol` -/

section SmoothEntropy

/-- **Smooth convex entropy inequality for `finiteMinSol`**: for any $C^2$ superlinear flux `f`
with `f'' > 0` everywhere, any strictly increasing `y : Fin (n + 1) → ℝ`, any `c : Fin (n + 1) → ℝ`,
any $C^2$ convex entropy pair `(η, q)`, and any non-negative `φ ∈ C_c^∞((0, ∞) × ℝ)`,
`0 ≤ ∫_{(0, ∞) × ℝ} (η(u_S) ∂_t φ + q(u_S) ∂_x φ)`. -/
theorem finiteMinSol_smooth_entropy_ineq {n : ℕ} {f η q : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf'' : ∀ u, 0 < deriv (deriv f) u)
    (hTop : Tendsto (deriv f) atTop atTop) (hBot : Tendsto (deriv f) atBot atBot)
    {y : Fin (n + 1) → ℝ} (hy : StrictMono y) (c : Fin (n + 1) → ℝ)
    (hη : ContDiff ℝ 2 η) (hη'' : ∀ u, 0 ≤ deriv (deriv η) u)
    (hq : ContDiff ℝ 1 q) (hcompat : ∀ u, deriv q u = deriv η u * deriv f u)
    {φ : ℝ × ℝ → ℝ} (hφ : IsNonnegSmoothCompactTestOn (Ioi (0 : ℝ) ×ˢ univ) φ) :
    0 ≤ ∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (η (finiteMinSol (scalarLegendre f) y c p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
        q (finiteMinSol (scalarLegendre f) y c p.1 p.2) * deriv (fun z ↦ φ (p.1, z)) p.2) := by
  let L := scalarLegendre f
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfc : StrictConvexOn ℝ univ f :=
    (strictMono_of_deriv_pos hf'').strictConvexOn_univ_of_deriv hf.continuous
  have hL1 : ContDiff ℝ 1 L := contDiff_scalarLegendre hf1 hfc hTop hBot
  have hg1 : ContDiff ℝ 1 (scalarFluxDerivInv f) := contDiff_scalarFluxDerivInv hf hf'' hTop hBot
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.isSmoothCompactTestOn.contDiff.of_le (by simp)
  have hts_comp : IsCompact (tsupport φ) := hφ.isSmoothCompactTestOn.hasCompactSupport.isCompact
  have hts_sub : tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ univ := hφ.isSmoothCompactTestOn.tsupport_subset
  by_cases hts_empty : tsupport φ = ∅
  · have hφ0 : ∀ p, φ p = 0 := fun p ↦ eq_zero_of_notMem_tsupport (by simp [hts_empty])
    have hdt0 : ∀ p : ℝ × ℝ, deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := fun p ↦ by
      simp [show (fun s ↦ φ (s, p.2)) = 0 from funext fun _ ↦ hφ0 _]
    have hdx0 : ∀ p : ℝ × ℝ, deriv (fun z ↦ φ (p.1, z)) p.2 = 0 := fun p ↦ by
      simp [show (fun z ↦ φ (p.1, z)) = 0 from funext fun _ ↦ hφ0 _]
    simp [hdt0, hdx0]
  have hts_ne : (tsupport φ).Nonempty := ne_empty_iff_nonempty.mp hts_empty
  obtain ⟨p_min, hp_min, hp_min_le⟩ := hts_comp.exists_isMinOn hts_ne continuous_fst.continuousOn
  obtain ⟨p_max, hp_max, hp_max_ge⟩ := hts_comp.exists_isMaxOn hts_ne continuous_fst.continuousOn
  obtain ⟨Rφ, hRφ⟩ := hts_comp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let t₁ : ℝ := p_min.1 / 2
  let t₂ : ℝ := p_max.1 + 1
  have ht₁ : 0 < t₁ := half_pos (hts_sub hp_min).1
  have ht12 : t₁ < t₂ := by
    have hle : p_min.1 ≤ p_max.1 := hp_min_le hp_max
    have hpos : 0 < p_min.1 := (hts_sub hp_min).1
    dsimp only [t₁, t₂]; linarith
  let xk : Fin n → ℝ → ℝ := finiteMinInterface hf1 hfc hTop hBot hy c
  have hlip_all : ∀ k : Fin n, ∃ Ck : NNReal, LipschitzOnWith Ck (xk k) (Icc t₁ t₂) := fun k ↦
    finiteMinInterface_lipschitzOn hf1 hfc hTop hBot hy c k ht₁ ht12.le
  choose Ck hCk using hlip_all
  have hxk_cont : ∀ k : Fin n, ContinuousOn (xk k) (Icc t₁ t₂) := fun k ↦ (hCk k).continuousOn
  have hex_Rk : ∀ k : Fin n, ∃ Rk : ℝ, ∀ t ∈ Icc t₁ t₂, |xk k t| ≤ Rk := fun k ↦
    isCompact_Icc.exists_bound_of_continuousOn (hxk_cont k)
  choose Rk hRk using hex_Rk
  let K : ℝ := max Rφ 0 + (Finset.univ.sum fun k : Fin n ↦ max (Rk k) 0) + 2
  have hsum_nn : 0 ≤ Finset.univ.sum fun k : Fin n ↦ max (Rk k) 0 :=
    Finset.sum_nonneg fun k _ ↦ le_max_right _ _
  have hK_pos : 0 < K := by dsimp only [K]; linarith [le_max_right Rφ 0]
  have hxk_lt_K : ∀ k : Fin n, ∀ t ∈ Icc t₁ t₂, |xk k t| < K := fun k t ht ↦ by
    have h1 : |xk k t| ≤ max (Rk k) 0 := (hRk k t ht).trans (le_max_left _ _)
    have h2 : max (Rk k) 0 ≤ Finset.univ.sum fun j : Fin n ↦ max (Rk j) 0 :=
      Finset.single_le_sum (f := fun j : Fin n ↦ max (Rk j) 0)
        (fun j _ ↦ le_max_right _ _) (Finset.mem_univ k)
    dsimp only [K]; linarith [le_max_right Rφ 0]
  have hφ_supp : tsupport φ ⊆ Ioo t₁ t₂ ×ˢ Ioo (-K) K := fun p hp ↦ by
    have h1 : p_min.1 ≤ p.1 := hp_min_le hp
    have h2 : p.1 ≤ p_max.1 := hp_max_ge hp
    have h3 : |p.2| ≤ Rφ := by
      have hm := hRφ hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs] at hm
      exact (le_max_right _ _).trans hm
    have hK_gt : Rφ < K := by dsimp only [K]; linarith [le_max_left Rφ 0]
    have hpos : 0 < p_min.1 := (hts_sub hp_min).1
    refine ⟨⟨by dsimp only [t₁]; linarith, by dsimp only [t₂]; linarith⟩,
      ⟨by linarith [(abs_le.mp h3).1], by linarith [(abs_le.mp h3).2]⟩⟩
  have hφ_zero_bdry : ∀ t ∈ Icc t₁ t₂, φ (t, -K) = 0 ∧ φ (t, K) = 0 := fun t _ ↦
    ⟨eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl (-K) (hφ_supp hm).2.1,
     eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl K (hφ_supp hm).2.2⟩
  have hφ_zero_t : ∀ x : ℝ, φ (t₁, x) = 0 ∧ φ (t₂, x) = 0 := fun x ↦
    ⟨eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl t₁ (hφ_supp hm).1.1,
     eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl t₂ (hφ_supp hm).1.2⟩
  have hdt_c_all : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) :=
      funext (deriv_fst_eq_fderiv hφ1)
    rw [heq]; fun_prop
  have hdx_c_all : Continuous (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (fun w ↦ φ (p.1, w)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) :=
      funext (deriv_snd_eq_fderiv hφ1)
    rw [heq]; fun_prop
  have hderiv_zero_out : ∀ p : ℝ × ℝ, p ∉ tsupport φ →
      deriv (fun s ↦ φ (s, p.2)) p.1 = 0 ∧ deriv (fun w ↦ φ (p.1, w)) p.2 = 0 := fun p hnot ↦ by
    have hfd0 := fderiv_eq_zero_of_notMem_tsupport hnot
    exact ⟨by rw [deriv_fst_eq_fderiv hφ1 p, hfd0]; simp,
      by rw [deriv_snd_eq_fderiv hφ1 p, hfd0]; simp⟩
  -- Boundary curves `z 0 = -K`, `z (k + 1) = x_k`, `z (n + 1) = K`.
  let z : Fin (n + 2) → ℝ → ℝ := fun idx t ↦
    if h0 : idx.val = 0 then -K
    else if hN : idx.val = n + 1 then K
    else xk ⟨idx.val - 1, by omega⟩ t
  have hz_zero : ∀ t, z 0 t = -K := fun t ↦ by simp [z]
  have hz_last : ∀ t, z (Fin.last (n + 1)) t = K := fun t ↦ by simp [z]
  have hz_mid : ∀ k : Fin n, z ⟨k.val + 1, by omega⟩ = xk k := fun k ↦ by
    ext s; dsimp only [z]
    simp only [show k.val + 1 ≠ 0 by omega, show k.val + 1 ≠ n + 1 by omega, ↓reduceDIte]
    congr 1
  have hz_mono : ∀ t ∈ Icc t₁ t₂, ∀ {a b : Fin (n + 2)}, a ≤ b → z a t ≤ z b t := by
    intro t ht a b hab
    have ht_pos : 0 < t := ht₁.trans_le ht.1
    rw [Fin.le_def] at hab
    dsimp only [z]
    split_ifs with ha0 haN hb0 hbN hb0' hbN'
    · exact le_rfl
    · linarith
    · linarith [(abs_lt.mp (hxk_lt_K ⟨b.val - 1, by omega⟩ t ht)).1]
    · omega
    · exact le_rfl
    · omega
    · omega
    · linarith [(abs_lt.mp (hxk_lt_K ⟨a.val - 1, by omega⟩ t ht)).2]
    · exact finiteMinInterface_mono hf1 hfc hTop hBot hy c ht_pos (by
        rw [Fin.le_def]; dsimp only; omega)
  have hz_mem : ∀ t ∈ Icc t₁ t₂, ∀ idx : Fin (n + 2), z idx t ∈ Icc (-K) K := fun t ht idx ↦
    ⟨(hz_zero t).symm.trans_le (hz_mono t ht (Fin.zero_le idx)),
     (hz_mono t ht (Fin.le_last idx)).trans_eq (hz_last t)⟩
  -- Each branch `v_i(t, x) = g((x - y_i)/t)` is $C^1$ on `(0, ∞) × ℝ` and solves the PDE.
  have hv_cd : ∀ i : Fin (n + 1),
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ finiteMinBranchVel L y i p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
    intro i
    have heq : (fun p : ℝ × ℝ ↦ finiteMinBranchVel L y i p.1 p.2) =
        fun p ↦ scalarFluxDerivInv f ((p.2 - y i) / p.1) := funext fun p ↦ by
      rw [finiteMinBranchVel_apply, deriv_scalarLegendre hf1 hfc hTop hBot]
    rw [heq]
    refine hg1.comp_contDiffOn (ContDiffOn.div (contDiffOn_snd.sub contDiffOn_const)
      contDiffOn_fst fun p hp ↦ hp.1.ne')
  have hv_pde : ∀ (i : Fin (n + 1)) (t : ℝ) (ht : 0 < t) (x : ℝ),
      deriv (fun s ↦ η (finiteMinBranchVel L y i s x)) t +
        deriv (fun w ↦ q (finiteMinBranchVel L y i t w)) x = 0 := by
    intro i t ht x
    have hv_eq : ∀ s w, finiteMinBranchVel L y i s w = scalarFluxDerivInv f ((w - y i) / s) :=
      fun s w ↦ by rw [finiteMinBranchVel_apply, deriv_scalarLegendre hf1 hfc hTop hBot]
    have hg_d := hasDerivAt_scalarFluxDerivInv hf hf'' hTop hBot ((x - y i) / t)
    have hvt : HasDerivAt (fun s ↦ finiteMinBranchVel L y i s x)
        ((deriv (deriv f) (scalarFluxDerivInv f ((x - y i) / t)))⁻¹ * (-(x - y i) / t ^ 2)) t := by
      simp_rw [hv_eq]
      have hin : HasDerivAt (fun s ↦ (x - y i) / s) (-(x - y i) / t ^ 2) t := by
        convert (hasDerivAt_inv ht.ne').const_mul (x - y i) using 1
        · ext s; ring
        · ring
      exact hg_d.comp t hin
    have hvx : HasDerivAt (fun w ↦ finiteMinBranchVel L y i t w)
        ((deriv (deriv f) (scalarFluxDerivInv f ((x - y i) / t)))⁻¹ * (1 / t)) x := by
      simp_rw [hv_eq]
      exact hg_d.comp x (((hasDerivAt_id x).sub_const (y i)).div_const t)
    have hηt : HasDerivAt (fun s ↦ η (finiteMinBranchVel L y i s x))
        (deriv η (finiteMinBranchVel L y i t x) *
          ((deriv (deriv f) (scalarFluxDerivInv f ((x - y i) / t)))⁻¹ * (-(x - y i) / t ^ 2))) t :=
      (hη1.differentiable one_ne_zero _).hasDerivAt.comp t hvt
    have hqx : HasDerivAt (fun w ↦ q (finiteMinBranchVel L y i t w))
        (deriv q (finiteMinBranchVel L y i t x) *
          ((deriv (deriv f) (scalarFluxDerivInv f ((x - y i) / t)))⁻¹ * (1 / t))) x :=
      (hq.differentiable one_ne_zero _).hasDerivAt.comp x hvx
    rw [hηt.deriv, hqx.deriv, hcompat]
    have hvf : deriv f (finiteMinBranchVel L y i t x) = (x - y i) / t := by
      rw [hv_eq, deriv_scalarFluxDerivInv hf1 hTop hBot]
    rw [hvf]
    have htne : t ≠ 0 := ht.ne'
    field_simp; ring
  -- Define `E_i(t) = ∫_{z_i(t)}^{z_{i+1}(t)} η(v_i(t, x)) φ(t, x) dx` and `Esum(t) = ∑_i E_i(t)`.
  let G : Fin (n + 1) → ℝ × ℝ → ℝ := fun i p ↦ η (finiteMinBranchVel L y i p.1 p.2) * φ p
  have hG_cd : ∀ i : Fin (n + 1), ContDiffOn ℝ 1 (G i) (Ioi (0 : ℝ) ×ˢ univ) := fun i ↦
    (hη1.comp_contDiffOn (hv_cd i)).mul hφ1.contDiffOn
  let E : Fin (n + 1) → ℝ → ℝ := fun i t ↦ ∫ x in z i.castSucc t..z i.succ t, G i (t, x)
  have hz_lip : ∀ idx : Fin (n + 2), ∃ Cz : NNReal, LipschitzOnWith Cz (z idx) (Icc t₁ t₂) := by
    intro idx
    dsimp only [z]
    split_ifs with h0 hN
    · exact ⟨0, (LipschitzWith.const (-K)).lipschitzOnWith⟩
    · exact ⟨0, (LipschitzWith.const K).lipschitzOnWith⟩
    · exact ⟨Ck ⟨idx.val - 1, by omega⟩, hCk ⟨idx.val - 1, by omega⟩⟩
  choose Cz hCz using hz_lip
  -- Each `E i` is Lipschitz on `Icc t₁ t₂`, hence `AbsolutelyContinuousOnInterval (E i) t₁ t₂`.
  have hE_ac : ∀ i : Fin (n + 1), AbsolutelyContinuousOnInterval (E i) t₁ t₂ := by
    intro i
    let Kbox : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc (-K) K
    have hKbox_comp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
    have hKbox_sub : Kbox ⊆ Ioi (0 : ℝ) ×ˢ univ := fun p hp ↦ ⟨ht₁.trans_le hp.1.1, trivial⟩
    obtain ⟨MG, hMG⟩ := hKbox_comp.exists_bound_of_continuousOn
      ((hG_cd i).continuousOn.mono hKbox_sub)
    have hfd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (G i) p (1, 0)) Kbox :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        (((hG_cd i).continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_univ) le_rfl).mono
          hKbox_sub)
    obtain ⟨Mdt, hMdt⟩ := hKbox_comp.exists_bound_of_continuousOn hfd_cont
    let Lip : ℝ := (max MG 0) * ((Cz i.succ : ℝ) + (Cz i.castSucc : ℝ)) +
      (2 * K) * (max Mdt 0)
    have hLip_nn : 0 ≤ Lip := by positivity
    have hlip_E : LipschitzOnWith ⟨Lip, hLip_nn⟩ (E i) (Icc t₁ t₂) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      have hs_pos : 0 < s := ht₁.trans_le hs.1
      have ht_pos : 0 < t := ht₁.trans_le ht.1
      have hzi_s := hz_mem s hs i.castSucc
      have hzi'_s := hz_mem s hs i.succ
      have hzi_t := hz_mem t ht i.castSucc
      have hzi'_t := hz_mem t ht i.succ
      have hint : ∀ (τ : ℝ) (hτ : 0 < τ) (a b : ℝ),
          IntervalIntegrable (fun x ↦ G i (τ, x)) volume a b := fun τ hτ a b ↦
        ((hG_cd i).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x _ ↦ ⟨hτ, trivial⟩).intervalIntegrable
      have hsplit : E i s - E i t =
          (∫ x in z i.castSucc s..z i.succ s, (G i (s, x) - G i (t, x))) +
            (∫ x in z i.succ t..z i.succ s, G i (t, x)) -
            (∫ x in z i.castSucc t..z i.castSucc s, G i (t, x)) := by
        dsimp only [E]
        rw [intervalIntegral.integral_sub (hint s hs_pos _ _) (hint t ht_pos _ _)]
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hint t ht_pos (z i.castSucc s) (z i.succ t)) (hint t ht_pos (z i.succ t) (z i.succ s))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hint t ht_pos (z i.castSucc t) (z i.castSucc s))
          (hint t ht_pos (z i.castSucc s) (z i.succ t))
        linarith
      have hterm1 : |∫ x in z i.castSucc s..z i.succ s, (G i (s, x) - G i (t, x))| ≤
          (2 * K) * max Mdt 0 * |s - t| := by
        have hpt : ∀ x ∈ uIoc (z i.castSucc s) (z i.succ s),
            ‖G i (s, x) - G i (t, x)‖ ≤ max Mdt 0 * |s - t| := fun x hx ↦ by
          have hxK : x ∈ Icc (-K) K := by
            have h1 := uIoc_subset_uIcc hx; rw [mem_uIcc] at h1
            rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
            · exact ⟨hzi_s.1.trans a, b.trans hzi'_s.2⟩
            · exact ⟨hzi'_s.1.trans a, b.trans hzi_s.2⟩
          have hGu_d : ∀ τ ∈ Icc t₁ t₂,
              HasDerivAt (fun u ↦ G i (u, x)) (fderiv ℝ (G i) (τ, x) (1, 0)) τ := fun τ hτ ↦ by
            simpa [Function.comp_def] using
              (((hG_cd i).differentiableOn one_ne_zero (τ, x) ⟨ht₁.trans_le hτ.1, trivial⟩
                ).differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
                  ⟨ht₁.trans_le hτ.1, trivial⟩)).hasFDerivAt.comp_hasDerivAt τ
                  ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ x))
          have hbd : ∀ τ ∈ Icc t₁ t₂, ‖deriv (fun u ↦ G i (u, x)) τ‖ ≤ max Mdt 0 := fun τ hτ ↦ by
            rw [(hGu_d τ hτ).deriv]
            exact (hMdt (τ, x) ⟨hτ, hxK⟩).trans (le_max_left _ _)
          simpa [Real.norm_eq_abs] using (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_deriv_le
            (fun τ hτ ↦ (hGu_d τ hτ).differentiableAt) hbd ht hs
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [Real.norm_eq_abs] at hnorm
        have hlen : |z i.succ s - z i.castSucc s| ≤ 2 * K := by
          rw [abs_le]; constructor <;> linarith [hzi_s.1, hzi_s.2, hzi'_s.1, hzi'_s.2]
        calc |∫ x in z i.castSucc s..z i.succ s, (G i (s, x) - G i (t, x))|
            ≤ max Mdt 0 * |s - t| * |z i.succ s - z i.castSucc s| := hnorm
          _ ≤ max Mdt 0 * |s - t| * (2 * K) :=
              mul_le_mul_of_nonneg_left hlen (mul_nonneg (le_max_right _ _) (abs_nonneg _))
          _ = (2 * K) * max Mdt 0 * |s - t| := by ring
      have hterm_bdry : ∀ (idx : Fin (n + 2)), z idx s ∈ Icc (-K) K → z idx t ∈ Icc (-K) K →
          |∫ x in z idx t..z idx s, G i (t, x)| ≤ max MG 0 * (Cz idx : ℝ) * |s - t| := by
        intro idx hzs hzt
        have hpt : ∀ x ∈ uIoc (z idx t) (z idx s), ‖G i (t, x)‖ ≤ max MG 0 := fun x hx ↦ by
          have hxK : x ∈ Icc (-K) K := by
            have h1 := uIoc_subset_uIcc hx; rw [mem_uIcc] at h1
            rcases h1 with ⟨a, b⟩ | ⟨a, b⟩
            · exact ⟨hzt.1.trans a, b.trans hzs.2⟩
            · exact ⟨hzs.1.trans a, b.trans hzt.2⟩
          exact (hMG (t, x) ⟨ht, hxK⟩).trans (le_max_left _ _)
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        rw [Real.norm_eq_abs] at hnorm
        have hdist : |z idx s - z idx t| ≤ (Cz idx : ℝ) * |s - t| := by
          simpa [Real.dist_eq] using (hCz idx).dist_le_mul s hs t ht
        calc |∫ x in z idx t..z idx s, G i (t, x)|
            ≤ max MG 0 * |z idx s - z idx t| := hnorm
          _ ≤ max MG 0 * ((Cz idx : ℝ) * |s - t|) :=
              mul_le_mul_of_nonneg_left hdist (le_max_right _ _)
          _ = max MG 0 * (Cz idx : ℝ) * |s - t| := by ring
      have h2 := hterm_bdry i.succ hzi'_s hzi'_t
      have h3 := hterm_bdry i.castSucc hzi_s hzi_t
      rw [hsplit]
      change |((∫ x in z i.castSucc s..z i.succ s, (G i (s, x) - G i (t, x))) +
        ∫ x in z i.succ t..z i.succ s, G i (t, x)) -
        ∫ x in z i.castSucc t..z i.castSucc s, G i (t, x)| ≤ Lip * |s - t|
      refine ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      dsimp only [Lip]; linarith
    rw [← uIcc_of_le ht12.le] at hlip_E
    exact hlip_E.absolutelyContinuousOnInterval
  -- Almost every `t ∈ Ioo t₁ t₂` is a point of differentiability of all `z idx`.
  have hae_diff : ∀ᵐ t ∂volume,
      t ∈ Ioo t₁ t₂ → ∀ idx : Fin (n + 2), DifferentiableAt ℝ (z idx) t := by
    have hsingle : ∀ idx : Fin (n + 2),
        ∀ᵐ t ∂volume, t ∈ Ioo t₁ t₂ → DifferentiableAt ℝ (z idx) t := fun idx ↦ by
      let clamp : ℝ → ℝ := fun t ↦ max t₁ (min t₂ t)
      have hclamp_mem : ∀ t, clamp t ∈ Icc t₁ t₂ := fun t ↦
        ⟨le_max_left _ _, max_le ht12.le (min_le_left _ _)⟩
      have hclamp_dist : ∀ a b : ℝ, |clamp a - clamp b| ≤ |a - b| := fun a b ↦ by
        dsimp only [clamp]
        have h1 : |max t₁ (min t₂ a) - max t₁ (min t₂ b)| ≤ |min t₂ a - min t₂ b| := by
          rcases le_total t₁ (min t₂ a) with ha | ha <;> rcases le_total t₁ (min t₂ b) with hb | hb
          · simp [max_eq_right ha, max_eq_right hb]
          · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith)]
            exact (by linarith : min t₂ a - t₁ ≤ min t₂ a - min t₂ b).trans (le_abs_self _)
          · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), neg_sub]
            exact (by linarith : min t₂ b - t₁ ≤ min t₂ b - min t₂ a).trans
              (by rw [abs_sub_comm]; exact le_abs_self _)
          · simp [max_eq_left ha, max_eq_left hb]
        have h2 : |min t₂ a - min t₂ b| ≤ |a - b| := by
          rcases le_total t₂ a with ha | ha <;> rcases le_total t₂ b with hb | hb
          · simp [min_eq_left ha, min_eq_left hb]
          · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith)]
            exact (by linarith : t₂ - b ≤ a - b).trans (le_abs_self _)
          · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), neg_sub]
            exact (by linarith : t₂ - a ≤ b - a).trans
              (by rw [abs_sub_comm]; exact le_abs_self _)
          · simp [min_eq_right ha, min_eq_right hb]
        exact h1.trans h2
      have hcomp_lip : LipschitzWith (Cz idx) (fun t ↦ z idx (clamp t)) :=
        LipschitzWith.of_dist_le_mul fun a b ↦
          ((hCz idx).dist_le_mul _ (hclamp_mem a) _ (hclamp_mem b)).trans
            (mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hclamp_dist a b)
              (Cz idx).coe_nonneg)
      filter_upwards [hcomp_lip.ae_differentiableAt_real] with t ht hmem
      refine ht.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with s hs
      simp only [clamp, min_eq_right hs.2.le, max_eq_right hs.1.le]
    filter_upwards [ae_all_iff.mpr hsingle] with t ht hmem idx
    exact ht idx hmem
  -- Pointwise a.e. inequality on `(t₁, t₂)`: `deriv Esum t ≤ ∫_ℝ (η(u_S) ∂_t φ + q(u_S) ∂_x φ)`.
  let Esum : ℝ → ℝ := fun t ↦ Finset.univ.sum fun i : Fin (n + 1) ↦ E i t
  have hEsum_ac : AbsolutelyContinuousOnInterval Esum t₁ t₂ := by
    have : ∀ (s : Finset (Fin (n + 1))),
        AbsolutelyContinuousOnInterval (fun t ↦ s.sum fun i ↦ E i t) t₁ t₂ := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simpa using (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
      | @insert a s' ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hE_ac a).add ih
    exact this Finset.univ
  have hae_ineq : ∀ᵐ t ∂volume, t ∈ Ioo t₁ t₂ →
      deriv Esum t ≤ ∫ x : ℝ,
        (η (finiteMinSol L y c t x) * deriv (fun s ↦ φ (s, x)) t +
          q (finiteMinSol L y c t x) * deriv (fun w ↦ φ (t, w)) x) := by
    filter_upwards [hae_diff] with t hdiff_imp ht
    have hdiff := hdiff_imp ht
    have ht_pos : 0 < t := ht₁.trans ht.1
    have ht_Icc : t ∈ Icc t₁ t₂ := ⟨ht.1.le, ht.2.le⟩
    have hEi_d : ∀ i : Fin (n + 1), HasDerivAt (E i)
        ((G i (t, z i.succ t) * deriv (z i.succ) t -
            G i (t, z i.castSucc t) * deriv (z i.castSucc) t) -
          (q (finiteMinBranchVel L y i t (z i.succ t)) * φ (t, z i.succ t) -
            q (finiteMinBranchVel L y i t (z i.castSucc t)) * φ (t, z i.castSucc t)) +
          ∫ x in z i.castSucc t..z i.succ t,
            (η (finiteMinBranchVel L y i t x) * deriv (fun s ↦ φ (s, x)) t +
              q (finiteMinBranchVel L y i t x) * deriv (fun w ↦ φ (t, w)) x)) t := by
      intro i
      have hleib := hasDerivAt_integral_moving (hG_cd i) ht_pos
        (hdiff i.castSucc).hasDerivAt (hdiff i.succ).hasDerivAt
      have hdt_G : ∀ x : ℝ, deriv (fun s ↦ G i (s, x)) t =
          η (finiteMinBranchVel L y i t x) * deriv (fun s ↦ φ (s, x)) t +
            q (finiteMinBranchVel L y i t x) * deriv (fun w ↦ φ (t, w)) x -
            deriv (fun w ↦ q (finiteMinBranchVel L y i t w) * φ (t, w)) x := fun x ↦ by
        have hηt : HasDerivAt (fun s ↦ η (finiteMinBranchVel L y i s x))
            (deriv (fun s ↦ η (finiteMinBranchVel L y i s x)) t) t := by
          have hd := ((((hη1.comp_contDiffOn (hv_cd i)).differentiableOn one_ne_zero (t, x)
            ⟨ht_pos, trivial⟩).differentiableAt
            ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht_pos, trivial⟩)).hasFDerivAt.comp_hasDerivAt
            t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).differentiableAt.hasDerivAt
          simpa [Function.comp_def] using hd
        have hφt : HasDerivAt (fun s ↦ φ (s, x)) (deriv (fun s ↦ φ (s, x)) t) t := by
          have hd := ((hφ1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).differentiableAt.hasDerivAt
          simpa [Function.comp_def] using hd
        have hqx : HasDerivAt (fun w ↦ q (finiteMinBranchVel L y i t w))
            (deriv (fun w ↦ q (finiteMinBranchVel L y i t w)) x) x := by
          have hd := ((((hq.comp_contDiffOn (hv_cd i)).differentiableOn one_ne_zero (t, x)
            ⟨ht_pos, trivial⟩).differentiableAt
            ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht_pos, trivial⟩)).hasFDerivAt.comp_hasDerivAt
            x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).differentiableAt.hasDerivAt
          simpa [Function.comp_def] using hd
        have hφx : HasDerivAt (fun w ↦ φ (t, w)) (deriv (fun w ↦ φ (t, w)) x) x := by
          have hd := ((hφ1.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).differentiableAt.hasDerivAt
          simpa [Function.comp_def] using hd
        have hG_d : deriv (fun s ↦ η (finiteMinBranchVel L y i s x) * φ (s, x)) t =
            deriv (fun s ↦ η (finiteMinBranchVel L y i s x)) t * φ (t, x) +
              η (finiteMinBranchVel L y i t x) * deriv (fun s ↦ φ (s, x)) t :=
          (hηt.mul hφt).deriv
        have hQ_d : deriv (fun w ↦ q (finiteMinBranchVel L y i t w) * φ (t, w)) x =
            deriv (fun w ↦ q (finiteMinBranchVel L y i t w)) x * φ (t, x) +
              q (finiteMinBranchVel L y i t x) * deriv (fun w ↦ φ (t, w)) x :=
          (hqx.mul hφx).deriv
        have hpde := hv_pde i t ht_pos x
        dsimp only [G]
        rw [hG_d, hQ_d]
        linear_combination φ (t, x) * hpde
      have hcv : Continuous (fun x ↦ finiteMinBranchVel L y i t x) :=
        (hv_cd i).continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨ht_pos, trivial⟩
      have hi_main : IntervalIntegrable (fun x ↦
          η (finiteMinBranchVel L y i t x) * deriv (fun s ↦ φ (s, x)) t +
            q (finiteMinBranchVel L y i t x) * deriv (fun w ↦ φ (t, w)) x)
          volume (z i.castSucc t) (z i.succ t) :=
        (((hη1.continuous.comp hcv).mul
          (hdt_c_all.comp (continuous_const.prodMk continuous_id))).add
          ((hq.continuous.comp hcv).mul
            (hdx_c_all.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      have hcd_q : ContDiff ℝ 1 (fun w ↦ q (finiteMinBranchVel L y i t w) * φ (t, w)) :=
        ((hq.comp_contDiffOn (hv_cd i)).comp_contDiff (contDiff_const.prodMk contDiff_id)
          fun _ ↦ ⟨ht_pos, trivial⟩).mul (hφ1.comp (contDiff_const.prodMk contDiff_id))
      have hi_q : IntervalIntegrable
          (fun x ↦ deriv (fun w ↦ q (finiteMinBranchVel L y i t w) * φ (t, w)) x)
          volume (z i.castSucc t) (z i.succ t) :=
        (hcd_q.continuous_deriv le_rfl).intervalIntegrable _ _
      have hftc : ∫ x in z i.castSucc t..z i.succ t,
          deriv (fun w ↦ q (finiteMinBranchVel L y i t w) * φ (t, w)) x =
          q (finiteMinBranchVel L y i t (z i.succ t)) * φ (t, z i.succ t) -
            q (finiteMinBranchVel L y i t (z i.castSucc t)) * φ (t, z i.castSucc t) :=
        intervalIntegral.integral_deriv_eq_sub
          (fun x _ ↦ hcd_q.differentiable one_ne_zero x) hi_q
      have hint_eq : ∫ x in z i.castSucc t..z i.succ t, deriv (fun s ↦ G i (s, x)) t =
          (∫ x in z i.castSucc t..z i.succ t,
            (η (finiteMinBranchVel L y i t x) * deriv (fun s ↦ φ (s, x)) t +
              q (finiteMinBranchVel L y i t x) * deriv (fun w ↦ φ (t, w)) x)) -
          (q (finiteMinBranchVel L y i t (z i.succ t)) * φ (t, z i.succ t) -
            q (finiteMinBranchVel L y i t (z i.castSucc t)) * φ (t, z i.castSucc t)) := by
        simp_rw [hdt_G]
        rw [intervalIntegral.integral_sub hi_main hi_q, hftc]
      rw [hint_eq] at hleib
      convert hleib using 1; ring
    have hEsum_d : HasDerivAt Esum
        (Finset.univ.sum fun i : Fin (n + 1) ↦
          ((G i (t, z i.succ t) * deriv (z i.succ) t -
              G i (t, z i.castSucc t) * deriv (z i.castSucc) t) -
            (q (finiteMinBranchVel L y i t (z i.succ t)) * φ (t, z i.succ t) -
              q (finiteMinBranchVel L y i t (z i.castSucc t)) * φ (t, z i.castSucc t)) +
            ∫ x in z i.castSucc t..z i.succ t,
              (η (finiteMinBranchVel L y i t x) * deriv (fun s ↦ φ (s, x)) t +
                q (finiteMinBranchVel L y i t x) * deriv (fun w ↦ φ (t, w)) x))) t :=
      HasDerivAt.fun_sum fun i _ ↦ hEi_d i
    rw [hEsum_d.deriv, Finset.sum_add_distrib]
    -- Part A: sum of interior integrals equals the global `x`-integral of `J`.
    let J : ℝ → ℝ := fun x ↦
      η (finiteMinSol L y c t x) * deriv (fun s ↦ φ (s, x)) t +
        q (finiteMinSol L y c t x) * deriv (fun w ↦ φ (t, w)) x
    have harg_ae : ∀ i : Fin (n + 1), ∀ᵐ x ∂volume.restrict (Ioc (z i.castSucc t) (z i.succ t)),
        finiteMinArg L y c t x = i := fun i ↦ by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hne_ae : ∀ᵐ x ∂volume, x ≠ z i.succ t := ae_iff.mpr (by simp)
      filter_upwards [hne_ae] with x hx hmem
      have hx_lt : x < z i.succ t := lt_of_le_of_ne hmem.2 hx
      refine finiteMinArg_eq_on_open_interval hf1 hfc hTop hBot hy c ht_pos i ?_ ?_
      · intro k hk
        have hk_val : k.val + 1 = i.val := by have := congrArg Fin.val hk; simpa using this
        have hzk : z i.castSucc t = xk k t := by
          have : i.castSucc = ⟨k.val + 1, by omega⟩ := by ext; simp [hk_val]
          rw [this, hz_mid k]
        change xk k t < x; rw [← hzk]; exact hmem.1
      · intro k hk
        have hk_val : k.val = i.val := by have := congrArg Fin.val hk; simpa using this
        have hzk : z i.succ t = xk k t := by
          have : i.succ = ⟨k.val + 1, by omega⟩ := by ext; simp [hk_val]
          rw [this, hz_mid k]
        change x < xk k t; rw [← hzk]; exact hx_lt
    have hJ_int : ∀ i : Fin (n + 1),
        ∫ x in z i.castSucc t..z i.succ t,
          (η (finiteMinBranchVel L y i t x) * deriv (fun s ↦ φ (s, x)) t +
            q (finiteMinBranchVel L y i t x) * deriv (fun w ↦ φ (t, w)) x) =
        ∫ x in z i.castSucc t..z i.succ t, J x := fun i ↦ by
      have hle_z : z i.castSucc t ≤ z i.succ t := hz_mono t ht_Icc (Fin.castSucc_le_succ i)
      rw [intervalIntegral.integral_of_le hle_z, intervalIntegral.integral_of_le hle_z]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have harg_i := (ae_restrict_iff' measurableSet_Ioc).mp (harg_ae i)
      filter_upwards [harg_i] with x hx hmem
      simp only [J, finiteMinSol_apply, hx hmem]
    have hJ_ii : ∀ i : Fin (n + 1), IntervalIntegrable J volume (z i.castSucc t) (z i.succ t) := by
      intro i
      have hle_z : z i.castSucc t ≤ z i.succ t := hz_mono t ht_Icc (Fin.castSucc_le_succ i)
      have hcv : Continuous (fun x ↦ finiteMinBranchVel L y i t x) :=
        (hv_cd i).continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          fun _ ↦ ⟨ht_pos, trivial⟩
      have hi_br : IntervalIntegrable (fun x ↦
          η (finiteMinBranchVel L y i t x) * deriv (fun s ↦ φ (s, x)) t +
            q (finiteMinBranchVel L y i t x) * deriv (fun w ↦ φ (t, w)) x)
          volume (z i.castSucc t) (z i.succ t) :=
        (((hη1.continuous.comp hcv).mul
          (hdt_c_all.comp (continuous_const.prodMk continuous_id))).add
          ((hq.continuous.comp hcv).mul
            (hdx_c_all.comp (continuous_const.prodMk continuous_id)))).intervalIntegrable _ _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle_z] at hi_br ⊢
      refine hi_br.congr_fun_ae ?_
      filter_upwards [harg_ae i] with x hx
      simp only [J, finiteMinSol_apply, hx]
    have hsum_int : (Finset.univ.sum fun i : Fin (n + 1) ↦
        ∫ x in z i.castSucc t..z i.succ t,
          (η (finiteMinBranchVel L y i t x) * deriv (fun s ↦ φ (s, x)) t +
            q (finiteMinBranchVel L y i t x) * deriv (fun w ↦ φ (t, w)) x)) =
        ∫ x : ℝ, J x := by
      simp_rw [hJ_int]
      have hJ_ii_prefix : ∀ m (hm : m ≤ n + 1),
          IntervalIntegrable J volume (z 0 t) (z ⟨m, by omega⟩ t) := by
        intro m
        induction m with
        | zero => intro _; exact IntervalIntegrable.refl
        | succ m ih =>
          intro hm
          let im : Fin (n + 1) := ⟨m, by omega⟩
          have h1 : IntervalIntegrable J volume (z 0 t) (z im.castSucc t) := ih (by omega)
          have h2 : IntervalIntegrable J volume (z im.castSucc t) (z im.succ t) := hJ_ii im
          exact h1.trans h2
      have htel : ∀ m (hm : m ≤ n + 1),
          (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < m).sum
            (fun i ↦ ∫ x in z i.castSucc t..z i.succ t, J x) =
            ∫ x in z 0 t..z ⟨m, by omega⟩ t, J x := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          let i₀ : Fin (n + 1) := ⟨m, by omega⟩
          have hfilt : (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < m + 1) =
              insert i₀ (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < m) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, i₀]; omega
          have hnot : i₀ ∉ Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < m := by
            simp [i₀]
          rw [hfilt, Finset.sum_insert hnot, ih (by omega), add_comm]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hJ_ii_prefix m (by omega)) (hJ_ii i₀)
      have hall := htel (n + 1) le_rfl
      have hfilt_univ : (Finset.univ.filter fun i : Fin (n + 1) ↦ i.val < n + 1) = Finset.univ := by
        ext i
        exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
      rw [hfilt_univ] at hall
      rw [hall, hz_zero t, show (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl,
        hz_last t, intervalIntegral.integral_of_le (by linarith : -K ≤ K)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnot : (t, x) ∉ tsupport φ := fun hm ↦ hx ⟨(hφ_supp hm).2.1, (hφ_supp hm).2.2.le⟩
      have hd0 := hderiv_zero_out (t, x) hnot
      simp [J, hd0.1, hd0.2]
    rw [hsum_int]
    -- Part B: rewrite boundary terms as a sum over `k : Fin n` and prove `≤ 0` by block induction.
    suffices hbdry : (Finset.univ.sum fun i : Fin (n + 1) ↦
        ((G i (t, z i.succ t) * deriv (z i.succ) t -
            G i (t, z i.castSucc t) * deriv (z i.castSucc) t) -
          (q (finiteMinBranchVel L y i t (z i.succ t)) * φ (t, z i.succ t) -
            q (finiteMinBranchVel L y i t (z i.castSucc t)) * φ (t, z i.castSucc t)))) ≤ 0 by
      linarith
    let S : Fin n → ℝ := fun k ↦
      φ (t, xk k t) *
        (deriv (xk k) t *
            (η (finiteMinBranchVel L y k.castSucc t (xk k t)) -
              η (finiteMinBranchVel L y k.succ t (xk k t))) -
          (q (finiteMinBranchVel L y k.castSucc t (xk k t)) -
            q (finiteMinBranchVel L y k.succ t (xk k t))))
    have hreidx : (Finset.univ.sum fun i : Fin (n + 1) ↦
        ((G i (t, z i.succ t) * deriv (z i.succ) t -
            G i (t, z i.castSucc t) * deriv (z i.castSucc) t) -
          (q (finiteMinBranchVel L y i t (z i.succ t)) * φ (t, z i.succ t) -
            q (finiteMinBranchVel L y i t (z i.castSucc t)) * φ (t, z i.castSucc t)))) =
        Finset.univ.sum S := by
      let P : Fin (n + 1) → Fin (n + 2) → ℝ := fun i idx ↦
        G i (t, z idx t) * deriv (z idx) t -
          q (finiteMinBranchVel L y i t (z idx t)) * φ (t, z idx t)
      have hterm_eq : ∀ i : Fin (n + 1),
          ((G i (t, z i.succ t) * deriv (z i.succ) t -
              G i (t, z i.castSucc t) * deriv (z i.castSucc) t) -
            (q (finiteMinBranchVel L y i t (z i.succ t)) * φ (t, z i.succ t) -
              q (finiteMinBranchVel L y i t (z i.castSucc t)) * φ (t, z i.castSucc t))) =
          P i i.succ - P i i.castSucc := fun i ↦ by dsimp only [P]; ring
      simp_rw [hterm_eq]
      rw [Finset.sum_sub_distrib]
      have hP0 : P 0 0 = 0 := by
        dsimp only [P, G]; rw [hz_zero t, (hφ_zero_bdry t ht_Icc).1]; ring
      have hPN : P (Fin.last n) (Fin.last (n + 1)) = 0 := by
        dsimp only [P, G]; rw [hz_last t, (hφ_zero_bdry t ht_Icc).2]; ring
      have hsum1 : (Finset.univ.sum fun i : Fin (n + 1) ↦ P i i.succ) =
          Finset.univ.sum fun k : Fin n ↦ P k.castSucc k.castSucc.succ := by
        rw [Fin.sum_univ_castSucc]; change _ + P (Fin.last n) (Fin.last (n + 1)) = _
        rw [hPN, add_zero]
      have hsum2 : (Finset.univ.sum fun i : Fin (n + 1) ↦ P i i.castSucc) =
          Finset.univ.sum fun k : Fin n ↦ P k.succ k.succ.castSucc := by
        rw [Fin.sum_univ_succ]; change P 0 0 + _ = _
        rw [hP0, zero_add]
      rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hzk1 : z k.castSucc.succ = xk k := by
        have : k.castSucc.succ = ⟨k.val + 1, by omega⟩ := by ext; simp
        rw [this, hz_mid k]
      have hzk2 : z k.succ.castSucc = xk k := by
        have : k.succ.castSucc = ⟨k.val + 1, by omega⟩ := by ext; simp
        rw [this, hz_mid k]
      dsimp only [P, G, S]; rw [hzk1, hzk2]; ring
    rw [hreidx]
    -- Strong downward induction on `m ≤ n` (`p = n - m`) over equal-interface blocks `[pf, qf]`.
    have hind : ∀ (m : ℕ), m ≤ n →
        let p := n - m
        (∀ (p' : Fin n), p'.val + 1 = p → ∀ (hp : p < n), xk p' t < xk ⟨p, hp⟩ t) →
        (Finset.univ.filter fun k : Fin n ↦ p ≤ k.val).sum S ≤ 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm p hprev
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
        · have hempty : (Finset.univ.filter fun k : Fin n ↦ n - 0 ≤ k.val) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, Nat.sub_zero]; omega
          dsimp only [p]; rw [hempty]; simp
        · have hp_lt : p < n := by dsimp only [p]; omega
          let pf : Fin n := ⟨p, hp_lt⟩
          let Tset : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦
            pf ≤ k ∧ xk k t = xk pf t
          have hT_ne : Tset.Nonempty := ⟨pf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, rfl⟩⟩
          let qf : Fin n := Tset.max' hT_ne
          have hqf_mem := Finset.mem_filter.mp (Finset.max'_mem Tset hT_ne)
          have hpq : pf ≤ qf := hqf_mem.2.1
          have hx_pq : xk qf t = xk pf t := hqf_mem.2.2
          have hnext : ∀ (q' : Fin n), qf.val + 1 = q'.val → xk qf t < xk q' t := by
            intro q' hq'
            have hle := finiteMinInterface_mono hf1 hfc hTop hBot hy c ht_pos (show qf ≤ q' by
              rw [Fin.le_def]; omega)
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            have hmem : q' ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hpq.trans (show qf ≤ q' by rw [Fin.le_def]; omega), heq.symm.trans hx_pq⟩
            have hmax := Finset.le_max' Tset q' hmem
            rw [Fin.le_def] at hmax; omega
          have hsplit_set : (Finset.univ.filter fun k : Fin n ↦ p ≤ k.val) =
              (Finset.univ.filter fun k : Fin n ↦ pf ≤ k ∧ k ≤ qf) ∪
              (Finset.univ.filter fun k : Fin n ↦ qf.val + 1 ≤ k.val) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Fin.le_def]
            change p ≤ k.val ↔ (p ≤ k.val ∧ k.val ≤ qf.val) ∨ qf.val + 1 ≤ k.val
            have hpq' : p ≤ qf.val := hpq
            omega
          have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ pf ≤ k ∧ k ≤ qf)
              (Finset.univ.filter fun k : Fin n ↦ qf.val + 1 ≤ k.val) := by
            rw [Finset.disjoint_left]
            intro k h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at h1 h2
            omega
          rw [hsplit_set, Finset.sum_union hdisj]
          have htail_le : (Finset.univ.filter fun k : Fin n ↦ qf.val + 1 ≤ k.val).sum S ≤ 0 := by
            have hm' : n - (qf.val + 1) < m := by
              have hpq' : p ≤ qf.val := hpq
              dsimp only [p] at hpq' ⊢; omega
            have hsub := ih (n - (qf.val + 1)) hm' (Nat.sub_le _ _) fun p' hp' hlt' ↦ by
              have hp'_eq : p' = qf := by ext; omega
              rw [hp'_eq]; exact hnext ⟨n - (n - (qf.val + 1)), hlt'⟩ (by dsimp only; omega)
            have heq_idx : n - (n - (qf.val + 1)) = qf.val + 1 := by omega
            simpa [heq_idx] using hsub
          have hdiff_xk : ∀ k : Fin n, DifferentiableAt ℝ (xk k) t := fun k ↦ by
            rw [← hz_mid k]; exact hdiff ⟨k.val + 1, by omega⟩
          have hall_eq : ∀ k : Fin n, pf ≤ k → k ≤ qf →
              xk k t = xk pf t ∧ deriv (xk k) t = deriv (xk pf) t := by
            intro k h1 h2
            have hx_eq : xk k t = xk pf t := le_antisymm
              ((finiteMinInterface_mono hf1 hfc hTop hBot hy c ht_pos h2).trans_eq hx_pq)
              (finiteMinInterface_mono hf1 hfc hTop hBot hy c ht_pos h1)
            have hd_eq : deriv (xk k) t = deriv (xk pf) t := by
              have hmin : IsLocalMin (fun s ↦ xk k s - xk pf s) t := by
                refine Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun s (hs : 0 < s) ↦ ?_
                change xk k t - xk pf t ≤ xk k s - xk pf s
                rw [hx_eq, sub_self, sub_nonneg]
                exact finiteMinInterface_mono hf1 hfc hTop hBot hy c hs h1
              have h0 := hmin.deriv_eq_zero
              have hsub_d : HasDerivAt (fun s ↦ xk k s - xk pf s)
                  (deriv (xk k) t - deriv (xk pf) t) t :=
                (hdiff_xk k).hasDerivAt.sub (hdiff_xk pf).hasDerivAt
              rw [hsub_d.deriv] at h0; linarith
            exact ⟨hx_eq, hd_eq⟩
          let xStar := xk pf t
          let σ := deriv (xk pf) t
          have hblock_eq : (Finset.univ.filter fun k : Fin n ↦ pf ≤ k ∧ k ≤ qf).sum S =
              φ (t, xStar) *
                (σ * (η (finiteMinBranchVel L y pf.castSucc t xStar) -
                    η (finiteMinBranchVel L y qf.succ t xStar)) -
                  (q (finiteMinBranchVel L y pf.castSucc t xStar) -
                    q (finiteMinBranchVel L y qf.succ t xStar))) := by
            let H : Fin (n + 1) → ℝ := fun j ↦
              φ (t, xStar) * (σ * η (finiteMinBranchVel L y j t xStar) -
                q (finiteMinBranchVel L y j t xStar))
            have hS_eq : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ pf ≤ k ∧ k ≤ qf),
                S k = H k.castSucc - H k.succ := fun k hk ↦ by
              have hk' := (Finset.mem_filter.mp hk).2
              obtain ⟨hxk_eq, hdk_eq⟩ := hall_eq k hk'.1 hk'.2
              dsimp only [S, H, xStar, σ]; rw [hxk_eq, hdk_eq]; ring
            rw [Finset.sum_congr rfl hS_eq]
            have htel_b : ∀ d (hd : pf.val + d ≤ qf.val),
                (Finset.univ.filter fun k : Fin n ↦ pf.val ≤ k.val ∧ k.val ≤ pf.val + d).sum
                  (fun k ↦ H k.castSucc - H k.succ) =
                  H pf.castSucc - H ⟨pf.val + d + 1, by omega⟩ := by
              intro d
              induction d with
              | zero =>
                intro _
                have hsing : (Finset.univ.filter fun k : Fin n ↦
                    pf.val ≤ k.val ∧ k.val ≤ pf.val + 0) = {pf} := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_singleton, Fin.ext_iff]; omega
                rw [hsing, Finset.sum_singleton]; rfl
              | succ d ihd =>
                intro hd
                let kd : Fin n := ⟨pf.val + (d + 1), by omega⟩
                have hfilt : (Finset.univ.filter fun k : Fin n ↦
                    pf.val ≤ k.val ∧ k.val ≤ pf.val + (d + 1)) =
                    insert kd (Finset.univ.filter fun k : Fin n ↦
                      pf.val ≤ k.val ∧ k.val ≤ pf.val + d) := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Fin.ext_iff, kd]; omega
                have hnot : kd ∉ Finset.univ.filter (fun k : Fin n ↦
                    pf.val ≤ k.val ∧ k.val ≤ pf.val + d) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, kd]; omega
                rw [hfilt, Finset.sum_insert hnot, ihd (by omega)]
                have hcast : kd.castSucc = ⟨pf.val + d + 1, by omega⟩ := by
                  ext; dsimp [kd]; omega
                have hsucc : kd.succ = ⟨pf.val + (d + 1) + 1, by omega⟩ := rfl
                rw [hcast, hsucc]; ring
            have hfinal := htel_b (qf.val - pf.val) (by rw [Fin.le_def] at hpq; omega)
            have hset_eq : (Finset.univ.filter fun k : Fin n ↦ pf ≤ k ∧ k ≤ qf) =
                Finset.univ.filter fun k : Fin n ↦
                  pf.val ≤ k.val ∧ k.val ≤ pf.val + (qf.val - pf.val) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
              rw [Fin.le_def] at hpq; omega
            have hidx_eq : (⟨pf.val + (qf.val - pf.val) + 1, by
                rw [Fin.le_def] at hpq; omega⟩ : Fin (n + 1)) = qf.succ := by
              ext; rw [Fin.le_def] at hpq; dsimp [Fin.succ]; omega
            rw [hset_eq, hfinal, hidx_eq]; dsimp only [H]; ring
          -- Rankine–Hugoniot speed by Fermat's theorem on `V_{pf}(s, x_{pf}(s)) - V_{qf+1}`.
          have hrh : σ * (finiteMinBranchVel L y pf.castSucc t xStar -
                finiteMinBranchVel L y qf.succ t xStar) =
              f (finiteMinBranchVel L y pf.castSucc t xStar) -
                f (finiteMinBranchVel L y qf.succ t xStar) := by
            let hfun : ℝ → ℝ := fun s ↦
              finiteMinBranch L y c pf.castSucc s (xk pf s) -
                finiteMinBranch L y c qf.succ s (xk pf s)
            have hle_near : ∀ᶠ s in 𝓝 t, hfun s ≤ 0 := by
              have hopen_t : Ioo t₁ t₂ ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
              have hprev_ev : ∀ᶠ s in 𝓝 t,
                  ∀ (p' : Fin n), p'.val + 1 = pf.val → xk p' s < xk pf s := by
                by_cases hp0 : pf.val = 0
                · exact Eventually.of_forall fun _ p' hp' ↦ by omega
                · let p' : Fin n := ⟨pf.val - 1, by omega⟩
                  have hp'_val : p'.val + 1 = p := by
                    have hpf_ne : p ≠ 0 := hp0
                    change (p - 1) + 1 = p; omega
                  have hlt0 : xk p' t < xk pf t := hprev p' hp'_val hp_lt
                  have hc1 : ContinuousAt (xk p') t := (hxk_cont p').continuousAt
                    (Icc_mem_nhds ht.1 ht.2)
                  have hc2 : ContinuousAt (xk pf) t := (hxk_cont pf).continuousAt
                    (Icc_mem_nhds ht.1 ht.2)
                  have hev := (hc2.sub hc1).eventually (Ioi_mem_nhds (sub_pos.mpr hlt0))
                  refine hev.mono fun s hs q' hq' ↦ ?_
                  have hqp : q' = p' := by ext; dsimp [p']; omega
                  have hs' : 0 < xk pf s - xk p' s := hs
                  rw [hqp]; linarith
              filter_upwards [hopen_t, hprev_ev] with s hs hps
              have hs_pos : 0 < s := ht₁.trans hs.1
              have hA := finiteMinLeftMin_eq_branch_of_prev_lt hf1 hfc hTop hBot hy c hs_pos pf hps
              have hspec := finiteMinInterface_spec hf1 hfc hTop hBot hy c pf hs_pos
              have hB : finiteMinRightMin L y c pf s (xk pf s) ≤
                  finiteMinBranch L y c qf.succ s (xk pf s) :=
                finiteMinRightMin_le L y c pf s (xk pf s) (by
                  rw [Fin.lt_def]; rw [Fin.le_def] at hpq; dsimp [Fin.succ]; omega)
              dsimp only [hfun, xk]; linarith
            have hzero_t : hfun t = 0 := by
              have hA := finiteMinLeftMin_eq_branch_of_prev_lt hf1 hfc hTop hBot hy c ht_pos pf
                (fun p' hp' ↦ hprev p' hp' hp_lt)
              have hB :=
                finiteMinRightMin_eq_branch_of_lt_next hf1 hfc hTop hBot hy c ht_pos qf hnext
              have hspec_p := finiteMinInterface_spec hf1 hfc hTop hBot hy c pf ht_pos
              have hspec_q := finiteMinInterface_spec hf1 hfc hTop hBot hy c qf ht_pos
              have hle1 : finiteMinBranch L y c pf.castSucc t xStar ≤
                  finiteMinBranch L y c qf.succ t xStar := by
                have h1 : finiteMinRightMin L y c pf t xStar ≤
                    finiteMinBranch L y c qf.succ t xStar :=
                  finiteMinRightMin_le L y c pf t xStar (by
                    rw [Fin.lt_def]; rw [Fin.le_def] at hpq; dsimp [Fin.succ]; omega)
                dsimp only [xStar, xk] at *; linarith
              have hle2 : finiteMinBranch L y c qf.succ t xStar ≤
                  finiteMinBranch L y c pf.castSucc t xStar := by
                have h1 : finiteMinLeftMin L y c qf t xStar ≤
                    finiteMinBranch L y c pf.castSucc t xStar :=
                  finiteMinLeftMin_le L y c qf t xStar (by
                    rw [Fin.le_def]; rw [Fin.le_def] at hpq; exact hpq)
                dsimp only [xStar, xk] at *
                rw [hx_pq] at hB hspec_q
                linarith
              dsimp only [hfun, xStar]; linarith
            have hmax : IsLocalMax hfun t := hle_near.mono fun s hs ↦ hs.trans_eq hzero_t.symm
            have h0 := hmax.deriv_eq_zero
            have hdp : HasDerivAt (xk pf) σ t := (hdiff_xk pf).hasDerivAt
            have hbr_d : ∀ j : Fin (n + 1), HasDerivAt (fun s ↦ finiteMinBranch L y c j s (xk pf s))
                (-f (finiteMinBranchVel L y j t xStar) +
                  finiteMinBranchVel L y j t xStar * σ) t := fun j ↦ by
              have harg_d : HasDerivAt (fun s ↦ (xk pf s - y j) / s)
                  ((σ * t - (xk pf t - y j)) / t ^ 2) t := by
                have h1 := (hdp.sub_const (y j)).div (hasDerivAt_id t) ht_pos.ne'
                have hval : (σ * id t - (xk pf t - y j) * 1) / id t ^ 2 =
                    (σ * t - (xk pf t - y j)) / t ^ 2 := by simp
                exact hval ▸ h1
              have hL_d : HasDerivAt (fun s ↦ L ((xk pf s - y j) / s))
                  (scalarFluxDerivInv f ((xk pf t - y j) / t) *
                    ((σ * t - (xk pf t - y j)) / t ^ 2)) t :=
                HasDerivAt.comp (h := fun s ↦ (xk pf s - y j) / s) t
                  (hasDerivAt_scalarLegendre hf1 hfc hTop hBot ((xk pf t - y j) / t)) harg_d
              have hmul := ((hasDerivAt_id t).mul hL_d).const_add (c j)
              have hconj := mul_deriv_sub_scalarLegendre hf1 hfc hTop hBot ((xStar - y j) / t)
              rw [deriv_scalarLegendre hf1 hfc hTop hBot] at hconj
              have hval : 1 * L ((xk pf t - y j) / t) +
                  t * (scalarFluxDerivInv f ((xk pf t - y j) / t) *
                    ((σ * t - (xk pf t - y j)) / t ^ 2)) =
                  -f (finiteMinBranchVel L y j t xStar) +
                    finiteMinBranchVel L y j t xStar * σ := by
                rw [finiteMinBranchVel_apply, deriv_scalarLegendre hf1 hfc hTop hBot]
                have htne : t ≠ 0 := ht_pos.ne'
                have h1 : t * (scalarFluxDerivInv f ((xStar - y j) / t) *
                    ((σ * t - (xStar - y j)) / t ^ 2)) =
                    scalarFluxDerivInv f ((xStar - y j) / t) * σ -
                      ((xStar - y j) / t) * scalarFluxDerivInv f ((xStar - y j) / t) := by
                  field_simp
                change 1 * L ((xStar - y j) / t) +
                    t * (scalarFluxDerivInv f ((xStar - y j) / t) *
                      ((σ * t - (xStar - y j)) / t ^ 2)) = _
                linarith
              exact hval ▸ hmul
            have hh_d : HasDerivAt hfun
                ((-f (finiteMinBranchVel L y pf.castSucc t xStar) +
                    finiteMinBranchVel L y pf.castSucc t xStar * σ) -
                  (-f (finiteMinBranchVel L y qf.succ t xStar) +
                    finiteMinBranchVel L y qf.succ t xStar * σ)) t :=
              (hbr_d pf.castSucc).sub (hbr_d qf.succ)
            rw [hh_d.deriv] at h0; linarith
          have hv_lt : finiteMinBranchVel L y qf.succ t xStar <
              finiteMinBranchVel L y pf.castSucc t xStar := by
            rw [finiteMinBranchVel_apply, finiteMinBranchVel_apply,
              deriv_scalarLegendre hf1 hfc hTop hBot, deriv_scalarLegendre hf1 hfc hTop hBot]
            have hlt_idx : pf.castSucc < qf.succ := by
              rw [Fin.lt_def]; rw [Fin.le_def] at hpq; dsimp [Fin.succ]; omega
            exact strictMono_scalarFluxDerivInv hf1 hfc hTop hBot
              (div_lt_div_of_pos_right (by linarith [hy hlt_idx]) ht_pos)
          have hdiss := smooth_convex_shock_dissipation hf1 hfc.convexOn hη hη'' hq hcompat
            hv_lt hrh
          have hblock_le : (Finset.univ.filter fun k : Fin n ↦ pf ≤ k ∧ k ≤ qf).sum S ≤ 0 := by
            rw [hblock_eq]
            exact mul_nonpos_of_nonneg_of_nonpos (hφ.nonneg (t, xStar)) hdiss
          linarith
    have hall_le := hind n le_rfl (fun p' hp' _ ↦ by omega)
    have hfilt_all : (Finset.univ.filter fun k : Fin n ↦ n - n ≤ k.val) = Finset.univ := by
      ext k; simp
    rwa [hfilt_all] at hall_le
  -- Integrate `deriv Esum t` over `[t₁, t₂]` using FTC for AC functions (`Esum t₁ = Esum t₂ = 0`).
  have hEsum_zero : Esum t₁ = 0 ∧ Esum t₂ = 0 := by
    constructor <;>
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp only [E, G]
      simp [(hφ_zero_t _).1, (hφ_zero_t _).2]
  have hftc_E := hEsum_ac.integral_deriv_eq_sub
  rw [hEsum_zero.1, hEsum_zero.2, sub_self] at hftc_E
  -- Integrate the RHS over `t ∈ [t₁, t₂]` and identify with the `(0, ∞) × ℝ` integral.
  let I_int : ℝ × ℝ → ℝ := fun p ↦
    η (finiteMinSol L y c p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
      q (finiteMinSol L y c p.1 p.2) * deriv (fun w ↦ φ (p.1, w)) p.2
  have hI_int_on : IntegrableOn I_int (Ioi (0 : ℝ) ×ˢ univ) volume := by
    have hmeas_sol := measurable_finiteMinSol hL1 y c
    let Kbox : Set (ℝ × ℝ) := Icc t₁ t₂ ×ˢ Icc (-K) K
    have hKbox_comp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
    have hex_v : ∀ j : Fin (n + 1), ∃ Mv : ℝ, ∀ p ∈ Kbox,
        |finiteMinBranchVel L y j p.1 p.2| ≤ Mv := fun j ↦
      hKbox_comp.exists_bound_of_continuousOn ((hv_cd j).continuousOn.mono
        fun p hp ↦ ⟨ht₁.trans_le hp.1.1, trivial⟩)
    choose Mv hMv using hex_v
    let Msol : ℝ := max (Finset.univ.sup' Finset.univ_nonempty Mv) 0
    have hMsol : ∀ p ∈ Kbox, |finiteMinSol L y c p.1 p.2| ≤ Msol := fun p hp ↦
      (hMv (finiteMinArg L y c p.1 p.2) p hp).trans
        ((Finset.le_sup' Mv (Finset.mem_univ _)).trans (le_max_left _ _))
    obtain ⟨Mη, hMη⟩ := (isCompact_Icc (a := -Msol) (b := Msol)).exists_bound_of_continuousOn
      hη1.continuous.continuousOn
    obtain ⟨Mq, hMq⟩ := (isCompact_Icc (a := -Msol) (b := Msol)).exists_bound_of_continuousOn
      hq.continuous.continuousOn
    obtain ⟨Mdt, hMdt⟩ := hKbox_comp.exists_bound_of_continuousOn hdt_c_all.continuousOn
    obtain ⟨Mdx, hMdx⟩ := hKbox_comp.exists_bound_of_continuousOn hdx_c_all.continuousOn
    let B : ℝ := max Mη 0 * max Mdt 0 + max Mq 0 * max Mdx 0
    have hB_nn : 0 ≤ B := by positivity
    have hmeas_I : AEStronglyMeasurable I_int (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) :=
      (((hη1.continuous.measurable.comp hmeas_sol).mul hdt_c_all.measurable).add
        ((hq.continuous.measurable.comp hmeas_sol).mul hdx_c_all.measurable)).aestronglyMeasurable
    refine Integrable.mono (((integrableOn_const (C := B) hKbox_comp.measure_lt_top.ne
      ).integrable_indicator hKbox_comp.measurableSet).integrableOn) hmeas_I
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Kbox
    · rw [indicator_of_mem hp, Real.norm_of_nonneg hB_nn]
      have h1 := hMsol p hp
      have h2 := (hMη _ (abs_le.mp h1)).trans (le_max_left Mη 0)
      have h3 := (hMq _ (abs_le.mp h1)).trans (le_max_left Mq 0)
      have h4 := (hMdt p hp).trans (le_max_left Mdt 0)
      have h5 := (hMdx p hp).trans (le_max_left Mdx 0)
      dsimp only [I_int, B]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul h2 h4 (norm_nonneg _) (le_max_right _ _)
      · rw [norm_mul]; exact mul_le_mul h3 h5 (norm_nonneg _) (le_max_right _ _)
    · rw [indicator_of_notMem hp, norm_zero]
      have hnot : p ∉ tsupport φ := fun hm ↦
        hp ⟨⟨(hφ_supp hm).1.1.le, (hφ_supp hm).1.2.le⟩, ⟨(hφ_supp hm).2.1.le, (hφ_supp hm).2.2.le⟩⟩
      have hd0 := hderiv_zero_out p hnot
      simp [I_int, hd0.1, hd0.2]
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioi (0 : ℝ) ×ˢ univ) =
      (volume.restrict (Ioi (0 : ℝ))).prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  have hI_prod : Integrable I_int ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    change Integrable I_int (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) at hI_int_on
    rwa [hprod_eq] at hI_int_on
  have hfub : ∫ p in Ioi (0 : ℝ) ×ˢ univ, I_int p = ∫ t in t₁..t₂, ∫ x : ℝ, I_int (t, x) := by
    rw [hprod_eq, integral_prod _ hI_prod, intervalIntegral.integral_of_le ht12.le]
    have hzero_t : ∀ t : ℝ, t ∉ Ioc t₁ t₂ → ∫ x : ℝ, I_int (t, x) = 0 := fun t hnt ↦ by
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
      have hnot : (t, x) ∉ tsupport φ := fun hm ↦ hnt ⟨(hφ_supp hm).1.1, (hφ_supp hm).1.2.le⟩
      have hd0 := hderiv_zero_out (t, x) hnot
      simp [I_int, hd0.1, hd0.2]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t hnt ↦
        hzero_t t fun hm ↦ hnt (ht₁.trans hm.1),
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero_t]
  have hi_rhs : IntervalIntegrable (fun t ↦ ∫ x : ℝ, I_int (t, x)) volume t₁ t₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht12.le]
    exact IntegrableOn.mono_set hI_prod.integral_prod_left fun t ht ↦ ht₁.trans ht.1
  have hmono_int : ∫ t in t₁..t₂, deriv Esum t ≤ ∫ t in t₁..t₂, ∫ x : ℝ, I_int (t, x) := by
    refine intervalIntegral.integral_mono_ae_restrict ht12.le hEsum_ac.intervalIntegrable_deriv
      hi_rhs ?_
    change ∀ᵐ t ∂volume.restrict (Icc t₁ t₂), deriv Esum t ≤ ∫ x : ℝ, I_int (t, x)
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne1_ae : ∀ᵐ t ∂volume, t ≠ t₁ := ae_iff.mpr (by simp)
    have hne2_ae : ∀ᵐ t ∂volume, t ≠ t₂ := ae_iff.mpr (by simp)
    filter_upwards [hae_ineq, hne1_ae, hne2_ae] with t ht hne1 hne2 hmem
    exact ht ⟨lt_of_le_of_ne hmem.1 (Ne.symm hne1), lt_of_le_of_ne hmem.2 hne2⟩
  rw [hfub]
  linarith

end SmoothEntropy

end TauCeti.PDE
