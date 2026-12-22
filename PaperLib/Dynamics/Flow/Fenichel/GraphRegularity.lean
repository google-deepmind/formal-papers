module

public import PaperLib.Dynamics.Flow.Fenichel.GraphTransformIter

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# $C^r$ Regularity of the Fenichel Center-Stable Graph Fixed Point

Starting from the continuous fixed point `u_star` and smooth Picard iterates `u_seq` produced by
`PaperLib.Dynamics.exists_graphOp_fixedPoint`, this module establishes:

1. **$C^1$ regularity (`ContDiffExtOn K U 1 u_star`)**: the derivative iterates `v_n = D u_n`
   satisfy the differentiated graph-transform recursion `v_{n+1} = derivOp D (u_n) (v_n)` and
   converge uniformly on the compact closure `K = closure (tubeOpen T U_M ρ)` to the unique
   continuous fixed point `v_star` of `derivOp D u_star`, yielding `HasFDerivAt u_star (v_star y) y`
   for every `y ∈ U`.
2. **$C^r$ bootstrap (`ContDiffExtOn K U r u_star`)**: rewriting `v_star = derivOp D u_star v_star`
   as the explicit nonlinear composition fixed-point equation
   `v_star y = Ring.inverse (1 - Q (p y, v_star (ψ y))) * RHS (p y, v_star (ψ y))` and applying
   `PaperLib.Dynamics.contDiffExtOn_compFixedPoint` inductively to upgrade `v_star` to
   `ContDiffExtOn K U (r - 1) v_star`, yielding `ContDiffExtOn K U r u_star`.

Local continuous-time `D.flow`-invariance of the resulting $C^r$ graph is proved downstream in
`PaperLib.Dynamics.Flow.Fenichel.CenterStableManifold`.

## Main declarations

* `PaperLib.Dynamics.exists_smooth_graphOp_fixedPoint`: existence of a fixed point
  `u_star` of `graphOp D` on `K = closure (tubeOpen T U_M ρ)` satisfying
  `ContDiffExtOn K (tubeOpen T U_M ρ) r u_star`, uniform $C^0$ (`≤ fiberRadius M ρ T_step`) and
  $C^1$ (`≤ min (1 / 8) ε_cs`) bounds, unstable-projection invariance
  `S.Pu (T.π y) (u_star y) = u_star y`, and `projCS T`-invariance `u_star (projCS T y) = u_star y`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98, §IV–V, Theorem 9.1.
* C. Kuehn, *Multiple Time Scale Dynamics*, Applied Mathematical Sciences **191**,
  Springer, 2015, Chapter 3, Theorem 3.1.4.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology Metric ContinuousLinearMap

/-! ### Private Topological and Algebraic Helpers -/

private lemma mapsTo_closure_of_continuousOn' {X : Type*} [TopologicalSpace X]
    {U : Set X} {ψ : X → X} (hψU : MapsTo ψ U U) (hψc : ContinuousOn ψ (closure U)) :
    MapsTo ψ (closure U) (closure U) := by
  intro y hy
  have hmem : ψ y ∈ closure (ψ '' U) := by
    rw [mem_closure_iff_nhds]
    intro s hs
    have hpre : ψ ⁻¹' s ∈ 𝓝[closure U] y := hψc y hy hs
    rw [mem_nhdsWithin] at hpre
    obtain ⟨t, ht_open, hyt, ht_sub⟩ := hpre
    obtain ⟨z, hzt, hzU⟩ := _root_.mem_closure_iff.mp hy t ht_open hyt
    exact ⟨ψ z, ht_sub ⟨hzt, subset_closure hzU⟩, z, hzU, rfl⟩
  exact closure_mono hψU.image_subset hmem

private lemma norm_le_on_closure' {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {U : Set E} {f' : E → F} {C : ℝ} (hc : ContinuousOn f' (closure U))
    (hU : ∀ y ∈ U, ‖f' y‖ ≤ C) : ∀ y ∈ closure U, ‖f' y‖ ≤ C := by
  intro y hy
  have hcont_sub : Continuous (fun z : closure U ↦ ‖f' z.val‖) :=
    continuous_norm.comp (continuousOn_iff_continuous_domRestrict.mp hc)
  have hdense : Dense {z : closure U | z.val ∈ U} := by
    intro z
    rw [_root_.mem_closure_iff]
    intro o ho hzo
    rw [isOpen_induced_iff] at ho
    obtain ⟨V, hV, rfl⟩ := ho
    obtain ⟨w, hwV, hwU⟩ := _root_.mem_closure_iff.mp z.property V hV hzo
    exact ⟨⟨w, subset_closure hwU⟩, hwV, hwU⟩
  have hclosed_sub : IsClosed {z : closure U | ‖f' z.val‖ ≤ C} :=
    isClosed_le hcont_sub continuous_const
  have hsub : {z : closure U | z.val ∈ U} ⊆ {z : closure U | ‖f' z.val‖ ≤ C} :=
    fun z hz ↦ hU z.val hz
  have hcl_sub := closure_minimal hsub hclosed_sub
  rw [hdense.closure_eq] at hcl_sub
  exact hcl_sub (mem_univ ⟨y, hy⟩)

private lemma eqOn_closure_of_continuousOn' {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {U : Set E} {f g : E → F}
    (hf : ContinuousOn f (closure U)) (hg : ContinuousOn g (closure U))
    (heq : EqOn f g U) : EqOn f g (closure U) := fun y hy ↦ by
  have h0 := norm_le_on_closure' (C := 0) (hf.sub hg) (fun z hz ↦ by simp [heq hz]) y hy
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

private lemma ringInverse_one_sub_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Q : E →L[ℝ] E} (hQ : ‖Q‖ ≤ 1 / 2) :
    IsUnit (1 - Q) ∧ ‖Ring.inverse (1 - Q)‖ ≤ 2 := by
  have hQlt : ‖Q‖ < 1 := by linarith
  have hu : IsUnit (1 - Q) := ⟨Units.oneSub Q hQlt, rfl⟩
  have hmul : (1 - Q) * Ring.inverse (1 - Q) = 1 := Ring.mul_inverse_cancel _ hu
  have hinv_eq : Ring.inverse (1 - Q) = 1 + Q * Ring.inverse (1 - Q) := by
    have : Ring.inverse (1 - Q) - Q * Ring.inverse (1 - Q) = 1 := by
      simpa [sub_mul, one_mul] using hmul
    calc Ring.inverse (1 - Q)
        = (Ring.inverse (1 - Q) - Q * Ring.inverse (1 - Q)) + Q * Ring.inverse (1 - Q) := by abel
      _ = 1 + Q * Ring.inverse (1 - Q) := by rw [this]
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : ‖Q * Ring.inverse (1 - Q)‖ ≤ (1 / 2) * ‖Ring.inverse (1 - Q)‖ :=
    (opNorm_comp_le Q (Ring.inverse (1 - Q))).trans
      (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  have htri : ‖Ring.inverse (1 - Q)‖ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖Q * Ring.inverse (1 - Q)‖ := by
    conv_lhs => rw [hinv_eq]
    exact norm_add_le (1 : E →L[ℝ] E) (Q * Ring.inverse (1 - Q))
  exact ⟨hu, by linarith only [htri, h1, h2]⟩

/-! ### Differentiated Graph-Transform Operator -/

section DerivOp

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Differentiated graph-transform operator `v ↦ D(graphOp D u)` evaluated at `(u, v)`. -/
private noncomputable def derivOp {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (u : E → E) (v : E → (E →L[ℝ] E)) (y : E) : E →L[ℝ] E :=
  let ψy := basePush D (y, u y)
  let Ry := unstableRem D (y, u y)
  let C := (fderiv ℝ (basePush D) (y, u y)).comp (inl ℝ E E)
  let Dc := (fderiv ℝ (basePush D) (y, u y)).comp (inr ℝ E E)
  let Ec := (fderiv ℝ (unstableRem D) (y, u y)).comp (inl ℝ E E)
  let Fc := (fderiv ℝ (unstableRem D) (y, u y)).comp (inr ℝ E E)
  (linUnstableInv T T_step y).comp
    ((v ψy).comp (C + Dc.comp (v y)) - (Ec + Fc.comp (v y))) +
    (fderiv ℝ (linUnstableInv T T_step) y).flip (u ψy - Ry)

private lemma derivOp_continuousOn {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {u : E → E} {v : E → (E →L[ℝ] E)}
    (hu_c : ContinuousOn u (closure (tubeOpen T U_M ρ)))
    (hu_b : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u y‖ ≤ fiberRadius M ρ T_step)
    (hv_c : ContinuousOn v (closure (tubeOpen T U_M ρ))) :
    ContinuousOn (derivOp D u v) (closure (tubeOpen T U_M ρ)) := by
  let U : Set E := tubeOpen T U_M ρ
  let K : Set E := closure U
  have hK_sub : K ⊆ tubeClosed T U_M ρ :=
    closure_tubeOpen_subset_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ
  have hUK : U ⊆ K := subset_closure
  have hr1 : ((0 : ℕ) + 1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
  have hpair_c : ContinuousOn (fun y ↦ (y, u y)) K := continuousOn_id.prodMk hu_c
  have hpair_m : MapsTo (fun y ↦ (y, u y)) K (gtDomain D) := fun y hy ↦
    tubeClosed_prod_subset_gtDomain D P ⟨hK_sub hy, mem_closedBall_zero_iff.mpr (hu_b y hy)⟩
  have hψ_c : ContinuousOn (fun y ↦ basePush D (y, u y)) K :=
    (basePush_contDiffOn D).continuousOn.comp hpair_c hpair_m
  have hψ_U : MapsTo (fun y ↦ basePush D (y, u y)) U U := fun y hy ↦
    ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub (hUK hy)) (hu_b y (hUK hy))).2.2.1 hy).2
  have hψ_K : MapsTo (fun y ↦ basePush D (y, u y)) K K :=
    mapsTo_closure_of_continuousOn' hψ_U hψ_c
  have hR_c : ContinuousOn (fun y ↦ unstableRem D (y, u y)) K :=
    (unstableRem_contDiffOn D).continuousOn.comp hpair_c hpair_m
  have hfbp_c : ContinuousOn (fun y ↦ fderiv ℝ (basePush D) (y, u y)) K :=
    ((basePush_contDiffOn D).fderiv_of_isOpen (isOpen_gtDomain D) hr1).continuousOn.comp
      hpair_c hpair_m
  have hfR_c : ContinuousOn (fun y ↦ fderiv ℝ (unstableRem D) (y, u y)) K :=
    ((unstableRem_contDiffOn D).fderiv_of_isOpen (isOpen_gtDomain D) hr1).continuousOn.comp
      hpair_c hpair_m
  have hlin_c : ContinuousOn (linUnstableInv T T_step) K :=
    (linUnstableInv_contDiffOn T T_step).continuousOn.mono fun y hy ↦ (hK_sub hy).1
  have hflin_c : ContinuousOn (fderiv ℝ (linUnstableInv T T_step)) K :=
    ((linUnstableInv_contDiffOn T T_step).fderiv_of_isOpen T.isOpen_V hr1).continuousOn.mono
      fun y hy ↦ (hK_sub hy).1
  have hC_c : ContinuousOn (fun y ↦ (fderiv ℝ (basePush D) (y, u y)).comp (inl ℝ E E)) K :=
    hfbp_c.clm_comp continuousOn_const
  have hDc_c : ContinuousOn (fun y ↦ (fderiv ℝ (basePush D) (y, u y)).comp (inr ℝ E E)) K :=
    hfbp_c.clm_comp continuousOn_const
  have hEc_c : ContinuousOn (fun y ↦ (fderiv ℝ (unstableRem D) (y, u y)).comp (inl ℝ E E)) K :=
    hfR_c.clm_comp continuousOn_const
  have hFc_c : ContinuousOn (fun y ↦ (fderiv ℝ (unstableRem D) (y, u y)).comp (inr ℝ E E)) K :=
    hfR_c.clm_comp continuousOn_const
  have hvψ_c : ContinuousOn (fun y ↦ v (basePush D (y, u y))) K := hv_c.comp hψ_c hψ_K
  have huψ_c : ContinuousOn (fun y ↦ u (basePush D (y, u y))) K := hu_c.comp hψ_c hψ_K
  have hterm1 : ContinuousOn (fun y ↦ (linUnstableInv T T_step y).comp
      ((v (basePush D (y, u y))).comp
          ((fderiv ℝ (basePush D) (y, u y)).comp (inl ℝ E E) +
            ((fderiv ℝ (basePush D) (y, u y)).comp (inr ℝ E E)).comp (v y)) -
        ((fderiv ℝ (unstableRem D) (y, u y)).comp (inl ℝ E E) +
          ((fderiv ℝ (unstableRem D) (y, u y)).comp (inr ℝ E E)).comp (v y)))) K :=
    hlin_c.clm_comp ((hvψ_c.clm_comp (hC_c.add (hDc_c.clm_comp hv_c))).sub
      (hEc_c.add (hFc_c.clm_comp hv_c)))
  have hflip_c : ContinuousOn (fun y ↦ (fderiv ℝ (linUnstableInv T T_step) y).flip) K :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp_continuousOn hflin_c
  have hterm2 : ContinuousOn (fun y ↦ (fderiv ℝ (linUnstableInv T T_step) y).flip
      (u (basePush D (y, u y)) - unstableRem D (y, u y))) K :=
    hflip_c.clm_apply (huψ_c.sub hR_c)
  exact hterm1.add hterm2

private lemma derivOp_bound {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {u : E → E} {v : E → (E →L[ℝ] E)}
    (hu_c : ContinuousOn u (closure (tubeOpen T U_M ρ)))
    (hu_b : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u y‖ ≤ fiberRadius M ρ T_step)
    (hv_b : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖v y‖ ≤ min (1 / 8) ε_cs) :
    ∀ y ∈ closure (tubeOpen T U_M ρ), ‖derivOp D u v y‖ ≤ min (1 / 8) ε_cs := by
  intro y hy
  let U : Set E := tubeOpen T U_M ρ
  let K : Set E := closure U
  let r_w : ℝ := fiberRadius M ρ T_step
  let L₀ : ℝ := min (1 / 8) ε_cs
  set C_base : ℝ := 16 * (M + 2) ^ 2 * (S.Kh + 2)
  set C_err : ℝ := 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1)
  have hder := P.derived
  have hK_sub : K ⊆ tubeClosed T U_M ρ :=
    closure_tubeOpen_subset_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ
  have hUK : U ⊆ K := subset_closure
  have hpair_c : ContinuousOn (fun z ↦ (z, u z)) K := continuousOn_id.prodMk hu_c
  have hpair_m : MapsTo (fun z ↦ (z, u z)) K (gtDomain D) := fun z hz ↦
    tubeClosed_prod_subset_gtDomain D P ⟨hK_sub hz, mem_closedBall_zero_iff.mpr (hu_b z hz)⟩
  have hψ_U : MapsTo (fun z ↦ basePush D (z, u z)) U U := fun z hz ↦
    ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub (hUK hz)) (hu_b z (hUK hz))).2.2.1 hz).2
  have hψ_K : MapsTo (fun z ↦ basePush D (z, u z)) K K :=
    mapsTo_closure_of_continuousOn' hψ_U ((basePush_contDiffOn D).continuousOn.comp hpair_c hpair_m)
  have hpb := fderiv_basePush_unstableRem_bounds D P (hK_sub hy) (hu_b y hy)
  let C := (fderiv ℝ (basePush D) (y, u y)).comp (inl ℝ E E)
  let Dc := (fderiv ℝ (basePush D) (y, u y)).comp (inr ℝ E E)
  let Ec := (fderiv ℝ (unstableRem D) (y, u y)).comp (inl ℝ E E)
  let Fc := (fderiv ℝ (unstableRem D) (y, u y)).comp (inr ℝ E E)
  have hDψ_bd : ‖C + Dc.comp (v y)‖ ≤ C_base / 4 := by
    have h1 : ‖Dc.comp (v y)‖ ≤ (C_err * δ_flow / 16) * L₀ :=
      (opNorm_comp_le _ _).trans (mul_le_mul hpb.2.1 (hv_b y hy) (norm_nonneg _)
        (by have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity))
    have htri := norm_add_le C (Dc.comp (v y))
    nlinarith only [htri, hpb.1, h1, hder.2.2.1, hder.2.2.2.2.2.2.1, hder.1, hder.2.1]
  have hDR_bd : ‖Ec + Fc.comp (v y)‖ ≤ L₀ / 128 := by
    have h1 : ‖Fc.comp (v y)‖ ≤ (C_err * δ_flow / 16) * L₀ :=
      (opNorm_comp_le _ _).trans (mul_le_mul hpb.2.2.2 (hv_b y hy) (norm_nonneg _)
        (by have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity))
    have htri := norm_add_le Ec (Fc.comp (v y))
    nlinarith only [htri, hpb.2.2.1, h1, hder.2.2.2.2.2.1, hder.1, hder.2.1]
  have hterm1 : ‖(linUnstableInv T T_step y).comp
      ((v (basePush D (y, u y))).comp (C + Dc.comp (v y)) - (Ec + Fc.comp (v y)))‖ ≤ L₀ / 4 := by
    have hsub : ‖(v (basePush D (y, u y))).comp (C + Dc.comp (v y)) - (Ec + Fc.comp (v y))‖ ≤
        L₀ * (C_base / 4) + L₀ / 128 := by
      have hc := (opNorm_comp_le (v (basePush D (y, u y))) (C + Dc.comp (v y))).trans
        (mul_le_mul (hv_b _ (hψ_K hy)) hDψ_bd (norm_nonneg _) hder.1.le)
      linarith only [norm_sub_le ((v (basePush D (y, u y))).comp (C + Dc.comp (v y)))
        (Ec + Fc.comp (v y)), hc, hDR_bd]
    have hcomp := (opNorm_comp_le _ _).trans
      (mul_le_mul (linUnstableInv_norm_le D (hK_sub hy)) hsub (norm_nonneg _)
        (by have := S.Kh_pos; positivity))
    nlinarith only [hcomp, hder.2.2.2.2.1, hder.2.2.2.1, hder.1]
  have hterm2 : ‖(fderiv ℝ (linUnstableInv T T_step) y).flip
      (u (basePush D (y, u y)) - unstableRem D (y, u y))‖ ≤ L₀ / 4 := by
    have hfl : ‖(fderiv ℝ (linUnstableInv T T_step) y).flip
        (u (basePush D (y, u y)) - unstableRem D (y, u y))‖ ≤
        ‖fderiv ℝ (linUnstableInv T T_step) y‖ *
          ‖u (basePush D (y, u y)) - unstableRem D (y, u y)‖ := by
      simpa [opNorm_flip] using ((fderiv ℝ (linUnstableInv T T_step) y).flip).le_opNorm
        (u (basePush D (y, u y)) - unstableRem D (y, u y))
    have hrem : ‖unstableRem D (y, u y)‖ ≤ r_w / 4 :=
      (liftFlow_mem_tube_and_unstableRem_le D P (hK_sub hy) (hu_b y hy)).2.2.2.trans
        hder.2.2.2.2.2.2.2.1
    have hfr := mul_fiberRadius_le D.hM D.hρ D.hT_step
    have hrw_le : r_w ≤ ρ := by
      have hrw_nn : 0 ≤ r_w := (fiberRadius_pos D.hM D.hρ).le
      nlinarith only [hfr.1, D.hM, hrw_nn, D.hρ]
    have hdiff_le : ‖u (basePush D (y, u y)) - unstableRem D (y, u y)‖ ≤ 2 * ρ := by
      have ht := norm_sub_le (u (basePush D (y, u y))) (unstableRem D (y, u y))
      have huψ := hu_b _ (hψ_K hy)
      linarith only [ht, huψ, hrem, hrw_le, D.hρ]
    have hfd_bd : ‖fderiv ℝ (linUnstableInv T T_step) y‖ * (2 * ρ) ≤
        Real.exp (2 * T_step * M) * (T_step * M + 1) * δ_flow := by
      have heq : linUnstableInv T T_step =
          fun z ↦ NormedSpace.exp ((-T_step) • S.A₀ (T.π z)) ∘L S.Pu (T.π z) :=
        funext fun z ↦ linUnstableInv_eq T T_step z
      rw [heq]
      exact fderiv_exp_comp_Pu_mul_two_rho_le D (t := -T_step)
        (by rw [abs_neg, abs_of_pos D.hT_step]) (hK_sub hy)
    have hle_Cerr : Real.exp (2 * T_step * M) * (T_step * M + 1) ≤ C_err := by
      have h1 : T_step * M + 1 ≤ (M + 2) * (T_step + 1) := by nlinarith only [D.hM, D.hT_step]
      have h2 : Real.exp (2 * T_step * M) * (T_step * M + 1) ≤
          Real.exp (2 * T_step * M) * ((M + 2) * (T_step + 1)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      have h3 : Real.exp (2 * T_step * M) * (M + 2) ≤
          64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) := by
        have hsq : 1 ≤ (M + 2) ^ 2 := by nlinarith only [D.hM]
        have hM3 : M + 2 ≤ 64 * (M + 2) ^ 3 := by nlinarith only [hsq, D.hM]
        have hE : Real.exp (2 * T_step * M) ≤ Real.exp (2 * T_step * M) + 2 := by linarith
        exact (mul_le_mul hE hM3 (by linarith [D.hM]) (by positivity)).trans_eq (mul_comm _ _)
      have h4 := mul_le_mul_of_nonneg_right h3 (by linarith [D.hT_step] : 0 ≤ T_step + 1)
      have hce : C_err = 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1) := rfl
      nlinarith only [h2, h4, hce]
    have h4 := mul_le_mul_of_nonneg_right hle_Cerr D.hδ_flow.le
    have h5 : ‖(fderiv ℝ (linUnstableInv T T_step) y).flip
        (u (basePush D (y, u y)) - unstableRem D (y, u y))‖ ≤
        Real.exp (2 * T_step * M) * (T_step * M + 1) * δ_flow :=
      hfl.trans ((mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)).trans hfd_bd)
    linarith only [h5, h4, hder.2.2.2.2.2.1, hder.1]
  exact (norm_add_le _ _).trans (by linarith only [hterm1, hterm2, hder.1])

private lemma derivOp_contraction {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs d : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {u : E → E} {v₁ v₂ : E → (E →L[ℝ] E)} (hd : 0 ≤ d)
    (hu_c : ContinuousOn u (closure (tubeOpen T U_M ρ)))
    (hu_b : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u y‖ ≤ fiberRadius M ρ T_step)
    (hv₁_b : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖v₁ y‖ ≤ min (1 / 8) ε_cs)
    (hv₂_b : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖v₂ y‖ ≤ min (1 / 8) ε_cs)
    (hdiff : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖v₂ y - v₁ y‖ ≤ d) :
    ∀ y ∈ closure (tubeOpen T U_M ρ), ‖derivOp D u v₂ y - derivOp D u v₁ y‖ ≤ (1 / 4) * d := by
  intro y hy
  let U : Set E := tubeOpen T U_M ρ
  let K : Set E := closure U
  let L₀ : ℝ := min (1 / 8) ε_cs
  set C_base : ℝ := 16 * (M + 2) ^ 2 * (S.Kh + 2)
  set C_err : ℝ := 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1)
  have hder := P.derived
  have hK_sub : K ⊆ tubeClosed T U_M ρ :=
    closure_tubeOpen_subset_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ
  have hUK : U ⊆ K := subset_closure
  have hpair_c : ContinuousOn (fun z ↦ (z, u z)) K := continuousOn_id.prodMk hu_c
  have hpair_m : MapsTo (fun z ↦ (z, u z)) K (gtDomain D) := fun z hz ↦
    tubeClosed_prod_subset_gtDomain D P ⟨hK_sub hz, mem_closedBall_zero_iff.mpr (hu_b z hz)⟩
  have hψ_U : MapsTo (fun z ↦ basePush D (z, u z)) U U := fun z hz ↦
    ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub (hUK hz)) (hu_b z (hUK hz))).2.2.1 hz).2
  have hψ_K : MapsTo (fun z ↦ basePush D (z, u z)) K K :=
    mapsTo_closure_of_continuousOn' hψ_U ((basePush_contDiffOn D).continuousOn.comp hpair_c hpair_m)
  let ψy : E := basePush D (y, u y)
  let C := (fderiv ℝ (basePush D) (y, u y)).comp (inl ℝ E E)
  let Dc := (fderiv ℝ (basePush D) (y, u y)).comp (inr ℝ E E)
  let Fc := (fderiv ℝ (unstableRem D) (y, u y)).comp (inr ℝ E E)
  have hsplit : derivOp D u v₂ y - derivOp D u v₁ y =
      (linUnstableInv T T_step y).comp
        (((v₂ ψy - v₁ ψy).comp (C + Dc.comp (v₂ y))) +
          ((v₁ ψy).comp (Dc.comp (v₂ y - v₁ y))) - Fc.comp (v₂ y - v₁ y)) := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [derivOp, ψy, C, Dc, Fc, sub_apply, add_apply, comp_apply, map_sub, map_add]
    abel
  rw [hsplit]
  have hpb := fderiv_basePush_unstableRem_bounds D P (hK_sub hy) (hu_b y hy)
  have hDψ_bd : ‖C + Dc.comp (v₂ y)‖ ≤ C_base / 4 := by
    have h1 : ‖Dc.comp (v₂ y)‖ ≤ (C_err * δ_flow / 16) * L₀ :=
      (opNorm_comp_le _ _).trans (mul_le_mul hpb.2.1 (hv₂_b y hy) (norm_nonneg _)
        (by have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity))
    nlinarith only [norm_add_le C (Dc.comp (v₂ y)), hpb.1, h1, hder.2.2.1, hder.2.2.2.2.2.2.1,
      hder.1, hder.2.1]
  have h1 : ‖(v₂ ψy - v₁ ψy).comp (C + Dc.comp (v₂ y))‖ ≤ d * (C_base / 4) :=
    (opNorm_comp_le _ _).trans (mul_le_mul (hdiff ψy (hψ_K hy)) hDψ_bd (norm_nonneg _) hd)
  have h2 : ‖(v₁ ψy).comp (Dc.comp (v₂ y - v₁ y))‖ ≤ L₀ * ((C_err * δ_flow / 16) * d) := by
    have hDc : ‖Dc.comp (v₂ y - v₁ y)‖ ≤ (C_err * δ_flow / 16) * d :=
      (opNorm_comp_le _ _).trans (mul_le_mul hpb.2.1 (hdiff y hy) (norm_nonneg _)
        (by have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity))
    exact (opNorm_comp_le _ _).trans (mul_le_mul (hv₁_b ψy (hψ_K hy)) hDc (norm_nonneg _) hder.1.le)
  have h3 : ‖Fc.comp (v₂ y - v₁ y)‖ ≤ (C_err * δ_flow / 16) * d :=
    (opNorm_comp_le _ _).trans (mul_le_mul hpb.2.2.2 (hdiff y hy) (norm_nonneg _)
      (by have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity))
  have hinner : ‖(v₂ ψy - v₁ ψy).comp (C + Dc.comp (v₂ y)) +
      (v₁ ψy).comp (Dc.comp (v₂ y - v₁ y)) - Fc.comp (v₂ y - v₁ y)‖ ≤
      (C_base / 4 + 1) * d := by
    have ht1 := norm_sub_le ((v₂ ψy - v₁ ψy).comp (C + Dc.comp (v₂ y)) +
      (v₁ ψy).comp (Dc.comp (v₂ y - v₁ y))) (Fc.comp (v₂ y - v₁ y))
    have ht2 := norm_add_le ((v₂ ψy - v₁ ψy).comp (C + Dc.comp (v₂ y)))
      ((v₁ ψy).comp (Dc.comp (v₂ y - v₁ y)))
    have hCe_nn : 0 ≤ C_err * δ_flow / 16 := by
      have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity
    have hsmall : (L₀ + 1) * (C_err * δ_flow / 16) ≤ 1 := by
      nlinarith only [hder.1, hder.2.1, hder.2.2.2.2.2.2.1, hCe_nn]
    nlinarith only [ht1, ht2, h1, h2, h3, hsmall, hd]
  have hlin := linUnstableInv_norm_le D (hK_sub hy)
  have hcomp := (opNorm_comp_le _ _).trans
    (mul_le_mul hlin hinner (norm_nonneg _) (by have := S.Kh_pos; positivity))
  have hlamC := hder.2.2.2.2.1
  have hlam1 := hder.2.2.2.1
  nlinarith only [hcomp, hlamC, hlam1, hd]

private lemma derivOp_eq_fderiv_graphOp {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {u : E → E} {v : E → (E →L[ℝ] E)}
    (hu_b : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u y‖ ≤ fiberRadius M ρ T_step)
    (hv_d : ∀ y ∈ tubeOpen T U_M ρ, HasFDerivAt u (v y) y) :
    ∀ y ∈ tubeOpen T U_M ρ, fderiv ℝ (graphOp D u) y = derivOp D u v y := by
  intro y hy
  let U : Set E := tubeOpen T U_M ρ
  let K : Set E := closure U
  have hU_open : IsOpen U := isOpen_tubeOpen T D.hUM_open ρ
  have hUK : U ⊆ K := subset_closure
  have hK_sub : K ⊆ tubeClosed T U_M ρ :=
    closure_tubeOpen_subset_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
  have hyK : y ∈ K := hUK hy
  have hpair_m : (y, u y) ∈ gtDomain D :=
    tubeClosed_prod_subset_gtDomain D P ⟨hK_sub hyK, mem_closedBall_zero_iff.mpr (hu_b y hyK)⟩
  let ψ : E → E := fun z ↦ basePush D (z, u z)
  let R : E → E := fun z ↦ unstableRem D (z, u z)
  have hψU : ψ y ∈ U :=
    ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub hyK) (hu_b y hyK)).2.2.1 hy).2
  have hlin_d : DifferentiableAt ℝ (linUnstableInv T T_step) y :=
    (((linUnstableInv_contDiffOn T T_step).of_le hr1).contDiffAt
      (T.isOpen_V.mem_nhds (hK_sub hyK).1)).differentiableAt one_ne_zero
  have hbp_d : DifferentiableAt ℝ (basePush D) (y, u y) :=
    (((basePush_contDiffOn D).of_le hr1).contDiffAt
      ((isOpen_gtDomain D).mem_nhds hpair_m)).differentiableAt one_ne_zero
  have hR_d : DifferentiableAt ℝ (unstableRem D) (y, u y) :=
    (((unstableRem_contDiffOn D).of_le hr1).contDiffAt
      ((isOpen_gtDomain D).mem_nhds hpair_m)).differentiableAt one_ne_zero
  have hpair_fd : HasFDerivAt (fun z ↦ (z, u z))
      ((ContinuousLinearMap.id ℝ E).prod (v y)) y :=
    (hasFDerivAt_id y).prodMk (hv_d y hy)
  have hψ_fd : HasFDerivAt ψ
      ((fderiv ℝ (basePush D) (y, u y)).comp ((ContinuousLinearMap.id ℝ E).prod (v y))) y :=
    hbp_d.hasFDerivAt.comp y hpair_fd
  have hRy_fd : HasFDerivAt R
      ((fderiv ℝ (unstableRem D) (y, u y)).comp ((ContinuousLinearMap.id ℝ E).prod (v y))) y :=
    hR_d.hasFDerivAt.comp y hpair_fd
  have hgo_fd : HasFDerivAt (graphOp D u)
      ((linUnstableInv T T_step y).comp
        ((v (ψ y)).comp
            ((fderiv ℝ (basePush D) (y, u y)).comp ((ContinuousLinearMap.id ℝ E).prod (v y))) -
          (fderiv ℝ (unstableRem D) (y, u y)).comp ((ContinuousLinearMap.id ℝ E).prod (v y))) +
        (fderiv ℝ (linUnstableInv T T_step) y).flip (u (ψ y) - R y)) y := by
    have heq : graphOp D u = fun z ↦ linUnstableInv T T_step z ((u ∘ ψ - R) z) :=
      funext fun z ↦ graphOp_eq D u z
    rw [heq]
    exact hlin_d.hasFDerivAt.clm_apply (((hv_d (ψ y) hψU).comp y hψ_fd).sub hRy_fd)
  rw [hgo_fd.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  have hid : ((ContinuousLinearMap.id ℝ E).prod (v y)) w = (w, v y w) := rfl
  have hsplit : ((w : E), v y w) = inl ℝ E E w + inr ℝ E E (v y w) := by
    ext <;> simp
  simp only [derivOp, ψ, R, add_apply, comp_apply, sub_apply, hid, hsplit, map_add, map_sub]

/-! ### $C^1$ Regularity of the Graph Fixed Point -/

/-- The continuous fixed point `u_star` of `graphOp D` is `ContDiffExtOn K U 1`, with continuous
derivative extension `v_star` solving `v_star y = derivOp D u_star v_star y` on `K`. -/
private theorem u_star_contDiffExtOn_one {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {u_star : E → E} {u_seq : ℕ → E → E}
    (hu_step : ∀ n, u_seq (n + 1) = graphOp D (u_seq n))
    (hu_cd : ∀ n, ContDiffExtOn (closure (tubeOpen T U_M ρ)) (tubeOpen T U_M ρ) r (u_seq n))
    (hu_C0 : ∀ n, ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u_seq n y‖ ≤ fiberRadius M ρ T_step)
    (hu_C1 : ∀ n, ∀ y ∈ tubeOpen T U_M ρ, ‖fderiv ℝ (u_seq n) y‖ ≤ min (1 / 8) ε_cs)
    (htend_unif : TendstoUniformlyOn u_seq u_star atTop (closure (tubeOpen T U_M ρ)))
    (hu_cont : ContinuousOn u_star (closure (tubeOpen T U_M ρ)))
    (hu_star_C0 : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u_star y‖ ≤ fiberRadius M ρ T_step) :
    ∃ v_star : E → (E →L[ℝ] E),
      ContinuousOn v_star (closure (tubeOpen T U_M ρ)) ∧
      (∀ y ∈ closure (tubeOpen T U_M ρ), ‖v_star y‖ ≤ min (1 / 8) ε_cs) ∧
      (∀ y ∈ tubeOpen T U_M ρ, HasFDerivAt u_star (v_star y) y) ∧
      (∀ y ∈ closure (tubeOpen T U_M ρ), v_star y = derivOp D u_star v_star y) := by
  let U : Set E := tubeOpen T U_M ρ
  let K : Set E := closure U
  let r_w : ℝ := fiberRadius M ρ T_step
  let L₀ : ℝ := min (1 / 8) ε_cs
  have hder := P.derived
  have hU_open : IsOpen U := isOpen_tubeOpen T D.hUM_open ρ
  have hUK : U ⊆ K := subset_closure
  have hK_sub : K ⊆ tubeClosed T U_M ρ :=
    closure_tubeOpen_subset_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ
  have hK_comp : IsCompact K :=
    (isCompact_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ).of_isClosed_subset
      isClosed_closure hK_sub
  -- Construct the unique continuous fixed point `v_star` of `derivOp D u_star` via Picard iteration
  let w_seq : ℕ → E → (E →L[ℝ] E) :=
    fun n ↦ Nat.rec (fun _ ↦ 0) (fun _ prev ↦ derivOp D u_star prev) n
  have hw_inv : ∀ n, ContinuousOn (w_seq n) K ∧ ∀ y ∈ K, ‖w_seq n y‖ ≤ L₀ := by
    intro n
    induction n with
    | zero => exact ⟨continuousOn_const, fun _ _ ↦ by
      dsimp [w_seq]; simp only [norm_zero]; exact hder.1.le⟩
    | succ n ih =>
      exact ⟨derivOp_continuousOn D P hu_cont hu_star_C0 ih.1,
        derivOp_bound D P hu_cont hu_star_C0 ih.2⟩
  have hw_step : ∀ n, ∀ y ∈ K, ‖w_seq (n + 1) y - w_seq n y‖ ≤ (1 / 4 : ℝ) ^ n * L₀ := by
    intro n
    induction n with
    | zero => intro y hy; simpa [w_seq] using (hw_inv 1).2 y hy
    | succ n ih =>
      have hc := derivOp_contraction D P (d := (1 / 4 : ℝ) ^ n * L₀) (by have := hder.1; positivity)
        hu_cont hu_star_C0 (hw_inv n).2 (hw_inv (n + 1)).2 ih
      intro y hy
      calc ‖w_seq (n + 2) y - w_seq (n + 1) y‖
          ≤ (1 / 4) * ((1 / 4 : ℝ) ^ n * L₀) := hc y hy
        _ = (1 / 4 : ℝ) ^ (n + 1) * L₀ := by ring
  let v_star : E → (E →L[ℝ] E) := fun y ↦ limUnder atTop (fun n ↦ w_seq n y)
  have hw_tend_pt : ∀ y ∈ K, Tendsto (fun n ↦ w_seq n y) atTop (𝓝 (v_star y)) := fun y hy ↦ by
    have hcauchy : CauchySeq (fun n ↦ w_seq n y) :=
      cauchySeq_of_le_geometric (1 / 4 : ℝ) L₀ (by norm_num) fun n ↦ by
        rw [dist_eq_norm, norm_sub_rev, mul_comm]; exact hw_step n y hy
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
  have hw_tail : ∀ n, ∀ y ∈ K, ‖w_seq n y - v_star y‖ ≤ (4 / 3) * (1 / 4 : ℝ) ^ n * L₀ := by
    intro n y hy
    have hd := dist_le_of_le_geometric_of_tendsto (1 / 4 : ℝ) L₀ (by norm_num)
      (fun k ↦ by rw [dist_eq_norm, norm_sub_rev, mul_comm]; exact hw_step k y hy)
      (hw_tend_pt y hy) n
    rw [dist_eq_norm] at hd
    have heq : L₀ * (1 / 4 : ℝ) ^ n / (1 - 1 / 4) = (4 / 3) * (1 / 4 : ℝ) ^ n * L₀ := by ring
    rwa [heq] at hd
  have hw_unif : TendstoUniformlyOn w_seq v_star atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Tendsto (fun n : ℕ ↦ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ n * L₀) atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)
      simpa using (hp.const_mul (4 / 3 : ℝ)).mul_const L₀
    filter_upwards [(tendsto_order.mp h0).2 ε hε] with n hn y hy
    rw [dist_eq_norm, norm_sub_rev]
    exact (hw_tail n y hy).trans_lt hn
  have hv_star_c : ContinuousOn v_star K :=
    hw_unif.continuousOn (Eventually.of_forall fun n ↦ (hw_inv n).1).frequently
  have hv_star_b : ∀ y ∈ K, ‖v_star y‖ ≤ L₀ := fun y hy ↦
    le_of_tendsto (hw_tend_pt y hy).norm (Eventually.of_forall fun n ↦ (hw_inv n).2 y hy)
  have hv_star_fix : ∀ y ∈ K, v_star y = derivOp D u_star v_star y := fun y hy ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    have h0 : Tendsto (fun n : ℕ ↦ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ n * L₀) atTop (𝓝 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)
      simpa using (hp.const_mul (4 / 3 : ℝ)).mul_const L₀
    obtain ⟨n, hn⟩ := ((tendsto_order.mp h0).2 (ε / 2) (half_pos hε)).exists
    have hcon := derivOp_contraction D P (d := (4 / 3) * (1 / 4 : ℝ) ^ n * L₀)
      (by have := hder.1; positivity)
      hu_cont hu_star_C0 (hw_inv n).2 hv_star_b
      (fun z hz ↦ by rw [norm_sub_rev]; exact hw_tail n z hz) y hy
    have h1 : ‖w_seq (n + 1) y - v_star y‖ ≤ (4 / 3) * (1 / 4 : ℝ) ^ n * L₀ := by
      have hpow : (1 / 4 : ℝ) ^ (n + 1) ≤ (1 / 4 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
      have := hw_tail (n + 1) y hy
      nlinarith only [this, hpow, hder.1]
    rw [dist_eq_norm]
    have hsp : v_star y - derivOp D u_star v_star y =
        (v_star y - w_seq (n + 1) y) +
          (derivOp D u_star (w_seq n) y - derivOp D u_star v_star y) := by
      change v_star y - derivOp D u_star v_star y =
        (v_star y - derivOp D u_star (w_seq n) y) + _
      abel
    rw [hsp]
    have htri := norm_add_le (v_star y - w_seq (n + 1) y)
      (derivOp D u_star (w_seq n) y - derivOp D u_star v_star y)
    have hr1 : ‖v_star y - w_seq (n + 1) y‖ = ‖w_seq (n + 1) y - v_star y‖ := norm_sub_rev _ _
    have hr2 : ‖derivOp D u_star (w_seq n) y - derivOp D u_star v_star y‖ =
        ‖derivOp D u_star v_star y - derivOp D u_star (w_seq n) y‖ := norm_sub_rev _ _
    rw [hr1, hr2] at htri
    linarith only [htri, h1, hcon, hn, hε]
  -- Extract continuous derivative extensions `v_seq n` of `u_seq n` on `K`
  have hv_ex : ∀ n, ∃ v : E → (E →L[ℝ] E),
      ContinuousOn v K ∧ (∀ y ∈ U, HasFDerivAt (u_seq n) (v y) y) ∧ (∀ y ∈ K, ‖v y‖ ≤ L₀) := by
    intro n
    obtain ⟨_, v, hvd, hvc⟩ := contDiffExtOn_succ_iff.mp ((hu_cd n).of_le D.hr)
    have hvc : ContinuousOn v K := contDiffExtOn_zero_iff.mp hvc
    refine ⟨v, hvc, hvd, norm_le_on_closure' hvc fun y hy ↦ ?_⟩
    rw [← (hvd y hy).fderiv]
    exact hu_C1 n y hy
  choose v_seq hv_c hv_d hv_b using hv_ex
  -- Show `v_seq (n + 1) y = derivOp D (u_seq n) (v_seq n) y` for all `y ∈ K`
  have hv_rec : ∀ n, ∀ y ∈ K, v_seq (n + 1) y = derivOp D (u_seq n) (v_seq n) y := fun n ↦
    eqOn_closure_of_continuousOn' (hv_c (n + 1))
      (derivOp_continuousOn D P (hu_cd n).continuousOn (hu_C0 n) (hv_c n)) fun y hy ↦ by
      rw [← (hv_d (n + 1) y hy).fderiv, hu_step n]
      exact derivOp_eq_fderiv_graphOp D P (hu_C0 n) (hv_d n) y hy
  -- Handle `K = ∅` vs `K.Nonempty`
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨v_star, hv_star_c, hv_star_b, fun y hy ↦ (hK_emp ▸ hUK hy).elim, hv_star_fix⟩
  -- Prove uniform convergence `derivOp D (u_seq n) v_star → derivOp D u_star v_star` on `K`
  have hδ_unif : TendstoUniformlyOn (fun n ↦ derivOp D (u_seq n) v_star)
      (derivOp D u_star v_star) atTop K := by
    -- Uniform convergence of `ψ_n y = basePush D (y, u_seq n y)` to `ψ_star y` on `K`
    let B_rw : Set E := closedBall 0 r_w
    let S2 : Set (E × E) := K ×ˢ B_rw
    have hS2_comp : IsCompact S2 := hK_comp.prod (isCompact_closedBall 0 r_w)
    have hS2_sub : S2 ⊆ gtDomain D := fun p hp ↦
      tubeClosed_prod_subset_gtDomain D P ⟨hK_sub hp.1, hp.2⟩
    have hbp_uc : UniformContinuousOn (basePush D) S2 :=
      hS2_comp.uniformContinuousOn_of_continuous ((basePush_contDiffOn D).continuousOn.mono hS2_sub)
    let ψ_n : ℕ → E → E := fun n y ↦ basePush D (y, u_seq n y)
    let ψ_star : E → E := fun y ↦ basePush D (y, u_star y)
    have hψ_K_n : ∀ n, MapsTo (ψ_n n) K K := fun n ↦
      mapsTo_closure_of_continuousOn'
        (fun y hy ↦ ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub (hUK hy))
          (hu_C0 n y (hUK hy))).2.2.1 hy).2)
        ((basePush_contDiffOn D).continuousOn.comp (continuousOn_id.prodMk (hu_cd n).continuousOn)
          fun y hy ↦ hS2_sub ⟨hy, mem_closedBall_zero_iff.mpr (hu_C0 n y hy)⟩)
    have hψ_K_star : MapsTo ψ_star K K :=
      mapsTo_closure_of_continuousOn'
        (fun y hy ↦ ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub (hUK hy))
          (hu_star_C0 y (hUK hy))).2.2.1 hy).2)
        ((basePush_contDiffOn D).continuousOn.comp (continuousOn_id.prodMk hu_cont)
          fun y hy ↦ hS2_sub ⟨hy, mem_closedBall_zero_iff.mpr (hu_star_C0 y hy)⟩)
    have hψ_unif : TendstoUniformlyOn ψ_n ψ_star atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hbp_uc ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp htend_unif) δ hδ] with n hn y hy
      have hdist_pair : dist (y, u_star y) (y, u_seq n y) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact hn y hy
      exact huc (y, u_star y) ⟨hy, mem_closedBall_zero_iff.mpr (hu_star_C0 y hy)⟩
        (y, u_seq n y) ⟨hy, mem_closedBall_zero_iff.mpr (hu_C0 n y hy)⟩ hdist_pair
    -- Uniform convergence of `u_seq n (ψ_n n y)` and `v_star (ψ_n n y)` on `K`
    have hu_uc : UniformContinuousOn u_star K := hK_comp.uniformContinuousOn_of_continuous hu_cont
    have hv_uc : UniformContinuousOn v_star K := hK_comp.uniformContinuousOn_of_continuous hv_star_c
    have huψ_unif : TendstoUniformlyOn (fun n y ↦ u_seq n (ψ_n n y))
        (fun y ↦ u_star (ψ_star y)) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (ε / 2) (half_pos hε)
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp htend_unif) (ε / 2) (half_pos hε),
        (Metric.tendstoUniformlyOn_iff.mp hψ_unif) δ hδ] with n hn1 hn2 y hy
      calc dist (u_star (ψ_star y)) (u_seq n (ψ_n n y))
          ≤ dist (u_star (ψ_star y)) (u_star (ψ_n n y)) +
            dist (u_star (ψ_n n y)) (u_seq n (ψ_n n y)) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add
            (huc _ (hψ_K_star hy) _ (hψ_K_n n hy) (hn2 y hy)) (hn1 _ (hψ_K_n n hy))
        _ = ε := add_halves ε
    have hvψ_unif : TendstoUniformlyOn (fun n y ↦ v_star (ψ_n n y))
        (fun y ↦ v_star (ψ_star y)) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hv_uc ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hψ_unif) δ hδ] with n hn y hy
      exact huc _ (hψ_K_star hy) _ (hψ_K_n n hy) (hn y hy)
    -- Apply Heine-Cantor on the 5-tuple compact product `S5`
    let B_L : Set (E →L[ℝ] E) := closedBall 0 L₀
    let S5 : Set (((E × E) × E) × ((E →L[ℝ] E) × (E →L[ℝ] E))) :=
      ((K ×ˢ B_rw) ×ˢ B_rw) ×ˢ (B_L ×ˢ B_L)
    have hS5_comp : IsCompact S5 :=
      ((hS2_comp.prod (isCompact_closedBall 0 r_w)).prod
        ((isCompact_closedBall 0 L₀).prod (isCompact_closedBall 0 L₀)))
    let Φ_op : (((E × E) × E) × ((E →L[ℝ] E) × (E →L[ℝ] E))) → (E →L[ℝ] E) := fun q ↦
      let y := q.1.1.1
      let p := q.1.1
      let z := q.1.2
      let Z₁ := q.2.1
      let Z₂ := q.2.2
      (linUnstableInv T T_step y).comp
        (Z₂.comp ((fderiv ℝ (basePush D) p).comp (inl ℝ E E) +
            ((fderiv ℝ (basePush D) p).comp (inr ℝ E E)).comp Z₁) -
          ((fderiv ℝ (unstableRem D) p).comp (inl ℝ E E) +
            ((fderiv ℝ (unstableRem D) p).comp (inr ℝ E E)).comp Z₁)) +
        (fderiv ℝ (linUnstableInv T T_step) y).flip (z - unstableRem D p)
    have hΦ_cont : ContinuousOn Φ_op S5 := by
      have hr1 : ((0 : ℕ) + 1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
      have hp_c : ContinuousOn (fun q : (((E × E) × E) × ((E →L[ℝ] E) × (E →L[ℝ] E))) ↦ q.1.1) S5 :=
        (continuous_fst.comp continuous_fst).continuousOn
      have hp_m : MapsTo (fun q : (((E × E) × E) × ((E →L[ℝ] E) × (E →L[ℝ] E))) ↦ q.1.1)
          S5 (gtDomain D) := fun q hq ↦ hS2_sub hq.1.1
      have hy_c : ContinuousOn
          (fun q : (((E × E) × E) × ((E →L[ℝ] E) × (E →L[ℝ] E))) ↦ q.1.1.1) S5 :=
        (continuous_fst.comp (continuous_fst.comp continuous_fst)).continuousOn
      have hy_m : MapsTo (fun q : (((E × E) × E) × ((E →L[ℝ] E) × (E →L[ℝ] E))) ↦ q.1.1.1)
          S5 T.V := fun q hq ↦ (hK_sub hq.1.1.1).1
      have hfbp : ContinuousOn (fun q ↦ fderiv ℝ (basePush D) q.1.1) S5 :=
        ((basePush_contDiffOn D).fderiv_of_isOpen (isOpen_gtDomain D) hr1).continuousOn.comp
          hp_c hp_m
      have hfR : ContinuousOn (fun q ↦ fderiv ℝ (unstableRem D) q.1.1) S5 :=
        ((unstableRem_contDiffOn D).fderiv_of_isOpen (isOpen_gtDomain D) hr1).continuousOn.comp
          hp_c hp_m
      have hR : ContinuousOn (fun q ↦ unstableRem D q.1.1) S5 :=
        (unstableRem_contDiffOn D).continuousOn.comp hp_c hp_m
      have hlin : ContinuousOn (fun q ↦ linUnstableInv T T_step q.1.1.1) S5 :=
        (linUnstableInv_contDiffOn T T_step).continuousOn.comp hy_c hy_m
      have hflin : ContinuousOn (fun q ↦ (fderiv ℝ (linUnstableInv T T_step) q.1.1.1).flip) S5 :=
        (ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp_continuousOn
          (((linUnstableInv_contDiffOn T T_step).fderiv_of_isOpen T.isOpen_V hr1).continuousOn.comp
            hy_c hy_m)
      have hZ1 : ContinuousOn (fun q : (((E × E) × E) × ((E →L[ℝ] E) × (E →L[ℝ] E))) ↦ q.2.1) S5 :=
        (continuous_fst.comp continuous_snd).continuousOn
      have hZ2 : ContinuousOn (fun q : (((E × E) × E) × ((E →L[ℝ] E) × (E →L[ℝ] E))) ↦ q.2.2) S5 :=
        (continuous_snd.comp continuous_snd).continuousOn
      have hz : ContinuousOn (fun q : (((E × E) × E) × ((E →L[ℝ] E) × (E →L[ℝ] E))) ↦ q.1.2) S5 :=
        (continuous_snd.comp continuous_fst).continuousOn
      exact (hlin.clm_comp ((hZ2.clm_comp ((hfbp.clm_comp continuousOn_const).add
          ((hfbp.clm_comp continuousOn_const).clm_comp hZ1))).sub
        ((hfR.clm_comp continuousOn_const).add
          ((hfR.clm_comp continuousOn_const).clm_comp hZ1)))).add (hflin.clm_apply (hz.sub hR))
    have hΦ_uc : UniformContinuousOn Φ_op S5 := hS5_comp.uniformContinuousOn_of_continuous hΦ_cont
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hΦ_uc ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp htend_unif) δ hδ,
      (Metric.tendstoUniformlyOn_iff.mp huψ_unif) δ hδ,
      (Metric.tendstoUniformlyOn_iff.mp hvψ_unif) δ hδ] with n hn1 hn2 hn3 y hy
    let q_star : (((E × E) × E) × ((E →L[ℝ] E) × (E →L[ℝ] E))) :=
      (((y, u_star y), u_star (ψ_star y)), (v_star y, v_star (ψ_star y)))
    let q_n : (((E × E) × E) × ((E →L[ℝ] E) × (E →L[ℝ] E))) :=
      (((y, u_seq n y), u_seq n (ψ_n n y)), (v_star y, v_star (ψ_n n y)))
    have hqs : q_star ∈ S5 :=
      ⟨⟨⟨hy, mem_closedBall_zero_iff.mpr (hu_star_C0 y hy)⟩,
        mem_closedBall_zero_iff.mpr (hu_star_C0 _ (hψ_K_star hy))⟩,
        ⟨mem_closedBall_zero_iff.mpr (hv_star_b y hy),
        mem_closedBall_zero_iff.mpr (hv_star_b _ (hψ_K_star hy))⟩⟩
    have hqn : q_n ∈ S5 :=
      ⟨⟨⟨hy, mem_closedBall_zero_iff.mpr (hu_C0 n y hy)⟩,
        mem_closedBall_zero_iff.mpr (hu_C0 n _ (hψ_K_n n hy))⟩,
        ⟨mem_closedBall_zero_iff.mpr (hv_star_b y hy),
        mem_closedBall_zero_iff.mpr (hv_star_b _ (hψ_K_n n hy))⟩⟩
    have hdist_q : dist q_star q_n < δ := by
      simp only [q_star, q_n, Prod.dist_eq, dist_self, max_lt_iff]
      exact ⟨⟨⟨hδ, hn1 y hy⟩, hn2 y hy⟩, ⟨hδ, hn3 y hy⟩⟩
    exact huc q_star hqs q_n hqn hdist_q
  -- Contraction recursion for `e n = sSup {‖v_seq n y - v_star y‖ | y ∈ K}`
  let e : ℕ → ℝ := fun n ↦ sSup ((fun y ↦ ‖v_seq n y - v_star y‖) '' K)
  let δ : ℕ → ℝ := fun n ↦
    sSup ((fun y ↦ ‖derivOp D (u_seq n) v_star y - derivOp D u_star v_star y‖) '' K)
  have he_bdd : ∀ n, BddAbove ((fun y ↦ ‖v_seq n y - v_star y‖) '' K) := fun n ↦
    (hK_comp.image_of_continuousOn ((hv_c n).sub hv_star_c).norm).bddAbove
  have hδ_bdd : ∀ n,
      BddAbove ((fun y ↦ ‖derivOp D (u_seq n) v_star y - derivOp D u_star v_star y‖) '' K) :=
    fun n ↦ (hK_comp.image_of_continuousOn
      ((derivOp_continuousOn D P (hu_cd n).continuousOn (hu_C0 n) hv_star_c).sub
        (derivOp_continuousOn D P hu_cont hu_star_C0 hv_star_c)).norm).bddAbove
  have he_nn : ∀ n, 0 ≤ e n := fun n ↦ by
    obtain ⟨y₀, hy₀⟩ := hK_ne
    exact (norm_nonneg _).trans (le_csSup (he_bdd n) ⟨y₀, hy₀, rfl⟩)
  have hδ_nn : ∀ n, 0 ≤ δ n := fun n ↦ by
    obtain ⟨y₀, hy₀⟩ := hK_ne
    exact (norm_nonneg _).trans (le_csSup (hδ_bdd n) ⟨y₀, hy₀, rfl⟩)
  have he_rec : ∀ n, e (n + 1) ≤ δ n + (1 / 4 : ℝ) * e n := fun n ↦ by
    refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [hv_rec n y hy, hv_star_fix y hy]
    have hsp : derivOp D (u_seq n) (v_seq n) y - derivOp D u_star v_star y =
        (derivOp D (u_seq n) (v_seq n) y - derivOp D (u_seq n) v_star y) +
          (derivOp D (u_seq n) v_star y - derivOp D u_star v_star y) := by abel
    rw [hsp]
    have hcon := derivOp_contraction D P (he_nn n) (hu_cd n).continuousOn (hu_C0 n)
      hv_star_b (hv_b n) (fun z hz ↦ le_csSup (he_bdd n) ⟨z, hz, rfl⟩) y hy
    have hδy : ‖derivOp D (u_seq n) v_star y - derivOp D u_star v_star y‖ ≤ δ n :=
      le_csSup (hδ_bdd n) ⟨y, hy, rfl⟩
    linarith only [norm_add_le (derivOp D (u_seq n) (v_seq n) y - derivOp D (u_seq n) v_star y)
      (derivOp D (u_seq n) v_star y - derivOp D u_star v_star y), hcon, hδy]
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hδ_unif) (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nn n)]
    have hle : δ n ≤ ε / 2 := csSup_le (hK_ne.image _) fun _ ⟨y, hy, hr⟩ ↦ by
      rw [← hr]
      dsimp only
      rw [← dist_eq_norm, dist_comm]
      exact (hN n hn y hy).le
    linarith
  have he_tend : Tendsto e atTop (𝓝 0) :=
    tendsto_zero_of_le_add_mul he_nn (by norm_num) (by norm_num) he_rec hδ_tend
  have hv_unif : TendstoUniformlyOn v_seq v_star atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp he_tend) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn y hy ↦ ?_⟩
    have hlt : e n < ε := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (he_nn n)] at h
    rw [dist_comm, dist_eq_norm]
    exact (le_csSup (he_bdd n) ⟨y, hUK hy, rfl⟩).trans_lt hlt
  have hu_pt : ∀ y ∈ U, Tendsto (fun n ↦ u_seq n y) atTop (𝓝 (u_star y)) := fun y hy ↦
    htend_unif.tendsto_at (hUK hy)
  exact ⟨v_star, hv_star_c, hv_star_b,
    fun y hy ↦ hasFDerivAt_of_tendstoUniformlyOn hU_open hv_unif
      (fun n y hy ↦ hv_d n y hy) hu_pt hy,
    hv_star_fix⟩

/-! ### Higher-Order $C^r$ Regularity Bootstrap -/

/-- Auxiliary operator $Q(q, Z)$ in the solved derivative equation for `u_star`. -/
private noncomputable def gtQ {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (q : (E × E) × E) (Z : E →L[ℝ] E) : E →L[ℝ] E :=
  linUnstableInv T T_step q.1.1 *
    (Z * ((fderiv ℝ (basePush D) q.1).comp (inr ℝ E E)) -
      (fderiv ℝ (unstableRem D) q.1).comp (inr ℝ E E))

/-- Auxiliary right-hand side operator in the solved derivative equation for `u_star`. -/
private noncomputable def gtRHS {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (q : (E × E) × E) (Z : E →L[ℝ] E) : E →L[ℝ] E :=
  linUnstableInv T T_step q.1.1 *
    (Z * ((fderiv ℝ (basePush D) q.1).comp (inl ℝ E E)) -
      (fderiv ℝ (unstableRem D) q.1).comp (inl ℝ E E)) +
    (fderiv ℝ (linUnstableInv T T_step) q.1.1).flip (q.2 - unstableRem D q.1)

/-- Solved derivative-iteration map `ℱ(q, Z) = (1 - Q(q, Z))⁻¹ * RHS(q, Z)`. -/
private noncomputable def gtF {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (x : ((E × E) × E) × (E →L[ℝ] E)) : E →L[ℝ] E :=
  Ring.inverse (1 - gtQ D x.1 x.2) * gtRHS D x.1 x.2

/-- Open domain where `x.1.1 ∈ gtDomain D` and `‖gtQ D x.1 x.2‖ < 1 / 2`. -/
private def gtW {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') :
    Set (((E × E) × E) × (E →L[ℝ] E)) :=
  {x | x.1.1 ∈ gtDomain D ∧ ‖gtQ D x.1 x.2‖ < 1 / 2}

/-- Openness of `gtW D` and `C^{r - 1}` smoothness of `gtF D` on `gtW D`. -/
private lemma gtF_contDiffOn {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') :
    IsOpen (gtW D) ∧ ContDiffOn ℝ (r - 1 : ℕ) (gtF D) (gtW D) := by
  have hrm : (((r - 1 : ℕ) : WithTop ℕ∞) + 1) ≤ r := by
    have h1 : (r - 1) + 1 = r := Nat.sub_add_cancel D.hr
    exact_mod_cast h1.le
  have hrm_le : ((r - 1 : ℕ) : WithTop ℕ∞) ≤ r := by exact_mod_cast Nat.sub_le r 1
  have hW_gt_open : IsOpen {x : (((E × E) × E) × (E →L[ℝ] E)) | x.1.1 ∈ gtDomain D} :=
    (isOpen_gtDomain D).preimage (continuous_fst.comp continuous_fst)
  have hQ_cd_gt : ContDiffOn ℝ (r - 1 : ℕ)
      (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦ gtQ D x.1 x.2)
      {x | x.1.1 ∈ gtDomain D} := by
    have hgt_m : MapsTo (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦ x.1.1)
        {x | x.1.1 ∈ gtDomain D} (gtDomain D) := fun _ hx ↦ hx
    have hV_m : MapsTo (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦ x.1.1.1)
        {x | x.1.1 ∈ gtDomain D} T.V := fun _ hx ↦ (gtDomain_eq D ▸ hx).1
    have hfbp : ContDiffOn ℝ (r - 1 : ℕ) (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦
        (fderiv ℝ (basePush D) x.1.1).comp (inr ℝ E E)) {x | x.1.1 ∈ gtDomain D} :=
      (((basePush_contDiffOn D).fderiv_of_isOpen (isOpen_gtDomain D) hrm).comp
        (contDiff_fst.comp contDiff_fst).contDiffOn hgt_m).clm_comp contDiffOn_const
    have hfR : ContDiffOn ℝ (r - 1 : ℕ) (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦
        (fderiv ℝ (unstableRem D) x.1.1).comp (inr ℝ E E)) {x | x.1.1 ∈ gtDomain D} :=
      (((unstableRem_contDiffOn D).fderiv_of_isOpen (isOpen_gtDomain D) hrm).comp
        (contDiff_fst.comp contDiff_fst).contDiffOn hgt_m).clm_comp contDiffOn_const
    have hlin : ContDiffOn ℝ (r - 1 : ℕ) (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦
        linUnstableInv T T_step x.1.1.1) {x | x.1.1 ∈ gtDomain D} :=
      ((linUnstableInv_contDiffOn T T_step).of_le hrm_le).comp
        (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).contDiffOn hV_m
    exact hlin.mul ((contDiff_snd.contDiffOn.mul hfbp).sub hfR)
  have hW_open : IsOpen (gtW D) := by
    have heq : gtW D = {x | x.1.1 ∈ gtDomain D} ∩
        (fun x ↦ ‖gtQ D x.1 x.2‖) ⁻¹' Iio (1 / 2) := by
      ext x; simp [gtW]
    rw [heq]
    exact hQ_cd_gt.continuousOn.norm.isOpen_inter_preimage hW_gt_open isOpen_Iio
  have hℱ_cd : ContDiffOn ℝ (r - 1 : ℕ) (gtF D) (gtW D) := by
    have hW_gt : gtW D ⊆ {x | x.1.1 ∈ gtDomain D} := fun _ hx ↦ hx.1
    have hgt_m : MapsTo (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦ x.1.1)
        (gtW D) (gtDomain D) := fun _ hx ↦ hx.1
    have hV_m : MapsTo (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦ x.1.1.1) (gtW D) T.V :=
      fun _ hx ↦ (gtDomain_eq D ▸ hx.1).1
    have hQ_W : ContDiffOn ℝ (r - 1 : ℕ)
        (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦ gtQ D x.1 x.2) (gtW D) :=
      hQ_cd_gt.mono hW_gt
    have hinv_W : ContDiffOn ℝ (r - 1 : ℕ)
        (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦ Ring.inverse (1 - gtQ D x.1 x.2)) (gtW D) := by
      intro x hx
      have hu : IsUnit (1 - gtQ D x.1 x.2) := (ringInverse_one_sub_norm_le hx.2.le).1
      have hri : ContDiffAt ℝ (r - 1 : ℕ) Ring.inverse (1 - gtQ D x.1 x.2) :=
        (contDiffAt_ringInverse ℝ hu.unit).of_le
          (WithTop.coe_le_coe.mpr (le_top : ((r - 1 : ℕ) : ℕ∞) ≤ ⊤))
      exact hri.comp_contDiffWithinAt x ((contDiffOn_const.sub hQ_W) x hx)
    have hfbp : ContDiffOn ℝ (r - 1 : ℕ) (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦
        (fderiv ℝ (basePush D) x.1.1).comp (inl ℝ E E)) (gtW D) :=
      (((basePush_contDiffOn D).fderiv_of_isOpen (isOpen_gtDomain D) hrm).comp
        (contDiff_fst.comp contDiff_fst).contDiffOn hgt_m).clm_comp contDiffOn_const
    have hfR : ContDiffOn ℝ (r - 1 : ℕ) (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦
        (fderiv ℝ (unstableRem D) x.1.1).comp (inl ℝ E E)) (gtW D) :=
      (((unstableRem_contDiffOn D).fderiv_of_isOpen (isOpen_gtDomain D) hrm).comp
        (contDiff_fst.comp contDiff_fst).contDiffOn hgt_m).clm_comp contDiffOn_const
    have hR : ContDiffOn ℝ (r - 1 : ℕ) (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦
        unstableRem D x.1.1) (gtW D) :=
      ((unstableRem_contDiffOn D).of_le hrm_le).comp
        (contDiff_fst.comp contDiff_fst).contDiffOn hgt_m
    have hlin : ContDiffOn ℝ (r - 1 : ℕ) (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦
        linUnstableInv T T_step x.1.1.1) (gtW D) :=
      ((linUnstableInv_contDiffOn T T_step).of_le hrm_le).comp
        (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).contDiffOn hV_m
    have hflin : ContDiffOn ℝ (r - 1 : ℕ) (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦
        (fderiv ℝ (linUnstableInv T T_step) x.1.1.1).flip) (gtW D) :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E E).toContinuousLinearMap.contDiff.comp_contDiffOn
        (((linUnstableInv_contDiffOn T T_step).fderiv_of_isOpen T.isOpen_V hrm).comp
          (contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).contDiffOn hV_m)
    have hRHS_W : ContDiffOn ℝ (r - 1 : ℕ)
        (fun x : (((E × E) × E) × (E →L[ℝ] E)) ↦ gtRHS D x.1 x.2) (gtW D) :=
      (hlin.mul ((contDiff_snd.contDiffOn.mul hfbp).sub hfR)).add
        (hflin.clm_apply ((contDiff_snd.comp contDiff_fst).contDiffOn.sub hR))
    exact hinv_W.mul hRHS_W
  exact ⟨hW_open, hℱ_cd⟩

/-- Partial derivative bound `‖D₂ (gtF D) (q, Z)‖ ≤ lam * C_base / 2` for `2 ≤ r`. -/
private lemma gtF_D2_bound {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    (hr2 : 2 ≤ r) {q : (E × E) × E} {Z : E →L[ℝ] E}
    (hq_mem : q.1.1 ∈ tubeClosed T U_M ρ)
    (hq_w : ‖q.1.2‖ ≤ fiberRadius M ρ T_step)
    (hW_mem : (q, Z) ∈ gtW D)
    (hℱ_bd : ‖gtF D (q, Z)‖ ≤ min (1 / 8) ε_cs) :
    ‖(fderiv ℝ (gtF D) (q, Z)).comp (inr ℝ ((E × E) × E) (E →L[ℝ] E))‖ ≤
      S.Kh * Real.exp (-S.α * T_step) * (16 * (M + 2) ^ 2 * (S.Kh + 2)) / 2 := by
  let L₀ : ℝ := min (1 / 8) ε_cs
  set C_base : ℝ := 16 * (M + 2) ^ 2 * (S.Kh + 2)
  set C_err : ℝ := 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1)
  let lam : ℝ := S.Kh * Real.exp (-S.α * T_step)
  have hder := P.derived
  have hW_cd := gtF_contDiffOn D
  have hinv_u := ringInverse_one_sub_norm_le hW_mem.2.le
  let B := linUnstableInv T T_step q.1.1
  let C := (fderiv ℝ (basePush D) q.1).comp (inl ℝ E E)
  let Dc := (fderiv ℝ (basePush D) q.1).comp (inr ℝ E E)
  let I_inv : E →L[ℝ] E := Ring.inverse (1 - gtQ D q Z)
  have hQ_slice : HasFDerivAt (fun Z' ↦ 1 - gtQ D q Z')
      (-(mulLeftRight ℝ (E →L[ℝ] E) B Dc)) Z := by
    have hlin_Q : HasFDerivAt (fun Z' ↦ B * Z' * Dc)
        (mulLeftRight ℝ (E →L[ℝ] E) B Dc) Z :=
      (mulLeftRight ℝ (E →L[ℝ] E) B Dc).hasFDerivAt
    have heq : (fun Z' ↦ 1 - gtQ D q Z') =
        fun Z' ↦ (1 + B * ((fderiv ℝ (unstableRem D) q.1).comp (inr ℝ E E))) -
          (B * Z' * Dc) := by
      funext Z'
      simp only [gtQ, B, Dc, mul_sub, mul_assoc]
      abel
    rw [heq]
    exact (hasFDerivAt_const _ Z).sub hlin_Q |>.congr_fderiv (by simp)
  have hinv_slice : HasFDerivAt (fun Z' ↦ Ring.inverse (1 - gtQ D q Z'))
      ((mulLeftRight ℝ (E →L[ℝ] E) I_inv I_inv).comp (mulLeftRight ℝ (E →L[ℝ] E) B Dc)) Z := by
    have hri := hasFDerivAt_ringInverse (𝕜 := ℝ) hinv_u.1.unit
    rw [hinv_u.1.unit_spec] at hri
    have hcomp := hri.comp Z hQ_slice
    have hu_inv : ((hinv_u.1.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = I_inv := by
      rw [← Ring.inverse_unit, hinv_u.1.unit_spec]
    refine hcomp.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro H
    simp only [comp_apply, neg_apply, map_neg, neg_neg, mulLeftRight_apply, hu_inv]
  have hRHS_slice : HasFDerivAt (fun Z' ↦ gtRHS D q Z') (mulLeftRight ℝ (E →L[ℝ] E) B C) Z := by
    have hlin_R : HasFDerivAt (fun Z' ↦ B * Z' * C)
        (mulLeftRight ℝ (E →L[ℝ] E) B C) Z :=
      (mulLeftRight ℝ (E →L[ℝ] E) B C).hasFDerivAt
    have heq : (fun Z' ↦ gtRHS D q Z') =
        fun Z' ↦ (B * Z' * C) +
          ((fderiv ℝ (linUnstableInv T T_step) q.1.1).flip (q.2 - unstableRem D q.1) -
            B * ((fderiv ℝ (unstableRem D) q.1).comp (inl ℝ E E))) := by
      funext Z'
      simp only [gtRHS, B, C, mul_sub, mul_assoc]
      abel
    rw [heq]
    exact hlin_R.add_const _
  have hslice := hinv_slice.clm_comp hRHS_slice
  have hfeq : (fun Z' ↦ (Ring.inverse (1 - gtQ D q Z')).comp (gtRHS D q Z')) =
      fun Z' ↦ gtF D (q, Z') := by
    funext Z'; exact (mul_def _ _).symm
  rw [hfeq] at hslice
  have hℱ_d : DifferentiableAt ℝ (gtF D) (q, Z) := by
    have hr1_ne : ((r - 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by
      have : r - 1 ≠ 0 := by omega
      exact_mod_cast this
    exact (hW_cd.2.contDiffAt (hW_cd.1.mem_nhds hW_mem)).differentiableAt hr1_ne
  have hcomp_slice : HasFDerivAt (fun Z' ↦ gtF D (q, Z'))
      ((fderiv ℝ (gtF D) (q, Z)).comp (inr ℝ ((E × E) × E) (E →L[ℝ] E))) Z := by
    have hpair : HasFDerivAt (fun Z' : E →L[ℝ] E ↦ (q, Z'))
        (inr ℝ ((E × E) × E) (E →L[ℝ] E)) Z :=
      (hasFDerivAt_const q Z).prodMk (hasFDerivAt_id Z)
    exact hℱ_d.hasFDerivAt.comp Z hpair
  have hD2_eq := hcomp_slice.unique hslice
  rw [hD2_eq]
  have hpb := fderiv_basePush_unstableRem_bounds D P hq_mem hq_w
  have hB_bd : ‖B‖ ≤ lam := linUnstableInv_norm_le D hq_mem
  refine opNorm_le_bound _ (by have := S.Kh_pos; have := hder.2.2.1; positivity) fun H ↦ ?_
  have hterm1 : ‖I_inv * (B * H * Dc) * gtF D (q, Z)‖ ≤
      2 * (lam * ‖H‖ * (C_err * δ_flow / 16)) * L₀ := by
    have hBH : ‖B * H‖ ≤ lam * ‖H‖ :=
      (opNorm_comp_le B H).trans (mul_le_mul_of_nonneg_right hB_bd (norm_nonneg H))
    have hBHDc : ‖B * H * Dc‖ ≤ lam * ‖H‖ * (C_err * δ_flow / 16) :=
      (opNorm_comp_le (B * H) Dc).trans
        (mul_le_mul hBH hpb.2.1 (norm_nonneg _) (by have := S.Kh_pos; positivity))
    have h1 : ‖I_inv * (B * H * Dc)‖ ≤ 2 * (lam * ‖H‖ * (C_err * δ_flow / 16)) :=
      (opNorm_comp_le I_inv (B * H * Dc)).trans
        (mul_le_mul hinv_u.2 hBHDc (norm_nonneg _) (by norm_num))
    exact (opNorm_comp_le _ _).trans (mul_le_mul h1 hℱ_bd (norm_nonneg _)
      (by have := S.Kh_pos; have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity))
  have hterm2 : ‖I_inv * (B * H * C)‖ ≤ 2 * (lam * ‖H‖ * (C_base / 8)) := by
    have hBH : ‖B * H‖ ≤ lam * ‖H‖ :=
      (opNorm_comp_le B H).trans (mul_le_mul_of_nonneg_right hB_bd (norm_nonneg H))
    have hBHC : ‖B * H * C‖ ≤ lam * ‖H‖ * (C_base / 8) :=
      (opNorm_comp_le (B * H) C).trans
        (mul_le_mul hBH hpb.1 (norm_nonneg _) (by have := S.Kh_pos; positivity))
    exact (opNorm_comp_le I_inv (B * H * C)).trans
      (mul_le_mul hinv_u.2 hBHC (norm_nonneg _) (by norm_num))
  have hlam_nn : 0 ≤ lam := by have := S.Kh_pos; positivity
  have hH_nn : 0 ≤ ‖H‖ := norm_nonneg H
  have hcoeff : 2 * (C_err * δ_flow / 16) * L₀ + 2 * (C_base / 8) ≤ C_base / 2 := by
    have hCe_nn : 0 ≤ C_err * δ_flow / 16 := by
      have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity
    nlinarith only [hder.1, hder.2.1, hder.2.2.1, hder.2.2.2.2.2.2.1, hCe_nn]
  have hfin : 2 * (lam * ‖H‖ * (C_err * δ_flow / 16)) * L₀ +
      2 * (lam * ‖H‖ * (C_base / 8)) ≤ lam * C_base / 2 * ‖H‖ := by
    have h1 := mul_le_mul_of_nonneg_left hcoeff (mul_nonneg hlam_nn hH_nn)
    linarith only [h1]
  have htri := norm_add_le (I_inv * (B * H * Dc) * gtF D (q, Z)) (I_inv * (B * H * C))
  have h_eq2 : (fderiv ℝ (fun Z' ↦ gtF D (q, Z')) Z) H =
      I_inv * (B * H * Dc) * gtF D (q, Z) + I_inv * (B * H * C) := by
    rw [hslice.fderiv]
    apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, comp_apply, compL_apply, flip_apply, mulLeftRight_apply,
      mul_def, gtF, I_inv]
    abel
  rw [← hslice.fderiv, h_eq2]
  linarith only [htri, hterm1, hterm2, hfin]

/-- Bootstraps `ContDiffExtOn K U 1 u_star` to `ContDiffExtOn K U r u_star` using
`contDiffExtOn_compFixedPoint` on the solved derivative equation `v_star = ℱ(p, v_star ∘ ψ)`. -/
private theorem u_star_contDiffExtOn_r {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs)
    {u_star : E → E} {v_star : E → (E →L[ℝ] E)}
    (hu_cont : ContinuousOn u_star (closure (tubeOpen T U_M ρ)))
    (hu_C0 : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖u_star y‖ ≤ fiberRadius M ρ T_step)
    (hv_cont : ContinuousOn v_star (closure (tubeOpen T U_M ρ)))
    (hv_b : ∀ y ∈ closure (tubeOpen T U_M ρ), ‖v_star y‖ ≤ min (1 / 8) ε_cs)
    (hv_d : ∀ y ∈ tubeOpen T U_M ρ, HasFDerivAt u_star (v_star y) y)
    (hv_fix : ∀ y ∈ closure (tubeOpen T U_M ρ), v_star y = derivOp D u_star v_star y) :
    ContDiffExtOn (closure (tubeOpen T U_M ρ)) (tubeOpen T U_M ρ) r u_star := by
  let U : Set E := tubeOpen T U_M ρ
  let K : Set E := closure U
  let r_w : ℝ := fiberRadius M ρ T_step
  let L₀ : ℝ := min (1 / 8) ε_cs
  set C_base : ℝ := 16 * (M + 2) ^ 2 * (S.Kh + 2)
  set C_err : ℝ := 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1)
  let lam : ℝ := S.Kh * Real.exp (-S.α * T_step)
  have hder := P.derived
  have hU_open : IsOpen U := isOpen_tubeOpen T D.hUM_open ρ
  have hUK : U ⊆ K := subset_closure
  have hK_sub : K ⊆ tubeClosed T U_M ρ :=
    closure_tubeOpen_subset_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ
  have hK_comp : IsCompact K :=
    (isCompact_tubeClosed T D.hK₀_comp D.hK₀_sub D.hM₀_clUM D.h2ρ_lt_δ).of_isClosed_subset
      isClosed_closure hK_sub
  let ψ : E → E := fun y ↦ basePush D (y, u_star y)
  have hψU : MapsTo ψ U U := fun y hy ↦
    ((liftFlow_mem_tube_and_unstableRem_le D P (hK_sub (hUK hy)) (hu_C0 y (hUK hy))).2.2.1 hy).2
  have hpair_m : MapsTo (fun y ↦ (y, u_star y)) K (gtDomain D) := fun y hy ↦
    tubeClosed_prod_subset_gtDomain D P ⟨hK_sub hy, mem_closedBall_zero_iff.mpr (hu_C0 y hy)⟩
  have hψ_cont : ContinuousOn ψ K :=
    (basePush_contDiffOn D).continuousOn.comp (continuousOn_id.prodMk hu_cont) hpair_m
  have hψK : MapsTo ψ K K := mapsTo_closure_of_continuousOn' hψU hψ_cont
  let p_map : E → ((E × E) × E) := fun y ↦ ((y, u_star y), u_star (ψ y))
  have hQ_norm_lt : ∀ y ∈ K, ∀ Z ∈ closedBall (0 : E →L[ℝ] E) L₀,
      ‖gtQ D (p_map y) Z‖ < 1 / 2 := by
    intro y hy Z hZ
    have hZb : ‖Z‖ ≤ L₀ := mem_closedBall_zero_iff.mp hZ
    have hpb := fderiv_basePush_unstableRem_bounds D P (hK_sub hy) (hu_C0 y hy)
    have h1 : ‖Z * ((fderiv ℝ (basePush D) (y, u_star y)).comp (inr ℝ E E))‖ ≤
        L₀ * (C_err * δ_flow / 16) :=
      (opNorm_comp_le _ _).trans (mul_le_mul hZb hpb.2.1 (norm_nonneg _) hder.1.le)
    have h2 : ‖Z * ((fderiv ℝ (basePush D) (y, u_star y)).comp (inr ℝ E E)) -
        (fderiv ℝ (unstableRem D) (y, u_star y)).comp (inr ℝ E E)‖ ≤
        (L₀ + 1) * (C_err * δ_flow / 16) := by
      have ht := norm_sub_le (Z * ((fderiv ℝ (basePush D) (y, u_star y)).comp (inr ℝ E E)))
        ((fderiv ℝ (unstableRem D) (y, u_star y)).comp (inr ℝ E E))
      nlinarith only [ht, h1, hpb.2.2.2]
    have hlin := (linUnstableInv_norm_le D (hK_sub hy)).trans hder.2.2.2.1
    have h3 : ‖gtQ D (p_map y) Z‖ ≤ (1 / 64) * ((L₀ + 1) * (C_err * δ_flow / 16)) :=
      (opNorm_comp_le _ _).trans (mul_le_mul hlin h2 (norm_nonneg _) (by norm_num))
    have hCe_nn : 0 ≤ C_err * δ_flow / 16 := by
      have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity
    nlinarith only [h3, hder.1, hder.2.1, hder.2.2.2.2.2.2.1, hCe_nn]
  have hW_sub : (p_map '' K) ×ˢ closedBall (0 : E →L[ℝ] E) L₀ ⊆ gtW D := by
    rintro ⟨q, Z⟩ ⟨⟨y, hy, rfl⟩, hZ⟩
    exact ⟨hpair_m hy, hQ_norm_lt y hy Z hZ⟩
  obtain ⟨hW_open, hℱ_cd⟩ := gtF_contDiffOn D
  have hℱ_maps : ∀ y ∈ K, ∀ Z ∈ closedBall (0 : E →L[ℝ] E) L₀,
      gtF D (p_map y, Z) ∈ closedBall (0 : E →L[ℝ] E) L₀ := by
    intro y hy Z hZ
    have hinv := (ringInverse_one_sub_norm_le (hQ_norm_lt y hy Z hZ).le).2
    rw [mem_closedBall_zero_iff] at hZ ⊢
    have hpb := fderiv_basePush_unstableRem_bounds D P (hK_sub hy) (hu_C0 y hy)
    have hRHS_1 : ‖linUnstableInv T T_step y *
        (Z * ((fderiv ℝ (basePush D) (y, u_star y)).comp (inl ℝ E E)) -
          (fderiv ℝ (unstableRem D) (y, u_star y)).comp (inl ℝ E E))‖ ≤ L₀ / 8 := by
      have h1 : ‖Z * ((fderiv ℝ (basePush D) (y, u_star y)).comp (inl ℝ E E))‖ ≤
          L₀ * (C_base / 8) :=
        (opNorm_comp_le _ _).trans (mul_le_mul hZ hpb.1 (norm_nonneg _) hder.1.le)
      have hsub : ‖Z * ((fderiv ℝ (basePush D) (y, u_star y)).comp (inl ℝ E E)) -
          (fderiv ℝ (unstableRem D) (y, u_star y)).comp (inl ℝ E E)‖ ≤
          L₀ * (C_base / 8) + C_err * δ_flow / 8 := by
        linarith only [norm_sub_le (Z * ((fderiv ℝ (basePush D) (y, u_star y)).comp (inl ℝ E E)))
          ((fderiv ℝ (unstableRem D) (y, u_star y)).comp (inl ℝ E E)), h1, hpb.2.2.1]
      have hcomp : ‖linUnstableInv T T_step y *
          (Z * ((fderiv ℝ (basePush D) (y, u_star y)).comp (inl ℝ E E)) -
            (fderiv ℝ (unstableRem D) (y, u_star y)).comp (inl ℝ E E))‖ ≤
          S.Kh * Real.exp (-S.α * T_step) * (L₀ * (C_base / 8) + C_err * δ_flow / 8) :=
        (opNorm_comp_le _ _).trans
          (mul_le_mul (linUnstableInv_norm_le D (hK_sub hy)) hsub (norm_nonneg _)
            (by have := S.Kh_pos; positivity))
      have hlam_nn : 0 ≤ S.Kh * Real.exp (-S.α * T_step) := by have := S.Kh_pos; positivity
      nlinarith only [hcomp, hder.2.2.2.2.1, hder.2.2.2.1, hder.2.2.2.2.2.1, hder.1, hlam_nn]
    have hRHS_2 : ‖(fderiv ℝ (linUnstableInv T T_step) y).flip
        (u_star (ψ y) - unstableRem D (y, u_star y))‖ ≤ L₀ / 4 := by
      have hfl : ‖(fderiv ℝ (linUnstableInv T T_step) y).flip
          (u_star (ψ y) - unstableRem D (y, u_star y))‖ ≤
          ‖fderiv ℝ (linUnstableInv T T_step) y‖ *
            ‖u_star (ψ y) - unstableRem D (y, u_star y)‖ := by
        simpa [opNorm_flip] using ((fderiv ℝ (linUnstableInv T T_step) y).flip).le_opNorm
          (u_star (ψ y) - unstableRem D (y, u_star y))
      have hrem : ‖unstableRem D (y, u_star y)‖ ≤ r_w / 4 :=
        (liftFlow_mem_tube_and_unstableRem_le D P (hK_sub hy) (hu_C0 y hy)).2.2.2.trans
          hder.2.2.2.2.2.2.2.1
      have hfr := mul_fiberRadius_le D.hM D.hρ D.hT_step
      have hrw_le : r_w ≤ ρ := by
        have hrw_nn : 0 ≤ r_w := (fiberRadius_pos D.hM D.hρ).le
        nlinarith only [hfr.1, D.hM, hrw_nn, D.hρ]
      have hdiff_le : ‖u_star (ψ y) - unstableRem D (y, u_star y)‖ ≤ 2 * ρ := by
        linarith only [norm_sub_le (u_star (ψ y)) (unstableRem D (y, u_star y)),
          hu_C0 _ (hψK hy), hrem, hrw_le, D.hρ]
      have hfd_bd : ‖fderiv ℝ (linUnstableInv T T_step) y‖ * (2 * ρ) ≤
          Real.exp (2 * T_step * M) * (T_step * M + 1) * δ_flow := by
        have heq : linUnstableInv T T_step =
            fun z ↦ NormedSpace.exp ((-T_step) • S.A₀ (T.π z)) ∘L S.Pu (T.π z) :=
          funext fun z ↦ linUnstableInv_eq T T_step z
        rw [heq]
        exact fderiv_exp_comp_Pu_mul_two_rho_le D (t := -T_step)
          (by rw [abs_neg, abs_of_pos D.hT_step]) (hK_sub hy)
      have hle_Cerr : Real.exp (2 * T_step * M) * (T_step * M + 1) ≤ C_err := by
        have h1 : T_step * M + 1 ≤ (M + 2) * (T_step + 1) := by nlinarith only [D.hM, D.hT_step]
        have h2 : Real.exp (2 * T_step * M) * (T_step * M + 1) ≤
            Real.exp (2 * T_step * M) * ((M + 2) * (T_step + 1)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        have h3 : Real.exp (2 * T_step * M) * (M + 2) ≤
            64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) := by
          have hsq : 1 ≤ (M + 2) ^ 2 := by nlinarith only [D.hM]
          have hM3 : M + 2 ≤ 64 * (M + 2) ^ 3 := by nlinarith only [hsq, D.hM]
          have hE : Real.exp (2 * T_step * M) ≤ Real.exp (2 * T_step * M) + 2 := by linarith
          exact (mul_le_mul hE hM3 (by linarith [D.hM]) (by positivity)).trans_eq (mul_comm _ _)
        have h4 := mul_le_mul_of_nonneg_right h3 (by linarith [D.hT_step] : 0 ≤ T_step + 1)
        have hce : C_err = 64 * (M + 2) ^ 3 * (Real.exp (2 * T_step * M) + 2) * (T_step + 1) := rfl
        nlinarith only [h2, h4, hce]
      have h4 := mul_le_mul_of_nonneg_right hle_Cerr D.hδ_flow.le
      have h5 := hfl.trans ((mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _)).trans hfd_bd)
      linarith only [h5, h4, hder.2.2.2.2.2.1, hder.1]
    have hRHS_bd : ‖gtRHS D (p_map y) Z‖ ≤ (3 / 8) * L₀ :=
      (norm_add_le _ _).trans (by linarith only [hRHS_1, hRHS_2])
    have hprod := (opNorm_comp_le (Ring.inverse (1 - gtQ D (p_map y) Z))
      (gtRHS D (p_map y) Z)).trans
      (mul_le_mul hinv hRHS_bd (norm_nonneg _) (by norm_num))
    exact hprod.trans (by linarith only [hder.1])
  have hv_ℱ_fix : ∀ y ∈ K, v_star y = gtF D (p_map y, v_star (ψ y)) := by
    intro y hy
    have hQlt := hQ_norm_lt y hy (v_star (ψ y)) (mem_closedBall_zero_iff.mpr (hv_b _ (hψK hy)))
    have hu := (ringInverse_one_sub_norm_le hQlt.le).1
    have hlin_eq : (1 - gtQ D (p_map y) (v_star (ψ y))) * v_star y =
        gtRHS D (p_map y) (v_star (ψ y)) := by
      have hfx := hv_fix y hy
      rw [sub_mul, one_mul]
      apply ContinuousLinearMap.ext
      intro w
      have hfxw := congrFun (congrArg DFunLike.coe hfx) w
      simp only [gtQ, gtRHS, derivOp, p_map, ψ, mul_def, comp_apply, sub_apply, add_apply,
        map_sub, map_add] at hfxw ⊢
      nth_rw 1 [hfxw]
      abel
    calc v_star y = (Ring.inverse (1 - gtQ D (p_map y) (v_star (ψ y))) *
            (1 - gtQ D (p_map y) (v_star (ψ y)))) * v_star y := by
          rw [Ring.inverse_mul_cancel _ hu, one_mul]
      _ = Ring.inverse (1 - gtQ D (p_map y) (v_star (ψ y))) *
            ((1 - gtQ D (p_map y) (v_star (ψ y))) * v_star y) := by rw [mul_assoc]
      _ = gtF D (p_map y, v_star (ψ y)) := by rw [hlin_eq]; rfl
  have hψ_deriv_bd : ∀ y ∈ U, ‖fderiv ℝ ψ y‖ ≤ C_base := by
    intro y hy
    have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast D.hr
    have hbp_d : DifferentiableAt ℝ (basePush D) (y, u_star y) :=
      (((basePush_contDiffOn D).of_le hr1).contDiffAt
        ((isOpen_gtDomain D).mem_nhds (hpair_m (hUK hy)))).differentiableAt one_ne_zero
    have hψ_fd : HasFDerivAt ψ ((fderiv ℝ (basePush D) (y, u_star y)).comp
        ((ContinuousLinearMap.id ℝ E).prod (v_star y))) y :=
      hbp_d.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk (hv_d y hy))
    have hsplit : (fderiv ℝ (basePush D) (y, u_star y)).comp
        ((ContinuousLinearMap.id ℝ E).prod (v_star y)) =
        (fderiv ℝ (basePush D) (y, u_star y)).comp (inl ℝ E E) +
          ((fderiv ℝ (basePush D) (y, u_star y)).comp (inr ℝ E E)).comp (v_star y) := by
      apply ContinuousLinearMap.ext; intro w
      have hsp : (w, v_star y w) = inl ℝ E E w + inr ℝ E E (v_star y w) := by ext <;> simp
      simp only [add_apply, comp_apply, ContinuousLinearMap.prod_apply, id_apply, hsp, map_add]
    rw [hψ_fd.fderiv, hsplit]
    have hpb := fderiv_basePush_unstableRem_bounds D P (hK_sub (hUK hy)) (hu_C0 y (hUK hy))
    have h1 : ‖((fderiv ℝ (basePush D) (y, u_star y)).comp (inr ℝ E E)).comp (v_star y)‖ ≤
        (C_err * δ_flow / 16) * L₀ :=
      (opNorm_comp_le _ _).trans (mul_le_mul hpb.2.1 (hv_b y (hUK hy)) (norm_nonneg _)
        (by have := D.hM; have := D.hT_step; have := D.hδ_flow; positivity))
    nlinarith only [norm_add_le ((fderiv ℝ (basePush D) (y, u_star y)).comp (inl ℝ E E))
      (((fderiv ℝ (basePush D) (y, u_star y)).comp (inr ℝ E E)).comp (v_star y)),
      hpb.1, h1, hder.2.2.1, hder.2.2.2.2.2.2.1, hder.1, hder.2.1]
  have hboot : ∀ m : ℕ, m ≤ r → ContDiffExtOn K U m u_star := by
    intro m
    induction m with
    | zero => intro _; exact contDiffExtOn_zero_iff.mpr hu_cont
    | succ m ihm =>
      intro hm
      refine contDiffExtOn_succ_iff.mpr ⟨hu_cont, v_star, hv_d, ?_⟩
      cases m with
      | zero => exact contDiffExtOn_zero_iff.mpr hv_cont
      | succ j =>
        have hj1_le_r : j + 1 ≤ r := Nat.le_trans (Nat.le_succ _) hm
        have hj1_le_rm1 : j + 1 ≤ r - 1 := Nat.le_sub_of_add_le hm
        have hu_j1 : ContDiffExtOn K U (j + 1) u_star := ihm hj1_le_r
        have hpair_j1 : ContDiffExtOn K U (j + 1) (fun y ↦ (y, u_star y)) :=
          (contDiffExtOn_id hUK (j + 1)).prodMk hu_j1
        have hψ_j1 : ContDiffExtOn K U (j + 1) ψ :=
          comp_contDiffExtOn (isOpen_gtDomain D) hpair_m hUK
            ((basePush_contDiffOn D).of_le (by exact_mod_cast hj1_le_r)) hpair_j1
        have hp_j1 : ContDiffExtOn K U (j + 1) p_map :=
          hpair_j1.prodMk (hψ_j1.comp_self hψK hψU hu_j1)
        have hκC : (lam * C_base / 2) * C_base ^ (j + 1) < 1 := by
          have hCb1 : 1 ≤ C_base := by linarith only [hder.2.2.1]
          have hpow_le : C_base ^ (j + 2) ≤ C_base ^ r := pow_le_pow_right₀ hCb1 hm
          have hlam_nn : 0 ≤ lam := by have := S.Kh_pos; positivity
          have heq : (lam * C_base / 2) * C_base ^ (j + 1) =
              (1 / 2) * (lam * C_base ^ (j + 2)) := by
            ring
          rw [heq]
          have hmul : lam * C_base ^ (j + 2) ≤ lam * C_base ^ r :=
            mul_le_mul_of_nonneg_left hpow_le hlam_nn
          linarith only [hmul, P.hlam]
        exact contDiffExtOn_compFixedPoint hU_open hK_comp hW_open hW_sub hder.1.le
          (by linarith only [hder.2.2.1]) (by have := S.Kh_pos; have := hder.2.2.1; positivity)
          hκC hψU hψ_j1 (fun _ ↦ hψ_deriv_bd) hp_j1
          (hℱ_cd.of_le (by exact_mod_cast hj1_le_rm1)) hℱ_maps
          (fun _ y hy Z hZ ↦ gtF_D2_bound D P (by omega) (hK_sub hy) (hu_C0 y hy)
            (hW_sub ⟨⟨y, hy, rfl⟩, hZ⟩) (mem_closedBall_zero_iff.mp (hℱ_maps y hy Z hZ)))
          hv_cont (fun y hy ↦ mem_closedBall_zero_iff.mpr (hv_b y hy)) hv_ℱ_fix
  exact hboot r le_rfl

/-- Existence of the $C^r$ Fenichel center-stable graph fixed point `u_star` on
`U = tubeOpen T U_M ρ` extending continuously to `K = closure U` with `ContDiffExtOn K U r u_star`
and uniform $C^0$ and $C^1$ bounds. -/
theorem exists_smooth_graphOp_fixedPoint {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow ε_cs : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F')
    (P : GraphTransformParams D ε_cs) :
    let U := tubeOpen T U_M ρ
    let K := closure U
    let r_w := fiberRadius M ρ T_step
    let L₀ := min (1 / 8) ε_cs
    ∃ u_star : E → E,
      ContDiffExtOn K U r u_star ∧
      (∀ y ∈ K, ‖u_star y‖ ≤ r_w) ∧
      (∀ y ∈ U, ‖fderiv ℝ u_star y‖ ≤ L₀) ∧
      (∀ y ∈ K, u_star y = graphOp D u_star y) ∧
      (∀ y ∈ K, S.Pu (T.π y) (u_star y) = u_star y) ∧
      (∀ y ∈ K, u_star (projCS T y) = u_star y) := by
  intro U K r_w L₀
  obtain ⟨u_star, u_seq, _, hu_step, hu_cd, hu_C0, hu_C1, _, _, htend_unif, hu_cont,
    hu_star_C0, hu_fix, hu_Pu, hu_proj⟩ := exists_graphOp_fixedPoint D P
  obtain ⟨v_star, hv_c, hv_b, hv_d, hv_fix⟩ := u_star_contDiffExtOn_one D P hu_step hu_cd hu_C0
    hu_C1 htend_unif hu_cont hu_star_C0
  have hu_cd_r : ContDiffExtOn K U r u_star :=
    u_star_contDiffExtOn_r D P hu_cont hu_star_C0 hv_c hv_b hv_d hv_fix
  have hu_C1_star : ∀ y ∈ U, ‖fderiv ℝ u_star y‖ ≤ L₀ := fun y hy ↦ by
    rw [(hv_d y hy).fderiv]
    exact hv_b y (subset_closure hy)
  exact ⟨u_star, hu_cd_r, hu_star_C0, hu_C1_star, hu_fix, hu_Pu, hu_proj⟩

end DerivOp

end PaperLib.Dynamics
