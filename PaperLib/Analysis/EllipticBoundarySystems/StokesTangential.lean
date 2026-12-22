/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesNormal
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.Trace.Kernel
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Tangential Differentiation of the Weak Flattened Half-Space Stokes System

Tangential differentiation (`tangential_diff_comp_zero`, `tangential_diff_comp_tang`) for
weak solutions of `IsWeakFlattenedStokes` on `H = normalHalfSpace 0`. -/

public section
noncomputable section

open scoped ENNReal NNReal InnerProductSpace Real Topology ContDiff Distributions
open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap LineDeriv

namespace TauCeti.PDE
section TangentialDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma wkp_lowerOrder_sub {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} (m : ℕ)
    (u v : Wkp (volume : Measure F) Ω 2 (m + 1)) :
    Wkp.lowerOrder m (u - v) = Wkp.lowerOrder m u - Wkp.lowerOrder m v := by
  rw [← Wkp.lowerOrderL_apply, ContinuousLinearMap.map_sub,
    Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]

private lemma wkp_lowerOrder_neg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} (m : ℕ)
    (u : Wkp (volume : Measure F) Ω 2 (m + 1)) :
    Wkp.lowerOrder m (-u) = -(Wkp.lowerOrder m u) := by
  rw [← Wkp.lowerOrderL_apply, ContinuousLinearMap.map_neg, Wkp.lowerOrderL_apply]

lemma wkp_lowerOrder_finsetSum {F κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} (m : ℕ)
    (s : Finset κ) (u : κ → Wkp (volume : Measure F) Ω 2 (m + 1)) :
    Wkp.lowerOrder m (∑ i ∈ s, u i) = ∑ i ∈ s, Wkp.lowerOrder m (u i) := by
  rw [← Wkp.lowerOrderL_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => Wkp.lowerOrderL_apply m (u i)

private lemma real_mul_sub_sub {ν a b c d : ℝ} (h : a = b - c - d) :
    ν * a = ν * b - ν * c - ν * d := by
  rw [h]; ring

private lemma real_visc_combine {L A B M_A R_A M_B R_B M a b Rem T : ℝ}
    (h1 : L = A + B) (h2 : A = M_A + R_A) (h3 : B = M_B + R_B) (h4 : M_A + M_B = M)
    (h5 : R_A = -a - T) (h6 : R_B = -b) (h7 : a + b = Rem) :
    L = M - Rem - T := by
  linarith

private lemma real_comp_zero_combine
    {ν V_old V_new P_old P_new F_old F_new G_old G_new Rem_f Rem_g F_tot G_tot : ℝ}
    (htest : ν * V_old - P_old = F_old + G_old)
    (hvisc : ν * V_old = ν * V_new - ν * Rem_f - ν * Rem_g)
    (hp : P_old = P_new) (hf : F_old = F_new) (hG : G_old = G_new)
    (hF_s : F_tot = F_new + ν * Rem_f) (hG_s : G_tot = G_new + ν * Rem_g) :
    (ν * V_new - P_new) - (F_tot + G_tot) = 0 := by
  linarith

private lemma real_hp_tang_combine {L A B C D E F G H : ℝ}
    (h1 : L = A - B) (h2 : A = C) (h3 : B = D + E) (h4 : E = -F - G) (h5 : C - D = H) :
    L = H + F + G := by
  linarith

private lemma real_comp_tang_combine
    {ν V_old V_new P_old P_new P_f P_g F_old F_new G_old G_new Rem_f Rem_g F_tot G_tot : ℝ}
    (htest : ν * V_old - P_old = F_old + G_old)
    (hvisc : ν * V_old = ν * V_new - ν * Rem_f - ν * Rem_g)
    (hp : P_old = P_new + P_f + P_g) (hf : F_old = F_new) (hG : G_old = G_new)
    (hF_s : F_tot = F_new + ν * Rem_f + P_f) (hG_s : G_tot = G_new + ν * Rem_g + P_g) :
    (ν * V_new - P_new) - (F_tot + G_tot) = 0 := by
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_comm_of_contDiff {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (v w x : WithLp 2 (ℝ × E)) :
    fderiv ℝ (fun y => fderiv ℝ χ y v) x w = fderiv ℝ (fun y => fderiv ℝ χ y w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    (hχ.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have h1 : fderiv ℝ (fun y => fderiv ℝ χ y v) x w = fderiv ℝ (fderiv ℝ χ) x w v := by
    have hclm : HasFDerivAt (fun y => fderiv ℝ χ y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ χ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd.hasFDerivAt
    simpa using congrArg (fun L => L w) hclm.fderiv
  have h2 : fderiv ℝ (fun y => fderiv ℝ χ y w) x v = fderiv ℝ (fderiv ℝ χ) x v w := by
    have hclm : HasFDerivAt (fun y => fderiv ℝ χ y w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ χ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hd.hasFDerivAt
    simpa using congrArg (fun L => L v) hclm.fderiv
  rw [h1, h2]
  exact ContDiffAt.isSymmSndFDerivAt (hχ.contDiffAt (x := x)) (by simp) w v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma memLp_prod_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun x => WithLp.toLp 2 (f x, g x)) 2 μ := by
  let e : ℝ × E →L[ℝ] WithLp 2 (ℝ × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap
  have h1 := (e.comp (ContinuousLinearMap.inl ℝ ℝ E)).comp_memLp' hf
  have h2 := (e.comp (ContinuousLinearMap.inr ℝ ℝ E)).comp_memLp' hg
  exact (h1.add h2).ae_eq (Eventually.of_forall fun x => by
    apply WithLp.ofLp_injective 2; ext1 <;> simp [e])

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma integral_add_finsetSum_mul {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] {μ : Measure α}
    (f₀ : Lp ℝ 2 μ) (f' : ι → Lp ℝ 2 μ) {g₀ : α → ℝ} {g' : ι → α → ℝ}
    (hg₀ : MemLp g₀ 2 μ) (hg' : ∀ β, MemLp (g' β) 2 μ) :
    (∫ x, f₀ x * g₀ x ∂μ) + ∑ β : ι, ∫ x, f' β x * g' β x ∂μ =
      ∫ x, (f₀ x * g₀ x + ∑ β : ι, f' β x * g' β x) ∂μ := by
  have h0 : Integrable (fun x => f₀ x * g₀ x) μ := (Lp.memLp f₀).integrable_mul hg₀
  have h' : ∀ β ∈ (Finset.univ : Finset ι), Integrable (fun x => f' β x * g' β x) μ :=
    fun β _ => (Lp.memLp (f' β)).integrable_mul (hg' β)
  rw [← integral_finsetSum Finset.univ h',
    ← integral_add h0 (integrable_finsetSum Finset.univ h')]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma integral_add_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f₁ f₂ : Lp ℝ 2 μ) {g : α → ℝ} (hg : MemLp g 2 μ) :
    (∫ x, f₁ x * g x ∂μ) + (∫ x, f₂ x * g x ∂μ) =
      ∫ x, (f₁ x * g x + f₂ x * g x) ∂μ := by
  have h1 : Integrable (fun x => f₁ x * g x) μ := (Lp.memLp f₁).integrable_mul hg
  have h2 : Integrable (fun x => f₂ x * g x) μ := (Lp.memLp f₂).integrable_mul hg
  exact (integral_add h1 h2).symm

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma integral_sub_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f₁ f₂ : Lp ℝ 2 μ) {g₁ g₂ : α → ℝ}
    (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) :
    (∫ x, f₁ x * g₁ x ∂μ) - (∫ x, f₂ x * g₂ x ∂μ) =
      ∫ x, (f₁ x * g₁ x - f₂ x * g₂ x) ∂μ := by
  have h1 : Integrable (fun x => f₁ x * g₁ x) μ := (Lp.memLp f₁).integrable_mul hg₁
  have h2 : Integrable (fun x => f₂ x * g₂ x) μ := (Lp.memLp f₂).integrable_mul hg₂
  exact (integral_sub h1 h2).symm

private lemma continuous_integral_lp_mul (f : Lp ℝ 2 (volume : Measure E)) :
    Continuous fun g : Lp ℝ 2 (volume : Measure E) => ∫ y : E, f y * g y := by
  have heq : (fun g : Lp ℝ 2 (volume : Measure E) => ∫ y : E, f y * g y) =
      fun g => ⟪f, g⟫_ℝ := by
    ext g; rw [L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring)
  rw [heq]; exact continuous_const.inner continuous_id

private lemma integral_lp_add_smul (f g h : Lp ℝ 2 (volume : Measure E)) (ν : ℝ) :
    ∫ y : E, (f + ν • g : Lp ℝ 2 (volume : Measure E)) y * h y =
      (∫ y : E, f y * h y) + ν * (∫ y : E, g y * h y) := by
  have hf : Integrable (fun y : E => f y * h y) volume :=
    (Lp.memLp f).integrable_mul (Lp.memLp h)
  have hg : Integrable (fun y : E => g y * h y) volume :=
    (Lp.memLp g).integrable_mul (Lp.memLp h)
  calc ∫ y : E, (f + ν • g : Lp ℝ 2 (volume : Measure E)) y * h y
      = ∫ y : E, (f y * h y + ν * (g y * h y)) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f (ν • g), Lp.coeFn_smul ν g] with y h1 h2
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]; ring
    _ = (∫ y : E, f y * h y) + (∫ y : E, ν * (g y * h y)) := integral_add hf (hg.const_mul ν)
    _ = (∫ y : E, f y * h y) + ν * (∫ y : E, g y * h y) := by rw [integral_const_mul]

private lemma integral_lp_add (f g h : Lp ℝ 2 (volume : Measure E)) :
    ∫ y : E, (f + g : Lp ℝ 2 (volume : Measure E)) y * h y =
      (∫ y : E, f y * h y) + (∫ y : E, g y * h y) := by
  simpa only [one_smul, one_mul] using integral_lp_add_smul f g h 1

private lemma integral_wkp_value_add_smul (m : ℕ)
    (a b : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m)
    (ν : ℝ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ x in normalHalfSpace (E := E) 0, Wkp.value m (a + ν • b) x * W1p.value w x =
      (∫ x in normalHalfSpace (E := E) 0, Wkp.value m a x * W1p.value w x) +
      ν * (∫ x in normalHalfSpace (E := E) 0, Wkp.value m b x * W1p.value w x) := by
  have ha : Integrable (fun x => Wkp.value m a x * W1p.value w x)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hb : Integrable (fun x => Wkp.value m b x * W1p.value w x)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  calc ∫ x in normalHalfSpace (E := E) 0, Wkp.value m (a + ν • b) x * W1p.value w x
      = ∫ x in normalHalfSpace (E := E) 0,
          (Wkp.value m a x * W1p.value w x + ν * (Wkp.value m b x * W1p.value w x)) := by
        refine integral_congr_ae ?_
        filter_upwards [wkp_value_add_ae m a (ν • b), wkp_value_smul_ae m ν b] with x h1 h2
        rw [h1, h2]; ring
    _ = (∫ x in normalHalfSpace (E := E) 0, Wkp.value m a x * W1p.value w x) +
        (∫ x in normalHalfSpace (E := E) 0, ν * (Wkp.value m b x * W1p.value w x)) :=
      integral_add ha (hb.const_mul ν)
    _ = (∫ x in normalHalfSpace (E := E) 0, Wkp.value m a x * W1p.value w x) +
        ν * (∫ x in normalHalfSpace (E := E) 0, Wkp.value m b x * W1p.value w x) := by
      rw [integral_const_mul]

private lemma integral_wkp_value_add_smul_add (m : ℕ)
    (a b c : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m)
    (ν : ℝ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ x in normalHalfSpace (E := E) 0, Wkp.value m (a + ν • b + c) x * W1p.value w x =
      (∫ x in normalHalfSpace (E := E) 0, Wkp.value m a x * W1p.value w x) +
      ν * (∫ x in normalHalfSpace (E := E) 0, Wkp.value m b x * W1p.value w x) +
      (∫ x in normalHalfSpace (E := E) 0, Wkp.value m c x * W1p.value w x) := by
  have hab : Integrable (fun x => Wkp.value m (a + ν • b) x * W1p.value w x)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hc : Integrable (fun x => Wkp.value m c x * W1p.value w x)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    (Lp.memLp _).integrable_mul (Lp.memLp _)
  calc ∫ x in normalHalfSpace (E := E) 0, Wkp.value m (a + ν • b + c) x * W1p.value w x
      = ∫ x in normalHalfSpace (E := E) 0,
          (Wkp.value m (a + ν • b) x * W1p.value w x + Wkp.value m c x * W1p.value w x) := by
        refine integral_congr_ae ?_
        filter_upwards [wkp_value_add_ae m (a + ν • b) c] with x h1
        rw [h1, add_mul]
    _ = (∫ x in normalHalfSpace (E := E) 0, Wkp.value m (a + ν • b) x * W1p.value w x) +
        (∫ x in normalHalfSpace (E := E) 0, Wkp.value m c x * W1p.value w x) :=
      integral_add hab hc
    _ = _ := by rw [integral_wkp_value_add_smul m a b ν w]

private lemma integral_clm_wkp_add_smul (m : ℕ)
    (T : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure E))
    (a b : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1))
    (ν : ℝ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ y : E, T (Wkp.firstOrder m (a + ν • b)) y * T w y =
      (∫ y : E, T (Wkp.firstOrder m a) y * T w y) +
      ν * (∫ y : E, T (Wkp.firstOrder m b) y * T w y) := by
  let S := T.comp (Wkp.firstOrderL (mu := volume) (Omega := normalHalfSpace (E := E) 0) (p := 2) m)
  have hT : T (Wkp.firstOrder m (a + ν • b)) =
      T (Wkp.firstOrder m a) + ν • T (Wkp.firstOrder m b) := by
    simp only [← Wkp.firstOrderL_apply]
    change S (a + ν • b) = S a + ν • S b
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
  exact (congrArg (fun z : Lp ℝ 2 (volume : Measure E) => ∫ y : E, z y * T w y) hT).trans
    (integral_lp_add_smul (T (Wkp.firstOrder m a)) (T (Wkp.firstOrder m b)) (T w) ν)

private lemma integral_clm_wkp_add_smul_add (m : ℕ)
    (T : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure E))
    (a b c : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1))
    (ν : ℝ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ y : E, T (Wkp.firstOrder m (a + ν • b + c)) y * T w y =
      (∫ y : E, T (Wkp.firstOrder m a) y * T w y) +
      ν * (∫ y : E, T (Wkp.firstOrder m b) y * T w y) +
      (∫ y : E, T (Wkp.firstOrder m c) y * T w y) := by
  let S := T.comp (Wkp.firstOrderL (mu := volume) (Omega := normalHalfSpace (E := E) 0) (p := 2) m)
  have hT : T (Wkp.firstOrder m (a + ν • b + c)) =
      T (Wkp.firstOrder m (a + ν • b)) + T (Wkp.firstOrder m c) := by
    simp only [← Wkp.firstOrderL_apply]
    change S (a + ν • b + c) = S (a + ν • b) + S c
    rw [ContinuousLinearMap.map_add]
  exact ((congrArg (fun z : Lp ℝ 2 (volume : Measure E) => ∫ y : E, z y * T w y) hT).trans
    (integral_lp_add _ _ _)).trans (by rw [integral_clm_wkp_add_smul m T a b ν w])

private lemma integral_halfSpaceTrace_add_smul (m : ℕ)
    (a b : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1))
    (ν : ℝ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m (a + ν • b)) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y =
      (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m a) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) +
      ν * (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m b) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) :=
  integral_clm_wkp_add_smul m (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0) a b ν w

private lemma integral_halfSpaceTrace_add_smul_add (m : ℕ)
    (a b c : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1))
    (ν : ℝ)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m (a + ν • b + c)) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y =
      (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m a) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) +
      ν * (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m b) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) +
      (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m c) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) :=
  integral_clm_wkp_add_smul_add m (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0) a b c ν w

/-- Normal integration by parts on `H = normalHalfSpace 0` for `u ∈ W^{m+1,2}(H)`. -/
private lemma setIntegral_halfSpace_normal_ibp (m : ℕ)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1))
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ x in normalHalfSpace (E := E) 0,
        Wkp.value (m + 1) u x * fderiv ℝ χ x (WithLp.toLp 2 ((1 : ℝ), (0 : E))) =
      -(∫ x in normalHalfSpace (E := E) 0,
          Wkp.value m (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) m
            (WithLp.toLp 2 ((1 : ℝ), (0 : E))) u) x * χ x) -
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m u) y *
        χ (WithLp.toLp 2 ((0 : ℝ), y)) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have hibp := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient (p := 2)
    ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m u) (hχ.of_le (by simp)) hχc e₀
  have he0 : e₀.fst = 1 := rfl
  rw [he0, one_mul] at hibp
  have hχ_mem : MemLp χ 2 μH :=
    (hχ.continuous.memLp_of_hasCompactSupport hχc).restrict _
  have hdχ_mem : MemLp (fun x => fderiv ℝ χ x e₀) 2 μH :=
    (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hχc.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ e₀).map_zero)).restrict _
  have hi1 : Integrable (fun x => fderiv ℝ χ x e₀ * W1p.value (Wkp.firstOrder m u) x) μH :=
    hdχ_mem.integrable_mul (Lp.memLp _)
  have hi2 : Integrable (fun x => χ x * ⟪e₀, W1p.gradient (Wkp.firstOrder m u) x⟫_ℝ) μH :=
    hχ_mem.integrable_mul ((innerSL ℝ e₀).comp_memLp (W1p.gradient (Wkp.firstOrder m u)))
  rw [integral_add hi1 hi2] at hibp
  have hA : ∫ x in H, fderiv ℝ χ x e₀ * W1p.value (Wkp.firstOrder m u) x =
      ∫ x in H, Wkp.value (m + 1) u x * fderiv ℝ χ x e₀ := by
    rw [Wkp.value_firstOrder m u]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have hB : ∫ x in H, χ x * ⟪e₀, W1p.gradient (Wkp.firstOrder m u) x⟫_ℝ =
      ∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m e₀ u) x * χ x := by
    refine integral_congr_ae ?_
    filter_upwards [value_wkpLineDerivL_eq_inner_gradient m e₀ u] with x hx
    rw [hx, real_inner_comm, mul_comm]
  rw [hA, hB] at hibp
  exact eq_sub_of_add_eq (by linarith only [hibp])

/-- Tangential integration by parts on `H = normalHalfSpace 0` for `u ∈ W^{m+1,2}(H)`. -/
private lemma setIntegral_tangential_ibp_wkp (m : ℕ) (τ : E)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1))
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ x in normalHalfSpace (E := E) 0,
        Wkp.value (m + 1) u x * (-(fderiv ℝ χ x (WithLp.toLp 2 ((0 : ℝ), τ)))) =
      ∫ x in normalHalfSpace (E := E) 0,
        Wkp.value m (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) m
          (WithLp.toLp 2 ((0 : ℝ), τ)) u) x * χ x := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let eτ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), τ)
  have hibp := setIntegral_tangential_ibp_of_hasWeakLineDerivOn τ (Wkp.value (m + 1) u)
    (Wkp.value m (wkpLineDerivL (Ω := H) m eτ u))
    (hasWeakLineDerivOn_wkpLineDerivL (Ω := H) m eτ u) hχ hχc
  have hχ_mem : MemLp χ 2 μH :=
    (hχ.continuous.memLp_of_hasCompactSupport hχc).restrict _
  have hdχ_mem : MemLp (fun x => fderiv ℝ χ x eτ) 2 μH :=
    (((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hχc.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ eτ).map_zero)).restrict _
  have hi1 : Integrable (fun x => fderiv ℝ χ x eτ * Wkp.value (m + 1) u x) μH :=
    hdχ_mem.integrable_mul (Lp.memLp _)
  have hi2 : Integrable (fun x => χ x * Wkp.value m (wkpLineDerivL (Ω := H) m eτ u) x) μH :=
    hχ_mem.integrable_mul (Lp.memLp _)
  rw [integral_add hi1 hi2] at hibp
  have hA : ∫ x in H, Wkp.value (m + 1) u x * (-(fderiv ℝ χ x eτ)) =
      -(∫ x in H, fderiv ℝ χ x eτ * Wkp.value (m + 1) u x) := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  have hB : ∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m eτ u) x * χ x =
      ∫ x in H, χ x * Wkp.value m (wkpLineDerivL (Ω := H) m eτ u) x :=
    integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [hA, hB]
  linarith only [hibp]

/-- Continuity of the sheared viscous pairing in the test function `v : W1p volume H 2`. -/
private lemma continuous_shearGrad_pairing
    {a : E → E} (ha_cont : Continuous a) {M : ℝ} (hM : ∀ y, ‖a y‖ ≤ M)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    Continuous fun v : W1p (volume : Measure (WithLp 2 (ℝ × E)))
        (normalHalfSpace (E := E) 0) 2 =>
      ∫ x in normalHalfSpace (E := E) 0,
        ⟪shearGrad (a x.snd) (W1p.gradient u x),
         shearGrad (a x.snd) (W1p.gradient v x)⟫_ℝ := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  have hS_mem : MemLp (fun x => shearGrad (a x.snd) (W1p.gradient u x)) 2 μH := by
    simpa only [add_zero] using memLp_shearGrad_shift ha_cont hM 0 (W1p.gradient u)
  let Sadj : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun x =>
    let s := shearGrad (a x.snd) (W1p.gradient u x)
    WithLp.toLp 2 (s.fst - ⟪a x.snd, s.snd⟫_ℝ, s.snd)
  have hSadj_mem : MemLp Sadj 2 μH := by
    have hfst : MemLp (fun x => (shearGrad (a x.snd) (W1p.gradient u x)).fst) 2 μH :=
      (WithLp.fstL 2 ℝ ℝ E).comp_memLp' hS_mem
    have hsnd : MemLp (fun x => (shearGrad (a x.snd) (W1p.gradient u x)).snd) 2 μH :=
      (WithLp.sndL 2 ℝ ℝ E).comp_memLp' hS_mem
    have ha_meas : AEStronglyMeasurable (fun x : WithLp 2 (ℝ × E) => a x.snd) μH :=
      (ha_cont.comp (WithLp.sndL 2 ℝ ℝ E).continuous).aestronglyMeasurable
    have hinn : MemLp
        (fun x => ⟪a x.snd, (shearGrad (a x.snd) (W1p.gradient u x)).snd⟫_ℝ) 2 μH :=
      (hsnd.norm.const_mul M).mono' (ha_meas.inner hsnd.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hM x.snd) (norm_nonneg _)))
    exact memLp_prod_toLp (hfst.sub hinn) hsnd
  let SadjLp : Lp (WithLp 2 (ℝ × E)) 2 μH := hSadj_mem.toLp Sadj
  have heq : (fun v : W1p volume H 2 => ∫ x in H,
        ⟪shearGrad (a x.snd) (W1p.gradient u x), shearGrad (a x.snd) (W1p.gradient v x)⟫_ℝ) =
      fun v => ⟪SadjLp, W1p.gradient v⟫_ℝ := by
    ext v
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hSadj_mem.coeFn_toLp] with x hx
    rw [hx]
    change ⟪shearGrad (a x.snd) (W1p.gradient u x),
        shearGrad (a x.snd) (W1p.gradient v x)⟫_ℝ = ⟪Sadj x, W1p.gradient v x⟫_ℝ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(shearGrad (a x.snd) (W1p.gradient u x)).fst,
          (shearGrad (a x.snd) (W1p.gradient v x)).fst⟫_ℝ +
        ⟪(shearGrad (a x.snd) (W1p.gradient u x)).snd,
          (shearGrad (a x.snd) (W1p.gradient v x)).snd⟫_ℝ =
      ⟪(Sadj x).fst, (W1p.gradient v x).fst⟫_ℝ +
      ⟪(Sadj x).snd, (W1p.gradient v x).snd⟫_ℝ
    have hsf : (Sadj x).fst = (shearGrad (a x.snd) (W1p.gradient u x)).fst -
        ⟪a x.snd, (shearGrad (a x.snd) (W1p.gradient u x)).snd⟫_ℝ := rfl
    have hss : (Sadj x).snd = (shearGrad (a x.snd) (W1p.gradient u x)).snd := rfl
    rw [hsf, hss]
    simp only [fst_shearGrad, snd_shearGrad, inner_sub_right, inner_smul_right,
      inner_sub_left, inner_smul_left, RCLike.inner_apply, conj_trivial]
    rw [real_inner_comm (a x.snd) (W1p.gradient u x).snd]
    ring
  rw [heq]
  exact continuous_const.inner W1p.gradient.continuous

/-- Density reduction on `H = normalHalfSpace 0`: a continuous functional vanishing on smooth
compactly supported test functions (`𝓓(H, ℝ)` in Dirichlet, `𝓓(⊤, ℝ)` restricted to `H`
in Neumann) vanishes on all admissible `v : W^{1,2}(H)`. -/
private lemma eq_zero_of_testFunction_halfSpace
    (isDirichlet : Bool)
    (L : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 → ℝ)
    (hL : Continuous L)
    (hD : isDirichlet = true →
      ∀ φ : 𝓓(normalHalfSpace (E := E) 0, ℝ),
        L (W1p.ofTestFunctionₗ volume (normalHalfSpace (E := E) 0) 2 φ) = 0)
    (hN : isDirichlet = false →
      ∀ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
        L (W1p.restrictL (show normalHalfSpace (E := E) 0 ≤ ⊤ from le_top)
          (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) = 0)
    (v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hv : isDirichlet = true → v ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) :
    L v = 0 := by
  cases isDirichlet with
  | true =>
    have hsub := w1p0Submodule_subset_of_isClosed (isClosed_eq hL continuous_const) (hD rfl)
    exact hsub (hv rfl)
  | false =>
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    have hv_eq : W1p.restrictL (show H ≤ ⊤ from le_top) (W1p.extendByReflectionL 0 v) = v :=
      W1p.restrictL_extendByReflectionL 0 v
    rw [← hv_eq]
    exact (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2)
      ENNReal.ofNat_ne_top).induction_on (W1p.extendByReflectionL 0 v)
      (isClosed_eq (hL.comp (W1p.restrictL (show H ≤ ⊤ from le_top)).continuous)
        continuous_const)
      (hN rfl)

private lemma integral_halfSpaceTrace_mul_neg_restrict_testFunction
    (g : Lp ℝ 2 (volume : Measure E))
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ∫ y : E, g y * W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
        (-(W1p.restrictL (show normalHalfSpace (E := E) 0 ≤ ⊤ from le_top)
          (W1p.ofTestFunctionₗ volume ⊤ 2 φ))) y =
      -(∫ y : E, g y * φ (WithLp.toLp 2 ((0 : ℝ), y))) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let w := W1p.restrictL (show H ≤ ⊤ from le_top) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hw_tr : (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w : E → ℝ) =ᵐ[volume]
      fun y => φ (WithLp.toLp 2 ((0 : ℝ), y)) := by
    rw [W1p.halfSpaceTrace_restrictL]
    exact W1p.hyperplaneTrace_ofTestFunction_apply_ae ENNReal.ofNat_ne_top 0 φ
  have hneg_tr : (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (-w) : E → ℝ) =ᵐ[volume]
      fun y => -(φ (WithLp.toLp 2 ((0 : ℝ), y))) := by
    rw [(W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0).map_neg]
    filter_upwards [Lp.coeFn_neg (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w), hw_tr]
      with y h1 h2
    rw [h1, Pi.neg_apply, h2]
  rw [← integral_neg]
  exact integral_congr_ae (hneg_tr.mono fun y hy => by dsimp only; rw [hy]; ring)

private lemma integral_halfSpaceTrace_mul_restrict_testFunction
    (g : Lp ℝ 2 (volume : Measure E))
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ∫ y : E, g y * W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
        (W1p.restrictL (show normalHalfSpace (E := E) 0 ≤ ⊤ from le_top)
          (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) y =
      ∫ y : E, g y * φ (WithLp.toLp 2 ((0 : ℝ), y)) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let w := W1p.restrictL (show H ≤ ⊤ from le_top) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hw_tr : (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w : E → ℝ) =ᵐ[volume]
      fun y => φ (WithLp.toLp 2 ((0 : ℝ), y)) := by
    rw [W1p.halfSpaceTrace_restrictL]
    exact W1p.hyperplaneTrace_ofTestFunction_apply_ae ENNReal.ofNat_ne_top 0 φ
  exact integral_congr_ae (hw_tr.mono fun y hy => by dsimp only; rw [hy])

/-- Unified Dirichlet/Neumann smooth test-function pair reduction with tangential trace IBP on
`G ∈ W^{m+2,2}(H)`. -/
private lemma eq_zero_of_tangential_smooth_pair (m : ℕ) (τ : E) (isDirichlet : Bool)
    (G : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 2))
    (L : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 → ℝ)
    (hL : Continuous L)
    (hcore : ∀ {χ : WithLp 2 (ℝ × E) → ℝ},
      ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∀ (w dw : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2),
      (isDirichlet = true → -dw ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) →
      (W1p.value w : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))] χ →
      (W1p.gradient w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
        =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
        _root_.gradient χ →
      (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w : E → ℝ) =ᵐ[volume]
        (fun y => χ (WithLp.toLp 2 ((0 : ℝ), y))) →
      (W1p.value dw : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
        (fun x => fderiv ℝ χ x (WithLp.toLp 2 ((0 : ℝ), τ))) →
      (W1p.gradient dw : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
        =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
        _root_.gradient (fun x => fderiv ℝ χ x (WithLp.toLp 2 ((0 : ℝ), τ))) →
      (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder (m + 1) G) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (-dw) y =
        ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
            (Wkp.firstOrder m (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) (m + 1)
              (WithLp.toLp 2 ((0 : ℝ), τ)) G)) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) →
      L w = 0)
    (v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hv : isDirichlet = true → v ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) :
    L v = 0 := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let eτ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), τ)
  refine eq_zero_of_testFunction_halfSpace isDirichlet L hL (fun _ φ => ?_) (fun hF φ => ?_) v hv
  · let φτ : 𝓓(H, ℝ) := LineDeriv.lineDerivOp eτ φ
    have htr0 : ∀ z : W1p volume H 2, z ∈ w1p0Submodule volume H 2 →
        (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 z : E → ℝ) =ᵐ[volume] fun _ => 0 :=
      fun z hz => by
        rw [(W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero (p := 2)
          ENNReal.ofNat_ne_top 0 z).1 hz]
        exact Lp.coeFn_zero ℝ 2 volume
    refine hcore φ.contDiff φ.hasCompactSupport
      (W1p.ofTestFunctionₗ volume H 2 φ) (W1p.ofTestFunctionₗ volume H 2 φτ)
      (fun _ => (w1p0Submodule volume H 2).neg_mem (W1p.ofTestFunctionₗ_mem_w1p0Submodule φτ))
      (W1p.value_ofTestFunctionₗ_ae φ)
      (by rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 φ)
      ((htr0 _ (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)).mono fun y hy => by
        dsimp only; rw [hy]
        refine (φ.zero_on_compl ?_).symm
        rw [Set.mem_compl_iff, SetLike.mem_coe, mem_normalHalfSpace]; simp)
      ((W1p.value_ofTestFunctionₗ_ae φτ).mono fun x hx => by
        dsimp only; rw [hx]; exact TestFunction.lineDerivOp_apply_eq_fderiv φ eτ x)
      (by
        rw [W1p.gradient_ofTestFunctionₗ]
        have hfun : (φτ : WithLp 2 (ℝ × E) → ℝ) =
            fun x => fderiv ℝ (φ : _ → ℝ) x eτ :=
          funext fun x => TestFunction.lineDerivOp_apply_eq_fderiv φ eτ x
        refine (gradientTestFunctionLp_apply_ae 2 φτ).mono fun x hx => ?_
        dsimp only [H, eτ] at hx ⊢
        rw [hx, hfun])
      (by
        have hA : ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
              (Wkp.firstOrder (m + 1) G) y *
              W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (-W1p.ofTestFunctionₗ volume H 2 φτ) y =
            0 :=
          integral_eq_zero_of_ae
            ((htr0 _ ((w1p0Submodule volume H 2).neg_mem
              (W1p.ofTestFunctionₗ_mem_w1p0Submodule φτ))).mono fun y hy => by
              dsimp only [Pi.zero_apply]; rw [hy, mul_zero])
        have hB : ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
              (Wkp.firstOrder m (wkpLineDerivL (Ω := H) (m + 1) eτ G)) y *
              W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
                (W1p.ofTestFunctionₗ volume H 2 φ) y = 0 :=
          integral_eq_zero_of_ae
            ((htr0 _ (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)).mono fun y hy => by
              dsimp only [Pi.zero_apply]; rw [hy, mul_zero])
        rw [hA, hB])
  · let φτ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) := LineDeriv.lineDerivOp eτ φ
    let w := W1p.restrictL (show H ≤ ⊤ from le_top) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    let dw := W1p.restrictL (show H ≤ ⊤ from le_top) (W1p.ofTestFunctionₗ volume ⊤ 2 φτ)
    have hsub : (H : Set (WithLp 2 (ℝ × E))) ⊆
        ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) := by
      rw [Opens.coe_top]; exact Set.subset_univ _
    refine hcore φ.contDiff φ.hasCompactSupport w dw
      (fun hT => absurd hT (by simp [hF]))
      ((W1p.value_restrictL_ae le_top _).trans
        (ae_restrict_of_ae_restrict_of_subset hsub
          (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤) (p := 2) φ)))
      ((W1p.gradient_restrictL_ae le_top _).trans
        (ae_restrict_of_ae_restrict_of_subset hsub (by
          rw [W1p.gradient_ofTestFunctionₗ]
          exact gradientTestFunctionLp_apply_ae
            (Omega := (⊤ : Opens (WithLp 2 (ℝ × E)))) 2 φ)))
      (by
        rw [W1p.halfSpaceTrace_restrictL]
        exact W1p.hyperplaneTrace_ofTestFunction_apply_ae ENNReal.ofNat_ne_top 0 φ)
      (((W1p.value_restrictL_ae le_top _).trans
        (ae_restrict_of_ae_restrict_of_subset hsub
          (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤) (p := 2) φτ))).mono
        fun x hx => by dsimp only; rw [hx]; exact TestFunction.lineDerivOp_apply_eq_fderiv φ eτ x)
      ((W1p.gradient_restrictL_ae le_top _).trans
        (ae_restrict_of_ae_restrict_of_subset hsub (by
          rw [W1p.gradient_ofTestFunctionₗ]
          have hfun : (φτ : WithLp 2 (ℝ × E) → ℝ) =
              fun x => fderiv ℝ (φ : _ → ℝ) x eτ :=
            funext fun x => TestFunction.lineDerivOp_apply_eq_fderiv φ eτ x
          refine (gradientTestFunctionLp_apply_ae
            (Omega := (⊤ : Opens (WithLp 2 (ℝ × E)))) 2 φτ).mono fun x hx => ?_
          rw [hx, hfun])))
      (by
        have hibp := setIntegral_halfSpaceTrace_tangential_ibp τ
          (Wkp.firstOrder (m + 1) G) (Wkp.firstOrder m (wkpLineDerivL (Ω := H) (m + 1) eτ G))
          (by
            rw [Wkp.value_firstOrder (m + 1) G, Wkp.value_firstOrder m _]
            exact hasWeakLineDerivOn_wkpLineDerivL (Ω := H) (m + 1) eτ G) φ
        have h1 := integral_halfSpaceTrace_mul_neg_restrict_testFunction
          (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder (m + 1) G)) φτ
        have h2 := integral_halfSpaceTrace_mul_restrict_testFunction
          (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
            (Wkp.firstOrder m (wkpLineDerivL (Ω := H) (m + 1) eτ G))) φ
        exact h1.trans ((congrArg Neg.neg hibp).trans ((neg_neg _).trans h2.symm)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma inner_prod_e0 (v : WithLp 2 (ℝ × E)) :
    ⟪v, WithLp.toLp 2 ((1 : ℝ), (0 : E))⟫_ℝ = v.fst := by
  rw [WithLp.prod_inner_apply]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma inner_prod_eb (v : WithLp 2 (ℝ × E)) (e : E) :
    ⟪v, WithLp.toLp 2 ((0 : ℝ), e)⟫_ℝ = ⟪v.snd, e⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  simp

private lemma viscous_A_ae {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 1) a)
    (U : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
    let A : Wkp volume H 2 m :=
      wkpBoundedSMulL (Ω := H) m (ha.one_add_norm_sq_comp_snd.of_le (Nat.le_succ m))
        (wkpLineDerivL (Ω := H) m e₀ U) -
      ∑ β : ι, wkpBoundedSMulL (Ω := H) m ((ha.coord_comp_snd β).of_le (Nat.le_succ m))
        (wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) U)
    ∀ᵐ x ∂(volume.restrict (H : Set (WithLp 2 (ℝ × E)))), Wkp.value m A x =
      (1 + ‖a x.snd‖ ^ 2) * (W1p.gradient (Wkp.firstOrder m U) x).fst -
      ∑ β : ι, ⟪a x.snd, b β⟫_ℝ *
        ⟪(W1p.gradient (Wkp.firstOrder m U) x).snd, b β⟫_ℝ := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have hall : ∀ᵐ x ∂μH, ∀ β ∈ (Finset.univ : Finset ι),
      Wkp.value m (wkpBoundedSMulL (Ω := H) m ((ha.coord_comp_snd β).of_le (Nat.le_succ m))
        (wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) U)) x =
      ⟪a x.snd, b β⟫_ℝ * ⟪(W1p.gradient (Wkp.firstOrder m U) x).snd, b β⟫_ℝ :=
    (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => by
      filter_upwards [value_wkpBoundedSMulL_ae (Ω := H) m
          ((ha.coord_comp_snd β).of_le (Nat.le_succ m)) _,
        value_wkpLineDerivL_eq_inner_gradient m (WithLp.toLp 2 ((0 : ℝ), b β)) U]
        with x h1 h2
      rw [h1, h2, inner_prod_eb]
  filter_upwards [wkp_value_sub_ae m _ _,
    value_wkpBoundedSMulL_ae (Ω := H) m (ha.one_add_norm_sq_comp_snd.of_le (Nat.le_succ m)) _,
    value_wkpLineDerivL_eq_inner_gradient m e₀ U,
    Wkp.value_finsetSum_ae (p := 2) m (Finset.univ : Finset ι) _, hall]
    with x hsub h1 h2 hsum h3
  rw [hsub, h1, h2, hsum, inner_prod_e0]
  congr 1
  exact Finset.sum_congr rfl fun β hβ => h3 β hβ

private lemma viscous_B_ae {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 1) a)
    (U : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
    let B : ι → Wkp volume H 2 m := fun β =>
      wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) U -
      wkpBoundedSMulL (Ω := H) m ((ha.coord_comp_snd β).of_le (Nat.le_succ m))
        (wkpLineDerivL (Ω := H) m e₀ U)
    ∀ᵐ x ∂(volume.restrict (H : Set (WithLp 2 (ℝ × E)))),
      ∀ β ∈ (Finset.univ : Finset ι), Wkp.value m (B β) x =
        ⟪(W1p.gradient (Wkp.firstOrder m U) x).snd, b β⟫_ℝ -
        ⟪a x.snd, b β⟫_ℝ * (W1p.gradient (Wkp.firstOrder m U) x).fst := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  exact (ae_ball_iff (Finset.countable_toSet _)).2 fun β _ => by
    filter_upwards [wkp_value_sub_ae m _ _,
      value_wkpLineDerivL_eq_inner_gradient m (WithLp.toLp 2 ((0 : ℝ), b β)) U,
      value_wkpBoundedSMulL_ae (Ω := H) m ((ha.coord_comp_snd β).of_le (Nat.le_succ m)) _,
      value_wkpLineDerivL_eq_inner_gradient m e₀ U] with x hsub h1 h2 h3
    rw [hsub, h1, h2, h3, inner_prod_eb, inner_prod_e0]

private lemma setIntegral_halfSpace_normal_ibp_w1p (m : ℕ)
    (G : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1))
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hv_val : (W1p.value v : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))] χ)
    (hv_tr : (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v : E → ℝ) =ᵐ[volume]
      fun y => χ (WithLp.toLp 2 ((0 : ℝ), y))) :
    ∫ x in normalHalfSpace (E := E) 0,
        Wkp.value (m + 1) G x * fderiv ℝ χ x (WithLp.toLp 2 ((1 : ℝ), (0 : E))) =
      -(∫ x in normalHalfSpace (E := E) 0,
        Wkp.value m (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) m
          (WithLp.toLp 2 ((1 : ℝ), (0 : E))) G) x * W1p.value v x) -
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m G) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v y := by
  have h0 := setIntegral_halfSpace_normal_ibp m G hχ hχc
  have h1 : ∫ x in normalHalfSpace (E := E) 0,
        Wkp.value m (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) m
          (WithLp.toLp 2 ((1 : ℝ), (0 : E))) G) x * χ x =
      ∫ x in normalHalfSpace (E := E) 0,
        Wkp.value m (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) m
          (WithLp.toLp 2 ((1 : ℝ), (0 : E))) G) x * W1p.value v x :=
    integral_congr_ae (hv_val.symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
  have h2 : ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m G) y *
        χ (WithLp.toLp 2 ((0 : ℝ), y)) =
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m G) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v y :=
    integral_congr_ae (hv_tr.symm.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
  exact h0.trans (congrArg₂ (fun a b => -a - b) h1 h2)

private lemma integral_shearGrad_eq_value_AB {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) (a : E → E)
    (u w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (A : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 k)
    (B : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 k)
    {g₀ : WithLp 2 (ℝ × E) → ℝ} {g' : ι → WithLp 2 (ℝ × E) → ℝ}
    (hg₀ : MemLp g₀ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set _)))
    (hg' : ∀ β : ι, MemLp (g' β) 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set _)))
    (hA_ae : ∀ᵐ x ∂(volume.restrict (normalHalfSpace (E := E) 0 : Set _)),
      Wkp.value k A x = (1 + ‖a x.snd‖ ^ 2) * (W1p.gradient u x).fst -
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * ⟪(W1p.gradient u x).snd, b β⟫_ℝ)
    (hB_ae : ∀ᵐ x ∂(volume.restrict (normalHalfSpace (E := E) 0 : Set _)),
      ∀ β ∈ (Finset.univ : Finset ι), Wkp.value k (B β) x =
        ⟪(W1p.gradient u x).snd, b β⟫_ℝ -
        ⟪a x.snd, b β⟫_ℝ * (W1p.gradient u x).fst)
    (hw_fst : ∀ᵐ x ∂(volume.restrict (normalHalfSpace (E := E) 0 : Set _)),
      (W1p.gradient w x).fst = g₀ x)
    (hw_snd : ∀ᵐ x ∂(volume.restrict (normalHalfSpace (E := E) 0 : Set _)),
      ∀ β : ι, ⟪(W1p.gradient w x).snd, b β⟫_ℝ = g' β x) :
    (∫ x in normalHalfSpace (E := E) 0, ⟪shearGrad (a x.snd) (W1p.gradient u x),
        shearGrad (a x.snd) (W1p.gradient w x)⟫_ℝ) =
      (∫ x in normalHalfSpace (E := E) 0, Wkp.value k A x * g₀ x) +
      ∑ β : ι, ∫ x in normalHalfSpace (E := E) 0, Wkp.value k (B β) x * g' β x := by
  rw [integral_add_finsetSum_mul (Wkp.value k A) (fun β => Wkp.value k (B β)) hg₀ hg']
  refine integral_congr_ae ?_
  filter_upwards [hA_ae, hB_ae, hw_fst, hw_snd] with x hAx hBx hfst hsnd
  rw [inner_shearGrad_eq b (a x.snd), ← hAx, hfst]
  congr 1
  exact Finset.sum_congr rfl fun β hβ => by rw [hBx β hβ, hsnd β]

private lemma viscous_tangential_diff_abstract {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ) (a : E → E) (γ : ι)
    (u₁ u₂ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (A_U R_A : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1))
    (B_U R_B : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 1))
    (A_dU : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m)
    (B_dU : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 m)
    (hdA_eq : wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) m (WithLp.toLp 2 ((0 : ℝ), b γ))
      A_U = A_dU + Wkp.lowerOrder m R_A)
    (hdB_eq : ∀ β : ι, wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) m
      (WithLp.toLp 2 ((0 : ℝ), b γ)) (B_U β) = B_dU β + Wkp.lowerOrder m (R_B β))
    (hAU_ae : ∀ᵐ x ∂(volume.restrict (normalHalfSpace (E := E) 0 : Set _)),
      Wkp.value (m + 1) A_U x = (1 + ‖a x.snd‖ ^ 2) * (W1p.gradient u₁ x).fst -
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * ⟪(W1p.gradient u₁ x).snd, b β⟫_ℝ)
    (hBU_ae : ∀ᵐ x ∂(volume.restrict (normalHalfSpace (E := E) 0 : Set _)),
      ∀ β ∈ (Finset.univ : Finset ι), Wkp.value (m + 1) (B_U β) x =
        ⟪(W1p.gradient u₁ x).snd, b β⟫_ℝ -
        ⟪a x.snd, b β⟫_ℝ * (W1p.gradient u₁ x).fst)
    (hAdU_ae : ∀ᵐ x ∂(volume.restrict (normalHalfSpace (E := E) 0 : Set _)),
      Wkp.value m A_dU x = (1 + ‖a x.snd‖ ^ 2) * (W1p.gradient u₂ x).fst -
        ∑ β : ι, ⟪a x.snd, b β⟫_ℝ * ⟪(W1p.gradient u₂ x).snd, b β⟫_ℝ)
    (hBdU_ae : ∀ᵐ x ∂(volume.restrict (normalHalfSpace (E := E) 0 : Set _)),
      ∀ β ∈ (Finset.univ : Finset ι), Wkp.value m (B_dU β) x =
        ⟪(W1p.gradient u₂ x).snd, b β⟫_ℝ -
        ⟪a x.snd, b β⟫_ℝ * (W1p.gradient u₂ x).fst)
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (v dv : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hv_val : (W1p.value v : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))] χ)
    (hv_grad : (W1p.gradient v : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      _root_.gradient χ)
    (hv_tr : (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v : E → ℝ) =ᵐ[volume]
      fun y => χ (WithLp.toLp 2 ((0 : ℝ), y)))
    (hdv_grad : (W1p.gradient dv : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      _root_.gradient (fun x => fderiv ℝ χ x (WithLp.toLp 2 ((0 : ℝ), b γ)))) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
    (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u₁ x),
        shearGrad (a x.snd) (W1p.gradient (-dv) x)⟫_ℝ) =
      (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u₂ x),
          shearGrad (a x.snd) (W1p.gradient v x)⟫_ℝ) -
      (∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m e₀ R_A +
          ∑ β : ι, wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)) x *
          W1p.value v x) -
      (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m R_A) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v y) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let eγ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b γ)
  let χ_t : WithLp 2 (ℝ × E) → ℝ := fun x => fderiv ℝ χ x e₀
  let χ_b : ι → WithLp 2 (ℝ × E) → ℝ :=
    fun β x => fderiv ℝ χ x (WithLp.toLp 2 ((0 : ℝ), b β))
  have hχt_cd : ContDiff ℝ ∞ χ_t := (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hχt_supp : HasCompactSupport χ_t :=
    (hχc.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ e₀).map_zero
  have hχb_cd : ∀ β : ι, ContDiff ℝ ∞ (χ_b β) := fun β =>
    (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hχb_supp : ∀ β : ι, HasCompactSupport (χ_b β) := fun β =>
    (hχc.fderiv ℝ).comp_left
      (ContinuousLinearMap.apply ℝ ℝ (WithLp.toLp 2 ((0 : ℝ), b β))).map_zero
  have hgrad_neg_dv : (W1p.gradient (-dv) : _ → WithLp 2 (ℝ × E)) =ᵐ[μH]
      fun x => -(_root_.gradient (fun y => fderiv ℝ χ y eγ) x) :=
    ((W1p.gradient_neg_ae dv).and hdv_grad).mono fun x ⟨h1, h2⟩ => by
      dsimp only at h1 h2 ⊢; rw [h1, Pi.neg_apply, h2]
  have hχt_mem : MemLp χ_t 2 μH :=
    (hχt_cd.continuous.memLp_of_hasCompactSupport hχt_supp).restrict _
  have hχb_mem : ∀ β : ι, MemLp (χ_b β) 2 μH := fun β =>
    ((hχb_cd β).continuous.memLp_of_hasCompactSupport (hχb_supp β)).restrict _
  have hdχt_mem : MemLp (fun x => -(fderiv ℝ χ_t x eγ)) 2 μH :=
    ((((hχt_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hχt_supp.fderiv ℝ).comp_left
        (ContinuousLinearMap.apply ℝ ℝ eγ).map_zero)).restrict _).neg
  have hdχb_mem : ∀ β : ι, MemLp (fun x => -(fderiv ℝ (χ_b β) x eγ)) 2 μH := fun β =>
    (((((hχb_cd β).continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport (((hχb_supp β).fderiv ℝ).comp_left
        (ContinuousLinearMap.apply ℝ ℝ eγ).map_zero)).restrict _).neg
  have hneg_fst : ∀ u : WithLp 2 (ℝ × E), (-u).fst = -u.fst := fun _ => rfl
  have hneg_snd : ∀ u : WithLp 2 (ℝ × E), (-u).snd = -u.snd := fun _ => rfl
  have hLHS : (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u₁ x),
        shearGrad (a x.snd) (W1p.gradient (-dv) x)⟫_ℝ) =
      (∫ x in H, Wkp.value (m + 1) A_U x * (-(fderiv ℝ χ_t x eγ))) +
      ∑ β : ι, ∫ x in H, Wkp.value (m + 1) (B_U β) x * (-(fderiv ℝ (χ_b β) x eγ)) := by
    refine integral_shearGrad_eq_value_AB b (m + 1) a u₁ (-dv) A_U B_U hdχt_mem hdχb_mem
      hAU_ae hBU_ae ?_ ?_
    · filter_upwards [hgrad_neg_dv] with x hx
      rw [hx, hneg_fst]
      congr 1
      rw [← fderiv_comm_of_contDiff hχ eγ e₀ x, ← inner_gradient_left, inner_prod_e0]
    · filter_upwards [hgrad_neg_dv] with x hx β
      rw [hx, hneg_snd, inner_neg_left]
      congr 1
      rw [← fderiv_comm_of_contDiff hχ eγ (WithLp.toLp 2 ((0 : ℝ), b β)) x,
        ← inner_gradient_left, inner_prod_eb]
  have hIBP_A : ∫ x in H, Wkp.value (m + 1) A_U x * (-(fderiv ℝ χ_t x eγ)) =
      (∫ x in H, Wkp.value m A_dU x * χ_t x) +
      (∫ x in H, Wkp.value (m + 1) R_A x * χ_t x) := by
    rw [setIntegral_tangential_ibp_wkp m (b γ) A_U hχt_cd hχt_supp, hdA_eq,
      integral_add_mul (Wkp.value m A_dU) (Wkp.value (m + 1) R_A) hχt_mem]
    refine integral_congr_ae ((wkp_value_add_ae m A_dU (Wkp.lowerOrder m R_A)).mono fun x hx => ?_)
    dsimp only at hx ⊢
    rw [hx, ← Wkp.value_succ, add_mul]
  have hIBP_B : ∀ β : ι, ∫ x in H,
        Wkp.value (m + 1) (B_U β) x * (-(fderiv ℝ (χ_b β) x eγ)) =
      (∫ x in H, Wkp.value m (B_dU β) x * χ_b β x) +
      (∫ x in H, Wkp.value (m + 1) (R_B β) x * χ_b β x) := fun β => by
    rw [setIntegral_tangential_ibp_wkp m (b γ) (B_U β) (hχb_cd β) (hχb_supp β), hdB_eq β,
      integral_add_mul (Wkp.value m (B_dU β)) (Wkp.value (m + 1) (R_B β)) (hχb_mem β)]
    refine integral_congr_ae
      ((wkp_value_add_ae m (B_dU β) (Wkp.lowerOrder m (R_B β))).mono fun x hx => ?_)
    dsimp only at hx ⊢
    rw [hx, ← Wkp.value_succ, add_mul]
  have hMain : (∫ x in H, Wkp.value m A_dU x * χ_t x) +
        ∑ β : ι, ∫ x in H, Wkp.value m (B_dU β) x * χ_b β x =
      ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient u₂ x),
        shearGrad (a x.snd) (W1p.gradient v x)⟫_ℝ := by
    refine (integral_shearGrad_eq_value_AB b m a u₂ v A_dU B_dU hχt_mem hχb_mem
      hAdU_ae hBdU_ae ?_ ?_).symm
    · filter_upwards [hv_grad] with x hx
      rw [hx]; dsimp only [χ_t]; rw [← inner_gradient_left, inner_prod_e0]
    · filter_upwards [hv_grad] with x hx β
      rw [hx]; dsimp only [χ_b]; rw [← inner_gradient_left, inner_prod_eb]
  have hRA_ibp : ∫ x in H, Wkp.value (m + 1) R_A x * χ_t x =
      -(∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m e₀ R_A) x * W1p.value v x) -
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m R_A) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v y :=
    setIntegral_halfSpace_normal_ibp_w1p m R_A hχ hχc v hv_val hv_tr
  have hRB_ibp : ∀ β : ι, ∫ x in H, Wkp.value (m + 1) (R_B β) x * χ_b β x =
      -(∫ x in H, Wkp.value m
        (wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)) x *
        W1p.value v x) := fun β => by
    have h1 := setIntegral_tangential_ibp_wkp m (b β) (R_B β) hχ hχc
    have hneg : ∫ x in H, Wkp.value (m + 1) (R_B β) x * (-(χ_b β x)) =
        -(∫ x in H, Wkp.value (m + 1) (R_B β) x * χ_b β x) := by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
    have hval : ∫ x in H, Wkp.value m
          (wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)) x * χ x =
        ∫ x in H, Wkp.value m
          (wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)) x *
            W1p.value v x :=
      integral_congr_ae (hv_val.symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx])
    rw [hneg, hval] at h1
    linarith only [h1]
  have hRem_sum : (∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m e₀ R_A) x * W1p.value v x) +
        ∑ β : ι, ∫ x in H, Wkp.value m
          (wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)) x * W1p.value v x =
      ∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m e₀ R_A +
        ∑ β : ι, wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)) x *
        W1p.value v x := by
    rw [integral_add_finsetSum_mul (Wkp.value m (wkpLineDerivL (Ω := H) m e₀ R_A))
      (fun β => Wkp.value m (wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)))
      (Lp.memLp (W1p.value v)) (fun _ => Lp.memLp (W1p.value v))]
    refine integral_congr_ae (((wkp_value_add_ae m (wkpLineDerivL (Ω := H) m e₀ R_A)
      (∑ β : ι, wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β))).and
      (Wkp.value_finsetSum_ae (p := 2) m (Finset.univ : Finset ι)
        (fun β => wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)))).mono
      fun x ⟨h1, h2⟩ => ?_)
    dsimp only at h1 h2 ⊢
    rw [h1, h2, add_mul, Finset.sum_mul]
  have hIBP_B_sum : ∑ β : ι, ∫ x in H,
        Wkp.value (m + 1) (B_U β) x * (-(fderiv ℝ (χ_b β) x eγ)) =
      (∑ β : ι, ∫ x in H, Wkp.value m (B_dU β) x * χ_b β x) +
      ∑ β : ι, ∫ x in H, Wkp.value (m + 1) (R_B β) x * χ_b β x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => hIBP_B β
  have hRB_ibp_sum : ∑ β : ι, ∫ x in H, Wkp.value (m + 1) (R_B β) x * χ_b β x =
      -(∑ β : ι, ∫ x in H, Wkp.value m
        (wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)) x *
        W1p.value v x) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun β _ => hRB_ibp β
  exact real_visc_combine hLHS hIBP_A hIBP_B_sum hMain hRA_ibp hRB_ibp_sum hRem_sum

private abbrev viscousRemA {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (m : ℕ) {a : E → E} (ha : IsBoundedContDiffVec b (m + 2) a) (γ : ι)
    (U : Wkp (volume : Measure _) (normalHalfSpace (E := E) 0) 2 (m + 2)) :
    Wkp (volume : Measure _) (normalHalfSpace (E := E) 0) 2 (m + 1) :=
  wkpBoundedSMulL (Ω := normalHalfSpace (E := E) 0) (m + 1)
    (ha.one_add_norm_sq_comp_snd.deriv (WithLp.toLp 2 (0, b γ)))
    (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) (m + 1)
      (WithLp.toLp 2 ((1 : ℝ), (0 : E))) U) -
  ∑ β : ι, wkpBoundedSMulL (Ω := normalHalfSpace (E := E) 0) (m + 1)
    ((ha.coord_comp_snd β).deriv (WithLp.toLp 2 (0, b γ)))
    (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) (m + 1)
      (WithLp.toLp 2 ((0 : ℝ), b β)) U)

private abbrev viscousRemB {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (m : ℕ) {a : E → E} (ha : IsBoundedContDiffVec b (m + 2) a) (γ : ι)
    (U : Wkp (volume : Measure _) (normalHalfSpace (E := E) 0) 2 (m + 2)) (β : ι) :
    Wkp (volume : Measure _) (normalHalfSpace (E := E) 0) 2 (m + 1) :=
  -(wkpBoundedSMulL (Ω := normalHalfSpace (E := E) 0) (m + 1)
    ((ha.coord_comp_snd β).deriv (WithLp.toLp 2 (0, b γ)))
    (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) (m + 1)
      (WithLp.toLp 2 ((1 : ℝ), (0 : E))) U))

/-- Viscous tangential differentiation identity for any scalar `U ∈ W^{m+2,2}(H)` tested against
a smooth test function pair `(χ, v, dv)` representing `(φ, ∂_γ φ)`. -/
private lemma viscous_tangential_diff_identity {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 2) a)
    (γ : ι)
    (U : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 2))
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (v dv : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hv_val : (W1p.value v : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))] χ)
    (hv_grad : (W1p.gradient v : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      _root_.gradient χ)
    (hv_tr : (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v : E → ℝ) =ᵐ[volume]
      fun y => χ (WithLp.toLp 2 ((0 : ℝ), y)))
    (hdv_grad : (W1p.gradient dv : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      _root_.gradient (fun x => fderiv ℝ χ x (WithLp.toLp 2 ((0 : ℝ), b γ)))) :
    (∫ x in normalHalfSpace (E := E) 0,
        ⟪shearGrad (a x.snd) (W1p.gradient (Wkp.firstOrder (m + 1) U) x),
          shearGrad (a x.snd) (W1p.gradient (-dv) x)⟫_ℝ) =
      (∫ x in normalHalfSpace (E := E) 0, ⟪shearGrad (a x.snd)
          (W1p.gradient (Wkp.firstOrder m (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0)
            (m + 1) (WithLp.toLp 2 ((0 : ℝ), b γ)) U)) x),
          shearGrad (a x.snd) (W1p.gradient v x)⟫_ℝ) -
      (∫ x in normalHalfSpace (E := E) 0, Wkp.value m
          (wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) m
            (WithLp.toLp 2 ((1 : ℝ), (0 : E))) (viscousRemA b m ha γ U) +
            ∑ β : ι, wkpLineDerivL (Ω := normalHalfSpace (E := E) 0) m
              (WithLp.toLp 2 ((0 : ℝ), b β)) (viscousRemB b m ha γ U β)) x *
          W1p.value v x) -
      (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
          (Wkp.firstOrder m (viscousRemA b m ha γ U)) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v y) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let eγ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b γ)
  let dU : Wkp volume H 2 (m + 1) := wkpLineDerivL (Ω := H) (m + 1) eγ U
  refine viscous_tangential_diff_abstract b m a γ
    (Wkp.firstOrder (m + 1) U) (Wkp.firstOrder m dU) _ _ _ _ _ _ ?_ ?_
    (viscous_A_ae b (m + 1) ha U) (viscous_B_ae b (m + 1) ha U)
    (viscous_A_ae b m (ha.of_le (Nat.le_succ (m + 1))) dU)
    (viscous_B_ae b m (ha.of_le (Nat.le_succ (m + 1))) dU)
    hχ hχc v dv hv_val hv_grad hv_tr hdv_grad
  · rw [ContinuousLinearMap.map_sub, map_sum, wkp_lowerOrder_sub, wkp_lowerOrder_finsetSum,
      wkpLineDerivL_wkpBoundedSMulL m (ha.one_add_norm_sq_comp_snd.of_le (Nat.le_succ (m + 1)))
        eγ _,
      wkpLineDerivL_comm m eγ e₀ U, lowerOrder_wkpBoundedSMulL]
    have hsum : ∑ β : ι, wkpLineDerivL (Ω := H) m eγ
          (wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd β).of_le (Nat.le_succ (m + 1)))
            (wkpLineDerivL (Ω := H) (m + 1) (WithLp.toLp 2 ((0 : ℝ), b β)) U)) =
        (∑ β : ι, wkpBoundedSMulL (Ω := H) m
          (((ha.of_le (Nat.le_succ (m + 1))).coord_comp_snd β).of_le (Nat.le_succ m))
          (wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) dU)) +
        ∑ β : ι, Wkp.lowerOrder m (wkpBoundedSMulL (Ω := H) (m + 1)
          ((ha.coord_comp_snd β).deriv eγ)
          (wkpLineDerivL (Ω := H) (m + 1) (WithLp.toLp 2 ((0 : ℝ), b β)) U)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [wkpLineDerivL_wkpBoundedSMulL m ((ha.coord_comp_snd β).of_le (Nat.le_succ (m + 1)))
          eγ _,
        wkpLineDerivL_comm m eγ (WithLp.toLp 2 ((0 : ℝ), b β)) U, lowerOrder_wkpBoundedSMulL]
    rw [hsum]; abel
  · intro β
    rw [ContinuousLinearMap.map_sub, wkpLineDerivL_comm m eγ (WithLp.toLp 2 ((0 : ℝ), b β)) U,
      wkpLineDerivL_wkpBoundedSMulL m ((ha.coord_comp_snd β).of_le (Nat.le_succ (m + 1))) eγ _,
      wkpLineDerivL_comm m eγ e₀ U, wkp_lowerOrder_neg, lowerOrder_wkpBoundedSMulL]
    abel

private lemma pressure_tangential_diff_tang {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 2) a)
    (γ i : ι)
    (P : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1))
    {χ : WithLp 2 (ℝ × E) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (w dw : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hw_val : (W1p.value w : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))] χ)
    (hw_grad : (W1p.gradient w : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      _root_.gradient χ)
    (hw_tr : (W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w : E → ℝ) =ᵐ[volume]
      fun y => χ (WithLp.toLp 2 ((0 : ℝ), y)))
    (hdw_grad : (W1p.gradient dw : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      _root_.gradient (fun x => fderiv ℝ χ x (WithLp.toLp 2 ((0 : ℝ), b γ)))) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
    let eγ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b γ)
    let Q_p : Wkp volume H 2 (m + 1) :=
      wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd i).deriv eγ) P
    ∫ x in H, Wkp.value (m + 1) P x *
        (⟪(W1p.gradient (-dw) x).snd, b i⟫_ℝ -
          (W1p.gradient (-dw) x).fst * ⟪a x.snd, b i⟫_ℝ) =
      (∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m eγ P) x *
        (⟪(W1p.gradient w x).snd, b i⟫_ℝ -
          (W1p.gradient w x).fst * ⟪a x.snd, b i⟫_ℝ)) +
      (∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m e₀ Q_p) x * W1p.value w x) +
      (∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m Q_p) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let eγ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b γ)
  let ha_ci := ha.coord_comp_snd i
  let dP : Wkp volume H 2 m := wkpLineDerivL (Ω := H) m eγ P
  let Q_p : Wkp volume H 2 (m + 1) := wkpBoundedSMulL (Ω := H) (m + 1) (ha_ci.deriv eγ) P
  let χ_t : WithLp 2 (ℝ × E) → ℝ := fun x => fderiv ℝ χ x e₀
  let χ_i : WithLp 2 (ℝ × E) → ℝ :=
    fun x => fderiv ℝ χ x (WithLp.toLp 2 ((0 : ℝ), b i))
  have hχt_cd : ContDiff ℝ ∞ χ_t := (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hχt_supp : HasCompactSupport χ_t :=
    (hχc.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ e₀).map_zero
  have hχi_cd : ContDiff ℝ ∞ χ_i := (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hχi_supp : HasCompactSupport χ_i :=
    (hχc.fderiv ℝ).comp_left
      (ContinuousLinearMap.apply ℝ ℝ (WithLp.toLp 2 ((0 : ℝ), b i))).map_zero
  have hχt_mem : MemLp χ_t 2 μH :=
    (hχt_cd.continuous.memLp_of_hasCompactSupport hχt_supp).restrict _
  have hχi_mem : MemLp χ_i 2 μH :=
    (hχi_cd.continuous.memLp_of_hasCompactSupport hχi_supp).restrict _
  have hdχt_mem : MemLp (fun x => -(fderiv ℝ χ_t x eγ)) 2 μH :=
    ((((hχt_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hχt_supp.fderiv ℝ).comp_left
        (ContinuousLinearMap.apply ℝ ℝ eγ).map_zero)).restrict _).neg
  have hdχi_mem : MemLp (fun x => -(fderiv ℝ χ_i x eγ)) 2 μH :=
    ((((hχi_cd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hχi_supp.fderiv ℝ).comp_left
        (ContinuousLinearMap.apply ℝ ℝ eγ).map_zero)).restrict _).neg
  have hgrad_neg_dw : (W1p.gradient (-dw) : _ → WithLp 2 (ℝ × E)) =ᵐ[μH]
      fun x => -(_root_.gradient (fun y => fderiv ℝ χ y eγ) x) := by
    filter_upwards [W1p.gradient_neg_ae dw, hdw_grad] with x h1 h2
    rw [h1, Pi.neg_apply, h2]
  have hneg_fst : ∀ u : WithLp 2 (ℝ × E), (-u).fst = -u.fst := fun _ => rfl
  have hneg_snd : ∀ u : WithLp 2 (ℝ × E), (-u).snd = -u.snd := fun _ => rfl
  let aP : Wkp volume H 2 (m + 1) :=
    wkpBoundedSMulL (Ω := H) (m + 1) (ha_ci.of_le (Nat.le_succ (m + 1))) P
  have haP_deriv : wkpLineDerivL (Ω := H) m eγ aP =
      wkpBoundedSMulL (Ω := H) m (ha_ci.of_le (by omega)) dP + Wkp.lowerOrder m Q_p := by
    dsimp only [aP, Q_p, dP]
    rw [wkpLineDerivL_wkpBoundedSMulL m (ha_ci.of_le (Nat.le_succ (m + 1))) eγ P,
      lowerOrder_wkpBoundedSMulL]
  have hL_split : ∫ x in H, Wkp.value (m + 1) P x *
        (⟪(W1p.gradient (-dw) x).snd, b i⟫_ℝ -
          (W1p.gradient (-dw) x).fst * ⟪a x.snd, b i⟫_ℝ) =
      (∫ x in H, Wkp.value (m + 1) P x * (-(fderiv ℝ χ_i x eγ))) -
      (∫ x in H, Wkp.value (m + 1) aP x * (-(fderiv ℝ χ_t x eγ))) := by
    rw [integral_sub_mul (Wkp.value (m + 1) P) (Wkp.value (m + 1) aP) hdχi_mem hdχt_mem]
    refine integral_congr_ae ?_
    filter_upwards [hgrad_neg_dw,
      value_wkpBoundedSMulL_ae (Ω := H) (m + 1) (ha_ci.of_le (Nat.le_succ (m + 1))) P]
      with x hx haPx
    rw [hx, haPx]
    have hfst : (-(_root_.gradient (fun y => fderiv ℝ χ y eγ) x)).fst =
        -(fderiv ℝ χ_t x eγ) := by
      have h1 : (_root_.gradient (fun y => fderiv ℝ χ y eγ) x).fst = fderiv ℝ χ_t x eγ := by
        rw [← fderiv_comm_of_contDiff hχ eγ e₀ x, ← inner_gradient_left, inner_prod_e0]
      rw [hneg_fst, h1]
    have hsnd : ⟪(-(_root_.gradient (fun y => fderiv ℝ χ y eγ) x)).snd, b i⟫_ℝ =
        -(fderiv ℝ χ_i x eγ) := by
      have h1 : ⟪(_root_.gradient (fun y => fderiv ℝ χ y eγ) x).snd, b i⟫_ℝ =
          fderiv ℝ χ_i x eγ := by
        rw [← fderiv_comm_of_contDiff hχ eγ (WithLp.toLp 2 ((0 : ℝ), b i)) x,
          ← inner_gradient_left, inner_prod_eb]
      rw [hneg_snd, inner_neg_left, h1]
    rw [hfst, hsnd]; ring
  have h1_ibp := setIntegral_tangential_ibp_wkp m (b γ) P hχi_cd hχi_supp
  have h2_ibp : ∫ x in H, Wkp.value (m + 1) aP x * (-(fderiv ℝ χ_t x eγ)) =
      (∫ x in H, Wkp.value m (wkpBoundedSMulL (Ω := H) m (ha_ci.of_le (by omega)) dP) x
        * χ_t x) +
      (∫ x in H, Wkp.value (m + 1) Q_p x * χ_t x) := by
    rw [setIntegral_tangential_ibp_wkp m (b γ) aP hχt_cd hχt_supp, haP_deriv,
      integral_add_mul
        (Wkp.value m (wkpBoundedSMulL (Ω := H) m (ha_ci.of_le (by omega)) dP))
        (Wkp.value (m + 1) Q_p) hχt_mem]
    refine integral_congr_ae ?_
    filter_upwards [wkp_value_add_ae m _ _] with x hx
    rw [hx, ← Wkp.value_succ, add_mul]
  have hQp_ibp : ∫ x in H, Wkp.value (m + 1) Q_p x * χ_t x =
      -(∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m e₀ Q_p) x * W1p.value w x) -
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m Q_p) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y :=
    setIntegral_halfSpace_normal_ibp_w1p m Q_p hχ hχc w hw_val hw_tr
  have hMain_p : (∫ x in H, Wkp.value m dP x * χ_i x) -
        (∫ x in H, Wkp.value m
          (wkpBoundedSMulL (Ω := H) m (ha_ci.of_le (by omega)) dP) x * χ_t x) =
      ∫ x in H, Wkp.value m dP x *
        (⟪(W1p.gradient w x).snd, b i⟫_ℝ -
          (W1p.gradient w x).fst * ⟪a x.snd, b i⟫_ℝ) := by
    rw [integral_sub_mul (Wkp.value m dP)
      (Wkp.value m (wkpBoundedSMulL (Ω := H) m (ha_ci.of_le (by omega)) dP)) hχi_mem hχt_mem]
    refine integral_congr_ae ?_
    filter_upwards [hw_grad,
      value_wkpBoundedSMulL_ae (Ω := H) m (ha_ci.of_le (by omega)) dP] with x hgw hadP
    rw [hgw, hadP]
    have hfst : (_root_.gradient χ x).fst = χ_t x := by
      dsimp only [χ_t]; rw [← inner_gradient_left, inner_prod_e0]
    have hsnd : ⟪(_root_.gradient χ x).snd, b i⟫_ℝ = χ_i x := by
      dsimp only [χ_i]; rw [← inner_gradient_left, inner_prod_eb]
    rw [hfst, hsnd]; ring
  exact real_hp_tang_combine hL_split h1_ibp h2_ibp hQp_ibp hMain_p

lemma tangential_diff_comp_zero {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 2) a)
    {ν : ℝ} {isDirichlet : Bool}
    {f₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    {f' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 1)}
    {g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {G₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {G' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {U₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {U' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {P : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    (hsol : IsWeakFlattenedStokes b a ν isDirichlet
      (Wkp.value (m + 1) f₀) (fun i => Wkp.value (m + 1) (f' i))
      (Wkp.value (m + 2) g)
      (Wkp.firstOrder (m + 1) G₀) (fun i => Wkp.firstOrder (m + 1) (G' i))
      (Wkp.firstOrder (m + 1) U₀) (fun i => Wkp.firstOrder (m + 1) (U' i))
      (Wkp.value (m + 1) P))
    (γ : ι)
    (v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hv : isDirichlet = true → v ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
    let eγ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b γ)
    let R_A : Wkp volume H 2 (m + 1) :=
      wkpBoundedSMulL (Ω := H) (m + 1) (ha.one_add_norm_sq_comp_snd.deriv eγ)
        (wkpLineDerivL (Ω := H) (m + 1) e₀ U₀) -
      ∑ β : ι, wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd β).deriv eγ)
        (wkpLineDerivL (Ω := H) (m + 1) (WithLp.toLp 2 ((0 : ℝ), b β)) U₀)
    let R_B : ι → Wkp volume H 2 (m + 1) := fun β =>
      -(wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd β).deriv eγ)
        (wkpLineDerivL (Ω := H) (m + 1) e₀ U₀))
    let F₀ : Wkp volume H 2 m :=
      wkpLineDerivL (Ω := H) m eγ f₀ +
        ν • (wkpLineDerivL (Ω := H) m e₀ R_A +
          ∑ β : ι, wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β))
    let Gt₀ : Wkp volume H 2 (m + 1) := wkpLineDerivL (Ω := H) (m + 1) eγ G₀ + ν • R_A
    ν * (∫ x in H, ⟪shearGrad (a x.snd)
          (W1p.gradient (Wkp.firstOrder m (wkpLineDerivL (Ω := H) (m + 1) eγ U₀)) x),
          shearGrad (a x.snd) (W1p.gradient v x)⟫_ℝ) -
      (∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m eγ P) x * (W1p.gradient v x).fst) =
    (∫ x in H, Wkp.value m F₀ x * W1p.value v x) +
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m Gt₀) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v y := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let eγ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b γ)
  obtain ⟨Ma_bd, _, hMa_bd⟩ := ha.bounded
  let dU₀ : Wkp volume H 2 (m + 1) := wkpLineDerivL (Ω := H) (m + 1) eγ U₀
  let dP : Wkp volume H 2 m := wkpLineDerivL (Ω := H) m eγ P
  let R_A : Wkp volume H 2 (m + 1) :=
    wkpBoundedSMulL (Ω := H) (m + 1) (ha.one_add_norm_sq_comp_snd.deriv eγ)
      (wkpLineDerivL (Ω := H) (m + 1) e₀ U₀) -
    ∑ β : ι, wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd β).deriv eγ)
      (wkpLineDerivL (Ω := H) (m + 1) (WithLp.toLp 2 ((0 : ℝ), b β)) U₀)
  let R_B : ι → Wkp volume H 2 (m + 1) := fun β =>
    -(wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd β).deriv eγ)
      (wkpLineDerivL (Ω := H) (m + 1) e₀ U₀))
  let F₀ : Wkp volume H 2 m :=
    wkpLineDerivL (Ω := H) m eγ f₀ +
      ν • (wkpLineDerivL (Ω := H) m e₀ R_A +
        ∑ β : ι, wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β))
  let Gt₀ : Wkp volume H 2 (m + 1) := wkpLineDerivL (Ω := H) (m + 1) eγ G₀ + ν • R_A
  let L : W1p volume H 2 → ℝ := fun w =>
    (ν * (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient (Wkp.firstOrder m dU₀) x),
          shearGrad (a x.snd) (W1p.gradient w x)⟫_ℝ) -
      (∫ x in H, Wkp.value m dP x * (W1p.gradient w x).fst)) -
    ((∫ x in H, Wkp.value m F₀ x * W1p.value w x) +
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m Gt₀) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y)
  have hL_cont : Continuous L := by
    have hc1 : Continuous fun w : W1p volume H 2 =>
        ν * ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient (Wkp.firstOrder m dU₀) x),
          shearGrad (a x.snd) (W1p.gradient w x)⟫_ℝ :=
      continuous_const.mul (continuous_shearGrad_pairing ha.continuous hMa_bd _)
    have hc2 : Continuous fun w : W1p volume H 2 =>
        ∫ x in H, Wkp.value m dP x * (W1p.gradient w x).fst := by
      have heq : (fun w : W1p volume H 2 =>
            ∫ x in H, Wkp.value m dP x * (W1p.gradient w x).fst) =
          fun w => ⟪Wkp.value m dP,
            (WithLp.fstL 2 ℝ ℝ E).compLpL 2 μH (W1p.gradient w)⟫_ℝ := by
        ext w; rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL (W1p.gradient w)] with x hx
        rw [hx, WithLp.fstL_apply, RCLike.inner_apply, conj_trivial]
        exact mul_comm _ _
      rw [heq]
      exact continuous_const.inner
        (((WithLp.fstL 2 ℝ ℝ E).compLpL 2 μH).comp W1p.gradient).continuous
    have hc3 : Continuous fun w : W1p volume H 2 =>
        ∫ x in H, Wkp.value m F₀ x * W1p.value w x := by
      have heq : (fun w : W1p volume H 2 => ∫ x in H, Wkp.value m F₀ x * W1p.value w x) =
          fun w => ⟪Wkp.value m F₀, W1p.value w⟫_ℝ := by
        ext w; rw [L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun x => by
          dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring)
      rw [heq]; exact continuous_const.inner W1p.value.continuous
    have hc4 : Continuous fun w : W1p volume H 2 =>
        ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m Gt₀) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y :=
      (continuous_integral_lp_mul _).comp
        (W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0).continuous
    exact (hc1.sub hc2).sub (hc3.add hc4)
  have hL0 := eq_zero_of_tangential_smooth_pair m (b γ) isDirichlet G₀ L hL_cont
    (fun {χ} hχ hχc w dw hdw0 hw_val hw_grad hw_tr hdw_val hdw_grad hG_ibp => by
      have htest := isWeakFlattenedStokes_comp_zero b hsol (-dw) hdw0
      have hvisc := real_mul_sub_sub (ν := ν) (viscous_tangential_diff_identity b m ha γ U₀
        hχ hχc w dw hw_val hw_grad hw_tr hdw_grad)
      have hp_eq : ∫ x in H, Wkp.value (m + 1) P x * (W1p.gradient (-dw) x).fst =
          ∫ x in H, Wkp.value m dP x * (W1p.gradient w x).fst := by
        let χ_t : WithLp 2 (ℝ × E) → ℝ := fun x => fderiv ℝ χ x e₀
        have hχt_cd : ContDiff ℝ ∞ χ_t :=
          (hχ.fderiv_right (by simp)).clm_apply contDiff_const
        have hχt_supp : HasCompactSupport χ_t :=
          (hχc.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ e₀).map_zero
        have hgrad_neg_dw : (W1p.gradient (-dw) : _ → WithLp 2 (ℝ × E)) =ᵐ[μH]
            fun x => -(_root_.gradient (fun y => fderiv ℝ χ y eγ) x) := by
          filter_upwards [W1p.gradient_neg_ae dw, hdw_grad] with x h1 h2
          rw [h1, Pi.neg_apply, h2]
        have hneg_fst : ∀ u : WithLp 2 (ℝ × E), (-u).fst = -u.fst := fun _ => rfl
        have h1 : ∫ x in H, Wkp.value (m + 1) P x * (W1p.gradient (-dw) x).fst =
            ∫ x in H, Wkp.value (m + 1) P x * (-(fderiv ℝ χ_t x eγ)) := by
          refine integral_congr_ae (hgrad_neg_dw.mono fun x hx => ?_)
          dsimp only; rw [hx]; dsimp only
          have hfst : (_root_.gradient (fun y => fderiv ℝ χ y eγ) x).fst =
              fderiv ℝ χ_t x eγ := by
            rw [← fderiv_comm_of_contDiff hχ eγ e₀ x, ← inner_gradient_left, inner_prod_e0]
          rw [hneg_fst, hfst]
        have h2 : ∫ x in H, Wkp.value m dP x * χ_t x =
            ∫ x in H, Wkp.value m dP x * (W1p.gradient w x).fst := by
          refine integral_congr_ae (hw_grad.mono fun x hx => ?_)
          dsimp only; rw [hx]
          have hfst : (_root_.gradient χ x).fst = χ_t x := by
            dsimp only [χ_t]; rw [← inner_gradient_left, inner_prod_e0]
          rw [hfst]
        rw [h1, setIntegral_tangential_ibp_wkp m (b γ) P hχt_cd hχt_supp, h2]
      have hf_eq : ∫ x in H, Wkp.value (m + 1) f₀ x * W1p.value (-dw) x =
          ∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m eγ f₀) x * W1p.value w x := by
        have hval_neg : (W1p.value (-dw) : _ → ℝ) =ᵐ[μH]
            fun x => -(fderiv ℝ χ x eγ) := by
          filter_upwards [W1p.value_neg_ae dw, hdw_val] with x h1 h2
          rw [h1, Pi.neg_apply, h2]
        have h1 : ∫ x in H, Wkp.value (m + 1) f₀ x * W1p.value (-dw) x =
            ∫ x in H, Wkp.value (m + 1) f₀ x * (-(fderiv ℝ χ x eγ)) :=
          integral_congr_ae (hval_neg.mono fun x hx => by dsimp only; rw [hx])
        have h2 : ∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m eγ f₀) x * χ x =
            ∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m eγ f₀) x * W1p.value w x :=
          integral_congr_ae (hw_val.symm.mono fun x hx => by dsimp only; rw [hx])
        rw [h1, setIntegral_tangential_ibp_wkp m (b γ) f₀ hχ hχc, h2]
      have hF0_split := integral_wkp_value_add_smul m
        (wkpLineDerivL (Ω := H) m eγ f₀)
        (wkpLineDerivL (Ω := H) m e₀ R_A +
          ∑ β : ι, wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)) ν w
      have hG0_split := integral_halfSpaceTrace_add_smul m
        (wkpLineDerivL (Ω := H) (m + 1) eγ G₀) R_A ν w
      dsimp only [L]
      exact real_comp_zero_combine htest hvisc hp_eq hf_eq hG_ibp hF0_split hG0_split) v hv
  exact sub_eq_zero.mp hL0

lemma tangential_diff_comp_tang {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (m : ℕ)
    {a : E → E} (ha : IsBoundedContDiffVec b (m + 2) a)
    {ν : ℝ} {isDirichlet : Bool}
    {f₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    {f' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 1)}
    {g : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {G₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {G' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {U₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {U' : ι → Wkp (volume : Measure (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0) 2 (m + 2)}
    {P : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2 (m + 1)}
    (hsol : IsWeakFlattenedStokes b a ν isDirichlet
      (Wkp.value (m + 1) f₀) (fun i => Wkp.value (m + 1) (f' i))
      (Wkp.value (m + 2) g)
      (Wkp.firstOrder (m + 1) G₀) (fun i => Wkp.firstOrder (m + 1) (G' i))
      (Wkp.firstOrder (m + 1) U₀) (fun i => Wkp.firstOrder (m + 1) (U' i))
      (Wkp.value (m + 1) P))
    (γ i : ι)
    (v : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2)
    (hv : isDirichlet = true → v ∈ w1p0Submodule volume (normalHalfSpace (E := E) 0) 2) :
    let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
    let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
    let eγ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b γ)
    let R_A : Wkp volume H 2 (m + 1) :=
      wkpBoundedSMulL (Ω := H) (m + 1) (ha.one_add_norm_sq_comp_snd.deriv eγ)
        (wkpLineDerivL (Ω := H) (m + 1) e₀ (U' i)) -
      ∑ β : ι, wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd β).deriv eγ)
        (wkpLineDerivL (Ω := H) (m + 1) (WithLp.toLp 2 ((0 : ℝ), b β)) (U' i))
    let R_B : ι → Wkp volume H 2 (m + 1) := fun β =>
      -(wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd β).deriv eγ)
        (wkpLineDerivL (Ω := H) (m + 1) e₀ (U' i)))
    let Q_p : Wkp volume H 2 (m + 1) :=
      wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd i).deriv eγ) P
    let F'i : Wkp volume H 2 m :=
      wkpLineDerivL (Ω := H) m eγ (f' i) +
        ν • (wkpLineDerivL (Ω := H) m e₀ R_A +
          ∑ β : ι, wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)) +
        wkpLineDerivL (Ω := H) m e₀ Q_p
    let Gt'i : Wkp volume H 2 (m + 1) :=
      wkpLineDerivL (Ω := H) (m + 1) eγ (G' i) + ν • R_A + Q_p
    ν * (∫ x in H, ⟪shearGrad (a x.snd)
          (W1p.gradient (Wkp.firstOrder m (wkpLineDerivL (Ω := H) (m + 1) eγ (U' i))) x),
          shearGrad (a x.snd) (W1p.gradient v x)⟫_ℝ) -
      (∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m eγ P) x *
        (⟪(W1p.gradient v x).snd, b i⟫_ℝ - (W1p.gradient v x).fst * ⟪a x.snd, b i⟫_ℝ)) =
    (∫ x in H, Wkp.value m F'i x * W1p.value v x) +
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m Gt'i) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 v y := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let μH : Measure (WithLp 2 (ℝ × E)) := volume.restrict (H : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let eγ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b γ)
  obtain ⟨Ma_bd, _, hMa_bd⟩ := ha.bounded
  let ha_ci := ha.coord_comp_snd i
  let dU'i : Wkp volume H 2 (m + 1) := wkpLineDerivL (Ω := H) (m + 1) eγ (U' i)
  let dP : Wkp volume H 2 m := wkpLineDerivL (Ω := H) m eγ P
  let R_A : Wkp volume H 2 (m + 1) :=
    wkpBoundedSMulL (Ω := H) (m + 1) (ha.one_add_norm_sq_comp_snd.deriv eγ)
      (wkpLineDerivL (Ω := H) (m + 1) e₀ (U' i)) -
    ∑ β : ι, wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd β).deriv eγ)
      (wkpLineDerivL (Ω := H) (m + 1) (WithLp.toLp 2 ((0 : ℝ), b β)) (U' i))
  let R_B : ι → Wkp volume H 2 (m + 1) := fun β =>
    -(wkpBoundedSMulL (Ω := H) (m + 1) ((ha.coord_comp_snd β).deriv eγ)
      (wkpLineDerivL (Ω := H) (m + 1) e₀ (U' i)))
  let Q_p : Wkp volume H 2 (m + 1) := wkpBoundedSMulL (Ω := H) (m + 1) (ha_ci.deriv eγ) P
  let F'i : Wkp volume H 2 m :=
    wkpLineDerivL (Ω := H) m eγ (f' i) +
      ν • (wkpLineDerivL (Ω := H) m e₀ R_A +
        ∑ β : ι, wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β)) +
      wkpLineDerivL (Ω := H) m e₀ Q_p
  let Gt'i : Wkp volume H 2 (m + 1) :=
    wkpLineDerivL (Ω := H) (m + 1) eγ (G' i) + ν • R_A + Q_p
  let L : W1p volume H 2 → ℝ := fun w =>
    (ν * (∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient (Wkp.firstOrder m dU'i) x),
          shearGrad (a x.snd) (W1p.gradient w x)⟫_ℝ) -
      (∫ x in H, Wkp.value m dP x *
        (⟪(W1p.gradient w x).snd, b i⟫_ℝ -
          (W1p.gradient w x).fst * ⟪a x.snd, b i⟫_ℝ))) -
    ((∫ x in H, Wkp.value m F'i x * W1p.value w x) +
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m Gt'i) y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y)
  have hL_cont : Continuous L := by
    have hc1 : Continuous fun w : W1p volume H 2 =>
        ν * ∫ x in H, ⟪shearGrad (a x.snd) (W1p.gradient (Wkp.firstOrder m dU'i) x),
          shearGrad (a x.snd) (W1p.gradient w x)⟫_ℝ :=
      continuous_const.mul (continuous_shearGrad_pairing ha.continuous hMa_bd _)
    have hc2 : Continuous fun w : W1p volume H 2 =>
        ∫ x in H, Wkp.value m dP x *
          (⟪(W1p.gradient w x).snd, b i⟫_ℝ -
            (W1p.gradient w x).fst * ⟪a x.snd, b i⟫_ℝ) := by
      let Pv : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun x =>
        WithLp.toLp 2 (-(Wkp.value m dP x * ⟪a x.snd, b i⟫_ℝ), Wkp.value m dP x • b i)
      have hPv_mem : MemLp Pv 2 μH := by
        have h1 : MemLp (fun x => -(Wkp.value m dP x * ⟪a x.snd, b i⟫_ℝ)) 2 μH :=
          (((Lp.memLp (Wkp.value m dP)).norm.const_mul Ma_bd).mono'
            ((Lp.memLp _).aestronglyMeasurable.mul ha_ci.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun x => by
              rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm Ma_bd]
              exact mul_le_mul_of_nonneg_left
                ((abs_real_inner_le_norm _ _).trans
                  (by rw [b.orthonormal.1 i, mul_one]; exact hMa_bd x.snd))
                (abs_nonneg _))).neg
        have h2 : MemLp (fun x => Wkp.value m dP x • b i) 2 μH :=
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (b i)).comp_memLp
            (Wkp.value m dP)
        exact memLp_prod_toLp h1 h2
      let PvLp : Lp (WithLp 2 (ℝ × E)) 2 μH := hPv_mem.toLp Pv
      have heq : (fun w : W1p volume H 2 => ∫ x in H, Wkp.value m dP x *
            (⟪(W1p.gradient w x).snd, b i⟫_ℝ -
              (W1p.gradient w x).fst * ⟪a x.snd, b i⟫_ℝ)) =
          fun w => ⟪PvLp, W1p.gradient w⟫_ℝ := by
        ext w; rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hPv_mem.coeFn_toLp] with x hx
        rw [hx]
        change _ = ⟪Pv x, W1p.gradient w x⟫_ℝ
        rw [WithLp.prod_inner_apply]
        change _ = ⟪(Pv x).fst, (W1p.gradient w x).fst⟫_ℝ +
          ⟪(Pv x).snd, (W1p.gradient w x).snd⟫_ℝ
        have hpf : (Pv x).fst = -(Wkp.value m dP x * ⟪a x.snd, b i⟫_ℝ) := rfl
        have hps : (Pv x).snd = Wkp.value m dP x • b i := rfl
        rw [hpf, hps, inner_smul_left, real_inner_comm (b i)]
        simp only [RCLike.inner_apply, conj_trivial]; ring
      rw [heq]; exact continuous_const.inner W1p.gradient.continuous
    have hc3 : Continuous fun w : W1p volume H 2 =>
        ∫ x in H, Wkp.value m F'i x * W1p.value w x := by
      have heq : (fun w : W1p volume H 2 => ∫ x in H, Wkp.value m F'i x * W1p.value w x) =
          fun w => ⟪Wkp.value m F'i, W1p.value w⟫_ℝ := by
        ext w; rw [L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun x => by
          dsimp only; rw [RCLike.inner_apply, conj_trivial]; ring)
      rw [heq]; exact continuous_const.inner W1p.value.continuous
    have hc4 : Continuous fun w : W1p volume H 2 =>
        ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 (Wkp.firstOrder m Gt'i) y *
          W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 w y :=
      (continuous_integral_lp_mul _).comp
        (W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0).continuous
    exact (hc1.sub hc2).sub (hc3.add hc4)
  have hL0 := eq_zero_of_tangential_smooth_pair m (b γ) isDirichlet (G' i) L hL_cont
    (fun {χ} hχ hχc w dw hdw0 hw_val hw_grad hw_tr hdw_val hdw_grad hG_ibp => by
      have htest := isWeakFlattenedStokes_comp_tang b hsol i (-dw) hdw0
      have hvisc := real_mul_sub_sub (ν := ν) (viscous_tangential_diff_identity b m ha γ (U' i)
        hχ hχc w dw hw_val hw_grad hw_tr hdw_grad)
      have hp_eq := pressure_tangential_diff_tang b m ha γ i P hχ hχc w dw
        hw_val hw_grad hw_tr hdw_grad
      have hf_eq : ∫ x in H, Wkp.value (m + 1) (f' i) x * W1p.value (-dw) x =
          ∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m eγ (f' i)) x * W1p.value w x := by
        have hval_neg : (W1p.value (-dw) : _ → ℝ) =ᵐ[μH]
            fun x => -(fderiv ℝ χ x eγ) := by
          filter_upwards [W1p.value_neg_ae dw, hdw_val] with x h1 h2
          rw [h1, Pi.neg_apply, h2]
        have h1 : ∫ x in H, Wkp.value (m + 1) (f' i) x * W1p.value (-dw) x =
            ∫ x in H, Wkp.value (m + 1) (f' i) x * (-(fderiv ℝ χ x eγ)) :=
          integral_congr_ae (hval_neg.mono fun x hx => by dsimp only; rw [hx])
        have h2 : ∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m eγ (f' i)) x * χ x =
            ∫ x in H, Wkp.value m (wkpLineDerivL (Ω := H) m eγ (f' i)) x * W1p.value w x :=
          integral_congr_ae (hw_val.symm.mono fun x hx => by dsimp only; rw [hx])
        rw [h1, setIntegral_tangential_ibp_wkp m (b γ) (f' i) hχ hχc, h2]
      have hFi_split := integral_wkp_value_add_smul_add m
        (wkpLineDerivL (Ω := H) m eγ (f' i))
        (wkpLineDerivL (Ω := H) m e₀ R_A +
          ∑ β : ι, wkpLineDerivL (Ω := H) m (WithLp.toLp 2 ((0 : ℝ), b β)) (R_B β))
        (wkpLineDerivL (Ω := H) m e₀ Q_p) ν w
      have hGi_split := integral_halfSpaceTrace_add_smul_add m
        (wkpLineDerivL (Ω := H) (m + 1) eγ (G' i)) R_A Q_p ν w
      dsimp only [L]
      exact real_comp_tang_combine htest hvisc hp_eq hf_eq hG_ibp hFi_split hGi_split) v hv
  exact sub_eq_zero.mp hL0

end TangentialDiff

end TauCeti.PDE
