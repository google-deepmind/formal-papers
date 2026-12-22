/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.MeasureLimits

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Critical-Image Measure-Zero Theorem (Without Sard)

This module proves `Real.locally_const_on_rolle_level` and `Real.volume_image_crit_eq_zero`:
for a `D`-definable `C²` map `g : V → Fin q → ℝ` whose coordinate gradients satisfy a nontrivial
linear dependence modulo the pullback Rolle 1-forms everywhere on open `V`, the image of the
Rolle intersection has Lebesgue measure zero.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Real

/-! ### 5. Critical-Image Measure-Zero Theorem (Without Sard) -/

private lemma surjective_formMap_of_li {d r : ℕ} {w : Fin r → Fin d → ℝ}
    (hlin : LinearIndependent ℝ w) :
    Function.Surjective (LinearMap.pi fun j : Fin r ↦ (formCLM (w j)).toLinearMap) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    LinearMap.pi fun j : Fin r ↦ (formCLM (w j)).toLinearMap
  let G : Matrix (Fin r) (Fin r) ℝ := gramMatrix w
  have hGdet : G.det ≠ 0 := (linearIndependent_iff_gramDet_ne_zero w).mp hlin
  intro y
  let c : Fin r → ℝ := G⁻¹.mulVec y
  refine ⟨∑ b : Fin r, c b • w b, funext fun a ↦ ?_⟩
  have h1 : L (∑ b : Fin r, c b • w b) a = (G.mulVec c) a := by
    simp only [L, LinearMap.pi_apply, ContinuousLinearMap.coe_coe, map_sum, map_smul,
      formCLM_apply, smul_eq_mul, Matrix.mulVec, dotProduct, G, gramMatrix_apply]
    apply Finset.sum_congr rfl; intro b _
    rw [mul_comm]
  rw [h1]
  have hinv : G.mulVec c = y := by
    simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hGdet),
      Matrix.one_mulVec]
  exact congrFun hinv a

private lemma fderiv_apply_eq_formCLM {d : ℕ} {f : (Fin d → ℝ) → ℝ} {u : Fin d → ℝ}
    (v : Fin d → ℝ) :
    fderiv ℝ f u v = formCLM (fun t ↦ fderiv ℝ f u (Pi.single t 1)) v := by
  classical
  have hv : v = ∑ t : Fin d, v t • Pi.single t (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, formCLM_apply]
  apply Finset.sum_congr rfl; intro t _; ring

/-- Local constancy on an intersection of pullback Rolle leaves and level sets: if the pullback
1-forms `{b_j}` and level gradients `{∇h_i}` are linearly independent on open `V` and `∇f` lies
in their span everywhere on `V`, then `f` is locally constant on
`{x ∈ V | ∀ j, Ψ x ∈ L j ∧ h x = c}`. -/
theorem locally_const_on_rolle_level {d n k r : ℕ} {V : Set (Fin d → ℝ)}
    {Ψ : (Fin d → ℝ) → Fin n → ℝ}
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → Fin n → ℝ}
    {L : Fin k → Set (Fin n → ℝ)}
    {h : (Fin d → ℝ) → Fin r → ℝ} {c : Fin r → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hV : IsOpen V) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    (hh : ContDiffOn ℝ 1 h V) (hf : ContDiffOn ℝ 1 f V)
    (hlin : ∀ u ∈ V, LinearIndependent ℝ (Fin.append
      (fun j : Fin k ↦ pullbackForm Ψ (a j) u)
      (fun i : Fin r ↦ fun t ↦ fderiv ℝ (fun x ↦ h x i) u (Pi.single t 1))))
    (hspan : ∀ u ∈ V, (fun t ↦ fderiv ℝ f u (Pi.single t 1)) ∈
      Submodule.span ℝ (Set.range (Fin.append
        (fun j : Fin k ↦ pullbackForm Ψ (a j) u)
        (fun i : Fin r ↦ fun t ↦ fderiv ℝ (fun x ↦ h x i) u (Pi.single t 1)))))
    {p : Fin d → ℝ} (hpV : p ∈ V) (hpL : ∀ j, Ψ p ∈ L j) (hph : h p = c) :
    ∃ W : Set (Fin d → ℝ), IsOpen W ∧ W ⊆ V ∧ p ∈ W ∧
      ∀ x ∈ W, (∀ j, Ψ x ∈ L j) → h x = c → f x = f p := by
  have hloc : ∀ j : Fin k, ∃ Wj : Set (Fin n → ℝ), IsOpen Wj ∧ Wj ⊆ U j ∧ Ψ p ∈ Wj ∧
      ∃ Fj : (Fin n → ℝ) → ℝ, ContDiffOn ℝ 1 Fj Wj ∧
        L j ∩ Wj = {y ∈ Wj | Fj y = 0} ∧
        ∀ y ∈ L j ∩ Wj, ∃ lam : ℝ, lam ≠ 0 ∧ HasFDerivAt Fj
          (lam • (∑ l : Fin n, a j y l • ContinuousLinearMap.proj (R := ℝ) l)) y :=
    fun j ↦ (hL j).2.2.2.1 (Ψ p) (hpL j)
  choose Wj hWj_open hWjU hpWj Fj hFj_cd hLWj hFj_deriv using hloc
  choose lam hlam_ne hFj_p using fun j : Fin k ↦ hFj_deriv j (Ψ p) ⟨hpL j, hpWj j⟩
  let V₀ : Set (Fin d → ℝ) := V ∩ ⋂ j : Fin k, Ψ ⁻¹' (Wj j)
  have hV₀_open : IsOpen V₀ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hΨc := hΨ.continuousOn.continuousAt (hV.mem_nhds hx.1)
    exact Filter.inter_mem (hV.mem_nhds hx.1)
      (Filter.iInter_mem.mpr fun j ↦ hΨc ((hWj_open j).mem_nhds (Set.mem_iInter.mp hx.2 j)))
  have hpV₀ : p ∈ V₀ := ⟨hpV, Set.mem_iInter.mpr hpWj⟩
  let G : (Fin d → ℝ) → Fin (k + r) → ℝ :=
    fun x ↦ Fin.append (fun j ↦ Fj j (Ψ x)) (fun i ↦ h x i - c i)
  have hGp : G p = 0 := by
    ext idx
    refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) idx
    · simp only [G, Fin.append_left, Pi.zero_apply]
      exact (Set.ext_iff.mp (hLWj j) (Ψ p)).mp ⟨hpL j, hpWj j⟩ |>.2
    · simp [G, Fin.append_right, hph]
  have hG_cd : ContDiffAt ℝ 1 G p := by
    rw [contDiffAt_pi]
    intro idx
    refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) idx
    · have h1 := (hFj_cd j).contDiffAt ((hWj_open j).mem_nhds (hpWj j))
      have h2 := hΨ.contDiffAt (hV.mem_nhds hpV)
      exact (h1.comp p h2).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [G, Fin.append_left])
    · have h1 := (contDiffOn_pi.mp hh i).contDiffAt (hV.mem_nhds hpV)
      exact (h1.sub (contDiffAt_const (c := c i))).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [G, Fin.append_right])
  let rowP : Fin (k + r) → Fin d → ℝ := Fin.append
    (fun j ↦ lam j • pullbackForm Ψ (a j) p)
    (fun i ↦ fun t ↦ fderiv ℝ (fun x ↦ h x i) p (Pi.single t 1))
  let G'_clm : (Fin d → ℝ) →L[ℝ] (Fin (k + r) → ℝ) :=
    ContinuousLinearMap.pi fun idx ↦ formCLM (rowP idx)
  have hG_fd : HasFDerivAt G G'_clm p := by
    rw [hasFDerivAt_pi]
    intro idx
    refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) idx
    · have hΨp : DifferentiableAt ℝ Ψ p :=
        (hΨ.contDiffAt (hV.mem_nhds hpV)).differentiableAt one_ne_zero
      have hcomp := hasFDerivAt_comp_of_isRolleLeaf hΨp (hFj_p j)
      convert hcomp using 1
      · funext x; simp [Fin.append_left]
      · ext v
        simp only [smul_apply, smul_eq_mul,
          rowP, Fin.append_left, formCLM_apply, Pi.smul_apply, pullbackForm_apply]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _; ring
    · have hhi : DifferentiableAt ℝ (fun x ↦ h x i) p :=
        ((contDiffOn_pi.mp hh i).contDiffAt (hV.mem_nhds hpV)).differentiableAt one_ne_zero
      have hsub := hhi.hasFDerivAt.sub_const (c i)
      convert hsub using 1
      · funext x; simp [Fin.append_right]
      · ext v
        simp only [rowP, Fin.append_right]
        exact (fderiv_apply_eq_formCLM v).symm
  have hrowP_li : LinearIndependent ℝ rowP := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hcoeff
    let coeff' : Fin (k + r) → ℝ := Fin.append
      (fun j ↦ coeff (Fin.castAdd r j) * lam j) (fun i ↦ coeff (Fin.natAdd k i))
    have hsum : ∑ idx : Fin (k + r), coeff' idx • Fin.append
        (fun j ↦ pullbackForm Ψ (a j) p)
        (fun i ↦ fun t ↦ fderiv ℝ (fun x ↦ h x i) p (Pi.single t 1)) idx = 0 := by
      rw [← hcoeff]
      apply Finset.sum_congr rfl
      intro idx _
      refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) idx
      · simp [coeff', rowP, smul_smul]
      · simp [coeff', rowP]
    have h0 := Fintype.linearIndependent_iff.mp (hlin p hpV) coeff' hsum
    intro idx
    refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) idx
    · have hj := h0 (Fin.castAdd r j)
      simp only [coeff', Fin.append_left] at hj
      exact (mul_eq_zero.mp hj).resolve_right (hlam_ne j)
    · simpa [coeff', Fin.append_right] using h0 (Fin.natAdd k i)
  let K : Submodule ℝ (Fin d → ℝ) := LinearMap.ker G'_clm.toLinearMap
  obtain ⟨M, hKM⟩ := Submodule.exists_isCompl K
  let P : (Fin d → ℝ) →L[ℝ] K := (K.projectionOnto M hKM).toContinuousLinearMap
  let Φ : (Fin d → ℝ) → (Fin (k + r) → ℝ) × K := fun x ↦ (G x, P (x - p))
  have hΦp : Φ p = (0, 0) := Prod.ext hGp (by simp [Φ])
  have hG'_surj : Function.Surjective G'_clm.toLinearMap :=
    surjective_formMap_of_li hrowP_li
  let dΦ_lin : (Fin d → ℝ) →ₗ[ℝ] (Fin (k + r) → ℝ) × K :=
    G'_clm.toLinearMap.prod (K.projectionOnto M hKM)
  have hdΦ_inj : Function.Injective dΦ_lin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : v ∈ K := LinearMap.mem_ker.mpr (congrArg Prod.fst hv)
    have h2 : K.projectionOnto M hKM v = 0 := congrArg Prod.snd hv
    rw [Submodule.projectionOnto_apply_of_mem_left hKM h1] at h2
    exact congrArg Subtype.val h2
  have hdΦ_surj : Function.Surjective dΦ_lin := by
    rintro ⟨y, z⟩
    obtain ⟨v₀, hv₀⟩ := hG'_surj y
    let v : Fin d → ℝ := (v₀ - (K.projectionOnto M hKM v₀ : Fin d → ℝ)) + (z : Fin d → ℝ)
    refine ⟨v, Prod.ext ?_ ?_⟩
    · have h1 : G'_clm.toLinearMap (K.projectionOnto M hKM v₀ : Fin d → ℝ) = 0 :=
        LinearMap.mem_ker.mp (K.projectionOnto M hKM v₀).property
      have h2 : G'_clm.toLinearMap (z : Fin d → ℝ) = 0 := LinearMap.mem_ker.mp z.property
      change G'_clm.toLinearMap
        ((v₀ - (K.projectionOnto M hKM v₀ : Fin d → ℝ)) + (z : Fin d → ℝ)) = y
      rw [map_add, map_sub, hv₀, h1, h2, sub_zero, add_zero]
    · change K.projectionOnto M hKM
        ((v₀ - (K.projectionOnto M hKM v₀ : Fin d → ℝ)) + (z : Fin d → ℝ)) = z
      rw [map_add, map_sub, Submodule.projectionOnto_apply_left hKM,
        Submodule.projectionOnto_apply_left hKM, sub_self, zero_add]
  let e : (Fin d → ℝ) ≃L[ℝ] (Fin (k + r) → ℝ) × K :=
    (LinearEquiv.ofBijective dΦ_lin ⟨hdΦ_inj, hdΦ_surj⟩).toContinuousLinearEquiv
  have hΦ_cd : ContDiffAt ℝ 1 Φ p :=
    hG_cd.prodMk (P.contDiff.contDiffAt.comp p (contDiffAt_id.sub contDiffAt_const))
  have hΦ_fd : HasFDerivAt Φ (e : (Fin d → ℝ) →L[ℝ] (Fin (k + r) → ℝ) × K) p := by
    have hP_fd : HasFDerivAt (fun x ↦ P (x - p)) P p := by
      have hc := P.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
      rwa [ContinuousLinearMap.comp_id] at hc
    convert hG_fd.prodMk hP_fd using 1
    ext v <;> rfl
  have hΦ_strict := hΦ_cd.hasStrictFDerivAt hΦ_fd one_ne_zero
  let Ψloc : (Fin (k + r) → ℝ) × K → Fin d → ℝ := hΦ_cd.localInverse hΦ_fd one_ne_zero
  have hΨloc_cd : ContDiffAt ℝ 1 Ψloc (0, 0) := hΦp ▸ hΦ_cd.to_localInverse hΦ_fd one_ne_zero
  have hΨloc_0 : Ψloc (0, 0) = p := hΦp ▸ hΦ_cd.localInverse_apply_image hΦ_fd one_ne_zero
  let u : K → Fin d → ℝ := fun z ↦ Ψloc (0, z)
  have hu_cd_at : ContDiffAt ℝ 1 u 0 :=
    hΨloc_cd.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hu_ev : ∀ᶠ z in 𝓝 (0 : K),
      ContDiffAt ℝ 1 u z ∧ u z ∈ V₀ ∧ Φ (u z) = (0, z) := by
    have h1 : ∀ᶠ z in 𝓝 (0 : K), ContDiffAt ℝ 1 u z := hu_cd_at.eventually (by simp)
    have h2 : ∀ᶠ z in 𝓝 (0 : K), u z ∈ V₀ :=
      hu_cd_at.continuousAt (by simpa [u, hΨloc_0] using hV₀_open.mem_nhds hpV₀)
    have h3 : ∀ᶠ z in 𝓝 (0 : K), Φ (u z) = (0, z) :=
      (continuousAt_const.prodMk continuousAt_id).eventually
        (hΦp ▸ hΦ_strict.eventually_right_inverse)
    exact h1.and (h2.and h3)
  obtain ⟨δ, hδ, hbδ⟩ := Metric.mem_nhds_iff.mp hu_ev
  obtain ⟨W₀, hW₀_sub, hW₀_open, hpW₀⟩ := mem_nhds_iff.mp
    (Filter.eventually_and.mpr ⟨hV₀_open.mem_nhds hpV₀, hΦ_strict.eventually_left_inverse⟩)
  let W : Set (Fin d → ℝ) := W₀ ∩ {x | P (x - p) ∈ Metric.ball (0 : K) δ}
  refine ⟨W, hW₀_open.inter (Metric.isOpen_ball.preimage
    (P.continuous.comp (continuous_id.sub continuous_const))),
    fun x hx ↦ (hW₀_sub hx.1).1.1, ⟨hpW₀, by simp [Metric.mem_ball, hδ]⟩, ?_⟩
  intro x hxW hxL hxh
  have hxV₀ : x ∈ V₀ := (hW₀_sub hxW.1).1
  have hGx : G x = 0 := by
    ext idx
    refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) idx
    · simp only [G, Fin.append_left, Pi.zero_apply]
      exact ((Set.ext_iff.mp (hLWj j) (Ψ x)).mp ⟨hxL j, Set.mem_iInter.mp hxV₀.2 j⟩).2
    · simp [G, Fin.append_right, hxh]
  let z₀ : K := P (x - p)
  have hz₀_ball : z₀ ∈ Metric.ball (0 : K) δ := hxW.2
  have huz₀ : u z₀ = x := by
    have hΦx : Φ x = (0, z₀) := Prod.ext hGx rfl
    change Ψloc (0, z₀) = x
    rw [← hΦx]
    exact (hW₀_sub hxW.1).2
  -- Show `s ↦ f (u (s • z₀))` has derivative `0` on `[0, 1]`.
  let γ : ℝ → Fin d → ℝ := fun s ↦ u (s • z₀)
  have hsz_ball : ∀ s ∈ Icc (0 : ℝ) 1, s • z₀ ∈ Metric.ball (0 : K) δ := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
    have hz_lt : ‖z₀‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hz₀_ball
    calc s * ‖z₀‖ ≤ 1 * ‖z₀‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z₀)
      _ < δ := by linarith
  have hγ_diff : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ s := fun s hs ↦ by
    have hu_d : DifferentiableAt ℝ u (s • z₀) :=
      (hbδ (hsz_ball s hs)).1.differentiableAt one_ne_zero
    have hs_d : DifferentiableAt ℝ (fun t : ℝ ↦ t • z₀) s :=
      (hasDerivAt_id s |>.smul_const z₀).differentiableAt
    change DifferentiableAt ℝ (u ∘ fun t : ℝ ↦ t • z₀) s
    exact hu_d.comp s hs_d
  have hγ_deriv0 : ∀ s ∈ Icc (0 : ℝ) 1, deriv (f ∘ γ) s = 0 := fun s hs ↦ by
    have hprops := hbδ (hsz_ball s hs)
    have hγV₀ : γ s ∈ V₀ := hprops.2.1
    have hγG : G (γ s) = 0 := congrArg Prod.fst hprops.2.2
    have hγd : HasDerivAt γ (deriv γ s) s := (hγ_diff s hs).hasDerivAt
    have hf_d : DifferentiableAt ℝ f (γ s) :=
      (hf.contDiffAt (hV.mem_nhds hγV₀.1)).differentiableAt one_ne_zero
    have hfg := hf_d.hasFDerivAt.comp_hasDerivAt s hγd
    rw [hfg.deriv, fderiv_apply_eq_formCLM (deriv γ s)]
    -- `deriv γ s` is orthogonal to every `pullbackForm Ψ (a j) (γ s)` and `∇(h · i) (γ s)`.
    have horth_L : ∀ j : Fin k, formCLM (pullbackForm Ψ (a j) (γ s)) (deriv γ s) = 0 := by
      intro j
      have hconst : ∀ t ∈ Icc (0 : ℝ) 1, Fj j (Ψ (γ t)) = 0 := fun t ht ↦ by
        have hGt : G (γ t) = 0 := congrArg Prod.fst (hbδ (hsz_ball t ht)).2.2
        simpa [G, Fin.append_left] using congrFun hGt (Fin.castAdd r j)
      have hγL : Ψ (γ s) ∈ L j ∩ Wj j := by
        have hWj_mem : Ψ (γ s) ∈ Wj j := Set.mem_iInter.mp hγV₀.2 j
        exact (Set.ext_iff.mp (hLWj j) (Ψ (γ s))).mpr ⟨hWj_mem, hconst s hs⟩
      obtain ⟨lam', hlam'_ne, hFj_s⟩ := hFj_deriv j (Ψ (γ s)) hγL
      have hΨ_d : DifferentiableAt ℝ Ψ (γ s) :=
        (hΨ.contDiffAt (hV.mem_nhds hγV₀.1)).differentiableAt one_ne_zero
      have hcomp := (hasFDerivAt_comp_of_isRolleLeaf hΨ_d hFj_s).comp_hasDerivAt s hγd
      have hzero : deriv ((fun x ↦ Fj j (Ψ x)) ∘ γ) s = 0 := by
        have hev : ((fun x ↦ Fj j (Ψ x)) ∘ γ) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
          have hball_t : ∀ᶠ t in 𝓝 s, t • z₀ ∈ Metric.ball (0 : K) δ :=
            (continuous_id.smul continuous_const).continuousAt
              (Metric.isOpen_ball.mem_nhds (hsz_ball s hs))
          filter_upwards [hball_t] with t ht
          have hGt : G (γ t) = 0 := congrArg Prod.fst (hbδ ht).2.2
          simpa [G, Fin.append_left] using congrFun hGt (Fin.castAdd r j)
        rw [hev.deriv_eq, deriv_const]
      rw [hcomp.deriv] at hzero
      simp only [smul_apply, smul_eq_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left hlam'_ne
    have horth_h : ∀ i : Fin r,
        formCLM (fun t ↦ fderiv ℝ (fun x ↦ h x i) (γ s) (Pi.single t 1)) (deriv γ s) = 0 := by
      intro i
      have hhi_d : DifferentiableAt ℝ (fun x ↦ h x i) (γ s) :=
        ((contDiffOn_pi.mp hh i).contDiffAt (hV.mem_nhds hγV₀.1)).differentiableAt one_ne_zero
      have hcomp := hhi_d.hasFDerivAt.comp_hasDerivAt s hγd
      have hzero : deriv ((fun x ↦ h x i) ∘ γ) s = 0 := by
        have hev : ((fun x ↦ h x i) ∘ γ) =ᶠ[𝓝 s] fun _ ↦ c i := by
          have hball_t : ∀ᶠ t in 𝓝 s, t • z₀ ∈ Metric.ball (0 : K) δ :=
            (continuous_id.smul continuous_const).continuousAt
              (Metric.isOpen_ball.mem_nhds (hsz_ball s hs))
          filter_upwards [hball_t] with t ht
          have hGt : G (γ t) = 0 := congrArg Prod.fst (hbδ ht).2.2
          have hi0 := congrFun hGt (Fin.natAdd k i)
          simp only [G, Fin.append_right, Pi.zero_apply, sub_eq_zero] at hi0
          exact hi0
        rw [hev.deriv_eq, deriv_const]
      rw [hcomp.deriv, fderiv_apply_eq_formCLM (deriv γ s)] at hzero
      exact hzero
    -- Since `∇f (γ s)` lies in the span, `formCLM (∇f (γ s)) (deriv γ s) = 0`.
    have hker : (fun t ↦ fderiv ℝ f (γ s) (Pi.single t 1)) ∈
        LinearMap.ker (formCLM (deriv γ s)).toLinearMap := by
      refine Submodule.span_le.mpr ?_ (hspan (γ s) hγV₀.1)
      rintro w ⟨idx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      have hsymm : formCLM (deriv γ s) (Fin.append (fun j ↦ pullbackForm Ψ (a j) (γ s))
          (fun i t ↦ fderiv ℝ (fun x ↦ h x i) (γ s) (Pi.single t 1)) idx) =
          formCLM (Fin.append (fun j ↦ pullbackForm Ψ (a j) (γ s))
            (fun i t ↦ fderiv ℝ (fun x ↦ h x i) (γ s) (Pi.single t 1)) idx) (deriv γ s) := by
        simp only [formCLM_apply]; apply Finset.sum_congr rfl; intro t _; ring
      rw [hsymm]
      refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) idx
      · simpa only [Fin.append_left] using horth_L j
      · simpa only [Fin.append_right] using horth_h i
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hker
    convert hker using 1
    simp only [formCLM_apply]; apply Finset.sum_congr rfl; intro t _; ring
  have hfγ_cont : ContinuousOn (f ∘ γ) (Icc (0 : ℝ) 1) := fun s hs ↦
    (((hf.contDiffAt (hV.mem_nhds (hbδ (hsz_ball s hs)).2.1.1)).differentiableAt one_ne_zero).comp
      s (hγ_diff s hs)).continuousAt.continuousWithinAt
  have hfγ_d : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (f ∘ γ) 0 s := fun s hs ↦ by
    have hIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hd := ((hf.contDiffAt (hV.mem_nhds (hbδ (hsz_ball s hIcc)).2.1.1)).differentiableAt
      one_ne_zero).comp s (hγ_diff s hIcc)
    simpa [hγ_deriv0 s hIcc] using hd.hasDerivAt
  have hEq01 : (f ∘ γ) 1 = (f ∘ γ) 0 := by
    by_contra hne
    obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope (f ∘ γ) (fun _ ↦ (0 : ℝ))
      (by norm_num : (0 : ℝ) < 1) hfγ_cont hfγ_d
    simp only [sub_zero, div_one] at hsl
    exact hne (sub_eq_zero.mp hsl.symm)
  simpa [γ, huz₀, u, hΨloc_0] using hEq01

private lemma isSigmaCompact_image_rolle {d n q k : ℕ} {V : Set (Fin d → ℝ)}
    {Ψ : (Fin d → ℝ) → Fin n → ℝ} {g : (Fin d → ℝ) → Fin q → ℝ}
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → Fin n → ℝ}
    {L : Fin k → Set (Fin n → ℝ)}
    (hV : IsOpen V) (hΨ_cont : ContinuousOn Ψ V) (hmaps : ∀ j, MapsTo Ψ V (U j))
    (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j)) (hg_cont : ContinuousOn g V) :
    MeasurableSet (g '' {u ∈ V | ∀ j : Fin k, Ψ u ∈ L j}) := by
  let Z : Set (Fin d → ℝ) := {u ∈ V | ∀ j : Fin k, Ψ u ∈ L j}
  have hZ_cl_V : IsClosed (((↑) : V → Fin d → ℝ) ⁻¹' Z) := by
    have hEq : ((↑) : V → Fin d → ℝ) ⁻¹' Z =
        ⋂ j : Fin k, (fun u : V ↦ (⟨Ψ u.val, hmaps j u.property⟩ : U j)) ⁻¹'
          (((↑) : U j → Fin n → ℝ) ⁻¹' L j) := by
      ext ⟨u, hu⟩; simp [Z]
    rw [hEq]
    refine isClosed_iInter fun j ↦ (hL j).2.2.1.preimage ?_
    exact Continuous.subtype_mk (hΨ_cont.domRestrict) _
  obtain ⟨Fcl, hFcl, hFcl_eq⟩ := isClosed_induced_iff.mp hZ_cl_V
  -- Exhaust open `V` by countable rational closed balls `closedBall (q_c) r ⊆ V`.
  let ι := {qr : (Fin d → ℚ) × ℚ // 0 < qr.2 ∧
    Metric.closedBall (fun i ↦ (qr.1 i : ℝ)) (qr.2 : ℝ) ⊆ V}
  let B : ι → Set (Fin d → ℝ) :=
    fun qr ↦ Metric.closedBall (fun i ↦ (qr.val.1 i : ℝ)) (qr.val.2 : ℝ)
  have hV_eq : V = ⋃ qr : ι, B qr := by
    ext u
    constructor
    · intro hu
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV u hu
      obtain ⟨rq, hrq_pos, hrq_lt⟩ := exists_rat_btwn (show (0 : ℝ) < r / 3 by linarith)
      have hcoord : ∀ i : Fin d, ∃ qi : ℚ, |u i - (qi : ℝ)| < (rq : ℝ) := fun i ↦ by
        obtain ⟨qi, h1, h2⟩ := exists_rat_btwn (show u i - (rq : ℝ) < u i by linarith)
        exact ⟨qi, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose qc hqc using hcoord
      have hBsub : Metric.closedBall (fun i ↦ (qc i : ℝ)) (rq : ℝ) ⊆ V := fun x hx ↦ by
        refine hball ?_
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro i
        have h1 : |x i - (qc i : ℝ)| ≤ (rq : ℝ) := by
          simpa [Real.dist_eq] using (dist_le_pi_dist x (fun j ↦ (qc j : ℝ)) i).trans
            (Metric.mem_closedBall.mp hx)
        rw [Real.dist_eq]
        calc |x i - u i| = |(x i - (qc i : ℝ)) - (u i - (qc i : ℝ))| := by ring_nf
          _ ≤ |x i - (qc i : ℝ)| + |u i - (qc i : ℝ)| := abs_sub _ _
          _ < (rq : ℝ) + (rq : ℝ) := by linarith [hqc i]
          _ < r := by linarith
      refine Set.mem_iUnion.mpr ⟨⟨(qc, rq), by exact_mod_cast hrq_pos, hBsub⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_pi_le_iff hrq_pos.le]
      intro i
      simpa [Real.dist_eq] using (hqc i).le
    · rintro hmem
      obtain ⟨qr, hqr⟩ := Set.mem_iUnion.mp hmem
      exact qr.property.2 hqr
  have hImg_eq : g '' Z = ⋃ qr : ι, g '' (Z ∩ B qr) := by
    rw [← Set.image_iUnion, ← Set.inter_iUnion, ← hV_eq,
      Set.inter_eq_left.mpr (fun _ (hu : _ ∈ Z) ↦ hu.1)]
  rw [hImg_eq]
  refine MeasurableSet.iUnion fun qr ↦ ?_
  have hcl : IsClosed (Z ∩ B qr) := by
    have hEq : Z ∩ B qr = Fcl ∩ B qr := by
      ext x
      exact ⟨fun ⟨hxZ, hxB⟩ ↦ ⟨(Set.ext_iff.mp hFcl_eq ⟨x, qr.property.2 hxB⟩).mpr hxZ, hxB⟩,
        fun ⟨hxF, hxB⟩ ↦ ⟨(Set.ext_iff.mp hFcl_eq ⟨x, qr.property.2 hxB⟩).mp hxF, hxB⟩⟩
    rw [hEq]
    exact hFcl.inter Metric.isClosed_closedBall
  have hcomp : IsCompact (Z ∩ B qr) :=
    (isCompact_closedBall _ _).of_isClosed_subset hcl Set.inter_subset_right
  exact (hcomp.image_of_continuousOn (hg_cont.mono (fun _ hu ↦ hu.1.1))).isClosed.measurableSet

private lemma hasBoundedComponents_rolle_level {D : OMinimalStructure} {d n k : ℕ}
    {V : Set (Fin d → ℝ)} {Ψ : (Fin d → ℝ) → Fin n → ℝ}
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → Fin n → ℝ}
    {L : Fin k → Set (Fin n → ℝ)}
    {S : Set (Fin d → ℝ)} (hS : D.IsDefinable S) (hSV : S ⊆ V)
    (hΨ_def : D.IsDefinableMap V Ψ)
    (hU_def : ∀ j, D.IsDefinable (U j)) (hU_open : ∀ j, IsOpen (U j))
    (ha_def : ∀ j, D.IsDefinableMap (U j) (a j)) (ha_cd : ∀ j, ContDiffOn ℝ 1 (a j) (U j))
    (ha_nz : ∀ j, ∀ y ∈ U j, a j y ≠ 0) (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j)) :
    ∃ N : ℕ, HasBoundedComponents N {u ∈ S | ∀ j : Fin k, Ψ u ∈ L j} := by
  let e : Fin n → Fin (d + n) := Fin.natAdd d
  have he_inj : Function.Injective e := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; simp [e] at this; omega)
  have hleaf := fun j : Fin k ↦ exists_rolleLeaf_preimage_comp_inj he_inj
    (hU_def j) (hU_open j) (ha_def j) (ha_cd j) (ha_nz j) (hL j)
  choose U' a' hU'_def hU'_open ha'_def ha'_cd ha'_nz hL' using hleaf
  let G : Set (Fin (0 + (d + n)) → ℝ) :=
    {z | OMinimalStructure.splitLeft (p := d) (n := n)
        (OMinimalStructure.splitRight (p := 0) (n := d + n) z) ∈ S ∧
      OMinimalStructure.splitRight (p := d) (n := n)
        (OMinimalStructure.splitRight (p := 0) (n := d + n) z) =
        Ψ (OMinimalStructure.splitLeft (p := d) (n := n)
          (OMinimalStructure.splitRight (p := 0) (n := d + n) z))}
  have hG_def : D.IsDefinable G := by
    let pL : Fin d → Fin (0 + (d + n)) := fun i ↦ Fin.natAdd 0 (Fin.castAdd n i)
    have hdom_def : D.IsDefinable {z : Fin (0 + (d + n)) → ℝ | z ∘ pL ∈ S} :=
      hS.preimage_coord pL
    have hmap_pL : D.IsDefinableMap {z : Fin (0 + (d + n)) → ℝ | z ∘ pL ∈ S} (fun z ↦ z ∘ pL) :=
      ⟨hdom_def, fun i ↦ OMinimalStructure.IsDefinableFun.proj hdom_def (pL i)⟩
    have hEq_def : D.IsDefinable (⋂ i : Fin n,
        {z : Fin (0 + (d + n)) → ℝ | z ∘ pL ∈ S ∧
          z (Fin.natAdd 0 (Fin.natAdd d i)) = Ψ (z ∘ pL) i}) := by
      refine OMinimalStructure.IsDefinable.iInter_fin fun i ↦ ?_
      exact OMinimalStructure.IsDefinable.eq_fun
        (OMinimalStructure.IsDefinableFun.proj hdom_def (Fin.natAdd 0 (Fin.natAdd d i)))
        ((hΨ_def.2 i).comp_map hmap_pL fun _ hz ↦ hSV hz)
    exact (hdom_def.inter hEq_def).of_eq (Set.ext fun z ↦ by
      simp only [G, mem_inter_iff, mem_iInter, mem_ofPred_eq, funext_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ (h2 i).2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ ⟨h1, h2 i⟩⟩⟩)
  obtain ⟨N, hN⟩ :=
    khovanskii_rolle_uniform_fibers hG_def hU'_def hU'_open ha'_def ha'_cd ha'_nz hL'
  refine ⟨N, ?_⟩
  have hImg : OMinimalStructure.splitLeft (p := d) (n := n) ''
      {y : Fin (d + n) → ℝ | Fin.append Fin.elim0 y ∈ G ∧ ∀ j : Fin k, y ∘ e ∈ L j} =
      {u ∈ S | ∀ j : Fin k, Ψ u ∈ L j} := by
    ext u
    constructor
    · rintro ⟨y, ⟨hyG, hyL⟩, rfl⟩
      have hsr : OMinimalStructure.splitRight (p := 0) (n := d + n) (Fin.append Fin.elim0 y) = y :=
        OMinimalStructure.splitRight_append Fin.elim0 y
      change OMinimalStructure.splitLeft (p := d) (n := n)
          (OMinimalStructure.splitRight (p := 0) (n := d + n) (Fin.append Fin.elim0 y)) ∈ S ∧
        OMinimalStructure.splitRight (p := d) (n := n)
          (OMinimalStructure.splitRight (p := 0) (n := d + n) (Fin.append Fin.elim0 y)) =
          Ψ (OMinimalStructure.splitLeft (p := d) (n := n)
            (OMinimalStructure.splitRight (p := 0) (n := d + n) (Fin.append Fin.elim0 y))) at hyG
      rw [hsr] at hyG
      refine ⟨hyG.1, fun j ↦ ?_⟩
      have hye : y ∘ e = OMinimalStructure.splitRight (p := d) (n := n) y := rfl
      rw [← hyG.2, ← hye]
      exact hyL j
    · rintro ⟨huS, huL⟩
      refine ⟨Fin.append u (Ψ u), ⟨?_, fun j ↦ ?_⟩, OMinimalStructure.splitLeft_append u (Ψ u)⟩
      · have hsr : OMinimalStructure.splitRight (p := 0) (n := d + n)
            (Fin.append Fin.elim0 (Fin.append u (Ψ u))) = Fin.append u (Ψ u) :=
          OMinimalStructure.splitRight_append Fin.elim0 _
        change OMinimalStructure.splitLeft (p := d) (n := n) _ ∈ S ∧ _
        rw [hsr, OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append]
        exact ⟨huS, rfl⟩
      · have hye : Fin.append u (Ψ u) ∘ e = Ψ u := funext fun i ↦ Fin.append_right u (Ψ u) i
        rw [hye]
        exact huL j
  rw [← hImg]
  exact (hN Fin.elim0).image (continuous_pi fun i ↦ continuous_apply (Fin.castAdd n i)).continuousOn

private lemma chain_rule_pullbackForm {d' d n : ℕ}
    {ι : (Fin d' → ℝ) → Fin d → ℝ} {Ψ : (Fin d → ℝ) → Fin n → ℝ}
    {a : (Fin n → ℝ) → Fin n → ℝ} {v : Fin d' → ℝ}
    (hι : DifferentiableAt ℝ ι v) (hΨ : DifferentiableAt ℝ Ψ (ι v)) :
    ∀ t : Fin d', pullbackForm (Ψ ∘ ι) a v t =
      ∑ s : Fin d, pullbackForm Ψ a (ι v) s * fderiv ℝ ι v (Pi.single t 1) s := by
  intro t
  have hcomp := hΨ.hasFDerivAt.comp v hι.hasFDerivAt
  rw [pullbackForm_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hv_exp : fderiv ℝ ι v (Pi.single t 1) =
      ∑ s : Fin d, (fderiv ℝ ι v (Pi.single t 1) s) • Pi.single s (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs =>
    arg 2; ext l; arg 2; rw [hv_exp, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    pullbackForm_apply, Finset.sum_mul, Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro l _; ring

private lemma chain_rule_grad {d' d : ℕ} {ι : (Fin d' → ℝ) → Fin d → ℝ}
    {g : (Fin d → ℝ) → ℝ} {v : Fin d' → ℝ}
    (hι : DifferentiableAt ℝ ι v) (hg : DifferentiableAt ℝ g (ι v)) :
    ∀ t : Fin d', fderiv ℝ (g ∘ ι) v (Pi.single t 1) =
      ∑ s : Fin d, fderiv ℝ g (ι v) (Pi.single s 1) * fderiv ℝ ι v (Pi.single t 1) s := by
  intro t
  have hcomp := hg.hasFDerivAt.comp v hι.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_apply_eq_formCLM]
  simp [formCLM_apply]

private lemma hasDerivAt_update_single {d : ℕ} (u : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ Function.update u i t) (Pi.single i (1 : ℝ)) (u i) := by
  classical
  refine hasDerivAt_pi.mpr fun j ↦ ?_
  by_cases h : j = i
  · subst h; simpa using hasDerivAt_id' (u j)
  · simp only [Function.update_of_ne h, Pi.single_eq_of_ne h]
    exact hasDerivAt_const (u i) (u j)

/-- Directional partial derivative `u ↦ fderiv ℝ f u (e_i)` of a `D`-definable `C¹` function on
an open `D`-definable set is `D`-definable. -/
theorem isDefinableFun_fderiv_single {D : OMinimalStructure} {d : ℕ}
    {V : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hV_def : D.IsDefinable V) (hV_open : IsOpen V)
    (hf : D.IsDefinableFun V f) (hfc : ContDiffOn ℝ 1 f V) (i : Fin d) :
    D.IsDefinableFun V (fun u ↦ fderiv ℝ f u (Pi.single i 1)) := by
  have hsub : V ⊆ {x : Fin d → ℝ |
      x ∈ V ∧ DifferentiableAt ℝ (fun t : ℝ ↦ f (Function.update x i t)) (x i)} := by
    intro u hu
    have hd : DifferentiableAt ℝ f (Function.update u i (u i)) := by
      rw [Function.update_eq_self]
      exact (hfc.contDiffAt (hV_open.mem_nhds hu)).differentiableAt one_ne_zero
    exact ⟨hu,
      (hd.hasFDerivAt.comp_hasDerivAt (u i) (hasDerivAt_update_single u i)).differentiableAt⟩
  refine ((hf.partialDeriv hV_open i).restrict hV_def hsub).congr fun u hu ↦ ?_
  have hd : DifferentiableAt ℝ f (Function.update u i (u i)) := by
    rw [Function.update_eq_self]
    exact (hfc.contDiffAt (hV_open.mem_nhds hu)).differentiableAt one_ne_zero
  have hhd := hd.hasFDerivAt.comp_hasDerivAt (u i) (hasDerivAt_update_single u i)
  change deriv (fun t : ℝ ↦ f (Function.update u i t)) (u i) = _
  simpa [Function.comp_def, Function.update_eq_self] using hhd.deriv

/-- Pullback 1-form coordinate `u ↦ pullbackForm Ψ a u i` of a `D`-definable `C¹` map `Ψ` and
`D`-definable 1-form `a` on open `D`-definable `V` is `D`-definable. -/
theorem isDefinableFun_pullbackForm_on {D : OMinimalStructure} {d n : ℕ}
    {V : Set (Fin d → ℝ)} {Ψ : (Fin d → ℝ) → Fin n → ℝ}
    {U : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hV_def : D.IsDefinable V) (hV_open : IsOpen V)
    (hΨ_def : D.IsDefinableMap V Ψ) (hΨ_cd : ContDiffOn ℝ 1 Ψ V)
    (ha_def : D.IsDefinableMap U a) (hmaps : ∀ u ∈ V, Ψ u ∈ U) (i : Fin d) :
    D.IsDefinableFun V (fun u ↦ pullbackForm Ψ a u i) := by
  have hterm : ∀ l ∈ (Finset.univ : Finset (Fin n)),
      D.IsDefinableFun V (fun u ↦ a (Ψ u) l * fderiv ℝ (fun x ↦ Ψ x l) u (Pi.single i 1)) :=
    fun l _ ↦ ((ha_def.2 l).comp_map hΨ_def hmaps).mul
      (isDefinableFun_fderiv_single hV_def hV_open (hΨ_def.2 l) (contDiffOn_pi.mp hΨ_cd l) i)
  refine (isDefinableFun_finset_sum hV_def Finset.univ hterm).congr fun u hu ↦ ?_
  rw [pullbackForm_apply]
  apply Finset.sum_congr rfl; intro l _
  have hΨd : DifferentiableAt ℝ Ψ u :=
    (hΨ_cd.contDiffAt (hV_open.mem_nhds hu)).differentiableAt one_ne_zero
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l).hasFDerivAt.comp u
    hΨd.hasFDerivAt
  have hfl : fderiv ℝ (fun x ↦ Ψ x l) u (Pi.single i 1) = fderiv ℝ Ψ u (Pi.single i 1) l := by
    have := congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hproj.fderiv
    simpa [Function.comp_def] using this
  rw [hfl]

/-- **Critical-Image Measure-Zero Theorem (without Sard)**: if `V ⊆ Fin d → ℝ` is open
`D`-definable, `Ψ : V → Fin n → ℝ` and `g : V → Fin q → ℝ` are `D`-definable `C²`, and at every
`u ∈ V` the coordinate gradients of `g` satisfy a nontrivial linear relation modulo the pullback
Rolle 1-forms, then `volume (g '' {u ∈ V | ∀ j, Ψ u ∈ L j}) = 0`. -/
theorem volume_image_crit_eq_zero {D : OMinimalStructure} :
    ∀ (d : ℕ) {n q k : ℕ} {V : Set (Fin d → ℝ)}
      {Ψ : (Fin d → ℝ) → Fin n → ℝ} {g : (Fin d → ℝ) → Fin q → ℝ}
      {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → Fin n → ℝ}
      {L : Fin k → Set (Fin n → ℝ)},
      D.IsDefinable V → IsOpen V →
      D.IsDefinableMap V Ψ → ContDiffOn ℝ 2 Ψ V → (∀ j, MapsTo Ψ V (U j)) →
      D.IsDefinableMap V g → ContDiffOn ℝ 2 g V →
      (∀ j, D.IsDefinable (U j)) → (∀ j, IsOpen (U j)) →
      (∀ j, D.IsDefinableMap (U j) (a j)) → (∀ j, ContDiffOn ℝ 1 (a j) (U j)) →
      (∀ j, ∀ y ∈ U j, a j y ≠ 0) → (∀ j, IsRolleLeaf (U j) (a j) (L j)) →
      (∀ u ∈ V, ∃ c : Fin q → ℝ, c ≠ 0 ∧
        (∑ i : Fin q, c i • (fun t : Fin d ↦ fderiv ℝ (fun x ↦ g x i) u (Pi.single t 1))) ∈
          Submodule.span ℝ (Set.range fun j : Fin k ↦ pullbackForm Ψ (a j) u)) →
      volume (g '' {u ∈ V | ∀ j : Fin k, Ψ u ∈ L j}) = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro n q k V Ψ g U a L hV_def hV_open hΨ_def hΨ_cd hmaps hg_def hg_cd
      hU_def hU_open ha_def ha_cd ha_nz hL hcrit
    by_cases hq0 : q = 0
    · subst hq0
      have hVemp : V = ∅ := by
        by_contra hne
        obtain ⟨u, hu⟩ := Set.ne_empty_iff_nonempty.mp hne
        obtain ⟨c, hc, _⟩ := hcrit u hu
        exact hc (Subsingleton.elim c 0)
      simp [hVemp]
    · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
      -- Pullback 1-forms and coordinate gradients on `V`.
      let b : Fin k → (Fin d → ℝ) → Fin d → ℝ := fun j u ↦ pullbackForm Ψ (a j) u
      let dg : Fin (q' + 1) → (Fin d → ℝ) → Fin d → ℝ :=
        fun i u t ↦ fderiv ℝ (fun x ↦ g x i) u (Pi.single t 1)
      have hb_def : ∀ j t, D.IsDefinableFun V (fun u ↦ b j u t) := fun j t ↦
        isDefinableFun_pullbackForm_on hV_def hV_open hΨ_def (hΨ_cd.of_le (by norm_num))
          (ha_def j) (fun u hu ↦ hmaps j hu) t
      have hdg_def : ∀ i t, D.IsDefinableFun V (fun u ↦ dg i u t) := fun i t ↦
        isDefinableFun_fderiv_single hV_def hV_open (hg_def.2 i)
          (contDiffOn_pi.mp (hg_cd.of_le (by norm_num)) i) t
      -- Partition `V` by maximal independent subset `I ⊆ Fin k` and `J ⊆ Fin (q' + 1)`.
      let S_IJ : Finset (Fin k) × Finset (Fin (q' + 1)) → Set (Fin d → ℝ) := fun ⟨I, J⟩ ↦
        let eI : Fin I.card ≃ {j : Fin k // j ∈ I} := (Fintype.equivFinOfCardEq (by simp)).symm
        let eJ : Fin J.card ≃ {i : Fin (q' + 1) // i ∈ J} :=
          (Fintype.equivFinOfCardEq (by simp)).symm
        {u ∈ V |
          gramDet (fun r : Fin I.card ↦ b (eI r).val u) ≠ 0 ∧
          (∀ j : Fin k, gramDet (Fin.snoc (fun r : Fin I.card ↦ b (eI r).val u) (b j u)) = 0) ∧
          gramDet (Fin.append (fun r : Fin I.card ↦ b (eI r).val u)
            (fun s : Fin J.card ↦ dg (eJ s).val u)) ≠ 0 ∧
          (∀ i : Fin (q' + 1), gramDet (Fin.snoc
            (Fin.append (fun r : Fin I.card ↦ b (eI r).val u) (fun s : Fin J.card ↦ dg
                (eJ s).val u))
            (dg i u)) = 0)}
      have hS_def : ∀ p : Finset (Fin k) × Finset (Fin (q' + 1)), D.IsDefinable (S_IJ p) := by
        rintro ⟨I, J⟩
        let eI : Fin I.card ≃ {j : Fin k // j ∈ I} := (Fintype.equivFinOfCardEq (by simp)).symm
        let eJ : Fin J.card ≃ {i : Fin (q' + 1) // i ∈ J} :=
          (Fintype.equivFinOfCardEq (by simp)).symm
        have h1 : D.IsDefinable {u ∈ V | gramDet (fun r : Fin I.card ↦ b (eI r).val u) ≠ 0} :=
          (hV_def.sdiff (OMinimalStructure.IsDefinable.eq_fun
            (isDefinableFun_gramDet hV_def fun r t ↦ hb_def (eI r).val t)
            (OMinimalStructure.IsDefinableFun.const hV_def 0))).of_eq (Set.ext fun u ↦ by
              simp only [Set.mem_sdiff, mem_ofPred_eq, not_and]; tauto)
        have h2 : D.IsDefinable (⋂ j : Fin k, {u ∈ V |
            gramDet (Fin.snoc (fun r : Fin I.card ↦ b (eI r).val u) (b j u)) = 0}) :=
          OMinimalStructure.IsDefinable.iInter_fin fun j ↦
            OMinimalStructure.IsDefinable.eq_fun
              (isDefinableFun_gramDet hV_def fun r t ↦
                Fin.lastCases ((hb_def j t).congr fun u _ ↦ by simp)
                  (fun r' ↦ (hb_def (eI r').val t).congr fun u _ ↦ by simp) r)
              (OMinimalStructure.IsDefinableFun.const hV_def 0)
        have h3 : D.IsDefinable {u ∈ V |
            gramDet (Fin.append (fun r : Fin I.card ↦ b (eI r).val u)
              (fun s : Fin J.card ↦ dg (eJ s).val u)) ≠ 0} :=
          (hV_def.sdiff (OMinimalStructure.IsDefinable.eq_fun
            (isDefinableFun_gramDet hV_def fun idx t ↦
              Fin.addCases (fun r ↦ (hb_def (eI r).val t).congr fun u _ ↦ by simp)
                (fun s ↦ (hdg_def (eJ s).val t).congr fun u _ ↦ by simp) idx)
            (OMinimalStructure.IsDefinableFun.const hV_def 0))).of_eq (Set.ext fun u ↦ by
              simp only [Set.mem_sdiff, mem_ofPred_eq, not_and]; tauto)
        have h4 : D.IsDefinable (⋂ i : Fin (q' + 1), {u ∈ V | gramDet (Fin.snoc
            (Fin.append (fun r : Fin I.card ↦ b (eI r).val u) (fun s : Fin J.card ↦ dg
                (eJ s).val u))
            (dg i u)) = 0}) :=
          OMinimalStructure.IsDefinable.iInter_fin fun i ↦
            OMinimalStructure.IsDefinable.eq_fun
              (isDefinableFun_gramDet hV_def fun idx t ↦
                Fin.lastCases ((hdg_def i t).congr fun u _ ↦ by simp) (fun idx' ↦
                  Fin.addCases
                    (fun r ↦ (hb_def (eI r).val t).congr fun u _ ↦ by
                      rw [Fin.snoc_castSucc, Fin.append_left])
                    (fun s ↦ (hdg_def (eJ s).val t).congr fun u _ ↦ by
                      rw [Fin.snoc_castSucc, Fin.append_right]) idx') idx)
              (OMinimalStructure.IsDefinableFun.const hV_def 0)
        exact (((h1.inter h2).inter h3).inter h4).of_eq (Set.ext fun u ↦ by
          simp only [S_IJ, mem_inter_iff, mem_iInter, mem_ofPred_eq]
          constructor
          · rintro ⟨⟨⟨⟨huV, h1'⟩, h2'⟩, ⟨_, h3'⟩⟩, h4'⟩
            exact ⟨huV, h1', fun j ↦ (h2' j).2, h3', fun i ↦ (h4' i).2⟩
          · rintro ⟨huV, h1', h2', h3', h4'⟩
            exact ⟨⟨⟨⟨huV, h1'⟩, fun j ↦ ⟨huV, h2' j⟩⟩, ⟨huV, h3'⟩⟩, fun i ↦ ⟨huV, h4' i⟩⟩)
      have hV_cov : V ⊆ ⋃ p : Finset (Fin k) × Finset (Fin (q' + 1)), S_IJ p := by
        classical
        intro u huV
        -- Pick maximal `I ⊆ Fin k` with `{b j u | j ∈ I}` linearly independent.
        let goodI : Finset (Finset (Fin k)) :=
          Finset.univ.filter fun I ↦ LinearIndependent ℝ (fun r : I ↦ b r.val u)
        have hgoodI_ne : goodI.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          linearIndependent_empty_type⟩⟩
        obtain ⟨I, hI_mem, hI_max⟩ := goodI.exists_max_image Finset.card hgoodI_ne
        have hI_li : LinearIndependent ℝ (fun r : I ↦ b r.val u) := (Finset.mem_filter.mp hI_mem).2
        -- Pick maximal `J ⊆ Fin (q' + 1)` with `{b j u | j ∈ I} ∪ {dg i u | i ∈ J}` independent.
        let goodJ : Finset (Finset (Fin (q' + 1))) :=
          Finset.univ.filter fun J ↦
            LinearIndependent ℝ (Sum.elim (fun r : I ↦ b r.val u) (fun s : J ↦ dg s.val u))
        have hgoodJ_ne : goodJ.Nonempty := by
          refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsum : ∑ r : I, c (Sum.inl r) • b r.val u = 0 := by
            simpa [Fintype.sum_sum_type] using hc
          rintro (r | ⟨s, hs⟩)
          · exact Fintype.linearIndependent_iff.mp hI_li _ hsum r
          · exact False.elim (Finset.notMem_empty s hs)
        obtain ⟨J, hJ_mem, hJ_max⟩ := goodJ.exists_max_image Finset.card hgoodJ_ne
        have hJ_li : LinearIndependent ℝ (Sum.elim (fun r : I ↦ b r.val u)
            (fun s : J ↦ dg s.val u)) :=
          (Finset.mem_filter.mp hJ_mem).2
        refine Set.mem_iUnion.mpr ⟨(I, J), huV, ?_, ?_, ?_, ?_⟩
        · let eI : Fin I.card ≃ {j : Fin k // j ∈ I} := (Fintype.equivFinOfCardEq (by simp)).symm
          exact (linearIndependent_iff_gramDet_ne_zero _).mp (hI_li.comp eI eI.injective)
        · intro j
          let eI : Fin I.card ≃ {j : Fin k // j ∈ I} := (Fintype.equivFinOfCardEq (by simp)).symm
          have hliI : LinearIndependent ℝ (fun r : Fin I.card ↦ b (eI r).val u) :=
            hI_li.comp eI eI.injective
          rw [← mem_span_iff_gramDet_snoc_eq_zero hliI]
          by_cases hjI : j ∈ I
          · exact Submodule.subset_span ⟨eI.symm ⟨j, hjI⟩, by simp⟩
          · by_contra hnot
            have hins_li : LinearIndependent ℝ (fun r : ↥(insert j I) ↦ b r.val u) := by
              rw [Fintype.linearIndependent_iff]
              intro c hc
              have hsum : c ⟨j, Finset.mem_insert_self j I⟩ • b j u +
                  ∑ r : I, c ⟨r.val, Finset.mem_insert_of_mem r.property⟩ • b r.val u = 0 := by
                have hcard := Finset.sum_insert (s := I) (a := j) hjI
                  (f := fun x ↦ if hx : x ∈ insert j I then c ⟨x, hx⟩ • b x u else 0)
                have hlhs : ∑ r : ↥(insert j I), c r • b r.val u =
                    ∑ x ∈ insert j I, if hx : x ∈ insert j I then c ⟨x, hx⟩ • b x u else 0 := by
                  rw [← Finset.sum_attach (insert j I)]
                  exact Finset.sum_congr rfl fun r _ ↦ by simp [r.property]
                have hrhs : ∑ r : I, c ⟨r.val, Finset.mem_insert_of_mem r.property⟩ • b r.val u =
                    ∑ x ∈ I, if hx : x ∈ insert j I then c ⟨x, hx⟩ • b x u else 0 := by
                  rw [← Finset.sum_attach I]
                  exact Finset.sum_congr rfl fun r _ ↦ by simp [Finset.mem_insert_of_mem r.property]
                rw [hlhs, hcard, ← hrhs] at hc
                simpa [Finset.mem_insert_self] using hc
              have hcj0 : c ⟨j, Finset.mem_insert_self j I⟩ = 0 := by
                by_contra hne
                apply hnot
                have h1 : c ⟨j, Finset.mem_insert_self j I⟩ • b j u =
                    -(∑ r : I, c ⟨r.val, Finset.mem_insert_of_mem r.property⟩ • b r.val u) :=
                  eq_neg_of_add_eq_zero_left hsum
                have h2 := congrArg ((c ⟨j, Finset.mem_insert_self j I⟩)⁻¹ • ·) h1
                rw [inv_smul_smul₀ hne] at h2
                rw [h2]
                refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ ↦
                  Submodule.smul_mem _ _ ?_))
                exact Submodule.subset_span ⟨eI.symm r, by simp⟩
              rw [hcj0, zero_smul, zero_add] at hsum
              have hrest := Fintype.linearIndependent_iff.mp hI_li _ hsum
              intro ⟨x, hx⟩
              rcases Finset.mem_insert.mp hx with rfl | hxI
              · exact hcj0
              · exact hrest ⟨x, hxI⟩
            have hle := hI_max (insert j I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_li⟩)
            rw [Finset.card_insert_of_notMem hjI] at hle
            omega
        · let eI : Fin I.card ≃ {j : Fin k // j ∈ I} := (Fintype.equivFinOfCardEq (by simp)).symm
          let eJ : Fin J.card ≃ {i : Fin (q' + 1) // i ∈ J} :=
            (Fintype.equivFinOfCardEq (by simp)).symm
          let eSum : Fin (I.card + J.card) ≃ {j : Fin k // j ∈ I} ⊕ {i : Fin (q' + 1) // i ∈ J} :=
            finSumFinEquiv.symm.trans (Equiv.sumCongr eI eJ)
          have hcomp : Fin.append (fun r : Fin I.card ↦ b (eI r).val u)
              (fun s : Fin J.card ↦ dg (eJ s).val u) =
              Sum.elim (fun r : I ↦ b r.val u) (fun s : J ↦ dg s.val u) ∘ eSum := by
            funext idx
            refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) idx <;> simp [eSum]
          rw [hcomp]
          exact (linearIndependent_iff_gramDet_ne_zero _).mp (hJ_li.comp eSum eSum.injective)
        · intro i
          let eI : Fin I.card ≃ {j : Fin k // j ∈ I} := (Fintype.equivFinOfCardEq (by simp)).symm
          let eJ : Fin J.card ≃ {i : Fin (q' + 1) // i ∈ J} :=
            (Fintype.equivFinOfCardEq (by simp)).symm
          let eSum : Fin (I.card + J.card) ≃ {j : Fin k // j ∈ I} ⊕ {i : Fin (q' + 1) // i ∈ J} :=
            finSumFinEquiv.symm.trans (Equiv.sumCongr eI eJ)
          have hcomp : Fin.append (fun r : Fin I.card ↦ b (eI r).val u)
              (fun s : Fin J.card ↦ dg (eJ s).val u) =
              Sum.elim (fun r : I ↦ b r.val u) (fun s : J ↦ dg s.val u) ∘ eSum := by
            funext idx
            refine Fin.addCases (fun r ↦ ?_) (fun s ↦ ?_) idx <;> simp [eSum]
          have hliIJ : LinearIndependent ℝ (Fin.append (fun r : Fin I.card ↦ b (eI r).val u)
              (fun s : Fin J.card ↦ dg (eJ s).val u)) := by
            rw [hcomp]; exact hJ_li.comp eSum eSum.injective
          rw [← mem_span_iff_gramDet_snoc_eq_zero hliIJ]
          by_cases hiJ : i ∈ J
          · exact Submodule.subset_span ⟨Fin.natAdd I.card (eJ.symm ⟨i, hiJ⟩), by simp⟩
          · by_contra hnot
            have hins_li : LinearIndependent ℝ
                (Sum.elim (fun r : I ↦ b r.val u) (fun s : ↥(insert i J) ↦ dg s.val u)) := by
              rw [Fintype.linearIndependent_iff]
              intro c hc
              rw [Fintype.sum_sum_type] at hc
              have hsplit : ∑ s : ↥(insert i J), c (Sum.inr s) • dg s.val u =
                  c (Sum.inr ⟨i, Finset.mem_insert_self i J⟩) • dg i u +
                  ∑ s : J, c
                    (Sum.inr ⟨s.val, Finset.mem_insert_of_mem s.property⟩) • dg s.val u := by
                have hcard := Finset.sum_insert (s := J) (a := i) hiJ
                  (f := fun x ↦ if hx : x ∈ insert i J then c (Sum.inr ⟨x, hx⟩) • dg x u else 0)
                have hlhs : ∑ s : ↥(insert i J), c (Sum.inr s) • dg s.val u =
                    ∑ x ∈ insert i J, if hx : x ∈ insert i J then
                      c (Sum.inr ⟨x, hx⟩) • dg x u else 0 := by
                  rw [← Finset.sum_attach (insert i J)]
                  exact Finset.sum_congr rfl fun s _ ↦ by simp [s.property]
                have hrhs : ∑ s : J, c
                    (Sum.inr ⟨s.val, Finset.mem_insert_of_mem s.property⟩) • dg s.val u =
                    ∑ x ∈ J, if hx : x ∈ insert i J then c (Sum.inr ⟨x, hx⟩) • dg x u else 0 := by
                  rw [← Finset.sum_attach J]
                  exact Finset.sum_congr rfl fun s _ ↦ by simp [Finset.mem_insert_of_mem s.property]
                rw [hlhs, hcard, ← hrhs]
                simp
              simp only [Sum.elim_inl, Sum.elim_inr] at hc
              rw [hsplit] at hc
              have hci0 : c (Sum.inr ⟨i, Finset.mem_insert_self i J⟩) = 0 := by
                by_contra hne
                apply hnot
                have h1 : c (Sum.inr ⟨i, Finset.mem_insert_self i J⟩) • dg i u =
                    -(∑ r : I, c (Sum.inl r) • b r.val u +
                      ∑ s : J, c (Sum.inr ⟨s.val, Finset.mem_insert_of_mem s.property⟩) • dg s.val
                          u) := by
                  have : c (Sum.inr ⟨i, Finset.mem_insert_self i J⟩) • dg i u +
                      (∑ r : I, c (Sum.inl r) • b r.val u +
                        ∑ s : J,
                          c (Sum.inr ⟨s.val, Finset.mem_insert_of_mem s.property⟩) • dg s.val u) =
                              0 := by
                    rw [← hc]; abel
                  exact eq_neg_of_add_eq_zero_left this
                have h2 := congrArg ((c (Sum.inr ⟨i, Finset.mem_insert_self i J⟩))⁻¹ • ·) h1
                rw [inv_smul_smul₀ hne] at h2
                rw [h2]
                refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_))
                · refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
                  exact Submodule.subset_span ⟨Fin.castAdd J.card (eI.symm r), by simp⟩
                · refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
                  exact Submodule.subset_span ⟨Fin.natAdd I.card (eJ.symm s), by simp⟩
              rw [hci0, zero_smul, zero_add] at hc
              have hsum' : ∑ z : I ⊕ J,
                  (Sum.elim (fun r ↦ c (Sum.inl r))
                    (fun s ↦ c (Sum.inr ⟨s.val, Finset.mem_insert_of_mem s.property⟩)) z) •
                  Sum.elim (fun r : I ↦ b r.val u) (fun s : J ↦ dg s.val u) z = 0 := by
                simpa [Fintype.sum_sum_type] using hc
              have hrest := Fintype.linearIndependent_iff.mp hJ_li _ hsum'
              rintro (r | ⟨x, hx⟩)
              · exact hrest (Sum.inl r)
              · rcases Finset.mem_insert.mp hx with rfl | hxJ
                · exact hci0
                · exact hrest (Sum.inr ⟨x, hxJ⟩)
            have hle := hJ_max (insert i J) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_li⟩)
            rw [Finset.card_insert_of_notMem hiJ] at hle
            omega
      -- Suffices to show `volume (g '' {u ∈ S_IJ p | ∀ j, Ψ u ∈ L j}) = 0` for each `p = (I, J)`.
      have hcov_img : g '' {u ∈ V | ∀ j : Fin k, Ψ u ∈ L j} ⊆
          ⋃ p : Finset (Fin k) × Finset (Fin (q' + 1)),
            g '' {u ∈ S_IJ p | ∀ j : Fin k, Ψ u ∈ L j} := by
        rintro _ ⟨u, ⟨huV, huL⟩, rfl⟩
        obtain ⟨p, hup⟩ := Set.mem_iUnion.mp (hV_cov huV)
        exact Set.mem_iUnion.mpr ⟨p, u, ⟨hup, huL⟩, rfl⟩
      refine measure_mono_null hcov_img (measure_iUnion_null fun ⟨I, J⟩ ↦ ?_)
      -- Decompose `S_IJ (I, J)` into finitely many `D`-definable `C²` cells.
      obtain ⟨𝒟, ⟨h𝒟_sm, _, h𝒟_univ⟩, h𝒟_compat⟩ :=
        D.exists_cellPartition_smooth (k := 2) (n := d) (by norm_num) {S_IJ (I, J)}
          (fun A hA ↦ (Finset.mem_singleton.mp hA) ▸ hS_def (I, J))
      have hcov_cell : g '' {u ∈ S_IJ (I, J) | ∀ j : Fin k, Ψ u ∈ L j} ⊆
          ⋃ C ∈ (𝒟 : Set (Set (Fin d → ℝ))),
            g '' {u ∈ S_IJ (I, J) ∩ C | ∀ j : Fin k, Ψ u ∈ L j} := by
        rintro _ ⟨u, ⟨huS, huL⟩, rfl⟩
        have huU : u ∈ ⋃ C ∈ 𝒟, C := by rw [h𝒟_univ]; trivial
        obtain ⟨C, hC𝒟, huC⟩ := Set.mem_iUnion₂.mp huU
        exact Set.mem_iUnion₂.mpr ⟨C, hC𝒟, u, ⟨⟨huS, huC⟩, huL⟩, rfl⟩
      refine measure_mono_null hcov_cell
        ((measure_biUnion_null_iff 𝒟.countable_toSet).mpr fun C hC𝒟 ↦ ?_)
      obtain ⟨τ, hC_sm⟩ := h𝒟_sm C hC𝒟
      have hC_compat : C ⊆ S_IJ (I, J) ∨ Disjoint C (S_IJ (I, J)) :=
        h𝒟_compat C hC𝒟 (S_IJ (I, J)) (Finset.mem_singleton_self _)
      by_cases hC_emp : C ⊆ S_IJ (I, J)
      · have hSC_eq : S_IJ (I, J) ∩ C = C := Set.inter_eq_right.mpr hC_emp
        rw [hSC_eq]
        let d' := τ.dim
        have hd'_le : d' ≤ d := τ.dim_le
        rcases lt_or_eq_of_le hd'_le with hd'_lt | hd'_eq
        · -- Subcase 1: `d' < d` — pull back along the `C²` cell parametrization and apply IH!
          obtain ⟨hV'_open, ι₀, hι₀_def, hι₀_cd, hι₀_in, hι₀_inv⟩ := hC_sm.exists_param
          let V' : Set (Fin d' → ℝ) := τ.openProj '' C
          have hV'_def : D.IsDefinable V' := hι₀_def.1
          have hι₀_V : ∀ v ∈ V', ι₀ v ∈ V := fun v hv ↦ (hC_emp (hι₀_in v hv).1).1
          have hΨ'_def : D.IsDefinableMap V' (Ψ ∘ ι₀) :=
            ⟨hV'_def, fun i ↦ (hΨ_def.2 i).comp_map hι₀_def hι₀_V⟩
          have hg'_def : D.IsDefinableMap V' (g ∘ ι₀) :=
            ⟨hV'_def, fun i ↦ (hg_def.2 i).comp_map hι₀_def hι₀_V⟩
          have hΨ'_cd : ContDiffOn ℝ 2 (Ψ ∘ ι₀) V' := hΨ_cd.comp hι₀_cd hι₀_V
          have hg'_cd : ContDiffOn ℝ 2 (g ∘ ι₀) V' := hg_cd.comp hι₀_cd hι₀_V
          have hcrit' : ∀ v ∈ V', ∃ c : Fin (q' + 1) → ℝ, c ≠ 0 ∧
              (∑ i : Fin (q' + 1), c i • (fun t : Fin d' ↦
                fderiv ℝ (fun x ↦ (g ∘ ι₀) x i) v (Pi.single t 1))) ∈
              Submodule.span ℝ (Set.range fun j : Fin k ↦ pullbackForm (Ψ ∘ ι₀) (a j) v) := by
            intro v hv
            obtain ⟨c, hc, hmem⟩ := hcrit (ι₀ v) (hι₀_V v hv)
            refine ⟨c, hc, ?_⟩
            rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
            obtain ⟨α, hα⟩ := hmem
            refine ⟨α, funext fun t ↦ ?_⟩
            have hι_d : DifferentiableAt ℝ ι₀ v :=
              (hι₀_cd.contDiffAt (hV'_open.mem_nhds hv)).differentiableAt (by norm_num)
            have hΨ_d : DifferentiableAt ℝ Ψ (ι₀ v) :=
              (hΨ_cd.contDiffAt (hV_open.mem_nhds (hι₀_V v hv))).differentiableAt (by norm_num)
            have hg_d : ∀ i, DifferentiableAt ℝ (fun x ↦ g x i) (ι₀ v) := fun i ↦
              ((contDiffOn_pi.mp hg_cd i).contDiffAt
                (hV_open.mem_nhds (hι₀_V v hv))).differentiableAt (by norm_num)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            have hlhs : ∑ j : Fin k, α j * pullbackForm (Ψ ∘ ι₀) (a j) v t =
                ∑ s : Fin d, (∑ j : Fin k, α j * pullbackForm Ψ (a j) (ι₀ v) s) *
                  fderiv ℝ ι₀ v (Pi.single t 1) s := by
              simp_rw [chain_rule_pullbackForm hι_d hΨ_d, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro s _
              apply Finset.sum_congr rfl; intro j _; ring
            have hrhs : ∑ i : Fin (q' + 1),
                c i * fderiv ℝ (fun x ↦ (g ∘ ι₀) x i) v (Pi.single t 1) =
                ∑ s : Fin d, (∑ i : Fin (q' + 1), c i * fderiv ℝ (fun x ↦ g x i) (ι₀ v)
                  (Pi.single s 1)) * fderiv ℝ ι₀ v (Pi.single t 1) s := by
              have hcg : ∀ i : Fin (q' + 1),
                  fderiv ℝ (fun x ↦ (g ∘ ι₀) x i) v (Pi.single t 1) =
                  ∑ s : Fin d, fderiv ℝ (fun x ↦ g x i) (ι₀ v) (Pi.single s 1) *
                    fderiv ℝ ι₀ v (Pi.single t 1) s :=
                fun i ↦ chain_rule_grad hι_d (hg_d i) t
              simp_rw [hcg, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro s _
              apply Finset.sum_congr rfl; intro i _; ring
            rw [hlhs, hrhs]
            apply Finset.sum_congr rfl; intro s _
            have hs := congrFun hα s
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
            rw [hs]
          have hsub_img : g '' {u ∈ C | ∀ j : Fin k, Ψ u ∈ L j} ⊆
              (g ∘ ι₀) '' {v ∈ V' | ∀ j : Fin k, (Ψ ∘ ι₀) v ∈ L j} := by
            rintro _ ⟨u, ⟨huC, huL⟩, rfl⟩
            exact ⟨τ.openProj u, ⟨⟨u, huC, rfl⟩, by simpa [hι₀_inv u huC] using huL⟩,
              by simp [hι₀_inv u huC]⟩
          exact measure_mono_null hsub_img
            (ih d' hd'_lt hV'_def hV'_open hΨ'_def hΨ'_cd (fun j v hv ↦ hmaps j (hι₀_V v hv))
              hg'_def hg'_cd hU_def hU_open ha_def ha_cd ha_nz hL hcrit')
        · -- Subcase 2: `d' = d` — `C` is OPEN! Apply Fubini + local constancy + Khovanskii!
          have hC_open : IsOpen C := hC_sm.isOpen_of_dim_eq hd'_eq
          by_cases hC_ne : C.Nonempty
          · obtain ⟨u₀, hu₀C⟩ := hC_ne
            have hu₀S : u₀ ∈ S_IJ (I, J) := hC_emp hu₀C
            -- `J ≠ univ`, so pick `l ∉ J`.
            have hex_l : ∃ l : Fin (q' + 1), l ∉ J := by
              by_contra hno
              push Not at hno
              obtain ⟨c, hc, hmem⟩ := hcrit u₀ hu₀S.1
              let eI : Fin I.card ≃ {j : Fin k // j ∈ I} :=
                (Fintype.equivFinOfCardEq (by simp)).symm
              let eJ : Fin J.card ≃ {i : Fin (q' + 1) // i ∈ J} :=
                (Fintype.equivFinOfCardEq (by simp)).symm
              have hliI : LinearIndependent ℝ (fun r : Fin I.card ↦ b (eI r).val u₀) :=
                (linearIndependent_iff_gramDet_ne_zero _).mpr hu₀S.2.1
              have hliIJ : LinearIndependent ℝ (Fin.append (fun r : Fin I.card ↦ b (eI r).val u₀)
                  (fun s : Fin J.card ↦ dg (eJ s).val u₀)) :=
                (linearIndependent_iff_gramDet_ne_zero _).mpr hu₀S.2.2.2.1
              have hspan_I : Submodule.span ℝ (Set.range fun j : Fin k ↦ b j u₀) ≤
                  Submodule.span ℝ (Set.range fun r : Fin I.card ↦ b (eI r).val u₀) := by
                refine Submodule.span_le.mpr ?_
                rintro _ ⟨j, rfl⟩
                exact (mem_span_iff_gramDet_snoc_eq_zero hliI _).mpr (hu₀S.2.2.1 j)
              have hmemI := hspan_I hmem
              rw [Submodule.mem_span_range_iff_exists_fun] at hmemI
              obtain ⟨α, hα⟩ := hmemI
              let coeff : Fin (I.card + J.card) → ℝ :=
                Fin.append α (fun s ↦ -c (eJ s).val)
              have hsum0 : ∑ z : Fin (I.card + J.card), coeff z •
                  Fin.append (fun r : Fin I.card ↦ b (eI r).val u₀)
                    (fun s : Fin J.card ↦ dg (eJ s).val u₀) z = 0 := by
                rw [Fin.sum_univ_add]
                have h1 : ∑ r : Fin I.card, coeff (Fin.castAdd J.card r) • b (eI r).val u₀ =
                    ∑ i : Fin (q' + 1), c i • dg i u₀ := by
                  simpa [coeff] using hα
                have h2 : ∑ s : Fin J.card, coeff (Fin.natAdd I.card s) • dg (eJ s).val u₀ =
                    -(∑ i : Fin (q' + 1), c i • dg i u₀) := by
                  simp only [coeff, Fin.append_right, neg_smul, Finset.sum_neg_distrib]
                  congr 1
                  refine Fintype.sum_equiv (eJ.trans (Equiv.subtypeUnivEquiv hno)) _ _ fun s ↦ rfl
                simp only [Fin.append_left, Fin.append_right]
                rw [h1, h2, add_neg_cancel]
              have h0 := Fintype.linearIndependent_iff.mp hliIJ coeff hsum0
              apply hc
              funext i
              have hi0 := h0 (Fin.natAdd I.card (eJ.symm ⟨i, hno i⟩))
              simp only [coeff, Fin.append_right, Equiv.apply_symm_apply, neg_eq_zero] at hi0
              exact hi0
            obtain ⟨l, hlJ⟩ := hex_l
            have hC_subV : C ⊆ V := fun u hu ↦ (hC_emp hu).1
            have hmeas : MeasurableSet (g '' {u ∈ C | ∀ j : Fin k, Ψ u ∈ L j}) :=
              isSigmaCompact_image_rolle hC_open (hΨ_cd.continuousOn.mono hC_subV)
                (fun j u hu ↦ hmaps j (hC_subV hu)) hL (hg_cd.continuousOn.mono hC_subV)
            refine measure_null_of_insertNth_null l hmeas fun y_rest ↦ ?_
            -- Fix `y_rest`; let `F` be the level slice `∀ i ∈ J, g u i = ...` on `C`.
            let eI : Fin I.card ≃ {j : Fin k // j ∈ I} :=
              (Fintype.equivFinOfCardEq (by simp)).symm
            let eJ : Fin J.card ≃ {i : Fin (q' + 1) // i ∈ J} :=
              (Fintype.equivFinOfCardEq (by simp)).symm
            let hmap : (Fin d → ℝ) → Fin J.card → ℝ := fun u s ↦ g u (eJ s).val
            let cvec : Fin J.card → ℝ := fun s ↦
              Fin.insertNth (α := fun _ ↦ ℝ) l (0 : ℝ) y_rest (eJ s).val
            let SF : Set (Fin d → ℝ) := {u ∈ C | hmap u = cvec}
            have hSF_def : D.IsDefinable SF := by
              have hC_def := hC_sm.isDefinable
              have hEq : SF = C ∩ ⋂ s : Fin J.card,
                  {u ∈ C | g u (eJ s).val = cvec s} := by
                ext u
                simp only [SF, hmap, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
                  funext_iff]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun s ↦ ⟨h1, h2 s⟩⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨h1, fun s ↦ (h2 s).2⟩⟩
              rw [hEq]
              refine hC_def.inter (OMinimalStructure.IsDefinable.iInter_fin fun s ↦ ?_)
              exact OMinimalStructure.IsDefinable.eq_fun
                ((hg_def.2 (eJ s).val).restrict hC_def hC_subV)
                (OMinimalStructure.IsDefinableFun.const hC_def (cvec s))
            obtain ⟨NF, hNF⟩ := hasBoundedComponents_rolle_level hSF_def
              (fun _ hu ↦ hC_subV hu.1) hΨ_def hU_def hU_open ha_def ha_cd ha_nz hL
            -- On each connected component of `F`, `g · l` is constant by local constancy.
            let Fset : Set (Fin d → ℝ) := {u ∈ SF | ∀ j : Fin k, Ψ u ∈ L j}
            have hgl_const : ∀ p₀ ∈ Fset, ∀ x ∈ connectedComponentIn Fset p₀, g x l = g p₀ l := by
              intro p₀ hp₀
              let Γ := connectedComponentIn Fset p₀
              have hΓ_sub : Γ ⊆ Fset := connectedComponentIn_subset Fset p₀
              have hclopen : IsClopen (((↑) : Γ → Fin d → ℝ) ⁻¹' {x | g x l = g p₀ l}) := by
                constructor
                · have hcont : Continuous (fun x : Γ ↦ g x.val l) :=
                    ((continuousOn_pi.mp (hg_cd.continuousOn.mono hC_subV) l).mono
                      fun x hx ↦ (hΓ_sub hx).1.1).domRestrict
                  exact isClosed_eq hcont continuous_const
                · rw [isOpen_iff_mem_nhds]
                  intro ⟨p, hpΓ⟩ hpeq
                  have hpF : p ∈ Fset := hΓ_sub hpΓ
                  obtain ⟨W, hW_open, hWC, hpW, hW_const⟩ := locally_const_on_rolle_level
                    (U := fun r : Fin I.card ↦ U (eI r).val)
                    (a := fun r : Fin I.card ↦ a (eI r).val)
                    (L := fun r : Fin I.card ↦ L (eI r).val)
                    (h := hmap) (c := cvec) (f := fun x ↦ g x l)
                    hC_open ((hΨ_cd.of_le (by norm_num)).mono hC_subV) (fun r ↦ hL (eI r).val)
                    (contDiffOn_pi.mpr fun s ↦
                      (contDiffOn_pi.mp (hg_cd.of_le (by norm_num)) (eJ s).val).mono hC_subV)
                    ((contDiffOn_pi.mp (hg_cd.of_le (by norm_num)) l).mono hC_subV)
                    (fun u hu ↦ (linearIndependent_iff_gramDet_ne_zero _).mpr
                      (hC_emp hu).2.2.2.1)
                    (fun u hu ↦ (mem_span_iff_gramDet_snoc_eq_zero
                      ((linearIndependent_iff_gramDet_ne_zero _).mpr (hC_emp hu).2.2.2.1) _).mpr
                      ((hC_emp hu).2.2.2.2 l))
                    hpF.1.1 (fun r ↦ hpF.2 (eI r).val) hpF.1.2
                  refine mem_nhds_iff.mpr ⟨((↑) : Γ → Fin d → ℝ) ⁻¹' W, fun ⟨x, hxΓ⟩ hxW ↦ ?_,
                    hW_open.preimage continuous_subtypeVal, hpW⟩
                  have hxF : x ∈ Fset := hΓ_sub hxΓ
                  exact (hW_const x hxW (fun r ↦ hxF.2 (eI r).val) hxF.1.2).trans hpeq
              have hne : (((↑) : Γ → Fin d → ℝ) ⁻¹' {x | g x l = g p₀ l}).Nonempty :=
                ⟨⟨p₀, mem_connectedComponentIn hp₀⟩, rfl⟩
              have huniv := eq_univ_of_isClopen_of_isPreconnected
                isPreconnected_connectedComponentIn hclopen.1 hclopen.2 hne
              intro x hx
              have hmem : (⟨x, hx⟩ : Γ) ∈ ((↑) : Γ → Fin d → ℝ) ⁻¹' {y | g y l = g p₀ l} := by
                rw [huniv]; trivial
              exact hmem
            -- Hence `(g · l) '' Fset` is finite!
            obtain ⟨T, _, _, hThit⟩ := hNF
            have hfin_img : ((fun u ↦ g u l) '' Fset).Finite := by
              refine (T.image fun u ↦ g u l).finite_toSet.subset ?_
              rintro _ ⟨u, huF, rfl⟩
              obtain ⟨y, hyT, hycc⟩ := hThit u huF
              have heq := hgl_const u huF y hycc
              exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hyT, heq⟩)
            have hsub_fib : {t : ℝ | Fin.insertNth l t y_rest ∈
                g '' {u ∈ C | ∀ j : Fin k, Ψ u ∈ L j}} ⊆ (fun u ↦ g u l) '' Fset := by
              rintro t ⟨u, ⟨huC, huL⟩, hgu⟩
              have hgu_h : hmap u = cvec := by
                funext s
                have hne : (eJ s).val ≠ l := fun heq ↦ hlJ (heq ▸ (eJ s).property)
                have hs1 : g u (eJ s).val =
                    Fin.insertNth (α := fun _ ↦ ℝ) l t y_rest (eJ s).val :=
                  congrFun hgu (eJ s).val
                have hs2 : Fin.insertNth (α := fun _ ↦ ℝ) l t y_rest (eJ s).val =
                    Fin.insertNth (α := fun _ ↦ ℝ) l (0 : ℝ) y_rest (eJ s).val := by
                  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
                  rw [← hj]
                  simp [Fin.insertNth_apply_succAbove]
                exact hs1.trans hs2
              refine ⟨u, ⟨⟨huC, hgu_h⟩, huL⟩, ?_⟩
              have hl1 := congrFun hgu l
              simpa [Fin.insertNth_apply_same] using hl1
            exact measure_mono_null hsub_fib (hfin_img.countable.measure_zero volume)
          · rw [Set.not_nonempty_iff_eq_empty] at hC_ne
            simp [hC_ne]
      · -- Cell is disjoint from `S_IJ (I, J)`.
        have hdisj : Disjoint C (S_IJ (I, J)) := hC_compat.resolve_left hC_emp
        have hemp : {u ∈ S_IJ (I, J) ∩ C | ∀ j : Fin k, Ψ u ∈ L j} = ∅ := by
          ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2⟩, _⟩; exact Set.disjoint_left.mp hdisj h2 h1
        rw [hemp]; simp

end Real
