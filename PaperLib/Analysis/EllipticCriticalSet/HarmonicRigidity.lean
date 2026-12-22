module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Harmonic ODE Rigidity at a Critical Point

This module establishes the rigidity lemma for harmonic functions needed in the compactness step
of the $L^2$-best-approximation theorem: no non-constant harmonic function $h$ on
$B_5(0) \subseteq \mathbb{R}^d$ ($d \ge 2$) possessing a critical point $x_0 \in \overline{B_1(0)}$
can satisfy $\langle v_j, \nabla h(z) \rangle + a_j h(z) = b_j$ on the annulus
$B_4(0) \setminus \overline{B_2(0)}$ along $d - 1$ orthonormal directions $v_1, \dots, v_{d-1}$.

## Main declarations

- `harmonic_const_of_critPt_of_indep_linear_ode`: uniqueness/constancy of harmonic functions on
  $B_5(0)$ with a critical point in $\overline{B_1(0)}$ satisfying $d - 1$ orthonormal affine
  first-order PDEs on $B_4(0) \setminus \overline{B_2(0)}$.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology InnerProductSpace TauCeti
open scoped ContDiff Gradient Laplacian RealInnerProductSpace

section HarmonicRigidity

private lemma inner_gradient_eq_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x v : E} :
    ⟪v, ∇ f x⟫_ℝ = fderiv ℝ f x v := by
  rw [real_inner_comm, inner_gradient_left]

private lemma fderiv_eq_zero_iff_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E} :
    fderiv ℝ f x = 0 ↔ ∇ f x = 0 := by
  constructor
  · intro h
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, h]
    simp
  · intro h
    ext v
    rw [← inner_gradient_left, h, inner_zero_left]
    rfl

private lemma clm_eq_zero_of_apply_single {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hL : ∀ i : Fin d, L (EuclideanSpace.single i 1) = 0) : L = 0 := by
  ext v
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hv, map_sum]
  change ∑ i : Fin d, L (v i • EuclideanSpace.single i 1) = 0
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hL i, smul_zero]

/-- Complete an orthonormal `(d - 1)`-frame in `ℝᵈ` ($d \ge 2$) to a full orthonormal basis of
`ℝᵈ` whose first `d - 1` vectors are `v`. -/
private lemma exists_orthonormalBasis_extending {d : ℕ} (hd : 2 ≤ d)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v) :
    ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ j : Fin (d - 1), b ⟨j.val, by omega⟩ = v j := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range v)
  have hfin_S : Module.finrank ℝ S = d - 1 := by
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]
  have hfin_perp : Module.finrank ℝ Sᗮ = 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin, hfin_S] at hadd
    omega
  have hperp_nt : Nontrivial Sᗮ :=
    Module.nontrivial_of_finrank_pos (by rw [hfin_perp]; exact zero_lt_one)
  obtain ⟨⟨w, hwS⟩, hw0⟩ := exists_ne (0 : Sᗮ)
  have hw_ne : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  let eLast : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
  have heLast_norm : ‖eLast‖ = 1 := norm_smul_inv_norm hw_ne
  have heLast_orth : ∀ j : Fin (d - 1), ⟪v j, eLast⟫_ℝ = 0 := fun j ↦ by
    have hmem : v j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    have hw_orth : ⟪v j, w⟫_ℝ = 0 := (Submodule.mem_orthogonal S w).mp hwS (v j) hmem
    simp [eLast, inner_smul_right, hw_orth]
  let f : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    if h : i.val < d - 1 then v ⟨i.val, h⟩ else eLast
  have hf_orth : Orthonormal ℝ f := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · dsimp only [f]; split_ifs with h
      · exact hv.1 _
      · exact heLast_norm
    · dsimp only [f]; split_ifs with hi hj
      · exact hv.2 fun h ↦ hij (Fin.ext (congrArg (fun x : Fin (d - 1) ↦ x.val) h))
      · exact heLast_orth _
      · rw [real_inner_comm]; exact heLast_orth _
      · exfalso; exact hij (Fin.ext (by omega))
  let b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hf_orth (by
      have hcard : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
        rw [Fintype.card_fin, finrank_euclideanSpace_fin]
      have htop : Submodule.span ℝ (Set.range f) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card hf_orth.linearIndependent).trans hcard)
      rw [htop, Submodule.top_orthogonal_eq_bot])
  refine ⟨b, fun j ↦ ?_⟩
  dsimp only [b]
  rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
  simp [f, j.isLt]

private lemma exists_rotation_aligning_ode {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HarmonicOnNhd h (ball 0 5))
    (a b : Fin (d - 1) → ℝ)
    (hode : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, ∀ j : Fin (d - 1),
      ⟪EuclideanSpace.single ⟨j.val, by omega⟩ 1, ∇ h z⟫_ℝ + a j * h z = b j) :
    ∃ (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (κ : ℝ) (b' : Fin (d - 1) → ℝ), 0 ≤ κ ∧
      ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5,
        (⟪EuclideanSpace.single ⟨0, by omega⟩ 1, ∇ (h ∘ U) z⟫_ℝ +
          κ * (h ∘ U) z = b' ⟨0, by omega⟩) ∧
        (∀ j : Fin (d - 1), 0 < j.val →
          ⟪EuclideanSpace.single ⟨j.val, by omega⟩ 1, ∇ (h ∘ U) z⟫_ℝ = b' j) := by
  let aVec : EuclideanSpace ℝ (Fin (d - 1)) := (EuclideanSpace.equiv (Fin (d - 1)) ℝ).symm a
  by_cases ha0 : aVec = 0
  · refine ⟨LinearIsometryEquiv.refl ℝ _, 0, b, le_rfl, fun z hz ↦ ?_⟩
    have ha_zero : ∀ j, a j = 0 := fun j ↦ by
      have := congrFun (congrArg WithLp.ofLp ha0) j
      simpa [aVec] using this
    refine ⟨?_, fun j _ ↦ ?_⟩
    · simpa [ha_zero] using hode z hz ⟨0, by omega⟩
    · simpa [ha_zero] using hode z hz j
  · let κ : ℝ := ‖aVec‖
    have hκ_pos : 0 < κ := norm_pos_iff.mpr ha0
    let u₀ : EuclideanSpace ℝ (Fin (d - 1)) := κ⁻¹ • aVec
    have hu₀_norm : ‖u₀‖ = 1 := norm_smul_inv_norm ha0
    let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin (d - 1))) := Submodule.span ℝ {u₀}
    let bPerp := stdOrthonormalBasis ℝ S₀ᗮ
    have hfin_perp : Module.finrank ℝ S₀ᗮ = d - 2 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal S₀
      have hS0 : Module.finrank ℝ S₀ = 1 :=
        finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hu₀_norm]; exact one_ne_zero))
      rw [finrank_euclideanSpace_fin, hS0] at hadd
      omega
    let g' : Fin (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) := fun j ↦
      if hj : j.val = 0 then u₀
      else (bPerp ⟨j.val - 1, by omega⟩ : EuclideanSpace ℝ (Fin (d - 1)))
    have hg'_orth : Orthonormal ℝ g' := by
      refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
      · dsimp only [g']; split_ifs with h
        · exact hu₀_norm
        · exact bPerp.orthonormal.1 _
      · dsimp only [g']; split_ifs with hi hj
        · exfalso; exact hij (Fin.ext (by omega))
        · have hmem := (bPerp ⟨j.val - 1, by omega⟩).property
          exact (Submodule.mem_orthogonal S₀ _).mp hmem u₀ (Submodule.subset_span rfl)
        · have hmem := (bPerp ⟨i.val - 1, by omega⟩).property
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal S₀ _).mp hmem u₀ (Submodule.subset_span rfl)
        · exact bPerp.orthonormal.2 fun h ↦ hij (Fin.ext (by
            have := congrArg Fin.val h; dsimp at this; omega))
    let liftFun : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ if hi : i.val < d - 1 then x ⟨i.val, hi⟩ else 0)
    have hlift_norm : ∀ x, ‖liftFun x‖ = ‖x‖ := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      let eFin : Fin ((d - 1) + 1) ≃ Fin d := finCongr (by omega)
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
      have hlast : (liftFun x) (eFin (Fin.last (d - 1))) = 0 := by
        simp [liftFun, eFin]
      rw [hlast, zero_pow two_ne_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [liftFun, eFin]
    let lift : EuclideanSpace ℝ (Fin (d - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toLinearMap :=
          { toFun := liftFun
            map_add' := fun x y ↦ by
              ext i; simp only [liftFun, PiLp.add_apply]; split_ifs <;> simp
            map_smul' := fun r x ↦ by
              ext i; simp only [liftFun, PiLp.smul_apply]; split_ifs <;> simp }
        norm_map' := hlift_norm }
    let fFull : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
      if hi : i.val < d - 1 then lift (g' ⟨i.val, hi⟩)
      else EuclideanSpace.single ⟨d - 1, by omega⟩ 1
    have hfFull_orth : Orthonormal ℝ fFull := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · dsimp only [fFull]; split_ifs with h
        · rw [lift.norm_map]; exact hg'_orth.1 _
        · simp
      · dsimp only [fFull]; split_ifs with hi hj
        · rw [lift.inner_map_map]
          exact hg'_orth.2 fun h ↦ hij (Fin.ext (congrArg (fun x : Fin (d - 1) ↦ x.val) h))
        · rw [EuclideanSpace.inner_single_right]; simp [lift, liftFun]
        · rw [EuclideanSpace.inner_single_left]; simp [lift, liftFun]
        · exfalso; exact hij (Fin.ext (by omega))
    let bFull : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
      OrthonormalBasis.mkOfOrthogonalEqBot hfFull_orth (by
        have hcard : Fintype.card (Fin d) = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
          rw [Fintype.card_fin, finrank_euclideanSpace_fin]
        rw [Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card hfFull_orth.linearIndependent).trans hcard),
          Submodule.top_orthogonal_eq_bot])
    let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := bFull.repr.symm
    let b' : Fin (d - 1) → ℝ := fun j ↦ ∑ m : Fin (d - 1), g' j m * b m
    refine ⟨U, κ, b', hκ_pos.le, fun z hz ↦ ?_⟩
    have hUz : U z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5 := by
      simpa [mem_ball_zero_iff] using hz
    have hgrad_U : ∀ j : Fin (d - 1),
        ⟪EuclideanSpace.single ⟨j.val, by omega⟩ 1, ∇ (h ∘ U) z⟫_ℝ =
          ∑ m : Fin (d - 1), g' j m *
            ⟪EuclideanSpace.single ⟨m.val, by omega⟩ 1, ∇ h (U z)⟫_ℝ := by
      intro j
      have hdh : DifferentiableAt ℝ h (U z) :=
        ((hh (U z) hUz).1.of_le (by norm_num)).differentiableAt one_ne_zero
      have hcomp : HasFDerivAt (h ∘ U) ((fderiv ℝ h (U z)).comp U.toContinuousLinearMap) z :=
        hdh.hasFDerivAt.comp z U.toContinuousLinearMap.hasFDerivAt
      rw [inner_gradient_eq_fderiv, hcomp.fderiv, ContinuousLinearMap.comp_apply]
      have hUe : U (EuclideanSpace.single ⟨j.val, by omega⟩ 1) = lift (g' j) := by
        have h1 : U (EuclideanSpace.single ⟨j.val, by omega⟩ 1) = bFull ⟨j.val, by omega⟩ := by
          dsimp only [U]
          rw [← bFull.repr_self ⟨j.val, by omega⟩, LinearIsometryEquiv.symm_apply_apply]
        rw [h1]
        dsimp only [bFull]
        rw [OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
        simp [fFull, j.isLt]
      change fderiv ℝ h (U z) (U (EuclideanSpace.single ⟨j.val, by omega⟩ 1)) = _
      rw [hUe]
      have hsum_lift : lift (g' j) =
          ∑ m : Fin (d - 1), g' j m • EuclideanSpace.single ⟨m.val, by omega⟩ (1 : ℝ) := by
        ext i
        simp only [lift, liftFun, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          PiLp.toLp_apply]
        have hsum_i : (∑ m : Fin (d - 1),
            g' j m • EuclideanSpace.single ⟨m.val, by omega⟩ (1 : ℝ)).ofLp i =
            ∑ m : Fin (d - 1), g' j m *
              Pi.single (M := fun _ : Fin d ↦ ℝ) (⟨m.val, by omega⟩ : Fin d) (1 : ℝ) i := by
          simp
        rw [hsum_i]
        by_cases hi : i.val < d - 1
        · simp only [hi, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨i.val, hi⟩]
          · simp
          · intro m _ hm
            have hne : (⟨m.val, by omega⟩ : Fin d) ≠ i := fun h ↦
              hm (Fin.ext (show m.val = i.val from congrArg Fin.val h))
            simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hi, ↓reduceDIte]
          refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
          have hne : (⟨m.val, by omega⟩ : Fin d) ≠ i := fun h ↦ hi (by rw [← h]; exact m.isLt)
          simp [hne.symm]
      rw [hsum_lift, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_eq_mul, inner_gradient_eq_fderiv]
    have hcomb : ∀ j : Fin (d - 1),
        ⟪EuclideanSpace.single ⟨j.val, by omega⟩ 1, ∇ (h ∘ U) z⟫_ℝ +
          ⟪g' j, aVec⟫_ℝ * (h ∘ U) z = b' j := by
      intro j
      rw [hgrad_U j, PiLp.inner_apply]
      dsimp only [b', Function.comp_apply]
      have hdot :
          ∑ m : Fin (d - 1), ⟪g' j m, aVec m⟫_ℝ = ∑ m : Fin (d - 1), aVec m * g' j m :=
        Finset.sum_congr rfl fun m _ ↦ by simp [RCLike.inner_apply]
      rw [hdot, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_ode := hode (U z) hUz m
      have havec : aVec m = a m := rfl
      rw [havec]
      calc g' j m * ⟪EuclideanSpace.single ⟨m.val, by omega⟩ 1, ∇ h (U z)⟫_ℝ +
            a m * g' j m * h (U z)
          = g' j m * (⟪EuclideanSpace.single ⟨m.val, by omega⟩ 1, ∇ h (U z)⟫_ℝ +
              a m * h (U z)) := by ring
        _ = g' j m * b m := by rw [hm_ode]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have h0 := hcomb ⟨0, by omega⟩
      have hg0 : g' ⟨0, by omega⟩ = u₀ := by simp [g']
      have hinner0 : ⟪g' ⟨0, by omega⟩, aVec⟫_ℝ = κ := by
        rw [hg0]; dsimp only [u₀]
        rw [inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
        dsimp only [κ]
        field_simp [hκ_pos.ne']
      rwa [hinner0] at h0
    · have hj' := hcomb j
      have hinnerj : ⟪g' j, aVec⟫_ℝ = 0 := by
        have hmem : g' j ∈ S₀ᗮ := by
          dsimp only [g']
          rw [dite_eq_right_of_eq_false (eq_false (by omega))]
          exact (bPerp ⟨j.val - 1, by omega⟩).property
        have haS : aVec ∈ S₀ := by
          have : aVec = κ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ hκ_pos.ne']
          rw [this]
          exact Submodule.smul_mem S₀ κ (Submodule.subset_span rfl)
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S₀ _).mp hmem aVec haS
      rwa [hinnerj, zero_mul, add_zero] at hj'

private lemma harmonic_const_of_critPt_of_std_ode {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HarmonicOnNhd h (ball 0 5))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5)
    (hcrit : ∇ h x₀ = 0) (a b : Fin (d - 1) → ℝ)
    (hode : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, ∀ j : Fin (d - 1),
      ⟪EuclideanSpace.single ⟨j.val, by omega⟩ 1, ∇ h z⟫_ℝ + a j * h z = b j) :
    ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, h z = h 0 := by
  obtain ⟨U, κ, b', hκ0, hodeU⟩ := exists_rotation_aligning_ode hd hh a b hode
  let g : EuclideanSpace ℝ (Fin d) → ℝ := h ∘ U
  have hg_harm : HarmonicOnNhd g (ball 0 5) := by
    have := (harmonicOnNhd_comp_linearIsometryEquiv_right_iff U).mpr hh
    rwa [LinearIsometryEquiv.preimage_ball, map_zero] at this
  let y₀ : EuclideanSpace ℝ (Fin d) := U.symm x₀
  have hy₀ : y₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5 := by
    simpa [y₀, mem_ball_zero_iff] using hx₀
  have hgrad_y₀ : ∇ g y₀ = 0 := by
    have hy : U y₀ = x₀ := U.apply_symm_apply x₀
    have hdh : DifferentiableAt ℝ h (U y₀) := by
      rw [hy]; exact ((hh x₀ hx₀).1.of_le (by norm_num)).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt g ((fderiv ℝ h (U y₀)).comp U.toContinuousLinearMap) y₀ :=
      hdh.hasFDerivAt.comp y₀ U.toContinuousLinearMap.hasFDerivAt
    rw [hy] at hcomp
    rw [← fderiv_eq_zero_iff_gradient, hcomp.fderiv, fderiv_eq_zero_iff_gradient.mpr hcrit,
      ContinuousLinearMap.zero_comp]
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  have hlap_eq : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5,
      ∑ i : Fin d, fderiv ℝ (fun w ↦ ⟪e i, ∇ g w⟫_ℝ) z (e i) = 0 := by
    intro z hz
    have hΔ : Δ g z = 0 := by simpa using (hg_harm z hz).2.self_of_nhds
    have hdiff : DifferentiableAt ℝ (fderiv ℝ g) z :=
      ((hg_harm z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hlap :=
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdiff
    rw [hΔ] at hlap
    rw [hlap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (fun w ↦ ⟪e i, ∇ g w⟫_ℝ) = fun w ↦ fderiv ℝ g w (e i) :=
      funext fun w ↦ inner_gradient_eq_fderiv
    rw [heq]
    simp [e, EuclideanSpace.basisFun_apply]
  have hg_const : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, g z = g 0 := by
    rcases hκ0.eq_or_lt with rfl | hκ_pos
    · have hbj0 : ∀ j : Fin (d - 1), b' j = 0 := fun j ↦ by
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · have h0 := (hodeU y₀ hy₀).1
          have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj_eq, ← h0, hgrad_y₀]; simp
        · have hj' := (hodeU y₀ hy₀).2 j hjpos
          rw [← hj', hgrad_y₀, inner_zero_right]
      have hdj0 : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, ∀ j : Fin (d - 1),
          ⟪e ⟨j.val, by omega⟩, ∇ g z⟫_ℝ = 0 := fun z hz j ↦ by
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · have h0 := (hodeU z hz).1
          have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj_eq]; simpa [e, g, hbj0 ⟨0, by omega⟩] using h0
        · have hj' := (hodeU z hz).2 j hjpos
          simpa [e, g, hbj0 j] using hj'
      let pLast : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun w ↦ ⟪e ⟨d - 1, by omega⟩, ∇ g w⟫_ℝ
      have hpLast_fderiv :
          ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, fderiv ℝ pLast z = 0 := by
        intro z hz
        refine clm_eq_zero_of_apply_single fun i ↦ ?_
        change fderiv ℝ pLast z (e i) = 0
        by_cases hi : i.val < d - 1
        · have hsymm := (hg_harm z hz).1.isSymmSndFDerivAt (by norm_num)
          have h1 : DifferentiableAt ℝ (fderiv ℝ g) z :=
            ((hg_harm z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
          have hlhs : fderiv ℝ pLast z (e i) =
              fderiv ℝ (fderiv ℝ g) z (e i) (e ⟨d - 1, by omega⟩) := by
            have heq : pLast = fun w ↦ fderiv ℝ g w (e ⟨d - 1, by omega⟩) :=
              funext fun w ↦ inner_gradient_eq_fderiv
            rw [heq]
            have hclm :=
              (ContinuousLinearMap.apply ℝ ℝ (e ⟨d - 1, by omega⟩)).hasFDerivAt.comp
                z h1.hasFDerivAt
            exact DFunLike.congr_fun hclm.fderiv (e i)
          have hrhs : fderiv ℝ (fderiv ℝ g) z (e ⟨d - 1, by omega⟩) (e i) = 0 := by
            have hev : (fun w ↦ fderiv ℝ g w (e i)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
              filter_upwards [isOpen_ball.mem_nhds hz] with w hw
              rw [← inner_gradient_eq_fderiv]; exact hdj0 w hw ⟨i.val, hi⟩
            have hclm := (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp z h1.hasFDerivAt
            have hzero : fderiv ℝ (fun w ↦ fderiv ℝ g w (e i)) z = 0 := by
              rw [hev.fderiv_eq]; exact fderiv_const_apply 0
            simpa using DFunLike.congr_fun (hclm.fderiv.symm.trans hzero) (e ⟨d - 1, by omega⟩)
          rw [hlhs, hsymm, hrhs]
        · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
          rw [hi_eq]
          have hsum := hlap_eq z hz
          have hother : ∀ m : Fin d, m ≠ ⟨d - 1, by omega⟩ →
              fderiv ℝ (fun w ↦ ⟪e m, ∇ g w⟫_ℝ) z (e m) = 0 := by
            intro m hm
            have hm_lt : m.val < d - 1 := by
              have hne : m.val ≠ d - 1 := fun h ↦ hm (Fin.ext h)
              have hlt := m.isLt
              omega
            have hev : (fun w ↦ ⟪e m, ∇ g w⟫_ℝ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
              filter_upwards [isOpen_ball.mem_nhds hz] with w hw
              exact hdj0 w hw ⟨m.val, hm_lt⟩
            rw [hev.fderiv_eq, fderiv_const_apply]; simp
          rw [Finset.sum_eq_single ⟨d - 1, by omega⟩ (fun m _ hm ↦ hother m hm)
            (fun h ↦ absurd (Finset.mem_univ _) h)] at hsum
          exact hsum
      have hpLast_const : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, pLast z = 0 := by
        intro z hz
        have hEq :=
          (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 5).is_const_of_fderivWithin_eq_zero
          (f := pLast) (fun w hw ↦ by
            have h1 : DifferentiableAt ℝ (fderiv ℝ g) w :=
              ((hg_harm w hw).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
            have heq : pLast = fun w ↦ fderiv ℝ g w (e ⟨d - 1, by omega⟩) :=
              funext fun w ↦ inner_gradient_eq_fderiv
            rw [heq]
            exact (((ContinuousLinearMap.apply ℝ ℝ _).differentiableAt).comp w h1)
              |>.differentiableWithinAt)
          (fun w hw ↦ by rw [fderivWithin_of_isOpen isOpen_ball hw]; exact hpLast_fderiv w hw)
          hz hy₀
        rw [hEq]; dsimp only [pLast]; rw [hgrad_y₀, inner_zero_right]
      have hg_fderiv0 : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, fderiv ℝ g z = 0 := by
        intro z hz
        refine clm_eq_zero_of_apply_single fun i ↦ ?_
        rw [← inner_gradient_eq_fderiv]
        by_cases hi : i.val < d - 1
        · exact hdj0 z hz ⟨i.val, hi⟩
        · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
          rw [hi_eq]; exact hpLast_const z hz
      intro z hz
      exact (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 5).is_const_of_fderivWithin_eq_zero
        (f := g)
        (fun w hw ↦ ((hg_harm w hw).1.of_le (by norm_num)).differentiableAt one_ne_zero
          |>.differentiableWithinAt)
        (fun w hw ↦ by rw [fderivWithin_of_isOpen isOpen_ball hw]; exact hg_fderiv0 w hw)
        hz (mem_ball_self (by norm_num))
    · have hbj0 : ∀ j : Fin (d - 1), 0 < j.val → b' j = 0 := by
        intro j hj
        have h1 : DifferentiableAt ℝ (fderiv ℝ g) y₀ :=
          ((hg_harm y₀ hy₀).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have hsymm := (hg_harm y₀ hy₀).1.isSymmSndFDerivAt (by norm_num)
        have hev0 : (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ + κ * g w) =ᶠ[𝓝 y₀]
            fun _ ↦ b' ⟨0, by omega⟩ := by
          filter_upwards [isOpen_ball.mem_nhds hy₀] with w hw; exact (hodeU w hw).1
        have hevj : (fun w ↦ ⟪e ⟨j.val, by omega⟩, ∇ g w⟫_ℝ) =ᶠ[𝓝 y₀]
            fun _ ↦ b' j := by
          filter_upwards [isOpen_ball.mem_nhds hy₀] with w hw; exact (hodeU w hw).2 j hj
        have hdg_y₀ : DifferentiableAt ℝ g y₀ :=
          ((hg_harm y₀ hy₀).1.of_le (by norm_num)).differentiableAt one_ne_zero
        have hfd0 : HasFDerivAt (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ)
            ((ContinuousLinearMap.apply ℝ ℝ (e ⟨0, by omega⟩)).comp
              (fderiv ℝ (fderiv ℝ g) y₀)) y₀ := by
          have heq : (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ) =
              ⇑(ContinuousLinearMap.apply ℝ ℝ (e ⟨0, by omega⟩)) ∘ fderiv ℝ g :=
            funext fun w ↦ inner_gradient_eq_fderiv
          rw [heq]
          exact (ContinuousLinearMap.apply ℝ ℝ (e ⟨0, by omega⟩)).hasFDerivAt.comp
            y₀ h1.hasFDerivAt
        have hfd_sum := hfd0.add (hdg_y₀.hasFDerivAt.const_mul κ)
        have hfd_zero :
            fderiv ℝ (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ + κ * g w) y₀ = 0 := by
          rw [hev0.fderiv_eq]; exact fderiv_const_apply _
        have hval := DFunLike.congr_fun (hfd_sum.fderiv.symm.trans hfd_zero) (e ⟨j.val, by omega⟩)
        have hmix :
            fderiv ℝ (fderiv ℝ g) y₀ (e ⟨j.val, by omega⟩) (e ⟨0, by omega⟩) = 0 := by
          rw [hsymm]
          have hfdj_zero :
              fderiv ℝ (fun w ↦ ⟪e ⟨j.val, by omega⟩, ∇ g w⟫_ℝ) y₀ = 0 := by
            rw [hevj.fderiv_eq]; exact fderiv_const_apply _
          have hfdj : HasFDerivAt (fun w ↦ ⟪e ⟨j.val, by omega⟩, ∇ g w⟫_ℝ)
              ((ContinuousLinearMap.apply ℝ ℝ (e ⟨j.val, by omega⟩)).comp
                (fderiv ℝ (fderiv ℝ g) y₀)) y₀ := by
            have heq : (fun w ↦ ⟪e ⟨j.val, by omega⟩, ∇ g w⟫_ℝ) =
                ⇑(ContinuousLinearMap.apply ℝ ℝ (e ⟨j.val, by omega⟩)) ∘ fderiv ℝ g :=
              funext fun w ↦ inner_gradient_eq_fderiv
            rw [heq]
            exact (ContinuousLinearMap.apply ℝ ℝ (e ⟨j.val, by omega⟩)).hasFDerivAt.comp
              y₀ h1.hasFDerivAt
          simpa using DFunLike.congr_fun (hfdj.fderiv.symm.trans hfdj_zero) (e ⟨0, by omega⟩)
        have hgej : fderiv ℝ g y₀ (e ⟨j.val, by omega⟩) = b' j := by
          rw [← inner_gradient_eq_fderiv]; exact (hodeU y₀ hy₀).2 j hj
        simp [hmix, hgej] at hval
        exact hval.resolve_left hκ_pos.ne'
      let gt : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ g w - b' ⟨0, by omega⟩ / κ
      let pLast : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun w ↦ ⟪e ⟨d - 1, by omega⟩, ∇ g w⟫_ℝ
      have hgt_d0 : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5,
          fderiv ℝ gt z (e ⟨0, by omega⟩) = -(κ * gt z) := fun z hz ↦ by
        have h0 := (hodeU z hz).1
        have hfd : fderiv ℝ gt z = fderiv ℝ g z := by dsimp only [gt]; exact fderiv_sub_const _
        rw [hfd, ← inner_gradient_eq_fderiv]
        dsimp only [gt]
        field_simp [hκ_pos.ne'] at h0 ⊢
        linarith
      have hgt_dj : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5,
          ∀ j : Fin (d - 1), 0 < j.val →
          fderiv ℝ gt z (e ⟨j.val, by omega⟩) = 0 := fun z hz j hj ↦ by
        have hfd : fderiv ℝ gt z = fderiv ℝ g z := by dsimp only [gt]; exact fderiv_sub_const _
        rw [hfd, ← inner_gradient_eq_fderiv, (hodeU z hz).2 j hj, hbj0 j hj]
      have hgt_dlast : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5,
          fderiv ℝ gt z (e ⟨d - 1, by omega⟩) = pLast z := fun z _ ↦ by
        have hfd : fderiv ℝ gt z = fderiv ℝ g z := by dsimp only [gt]; exact fderiv_sub_const _
        rw [hfd, ← inner_gradient_eq_fderiv]
      have hpLast_d0 : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5,
          fderiv ℝ pLast z (e ⟨0, by omega⟩) = -(κ * pLast z) := by
        intro z hz
        have h1 : DifferentiableAt ℝ (fderiv ℝ g) z :=
          ((hg_harm z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have hsymm := (hg_harm z hz).1.isSymmSndFDerivAt (by norm_num)
        have hlhs : fderiv ℝ pLast z (e ⟨0, by omega⟩) =
            fderiv ℝ (fderiv ℝ g) z (e ⟨0, by omega⟩) (e ⟨d - 1, by omega⟩) := by
          have heq : pLast = fun w ↦ fderiv ℝ g w (e ⟨d - 1, by omega⟩) :=
            funext fun w ↦ inner_gradient_eq_fderiv
          rw [heq]
          exact DFunLike.congr_fun
            (((ContinuousLinearMap.apply ℝ ℝ (e ⟨d - 1, by omega⟩)).hasFDerivAt.comp
              z h1.hasFDerivAt).fderiv) _
        have hdg : DifferentiableAt ℝ g z :=
          ((hg_harm z hz).1.of_le (by norm_num)).differentiableAt one_ne_zero
        have hev0 : (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ + κ * g w) =ᶠ[𝓝 z]
            fun _ ↦ b' ⟨0, by omega⟩ := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact (hodeU w hw).1
        have hfd0 : HasFDerivAt (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ)
            ((ContinuousLinearMap.apply ℝ ℝ (e ⟨0, by omega⟩)).comp
              (fderiv ℝ (fderiv ℝ g) z)) z := by
          have heq : (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ) =
              ⇑(ContinuousLinearMap.apply ℝ ℝ (e ⟨0, by omega⟩)) ∘ fderiv ℝ g :=
            funext fun w ↦ inner_gradient_eq_fderiv
          rw [heq]
          exact (ContinuousLinearMap.apply ℝ ℝ (e ⟨0, by omega⟩)).hasFDerivAt.comp
            z h1.hasFDerivAt
        have hfd_sum : HasFDerivAt (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ + κ * g w)
            ((ContinuousLinearMap.apply ℝ ℝ (e ⟨0, by omega⟩)).comp
              (fderiv ℝ (fderiv ℝ g) z) + κ • fderiv ℝ g z) z :=
          hfd0.add (hdg.hasFDerivAt.const_mul κ)
        have hfd_zero :
            fderiv ℝ (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ + κ * g w) z = 0 := by
          rw [hev0.fderiv_eq]; exact fderiv_const_apply _
        have hval :=
          DFunLike.congr_fun (hfd_sum.fderiv.symm.trans hfd_zero) (e ⟨d - 1, by omega⟩)
        simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          smul_apply, smul_eq_mul, zero_apply] at hval
        rw [hlhs, hsymm]
        have : fderiv ℝ g z (e ⟨d - 1, by omega⟩) = pLast z := inner_gradient_eq_fderiv.symm
        rw [this] at hval; linarith
      have hpLast_dj : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5,
          ∀ j : Fin (d - 1), 0 < j.val →
          fderiv ℝ pLast z (e ⟨j.val, by omega⟩) = 0 := by
        intro z hz j hj
        have h1 : DifferentiableAt ℝ (fderiv ℝ g) z :=
          ((hg_harm z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have hsymm := (hg_harm z hz).1.isSymmSndFDerivAt (by norm_num)
        have hlhs : fderiv ℝ pLast z (e ⟨j.val, by omega⟩) =
            fderiv ℝ (fderiv ℝ g) z (e ⟨j.val, by omega⟩) (e ⟨d - 1, by omega⟩) := by
          have heq : pLast = fun w ↦ fderiv ℝ g w (e ⟨d - 1, by omega⟩) :=
            funext fun w ↦ inner_gradient_eq_fderiv
          rw [heq]
          exact DFunLike.congr_fun
            (((ContinuousLinearMap.apply ℝ ℝ (e ⟨d - 1, by omega⟩)).hasFDerivAt.comp
              z h1.hasFDerivAt).fderiv) _
        have hevj : (fun w ↦ ⟪e ⟨j.val, by omega⟩, ∇ g w⟫_ℝ) =ᶠ[𝓝 z]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hz] with w hw
          rw [(hodeU w hw).2 j hj, hbj0 j hj]
        have hfdj : HasFDerivAt (fun w ↦ ⟪e ⟨j.val, by omega⟩, ∇ g w⟫_ℝ)
            ((ContinuousLinearMap.apply ℝ ℝ (e ⟨j.val, by omega⟩)).comp
              (fderiv ℝ (fderiv ℝ g) z)) z := by
          have heq : (fun w ↦ ⟪e ⟨j.val, by omega⟩, ∇ g w⟫_ℝ) =
              ⇑(ContinuousLinearMap.apply ℝ ℝ (e ⟨j.val, by omega⟩)) ∘ fderiv ℝ g :=
            funext fun w ↦ inner_gradient_eq_fderiv
          rw [heq]
          exact (ContinuousLinearMap.apply ℝ ℝ (e ⟨j.val, by omega⟩)).hasFDerivAt.comp
            z h1.hasFDerivAt
        have hfdj_zero : fderiv ℝ (fun w ↦ ⟪e ⟨j.val, by omega⟩, ∇ g w⟫_ℝ) z = 0 := by
          rw [hevj.fderiv_eq]; exact fderiv_const_apply 0
        have hval := DFunLike.congr_fun (hfdj.fderiv.symm.trans hfdj_zero) (e ⟨d - 1, by omega⟩)
        rw [hlhs, hsymm]
        simpa using hval
      have hpLast_dlast : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5,
          fderiv ℝ pLast z (e ⟨d - 1, by omega⟩) = -(κ ^ 2 * gt z) := by
        intro z hz
        have hsum := hlap_eq z hz
        have h0_2nd :
            fderiv ℝ (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ) z (e ⟨0, by omega⟩) =
            κ ^ 2 * gt z := by
          have hev : (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ) =ᶠ[𝓝 z]
              fun w ↦ -(κ * gt w) := by
            filter_upwards [isOpen_ball.mem_nhds hz] with w hw
            rw [inner_gradient_eq_fderiv, ← hgt_d0 w hw]
            have : fderiv ℝ gt w = fderiv ℝ g w := by dsimp only [gt]; exact fderiv_sub_const _
            rw [this]
          have hdg : DifferentiableAt ℝ gt z :=
            (((hg_harm z hz).1.of_le (by norm_num)).differentiableAt one_ne_zero).sub_const _
          have hfd_neg : HasFDerivAt (fun w ↦ -(κ * gt w)) (-(κ • fderiv ℝ gt z)) z :=
            (hdg.hasFDerivAt.const_mul κ).neg
          rw [hev.fderiv_eq, hfd_neg.fderiv]
          simp [hgt_d0 z hz]
          ring
        have hmid_2nd : ∀ m : Fin d, m ≠ ⟨0, by omega⟩ → m ≠ ⟨d - 1, by omega⟩ →
            fderiv ℝ (fun w ↦ ⟪e m, ∇ g w⟫_ℝ) z (e m) = 0 := by
          intro m hm0 hmL
          have hm_lt : m.val < d - 1 := by
            have hne : m.val ≠ d - 1 := fun h ↦ hmL (Fin.ext h)
            have hlt := m.isLt
            omega
          have hm_pos : 0 < m.val := by
            have : m.val ≠ 0 := fun h ↦ hm0 (Fin.ext h); omega
          have hev : (fun w ↦ ⟪e m, ∇ g w⟫_ℝ) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
            filter_upwards [isOpen_ball.mem_nhds hz] with w hw
            rw [(hodeU w hw).2 ⟨m.val, hm_lt⟩ hm_pos, hbj0 ⟨m.val, hm_lt⟩ hm_pos]
          rw [hev.fderiv_eq, fderiv_const_apply]; simp
        have hne0L : (⟨0, by omega⟩ : Fin d) ≠ ⟨d - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hsum_two : ∑ i : Fin d, fderiv ℝ (fun w ↦ ⟪e i, ∇ g w⟫_ℝ) z (e i) =
            fderiv ℝ (fun w ↦ ⟪e ⟨0, by omega⟩, ∇ g w⟫_ℝ) z (e ⟨0, by omega⟩) +
              fderiv ℝ pLast z (e ⟨d - 1, by omega⟩) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
          congr 1
          rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
          · intro m hm hmL; exact hmid_2nd m (Finset.ne_of_mem_erase hm) hmL
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne0L.symm, Finset.mem_univ _⟩) h
        rw [hsum_two, h0_2nd] at hsum
        linarith
      let i0 : Fin d := ⟨0, by omega⟩
      let Φ : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun w ↦ Real.exp (2 * κ * w i0) * (κ ^ 2 * gt w ^ 2 + pLast w ^ 2)
      have hΦ_diff :
          ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, DifferentiableAt ℝ Φ z := by
        intro z hz
        have hgt_d : DifferentiableAt ℝ gt z :=
          (((hg_harm z hz).1.of_le (by norm_num)).differentiableAt one_ne_zero).sub_const _
        have hp_d : DifferentiableAt ℝ pLast z := by
          have h1 : DifferentiableAt ℝ (fderiv ℝ g) z :=
            ((hg_harm z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
          have heq : pLast = fun w ↦ fderiv ℝ g w (e ⟨d - 1, by omega⟩) :=
            funext fun w ↦ inner_gradient_eq_fderiv
          rw [heq]
          exact ((ContinuousLinearMap.apply ℝ ℝ _).differentiableAt).comp z h1
        have hexp_d : DifferentiableAt ℝ
            (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (2 * κ * w i0)) z :=
          Real.differentiableAt_exp.comp z
            (((EuclideanSpace.proj (𝕜 := ℝ) i0).differentiableAt).const_mul (2 * κ))
        exact hexp_d.mul ((hgt_d.pow 2 |>.const_mul (κ ^ 2)).add (hp_d.pow 2))
      have hΦ_fderiv0 :
          ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, fderiv ℝ Φ z = 0 := by
        intro z hz
        have hgt_d : DifferentiableAt ℝ gt z :=
          (((hg_harm z hz).1.of_le (by norm_num)).differentiableAt one_ne_zero).sub_const _
        have hp_d : DifferentiableAt ℝ pLast z := by
          have h1 : DifferentiableAt ℝ (fderiv ℝ g) z :=
            ((hg_harm z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
          have heq : pLast = fun w ↦ fderiv ℝ g w (e ⟨d - 1, by omega⟩) :=
            funext fun w ↦ inner_gradient_eq_fderiv
          rw [heq]
          exact ((ContinuousLinearMap.apply ℝ ℝ _).differentiableAt).comp z h1
        have hexp_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (2 * κ * w i0))
            ((Real.exp (2 * κ * z i0) * (2 * κ)) • EuclideanSpace.proj (𝕜 := ℝ) i0) z := by
          have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ 2 * κ * w i0)
              ((2 * κ) • EuclideanSpace.proj (𝕜 := ℝ) i0) z :=
            ((EuclideanSpace.proj (𝕜 := ℝ) i0).hasFDerivAt).const_mul (2 * κ)
          have hcomp := (Real.hasDerivAt_exp (2 * κ * z i0)).comp_hasFDerivAt z hlin
          rwa [← mul_smul] at hcomp
        have hE_fd : HasFDerivAt (fun w ↦ κ ^ 2 * gt w ^ 2 + pLast w ^ 2)
            ((2 * κ ^ 2 * gt z) • fderiv ℝ gt z + (2 * pLast z) • fderiv ℝ pLast z) z := by
          have h1 := ((hgt_d.hasFDerivAt.pow 2).const_mul (κ ^ 2))
          have h2 := hp_d.hasFDerivAt.pow 2
          convert h1.add h2 using 1
          ext v; simp; ring
        have hΦ_fd : HasFDerivAt Φ
            (Real.exp (2 * κ * z i0) •
              ((2 * κ ^ 2 * gt z) • fderiv ℝ gt z + (2 * pLast z) • fderiv ℝ pLast z) +
              (κ ^ 2 * gt z ^ 2 + pLast z ^ 2) •
                ((Real.exp (2 * κ * z i0) * (2 * κ)) •
                  EuclideanSpace.proj (𝕜 := ℝ) i0)) z :=
          hexp_fd.mul hE_fd
        refine clm_eq_zero_of_apply_single fun i ↦ ?_
        change fderiv ℝ Φ z (e i) = 0
        rw [hΦ_fd.fderiv]
        have hproj : EuclideanSpace.proj (𝕜 := ℝ) i0 (e i) = if i0 = i then 1 else 0 := by
          simp [e]
        simp only [add_apply, smul_apply, smul_eq_mul, hproj]
        by_cases hi0 : i = i0
        · subst hi0
          simp only [↓reduceIte]
          dsimp only [i0]
          rw [hgt_d0 z hz, hpLast_d0 z hz]
          ring
        · have hne0 : i0 ≠ i := fun h ↦ hi0 h.symm
          simp only [hne0, ↓reduceIte, mul_zero, add_zero]
          by_cases hiL : i = ⟨d - 1, by omega⟩
          · subst hiL
            rw [hgt_dlast z hz, hpLast_dlast z hz]; ring
          · have hi_lt : i.val < d - 1 := by
              have hne : i.val ≠ d - 1 := fun h ↦ hiL (Fin.ext h)
              have hlt := i.isLt
              omega
            have hi_pos : 0 < i.val := by
              have : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega
            rw [hgt_dj z hz ⟨i.val, hi_lt⟩ hi_pos, hpLast_dj z hz ⟨i.val, hi_lt⟩ hi_pos]; ring
      have hgt_y₀ : gt y₀ = 0 := by
        have h0 := hgt_d0 y₀ hy₀
        have hfd0 : fderiv ℝ gt y₀ = 0 := by
          dsimp only [gt]
          rw [fderiv_sub_const, fderiv_eq_zero_iff_gradient.mpr hgrad_y₀]
        rw [hfd0] at h0
        change (0 : ℝ) = -(κ * gt y₀) at h0
        have : κ * gt y₀ = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hκ_pos.ne'
      have hΦ_y₀ : Φ y₀ = 0 := by
        dsimp only [Φ, pLast]
        rw [hgt_y₀, hgrad_y₀, inner_zero_right]; ring
      have hgt_zero : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, gt z = 0 := by
        intro z hz
        have hEq :=
          (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 5).is_const_of_fderivWithin_eq_zero
          (f := Φ) (fun w hw ↦ (hΦ_diff w hw).differentiableWithinAt)
          (fun w hw ↦ by rw [fderivWithin_of_isOpen isOpen_ball hw]; exact hΦ_fderiv0 w hw)
          hz hy₀
        rw [hΦ_y₀] at hEq
        have hexp_pos : 0 < Real.exp (2 * κ * z i0) := Real.exp_pos _
        have hE0 : κ ^ 2 * gt z ^ 2 + pLast z ^ 2 = 0 :=
          (mul_eq_zero.mp hEq).resolve_left hexp_pos.ne'
        have hsq0 : gt z ^ 2 = 0 := by nlinarith [sq_pos_of_pos hκ_pos, sq_nonneg (pLast z)]
        exact sq_eq_zero_iff.mp hsq0
      intro z hz
      have h1 := hgt_zero z hz
      have h2 := hgt_zero 0 (mem_ball_self (by norm_num))
      dsimp only [gt] at h1 h2
      linarith
  intro z hz
  have h1 := hg_const (U.symm z) (by simpa [mem_ball_zero_iff] using hz)
  simpa [g] using h1

/-- **Harmonic ODE rigidity at a critical point**: if $d \ge 2$, $h$ is harmonic on $B_5(0)$,
$h$ has a critical point $x_0 \in \overline{B_1(0)}$, and there exist $d - 1$ orthonormal
directions $v_1, \dots, v_{d-1}$ and scalars $a_j, b_j \in \mathbb{R}$ such that
$\langle v_j, \nabla h(z) \rangle + a_j h(z) = b_j$ for every
$z \in B_4(0) \setminus \overline{B_2(0)}$ and every $j$, then $h$ is constant on $B_5(0)$. -/
theorem harmonic_const_of_critPt_of_indep_linear_ode {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : HarmonicOnNhd h (ball 0 5))
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hcrit : ∇ h x₀ = 0)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v)
    (a b : Fin (d - 1) → ℝ)
    (hode : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2, ∀ j : Fin (d - 1),
      ⟪v j, ∇ h z⟫_ℝ + a j * h z = b j) :
    ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, h z = h 0 := by
  have hode_all : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, ∀ j : Fin (d - 1),
      ⟪v j, ∇ h z⟫_ℝ + a j * h z = b j := by
    intro z hz j
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ⟪v j, ∇ h w⟫_ℝ + a j * h w
    have hF_an : AnalyticOnNhd ℝ F (ball 0 5) := by
      have hh_an : AnalyticOnNhd ℝ h (ball 0 5) := hh.analyticOnNhd
      have hgrad_an : AnalyticOnNhd ℝ (∇ h) (ball 0 5) := hh.gradient.analyticOnNhd
      intro w hw
      exact (((innerSL ℝ (v j)).analyticAt _).comp (hgrad_an w hw)).add
        (analyticAt_const.mul (hh_an w hw))
    let z₀ : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have hz₀_ann : z₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2 := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]; simp [z₀, norm_smul]; norm_num
      · rw [mem_closedBall_zero_iff]; simp [z₀, norm_smul]; norm_num
    have hz₀_ball : z₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5 :=
      ball_subset_ball (by norm_num) hz₀_ann.1
    have hAnn_open : IsOpen (ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ closedBall 0 2) :=
      isOpen_ball.sdiff isClosed_closedBall
    have hev : F =ᶠ[𝓝 z₀] fun _ ↦ b j := by
      filter_upwards [hAnn_open.mem_nhds hz₀_ann] with w hw
      exact hode w hw j
    exact hF_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : EuclideanSpace ℝ (Fin d)) 5).isPreconnected hz₀_ball hev hz
  obtain ⟨bFull, hbFull⟩ := exists_orthonormalBasis_extending hd hv
  let U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := bFull.repr.symm
  have hU_harm : HarmonicOnNhd (h ∘ U) (ball 0 5) := by
    have := (harmonicOnNhd_comp_linearIsometryEquiv_right_iff U).mpr hh
    rwa [LinearIsometryEquiv.preimage_ball, map_zero] at this
  have hx₀_ball : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5 :=
    closedBall_subset_ball (by norm_num) hx₀
  have hU_crit : ∇ (h ∘ U) (U.symm x₀) = 0 := by
    have hy : U (U.symm x₀) = x₀ := U.apply_symm_apply x₀
    have hdh : DifferentiableAt ℝ h (U (U.symm x₀)) := by
      rw [hy]; exact ((hh x₀ hx₀_ball).1.of_le (by norm_num)).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt (h ∘ U)
        ((fderiv ℝ h (U (U.symm x₀))).comp U.toContinuousLinearMap) (U.symm x₀) :=
      hdh.hasFDerivAt.comp (U.symm x₀) U.toContinuousLinearMap.hasFDerivAt
    rw [hy] at hcomp
    rw [← fderiv_eq_zero_iff_gradient, hcomp.fderiv, fderiv_eq_zero_iff_gradient.mpr hcrit,
      ContinuousLinearMap.zero_comp]
  have hU_ode : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5, ∀ j : Fin (d - 1),
      ⟪EuclideanSpace.single ⟨j.val, by omega⟩ 1, ∇ (h ∘ U) z⟫_ℝ +
        a j * (h ∘ U) z = b j := by
    intro z hz j
    have hUz : U z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 5 := by
      simpa [mem_ball_zero_iff] using hz
    have hdh : DifferentiableAt ℝ h (U z) :=
      ((hh (U z) hUz).1.of_le (by norm_num)).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt (h ∘ U) ((fderiv ℝ h (U z)).comp U.toContinuousLinearMap) z :=
      hdh.hasFDerivAt.comp z U.toContinuousLinearMap.hasFDerivAt
    have hUe : U (EuclideanSpace.single ⟨j.val, by omega⟩ 1) = v j := by
      rw [← hbFull j]
      dsimp only [U]
      rw [← bFull.repr_self ⟨j.val, by omega⟩, LinearIsometryEquiv.symm_apply_apply]
    rw [inner_gradient_eq_fderiv, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ h (U z) (U (EuclideanSpace.single ⟨j.val, by omega⟩ 1)) +
      a j * h (U z) = b j
    rw [hUe, ← inner_gradient_eq_fderiv]
    exact hode_all (U z) hUz j
  have hconst := harmonic_const_of_critPt_of_std_ode hd hU_harm
    (by simpa [mem_ball_zero_iff] using hx₀_ball) hU_crit a b hU_ode
  intro z hz
  have h1 := hconst (U.symm z) (by simpa [mem_ball_zero_iff] using hz)
  simpa using h1

end HarmonicRigidity
