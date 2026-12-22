/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.RolleGeometry
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Transversality, Lagrange Multipliers, and Maximal-Rank Orbits of Rolle Leaves

Builds on `RolleGeometry` to provide the three geometric engines of Khovanskii–Rolle finiteness:

1. `exists_transverse_chart` and `exists_open_inter_subset_connectedComponentIn`: unified `C¹`
   transverse submanifold chart for intersections of `k` pullback Rolle leaves.
2. `connectedComponentIn_eq_of_mem_span_pullbackForm`: clopen reduction when a `(k + 1)`-st
   pullback 1-form lies in the span of `k` linearly independent pullback 1-forms.
3. `lagrange_multipliers_of_isMinOn_connectedComponent`: Lagrange multipliers at minima on a
   connected component of an intersection of `k` pullback Rolle leaves.
4. `subsingleton_inter_of_det_ne_zero`: when `m' + 1` pullback 1-forms have nonvanishing
   determinant on open `V ⊆ Fin (m' + 1) → ℝ`, every connected component of the intersection of
   the first `m'` leaves meets the last leaf in at most one point.
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-! ### Unified `C¹` transverse submanifold chart, clopen reduction, and Lagrange multipliers -/

private lemma surjective_formMap_of_linearIndependent {m k : ℕ} {b : Fin k → Fin m → ℝ}
    (hb : LinearIndependent ℝ b) :
    Function.Surjective (LinearMap.pi fun j : Fin k ↦ (formCLM (b j)).toLinearMap) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun j : Fin k ↦ (formCLM (b j)).toLinearMap
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨N, hLN⟩ := Submodule.exists_isCompl (LinearMap.range L)
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have htop : LinearMap.range L = ⊤ := by
      have := hLN.codisjoint.eq_top
      rwa [hbot, sup_bot_eq] at this
    exact hne htop
  obtain ⟨y, hyN, hy0⟩ : ∃ y ∈ N, y ≠ 0 := by
    by_contra hall; push Not at hall
    exact hN_ne ((Submodule.eq_bot_iff N).mpr hall)
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, y j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hy0 (funext hall)
  let P : (Fin k → ℝ) →ₗ[ℝ] N := N.projectionOnto (LinearMap.range L) hLN.symm
  let α : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j₀).toLinearMap.comp
      (N.subtype.comp P)
  have hα_range : ∀ v : Fin m → ℝ, α (L v) = 0 := fun v ↦ by
    have hP0 : P (L v) = 0 :=
      Submodule.projectionOnto_apply_of_mem_right hLN.symm (LinearMap.mem_range_self L v)
    simp [α, hP0]
  have hα_y : α y = y j₀ := by
    have hPy : P y = ⟨y, hyN⟩ := Submodule.projectionOnto_apply_of_mem_left hLN.symm hyN
    simp [α, hPy]
  have hlin : ∑ j : Fin k, α (Pi.single j 1) • b j = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h1 := hα_range (Pi.single i 1)
    have hLv : L (Pi.single i 1) = ∑ j : Fin k, b j i • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) := by
      ext j
      simp [L, formCLM_apply, Finset.sum_apply, Pi.single_apply]
    rw [hLv, map_sum] at h1
    simpa [map_smul, smul_eq_mul, mul_comm] using h1
  have hα_single : ∀ j : Fin k, α (Pi.single j 1) = 0 :=
    Fintype.linearIndependent_iff.mp hb (fun j ↦ α (Pi.single j 1)) hlin
  have hy_eq : y = ∑ j : Fin k, y j • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hα_y0 : α y = 0 := by
    rw [hy_eq, map_sum]
    simp [map_smul, hα_single]
  exact hj₀ (hα_y.symm.trans hα_y0)

private lemma mem_span_of_ker_le_ker {m k : ℕ} {b : Fin k → Fin m → ℝ}
    {f : (Fin m → ℝ) →ₗ[ℝ] ℝ}
    (hker : LinearMap.ker (LinearMap.pi fun j : Fin k ↦ (formCLM (b j)).toLinearMap) ≤
      LinearMap.ker f) :
    (fun i ↦ f (Pi.single i 1)) ∈ Submodule.span ℝ (Set.range b) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun j : Fin k ↦ (formCLM (b j)).toLinearMap
  obtain ⟨N, hKN⟩ := Submodule.exists_isCompl (LinearMap.ker L)
  have hinj : Function.Injective (L.comp N.subtype) := by
    intro x y hxy
    have hsub : (x : Fin m → ℝ) - (y : Fin m → ℝ) ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr hxy
    have hmemN : (x : Fin m → ℝ) - (y : Fin m → ℝ) ∈ N := N.sub_mem x.property y.property
    have h0 : (x : Fin m → ℝ) - (y : Fin m → ℝ) = 0 := by
      have := (Submodule.disjoint_def.mp hKN.disjoint) _ hsub hmemN
      exact this
    exact Subtype.ext (sub_eq_zero.mp h0)
  have hrange : LinearMap.range (L.comp N.subtype) = LinearMap.range L := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨x.val, rfl⟩
    · rintro _ ⟨v, rfl⟩
      have hdecomp := congrArg (fun g : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) ↦ g v)
        (Submodule.subtype_comp_projectionOnto_add_eq_id hKN)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.id_apply] at hdecomp
      refine ⟨N.projectionOnto (LinearMap.ker L) hKN.symm v, ?_⟩
      have hK0 : L ((LinearMap.ker L).projectionOnto N hKN v : Fin m → ℝ) = 0 :=
        ((LinearMap.ker L).projectionOnto N hKN v).property
      have hLsum : L ((LinearMap.ker L).projectionOnto N hKN v : Fin m → ℝ) +
          L (N.projectionOnto (LinearMap.ker L) hKN.symm v : Fin m → ℝ) = L v := by
        rw [← map_add, hdecomp]
      rw [hK0, zero_add] at hLsum
      exact hLsum
  obtain ⟨M, hRM⟩ := Submodule.exists_isCompl (LinearMap.range (L.comp N.subtype))
  let Rinv : (Fin k → ℝ) →ₗ[ℝ] N :=
    (LinearEquiv.ofInjective (L.comp N.subtype) hinj).symm.toLinearMap.comp
      ((LinearMap.range (L.comp N.subtype)).projectionOnto M hRM)
  let α : (Fin k → ℝ) →ₗ[ℝ] ℝ := (f.comp N.subtype).comp Rinv
  have hα_eq : ∀ v : Fin m → ℝ, f v = α (L v) := fun v ↦ by
    have hdecomp := congrArg (fun g : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) ↦ g v)
      (Submodule.subtype_comp_projectionOnto_add_eq_id hKN)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.id_apply] at hdecomp
    let vK := (LinearMap.ker L).projectionOnto N hKN v
    let vN := N.projectionOnto (LinearMap.ker L) hKN.symm v
    have hLv : L v = (L.comp N.subtype) vN := by
      have hK0 : L (vK : Fin m → ℝ) = 0 := vK.property
      calc L v = L ((vK : Fin m → ℝ) + (vN : Fin m → ℝ)) := by rw [hdecomp]
        _ = L (vK : Fin m → ℝ) + L (vN : Fin m → ℝ) := map_add _ _ _
        _ = (L.comp N.subtype) vN := by simp [hK0]
    have hfv : f v = f (vN : Fin m → ℝ) := by
      have hfK : f (vK : Fin m → ℝ) = 0 := hker vK.property
      calc f v = f ((vK : Fin m → ℝ) + (vN : Fin m → ℝ)) := by rw [hdecomp]
        _ = f (vK : Fin m → ℝ) + f (vN : Fin m → ℝ) := map_add _ _ _
        _ = f (vN : Fin m → ℝ) := by simp [hfK]
    have hRinv : Rinv ((L.comp N.subtype) vN) = vN := by
      have hmem : (L.comp N.subtype) vN ∈ LinearMap.range (L.comp N.subtype) :=
        LinearMap.mem_range_self _ vN
      change (LinearEquiv.ofInjective (L.comp N.subtype) hinj).symm
        (((LinearMap.range (L.comp N.subtype)).projectionOnto M hRM) ((L.comp N.subtype) vN)) = vN
      rw [Submodule.projectionOnto_apply_of_mem_left hRM hmem]
      exact (LinearEquiv.ofInjective (L.comp N.subtype) hinj).symm_apply_apply vN
    rw [hfv, hLv]
    change f (vN : Fin m → ℝ) = f ((Rinv ((L.comp N.subtype) vN)) : Fin m → ℝ)
    rw [hRinv]
  have hcomb : (fun i ↦ f (Pi.single i 1)) = ∑ j : Fin k, α (Pi.single j 1) • b j := by
    ext i
    rw [hα_eq (Pi.single i 1)]
    have hLv : L (Pi.single i 1) = ∑ j : Fin k, b j i • Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) := by
      ext j; simp [L, formCLM_apply, Finset.sum_apply, Pi.single_apply]
    rw [hLv, map_sum]
    simp [Finset.sum_apply, map_smul, smul_eq_mul, mul_comm]
  rw [hcomb]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

/-- Unified `C¹` transverse submanifold chart for the intersection `Z = {u ∈ V | ∀ j, Ψ u ∈ L j}`
of `k` pullback Rolle leaves at a point `p ∈ Z` where the pullback 1-forms are linearly
independent. -/
theorem exists_transverse_chart {m n k : ℕ} {V : Set (Fin m → ℝ)}
    {Ψ : (Fin m → ℝ) → Fin n → ℝ}
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → (Fin n → ℝ)}
    {L : Fin k → Set (Fin n → ℝ)}
    (hV : IsOpen V) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    {p : Fin m → ℝ} (hpV : p ∈ V) (hpL : ∀ j, Ψ p ∈ L j)
    (hlin : LinearIndependent ℝ (fun j : Fin k ↦ pullbackForm Ψ (a j) p)) :
    let K : Submodule ℝ (Fin m → ℝ) :=
      LinearMap.ker (LinearMap.pi fun j : Fin k ↦ (formCLM (pullbackForm Ψ (a j) p)).toLinearMap)
    ∃ (W : Set (Fin m → ℝ)) (r : ℝ) (u : K → Fin m → ℝ),
      IsOpen W ∧ W ⊆ V ∧ p ∈ W ∧ 0 < r ∧
      ContDiffOn ℝ 1 u (Metric.ball 0 r) ∧
      u 0 = p ∧
      HasFDerivAt u K.subtypeL 0 ∧
      u '' Metric.ball 0 r = {x ∈ W | ∀ j : Fin k, Ψ x ∈ L j} := by
  intro K
  have hloc : ∀ j : Fin k, ∃ Wj : Set (Fin n → ℝ), IsOpen Wj ∧ Wj ⊆ U j ∧ Ψ p ∈ Wj ∧
      ∃ Fj : (Fin n → ℝ) → ℝ, ContDiffOn ℝ 1 Fj Wj ∧
        L j ∩ Wj = {y ∈ Wj | Fj y = 0} ∧
        ∀ y ∈ L j ∩ Wj, ∃ lam : ℝ, lam ≠ 0 ∧ HasFDerivAt Fj
          (lam • (∑ l : Fin n, a j y l • ContinuousLinearMap.proj (R := ℝ) l)) y :=
    fun j ↦ (hL j).2.2.2.1 (Ψ p) (hpL j)
  choose Wj hWj_open hWjU hpWj Fj hFj_cd hLWj hFj_deriv using hloc
  have hlam : ∀ j : Fin k, ∃ lam : ℝ, lam ≠ 0 ∧ HasFDerivAt (Fj j)
      (lam • (∑ l : Fin n, a j (Ψ p) l • ContinuousLinearMap.proj (R := ℝ) l)) (Ψ p) :=
    fun j ↦ hFj_deriv j (Ψ p) ⟨hpL j, hpWj j⟩
  choose lam hlam_ne hFj_p using hlam
  let V₀ : Set (Fin m → ℝ) := V ∩ ⋂ j : Fin k, Ψ ⁻¹' (Wj j)
  have hV₀_open : IsOpen V₀ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hΨ_cont : ContinuousAt Ψ x := (hΨ.continuousOn.continuousAt (hV.mem_nhds hx.1))
    have h1 : V ∈ 𝓝 x := hV.mem_nhds hx.1
    have h2 : (⋂ j : Fin k, Ψ ⁻¹' (Wj j)) ∈ 𝓝 x := by
      rw [Filter.iInter_mem]
      intro j
      exact hΨ_cont ((hWj_open j).mem_nhds (Set.mem_iInter.mp hx.2 j))
    exact Filter.inter_mem h1 h2
  have hpV₀ : p ∈ V₀ := ⟨hpV, Set.mem_iInter.mpr hpWj⟩
  let F : (Fin m → ℝ) → (Fin k → ℝ) := fun x j ↦ Fj j (Ψ x)
  have hFp : F p = 0 := by
    ext j
    exact ((Set.ext_iff.mp (hLWj j) (Ψ p)).mp ⟨hpL j, hpWj j⟩).2
  have hΨ_diff_p : DifferentiableAt ℝ Ψ p :=
    (hΨ.contDiffAt (hV.mem_nhds hpV)).differentiableAt one_ne_zero
  have hF_fd : HasFDerivAt F
      (ContinuousLinearMap.pi fun j : Fin k ↦ lam j • formCLM (pullbackForm Ψ (a j) p)) p := by
    rw [hasFDerivAt_pi]
    intro j
    exact hasFDerivAt_comp_of_isRolleLeaf hΨ_diff_p (hFj_p j)
  have hF_cd : ContDiffAt ℝ 1 F p := by
    rw [contDiffAt_pi]
    intro j
    exact ((hFj_cd j).contDiffAt ((hWj_open j).mem_nhds (hpWj j))).comp p
      (hΨ.contDiffAt (hV.mem_nhds hpV))
  -- Build complement projection `P : (Fin m → ℝ) →ₗ[ℝ] K`
  obtain ⟨M, hKM⟩ := Submodule.exists_isCompl K
  let P : (Fin m → ℝ) →L[ℝ] K := (K.projectionOnto M hKM).toContinuousLinearMap
  let Φ : (Fin m → ℝ) → (Fin k → ℝ) × K := fun x ↦ (F x, P (x - p))
  have hΦp : Φ p = (0, 0) := by simp [Φ, hFp]
  let L_lin : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun j : Fin k ↦ (lam j • formCLM (pullbackForm Ψ (a j) p)).toLinearMap
  have hL_surj : Function.Surjective L_lin := by
    have hlin' : LinearIndependent ℝ (fun j : Fin k ↦ lam j • pullbackForm Ψ (a j) p) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : ∑ j : Fin k, (c j * lam j) • pullbackForm Ψ (a j) p = 0 := by
        simpa [smul_smul] using hc
      intro j
      have h0 := Fintype.linearIndependent_iff.mp hlin _ hc' j
      exact (mul_eq_zero.mp h0).resolve_right (hlam_ne j)
    have hsurj := surjective_formMap_of_linearIndependent hlin'
    convert hsurj using 1
    ext v j
    simp only [L_lin, LinearMap.pi_apply, ContinuousLinearMap.coe_coe, smul_apply, formCLM_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  have hL_ker : LinearMap.ker L_lin = K := by
    ext v
    simp only [LinearMap.mem_ker, L_lin, K, funext_iff, LinearMap.pi_apply, Pi.zero_apply,
      ContinuousLinearMap.coe_coe, smul_apply, smul_eq_mul]
    exact forall_congr' fun j ↦ ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left (hlam_ne j),
      fun h ↦ by simp [h]⟩
  let dΦ_lin : (Fin m → ℝ) →ₗ[ℝ] (Fin k → ℝ) × K := L_lin.prod (K.projectionOnto M hKM)
  have hdΦ_inj : Function.Injective dΦ_lin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : v ∈ K := hL_ker ▸ (LinearMap.mem_ker.mpr (congrArg Prod.fst hv))
    have h2 : K.projectionOnto M hKM v = 0 := congrArg Prod.snd hv
    rw [Submodule.projectionOnto_apply_of_mem_left hKM h1] at h2
    exact congrArg Subtype.val h2
  have hdΦ_surj : Function.Surjective dΦ_lin := by
    rintro ⟨y, z⟩
    obtain ⟨v₀, hv₀⟩ := hL_surj y
    let v : Fin m → ℝ := (v₀ - (K.projectionOnto M hKM v₀ : Fin m → ℝ)) + (z : Fin m → ℝ)
    refine ⟨v, Prod.ext ?_ ?_⟩
    · have h1 : L_lin (K.projectionOnto M hKM v₀ : Fin m → ℝ) = 0 :=
        LinearMap.mem_ker.mp (hL_ker.symm ▸ (K.projectionOnto M hKM v₀).property)
      have h2 : L_lin (z : Fin m → ℝ) = 0 := LinearMap.mem_ker.mp (hL_ker.symm ▸ z.property)
      change L_lin ((v₀ - (K.projectionOnto M hKM v₀ : Fin m → ℝ)) + (z : Fin m → ℝ)) = y
      rw [map_add, map_sub, hv₀, h1, h2, sub_zero, add_zero]
    · have h1 : K.projectionOnto M hKM (K.projectionOnto M hKM v₀ : Fin m → ℝ) =
          K.projectionOnto M hKM v₀ := Submodule.projectionOnto_apply_left hKM _
      have h2 : K.projectionOnto M hKM (z : Fin m → ℝ) = z :=
        Submodule.projectionOnto_apply_left hKM z
      change K.projectionOnto M hKM
        ((v₀ - (K.projectionOnto M hKM v₀ : Fin m → ℝ)) + (z : Fin m → ℝ)) = z
      rw [map_add, map_sub, h1, h2, sub_self, zero_add]
  let e : (Fin m → ℝ) ≃L[ℝ] (Fin k → ℝ) × K :=
    (LinearEquiv.ofBijective dΦ_lin ⟨hdΦ_inj, hdΦ_surj⟩).toContinuousLinearEquiv
  have hΦ_cd : ContDiffAt ℝ 1 Φ p :=
    hF_cd.prodMk (P.contDiff.contDiffAt.comp p (contDiffAt_id.sub contDiffAt_const))
  have hΦ_fd : HasFDerivAt Φ (e : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ) × K) p := by
    have hP_fd : HasFDerivAt (fun x ↦ P (x - p)) P p := by
      have hsub : HasFDerivAt (fun x ↦ x - p) (ContinuousLinearMap.id ℝ (Fin m → ℝ)) p :=
        (hasFDerivAt_id p).sub_const p
      have hc := P.hasFDerivAt.comp p hsub
      rwa [ContinuousLinearMap.comp_id] at hc
    have hprod := hF_fd.prodMk hP_fd
    convert hprod using 1
    ext v <;> rfl
  have hΦ_strict := hΦ_cd.hasStrictFDerivAt hΦ_fd one_ne_zero
  let Ψloc : (Fin k → ℝ) × K → Fin m → ℝ := hΦ_cd.localInverse hΦ_fd one_ne_zero
  have hΨloc_cd : ContDiffAt ℝ 1 Ψloc (0, 0) := hΦp ▸ hΦ_cd.to_localInverse hΦ_fd one_ne_zero
  have hΨloc_0 : Ψloc (0, 0) = p := hΦp ▸ hΦ_cd.localInverse_apply_image hΦ_fd one_ne_zero
  have hΨloc_fd : HasFDerivAt Ψloc (e.symm : (Fin k → ℝ) × K →L[ℝ] Fin m → ℝ) (0, 0) :=
    (hΦp ▸ hΦ_strict.to_localInverse).hasFDerivAt
  have hleft : ∀ᶠ x in 𝓝 p, Ψloc (Φ x) = x := hΦ_strict.eventually_left_inverse
  have hright : ∀ᶠ y in 𝓝 ((0 : Fin k → ℝ), (0 : K)), Φ (Ψloc y) = y :=
    hΦp ▸ hΦ_strict.eventually_right_inverse
  let u : K → Fin m → ℝ := fun z ↦ Ψloc (0, z)
  have h0in : ContinuousAt (fun z : K ↦ ((0 : Fin k → ℝ), z)) 0 :=
    continuousAt_const.prodMk continuousAt_id
  have hu_cd_at : ContDiffAt ℝ 1 u 0 :=
    hΨloc_cd.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hu_ev : ∀ᶠ z in 𝓝 (0 : K),
      ContDiffAt ℝ 1 u z ∧ u z ∈ V₀ ∧ Φ (u z) = (0, z) ∧ Ψloc (Φ (u z)) = u z := by
    have h1 : ∀ᶠ z in 𝓝 (0 : K), ContDiffAt ℝ 1 u z := hu_cd_at.eventually (by simp)
    have h2 : ∀ᶠ z in 𝓝 (0 : K), u z ∈ V₀ :=
      (hu_cd_at.continuousAt) (by simpa [u, hΨloc_0] using hV₀_open.mem_nhds hpV₀)
    have h3 : ∀ᶠ z in 𝓝 (0 : K), Φ (u z) = (0, z) := h0in.eventually hright
    have h4 : ∀ᶠ z in 𝓝 (0 : K), Ψloc (Φ (u z)) = u z :=
      (hu_cd_at.continuousAt).eventually (by simpa [u, hΨloc_0] using hleft)
    exact h1.and (h2.and (h3.and h4))
  obtain ⟨r₁, hr₁, hbr₁⟩ := Metric.mem_nhds_iff.mp hu_ev
  obtain ⟨W₀, hW₀_open, hpW₀, hW₀_sub⟩ : ∃ W₀, IsOpen W₀ ∧ p ∈ W₀ ∧
      W₀ ⊆ V₀ ∧ ∀ x ∈ W₀, Ψloc (Φ x) = x := by
    have hboth : ∀ᶠ x in 𝓝 p, x ∈ V₀ ∧ Ψloc (Φ x) = x :=
      Filter.eventually_and.mpr ⟨hV₀_open.mem_nhds hpV₀, hleft⟩
    obtain ⟨W₀, hW₀_sub, hW₀_open, hpW₀⟩ := mem_nhds_iff.mp hboth
    exact ⟨W₀, hW₀_open, hpW₀, fun x hx ↦ (hW₀_sub hx).1, fun x hx ↦ (hW₀_sub hx).2⟩
  -- Shrink `r ≤ r₁` so `u '' ball 0 r ⊆ W₀`, then set `W := W₀ ∩ {x | P (x - p) ∈ ball 0 r}`
  have hu_W₀ : ∀ᶠ z in 𝓝 (0 : K), u z ∈ W₀ :=
    hu_cd_at.continuousAt (by simpa [u, hΨloc_0] using hW₀_open.mem_nhds hpW₀)
  obtain ⟨r₂, hr₂, hbr₂⟩ := Metric.mem_nhds_iff.mp hu_W₀
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let W : Set (Fin m → ℝ) := W₀ ∩ {x | P (x - p) ∈ Metric.ball (0 : K) r}
  have hW_open : IsOpen W :=
    hW₀_open.inter (Metric.isOpen_ball.preimage
      (P.continuous.comp (continuous_id.sub continuous_const)))
  have hWV : W ⊆ V := fun x hx ↦ (hW₀_sub.1 hx.1).1
  have hpW : p ∈ W := ⟨hpW₀, by simp [Metric.mem_ball, hr]⟩
  have hu_cd_on : ContDiffOn ℝ 1 u (Metric.ball 0 r) := fun z hz ↦
    (hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hz)).1.contDiffWithinAt
  have hu_fd : HasFDerivAt u K.subtypeL 0 := by
    have h0z : HasFDerivAt (fun z : K ↦ ((0 : Fin k → ℝ), z))
        (ContinuousLinearMap.inr ℝ (Fin k → ℝ) K) 0 :=
      (hasFDerivAt_const (0 : Fin k → ℝ) (0 : K)).prodMk (hasFDerivAt_id (0 : K))
    have hcomp : HasFDerivAt u
        ((e.symm : (Fin k → ℝ) × K →L[ℝ] Fin m → ℝ).comp
          (ContinuousLinearMap.inr ℝ (Fin k → ℝ) K)) 0 := hΨloc_fd.comp 0 h0z
    convert hcomp using 1
    apply ContinuousLinearMap.ext
    intro z
    change (z : Fin m → ℝ) = e.symm (0, z)
    apply e.injective
    rw [e.apply_symm_apply]
    change (L_lin (z : Fin m → ℝ), K.projectionOnto M hKM (z : Fin m → ℝ)) = (0, z)
    exact Prod.ext (LinearMap.mem_ker.mp (hL_ker.symm ▸ z.property))
      (Submodule.projectionOnto_apply_left hKM z)
  refine ⟨W, r, u, hW_open, hWV, hpW, hr, hu_cd_on, hΨloc_0, hu_fd, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz1 := hbr₁ (Metric.ball_subset_ball (min_le_left _ _) hz)
    have hz2 := hbr₂ (Metric.ball_subset_ball (min_le_right _ _) hz)
    have hPeq : P (u z - p) = z := congrArg Prod.snd hz1.2.2.1
    have hFeq : F (u z) = 0 := congrArg Prod.fst hz1.2.2.1
    refine ⟨⟨hz2, by change P (u z - p) ∈ Metric.ball (0 : K) r; rw [hPeq]; exact hz⟩,
      fun j ↦ ?_⟩
    have hΨW : Ψ (u z) ∈ Wj j := Set.mem_iInter.mp hz1.2.1.2 j
    have hFj0 : Fj j (Ψ (u z)) = 0 := congrFun hFeq j
    exact ((Set.ext_iff.mp (hLWj j) (Ψ (u z))).mpr ⟨hΨW, hFj0⟩).1
  · rintro ⟨⟨hxW₀, hxP⟩, hxL⟩
    refine ⟨P (x - p), hxP, ?_⟩
    have hFx : F x = 0 := by
      ext j
      have hΨW : Ψ x ∈ Wj j := Set.mem_iInter.mp (hW₀_sub.1 hxW₀).2 j
      exact ((Set.ext_iff.mp (hLWj j) (Ψ x)).mp ⟨hxL j, hΨW⟩).2
    have hΦx : Φ x = (0, P (x - p)) := Prod.ext hFx rfl
    change Ψloc (0, P (x - p)) = x
    rw [← hΦx]
    exact hW₀_sub.2 x hxW₀

/-- Near a point `p ∈ Γ := connectedComponentIn Z p₀` where the pullback 1-forms are linearly
independent, `Z` is locally contained in `Γ`. -/
theorem exists_open_inter_subset_connectedComponentIn {m n k : ℕ} {V : Set (Fin m → ℝ)}
    {Ψ : (Fin m → ℝ) → Fin n → ℝ}
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → (Fin n → ℝ)}
    {L : Fin k → Set (Fin n → ℝ)}
    (hV : IsOpen V) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    {p₀ p : Fin m → ℝ}
    (hp : p ∈ connectedComponentIn {x ∈ V | ∀ j : Fin k, Ψ x ∈ L j} p₀)
    (hlin : LinearIndependent ℝ (fun j : Fin k ↦ pullbackForm Ψ (a j) p)) :
    ∃ W : Set (Fin m → ℝ), IsOpen W ∧ p ∈ W ∧
      {x ∈ V | ∀ j : Fin k, Ψ x ∈ L j} ∩ W ⊆
        connectedComponentIn {x ∈ V | ∀ j : Fin k, Ψ x ∈ L j} p₀ := by
  let Z : Set (Fin m → ℝ) := {x ∈ V | ∀ j : Fin k, Ψ x ∈ L j}
  have hp' : p ∈ connectedComponentIn Z p₀ := hp
  have hpZ : p ∈ Z := connectedComponentIn_subset Z p₀ hp'
  obtain ⟨W, r, u, hW_open, hWV, hpW, hr, hu_cd, hu0, _, hu_img⟩ :=
    exists_transverse_chart hV hΨ hL hpZ.1 hpZ.2 hlin
  refine ⟨W, hW_open, hpW, ?_⟩
  have hZW_eq : Z ∩ W = {x ∈ W | ∀ j : Fin k, Ψ x ∈ L j} := by
    ext x; exact ⟨fun ⟨⟨_, hL⟩, hW⟩ ↦ ⟨hW, hL⟩, fun ⟨hW, hL⟩ ↦ ⟨⟨hWV hW, hL⟩, hW⟩⟩
  have hconn : IsPreconnected (Z ∩ W) := by
    rw [hZW_eq, ← hu_img]
    exact (convex_ball (0 : _) r).isPreconnected.image u hu_cd.continuousOn
  have hsub : Z ∩ W ⊆ connectedComponentIn Z p :=
    hconn.subset_connectedComponentIn ⟨hpZ, hpW⟩ inter_subset_left
  change Z ∩ W ⊆ connectedComponentIn Z p₀
  rwa [← connectedComponentIn_eq hp'] at hsub

/-- Clopen reduction on the linearly-dependent locus: if on open `V`, the first `k` pullback
1-forms are linearly independent and the `(k)`-th lies in their span everywhere on `V`, then
intersecting with the `(k)`-th Rolle leaf yields a union of connected components of the
intersection of the first `k` leaves. -/
theorem connectedComponentIn_eq_of_mem_span_pullbackForm {m n k : ℕ} {V : Set (Fin m → ℝ)}
    {Ψ : (Fin m → ℝ) → Fin n → ℝ}
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → (Fin n → ℝ)}
    {L : Fin k → Set (Fin n → ℝ)}
    {Uk : Set (Fin n → ℝ)} {ak : (Fin n → ℝ) → (Fin n → ℝ)} {Lk : Set (Fin n → ℝ)}
    (hV : IsOpen V) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    (hUk : IsOpen Uk) (hmapsk : MapsTo Ψ V Uk)
    (hak : ContDiffOn ℝ 1 ak Uk) (hak_nz : ∀ y ∈ Uk, ak y ≠ 0)
    (hLk : IsRolleLeaf Uk ak Lk)
    (hlin : ∀ x ∈ V, LinearIndependent ℝ (fun j : Fin k ↦ pullbackForm Ψ (a j) x))
    (hspan : ∀ x ∈ V, pullbackForm Ψ ak x ∈
      Submodule.span ℝ (Set.range fun j : Fin k ↦ pullbackForm Ψ (a j) x))
    {p : Fin m → ℝ} (hpV : p ∈ V) (hpL : ∀ j : Fin k, Ψ p ∈ L j) (hpLk : Ψ p ∈ Lk) :
    connectedComponentIn {x ∈ V | (∀ j : Fin k, Ψ x ∈ L j) ∧ Ψ x ∈ Lk} p =
      connectedComponentIn {x ∈ V | ∀ j : Fin k, Ψ x ∈ L j} p := by
  let Z : Set (Fin m → ℝ) := {x ∈ V | ∀ j : Fin k, Ψ x ∈ L j}
  let Z' : Set (Fin m → ℝ) := {x ∈ V | (∀ j : Fin k, Ψ x ∈ L j) ∧ Ψ x ∈ Lk}
  have hZ'_sub : Z' ⊆ Z := fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hpZ : p ∈ Z := ⟨hpV, hpL⟩
  have hpZ' : p ∈ Z' := ⟨hpV, hpL, hpLk⟩
  -- Show `Z'` is clopen in `Z` (hence contains `connectedComponentIn Z p`)
  have hclopen_sub : connectedComponentIn Z p ⊆ Z' := by
    let Γ := connectedComponentIn Z p
    have hΓ_sub : Γ ⊆ Z := connectedComponentIn_subset Z p
    have hΓ_conn : IsPreconnected Γ := isPreconnected_connectedComponentIn
    let S : Set Γ := {x | Ψ x.val ∈ Lk}
    have hS_closed : IsClosed S := by
      let ΨΓ : Γ → Uk := fun x ↦ ⟨Ψ x.val, hmapsk (hΓ_sub x.property).1⟩
      have hΨΓ_cont : Continuous ΨΓ :=
        (hΨ.continuousOn.comp_continuous continuous_subtypeVal
          fun x ↦ (hΓ_sub x.property).1).subtype_mk _
      exact hLk.2.2.1.preimage hΨΓ_cont
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨q, hqΓ⟩ hqLk
      have hqZ : q ∈ Z := hΓ_sub hqΓ
      obtain ⟨W, r, u, hW_open, hWV, hqW, hr, hu_cd, hu0, _, hu_img⟩ :=
        exists_transverse_chart hV hΨ hL hqZ.1 hqZ.2 (hlin q hqZ.1)
      have hW_sub_S : ∀ x ∈ Z ∩ W, Ψ x ∈ Lk := by
        rintro x ⟨hxZ, hxW⟩
        have hx_img : x ∈ u '' Metric.ball 0 r := by
          rw [hu_img]; exact ⟨hxW, hxZ.2⟩
        obtain ⟨z, hz, rfl⟩ := hx_img
        -- Connect `q = u 0` to `u z` via `γ(t) = u (t • z)` on an open interval containing `[0, 1]`
        have hz_lt : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
        let ε : ℝ := if ‖z‖ = 0 then 1 else (r - ‖z‖) / (2 * ‖z‖)
        have hε : 0 < ε := by
          dsimp only [ε]; split_ifs with h0
          · exact zero_lt_one
          · have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm h0)
            exact div_pos (by linarith) (by linarith)
        have ht_ball : ∀ t ∈ Ioo (-ε) (1 + ε), t • z ∈ Metric.ball (0 : _) r := fun t ht ↦ by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
          by_cases h0 : ‖z‖ = 0
          · rw [h0, mul_zero]; exact hr
          · have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm h0)
            have hε_eq : ε = (r - ‖z‖) / (2 * ‖z‖) := by dsimp only [ε]; split_ifs; rfl
            have habs : |t| < 1 + ε := abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩
            have h1 : |t| * ‖z‖ < (1 + ε) * ‖z‖ := mul_lt_mul_of_pos_right habs hpos
            have h2 : (1 + ε) * ‖z‖ = (r + ‖z‖) / 2 := by
              rw [hε_eq]; field_simp [h0]; ring
            linarith
        let γ : ℝ → Fin m → ℝ := fun t ↦ u (t • z)
        have hγ_cd : ContDiffOn ℝ 1 γ (Ioo (-ε) (1 + ε)) :=
          hu_cd.comp (contDiff_id.smul contDiff_const).contDiffOn fun t ht ↦ ht_ball t ht
        have hγ_Z : ∀ t ∈ Ioo (-ε) (1 + ε), γ t ∈ Z := fun t ht ↦ by
          have hm : γ t ∈ u '' Metric.ball 0 r := ⟨t • z, ht_ball t ht, rfl⟩
          rw [hu_img] at hm
          exact ⟨hWV hm.1, hm.2⟩
        have hγ_tang_j : ∀ j : Fin k, ∀ t ∈ Ioo (-ε) (1 + ε),
            ∑ i : Fin m, pullbackForm Ψ (a j) (γ t) i * deriv (fun s ↦ γ s i) t = 0 := by
          intro j t ht
          have hγtZ := hγ_Z t ht
          obtain ⟨Wj, hWj_open, _, hΨtWj, Fj, hFj_cd, hLWj, hFj_deriv⟩ :=
            (hL j).2.2.2.1 (Ψ (γ t)) (hγtZ.2 j)
          obtain ⟨lam, hlam, hFj_p⟩ := hFj_deriv (Ψ (γ t)) ⟨hγtZ.2 j, hΨtWj⟩
          have hγ_diff : DifferentiableAt ℝ γ t :=
            (hγ_cd.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
          have hΨ_diff : DifferentiableAt ℝ Ψ (γ t) :=
            (hΨ.contDiffAt (hV.mem_nhds hγtZ.1)).differentiableAt one_ne_zero
          have hcomp_fd := hasFDerivAt_comp_of_isRolleLeaf hΨ_diff hFj_p
          have hhd := hcomp_fd.comp_hasDerivAt t hγ_diff.hasDerivAt
          have hzero : (fun s ↦ Fj (Ψ (γ s))) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
            have h1 : ∀ᶠ s in 𝓝 t, s ∈ Ioo (-ε) (1 + ε) := Ioo_mem_nhds ht.1 ht.2
            have h2 : ∀ᶠ s in 𝓝 t, Ψ (γ s) ∈ Wj :=
              (hΨ_diff.continuousAt.comp hγ_diff.continuousAt) (hWj_open.mem_nhds hΨtWj)
            filter_upwards [h1, h2] with s hsI hsW
            exact ((Set.ext_iff.mp hLWj (Ψ (γ s))).mp ⟨(hγ_Z s hsI).2 j, hsW⟩).2
          have hd0 : deriv (fun s ↦ Fj (Ψ (γ s))) t = 0 := by
            rw [hzero.deriv_eq, deriv_const]
          have hderiv_γ : deriv γ t = fun i ↦ deriv (fun s ↦ γ s i) t := by
            have hhdγ : HasDerivAt γ (fun i ↦ deriv (fun s ↦ γ s i) t) t := by
              rw [hasDerivAt_pi]
              intro i
              exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
                i).differentiableAt.comp t hγ_diff).hasDerivAt
            exact hhdγ.deriv
          have hval := hhd.deriv
          change deriv (fun s ↦ Fj (Ψ (γ s))) t = _ at hval
          rw [hd0, hderiv_γ] at hval
          simp only [smul_apply, formCLM_apply, smul_eq_mul] at hval
          exact (mul_eq_zero.mp hval.symm).resolve_left hlam
        have hγ_tang_k : ∀ t ∈ Ioo (-ε) (1 + ε),
            ∑ l : Fin n, ak (Ψ (γ t)) l * deriv (fun s ↦ Ψ (γ s) l) t = 0 := by
          intro t ht
          have hγtZ := hγ_Z t ht
          have hγ_diff : DifferentiableAt ℝ γ t :=
            (hγ_cd.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
          have hΨ_diff : DifferentiableAt ℝ Ψ (γ t) :=
            (hΨ.contDiffAt (hV.mem_nhds hγtZ.1)).differentiableAt one_ne_zero
          rw [← sum_pullbackForm_mul_deriv hγ_diff hΨ_diff]
          have hsp := hspan (γ t) hγtZ.1
          rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hsp
          obtain ⟨c, hc⟩ := hsp
          have hsum : ∑ i : Fin m, pullbackForm Ψ ak (γ t) i * deriv (fun s ↦ γ s i) t =
              ∑ j : Fin k, c j * ∑ i : Fin m,
                pullbackForm Ψ (a j) (γ t) i * deriv (fun s ↦ γ s i) t := by
            rw [← hc]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
              Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro i _; ring
          rw [hsum]
          exact Finset.sum_eq_zero fun j _ ↦ by rw [hγ_tang_j j t ht, mul_zero]
        have hβ_cd : ContDiffOn ℝ 1 (Ψ ∘ γ) (Ioo (-ε) (1 + ε)) :=
          hΨ.comp hγ_cd fun t ht ↦ (hγ_Z t ht).1
        have hβ_U : ∀ t ∈ Ioo (-ε) (1 + ε), (Ψ ∘ γ) t ∈ Uk :=
          fun t ht ↦ hmapsk (hγ_Z t ht).1
        have h0_mem : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := ⟨by linarith, by linarith⟩
        have h1_mem : (1 : ℝ) ∈ Ioo (-ε) (1 + ε) := ⟨by linarith, by linarith⟩
        have h0_Lk : (Ψ ∘ γ) 0 ∈ Lk := by
          have hqLk' : Ψ q ∈ Lk := hqLk
          simpa [Function.comp_apply, γ, zero_smul, hu0] using hqLk'
        have hall := hLk.mem_of_tangent_curve hUk hak hak_nz hβ_cd hβ_U hγ_tang_k h0_mem h0_Lk
        simpa [Function.comp_apply, γ, one_smul] using hall 1 h1_mem
      have hmem_nhds : (Subtype.val ⁻¹' W : Set Γ) ∈ 𝓝 (⟨q, hqΓ⟩ : Γ) :=
        continuous_subtypeVal.continuousAt (hW_open.mem_nhds hqW)
      exact Filter.mem_of_superset hmem_nhds fun x hxW ↦ hW_sub_S x.val ⟨hΓ_sub x.property, hxW⟩
    have hS_univ : S = univ :=
      eq_univ_of_isClopen_of_isPreconnected hΓ_conn hS_closed hS_open
        ⟨⟨p, mem_connectedComponentIn hpZ⟩, hpLk⟩
    intro x hxΓ
    have hLk_x : Ψ x ∈ Lk := by
      have : (⟨x, hxΓ⟩ : Γ) ∈ S := hS_univ ▸ trivial
      exact this
    exact ⟨(hΓ_sub hxΓ).1, (hΓ_sub hxΓ).2, hLk_x⟩
  exact subset_antisymm (connectedComponentIn_mono p hZ'_sub)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hpZ) hclopen_sub)

/-- Clopen reduction in the presence of an arbitrary additional constraint set `A`: if on open `V`,
the first `k` pullback 1-forms are linearly independent and the `(k)`-th lies in their span
everywhere on `V`, then intersecting `{x ∈ V | ∀ j, Ψ x ∈ L j} ∩ A` with `Ψ ⁻¹' Lk` preserves
the connected component of every point in the intersection. -/
theorem connectedComponentIn_inter_eq_of_mem_span_pullbackForm {m n k : ℕ} {V : Set (Fin m → ℝ)}
    {Ψ : (Fin m → ℝ) → Fin n → ℝ}
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → (Fin n → ℝ)}
    {L : Fin k → Set (Fin n → ℝ)}
    {Uk : Set (Fin n → ℝ)} {ak : (Fin n → ℝ) → (Fin n → ℝ)} {Lk : Set (Fin n → ℝ)}
    (hV : IsOpen V) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    (hUk : IsOpen Uk) (hmapsk : MapsTo Ψ V Uk)
    (hak : ContDiffOn ℝ 1 ak Uk) (hak_nz : ∀ y ∈ Uk, ak y ≠ 0)
    (hLk : IsRolleLeaf Uk ak Lk)
    (hlin : ∀ x ∈ V, LinearIndependent ℝ (fun j : Fin k ↦ pullbackForm Ψ (a j) x))
    (hspan : ∀ x ∈ V, pullbackForm Ψ ak x ∈
      Submodule.span ℝ (Set.range fun j : Fin k ↦ pullbackForm Ψ (a j) x))
    (A : Set (Fin m → ℝ))
    {p : Fin m → ℝ} (hpV : p ∈ V) (hpL : ∀ j : Fin k, Ψ p ∈ L j) (hpLk : Ψ p ∈ Lk)
    (hpA : p ∈ A) :
    connectedComponentIn ({x ∈ V | (∀ j : Fin k, Ψ x ∈ L j) ∧ Ψ x ∈ Lk} ∩ A) p =
      connectedComponentIn ({x ∈ V | ∀ j : Fin k, Ψ x ∈ L j} ∩ A) p := by
  let Z : Set (Fin m → ℝ) := {x ∈ V | ∀ j : Fin k, Ψ x ∈ L j}
  let Z' : Set (Fin m → ℝ) := {x ∈ V | (∀ j : Fin k, Ψ x ∈ L j) ∧ Ψ x ∈ Lk}
  have hZ'_sub : Z' ∩ A ⊆ Z ∩ A := fun _ hx ↦ ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2⟩
  have hcc_eq := connectedComponentIn_eq_of_mem_span_pullbackForm hV hΨ hL
    hUk hmapsk hak hak_nz hLk hlin hspan hpV hpL hpLk
  have hsub : connectedComponentIn (Z ∩ A) p ⊆ Z' ∩ A := by
    intro x hx
    have hxZA : x ∈ Z ∩ A := connectedComponentIn_subset _ p hx
    have hxZ : x ∈ connectedComponentIn Z p := connectedComponentIn_mono p inter_subset_left hx
    have hxZ' : x ∈ Z' := connectedComponentIn_subset Z' p (hcc_eq.symm ▸ hxZ)
    exact ⟨hxZ', hxZA.2⟩
  exact subset_antisymm (connectedComponentIn_mono p hZ'_sub)
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨⟨hpV, hpL⟩, hpA⟩) hsub)

/-- Lagrange multipliers on a connected component of an intersection of `k` pullback Rolle leaves:
if `h` attains a minimum on `Γ` at `p` and the pullback 1-forms are linearly independent at `p`,
then the gradient of `h` at `p` lies in the span of the pullback 1-forms at `p`. -/
theorem lagrange_multipliers_of_isMinOn_connectedComponent {m n k : ℕ} {V : Set (Fin m → ℝ)}
    {Ψ : (Fin m → ℝ) → Fin n → ℝ}
    {U : Fin k → Set (Fin n → ℝ)} {a : Fin k → (Fin n → ℝ) → (Fin n → ℝ)}
    {L : Fin k → Set (Fin n → ℝ)}
    (hV : IsOpen V) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    {p₀ p : Fin m → ℝ}
    (hp : p ∈ connectedComponentIn {x ∈ V | ∀ j : Fin k, Ψ x ∈ L j} p₀)
    (hlin : LinearIndependent ℝ (fun j : Fin k ↦ pullbackForm Ψ (a j) p))
    {h : (Fin m → ℝ) → ℝ} (hh : DifferentiableAt ℝ h p)
    (hmin : IsMinOn h (connectedComponentIn {x ∈ V | ∀ j : Fin k, Ψ x ∈ L j} p₀) p) :
    (fun i ↦ fderiv ℝ h p (Pi.single i 1)) ∈
      Submodule.span ℝ (Set.range fun j : Fin k ↦ pullbackForm Ψ (a j) p) := by
  let Z : Set (Fin m → ℝ) := {x ∈ V | ∀ j : Fin k, Ψ x ∈ L j}
  have hpZ : p ∈ Z := connectedComponentIn_subset Z p₀ hp
  obtain ⟨W, r, u, hW_open, hWV, hpW, hr, hu_cd, hu0, hu_fd, hu_img⟩ :=
    exists_transverse_chart hV hΨ hL hpZ.1 hpZ.2 hlin
  have hZW_sub : Z ∩ W ⊆ connectedComponentIn Z p₀ := by
    have hZW_eq : Z ∩ W = {x ∈ W | ∀ j : Fin k, Ψ x ∈ L j} := by
      ext x; exact ⟨fun ⟨⟨_, hL⟩, hW⟩ ↦ ⟨hW, hL⟩, fun ⟨hW, hL⟩ ↦ ⟨⟨hWV hW, hL⟩, hW⟩⟩
    have hconn : IsPreconnected (Z ∩ W) := by
      rw [hZW_eq, ← hu_img]
      exact (convex_ball (0 : _) r).isPreconnected.image u hu_cd.continuousOn
    rw [connectedComponentIn_eq hp]
    exact hconn.subset_connectedComponentIn ⟨hpZ, hpW⟩ inter_subset_left
  apply mem_span_of_ker_le_ker (f := (fderiv ℝ h p).toLinearMap)
  intro v hv
  rw [LinearMap.mem_ker]
  let vK : LinearMap.ker (LinearMap.pi fun j : Fin k ↦
      (formCLM (pullbackForm Ψ (a j) p)).toLinearMap) := ⟨v, hv⟩
  let g : ℝ → ℝ := fun t ↦ h (u (t • vK))
  have hg_min : IsLocalMin g 0 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t • vK) 0 := continuousAt_id.smul continuousAt_const
    have hball : ∀ᶠ t in 𝓝 (0 : ℝ), t • vK ∈ Metric.ball (0 : _) r :=
      hcont (by simpa using Metric.ball_mem_nhds (0 : _) hr)
    filter_upwards [hball] with t ht
    have hmem : u (t • vK) ∈ Z ∩ W := by
      have hm : u (t • vK) ∈ {x ∈ W | ∀ j : Fin k, Ψ x ∈ L j} := hu_img ▸ ⟨t • vK, ht, rfl⟩
      exact ⟨⟨hWV hm.1, hm.2⟩, hm.1⟩
    have := hmin (hZW_sub hmem)
    simpa [g, zero_smul, hu0] using this
  have htv_deriv : HasDerivAt (fun t : ℝ ↦ t • vK) vK 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const vK
  have hu_fd' : HasFDerivAt u (LinearMap.ker (LinearMap.pi fun j : Fin k ↦
      (formCLM (pullbackForm Ψ (a j) p)).toLinearMap)).subtypeL ((0 : ℝ) • vK) := by
    rwa [zero_smul]
  have hu_tv : HasDerivAt (fun t : ℝ ↦ u (t • vK)) v 0 := by
    have hcomp := hu_fd'.comp_hasDerivAt 0 htv_deriv
    exact hcomp
  have hh' : HasFDerivAt h (fderiv ℝ h p) (u ((0 : ℝ) • vK)) := by
    rw [zero_smul, hu0]; exact hh.hasFDerivAt
  have hg_deriv : HasDerivAt g (fderiv ℝ h p v) 0 := by
    have hcomp := hh'.comp_hasDerivAt 0 hu_tv
    exact hcomp
  exact hg_min.hasDerivAt_eq_zero hg_deriv

/-! ### Maximal-rank `k = m' + 1` orbit analysis and subsingleton intersection -/

private def OrbitRel {m : ℕ} (V : Set (Fin m → ℝ)) (X : (Fin m → ℝ) → (Fin m → ℝ))
    (p q : Fin m → ℝ) : Prop :=
  ∃ (γ : ℝ → Fin m → ℝ) (a₀ b₀ t₁ : ℝ),
    (0 : ℝ) ∈ Ioo a₀ b₀ ∧ t₁ ∈ Ioo a₀ b₀ ∧
    (∀ t ∈ Ioo a₀ b₀, γ t ∈ V ∧ HasDerivAt γ (X (γ t)) t) ∧
    γ 0 = p ∧ γ t₁ = q

private lemma orbitRel_refl {m : ℕ} {V : Set (Fin m → ℝ)} {X : (Fin m → ℝ) → (Fin m → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 1 X V) {p : Fin m → ℝ} (hp : p ∈ V) :
    OrbitRel V X p p := by
  obtain ⟨α, hα0, ε, hε, hαd⟩ :=
    (hX.contDiffAt
      (hV.mem_nhds hp)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hα_cont : ContinuousAt α 0 :=
    (hαd 0 ⟨by linarith, by linarith⟩).continuousAt
  have hαV : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ V :=
    hα_cont (hα0 ▸ hV.mem_nhds hp)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.mp hαV
  let η : ℝ := min ε δ
  have hη : 0 < η := lt_min hε hδ
  refine ⟨α, -η, η, 0, ⟨by linarith, hη⟩, ⟨by linarith, hη⟩, fun t ht ↦ ?_, hα0, hα0⟩
  have htδ : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [ht.1, min_le_right ε δ], by linarith [ht.2, min_le_right ε δ]⟩
  have htε : t ∈ Ioo (0 - ε) (0 + ε) :=
    ⟨by linarith [ht.1, min_le_left ε δ], by linarith [ht.2, min_le_left ε δ]⟩
  exact ⟨hδV htδ, hαd t htε⟩

private lemma orbitRel_symm {m : ℕ} {V : Set (Fin m → ℝ)} {X : (Fin m → ℝ) → (Fin m → ℝ)}
    {p q : Fin m → ℝ} (h : OrbitRel V X p q) : OrbitRel V X q p := by
  obtain ⟨γ, a₀, b₀, t₁, h0, ht₁, hγ, hγ0, hγ1⟩ := h
  refine ⟨fun s ↦ γ (t₁ + s), a₀ - t₁, b₀ - t₁, -t₁,
    ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩,
    ⟨by linarith [h0.1], by linarith [h0.2]⟩, ?_, by simpa using hγ1, by simpa using hγ0⟩
  intro s hs
  have hs' : t₁ + s ∈ Ioo a₀ b₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨(hγ _ hs').1, ?_⟩
  have hshift : HasDerivAt (fun τ : ℝ ↦ t₁ + τ) 1 s := (hasDerivAt_id s).const_add t₁
  have hc := (hγ _ hs').2.scomp s hshift
  simpa [Function.comp_def, one_smul] using hc

private lemma orbitRel_trans {m : ℕ} {V : Set (Fin m → ℝ)} {X : (Fin m → ℝ) → (Fin m → ℝ)}
    (hV : IsOpen V) (hX : ContDiffOn ℝ 1 X V) {p q r : Fin m → ℝ}
    (h1 : OrbitRel V X p q) (h2 : OrbitRel V X q r) : OrbitRel V X p r := by
  obtain ⟨γ₁, a₁, b₁, t₁, h0₁, ht₁, hγ₁, hγ₁0, hγ₁1⟩ := h1
  obtain ⟨γ₂, a₂, b₂, t₂, h0₂, ht₂, hγ₂, hγ₂0, hγ₂1⟩ := h2
  let γ₂s : ℝ → Fin m → ℝ := fun s ↦ γ₂ (s - t₁)
  have hγ₂s : ∀ s ∈ Ioo (t₁ + a₂) (t₁ + b₂), γ₂s s ∈ V ∧ HasDerivAt γ₂s (X (γ₂s s)) s := by
    intro s hs
    have hs' : s - t₁ ∈ Ioo a₂ b₂ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨(hγ₂ _ hs').1, ?_⟩
    have hshift : HasDerivAt (fun τ : ℝ ↦ τ - t₁) 1 s := (hasDerivAt_id s).sub_const t₁
    have hc := (hγ₂ _ hs').2.scomp s hshift
    simpa [γ₂s, Function.comp_def, one_smul] using hc
  -- On the overlap `I = Ioo (max a₁ (t₁ + a₂)) (min b₁ (t₁ + b₂))`, `γ₁ = γ₂s`
  let aI : ℝ := max a₁ (t₁ + a₂)
  let bI : ℝ := min b₁ (t₁ + b₂)
  have ht₁I : t₁ ∈ Ioo aI bI :=
    ⟨max_lt ht₁.1 (by linarith [h0₂.1]), lt_min ht₁.2 (by linarith [h0₂.2])⟩
  have hoverlap : ∀ s ∈ Ioo aI bI, γ₁ s = γ₂s s := by
    let S : Set (Ioo aI bI) := {s | γ₁ s.val = γ₂s s.val}
    have h1_cont : Continuous (fun s : Ioo aI bI ↦ γ₁ s.val) := by
      rw [continuous_iff_continuousAt]
      intro s
      have hs1 : s.val ∈ Ioo a₁ b₁ := ⟨lt_of_le_of_lt (le_max_left _ _) s.property.1,
        lt_of_lt_of_le s.property.2 (min_le_left _ _)⟩
      exact (hγ₁ s.val hs1).2.continuousAt.comp continuous_subtypeVal.continuousAt
    have h2_cont : Continuous (fun s : Ioo aI bI ↦ γ₂s s.val) := by
      rw [continuous_iff_continuousAt]
      intro s
      have hs2 : s.val ∈ Ioo (t₁ + a₂) (t₁ + b₂) := ⟨lt_of_le_of_lt (le_max_right _ _) s.property.1,
        lt_of_lt_of_le s.property.2 (min_le_right _ _)⟩
      exact (hγ₂s s.val hs2).2.continuousAt.comp continuous_subtypeVal.continuousAt
    have hS_closed : IsClosed S := isClosed_eq h1_cont h2_cont
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨s₀, hs₀⟩ heq
      have hs1 : s₀ ∈ Ioo a₁ b₁ := ⟨lt_of_le_of_lt (le_max_left _ _) hs₀.1,
        lt_of_lt_of_le hs₀.2 (min_le_left _ _)⟩
      have hs2 : s₀ ∈ Ioo (t₁ + a₂) (t₁ + b₂) := ⟨lt_of_le_of_lt (le_max_right _ _) hs₀.1,
        lt_of_lt_of_le hs₀.2 (min_le_right _ _)⟩
      obtain ⟨K, U₀, hU₀, hlip⟩ :=
        (hX.contDiffAt (hV.mem_nhds (hγ₁ s₀ hs1).1)).exists_lipschitzOnWith
      have hev1 : ∀ᶠ s in 𝓝 s₀, HasDerivAt γ₁ (X (γ₁ s)) s ∧ γ₁ s ∈ U₀ := by
        filter_upwards [Ioo_mem_nhds hs1.1 hs1.2, (hγ₁ s₀ hs1).2.continuousAt hU₀] with s hsI hsU
        exact ⟨(hγ₁ s hsI).2, hsU⟩
      have hev2 : ∀ᶠ s in 𝓝 s₀, HasDerivAt γ₂s (X (γ₂s s)) s ∧ γ₂s s ∈ U₀ := by
        filter_upwards [Ioo_mem_nhds hs2.1 hs2.2,
          (hγ₂s s₀ hs2).2.continuousAt (heq ▸ hU₀)] with s hsI hsU
        exact ⟨(hγ₂s s hsI).2, hsU⟩
      have hev_eq := ODE_solution_unique_of_eventually (v := fun _ ↦ X) (s := fun _ ↦ U₀)
        (Filter.Eventually.of_forall fun _ ↦ hlip) hev1 hev2 heq
      exact (continuous_subtypeVal.continuousAt (x := (⟨s₀, hs₀⟩ : Ioo aI bI))).eventually hev_eq
    have hS_univ : S = univ :=
      eq_univ_of_isClopen_of_isPreconnected isPreconnected_Ioo hS_closed hS_open
        ⟨⟨t₁, ht₁I⟩, by simp [S, γ₂s, hγ₁1, hγ₂0]⟩
    intro s hs
    have : (⟨s, hs⟩ : Ioo aI bI) ∈ S := hS_univ ▸ trivial
    exact this
  let γ : ℝ → Fin m → ℝ := fun s ↦ if s ∈ Ioo a₁ b₁ then γ₁ s else γ₂s s
  have hγ_on1 : EqOn γ γ₁ (Ioo a₁ b₁) := fun s hs ↦ by dsimp only [γ]; split_ifs; rfl
  have hγ_on2 : EqOn γ γ₂s (Ioo (t₁ + a₂) (t₁ + b₂)) := fun s hs ↦ by
    dsimp only [γ]
    split_ifs with h1'
    · exact hoverlap s ⟨max_lt h1'.1 hs.1, lt_min h1'.2 hs.2⟩
    · rfl
  let aU : ℝ := min a₁ (t₁ + a₂)
  let bU : ℝ := max b₁ (t₁ + b₂)
  have hunion : Ioo aU bU ⊆ Ioo a₁ b₁ ∪ Ioo (t₁ + a₂) (t₁ + b₂) := fun s hs ↦ by
    by_cases hle : s ≤ t₁
    · rcases lt_or_ge s a₁ with hlt | hge
      · right
        have ha2 : t₁ + a₂ < s := by
          have := hs.1
          simp only [aU] at this
          rcases min_cases a₁ (t₁ + a₂) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · linarith [hs.1]
          · linarith [hs.1]
        exact ⟨ha2, by linarith [h0₂.2]⟩
      · by_cases ha1 : a₁ < s
        · left; exact ⟨ha1, by linarith [ht₁.2]⟩
        · have hs_eq : s = a₁ := le_antisymm (not_lt.mp ha1) hge
          right
          have ha2 : t₁ + a₂ < s := by
            rcases min_cases a₁ (t₁ + a₂) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith [hs.1]
          exact ⟨ha2, by linarith [h0₂.2]⟩
    · push Not at hle
      by_cases hb1 : s < b₁
      · left; exact ⟨by linarith [ht₁.1], hb1⟩
      · right
        have hb2 : s < t₁ + b₂ := by
          rcases max_cases b₁ (t₁ + b₂) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> linarith [hs.2]
        exact ⟨by linarith [h0₂.1], hb2⟩
  refine ⟨γ, aU, bU, t₁ + t₂,
    ⟨lt_of_le_of_lt (min_le_left _ _) h0₁.1, lt_of_lt_of_le h0₁.2 (le_max_left _ _)⟩,
    ⟨lt_of_le_of_lt (min_le_right _ _) (by linarith [ht₂.1]),
      lt_of_lt_of_le (by linarith [ht₂.2]) (le_max_right _ _)⟩,
    ?_, ?_, ?_⟩
  · intro s hs
    rcases hunion hs with hs1 | hs2
    · have hev : γ =ᶠ[𝓝 s] γ₁ :=
        Filter.mem_of_superset (Ioo_mem_nhds hs1.1 hs1.2) hγ_on1
      rw [hγ_on1 hs1]
      exact ⟨(hγ₁ s hs1).1, (hγ₁ s hs1).2.congr_of_eventuallyEq hev⟩
    · have hev : γ =ᶠ[𝓝 s] γ₂s :=
        Filter.mem_of_superset (Ioo_mem_nhds hs2.1 hs2.2) hγ_on2
      rw [hγ_on2 hs2]
      exact ⟨(hγ₂s s hs2).1, (hγ₂s s hs2).2.congr_of_eventuallyEq hev⟩
  · rw [hγ_on1 h0₁]; exact hγ₁0
  · have hmem2 : t₁ + t₂ ∈ Ioo (t₁ + a₂) (t₁ + b₂) :=
      ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    rw [hγ_on2 hmem2]
    simpa [γ₂s] using hγ₂1

/-- Maximal-rank Rolle finiteness: on an open set `V ⊆ Fin (m' + 1) → ℝ`, if `m' + 1` pullback
1-forms of Rolle leaves have nonvanishing determinant everywhere on `V`, then every connected
component of the intersection of the first `m'` leaves meets the last leaf in at most one point.
-/
theorem subsingleton_inter_of_det_ne_zero {m' n : ℕ} {V : Set (Fin (m' + 1) → ℝ)}
    {Ψ : (Fin (m' + 1) → ℝ) → Fin n → ℝ}
    {U : Fin (m' + 1) → Set (Fin n → ℝ)}
    {a : Fin (m' + 1) → (Fin n → ℝ) → (Fin n → ℝ)}
    {L : Fin (m' + 1) → Set (Fin n → ℝ)}
    (hV : IsOpen V) (hΨ : ContDiffOn ℝ 2 Ψ V)
    (hU : ∀ j, IsOpen (U j)) (hmaps : ∀ j, MapsTo Ψ V (U j))
    (ha : ∀ j, ContDiffOn ℝ 1 (a j) (U j))
    (ha_nz : ∀ j, ∀ y ∈ U j, a j y ≠ 0)
    (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j))
    (hdet : ∀ u ∈ V, (Matrix.of fun (r c : Fin (m' + 1)) ↦ pullbackForm Ψ (a r) u c).det ≠ 0)
    {p₀ : Fin (m' + 1) → ℝ} :
    (connectedComponentIn {u ∈ V | ∀ j : Fin m', Ψ u ∈ L j.castSucc} p₀ ∩
      {u | Ψ u ∈ L (Fin.last m')}).Subsingleton := by
  let b : Fin (m' + 1) → (Fin (m' + 1) → ℝ) → (Fin (m' + 1) → ℝ) :=
    fun r ↦ pullbackForm Ψ (a r)
  have hb_cd : ∀ r, ContDiffOn ℝ 1 (b r) V := fun r ↦
    contDiffOn_pullbackForm hV hΨ (hU r) (ha r) (hmaps r)
  let A : (Fin (m' + 1) → ℝ) → Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ :=
    fun u ↦ Matrix.of fun r c ↦ b r u c
  let X : (Fin (m' + 1) → ℝ) → (Fin (m' + 1) → ℝ) :=
    fun u c ↦ (Matrix.adjugate (A u)) c (Fin.last m')
  have hX_cd : ContDiffOn ℝ 1 X V := by
    rw [contDiffOn_pi]
    intro c
    have hEq : (fun u ↦ X u c) = fun u ↦ ∑ σ : Equiv.Perm (Fin (m' + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : Fin (m' + 1),
          (if σ r = Fin.last m' then Pi.single c (1 : ℝ) r else b (σ r) u r) := by
      funext u
      simp only [X, Matrix.adjugate_apply, Matrix.det_apply]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      apply Finset.prod_congr rfl
      intro r _
      by_cases hr : σ r = Fin.last m'
      · simp [Matrix.updateRow_apply, hr]
      · simp [A, Matrix.updateRow_apply, hr]
    rw [hEq]
    refine ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun r _ ↦ ?_)
    by_cases hr : σ r = Fin.last m'
    · simpa [hr] using contDiffOn_const
    · simp only [hr, ↓reduceIte]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 1) ↦ ℝ)
        r).contDiff.comp_contDiffOn (hb_cd (σ r))
  have hAX_zero : ∀ u : Fin (m' + 1) → ℝ, ∀ r : Fin m',
      ∑ c : Fin (m' + 1), b r.castSucc u c * X u c = 0 := fun u r ↦ by
    have h := congrFun (congrFun (Matrix.mul_adjugate (A u)) r.castSucc) (Fin.last m')
    simpa [A, X, Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_ne_last] using h
  have hAX_last : ∀ u : Fin (m' + 1) → ℝ,
      ∑ c : Fin (m' + 1), b (Fin.last m') u c * X u c = (A u).det := fun u ↦ by
    have h := congrFun (congrFun (Matrix.mul_adjugate (A u)) (Fin.last m')) (Fin.last m')
    simpa [A, X, Matrix.mul_apply, Matrix.one_apply] using h
  let Z' : Set (Fin (m' + 1) → ℝ) := {u ∈ V | ∀ j : Fin m', Ψ u ∈ L j.castSucc}
  have horbit_Z' : ∀ {p q}, p ∈ Z' → OrbitRel V X p q → q ∈ Z' := by
    intro p q hpZ' ⟨γ, a₀, b₀, t₁, h0, ht₁, hγ, hγ0, hγ1⟩
    rw [← hγ1]
    refine ⟨(hγ t₁ ht₁).1, fun r ↦ ?_⟩
    have hγ_cd : ContDiffOn ℝ 1 γ (Ioo a₀ b₀) := by
      have hγ_diff : ∀ t ∈ Ioo a₀ b₀, DifferentiableAt ℝ γ t :=
        fun t ht ↦ (hγ t ht).2.differentiableAt
      have hγ_cont : ContinuousOn γ (Ioo a₀ b₀) :=
        fun t ht ↦ (hγ_diff t ht).continuousAt.continuousWithinAt
      have hXγ_cont : ContinuousOn (fun t ↦ X (γ t)) (Ioo a₀ b₀) :=
        hX_cd.continuousOn.comp hγ_cont fun t ht ↦ (hγ t ht).1
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioo a₀ b₀)]
      refine ⟨fun t ht ↦ (hγ_diff t ht).differentiableWithinAt, ?_⟩
      exact hXγ_cont.congr fun t ht ↦ by
        rw [derivWithin_of_isOpen isOpen_Ioo ht, (hγ t ht).2.deriv]
    have hβ_cd : ContDiffOn ℝ 1 (Ψ ∘ γ) (Ioo a₀ b₀) :=
      (hΨ.of_le (by norm_num)).comp hγ_cd fun t ht ↦ (hγ t ht).1
    have hβ_U : ∀ t ∈ Ioo a₀ b₀, (Ψ ∘ γ) t ∈ U r.castSucc :=
      fun t ht ↦ hmaps r.castSucc (hγ t ht).1
    have htang : ∀ t ∈ Ioo a₀ b₀,
        ∑ l : Fin n, a r.castSucc ((Ψ ∘ γ) t) l * deriv (fun s ↦ (Ψ ∘ γ) s l) t = 0 := by
      intro t ht
      have hγ_diff : DifferentiableAt ℝ γ t := (hγ t ht).2.differentiableAt
      have hΨ_diff : DifferentiableAt ℝ Ψ (γ t) :=
        ((hΨ.of_le (by norm_num)).contDiffAt (hV.mem_nhds (hγ t ht).1)).differentiableAt one_ne_zero
      simp only [Function.comp_apply]
      rw [← sum_pullbackForm_mul_deriv hγ_diff hΨ_diff]
      have hd_i : ∀ c : Fin (m' + 1), deriv (fun s ↦ γ s c) t = X (γ t) c := fun c ↦
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 1) ↦ ℝ)
          c).hasFDerivAt.comp_hasDerivAt t (hγ t ht).2).deriv
      simpa [b, hd_i] using hAX_zero (γ t) r
    have hall := (hL r.castSucc).mem_of_tangent_curve (hU r.castSucc) (ha r.castSucc)
      (ha_nz r.castSucc) hβ_cd hβ_U htang h0 (by simpa [hγ0] using hpZ'.2 r)
    exact hall t₁ ht₁
  -- Every orbit `O_p := {q ∈ Z' | OrbitRel V X p q}` is open in `Z'`
  have horbit_open : ∀ p ∈ Z', ∀ q ∈ Z', OrbitRel V X p q →
      ∃ W : Set (Fin (m' + 1) → ℝ), IsOpen W ∧ q ∈ W ∧ ∀ y ∈ Z' ∩ W, OrbitRel V X p y := by
    intro p _ q hqZ' hpq
    -- Local defining functions `F_r` (`r : Fin m'`) for `L_{r.castSucc}` near `Ψ q`
    have hloc : ∀ r : Fin m', ∃ Wr : Set (Fin n → ℝ), IsOpen Wr ∧ Wr ⊆ U r.castSucc ∧ Ψ q ∈ Wr ∧
        ∃ Fr : (Fin n → ℝ) → ℝ, ContDiffOn ℝ 1 Fr Wr ∧
          L r.castSucc ∩ Wr = {y ∈ Wr | Fr y = 0} ∧
          ∀ y ∈ L r.castSucc ∩ Wr, ∃ lam : ℝ, lam ≠ 0 ∧ HasFDerivAt Fr
            (lam • (∑ l : Fin n, a r.castSucc y l • ContinuousLinearMap.proj (R := ℝ) l)) y :=
      fun r ↦ (hL r.castSucc).2.2.2.1 (Ψ q) (hqZ'.2 r)
    choose Wr hWr_open hWrU hqWr Fr hFr_cd hLWr hFr_deriv using hloc
    have hlam : ∀ r : Fin m', ∃ lam : ℝ, lam ≠ 0 ∧ HasFDerivAt (Fr r)
        (lam • (∑ l : Fin n, a r.castSucc (Ψ q) l • ContinuousLinearMap.proj (R := ℝ) l)) (Ψ q) :=
      fun r ↦ hFr_deriv r (Ψ q) ⟨hqZ'.2 r, hqWr r⟩
    choose lam hlam_ne hFr_q using hlam
    let Φ : (Fin (m' + 1) → ℝ) → (Fin (m' + 1) → ℝ) := fun u ↦
      Fin.snoc (fun r : Fin m' ↦ Fr r (Ψ u)) (formCLM (b (Fin.last m') q) (u - q))
    let dΦ_mat : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ :=
      Matrix.of fun r c ↦
        Fin.lastCases (b (Fin.last m') q c) (fun r' ↦ lam r' * b r'.castSucc q c) r
    have hdet_dΦ : dΦ_mat.det ≠ 0 := by
      let D : Fin (m' + 1) → ℝ := Fin.lastCases 1 lam
      have hD_nz : ∀ r, D r ≠ 0 := fun r ↦ by
        refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · simp [D]
        · simpa [D] using hlam_ne r'
      have hmul : dΦ_mat = Matrix.diagonal D * A q := by
        ext r c
        refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · simp [dΦ_mat, D, A, Matrix.diagonal_mul]
        · simp [dΦ_mat, D, A, Matrix.diagonal_mul]
      rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hD_nz r) (hdet q hqZ'.1)
    let e : (Fin (m' + 1) → ℝ) ≃L[ℝ] (Fin (m' + 1) → ℝ) := by
      have hinv : IsUnit dΦ_mat.det := isUnit_iff_ne_zero.mpr hdet_dΦ
      let e_lin : (Fin (m' + 1) → ℝ) ≃ₗ[ℝ] (Fin (m' + 1) → ℝ) :=
        Matrix.toLin'OfInv (Matrix.nonsing_inv_mul dΦ_mat hinv)
          (Matrix.mul_nonsing_inv dΦ_mat hinv)
      exact e_lin.toContinuousLinearEquiv
    have hΨ_cd_q : ContDiffAt ℝ 1 Ψ q :=
      (hΨ.of_le (by norm_num)).contDiffAt (hV.mem_nhds hqZ'.1)
    have hΦ_cd : ContDiffAt ℝ 1 Φ q := by
      rw [contDiffAt_pi]
      intro r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simp only [Φ, Fin.snoc_last]
        exact (formCLM (b (Fin.last m') q)).contDiff.contDiffAt.comp q
          (contDiffAt_id.sub contDiffAt_const)
      · simp only [Φ, Fin.snoc_castSucc]
        exact ((hFr_cd r').contDiffAt ((hWr_open r').mem_nhds (hqWr r'))).comp q hΨ_cd_q
    have he_apply : ∀ v : Fin (m' + 1) → ℝ,
        (e : (Fin (m' + 1) → ℝ) →L[ℝ] (Fin (m' + 1) → ℝ)) v = dΦ_mat.mulVec v := fun _ ↦ rfl
    have hΦ_fd : HasFDerivAt Φ (e : (Fin (m' + 1) → ℝ) →L[ℝ] (Fin (m' + 1) → ℝ)) q := by
      have hpi : HasFDerivAt Φ (ContinuousLinearMap.pi fun r : Fin (m' + 1) ↦
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 1) ↦ ℝ) r).comp
            (e : (Fin (m' + 1) → ℝ) →L[ℝ] (Fin (m' + 1) → ℝ))) q := by
        rw [hasFDerivAt_pi]
        intro r
        refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · simp only [Fin.snoc_last]
          have hhd : HasFDerivAt (fun u ↦ formCLM (b (Fin.last m') q) (u - q))
              (formCLM (b (Fin.last m') q)) q := by
            have hc := (formCLM (b (Fin.last m') q)).hasFDerivAt.comp q
              ((hasFDerivAt_id q).sub_const q)
            rwa [ContinuousLinearMap.comp_id] at hc
          convert hhd using 1
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            he_apply, Matrix.mulVec, dotProduct, dΦ_mat, Matrix.of_apply,
            Fin.lastCases_last, formCLM_apply]
        · simp only [Fin.snoc_castSucc]
          have hhd := hasFDerivAt_comp_of_isRolleLeaf (hΨ_cd_q.differentiableAt one_ne_zero)
            (hFr_q r')
          convert hhd using 1
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
            he_apply, Matrix.mulVec, dotProduct, dΦ_mat, Matrix.of_apply,
            Fin.lastCases_castSucc, smul_apply, formCLM_apply, smul_eq_mul,
            Finset.mul_sum, b]
          apply Finset.sum_congr rfl; intro c _; ring
      convert hpi using 1
      ext v r; rfl
    have hΦ_strict := hΦ_cd.hasStrictFDerivAt hΦ_fd one_ne_zero
    have hleft := hΦ_strict.eventually_left_inverse
    obtain ⟨W₀, hW₀_sub, hW₀_open, hqW₀⟩ := mem_nhds_iff.mp
      (Filter.inter_mem hleft (Filter.inter_mem (hV.mem_nhds hqZ'.1)
        (Filter.iInter_mem.mpr fun r : Fin m' ↦
          hΨ_cd_q.continuousAt ((hWr_open r).mem_nhds (hqWr r)))))
    -- Take integral curve `α` of `X` through `q`
    obtain ⟨α, hα0, ε, hε, hαd⟩ :=
      (hX_cd.contDiffAt
        (hV.mem_nhds hqZ'.1)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    have hα_cont : ContinuousAt α 0 := (hαd 0 ⟨by linarith, by linarith⟩).continuousAt
    have hαW₀ : ∀ᶠ t in 𝓝 (0 : ℝ), α t ∈ W₀ := hα_cont (hα0 ▸ hW₀_open.mem_nhds hqW₀)
    obtain ⟨δ₁, hδ₁, hδ₁W₀⟩ := Metric.mem_nhds_iff.mp hαW₀
    let δ : ℝ := min ε δ₁ / 2
    have hδ : 0 < δ := by positivity
    have hα_Icc : ∀ t ∈ Icc (-δ) δ, α t ∈ W₀ ∧ HasDerivAt α (X (α t)) t := fun t ht ↦ by
      have hδ_ε : δ < ε := by
        dsimp only [δ]; linarith [min_le_left ε δ₁]
      have hδ_δ₁ : δ < δ₁ := by
        dsimp only [δ]; linarith [min_le_right ε δ₁]
      have htε : t ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htδ₁ : t ∈ Metric.ball (0 : ℝ) δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact ⟨hδ₁W₀ htδ₁, hαd t htε⟩
    let g : ℝ → ℝ := fun t ↦ formCLM (b (Fin.last m') q) (α t - q)
    have hg0 : g 0 = 0 := by simp [g, hα0]
    have hg_deriv0 : HasDerivAt g ((A q).det) 0 := by
      have hhd := (formCLM (b (Fin.last m') q)).hasFDerivAt.comp_hasDerivAt 0
        ((hαd 0 ⟨by linarith, by linarith⟩).sub_const q)
      have hval : formCLM (b (Fin.last m') q) (X (α 0)) = (A q).det := by
        rw [hα0, formCLM_apply]; exact hAX_last q
      exact hval ▸ hhd
    have hg_cont : ContinuousOn g (Icc (-δ) δ) := by
      have hα_cont_on : ContinuousOn α (Icc (-δ) δ) :=
        fun t ht ↦ (hα_Icc t ht).2.continuousAt.continuousWithinAt
      exact (formCLM (b (Fin.last m') q)).continuous.comp_continuousOn
        (hα_cont_on.sub continuousOn_const)
    -- Since `g'(0) = det(A q) ≠ 0`, `g` takes both strictly negative and strictly positive values
    have hex_sign : ∃ δ' ∈ Ioc (0 : ℝ) δ, (g (-δ') < 0 ∧ 0 < g δ') ∨ (g δ' < 0 ∧ 0 < g (-δ')) := by
      have hslope := hasDerivAt_iff_tendsto_slope.mp hg_deriv0
      have hd_ne : (A q).det ≠ 0 := hdet q hqZ'.1
      have hnhd : {y : ℝ | |y - (A q).det| < |(A q).det| / 2} ∈ 𝓝 ((A q).det) := by
        have : Metric.ball ((A q).det) (|(A q).det| / 2) ∈ 𝓝 ((A q).det) :=
          Metric.ball_mem_nhds _ (by positivity)
        simpa [Metric.ball, Real.dist_eq] using this
      obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hslope hnhd)
      let δ' : ℝ := min δ (r₀ / 2)
      have hδ'_pos : 0 < δ' := lt_min hδ (by linarith)
      have hδ'_le : δ' ≤ δ := min_le_left _ _
      have hδ'_lt : δ' < r₀ := lt_of_le_of_lt (min_le_right δ (r₀ / 2)) (by linarith)
      have hpos_m : δ' ∈ Metric.ball (0 : ℝ) r₀ ∩ {0}ᶜ :=
        ⟨(by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ'_pos]; exact hδ'_lt),
          hδ'_pos.ne'⟩
      have hneg_m : -δ' ∈ Metric.ball (0 : ℝ) r₀ ∩ {0}ᶜ :=
        ⟨(by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ'_pos]
             exact hδ'_lt),
          neg_ne_zero.mpr hδ'_pos.ne'⟩
      have hp1 := hr₀_sub hpos_m
      have hn1 := hr₀_sub hneg_m
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, slope_def_field, hg0, sub_zero] at hp1 hn1
      refine ⟨δ', ⟨hδ'_pos, hδ'_le⟩, ?_⟩
      rcases lt_or_gt_of_ne hd_ne with hneg | hpos
      · right
        have h1 : g δ' / δ' < (A q).det / 2 := by
          rw [abs_of_neg hneg] at hp1; linarith [(abs_lt.mp hp1).2]
        have h2 : g (-δ') / (-δ') < (A q).det / 2 := by
          rw [abs_of_neg hneg] at hn1; linarith [(abs_lt.mp hn1).2]
        have h3 : g δ' / δ' < 0 := by linarith
        have h4 : g (-δ') / (-δ') < 0 := by linarith
        have hg_pos_eq : g δ' = (g δ' / δ') * δ' := by field_simp [hδ'_pos.ne']
        have hg_neg_eq : g (-δ') = (g (-δ') / (-δ')) * (-δ') := by
          field_simp [neg_ne_zero.mpr hδ'_pos.ne']
        exact ⟨by nlinarith, by nlinarith⟩
      · left
        have h1 : (A q).det / 2 < g δ' / δ' := by
          rw [abs_of_pos hpos] at hp1; linarith [(abs_lt.mp hp1).1]
        have h2 : (A q).det / 2 < g (-δ') / (-δ') := by
          rw [abs_of_pos hpos] at hn1; linarith [(abs_lt.mp hn1).1]
        have h3 : 0 < g δ' / δ' := by linarith
        have h4 : 0 < g (-δ') / (-δ') := by linarith
        have hg_pos_eq : g δ' = (g δ' / δ') * δ' := by field_simp [hδ'_pos.ne']
        have hg_neg_eq : g (-δ') = (g (-δ') / (-δ')) * (-δ') := by
          field_simp [neg_ne_zero.mpr hδ'_pos.ne']
        exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨δ', ⟨hδ'_pos, hδ'_le⟩, hsigns⟩ := hex_sign
    let η : ℝ := min |g (-δ')| |g δ'|
    have hη_pos : 0 < η := by
      rcases hsigns with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact lt_min (abs_pos.mpr h1.ne) (abs_pos.mpr h2.ne')
      · exact lt_min (abs_pos.mpr h2.ne') (abs_pos.mpr h1.ne)
    let W : Set (Fin (m' + 1) → ℝ) :=
      W₀ ∩ {y | |formCLM (b (Fin.last m') q) (y - q)| < η}
    have hW_open : IsOpen W := hW₀_open.inter (isOpen_lt
      (((formCLM (b (Fin.last m') q)).continuous.comp
        (continuous_id.sub continuous_const)).abs) continuous_const)
    have hqW : q ∈ W := ⟨hqW₀, by simpa using hη_pos⟩
    refine ⟨W, hW_open, hqW, fun y ⟨hyZ', hyW⟩ ↦ ?_⟩
    let s : ℝ := formCLM (b (Fin.last m') q) (y - q)
    have hs_lt : |s| < η := hyW.2
    have hs_mem : ∃ t ∈ Icc (-δ') δ', g t = s := by
      have hg_sub : ContinuousOn g (Icc (-δ') δ') :=
        hg_cont.mono (Icc_subset_Icc (by linarith) hδ'_le)
      rcases hsigns with ⟨hneg, hpos⟩ | ⟨hneg, hpos⟩
      · have hs_in : s ∈ Icc (g (-δ')) (g δ') := by
          have h1 : η ≤ -g (-δ') := (min_le_left _ _).trans_eq (abs_of_neg hneg)
          have h2 : η ≤ g δ' := (min_le_right _ _).trans_eq (abs_of_pos hpos)
          exact ⟨by linarith [(abs_lt.mp hs_lt).1], by linarith [(abs_lt.mp hs_lt).2]⟩
        exact intermediate_value_Icc (by linarith) hg_sub hs_in
      · have hs_in : s ∈ Icc (g δ') (g (-δ')) := by
          have h1 : η ≤ g (-δ') := (min_le_left _ _).trans_eq (abs_of_pos hpos)
          have h2 : η ≤ -g δ' := (min_le_right _ _).trans_eq (abs_of_neg hneg)
          exact ⟨by linarith [(abs_lt.mp hs_lt).1], by linarith [(abs_lt.mp hs_lt).2]⟩
        exact intermediate_value_Icc' (by linarith) hg_sub hs_in
    obtain ⟨t, ht, hgt⟩ := hs_mem
    have hαt_orb : OrbitRel V X q (α t) := by
      have hδ_lt_min : δ < min ε δ₁ := by dsimp only [δ]; linarith [lt_min hε hδ₁]
      refine ⟨α, -min ε δ₁, min ε δ₁, t,
        ⟨by linarith [lt_min hε hδ₁], lt_min hε hδ₁⟩,
        ⟨by linarith [ht.1, hδ'_le], by linarith [ht.2, hδ'_le]⟩,
        fun τ hτ ↦ ?_, hα0, rfl⟩
      have hτδ₁ : τ ∈ Metric.ball (0 : ℝ) δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [hτ.1, min_le_right ε δ₁], by linarith [hτ.2, min_le_right ε δ₁]⟩
      have hτε : τ ∈ Ioo (0 - ε) (0 + ε) :=
        ⟨by linarith [hτ.1, min_le_left ε δ₁], by linarith [hτ.2, min_le_left ε δ₁]⟩
      exact ⟨(hW₀_sub (hδ₁W₀ hτδ₁)).2.1, hαd τ hτε⟩
    have hαt_Z' : α t ∈ Z' := horbit_Z' hqZ' hαt_orb
    have hαt_W₀ : α t ∈ W₀ := (hα_Icc t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    have hΦ_eq : Φ y = Φ (α t) := by
      ext r
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simp only [Φ, Fin.snoc_last]; exact hgt.symm
      · simp only [Φ, Fin.snoc_castSucc]
        have hyF : Fr r' (Ψ y) = 0 :=
          ((Set.ext_iff.mp (hLWr r') (Ψ y)).mp
            ⟨hyZ'.2 r', Set.mem_iInter.mp (hW₀_sub hyW.1).2.2 r'⟩).2
        have hαF : Fr r' (Ψ (α t)) = 0 :=
          ((Set.ext_iff.mp (hLWr r') (Ψ (α t))).mp
            ⟨hαt_Z'.2 r', Set.mem_iInter.mp (hW₀_sub hαt_W₀).2.2 r'⟩).2
        rw [hyF, hαF]
    have hy_eq : y = α t := by
      have h1 := (hW₀_sub hyW.1).1
      have h2 := (hW₀_sub hαt_W₀).1
      rw [← h1, ← h2, hΦ_eq]
    rw [hy_eq]
    exact orbitRel_trans hV hX_cd hpq hαt_orb
  -- Now prove subsingleton on `connectedComponentIn Z' p₀ ∩ {u | Ψ u ∈ L (Fin.last m')}`
  intro p hp q hq
  by_contra hne
  have hpZ' : p ∈ Z' := connectedComponentIn_subset Z' p₀ hp.1
  have hqZ' : q ∈ Z' := connectedComponentIn_subset Z' p₀ hq.1
  have hq_comp : q ∈ connectedComponentIn Z' p := by
    rw [← connectedComponentIn_eq hp.1]; exact hq.1
  -- Show `connectedComponentIn Z' p ⊆ {u ∈ Z' | OrbitRel V X p u}` via clopenness on the component
  have hpq : OrbitRel V X p q := by
    let Γ := connectedComponentIn Z' p
    have hΓ_sub : Γ ⊆ Z' := connectedComponentIn_subset Z' p
    let S : Set Γ := {x | OrbitRel V X p x.val}
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro ⟨x, hxΓ⟩ hpx
      obtain ⟨W, hW_open, hxW, hWsub⟩ := horbit_open p hpZ' x (hΓ_sub hxΓ) hpx
      exact Filter.mem_of_superset (continuous_subtypeVal.continuousAt (hW_open.mem_nhds hxW))
        fun y hyW ↦ hWsub y.val ⟨hΓ_sub y.property, hyW⟩
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      rintro ⟨x, hxΓ⟩ hxnot
      obtain ⟨W, hW_open, hxW, hWsub⟩ :=
        horbit_open x (hΓ_sub hxΓ) x (hΓ_sub hxΓ) (orbitRel_refl hV hX_cd (hΓ_sub hxΓ).1)
      refine Filter.mem_of_superset (continuous_subtypeVal.continuousAt (hW_open.mem_nhds hxW))
        fun y hyW hpy ↦ hxnot ?_
      exact orbitRel_trans hV hX_cd hpy (orbitRel_symm (hWsub y.val ⟨hΓ_sub y.property, hyW⟩))
    have hS_univ : S = univ :=
      eq_univ_of_isClopen_of_isPreconnected isPreconnected_connectedComponentIn hS_closed hS_open
        ⟨⟨p, mem_connectedComponentIn hpZ'⟩, orbitRel_refl hV hX_cd hpZ'.1⟩
    have : (⟨q, hq_comp⟩ : Γ) ∈ S := hS_univ ▸ trivial
    exact this
  obtain ⟨γ, a₀, b₀, t₁, h0, ht₁, hγ, hγ0, hγ1⟩ := hpq
  have ht₁_ne : t₁ ≠ 0 := by
    intro h0'; subst h0'; exact hne (hγ0.symm.trans hγ1)
  -- Rescale `γ1(s) = γ(t₁ * s)` on an open interval `Ioo c₀ d₀ ⊇ [0, 1]`
  have hγ_cd : ContDiffOn ℝ 1 γ (Ioo a₀ b₀) := by
    have hγ_diff : ∀ t ∈ Ioo a₀ b₀, DifferentiableAt ℝ γ t :=
      fun t ht ↦ (hγ t ht).2.differentiableAt
    have hγ_cont : ContinuousOn γ (Ioo a₀ b₀) :=
      fun t ht ↦ (hγ_diff t ht).continuousAt.continuousWithinAt
    have hXγ_cont : ContinuousOn (fun t ↦ X (γ t)) (Ioo a₀ b₀) :=
      hX_cd.continuousOn.comp hγ_cont fun t ht ↦ (hγ t ht).1
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioo a₀ b₀)]
    refine ⟨fun t ht ↦ (hγ_diff t ht).differentiableWithinAt, ?_⟩
    exact hXγ_cont.congr fun t ht ↦ by
      rw [derivWithin_of_isOpen isOpen_Ioo ht, (hγ t ht).2.deriv]
  let c₀ : ℝ := if 0 < t₁ then a₀ / t₁ else b₀ / t₁
  let d₀ : ℝ := if 0 < t₁ then b₀ / t₁ else a₀ / t₁
  have hc₀ : c₀ < 0 := by
    dsimp only [c₀]; split_ifs with hp'
    · exact div_neg_of_neg_of_pos h0.1 hp'
    · exact div_neg_of_pos_of_neg h0.2 (lt_of_le_of_ne (not_lt.mp hp') ht₁_ne)
  have hd₀ : 1 < d₀ := by
    dsimp only [d₀]; split_ifs with hp'
    · exact (one_lt_div hp').mpr ht₁.2
    · have hneg : t₁ < 0 := lt_of_le_of_ne (not_lt.mp hp') ht₁_ne
      rw [lt_div_iff_of_neg hneg]; linarith [ht₁.1]
  have hscale_maps : ∀ s ∈ Ioo c₀ d₀, t₁ * s ∈ Ioo a₀ b₀ := fun s hs ↦ by
    dsimp only [c₀, d₀] at hs
    split_ifs at hs with hp'
    · exact ⟨(div_lt_iff₀' hp').mp hs.1, (lt_div_iff₀' hp').mp hs.2⟩
    · have hneg : t₁ < 0 := lt_of_le_of_ne (not_lt.mp hp') ht₁_ne
      have h1 : t₁ * s < b₀ := by
        have := (div_lt_iff_of_neg hneg).mp hs.1; linarith
      have h2 : a₀ < t₁ * s := by
        have := (lt_div_iff_of_neg hneg).mp hs.2; linarith
      exact ⟨h2, h1⟩
  let γ1 : ℝ → Fin (m' + 1) → ℝ := fun s ↦ γ (t₁ * s)
  have hγ1_cd : ContDiffOn ℝ 1 γ1 (Ioo c₀ d₀) :=
    hγ_cd.comp (contDiff_const.mul contDiff_id).contDiffOn hscale_maps
  have hβ_cd : ContDiffOn ℝ 1 (Ψ ∘ γ1) (Ioo c₀ d₀) :=
    (hΨ.of_le (by norm_num)).comp hγ1_cd fun s hs ↦ (hγ _ (hscale_maps s hs)).1
  have hβ_U : ∀ s ∈ Ioo c₀ d₀, (Ψ ∘ γ1) s ∈ U (Fin.last m') :=
    fun s hs ↦ hmaps (Fin.last m') (hγ _ (hscale_maps s hs)).1
  obtain ⟨s, hsI, htang⟩ := (hL (Fin.last m')).exists_tangent_of_Ioo hc₀ hd₀ hβ_cd hβ_U
    (by simpa [Function.comp_apply, γ1, hγ0] using hp.2)
    (by simpa [Function.comp_apply, γ1, hγ1] using hq.2)
  have hs_cd : s ∈ Ioo c₀ d₀ := ⟨lt_trans hc₀ hsI.1, lt_trans hsI.2 hd₀⟩
  have hts := hscale_maps s hs_cd
  have hγ1_deriv : HasDerivAt γ1 (t₁ • X (γ (t₁ * s))) s := by
    have hmul : HasDerivAt (fun τ : ℝ ↦ t₁ * τ) t₁ s := by
      simpa using (hasDerivAt_id s).const_mul t₁
    simpa [γ1, Function.comp_def] using (hγ _ hts).2.scomp s hmul
  have hΨ_diff : DifferentiableAt ℝ Ψ (γ1 s) :=
    ((hΨ.of_le (by norm_num)).contDiffAt (hV.mem_nhds (hγ _ hts).1)).differentiableAt one_ne_zero
  simp only [Function.comp_apply] at htang
  rw [← sum_pullbackForm_mul_deriv hγ1_deriv.differentiableAt hΨ_diff] at htang
  have hd_i : ∀ c : Fin (m' + 1), deriv (fun τ ↦ γ1 τ c) s = t₁ * X (γ (t₁ * s)) c := fun c ↦ by
    have hhd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 1) ↦ ℝ)
      c).hasFDerivAt.comp_hasDerivAt s hγ1_deriv
    simpa [Function.comp_def, smul_eq_mul] using hhd.deriv
  have hval : ∑ c : Fin (m' + 1), b (Fin.last m') (γ1 s) c * deriv (fun τ ↦ γ1 τ c) s =
      t₁ * (A (γ (t₁ * s))).det := by
    simp_rw [hd_i, γ1]
    rw [← hAX_last (γ (t₁ * s)), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _; ring
  rw [hval] at htang
  exact mul_ne_zero ht₁_ne (hdet _ (hγ _ hts).1) htang

end Real
