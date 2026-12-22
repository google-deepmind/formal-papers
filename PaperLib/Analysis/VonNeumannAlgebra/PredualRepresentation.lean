module

public import PaperLib.Analysis.VonNeumannAlgebra.NormalTraceTomita
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Vector-Series Representation and Norm-Closedness of Von Neumann Algebra Preduals

This module develops the $\ell^2(\mathbb{N}, \mathcal{H})$ vector-series representation of
ultraweakly ($\sigma$-weakly) continuous bounded linear functionals on a concrete von Neumann
algebra $M \subseteq \mathcal{B}(\mathcal{H})$, establishes Sakai's predual-dual isometric
isomorphism $(M_*)^* \simeq_{\mathbb{C}} M$ on the submodule `M.predualSubmodule`, and proves
that `M.predualSubmodule` is norm-closed in `StrongDual ℂ M`.

## Main declarations

* `VonNeumannAlgebra.vectorSeriesFunctional`, `VonNeumannAlgebra.vectorSeriesFunctional_apply`,
  `VonNeumannAlgebra.norm_vectorSeriesFunctional_le`,
  `VonNeumannAlgebra.isUltraweakContinuousFunctional_vectorSeriesFunctional`: vector-series
  functionals $x \mapsto \sum_{n=0}^{\infty} \langle \eta_n, x \xi_n \rangle$ in `StrongDual ℂ M`,
  their operator-norm bound $\|\omega_{\xi,\eta}\| \le \|\xi\| \|\eta\|$, and ultraweak continuity.
* `VonNeumannAlgebra.rankOneVectorFunctional`, `VonNeumannAlgebra.rankOneVectorFunctional_apply`,
  `VonNeumannAlgebra.norm_rankOneVectorFunctional_le`,
  `VonNeumannAlgebra.isUltraweakContinuousFunctional_rankOneVectorFunctional`: rank-one vector
  functionals $x \mapsto \langle \eta, x \xi \rangle$ and their ultraweak continuity.
* `VonNeumannAlgebra.predualSubmodule`,
  `VonNeumannAlgebra.exists_vectorSeries_of_fin_ampliation_bound`,
  `VonNeumannAlgebra.exists_vectorSeries_of_mem_predualSubmodule`,
  `VonNeumannAlgebra.tendsto_sum_rankOneVectorFunctional_vectorSeriesFunctional`: the
  $\mathbb{C}$-submodule of ultraweakly continuous functionals, the finite $\ell^2$-ampliation
  representation theorem, and norm convergence of rank-one partial sums.
* `VonNeumannAlgebra.predualSubmoduleDualEquiv`,
  `VonNeumannAlgebra.predualSubmoduleDualEquiv_apply`,
  `VonNeumannAlgebra.predualSubmoduleDualEquiv_symm_apply`: Sakai's isometric isomorphism
  `StrongDual ℂ M.predualSubmodule ≃ₗᵢ[ℂ] M`.
* `VonNeumannAlgebra.isClosed_predualSubmodule`: norm-closedness of `M.predualSubmodule` in
  `StrongDual ℂ M`.

## References

* Eduard Emelyanov, Nazife Erkursun-Ozcan, Svetlana Gorokhova, *Collective order boundedness of
  sets of operators between ordered vector spaces*, arXiv:2410.17030 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology TauCeti
open scoped InnerProductSpace InnerProduct ComplexOrder ENNReal NNReal lp

namespace VonNeumannAlgebra

section PredualRepresentation

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. `ℓ²` Helpers, Vector-Series Functionals, and `ℓ²(ℕ, H)` Representation -/

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma lp_summable_norm_sq (u : lp (fun _ : ℕ ↦ H) 2) :
    Summable (fun n : ℕ ↦ ‖u n‖ ^ 2) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa [h2] using (lp.memℓp u).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma lp_norm_sq_eq_tsum (u : lp (fun _ : ℕ ↦ H) 2) :
    ‖u‖ ^ 2 = ∑' n : ℕ, ‖u n‖ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simpa [h2] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u

omit [CompleteSpace H] in
private lemma summable_inner_op (T : H →L[ℂ] H) (ξ η : lp (fun _ : ℕ ↦ H) 2) :
    Summable (fun n : ℕ ↦ ⟪η n, T (ξ n)⟫_ℂ) := by
  simpa [lp.ampliation_apply_apply] using lp.summable_inner (𝕜 := ℂ) η (lp.ampliation ℕ 2 T ξ)

private noncomputable def unitVec (u : H) : H :=
  by classical exact if u = 0 then 0 else (‖u‖⁻¹ : ℂ) • u

omit [CompleteSpace H] in
private lemma norm_unitVec_le_one (u : H) : ‖unitVec u‖ ≤ 1 := by
  classical
  dsimp [unitVec]
  split_ifs with hu
  · simp
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

omit [CompleteSpace H] in
private lemma inner_unitVec_self (u : H) : ⟪unitVec u, u⟫_ℂ = (‖u‖ : ℂ) := by
  classical
  dsimp [unitVec]
  split_ifs with hu
  · simp [hu]
  · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, starRingEnd_apply, star_inv₀,
      Complex.star_def, Complex.conj_ofReal, sq, ← mul_assoc]
    change ((‖u‖ : ℂ)⁻¹ * (‖u‖ : ℂ)) * (‖u‖ : ℂ) = (‖u‖ : ℂ)
    rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)), one_mul]

omit [CompleteSpace H] in
private lemma inner_unitVec_op_unitVec (T : H →L[ℂ] H) {u : H} (hu : u ≠ 0) :
    ⟪unitVec (T u), T (unitVec u)⟫_ℂ = ((‖u‖⁻¹ * ‖T u‖ : ℝ) : ℂ) := by
  classical
  have hu_eq : unitVec u = (‖u‖⁻¹ : ℂ) • u := by dsimp [unitVec]; simp [hu]
  rw [hu_eq, map_smul, inner_smul_right, inner_unitVec_self]
  push_cast; ring

/-- The bounded `ℂ`-linear functional `x ↦ ∑' n : ℕ, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ` on
`M : VonNeumannAlgebra H` induced by a pair `ξ η : lp (fun _ : ℕ ↦ H) 2`. -/
@[expose] noncomputable def vectorSeriesFunctional (M : VonNeumannAlgebra H)
    (ξ η : lp (fun _ : ℕ ↦ H) 2) : StrongDual ℂ M :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟪η, lp.ampliation ℕ 2 (x : H →L[ℂ] H) ξ⟫_ℂ
      map_add' := fun x y ↦ by
        have h : lp.ampliation ℕ 2 ((x + y : M) : H →L[ℂ] H) ξ =
            lp.ampliation ℕ 2 (x : H →L[ℂ] H) ξ + lp.ampliation ℕ 2 (y : H →L[ℂ] H) ξ := by
          ext n; simp [lp.ampliation_apply_apply]
        rw [h, inner_add_right]
      map_smul' := fun c x ↦ by
        have h : lp.ampliation ℕ 2 ((c • x : M) : H →L[ℂ] H) ξ =
            c • lp.ampliation ℕ 2 (x : H →L[ℂ] H) ξ := by
          ext n; simp [lp.ampliation_apply_apply]
        rw [h, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
    (‖ξ‖ * ‖η‖)
    fun x ↦ by
      calc ‖⟪η, lp.ampliation ℕ 2 (x : H →L[ℂ] H) ξ⟫_ℂ‖
          ≤ ‖η‖ * ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) ξ‖ := norm_inner_le_norm _ _
        _ ≤ ‖η‖ * (‖lp.ampliation ℕ 2 (x : H →L[ℂ] H)‖ * ‖ξ‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖η‖ * (‖(x : H →L[ℂ] H)‖ * ‖ξ‖) := by
            gcongr; exact lp.norm_ampliation_le _
        _ = ‖ξ‖ * ‖η‖ * ‖x‖ := by change ‖η‖ * (‖x‖ * ‖ξ‖) = _; ring

/-- Pointwise evaluation formula for `vectorSeriesFunctional`. -/
@[simp]
theorem vectorSeriesFunctional_apply (M : VonNeumannAlgebra H)
    (ξ η : lp (fun _ : ℕ ↦ H) 2) (x : M) :
    vectorSeriesFunctional M ξ η x = ∑' n : ℕ, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ := by
  change ⟪η, lp.ampliation ℕ 2 (x : H →L[ℂ] H) ξ⟫_ℂ = _
  rw [lp.inner_ampliation_apply]

/-- Operator-norm bound `‖vectorSeriesFunctional M ξ η‖ ≤ ‖ξ‖ * ‖η‖`. -/
theorem norm_vectorSeriesFunctional_le (M : VonNeumannAlgebra H)
    (ξ η : lp (fun _ : ℕ ↦ H) 2) :
    ‖vectorSeriesFunctional M ξ η‖ ≤ ‖ξ‖ * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Every vector-series functional `x ↦ ∑' n, ⟪η n, x (ξ n)⟫` is ultraweakly continuous on `M`. -/
theorem isUltraweakContinuousFunctional_vectorSeriesFunctional (M : VonNeumannAlgebra H)
    (ξ η : lp (fun _ : ℕ ↦ H) 2) :
    M.IsUltraweakContinuousFunctional (vectorSeriesFunctional M ξ η) :=
  (ContinuousLinearMapUltraweak.continuous_inner_ampliation_apply ξ η).comp
    Ultraweak.isInducing_toUltraweakCLM.continuous

/-- The rank-one vector functional `x ↦ ⟪η, (x : H →L[ℂ] H) ξ⟫_ℂ` on
`M : VonNeumannAlgebra H`. -/
@[expose] noncomputable def rankOneVectorFunctional (M : VonNeumannAlgebra H) (ξ η : H) :
    StrongDual ℂ M :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟪η, (x : H →L[ℂ] H) ξ⟫_ℂ
      map_add' := fun x y ↦ by
        change ⟪η, (x : H →L[ℂ] H) ξ + (y : H →L[ℂ] H) ξ⟫_ℂ = ⟪η, (x : H →L[ℂ] H) ξ⟫_ℂ + _
        rw [inner_add_right]
      map_smul' := fun c x ↦ by
        change ⟪η, c • (x : H →L[ℂ] H) ξ⟫_ℂ = c * ⟪η, (x : H →L[ℂ] H) ξ⟫_ℂ
        rw [inner_smul_right] }
    (‖ξ‖ * ‖η‖)
    fun x ↦ by
      calc ‖⟪η, (x : H →L[ℂ] H) ξ⟫_ℂ‖
          ≤ ‖η‖ * ‖(x : H →L[ℂ] H) ξ‖ := norm_inner_le_norm _ _
        _ ≤ ‖η‖ * (‖(x : H →L[ℂ] H)‖ * ‖ξ‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖ξ‖ * ‖η‖ * ‖x‖ := by change ‖η‖ * (‖x‖ * ‖ξ‖) = _; ring

/-- Pointwise evaluation formula for `rankOneVectorFunctional`. -/
@[simp]
theorem rankOneVectorFunctional_apply (M : VonNeumannAlgebra H) (ξ η : H) (x : M) :
    rankOneVectorFunctional M ξ η x = ⟪η, (x : H →L[ℂ] H) ξ⟫_ℂ := rfl

/-- Operator-norm bound `‖rankOneVectorFunctional M ξ η‖ ≤ ‖ξ‖ * ‖η‖`. -/
theorem norm_rankOneVectorFunctional_le (M : VonNeumannAlgebra H) (ξ η : H) :
    ‖rankOneVectorFunctional M ξ η‖ ≤ ‖ξ‖ * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma vectorSeriesFunctional_single_zero (M : VonNeumannAlgebra H) (u v : H) :
    by classical exact vectorSeriesFunctional M (lp.single 2 0 u) (lp.single 2 0 v) =
      rankOneVectorFunctional M u v := by
  classical
  ext x
  rw [vectorSeriesFunctional_apply, rankOneVectorFunctional_apply]
  have hs : ∀ n : ℕ, ⟪(lp.single 2 0 v : lp (fun _ : ℕ ↦ H) 2) n,
      (x : H →L[ℂ] H) ((lp.single 2 0 u : lp (fun _ : ℕ ↦ H) 2) n)⟫_ℂ =
      if n = 0 then ⟪v, (x : H →L[ℂ] H) u⟫_ℂ else 0 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      rw [lp.single_apply, lp.single_apply, Pi.single_eq_same, Pi.single_eq_same]; simp
    · rw [lp.single_apply, lp.single_apply, Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hn]
      simp [hn]
  simp_rw [hs]
  exact tsum_ite_eq 0 _

/-- Rank-one vector functionals are ultraweakly continuous on `M`. -/
theorem isUltraweakContinuousFunctional_rankOneVectorFunctional (M : VonNeumannAlgebra H)
    (ξ η : H) :
    M.IsUltraweakContinuousFunctional (rankOneVectorFunctional M ξ η) := by
  classical
  rw [← vectorSeriesFunctional_single_zero]
  exact isUltraweakContinuousFunctional_vectorSeriesFunctional M _ _

/-- The `ℂ`-submodule of ultraweakly continuous (normal) functionals in `StrongDual ℂ M`. -/
@[expose] def predualSubmodule (M : VonNeumannAlgebra H) : Submodule ℂ (StrongDual ℂ M) where
  carrier := { f : StrongDual ℂ M | M.IsUltraweakContinuousFunctional f }
  zero_mem' := continuous_const
  add_mem' hf hg := hf.add hg
  smul_mem' _ _ hf := continuous_const.mul hf

/-- Any `g : StrongDual ℂ M` dominated by a finite `ℓ²`-ampliation seminorm admits a single
`ℓ²(ℕ, H)` vector-series representation `g x = ∑' n, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ`. -/
theorem exists_vectorSeries_of_fin_ampliation_bound {M : VonNeumannAlgebra H}
    (g : StrongDual ℂ M) {m : ℕ} (hm : 0 < m) (ξ_vec : Fin m → lp (fun _ : ℕ ↦ H) 2)
    (B : ℝ)
    (hbound : ∀ x : M, ‖g x‖ ≤ B * ‖WithLp.toLp 2 fun i : Fin m ↦
      lp.ampliation ℕ 2 (x : H →L[ℂ] H) (ξ_vec i)‖) :
    ∃ ξ η : lp (fun _ : ℕ ↦ H) 2, ∀ x : M,
      g x = ∑' n : ℕ, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ := by
  let K := PiLp 2 (fun _ : Fin m ↦ lp (fun _ : ℕ ↦ H) 2)
  let Φ : M →ₗ[ℂ] K :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin m ↦
        lp.ampliation ℕ 2 (x : H →L[ℂ] H) (ξ_vec i)
      map_add' := fun x y ↦ by
        ext i n; rw [WithLp.ofLp_add]; simp [lp.ampliation_apply_apply]
      map_smul' := fun c x ↦ by
        ext i n; rw [WithLp.ofLp_smul]; simp [lp.ampliation_apply_apply] }
  let W : Submodule ℂ K := LinearMap.range Φ
  have hwell : ∀ x y : M, Φ x = Φ y → g x = g y := fun x y hxy ↦ by
    have h0 : Φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hb : ‖g (x - y)‖ ≤ B * ‖Φ (x - y)‖ := hbound (x - y)
    rw [h0, norm_zero, mul_zero] at hb
    have hgsub : g (x - y) = 0 := norm_le_zero_iff.mp hb
    rwa [map_sub, sub_eq_zero] at hgsub
  let ψ₀_lin : W →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ g (Classical.choose w.property)
      map_add' := fun w₁ w₂ ↦ by
        rw [← map_add]
        exact hwell _ _ ((Classical.choose_spec (w₁ + w₂).property).trans
          (by rw [map_add, Classical.choose_spec w₁.property, Classical.choose_spec w₂.property];
              rfl))
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply, ← map_smul]
        exact hwell _ _ ((Classical.choose_spec (c • w).property).trans
          (by rw [map_smul, Classical.choose_spec w.property]; rfl)) }
  have hψ₀_apply : ∀ x : M, ψ₀_lin ⟨Φ x, ⟨x, rfl⟩⟩ = g x := fun x ↦
    hwell _ x (Classical.choose_spec (⟨x, rfl⟩ : Φ x ∈ W))
  let ψ₀ : StrongDual ℂ W := ψ₀_lin.mkContinuous B fun w ↦ by
    obtain ⟨x, hx⟩ := w.property
    have hw : w = ⟨Φ x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
    rw [hw, hψ₀_apply]; exact hbound x
  obtain ⟨ψ, hψ_ext, -⟩ := exists_extension_norm_eq W ψ₀
  let η_vec : K := (InnerProductSpace.toDual ℂ K).symm ψ
  have : NeZero m := ⟨hm.ne'⟩
  let eqv : ℕ ≃ Fin m × ℕ := (Nat.divModEquiv m).trans (Equiv.prodComm ℕ (Fin m))
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hmem_pack : ∀ u : Fin m → lp (fun _ : ℕ ↦ H) 2,
      Memℓp (fun n : ℕ ↦ u (eqv n).1 (eqv n).2) 2 := fun u ↦ by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
    simp_rw [Real.rpow_two]
    refine (eqv.summable_iff (f := fun p : Fin m × ℕ ↦ ‖u p.1 p.2‖ ^ 2)).mpr ?_
    rw [summable_prod_of_nonneg fun _ ↦ sq_nonneg _]
    exact ⟨fun i ↦ lp_summable_norm_sq (u i), (hasSum_fintype _).summable⟩
  let ξ : lp (fun _ : ℕ ↦ H) 2 := ⟨fun n ↦ ξ_vec (eqv n).1 (eqv n).2, hmem_pack ξ_vec⟩
  let η : lp (fun _ : ℕ ↦ H) 2 := ⟨fun n ↦ η_vec (eqv n).1 (eqv n).2, hmem_pack η_vec⟩
  refine ⟨ξ, η, fun x ↦ ?_⟩
  have hg_inner : g x = ⟪η_vec, Φ x⟫_ℂ := by
    calc g x = ψ₀ ⟨Φ x, ⟨x, rfl⟩⟩ := (hψ₀_apply x).symm
      _ = ψ (Φ x) := (hψ_ext ⟨Φ x, ⟨x, rfl⟩⟩).symm
      _ = ⟪η_vec, Φ x⟫_ℂ := by dsimp [η_vec]; rw [InnerProductSpace.toDual_symm_apply]
  rw [hg_inner, PiLp.inner_apply]
  have hsumm_prod : Summable (fun p : Fin m × ℕ ↦
      ⟪η_vec p.1 p.2, (x : H →L[ℂ] H) (ξ_vec p.1 p.2)⟫_ℂ) :=
    (eqv.summable_iff (f := fun p : Fin m × ℕ ↦
      ⟪η_vec p.1 p.2, (x : H →L[ℂ] H) (ξ_vec p.1 p.2)⟫_ℂ)).mp
      (summable_inner_op (x : H →L[ℂ] H) ξ η)
  calc ∑ i : Fin m, ⟪η_vec i, Φ x i⟫_ℂ
      = ∑ i : Fin m, ∑' n : ℕ, ⟪η_vec i n, (x : H →L[ℂ] H) (ξ_vec i n)⟫_ℂ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ⟪η_vec i, lp.ampliation ℕ 2 (x : H →L[ℂ] H) (ξ_vec i)⟫_ℂ = _
        rw [lp.inner_ampliation_apply]
    _ = ∑' p : Fin m × ℕ, ⟪η_vec p.1 p.2, (x : H →L[ℂ] H) (ξ_vec p.1 p.2)⟫_ℂ := by
        rw [hsumm_prod.tsum_prod' fun i ↦ hsumm_prod.prod_factor i]
        exact (tsum_fintype _).symm
    _ = ∑' n : ℕ, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ :=
        (eqv.tsum_eq fun p : Fin m × ℕ ↦
          ⟪η_vec p.1 p.2, (x : H →L[ℂ] H) (ξ_vec p.1 p.2)⟫_ℂ).symm

/-- Every ultraweakly continuous functional `g ∈ M.predualSubmodule` admits a square-summable
`ℓ²(ℕ, H)` vector-series representation `g x = ∑' n, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ`. -/
theorem exists_vectorSeries_of_mem_predualSubmodule {M : VonNeumannAlgebra H}
    {g : StrongDual ℂ M} (hg : g ∈ M.predualSubmodule) :
    ∃ ξ η : lp (fun _ : ℕ ↦ H) 2, ∀ x : M,
      g x = ∑' n : ℕ, ⟪η n, (x : H →L[ℂ] H) (ξ n)⟫_ℂ := by
  let pg : Seminorm ℂ (Ultraweak M) :=
    { toFun := fun x ↦ ‖g x.toElem‖
      map_zero' := by change ‖g 0‖ = 0; simp
      add_le' := fun x y ↦ by
        change ‖g (x.toElem + y.toElem)‖ ≤ ‖g x.toElem‖ + ‖g y.toElem‖
        rw [map_add]; exact norm_add_le _ _
      neg' := fun x ↦ by change ‖g (-x.toElem)‖ = ‖g x.toElem‖; rw [map_neg, norm_neg]
      smul' := fun c x ↦ by
        change ‖g (c • x.toElem)‖ = ‖c‖ * ‖g x.toElem‖; rw [map_smul, norm_smul] }
  have hws : WithSeminorms (ContinuousLinearMapUltraweak.seminormFamily ℂ H H |>.comp
      (Ultraweak.toUltraweakCLM M)) :=
    Ultraweak.isInducing_toUltraweakCLM.withSeminorms ContinuousLinearMapUltraweak.withSeminorms
  obtain ⟨s₀, C₀, _, hbound₀⟩ := Seminorm.bound_of_continuous hws pg (continuous_norm.comp hg)
  classical
  let s := insert ((0 : lp (fun _ : ℕ ↦ H) 2), (0 : lp (fun _ : ℕ ↦ H) 2)) s₀
  have hm : 0 < s.card := Finset.card_pos.mpr (Finset.insert_nonempty _ _)
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let B : ℝ := (C₀ : ℝ) * (∑ i : Fin s.card, ‖(e i).val.2‖) + 1
  refine exists_vectorSeries_of_fin_ampliation_bound g hm (fun i ↦ (e i).val.1) B fun x ↦ ?_
  let Φx : PiLp 2 (fun _ : Fin s.card ↦ lp (fun _ : ℕ ↦ H) 2) :=
    WithLp.toLp 2 fun i : Fin s.card ↦ lp.ampliation ℕ 2 (x : H →L[ℂ] H) (e i).val.1
  have h2 : (s₀.sup (ContinuousLinearMapUltraweak.seminormFamily ℂ H H |>.comp
      (Ultraweak.toUltraweakCLM M))) (.ofElem x) ≤
      ∑ i : Fin s.card, ‖(e i).val.2‖ * ‖Φx‖ := by
    refine Seminorm.finset_sup_apply_le
      (Finset.sum_nonneg fun _ _ ↦ by positivity) fun p hp ↦ ?_
    let i : Fin s.card := e.symm ⟨p, Finset.mem_insert_of_mem hp⟩
    have hei : (e i).val = p := by simp [i]
    have hle_i : ‖Φx i‖ ≤ ‖Φx‖ := PiLp.norm_apply_le Φx i
    have hΦi : Φx i = lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.1 := by simp [Φx, hei]
    simp only [SeminormFamily.comp_apply, Seminorm.comp_apply,
      ContinuousLinearMapUltraweak.seminormFamily_apply,
      ContinuousLinearMapUltraweak.seminorm_apply, Ultraweak.toUltraweakCLM_apply]
    calc ‖⟪p.2, lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.1⟫_ℂ‖
        ≤ ‖p.2‖ * ‖lp.ampliation ℕ 2 (x : H →L[ℂ] H) p.1‖ := norm_inner_le_norm _ _
      _ = ‖(e i).val.2‖ * ‖Φx i‖ := by rw [hei, hΦi]
      _ ≤ ‖(e i).val.2‖ * ‖Φx‖ := mul_le_mul_of_nonneg_left hle_i (norm_nonneg _)
      _ ≤ ∑ j : Fin s.card, ‖(e j).val.2‖ * ‖Φx‖ :=
          Finset.single_le_sum (f := fun j : Fin s.card ↦ ‖(e j).val.2‖ * ‖Φx‖)
            (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  rw [← Finset.sum_mul] at h2
  calc ‖g x‖ ≤ (C₀ : ℝ) * ((∑ i : Fin s.card, ‖(e i).val.2‖) * ‖Φx‖) :=
        (hbound₀ (.ofElem x)).trans (mul_le_mul_of_nonneg_left h2 C₀.coe_nonneg)
    _ ≤ B * ‖Φx‖ := by dsimp [B]; nlinarith [norm_nonneg Φx]

/-- The finite rank-one partial sums `∑ n < N, rankOneVectorFunctional M (ξ n) (η n)` converge
in the operator norm of `StrongDual ℂ M` to `vectorSeriesFunctional M ξ η`. -/
theorem tendsto_sum_rankOneVectorFunctional_vectorSeriesFunctional (M : VonNeumannAlgebra H)
    (ξ η : lp (fun _ : ℕ ↦ H) 2) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, rankOneVectorFunctional M (ξ n) (η n))
      atTop (𝓝 (vectorSeriesFunctional M ξ η)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsumm_ξ := lp_summable_norm_sq ξ
  have hsumm_η := lp_summable_norm_sq η
  let δ : ℝ := ε / (‖η‖ + 1)
  have hδ : 0 < δ := by positivity
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖ξ (n + N)‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (∑' n : ℕ, ‖ξ n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖ξ n‖ ^ 2)
        atTop (𝓝 ((∑' n : ℕ, ‖ξ n‖ ^ 2) - ∑' n : ℕ, ‖ξ n‖ ^ 2)) :=
      tendsto_const_nhds.sub hsumm_ξ.hasSum.tendsto_sum_nat
    rw [sub_self] at h1
    refine h1.congr fun N ↦ ?_
    linarith [hsumm_ξ.sum_add_tsum_nat_add N]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (htail_lim.eventually (Iio_mem_nhds (sq_pos_of_pos hδ)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ δ * ‖η‖)
    fun x ↦ ?_).trans_lt ?_
  · have hdiff : (∑ n ∈ Finset.range N, rankOneVectorFunctional M (ξ n) (η n) -
        vectorSeriesFunctional M ξ η) x =
        -∑' n : ℕ, ⟪η (n + N), (x : H →L[ℂ] H) (ξ (n + N))⟫_ℂ := by
      rw [sub_apply, sum_apply]
      simp only [rankOneVectorFunctional_apply, vectorSeriesFunctional_apply]
      rw [← (summable_inner_op (x : H →L[ℂ] H) ξ η).sum_add_tsum_nat_add N]
      ring
    rw [hdiff, norm_neg]
    let ξ_tail : lp (fun _ : ℕ ↦ H) 2 :=
      ⟨fun n ↦ ξ (n + N), by
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
        simp_rw [Real.rpow_two]
        exact (summable_nat_add_iff N).mpr hsumm_ξ⟩
    let η_tail : lp (fun _ : ℕ ↦ H) 2 :=
      ⟨fun n ↦ η (n + N), by
        rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
        simp_rw [Real.rpow_two]
        exact (summable_nat_add_iff N).mpr hsumm_η⟩
    have hξ_tail_norm : ‖ξ_tail‖ ≤ δ := by
      have hlt : ‖ξ_tail‖ ^ 2 < δ ^ 2 := by rw [lp_norm_sq_eq_tsum]; exact hN₀ N hN
      nlinarith [norm_nonneg ξ_tail]
    have hη_tail_norm : ‖η_tail‖ ≤ ‖η‖ := by
      have hle : ‖η_tail‖ ^ 2 ≤ ‖η‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum η_tail, lp_norm_sq_eq_tsum η, ← hsumm_η.sum_add_tsum_nat_add N]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      nlinarith [norm_nonneg η_tail, norm_nonneg η]
    have htail_eq : ∑' n : ℕ, ⟪η (n + N), (x : H →L[ℂ] H) (ξ (n + N))⟫_ℂ =
        vectorSeriesFunctional M ξ_tail η_tail x :=
      (vectorSeriesFunctional_apply M ξ_tail η_tail x).symm
    rw [htail_eq]
    calc ‖vectorSeriesFunctional M ξ_tail η_tail x‖
        ≤ ‖vectorSeriesFunctional M ξ_tail η_tail‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖ξ_tail‖ * ‖η_tail‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (norm_vectorSeriesFunctional_le M ξ_tail η_tail)
            (norm_nonneg x)
      _ ≤ (δ * ‖η‖) * ‖x‖ := by gcongr
  · dsimp [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < ‖η‖ + 1)]
    nlinarith [norm_nonneg η]

/-! ### 2. Complex Sakai Duality on `M.predualSubmodule` and Norm-Closedness -/

private noncomputable def vectorFunctionalSub (M : VonNeumannAlgebra H) (ξ η : H) :
    M.predualSubmodule :=
  ⟨rankOneVectorFunctional M ξ η,
    isUltraweakContinuousFunctional_rankOneVectorFunctional M ξ η⟩

private noncomputable def predualSubmoduleDualToAlgebra (M : VonNeumannAlgebra H)
    (Φ : StrongDual ℂ M.predualSubmodule) : M :=
  let B_lin : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ :=
    { toFun := fun η ↦
        { toFun := fun ξ ↦ Φ (vectorFunctionalSub M ξ η)
          map_add' := fun ξ₁ ξ₂ ↦ by
            have h : vectorFunctionalSub M (ξ₁ + ξ₂) η =
                vectorFunctionalSub M ξ₁ η + vectorFunctionalSub M ξ₂ η := by
              ext x; change ⟪η, (x : H →L[ℂ] H) (ξ₁ + ξ₂)⟫_ℂ = _
              rw [map_add, inner_add_right]; rfl
            rw [h, map_add]
          map_smul' := fun c ξ ↦ by
            have h : vectorFunctionalSub M (c • ξ) η = c • vectorFunctionalSub M ξ η := by
              ext x; change ⟪η, (x : H →L[ℂ] H) (c • ξ)⟫_ℂ = _
              rw [map_smul, inner_smul_right]; rfl
            rw [h, map_smul, RingHom.id_apply] }
      map_add' := fun η₁ η₂ ↦ by
        ext ξ
        have h : vectorFunctionalSub M ξ (η₁ + η₂) =
            vectorFunctionalSub M ξ η₁ + vectorFunctionalSub M ξ η₂ := by
          ext x; change ⟪η₁ + η₂, (x : H →L[ℂ] H) ξ⟫_ℂ = _
          rw [inner_add_left]; rfl
        change Φ (vectorFunctionalSub M ξ (η₁ + η₂)) =
          Φ (vectorFunctionalSub M ξ η₁) + Φ (vectorFunctionalSub M ξ η₂)
        rw [h, map_add]
      map_smul' := fun c η ↦ by
        ext ξ
        have h : vectorFunctionalSub M ξ (c • η) = star c • vectorFunctionalSub M ξ η := by
          ext x; change ⟪c • η, (x : H →L[ℂ] H) ξ⟫_ℂ = _
          rw [inner_smul_left]; rfl
        change Φ (vectorFunctionalSub M ξ (c • η)) = star c * Φ (vectorFunctionalSub M ξ η)
        rw [h, map_smul, smul_eq_mul] }
  let B : H →L⋆[ℂ] StrongDual ℂ H :=
    B_lin.mkContinuous₂ ‖Φ‖ fun η ξ ↦ by
      calc ‖B_lin η ξ‖ ≤ ‖Φ‖ * ‖vectorFunctionalSub M ξ η‖ := Φ.le_opNorm _
        _ ≤ ‖Φ‖ * (‖ξ‖ * ‖η‖) :=
            mul_le_mul_of_nonneg_left (norm_rankOneVectorFunctional_le M ξ η) (norm_nonneg Φ)
        _ = ‖Φ‖ * ‖η‖ * ‖ξ‖ := by ring
  let T : H →L[ℂ] H := (InnerProductSpace.continuousLinearMapOfBilin B).adjoint
  have hT_inner : ∀ ξ η : H, ⟪η, T ξ⟫_ℂ = Φ (vectorFunctionalSub M ξ η) := fun ξ η ↦ by
    dsimp [T]
    rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]
    rfl
  have hT_mem : T ∈ M := by
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro b hb
    ext ξ
    refine ext_inner_left ℂ fun η ↦ ?_
    have hv_eq : vectorFunctionalSub M (b ξ) η = vectorFunctionalSub M ξ (b.adjoint η) := by
      ext x
      simp only [vectorFunctionalSub, rankOneVectorFunctional_apply]
      have hcomm : (x : H →L[ℂ] H) * b = b * (x : H →L[ℂ] H) :=
        (VonNeumannAlgebra.mem_commutant_iff.mp hb) (x : H →L[ℂ] H) x.property
      calc ⟪η, (x : H →L[ℂ] H) (b ξ)⟫_ℂ = ⟪η, ((x : H →L[ℂ] H) * b) ξ⟫_ℂ := rfl
        _ = ⟪η, (b * (x : H →L[ℂ] H)) ξ⟫_ℂ := by rw [hcomm]
        _ = ⟪η, b ((x : H →L[ℂ] H) ξ)⟫_ℂ := rfl
        _ = ⟪b.adjoint η, (x : H →L[ℂ] H) ξ⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left b ((x : H →L[ℂ] H) ξ) η).symm
    calc ⟪η, (b * T) ξ⟫_ℂ
        = ⟪η, b (T ξ)⟫_ℂ := rfl
      _ = ⟪b.adjoint η, T ξ⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left b (T ξ) η).symm
      _ = Φ (vectorFunctionalSub M ξ (b.adjoint η)) := hT_inner ξ _
      _ = Φ (vectorFunctionalSub M (b ξ) η) := by rw [← hv_eq]
      _ = ⟪η, T (b ξ)⟫_ℂ := (hT_inner (b ξ) η).symm
      _ = ⟪η, (T * b) ξ⟫_ℂ := rfl
  ⟨T, hT_mem⟩

private lemma predualSubmoduleDualToAlgebra_apply (M : VonNeumannAlgebra H)
    (Φ : StrongDual ℂ M.predualSubmodule) (f : M.predualSubmodule) :
    f.val (predualSubmoduleDualToAlgebra M Φ) = Φ f := by
  let a := predualSubmoduleDualToAlgebra M Φ
  have ha_vec : ∀ ξ η : H, Φ (vectorFunctionalSub M ξ η) = rankOneVectorFunctional M ξ η a :=
    fun ξ η ↦ by
      change Φ (vectorFunctionalSub M ξ η) = ⟪η, (a : H →L[ℂ] H) ξ⟫_ℂ
      dsimp [a, predualSubmoduleDualToAlgebra]
      rw [ContinuousLinearMap.adjoint_inner_right,
        InnerProductSpace.continuousLinearMapOfBilin_apply]
      rfl
  obtain ⟨ξ, η, hf_rep⟩ := exists_vectorSeries_of_mem_predualSubmodule f.property
  have hf_eq : f = ⟨vectorSeriesFunctional M ξ η,
      isUltraweakContinuousFunctional_vectorSeriesFunctional M ξ η⟩ := by
    ext x; rw [vectorSeriesFunctional_apply]; exact hf_rep x
  rw [hf_eq]
  let gN : ℕ → M.predualSubmodule := fun N ↦
    ∑ n ∈ Finset.range N, vectorFunctionalSub M (ξ n) (η n)
  have hgN_val : ∀ N : ℕ, (gN N).val =
      ∑ n ∈ Finset.range N, rankOneVectorFunctional M (ξ n) (η n) := fun N ↦ by
    simp [gN, vectorFunctionalSub]
  have hgN_tendsto : Tendsto gN atTop
      (𝓝 ⟨vectorSeriesFunctional M ξ η,
        isUltraweakContinuousFunctional_vectorSeriesFunctional M ξ η⟩) :=
    tendsto_subtype_rng.mpr
      ((tendsto_sum_rankOneVectorFunctional_vectorSeriesFunctional M ξ η).congr fun N ↦
        (hgN_val N).symm)
  have h1 : Tendsto (fun N ↦ Φ (gN N)) atTop
      (𝓝 (Φ ⟨vectorSeriesFunctional M ξ η,
        isUltraweakContinuousFunctional_vectorSeriesFunctional M ξ η⟩)) :=
    (Φ.continuous.tendsto _).comp hgN_tendsto
  have h2 : Tendsto (fun N ↦ Φ (gN N)) atTop (𝓝 (vectorSeriesFunctional M ξ η a)) := by
    have heq : ∀ N : ℕ, Φ (gN N) =
        (∑ n ∈ Finset.range N, rankOneVectorFunctional M (ξ n) (η n)) a := fun N ↦ by
      dsimp [gN]
      rw [map_sum, sum_apply]
      exact Finset.sum_congr rfl fun n _ ↦ ha_vec (ξ n) (η n)
    simp_rw [heq]
    exact ((ContinuousLinearMap.apply ℂ ℂ a).continuous.tendsto _).comp
      (tendsto_sum_rankOneVectorFunctional_vectorSeriesFunctional M ξ η)
  exact tendsto_nhds_unique h2 h1

private lemma norm_predualSubmoduleDualToAlgebra_eq (M : VonNeumannAlgebra H)
    (Φ : StrongDual ℂ M.predualSubmodule) :
    ‖predualSubmoduleDualToAlgebra M Φ‖ = ‖Φ‖ := by
  let a := predualSubmoduleDualToAlgebra M Φ
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun ξ ↦ ?_
    let η : H := unitVec ((a : H →L[ℂ] H) ξ)
    calc ‖(a : H →L[ℂ] H) ξ‖
        = ‖(‖(a : H →L[ℂ] H) ξ‖ : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      _ = ‖⟪η, (a : H →L[ℂ] H) ξ⟫_ℂ‖ := by rw [inner_unitVec_self]
      _ = ‖Φ (vectorFunctionalSub M ξ η)‖ := by rw [← predualSubmoduleDualToAlgebra_apply]; rfl
      _ ≤ ‖Φ‖ * ‖vectorFunctionalSub M ξ η‖ := Φ.le_opNorm _
      _ ≤ ‖Φ‖ * (‖ξ‖ * ‖η‖) :=
          mul_le_mul_of_nonneg_left (norm_rankOneVectorFunctional_le M ξ η) (norm_nonneg Φ)
      _ ≤ ‖Φ‖ * (‖ξ‖ * 1) := by gcongr; exact norm_unitVec_le_one _
      _ = ‖Φ‖ * ‖ξ‖ := by ring
  · refine Φ.opNorm_le_bound (norm_nonneg a) fun f ↦ ?_
    rw [← predualSubmoduleDualToAlgebra_apply M Φ f]
    exact (f.val.le_opNorm a).trans_eq (mul_comm _ _)

private noncomputable def algebraToPredualSubmoduleDual (M : VonNeumannAlgebra H) (a : M) :
    StrongDual ℂ M.predualSubmodule :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.val a
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ‖a‖
    fun f ↦ (f.val.le_opNorm a).trans_eq (mul_comm _ _)

/-- **Sakai's predual-dual isometric isomorphism** on `M.predualSubmodule`:
`StrongDual ℂ M.predualSubmodule ≃ₗᵢ[ℂ] M`, sending `Φ` to the unique `a : M` with
`∀ f : M.predualSubmodule, Φ f = f.1 a`. -/
noncomputable def predualSubmoduleDualEquiv (M : VonNeumannAlgebra H) :
    StrongDual ℂ M.predualSubmodule ≃ₗᵢ[ℂ] M where
  toFun := predualSubmoduleDualToAlgebra M
  invFun := algebraToPredualSubmoduleDual M
  left_inv Φ := ContinuousLinearMap.ext fun f ↦ predualSubmoduleDualToAlgebra_apply M Φ f
  right_inv a := Subtype.ext (ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦
    predualSubmoduleDualToAlgebra_apply M
      (algebraToPredualSubmoduleDual M a) (vectorFunctionalSub M ξ η))
  map_add' Φ Ψ := Subtype.ext (ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ by
    have h1 := predualSubmoduleDualToAlgebra_apply M (Φ + Ψ) (vectorFunctionalSub M ξ η)
    have h2 := predualSubmoduleDualToAlgebra_apply M Φ (vectorFunctionalSub M ξ η)
    have h3 := predualSubmoduleDualToAlgebra_apply M Ψ (vectorFunctionalSub M ξ η)
    have hadd : ((predualSubmoduleDualToAlgebra M Φ +
        predualSubmoduleDualToAlgebra M Ψ : M) : H →L[ℂ] H) =
        (predualSubmoduleDualToAlgebra M Φ : H →L[ℂ] H) +
          (predualSubmoduleDualToAlgebra M Ψ : H →L[ℂ] H) := rfl
    rw [hadd, add_apply, inner_add_right]
    change (vectorFunctionalSub M ξ η).val (predualSubmoduleDualToAlgebra M (Φ + Ψ)) =
      (vectorFunctionalSub M ξ η).val (predualSubmoduleDualToAlgebra M Φ) +
        (vectorFunctionalSub M ξ η).val (predualSubmoduleDualToAlgebra M Ψ)
    rw [h1, h2, h3]; rfl)
  map_smul' c Φ := Subtype.ext (ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ by
    have h1 := predualSubmoduleDualToAlgebra_apply M (c • Φ) (vectorFunctionalSub M ξ η)
    have h2 := predualSubmoduleDualToAlgebra_apply M Φ (vectorFunctionalSub M ξ η)
    have hsmul : ((c • predualSubmoduleDualToAlgebra M Φ : M) : H →L[ℂ] H) =
        c • (predualSubmoduleDualToAlgebra M Φ : H →L[ℂ] H) := rfl
    rw [RingHom.id_apply, hsmul, smul_apply, inner_smul_right]
    change (vectorFunctionalSub M ξ η).val (predualSubmoduleDualToAlgebra M (c • Φ)) =
      c * (vectorFunctionalSub M ξ η).val (predualSubmoduleDualToAlgebra M Φ)
    rw [h1, h2]; rfl)
  norm_map' Φ := norm_predualSubmoduleDualToAlgebra_eq M Φ

/-- Evaluation identity `f.1 (predualSubmoduleDualEquiv M Φ) = Φ f`. -/
@[simp]
theorem predualSubmoduleDualEquiv_apply (M : VonNeumannAlgebra H)
    (Φ : StrongDual ℂ M.predualSubmodule) (f : M.predualSubmodule) :
    f.val (predualSubmoduleDualEquiv M Φ) = Φ f :=
  predualSubmoduleDualToAlgebra_apply M Φ f

/-- Inverse evaluation identity `(predualSubmoduleDualEquiv M).symm a f = f.1 a`. -/
@[simp]
theorem predualSubmoduleDualEquiv_symm_apply (M : VonNeumannAlgebra H) (a : M)
    (f : M.predualSubmodule) :
    (predualSubmoduleDualEquiv M).symm a f = f.val a := by
  rw [← predualSubmoduleDualEquiv_apply M ((predualSubmoduleDualEquiv M).symm a) f,
    LinearIsometryEquiv.apply_symm_apply]

private noncomputable def interleaveEvenOdd (u₁ u₂ : lp (fun _ : ℕ ↦ H) 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : lp (fun _ : ℕ ↦ H) 2 :=
  ⟨fun n ↦ if n % 2 = 0 then (√a : ℂ) • u₁ (n / 2) else (√b : ℂ) • u₂ (n / 2), by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
    simp_rw [Real.rpow_two]
    have heven : HasSum (fun k : ℕ ↦ ‖if (2 * k) % 2 = 0 then (√a : ℂ) • u₁ ((2 * k) / 2)
        else (√b : ℂ) • u₂ ((2 * k) / 2)‖ ^ 2) (a * ∑' k : ℕ, ‖u₁ k‖ ^ 2) := by
      have hs : ∀ k : ℕ, ‖if (2 * k) % 2 = 0 then (√a : ℂ) • u₁ ((2 * k) / 2)
          else (√b : ℂ) • u₂ ((2 * k) / 2)‖ ^ 2 = a * ‖u₁ k‖ ^ 2 := fun k ↦ by
        simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2),
          norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt ha]
      simp_rw [hs, ← tsum_mul_left]; exact ((lp_summable_norm_sq u₁).mul_left a).hasSum
    have hodd : HasSum (fun k : ℕ ↦ ‖if (2 * k + 1) % 2 = 0 then (√a : ℂ) • u₁ ((2 * k + 1) / 2)
        else (√b : ℂ) • u₂ ((2 * k + 1) / 2)‖ ^ 2) (b * ∑' k : ℕ, ‖u₂ k‖ ^ 2) := by
      have hm : ∀ k : ℕ, (2 * k + 1) % 2 ≠ 0 := fun k ↦ by omega
      have hd : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k ↦ by omega
      have hs : ∀ k : ℕ, ‖if (2 * k + 1) % 2 = 0 then (√a : ℂ) • u₁ ((2 * k + 1) / 2)
          else (√b : ℂ) • u₂ ((2 * k + 1) / 2)‖ ^ 2 = b * ‖u₂ k‖ ^ 2 := fun k ↦ by
        simp only [hm k, ↓reduceIte, hd k, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hb]
      simp_rw [hs, ← tsum_mul_left]; exact ((lp_summable_norm_sq u₂).mul_left b).hasSum
    exact (heven.even_add_odd hodd).summable⟩

omit [CompleteSpace H] in
private lemma interleaveEvenOdd_apply (u₁ u₂ : lp (fun _ : ℕ ↦ H) 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    interleaveEvenOdd u₁ u₂ ha hb n =
      if n % 2 = 0 then (√a : ℂ) • u₁ (n / 2) else (√b : ℂ) • u₂ (n / 2) := rfl

omit [CompleteSpace H] in
private lemma norm_interleaveEvenOdd_le_one (u₁ u₂ : lp (fun _ : ℕ ↦ H) 2)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu₁ : ‖u₁‖ ≤ 1) (hu₂ : ‖u₂‖ ≤ 1) :
    ‖interleaveEvenOdd u₁ u₂ ha hb‖ ≤ 1 := by
  let u := interleaveEvenOdd u₁ u₂ ha hb
  have heven : HasSum (fun k : ℕ ↦ ‖u (2 * k)‖ ^ 2) (a * ‖u₁‖ ^ 2) := by
    have hs : ∀ k : ℕ, ‖u (2 * k)‖ ^ 2 = a * ‖u₁ k‖ ^ 2 := fun k ↦ by
      simp only [u, interleaveEvenOdd_apply, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ (by omega : 0 < 2), norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ha]
    simp_rw [hs, lp_norm_sq_eq_tsum u₁, ← tsum_mul_left]
    exact ((lp_summable_norm_sq u₁).mul_left a).hasSum
  have hodd : HasSum (fun k : ℕ ↦ ‖u (2 * k + 1)‖ ^ 2) (b * ‖u₂‖ ^ 2) := by
    have hm : ∀ k : ℕ, (2 * k + 1) % 2 ≠ 0 := fun k ↦ by omega
    have hd : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k ↦ by omega
    have hs : ∀ k : ℕ, ‖u (2 * k + 1)‖ ^ 2 = b * ‖u₂ k‖ ^ 2 := fun k ↦ by
      simp only [u, interleaveEvenOdd_apply, hm k, ↓reduceIte, hd k, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hb]
    simp_rw [hs, lp_norm_sq_eq_tsum u₂, ← tsum_mul_left]
    exact ((lp_summable_norm_sq u₂).mul_left b).hasSum
  have h1 : ‖u₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₁]
  have h2 : ‖u₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₂]
  have hsq : ‖u‖ ^ 2 ≤ 1 := by
    rw [lp_norm_sq_eq_tsum u, (heven.even_add_odd hodd).tsum_eq]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  nlinarith [norm_nonneg u]

private lemma vectorSeriesFunctional_interleaveEvenOdd (M : VonNeumannAlgebra H)
    (ξ₁ η₁ ξ₂ η₂ : lp (fun _ : ℕ ↦ H) 2) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    vectorSeriesFunctional M (interleaveEvenOdd ξ₁ ξ₂ ha hb) (interleaveEvenOdd η₁ η₂ ha hb) =
      (a : ℂ) • vectorSeriesFunctional M ξ₁ η₁ + (b : ℂ) • vectorSeriesFunctional M ξ₂ η₂ := by
  ext x
  simp only [vectorSeriesFunctional_apply, add_apply, smul_apply, smul_eq_mul]
  have heven : HasSum (fun k : ℕ ↦ ⟪interleaveEvenOdd η₁ η₂ ha hb (2 * k),
      (x : H →L[ℂ] H) (interleaveEvenOdd ξ₁ ξ₂ ha hb (2 * k))⟫_ℂ)
      ((a : ℂ) * ∑' k : ℕ, ⟪η₁ k, (x : H →L[ℂ] H) (ξ₁ k)⟫_ℂ) := by
    have hs : ∀ k : ℕ, ⟪interleaveEvenOdd η₁ η₂ ha hb (2 * k),
        (x : H →L[ℂ] H) (interleaveEvenOdd ξ₁ ξ₂ ha hb (2 * k))⟫_ℂ =
        (a : ℂ) * ⟪η₁ k, (x : H →L[ℂ] H) (ξ₁ k)⟫_ℂ := fun k ↦ by
      simp only [interleaveEvenOdd_apply, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ (by omega : 0 < 2), map_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      have hsq : (√a : ℂ) * (√a : ℂ) = (a : ℂ) := by exact_mod_cast Real.mul_self_sqrt ha
      calc (√a : ℂ) * ((√a : ℂ) * ⟪η₁ k, (x : H →L[ℂ] H) (ξ₁ k)⟫_ℂ)
          = ((√a : ℂ) * (√a : ℂ)) * ⟪η₁ k, (x : H →L[ℂ] H) (ξ₁ k)⟫_ℂ := by ring
        _ = (a : ℂ) * ⟪η₁ k, (x : H →L[ℂ] H) (ξ₁ k)⟫_ℂ := by rw [hsq]
    simp_rw [hs, ← tsum_mul_left]
    exact ((summable_inner_op (x : H →L[ℂ] H) ξ₁ η₁).mul_left (a : ℂ)).hasSum
  have hodd : HasSum (fun k : ℕ ↦ ⟪interleaveEvenOdd η₁ η₂ ha hb (2 * k + 1),
      (x : H →L[ℂ] H) (interleaveEvenOdd ξ₁ ξ₂ ha hb (2 * k + 1))⟫_ℂ)
      ((b : ℂ) * ∑' k : ℕ, ⟪η₂ k, (x : H →L[ℂ] H) (ξ₂ k)⟫_ℂ) := by
    have hm : ∀ k : ℕ, (2 * k + 1) % 2 ≠ 0 := fun k ↦ by omega
    have hd : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k ↦ by omega
    have hs : ∀ k : ℕ, ⟪interleaveEvenOdd η₁ η₂ ha hb (2 * k + 1),
        (x : H →L[ℂ] H) (interleaveEvenOdd ξ₁ ξ₂ ha hb (2 * k + 1))⟫_ℂ =
        (b : ℂ) * ⟪η₂ k, (x : H →L[ℂ] H) (ξ₂ k)⟫_ℂ := fun k ↦ by
      simp only [interleaveEvenOdd_apply, hm k, ↓reduceIte, hd k, map_smul, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal]
      have hsq : (√b : ℂ) * (√b : ℂ) = (b : ℂ) := by exact_mod_cast Real.mul_self_sqrt hb
      calc (√b : ℂ) * ((√b : ℂ) * ⟪η₂ k, (x : H →L[ℂ] H) (ξ₂ k)⟫_ℂ)
          = ((√b : ℂ) * (√b : ℂ)) * ⟪η₂ k, (x : H →L[ℂ] H) (ξ₂ k)⟫_ℂ := by ring
        _ = (b : ℂ) * ⟪η₂ k, (x : H →L[ℂ] H) (ξ₂ k)⟫_ℂ := by rw [hsq]
    simp_rw [hs, ← tsum_mul_left]
    exact ((summable_inner_op (x : H →L[ℂ] H) ξ₂ η₂).mul_left (b : ℂ)).hasSum
  exact (heven.even_add_odd hodd).tsum_eq

private lemma exists_vectorSeries_approx_of_norm_lt_one (M : VonNeumannAlgebra H)
    {f : M.predualSubmodule} (hf : ‖f‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ η : lp (fun _ : ℕ ↦ H) 2, ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧
      ‖f.val - vectorSeriesFunctional M ξ η‖ < ε := by
  let U₀ : Set M.predualSubmodule :=
    { g : M.predualSubmodule | ∃ ξ η : lp (fun _ : ℕ ↦ H) 2,
      ‖ξ‖ ≤ 1 ∧ ‖η‖ ≤ 1 ∧ g.val = vectorSeriesFunctional M ξ η }
  have hU₀_conv : Convex ℝ U₀ := by
    rintro g₁ ⟨ξ₁, η₁, hξ₁, hη₁, hg₁⟩ g₂ ⟨ξ₂, η₂, hξ₂, hη₂, hg₂⟩ a b ha hb hab
    refine ⟨interleaveEvenOdd ξ₁ ξ₂ ha hb, interleaveEvenOdd η₁ η₂ ha hb,
      norm_interleaveEvenOdd_le_one ξ₁ ξ₂ ha hb hab hξ₁ hξ₂,
      norm_interleaveEvenOdd_le_one η₁ η₂ ha hb hab hη₁ hη₂, ?_⟩
    ext x
    rw [vectorSeriesFunctional_interleaveEvenOdd]
    simp [hg₁, hg₂]
  have hf_clos : f ∈ closure U₀ := by
    by_contra hf_not
    obtain ⟨l, s, hlU, hlf⟩ :=
      geometric_hahn_banach_closed_point hU₀_conv.closure isClosed_closure hf_not
    have hs_pos : 0 < s := by
      simpa using hlU 0 (subset_closure ⟨0, 0, by simp, by simp, by ext x; simp⟩)
    let Φ : StrongDual ℂ M.predualSubmodule := l.extendRCLike
    let a : M := predualSubmoduleDualToAlgebra M Φ
    have hl_re : ∀ g : M.predualSubmodule, l g = (g.val a).re := fun g ↦ by
      rw [predualSubmoduleDualToAlgebra_apply M Φ g]
      exact (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) l g).symm
    have ha_norm : ‖(a : H →L[ℂ] H)‖ ≤ s := by
      refine ContinuousLinearMap.opNorm_le_bound _ hs_pos.le fun u ↦ ?_
      by_cases hu : u = 0
      · simp [hu]
      · classical
        have hω_mem : vectorFunctionalSub M (unitVec u) (unitVec ((a : H →L[ℂ] H) u)) ∈
            closure U₀ :=
          subset_closure ⟨lp.single 2 0 _, lp.single 2 0 _,
            by rw [lp.norm_single (by norm_num)]; exact norm_unitVec_le_one u,
            by rw [lp.norm_single (by norm_num)]; exact norm_unitVec_le_one _,
            (vectorSeriesFunctional_single_zero M _ _).symm⟩
        have hlω := hlU _ hω_mem
        rw [hl_re] at hlω
        change (⟪unitVec ((a : H →L[ℂ] H) u), (a : H →L[ℂ] H) (unitVec u)⟫_ℂ).re < s at hlω
        rw [inner_unitVec_op_unitVec (a : H →L[ℂ] H) hu, Complex.ofReal_re,
          inv_mul_lt_iff₀ (norm_pos_iff.mpr hu), mul_comm] at hlω
        exact hlω.le
    have hcontra : s < s := by
      calc s < l f := hlf
        _ = (f.val a).re := hl_re f
        _ ≤ ‖f.val a‖ := Complex.re_le_norm _
        _ ≤ ‖f‖ * ‖a‖ := f.val.le_opNorm a
        _ ≤ 1 * s := mul_le_mul hf.le ha_norm (norm_nonneg a) zero_le_one
        _ = s := one_mul s
    exact lt_irrefl s hcontra
  obtain ⟨g, ⟨ξ, η, hξ, hη, hg_eq⟩, hdist⟩ := Metric.mem_closure_iff.mp hf_clos ε hε
  rw [dist_eq_norm] at hdist
  exact ⟨ξ, η, hξ, hη, by simpa [hg_eq] using hdist⟩

private lemma exists_vectorSeries_approx_of_mem_closure (M : VonNeumannAlgebra H)
    {w : StrongDual ℂ M} (hw : w ∈ closure (M.predualSubmodule : Set (StrongDual ℂ M)))
    {r : ℝ} (hr : 0 < r) :
    ∃ ξ η : lp (fun _ : ℕ ↦ H) 2,
      ‖ξ‖ ^ 2 ≤ ‖w‖ + r ∧ ‖η‖ ^ 2 ≤ ‖w‖ + r ∧ ‖w - vectorSeriesFunctional M ξ η‖ < r := by
  obtain ⟨v, hv_mem, hdist_wv⟩ := Metric.mem_closure_iff.mp hw (r / 2) (by positivity)
  rw [dist_eq_norm] at hdist_wv
  let R : ℝ := ‖v‖ + r / 2
  have hR : 0 < R := by positivity
  let v_scaled : M.predualSubmodule := (R⁻¹ : ℂ) • (⟨v, hv_mem⟩ : M.predualSubmodule)
  have hv_scaled_norm : ‖v_scaled‖ < 1 := by
    dsimp [v_scaled]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le,
      inv_mul_lt_iff₀ hR, mul_one]
    change ‖v‖ < ‖v‖ + r / 2
    linarith
  obtain ⟨ξ₀, η₀, hξ₀, hη₀, happrox₀⟩ :=
    exists_vectorSeries_approx_of_norm_lt_one M hv_scaled_norm (by positivity : 0 < r / (2 * R))
  let ξ : lp (fun _ : ℕ ↦ H) 2 := (√R : ℂ) • ξ₀
  let η : lp (fun _ : ℕ ↦ H) 2 := (√R : ℂ) • η₀
  have hv_le : ‖v‖ ≤ ‖w‖ + r / 2 := by
    calc ‖v‖ = ‖w + (v - w)‖ := by rw [add_sub_cancel]
      _ ≤ ‖w‖ + ‖v - w‖ := norm_add_le _ _
      _ ≤ ‖w‖ + ‖w - v‖ := by rw [norm_sub_rev]
      _ ≤ ‖w‖ + r / 2 := by linarith
  have hscale_norm : ∀ u₀ : lp (fun _ : ℕ ↦ H) 2, ‖u₀‖ ≤ 1 →
      ‖((√R : ℂ) • u₀)‖ ^ 2 ≤ ‖w‖ + r := fun u₀ hu₀ ↦ by
    have hu₀_sq : ‖u₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₀]
    have h1 : ‖((√R : ℂ) • u₀)‖ ^ 2 ≤ R := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt hR.le]
      nlinarith [mul_le_mul_of_nonneg_left hu₀_sq hR.le]
    exact h1.trans (by dsimp [R]; linarith)
  have hscale_eq : (R : ℂ) • (v_scaled.val - vectorSeriesFunctional M ξ₀ η₀) =
      v - vectorSeriesFunctional M ξ η := by
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hvs : (R : ℂ) • v_scaled.val = v := by
      change (R : ℂ) • ((R⁻¹ : ℂ) • v) = v
      rw [smul_smul, mul_inv_cancel₀ hRc, one_smul]
    have hvec : (R : ℂ) • vectorSeriesFunctional M ξ₀ η₀ = vectorSeriesFunctional M ξ η := by
      ext x
      simp only [vectorSeriesFunctional_apply, smul_apply, smul_eq_mul, ξ, η,
        map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hsqrt : (√R : ℂ) * (√R : ℂ) = (R : ℂ) := by exact_mod_cast Real.mul_self_sqrt hR.le
      calc (R : ℂ) * ⟪η₀ n, (x : H →L[ℂ] H) (ξ₀ n)⟫_ℂ
          = ((√R : ℂ) * (√R : ℂ)) * ⟪η₀ n, (x : H →L[ℂ] H) (ξ₀ n)⟫_ℂ := by rw [hsqrt]
        _ = (√R : ℂ) * ((√R : ℂ) * ⟪η₀ n, (x : H →L[ℂ] H) (ξ₀ n)⟫_ℂ) := by ring
    rw [smul_sub, hvs, hvec]
  have happrox_v : ‖v - vectorSeriesFunctional M ξ η‖ < r / 2 := by
    rw [← hscale_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    calc R * ‖v_scaled.val - vectorSeriesFunctional M ξ₀ η₀‖
        < R * (r / (2 * R)) := mul_lt_mul_of_pos_left happrox₀ hR
      _ = r / 2 := by field_simp [hR.ne']
  refine ⟨ξ, η, hscale_norm ξ₀ hξ₀, hscale_norm η₀ hη₀, ?_⟩
  calc ‖w - vectorSeriesFunctional M ξ η‖
      = ‖(w - v) + (v - vectorSeriesFunctional M ξ η)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖w - v‖ + ‖v - vectorSeriesFunctional M ξ η‖ := norm_add_le _ _
    _ < r := by linarith

private noncomputable def packNatPairs (u : ℕ → lp (fun _ : ℕ ↦ H) 2)
    (hu : Summable (fun n : ℕ ↦ ‖u n‖ ^ 2)) : lp (fun _ : ℕ ↦ H) 2 :=
  ⟨fun k ↦ u (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2, by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
    simp_rw [Real.rpow_two]
    refine (Nat.pairEquiv.symm.summable_iff (f := fun p : ℕ × ℕ ↦ ‖u p.1 p.2‖ ^ 2)).mpr ?_
    rw [summable_prod_of_nonneg fun _ ↦ sq_nonneg _]
    refine ⟨fun n ↦ lp_summable_norm_sq (u n), ?_⟩
    have htsum : (fun n : ℕ ↦ ∑' m : ℕ, ‖u n m‖ ^ 2) = fun n : ℕ ↦ ‖u n‖ ^ 2 := by
      ext n; exact (lp_norm_sq_eq_tsum (u n)).symm
    rwa [htsum]⟩

private lemma vectorSeriesFunctional_packNatPairs (M : VonNeumannAlgebra H)
    (u v : ℕ → lp (fun _ : ℕ ↦ H) 2)
    (hu : Summable (fun n : ℕ ↦ ‖u n‖ ^ 2)) (hv : Summable (fun n : ℕ ↦ ‖v n‖ ^ 2)) (x : M) :
    vectorSeriesFunctional M (packNatPairs u hu) (packNatPairs v hv) x =
      ∑' n : ℕ, vectorSeriesFunctional M (u n) (v n) x := by
  rw [vectorSeriesFunctional_apply]
  have hsumm_prod : Summable (fun p : ℕ × ℕ ↦ ⟪v p.1 p.2, (x : H →L[ℂ] H) (u p.1 p.2)⟫_ℂ) :=
    (Nat.pairEquiv.symm.summable_iff (f := fun p : ℕ × ℕ ↦
      ⟪v p.1 p.2, (x : H →L[ℂ] H) (u p.1 p.2)⟫_ℂ)).mp
      (summable_inner_op (x : H →L[ℂ] H) (packNatPairs u hu) (packNatPairs v hv))
  have h1 := Nat.pairEquiv.symm.tsum_eq
    (fun p : ℕ × ℕ ↦ ⟪v p.1 p.2, (x : H →L[ℂ] H) (u p.1 p.2)⟫_ℂ)
  rw [hsumm_prod.tsum_prod' fun n ↦ hsumm_prod.prod_factor n] at h1
  simpa [packNatPairs, vectorSeriesFunctional_apply] using h1

/-- `predualSubmodule M` is norm-closed in `StrongDual ℂ M`. -/
theorem isClosed_predualSubmodule (M : VonNeumannAlgebra H) :
    IsClosed (M.predualSubmodule : Set (StrongDual ℂ M)) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  have hstep : ∀ (n : ℕ) (s : StrongDual ℂ M), s ∈ M.predualSubmodule →
      ∃ ξ η : lp (fun _ : ℕ ↦ H) 2,
        ‖ξ‖ ^ 2 ≤ ‖f - s‖ + (2 : ℝ) ^ (-(n + 1 : ℤ)) ∧
        ‖η‖ ^ 2 ≤ ‖f - s‖ + (2 : ℝ) ^ (-(n + 1 : ℤ)) ∧
        ‖(f - s) - vectorSeriesFunctional M ξ η‖ < (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
    intro n s hs
    have hmem : f - s ∈ closure (M.predualSubmodule : Set (StrongDual ℂ M)) := by
      rw [Metric.mem_closure_iff] at hf ⊢
      intro ε hε
      obtain ⟨v, hv, hdist⟩ := hf ε hε
      exact ⟨v - s, M.predualSubmodule.sub_mem hv hs,
        by simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hdist⟩
    exact exists_vectorSeries_approx_of_mem_closure M hmem (by positivity)
  let P : ℕ → M.predualSubmodule × lp (fun _ : ℕ ↦ H) 2 × lp (fun _ : ℕ ↦ H) 2 :=
    Nat.rec
      (let h0 := hstep 0 0 M.predualSubmodule.zero_mem
       let ξ0 := Classical.choose h0
       let η0 := Classical.choose (Classical.choose_spec h0)
       (⟨vectorSeriesFunctional M ξ0 η0,
          isUltraweakContinuousFunctional_vectorSeriesFunctional M ξ0 η0⟩, ξ0, η0))
      (fun n prev ↦
        let hn := hstep (n + 1) prev.1.val prev.1.property
        let ξn := Classical.choose hn
        let ηn := Classical.choose (Classical.choose_spec hn)
        (prev.1 + ⟨vectorSeriesFunctional M ξn ηn,
          isUltraweakContinuousFunctional_vectorSeriesFunctional M ξn ηn⟩, ξn, ηn))
  have hP_approx : ∀ n : ℕ, ‖f - (P n).1.val‖ < (2 : ℝ) ^ (-(n + 1 : ℤ)) := fun n ↦ by
    induction n with
    | zero =>
      simpa [P] using (Classical.choose_spec (Classical.choose_spec
        (hstep 0 0 M.predualSubmodule.zero_mem))).2.2
    | succ n _ =>
      have hspec := (Classical.choose_spec (Classical.choose_spec
        (hstep (n + 1) (P n).1.val (P n).1.property))).2.2
      have heq : f - (P (n + 1)).1.val = (f - (P n).1.val) -
          vectorSeriesFunctional M (P (n + 1)).2.1 (P (n + 1)).2.2 := by
        change f - ((P n).1.val + vectorSeriesFunctional M (P (n + 1)).2.1 (P (n + 1)).2.2) = _
        rw [sub_add_eq_sub_sub]
      rw [heq]; exact hspec
  have hpow_step : ∀ n : ℕ, (2 : ℝ) ^ (-(n + 1 : ℤ)) = 2 * (2 : ℝ) ^ (-(n + 2 : ℤ)) := fun n ↦ by
    have : (-(n + 1 : ℤ)) = (-(n + 2 : ℤ)) + 1 := by omega
    rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  have hsumm_geom : Summable (fun n : ℕ ↦ 3 * (2 : ℝ) ^ (-(n + 2 : ℤ))) := by
    have heq : (fun n : ℕ ↦ 3 * (2 : ℝ) ^ (-(n + 2 : ℤ))) =
        fun n : ℕ ↦ (3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) := by
      ext n
      have hpow : (2 : ℝ) ^ (-(n + 2 : ℤ)) = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) := by
        have : (-(n + 2 : ℤ)) = (-2 : ℤ) + (-(n : ℤ)) := by omega
        rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_neg, zpow_natCast,
          one_div, one_div, inv_pow]
        norm_num
      rw [hpow]; ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsumm_ξ : Summable (fun n : ℕ ↦ ‖(P n).2.1‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsumm_geom
    have hspec := (Classical.choose_spec (Classical.choose_spec
      (hstep (n + 1) (P n).1.val (P n).1.property))).1
    have hprev := (hP_approx n).le; have hp := hpow_step n
    have hexp : (-((n + 1 : ℕ) + 1 : ℤ)) = -(n + 2 : ℤ) := by omega
    change ‖(P (n + 1)).2.1‖ ^ 2 ≤ ‖f - (P n).1.val‖ + (2 : ℝ) ^ (-((n + 1 : ℕ) + 1 : ℤ)) at hspec
    rw [hexp] at hspec; linarith
  have hsumm_η : Summable (fun n : ℕ ↦ ‖(P n).2.2‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsumm_geom
    have hspec := (Classical.choose_spec (Classical.choose_spec
      (hstep (n + 1) (P n).1.val (P n).1.property))).2.1
    have hprev := (hP_approx n).le; have hp := hpow_step n
    have hexp : (-((n + 1 : ℕ) + 1 : ℤ)) = -(n + 2 : ℤ) := by omega
    change ‖(P (n + 1)).2.2‖ ^ 2 ≤ ‖f - (P n).1.val‖ + (2 : ℝ) ^ (-((n + 1 : ℕ) + 1 : ℤ)) at hspec
    rw [hexp] at hspec; linarith
  let ξ := packNatPairs (fun n ↦ (P n).2.1) hsumm_ξ
  let η := packNatPairs (fun n ↦ (P n).2.2) hsumm_η
  have hf_eq : f = vectorSeriesFunctional M ξ η := by
    ext x
    rw [vectorSeriesFunctional_packNatPairs]
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1),
        vectorSeriesFunctional M (P n).2.1 (P n).2.2 = (P N).1.val := fun N ↦ by
      induction N with
      | zero => simp [P]
      | succ n ih => rw [Finset.sum_range_succ, ih]; rfl
    have hsumm_prod_norm : Summable (fun n : ℕ ↦ ‖(P n).2.1‖ * ‖(P n).2.2‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ by nlinarith [sq_nonneg (‖(P n).2.1‖ - ‖(P n).2.2‖)])
        (hsumm_ξ.add hsumm_η)
    have hsumm_outer : Summable (fun n : ℕ ↦
        vectorSeriesFunctional M (P n).2.1 (P n).2.2 x) :=
      Summable.of_norm_bounded (g := fun n ↦ ‖(P n).2.1‖ * ‖(P n).2.2‖ * ‖x‖)
        (hsumm_prod_norm.mul_right ‖x‖)
        fun n ↦ (vectorSeriesFunctional M (P n).2.1 (P n).2.2 |>.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (norm_vectorSeriesFunctional_le M _ _) (norm_nonneg x))
    have hlim1 : Tendsto (fun N : ℕ ↦ (P N).1.val x) atTop
        (𝓝 (∑' n : ℕ, vectorSeriesFunctional M (P n).2.1 (P n).2.2 x)) :=
      ((hsumm_outer.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).congr
        fun N ↦ by rw [← hpart N, sum_apply]; rfl
    have hlim2 : Tendsto (fun N : ℕ ↦ (P N).1.val x) atTop (𝓝 (f x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun N : ℕ ↦ (2 : ℝ) ^ (-(N + 1 : ℤ)) * ‖x‖)
        (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
      · calc ‖(P N).1.val x - f x‖ = ‖(f - (P N).1.val) x‖ := by rw [norm_sub_rev]; rfl
          _ ≤ ‖f - (P N).1.val‖ * ‖x‖ := (f - (P N).1.val).le_opNorm x
          _ ≤ (2 : ℝ) ^ (-(N + 1 : ℤ)) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (hP_approx N).le (norm_nonneg x)
      · have hgeom : Tendsto (fun N : ℕ ↦ ((1 / 2 : ℝ) ^ N) * ((1 / 2 : ℝ) * ‖x‖)) atTop
            (𝓝 (0 * ((1 / 2 : ℝ) * ‖x‖))) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
        rw [zero_mul] at hgeom
        refine hgeom.congr fun N ↦ ?_
        have hpow : (2 : ℝ) ^ (-(N + 1 : ℤ)) = ((1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) := by
          have : (-(N + 1 : ℤ)) = (-(N : ℤ)) + (-1 : ℤ) := by omega
          rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, one_div, inv_pow]
          norm_num
        rw [hpow]; ring
    exact tendsto_nhds_unique hlim2 hlim1
  change M.IsUltraweakContinuousFunctional f
  rw [hf_eq]
  exact isUltraweakContinuousFunctional_vectorSeriesFunctional M ξ η

end PredualRepresentation

end VonNeumannAlgebra
