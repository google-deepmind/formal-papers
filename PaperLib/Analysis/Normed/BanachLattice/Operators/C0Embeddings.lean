module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import PaperLib.Analysis.Normed.BanachLattice.Operators.OrderWeaklyCompact
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import PaperLib.Analysis.Normed.BanachLattice.Operators.Disjointness
import PaperLib.Analysis.Normed.BanachLattice.Operators.Duality
import PaperLib.Analysis.Normed.BanachLattice.Operators.GelfandPhillips
import PaperLib.Analysis.Normed.BanachLattice.Operators.PhillipsLemma
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Data.Nat.Pairing
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Sequence-Space Operators, `c₀`-Embeddings, and Amemiya's Convergence Lemma

This module develops reusable sequence-space operators (`ℓ¹ → Y` and `X → c₀`), isomorphic
`c₀`-embeddings and Bessaga–Pełczyński's `c₀`-free criterion for order-weakly compact operators,
the Lozanovsky–Meyer-Nieberg `c₀`-copy extraction theorem for order-continuous non-KB Banach
lattices, and Amemiya's order-bounded weak-to-norm convergence lemma on Banach lattices, all
proved under standard Lean axioms.

## Main declarations

- `BanachLattice.ContainsIsomorphicCopyOfC0`
- `BanachLattice.containsIsomorphicCopyOfC0_def`,
  `BanachLattice.containsIsomorphicCopyOfC0_iff`,
  `BanachLattice.containsIsomorphicCopyOfC0_self`
- `BanachLattice.l1SeriesCLM`, `BanachLattice.l1SeriesCLM_apply`,
  `BanachLattice.l1SeriesCLM_single`, `BanachLattice.norm_l1SeriesCLM_le`,
  `BanachLattice.isWeaklyCompact_l1SeriesCLM`
- `BanachLattice.c0EvalCLM`, `BanachLattice.c0EvalCLM_apply`,
  `BanachLattice.norm_c0EvalCLM_le`, `BanachLattice.isWeaklyCompact_c0EvalCLM`
- `BanachLattice.containsIsomorphicCopyOfC0_of_c0_bdd_not_tendsto_zero`
- `ContinuousLinearMap.IsOrderWeaklyCompactOperator.of_not_containsIsomorphicCopyOfC0`
- `BanachLattice.exists_disjoint_c0_copy_of_not_isKBSpace`
- `BanachLattice.tendsto_zero_of_le_of_tendsto_toWeakSpace_zero`

## References

* Safak Alpay, Svetlana Gorokhova, *On limited and almost limited operators between Banach
  lattices*, arXiv:2402.09123 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise ZeroAtInfty

namespace BanachLattice

/-! ### 1. Isomorphic Copies of `c₀` -/

/-- A real seminormed space `Y` contains an isomorphic copy of `c₀ = C₀(ℕ, ℝ)` if there exist a
bounded linear operator `J : C₀(ℕ, ℝ) →L[ℝ] Y` and a positive lower bound `c > 0` such that
`c * ‖ξ‖ ≤ ‖J ξ‖` for every `ξ : C₀(ℕ, ℝ)`. -/
def ContainsIsomorphicCopyOfC0 (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ (J : C₀(ℕ, ℝ) →L[ℝ] Y) (c : ℝ), 0 < c ∧ ∀ ξ : C₀(ℕ, ℝ), c * ‖ξ‖ ≤ ‖J ξ‖

/-- Unapplied definitional unfolding of `ContainsIsomorphicCopyOfC0`. -/
theorem containsIsomorphicCopyOfC0_def (Y : Type*) [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ContainsIsomorphicCopyOfC0 Y ↔
      ∃ (J : C₀(ℕ, ℝ) →L[ℝ] Y) (c : ℝ), 0 < c ∧ ∀ ξ : C₀(ℕ, ℝ), c * ‖ξ‖ ≤ ‖J ξ‖ :=
  Iff.rfl

/-- Applied characterization of `ContainsIsomorphicCopyOfC0`. -/
theorem containsIsomorphicCopyOfC0_iff {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ContainsIsomorphicCopyOfC0 Y ↔
      ∃ (J : C₀(ℕ, ℝ) →L[ℝ] Y) (c : ℝ), 0 < c ∧ ∀ ξ : C₀(ℕ, ℝ), c * ‖ξ‖ ≤ ‖J ξ‖ :=
  Iff.rfl

/-- `C₀(ℕ, ℝ)` contains an isomorphic copy of itself via the identity map. -/
theorem containsIsomorphicCopyOfC0_self : ContainsIsomorphicCopyOfC0 C₀(ℕ, ℝ) :=
  ⟨ContinuousLinearMap.id ℝ C₀(ℕ, ℝ), 1, one_pos, fun ξ ↦ by simp⟩

/-! ### 2. Weakly Compact Sequence-Space Operators (`ℓ¹ → Y` and `X → c₀`) -/

section SequenceOperators

private lemma summable_lpOne_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {y : ℕ → Y} {C : ℝ} (hy : ∀ k, ‖y k‖ ≤ C)
    (α : lp (fun _ : ℕ ↦ ℝ) 1) : Summable (fun k : ℕ ↦ α k • y k) := by
  have ha : Summable (fun k : ℕ ↦ ‖α k‖) := by
    simpa using (lp.memℓp α).summable one_pos
  refine Summable.of_norm_bounded (ha.mul_right C) fun k ↦ ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hy k) (norm_nonneg (α k))

/-- Continuous linear synthesis operator `ℓ¹(ℕ, ℝ) →L[ℝ] Y` mapping `α` to `∑' k : ℕ, α k • y k`
for a norm-bounded sequence `y : ℕ → Y` (`∀ k, ‖y k‖ ≤ C`). -/
noncomputable def l1SeriesCLM {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (y : ℕ → Y) {C : ℝ} (hC : 0 ≤ C) (hy : ∀ k, ‖y k‖ ≤ C) :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun α ↦ ∑' k : ℕ, α k • y k
      map_add' := fun α β ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, add_smul]
        exact (summable_lpOne_smul hy α).tsum_add (summable_lpOne_smul hy β)
      map_smul' := fun r α ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (summable_lpOne_smul hy α).tsum_const_smul r }
    C fun α ↦ by
      have ha : Summable (fun k : ℕ ↦ ‖α k‖) := by
        simpa using (lp.memℓp α).summable one_pos
      have hnorm_sum : Summable (fun k : ℕ ↦ ‖α k • y k‖) :=
        ha.mul_right C |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hy k) (norm_nonneg (α k))
      have htsum_α : (∑' k : ℕ, ‖α k‖) = ‖α‖ := by
        have h := lp.norm_rpow_eq_tsum one_pos α
        simpa using h.symm
      calc ‖∑' k : ℕ, α k • y k‖
          ≤ ∑' k : ℕ, ‖α k • y k‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' k : ℕ, ‖α k‖ * C := hnorm_sum.tsum_le_tsum (fun k ↦ by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hy k) (norm_nonneg (α k)))
            (ha.mul_right C)
        _ = (∑' k : ℕ, ‖α k‖) * C := tsum_mul_right
        _ ≤ ‖α‖ * C := mul_le_mul_of_nonneg_right htsum_α.le hC
        _ = C * ‖α‖ := mul_comm _ _

/-- Series evaluation of `l1SeriesCLM`. -/
theorem l1SeriesCLM_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (y : ℕ → Y) {C : ℝ} (hC : 0 ≤ C) (hy : ∀ k, ‖y k‖ ≤ C)
    (α : lp (fun _ : ℕ ↦ ℝ) 1) :
    l1SeriesCLM y hC hy α = ∑' k : ℕ, α k • y k := by
  dsimp only [l1SeriesCLM]
  exact LinearMap.mkContinuous_apply _ C _ α

/-- Evaluation of `l1SeriesCLM` on `lp.single 1 k r`. -/
@[simp]
theorem l1SeriesCLM_single {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (y : ℕ → Y) {C : ℝ} (hC : 0 ≤ C) (hy : ∀ k, ‖y k‖ ≤ C) (k : ℕ) (r : ℝ) :
    l1SeriesCLM y hC hy (lp.single 1 k r) = r • y k := by
  rw [l1SeriesCLM_apply, tsum_eq_single k fun j hjk ↦ by
    simp [lp.single_apply, hjk]]
  simp [lp.single_apply]

/-- Operator-norm bound `‖l1SeriesCLM y hC hy‖ ≤ C`. -/
theorem norm_l1SeriesCLM_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (y : ℕ → Y) {C : ℝ} (hC : 0 ≤ C) (hy : ∀ k, ‖y k‖ ≤ C) :
    ‖l1SeriesCLM y hC hy‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Continuous linear evaluation operator `X →L[ℝ] C₀(ℕ, ℝ)` sending `x` to `(f k x)_{k : ℕ}`
for a weak*-null sequence `f : ℕ → StrongDual ℝ X` bounded in norm by `C ≥ 0`. -/
noncomputable def c0EvalCLM {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) (hf_ws : ∀ x : X, Tendsto (fun k ↦ f k x) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ k, ‖f k‖ ≤ C) : X →L[ℝ] C₀(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ f k x)
        (Nat.cofinite_eq_atTop ▸ hf_ws x)
      map_add' := fun x₁ x₂ ↦ by ext k; simp
      map_smul' := fun r x ↦ by ext k; simp }
    C fun x ↦ by
      refine (ZeroAtInftyContinuousMap.norm_le (mul_nonneg hC (norm_nonneg x))).mpr fun k ↦ ?_
      change ‖ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ f k x)
        (Nat.cofinite_eq_atTop ▸ hf_ws x) k‖ ≤ C * ‖x‖
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]
      exact (f k).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hf_bdd k) (norm_nonneg x))

/-- Coordinate evaluation of `c0EvalCLM`. -/
@[simp]
theorem c0EvalCLM_apply {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) (hf_ws : ∀ x : X, Tendsto (fun k ↦ f k x) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ k, ‖f k‖ ≤ C) (x : X) (k : ℕ) :
    c0EvalCLM f hf_ws hC hf_bdd x k = f k x := by
  dsimp only [c0EvalCLM]
  rw [LinearMap.mkContinuous_apply]
  change ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ f k x)
    (Nat.cofinite_eq_atTop ▸ hf_ws x) k = f k x
  rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Operator-norm bound `‖c0EvalCLM f hf_ws hC hf_bdd‖ ≤ C`. -/
theorem norm_c0EvalCLM_le {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) (hf_ws : ∀ x : X, Tendsto (fun k ↦ f k x) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ k, ‖f k‖ ≤ C) :
    ‖c0EvalCLM f hf_ws hC hf_bdd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- If `f : ℕ → StrongDual ℝ X` is weakly null in `X*`, then `c0EvalCLM f ... : X →L[ℝ] C₀(ℕ, ℝ)`
is weakly compact (proved via Gantmacher's criterion and `ZeroAtInftyContinuousMap.dualEquiv`). -/
theorem isWeaklyCompact_c0EvalCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℕ → StrongDual ℝ X}
    (hf_weak : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ X) (f k)) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ k, ‖f k‖ ≤ C) :
    (c0EvalCLM f (fun x ↦ by
      have h0 : (0 : WeakSpace ℝ (StrongDual ℝ X)) = toWeakSpace ℝ (StrongDual ℝ X) 0 := rfl
      rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hf_weak
      simpa using
        hf_weak (NormedSpace.inclusionInDoubleDual ℝ X x)) hC hf_bdd).IsWeaklyCompact := by
  set hf_ws : ∀ x : X, Tendsto (fun k ↦ f k x) atTop (𝓝 0) := fun x ↦ by
    have h0 : (0 : WeakSpace ℝ (StrongDual ℝ X)) = toWeakSpace ℝ (StrongDual ℝ X) 0 := rfl
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hf_weak
    simpa using hf_weak (NormedSpace.inclusionInDoubleDual ℝ X x)
  let R : X →L[ℝ] C₀(ℕ, ℝ) := c0EvalCLM f hf_ws hC hf_bdd
  rw [ContinuousLinearMap.isWeaklyCompact_iff_range_subset]
  rintro _ ⟨Φ, rfl⟩
  have hΦ_null : Tendsto (fun k ↦ Φ (f k)) atTop (𝓝 0) := by
    have h0 : (0 : WeakSpace ℝ (StrongDual ℝ X)) = toWeakSpace ℝ (StrongDual ℝ X) 0 := rfl
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hf_weak
    simpa using hf_weak Φ
  let z : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.mkOfDiscrete (fun k ↦ Φ (f k))
    (Nat.cofinite_eq_atTop ▸ hΦ_null)
  refine ⟨z, ?_⟩
  ext Λ
  let a : lp (fun _ : ℕ ↦ ℝ) 1 := (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm Λ
  have hΛ_eq : Λ = ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ a :=
    ((ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).apply_symm_apply Λ).symm
  have ha_summ : Summable (fun k : ℕ ↦ ‖a k‖) := by
    simpa using (lp.memℓp a).summable one_pos
  have hR_sum : HasSum (fun k : ℕ ↦ a k • f k) (Λ.comp R) := by
    have hsum_f : Summable (fun k : ℕ ↦ a k • f k) :=
      Summable.of_norm_bounded (ha_summ.mul_right C) fun k ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hf_bdd k) (norm_nonneg (a k))
    have heq : ∑' k : ℕ, a k • f k = Λ.comp R := by
      ext x
      have heval : ContinuousLinearMap.apply ℝ ℝ x (∑' k : ℕ, a k • f k) =
          ∑' k : ℕ, a k * f k x := by
        simpa [ContinuousLinearMap.apply_apply, smul_eq_mul] using
          (ContinuousLinearMap.apply ℝ ℝ x).map_tsum hsum_f
      change (∑' k : ℕ, a k • f k) x = Λ (R x)
      rw [← ContinuousLinearMap.apply_apply x (∑' k : ℕ, a k • f k), heval, hΛ_eq,
        ZeroAtInftyContinuousMap.dualEquiv_apply]
      simp only [R, c0EvalCLM_apply]
    exact heq ▸ hsum_f.hasSum
  have hΦ_sum : HasSum (fun k : ℕ ↦ a k * Φ (f k)) (Φ (Λ.comp R)) := by
    have h1 := hR_sum.map Φ Φ.continuous
    refine h1.congr_fun fun k ↦ ?_
    simp [smul_eq_mul]
  have hz_sum : HasSum (fun k : ℕ ↦ a k * Φ (f k)) (Λ z) := by
    rw [hΛ_eq]
    have h1 := ZeroAtInftyContinuousMap.hasSum_apply_single_one_mul
      (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ a) z
    simpa [ZeroAtInftyContinuousMap.dualEquiv_apply_single, z] using h1
  change NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ) z Λ = Φ (Λ.comp R)
  exact hz_sum.unique hΦ_sum

/-- If `y : ℕ → Y` is weakly null in a real Banach space `Y`, then the synthesis operator
`l1SeriesCLM y hC hy : ℓ¹(ℕ, ℝ) →L[ℝ] Y` is weakly compact (proved by identifying `J_Y ∘ S` with
`E_op* ∘ dualEquiv` and applying Gantmacher's theorem). -/
theorem isWeaklyCompact_l1SeriesCLM {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {y : ℕ → Y}
    (hy_weak : Tendsto (fun k ↦ toWeakSpace ℝ Y (y k)) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hy : ∀ k, ‖y k‖ ≤ C) :
    (l1SeriesCLM y hC hy).IsWeaklyCompact := by
  let S : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] Y := l1SeriesCLM y hC hy
  let f : ℕ → StrongDual ℝ (StrongDual ℝ Y) := fun k ↦ NormedSpace.inclusionInDoubleDual ℝ Y (y k)
  have hf_bdd : ∀ k, ‖f k‖ ≤ C := fun k ↦ by
    dsimp [f]; exact (NormedSpace.double_dual_bound ℝ Y (y k)).trans (hy k)
  have hf_weak : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ (StrongDual ℝ Y)) (f k))
      atTop (𝓝 0) := by
    have h0Y : (0 : WeakSpace ℝ Y) = toWeakSpace ℝ Y 0 := rfl
    rw [h0Y, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hy_weak
    have h0D : (0 : WeakSpace ℝ (StrongDual ℝ (StrongDual ℝ Y))) =
        toWeakSpace ℝ (StrongDual ℝ (StrongDual ℝ Y)) 0 := rfl
    rw [h0D, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro Ψ
    simpa [f] using hy_weak (Ψ.comp (NormedSpace.inclusionInDoubleDual ℝ Y))
  set hf_ws : ∀ φ : StrongDual ℝ Y, Tendsto (fun k ↦ f k φ) atTop (𝓝 0) := fun φ ↦ by
    have h0 : (0 : WeakSpace ℝ (StrongDual ℝ (StrongDual ℝ Y))) =
        toWeakSpace ℝ (StrongDual ℝ (StrongDual ℝ Y)) 0 := rfl
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hf_weak
    simpa using hf_weak (NormedSpace.inclusionInDoubleDual ℝ _ φ)
  let E_op : StrongDual ℝ Y →L[ℝ] C₀(ℕ, ℝ) := c0EvalCLM f hf_ws hC hf_bdd
  let D : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] StrongDual ℝ C₀(ℕ, ℝ) :=
    (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).toLinearIsometry.toContinuousLinearMap
  let T_adj : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    (ContinuousLinearMap.precomp ℝ E_op :
      StrongDual ℝ C₀(ℕ, ℝ) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y)).comp D
  have hadj_wc := (isWeaklyCompact_c0EvalCLM hf_weak hC hf_bdd).precomp.comp_clm D
  have hT_eq : ∀ (α : lp (fun _ : ℕ ↦ ℝ) 1) (φ : StrongDual ℝ Y), T_adj α φ = φ (S α) := by
    intro α φ
    have hsum_y : HasSum (fun k : ℕ ↦ α k • y k) (S α) :=
      (summable_lpOne_smul hy α).hasSum
    have hφ_sum : HasSum (fun k : ℕ ↦ α k * φ (y k)) (φ (S α)) :=
      (hsum_y.map φ φ.continuous).congr_fun fun k ↦ by simp [smul_eq_mul]
    change ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ α (E_op φ) = φ (S α)
    rw [ZeroAtInftyContinuousMap.dualEquiv_apply]
    simp only [E_op, c0EvalCLM_apply, f, NormedSpace.dual_def]
    exact hφ_sum.tsum_eq
  rw [ContinuousLinearMap.isWeaklyCompact_iff_range_subset]
  rintro _ ⟨Φ, rfl⟩
  let J := NormedSpace.inclusionInDoubleDual ℝ Y
  let JB := NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ (StrongDual ℝ Y))
  obtain ⟨Y₀, hY₀⟩ := hadj_wc.range_precomp_precomp_subset ⟨Φ, rfl⟩
  set M : Submodule ℝ (StrongDual ℝ (StrongDual ℝ Y)) := LinearMap.range J.toLinearMap
  have hM : IsClosed (M : Set (StrongDual ℝ (StrongDual ℝ Y))) := by
    rw [LinearMap.coe_range]
    exact (NormedSpace.inclusionInDoubleDualLi ℝ
      (E := Y)).isometry.isUniformInducing.isComplete_range.isClosed
  have hY₀_mem : Y₀ ∈ M := by
    by_contra hnot
    obtain ⟨Ψ, hΨM, hΨ1⟩ := Submodule.exists_dual_forall_mem_eq_zero_eq_one (𝕜 := ℝ) hM
      (x := Y₀) hnot
    have hΨ_eq : JB Y₀ Ψ =
        ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ T_adj) Φ Ψ :=
      congrArg (fun Ξ ↦ Ξ Ψ) hY₀
    have hker : ContinuousLinearMap.precomp ℝ T_adj Ψ = 0 := by
      ext α
      have hα : T_adj α = J (S α) := ContinuousLinearMap.ext fun φ ↦ hT_eq α φ
      change Ψ (T_adj α) = 0
      rw [hα]
      exact hΨM _ (LinearMap.mem_range_self _ (S α))
    have h0 : ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ T_adj) Φ Ψ = 0 := by
      change Φ (ContinuousLinearMap.precomp ℝ T_adj Ψ) = 0
      rw [hker, map_zero]
    have hJ0 : JB Y₀ Ψ = Ψ Y₀ := rfl
    rw [hJ0, hΨ1] at hΨ_eq
    exact one_ne_zero (hΨ_eq.trans h0)
  obtain ⟨y₀, rfl⟩ := hY₀_mem
  refine ⟨y₀, ?_⟩
  ext φ
  have h1 := congrArg (fun Ξ ↦ Ξ (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ Y) φ)) hY₀
  have hlhs : JB (J y₀) (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ Y) φ) = φ y₀ := rfl
  have hrhs : ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.precomp ℝ T_adj) Φ
      (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ Y) φ) = Φ (φ.comp S) := by
    change Φ (((NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ Y) φ).comp T_adj)) =
      Φ (φ.comp S)
    congr 1
    ext α
    exact hT_eq α φ
  exact hlhs.symm.trans (h1.trans hrhs)

end SequenceOperators

/-! ### 3. Bessaga–Pełczyński `c₀`-Extraction and Lozanovsky–Meyer-Nieberg Theorem -/

section BessagaPelczynski

/-- **Bessaga–Pełczyński `c₀`-extraction lemma**: if `z : ℕ → Y` in a real Banach space `Y` has
bounded `ℓ^∞`-weighted finite sums (`‖∑ k ∈ s, c k • z k‖ ≤ C * B` whenever `∀ k ∈ s, |c k| ≤ B`)
and fails to converge to `0` in norm, then `Y` contains an isomorphic copy of `C₀(ℕ, ℝ)`. -/
theorem containsIsomorphicCopyOfC0_of_c0_bdd_not_tendsto_zero {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {z : ℕ → Y} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ k ∈ s, |c k| ≤ B) →
      ‖∑ k ∈ s, c k • z k‖ ≤ C * B)
    (hnot : ¬ Tendsto z atTop (𝓝 0)) :
    ContainsIsomorphicCopyOfC0 Y := by
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  obtain ⟨sub, hsub_mono, hsub_ge⟩ := extraction_of_frequently_atTop hfreq
  let w : ℕ → Y := fun k ↦ z (sub k)
  have hw_ge : ∀ k : ℕ, δ ≤ ‖w k‖ := fun k ↦ by
    simpa [w, dist_zero_right] using hsub_ge k
  have hw_bdd : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ k ∈ s, |c k| ≤ B) →
      ‖∑ k ∈ s, c k • w k‖ ≤ C * B := fun s c B hB hc ↦ by
    classical
    let c' : ℕ → ℝ := fun n ↦ if h : ∃ k ∈ s, sub k = n then c (Classical.choose h) else 0
    have hsum_eq : (∑ k ∈ s, c k • w k) = ∑ n ∈ s.image sub, c' n • z n := by
      rw [Finset.sum_image hsub_mono.injective.injOn]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hex : ∃ j ∈ s, sub j = sub k := ⟨k, hk, rfl⟩
      have hj_eq : Classical.choose hex = k :=
        hsub_mono.injective (Classical.choose_spec hex).2
      simp [c', w, hex, hj_eq]
    rw [hsum_eq]
    refine hbdd (s.image sub) c' B hB fun n hn ↦ ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    have hex : ∃ j ∈ s, sub j = sub k := ⟨k, hk, rfl⟩
    have hj_eq : Classical.choose hex = k :=
      hsub_mono.injective (Classical.choose_spec hex).2
    simpa [c', hex, hj_eq] using hc k hk
  have hex_dual : ∀ k : ℕ, ∃ φ : StrongDual ℝ Y, ‖φ‖ ≤ 1 ∧ φ (w k) = ‖w k‖ :=
    fun k ↦ exists_dual_vector'' ℝ (w k)
  choose φ hφ_norm hφ_apply using hex_dual
  classical
  let μTerm : ℕ → Set ℕ → ℕ → ℝ := fun n A k ↦ if k ∈ A then |φ n (w k)| else 0
  let μ : ℕ → Set ℕ → ℝ := fun n A ↦ ∑' k : ℕ, μTerm n A k
  have hsumm_row : ∀ n : ℕ, Summable (fun k : ℕ ↦ |φ n (w k)|) ∧
      (∑' k : ℕ, |φ n (w k)|) ≤ C := fun n ↦ by
    have hsum_le : ∀ s : Finset ℕ, (∑ k ∈ s, |φ n (w k)|) ≤ C := fun s ↦ by
      let σ : ℕ → ℝ := fun k ↦ if 0 ≤ φ n (w k) then 1 else -1
      have hσ : ∀ k ∈ s, |σ k| ≤ 1 := fun k _ ↦ by dsimp [σ]; split_ifs <;> simp
      have hterm : ∀ k : ℕ, |φ n (w k)| = φ n (σ k • w k) := fun k ↦ by
        rw [map_smul, smul_eq_mul]; dsimp [σ]
        split_ifs with h0
        · rw [abs_of_nonneg h0, one_mul]
        · rw [abs_of_neg (not_le.mp h0)]; ring
      calc ∑ k ∈ s, |φ n (w k)|
          = φ n (∑ k ∈ s, σ k • w k) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ hterm k
        _ ≤ ‖φ n (∑ k ∈ s, σ k • w k)‖ := le_abs_self _
        _ ≤ ‖φ n‖ * ‖∑ k ∈ s, σ k • w k‖ := (φ n).le_opNorm _
        _ ≤ 1 * (C * 1) := mul_le_mul (hφ_norm n) (hw_bdd s σ 1 zero_le_one hσ)
            (norm_nonneg _) zero_le_one
        _ = C := by ring
    have hs := summable_of_sum_le (fun _ ↦ abs_nonneg _) hsum_le
    exact ⟨hs, hs.tsum_le_of_sum_le hsum_le⟩
  have hμ_summ : ∀ (n : ℕ) (A : Set ℕ), Summable (μTerm n A) := fun n A ↦
    (hsumm_row n).1.of_nonneg_of_le (fun k ↦ by dsimp [μTerm]; split_ifs <;> positivity) fun k ↦ by
      dsimp [μTerm]; split_ifs
      · exact le_rfl
      · exact abs_nonneg _
  have hμ_add : ∀ n A B, Disjoint A B → μ n (A ∪ B) = μ n A + μ n B := fun n A B hAB ↦ by
    have hpt : μTerm n (A ∪ B) = fun k ↦ μTerm n A k + μTerm n B k := by
      ext k; dsimp [μTerm]
      by_cases hkA : k ∈ A
      · have hkB : k ∉ B := disjoint_left.mp hAB hkA
        simp [hkA, hkB]
      · by_cases hkB : k ∈ B <;> simp [hkA, hkB]
    dsimp [μ]; rw [hpt]; exact (hμ_summ n A).tsum_add (hμ_summ n B)
  have hμ_nonneg : ∀ n A, 0 ≤ μ n A := fun n A ↦
    tsum_nonneg fun k ↦ by dsimp [μTerm]; split_ifs <;> positivity
  have hμ_bdd : ∃ M ≥ 0, ∀ n A, μ n A ≤ M := ⟨C, hC, fun n A ↦
    ((hμ_summ n A).tsum_le_tsum (fun k ↦ by
      dsimp [μTerm]; split_ifs
      · exact le_rfl
      · exact abs_nonneg _) (hsumm_row n).1).trans (hsumm_row n).2⟩
  obtain ⟨Γ', _, hΓ'_inf, hΓ'_est⟩ := exists_infinite_subset_rosenthal
    hμ_add hμ_nonneg hμ_bdd (half_pos hδ_pos) Set.infinite_univ
  have : Infinite ↥Γ' := hΓ'_inf.to_subtype
  let emb : ℕ ↪ ↥Γ' := Infinite.natEmbedding ↥Γ'
  let idx : ℕ → ℕ := fun j ↦ (emb j).val
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦ emb.injective (Subtype.ext h)
  let v : ℕ → Y := fun j ↦ w (idx j)
  have hv_bdd : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ j ∈ s, |c j| ≤ B) →
      ‖∑ j ∈ s, c j • v j‖ ≤ C * B := fun s c B hB hc ↦ by
    let c' : ℕ → ℝ := fun k ↦ if h : ∃ j ∈ s, idx j = k then c (Classical.choose h) else 0
    have hsum_eq : (∑ j ∈ s, c j • v j) = ∑ k ∈ s.image idx, c' k • w k := by
      rw [Finset.sum_image hidx_inj.injOn]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hex : ∃ i ∈ s, idx i = idx j := ⟨j, hj, rfl⟩
      have hi_eq : Classical.choose hex = j := hidx_inj (Classical.choose_spec hex).2
      simp [c', v, hex, hi_eq]
    rw [hsum_eq]
    refine hw_bdd (s.image idx) c' B hB fun k hk ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hex : ∃ i ∈ s, idx i = idx j := ⟨j, hj, rfl⟩
    have hi_eq : Classical.choose hex = j := hidx_inj (Classical.choose_spec hex).2
    simpa [c', hex, hi_eq] using hc j hj
  let J : C₀(ℕ, ℝ) →L[ℝ] Y := c0SeriesCLM v hC hv_bdd
  refine ⟨J, δ / 2, half_pos hδ_pos, fun ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ_ne
  · simp
  · obtain ⟨j₀, hj₀_norm⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm ξ
    rw [Real.norm_eq_abs] at hj₀_norm
    let k₀ : ℕ := idx j₀
    have hk₀_mem : k₀ ∈ Γ' := (emb j₀).property
    have hoff_lt : μ k₀ (Γ' \ {k₀}) < δ / 2 := hΓ'_est k₀ hk₀_mem
    have hJ_sum : HasSum (fun j : ℕ ↦ ξ j • v j) (J ξ) := by
      rw [c0SeriesCLM_apply]; exact (summable_c0_smul hC hv_bdd ξ).hasSum
    have hφ_sum : HasSum (fun j : ℕ ↦ ξ j * φ k₀ (v j)) (φ k₀ (J ξ)) :=
      (hJ_sum.map (φ k₀) (φ k₀).continuous).congr_fun fun j ↦ by simp [smul_eq_mul]
    have hs_all : Summable (fun j : ℕ ↦ |ξ j * φ k₀ (v j)|) := by
      have hr : Summable (fun j : ℕ ↦ ‖ξ‖ * |φ k₀ (w (idx j))|) :=
        (((hsumm_row k₀).1.comp_injective hidx_inj).mul_left ‖ξ‖).congr fun j ↦ rfl
      refine hr.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs (ξ j)).symm.trans_le (ξ.norm_coe_le_norm j)) (abs_nonneg _)
    have htail_le : ∑' j : ℕ, (if j = j₀ then (0 : ℝ) else |ξ j * φ k₀ (v j)|) ≤
        ‖ξ‖ * (δ / 2) := by
      have hterm_le : ∀ j : ℕ,
          (if j = j₀ then (0 : ℝ) else |ξ j * φ k₀ (v j)|) ≤
            ‖ξ‖ * μTerm k₀ (Γ' \ {k₀}) (idx j) := fun j ↦ by
        by_cases hjj₀ : j = j₀
        · simp only [hjj₀, ↓reduceIte, μTerm]
          exact mul_nonneg (norm_nonneg ξ) (by split_ifs <;> positivity)
        · have hne : idx j ≠ k₀ := fun h ↦ hjj₀ (hidx_inj h)
          have hmem : idx j ∈ Γ' \ {k₀} := ⟨(emb j).property, hne⟩
          simp only [hjj₀, ↓reduceIte, μTerm, hmem, abs_mul, v]
          exact mul_le_mul_of_nonneg_right
            ((Real.norm_eq_abs (ξ j)).symm.trans_le (ξ.norm_coe_le_norm j)) (abs_nonneg _)
      have hcomp_summ : Summable (fun j : ℕ ↦ μTerm k₀ (Γ' \ {k₀}) (idx j)) :=
        ((hμ_summ k₀ (Γ' \ {k₀})).comp_injective hidx_inj).congr fun _ ↦ rfl
      have hrhs_summ : Summable (fun j : ℕ ↦ ‖ξ‖ * μTerm k₀ (Γ' \ {k₀}) (idx j)) :=
        hcomp_summ.mul_left ‖ξ‖
      have hlhs_summ : Summable (fun j : ℕ ↦ if j = j₀ then (0 : ℝ) else |ξ j * φ k₀ (v j)|) :=
        hrhs_summ.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) hterm_le
      have hcomp_le : (∑' j : ℕ, μTerm k₀ (Γ' \ {k₀}) (idx j)) ≤ μ k₀ (Γ' \ {k₀}) := by
        refine hcomp_summ.tsum_le_of_sum_le fun s ↦ ?_
        calc (∑ j ∈ s, μTerm k₀ (Γ' \ {k₀}) (idx j))
            = ∑ k ∈ s.image idx, μTerm k₀ (Γ' \ {k₀}) k :=
              (Finset.sum_image hidx_inj.injOn).symm
          _ ≤ μ k₀ (Γ' \ {k₀}) :=
              (hμ_summ k₀ (Γ' \ {k₀})).sum_le_tsum (s.image idx)
                fun k _ ↦ by dsimp [μTerm]; split_ifs <;> positivity
      calc (∑' j : ℕ, if j = j₀ then (0 : ℝ) else |ξ j * φ k₀ (v j)|)
          ≤ ∑' j : ℕ, ‖ξ‖ * μTerm k₀ (Γ' \ {k₀}) (idx j) :=
            hlhs_summ.tsum_le_tsum hterm_le hrhs_summ
        _ = ‖ξ‖ * ∑' j : ℕ, μTerm k₀ (Γ' \ {k₀}) (idx j) := tsum_mul_left
        _ ≤ ‖ξ‖ * μ k₀ (Γ' \ {k₀}) := mul_le_mul_of_nonneg_left hcomp_le (norm_nonneg ξ)
        _ ≤ ‖ξ‖ * (δ / 2) := mul_le_mul_of_nonneg_left hoff_lt.le (norm_nonneg ξ)
    have hsplit : φ k₀ (J ξ) = ξ j₀ * φ k₀ (v j₀) +
        ∑' j : ℕ, (if j = j₀ then (0 : ℝ) else ξ j * φ k₀ (v j)) := by
      have hs_tail : Summable (fun j : ℕ ↦ if j = j₀ then (0 : ℝ) else ξ j * φ k₀ (v j)) :=
        Summable.of_norm_bounded hs_all fun j ↦ by
          rw [Real.norm_eq_abs]
          split_ifs
          · rw [abs_zero]; exact abs_nonneg _
          · exact le_rfl
      have hs_head : Summable (fun j : ℕ ↦ if j = j₀ then ξ j * φ k₀ (v j) else 0) :=
        summable_of_ne_finset_zero (s := {j₀}) fun j hj ↦ by
          have hne : j ≠ j₀ := Finset.notMem_singleton.mp hj
          simp [hne]
      have hpt : (fun j : ℕ ↦ ξ j * φ k₀ (v j)) = fun j : ℕ ↦
          (if j = j₀ then ξ j * φ k₀ (v j) else 0) +
            (if j = j₀ then 0 else ξ j * φ k₀ (v j)) := by
        ext j; split_ifs <;> simp
      rw [← hφ_sum.tsum_eq, hpt, hs_head.tsum_add hs_tail,
        tsum_eq_single j₀ fun j hj ↦ by simp [hj]]
      simp
    have hrem_abs : |∑' j : ℕ, (if j = j₀ then (0 : ℝ) else ξ j * φ k₀ (v j))| ≤
        ‖ξ‖ * (δ / 2) := by
      have hs_norm : Summable (fun j : ℕ ↦ ‖if j = j₀ then (0 : ℝ) else ξ j * φ k₀ (v j)‖) := by
        refine hs_all.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
        rw [Real.norm_eq_abs]
        split_ifs
        · rw [abs_zero]; exact abs_nonneg _
        · exact le_rfl
      have h1 := norm_tsum_le_tsum_norm hs_norm
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (le_trans ?_ htail_le)
      refine le_of_eq (tsum_congr fun j ↦ ?_)
      rw [Real.norm_eq_abs]; split_ifs <;> simp
    have hmain_abs : ‖ξ‖ * δ ≤ |ξ j₀ * φ k₀ (v j₀)| := by
      rw [abs_mul, hj₀_norm]
      have hv_eq : φ k₀ (v j₀) = ‖w k₀‖ := hφ_apply k₀
      rw [hv_eq, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hw_ge k₀) (norm_nonneg ξ)
    have htri : |ξ j₀ * φ k₀ (v j₀)| -
        |∑' j : ℕ, (if j = j₀ then (0 : ℝ) else ξ j * φ k₀ (v j))| ≤ |φ k₀ (J ξ)| := by
      have h := abs_sub_abs_le_abs_sub (ξ j₀ * φ k₀ (v j₀))
        (-(∑' j : ℕ, (if j = j₀ then (0 : ℝ) else ξ j * φ k₀ (v j))))
      rw [abs_neg, sub_neg_eq_add, ← hsplit] at h
      exact h
    have hJ_low : δ / 2 * ‖ξ‖ ≤ |φ k₀ (J ξ)| := by linarith
    calc δ / 2 * ‖ξ‖
        ≤ |φ k₀ (J ξ)| := hJ_low
      _ = ‖φ k₀ (J ξ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ k₀‖ * ‖J ξ‖ := (φ k₀).le_opNorm (J ξ)
      _ ≤ 1 * ‖J ξ‖ := mul_le_mul_of_nonneg_right (hφ_norm k₀) (norm_nonneg (J ξ))
      _ = ‖J ξ‖ := one_mul _

private lemma posPart_sub_inf_posPart_sub {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] [Module ℝ G] [PosSMulMono ℝ G] {a b : G} (c : ℝ) (hc : 0 < c) :
    (a - c • b)⁺ ⊓ (b - c⁻¹ • a)⁺ = 0 := by
  let d : G := (a - c • b)⁺ ⊓ (b - c⁻¹ • a)⁺
  have hd0 : 0 ≤ d := le_inf (posPart_nonneg _) (posPart_nonneg _)
  have h1 : d ≤ (a - c • b)⁺ := inf_le_left
  have h2 : c • d ≤ (a - c • b)⁻ := by
    have hcb : c • (b - c⁻¹ • a)⁺ = (c • b - a)⁺ := by
      have heq := (OrderIso.smulRight (β := G) hc).map_sup (b - c⁻¹ • a) 0
      simpa only [posPart_def, OrderIso.smulRight_apply, smul_sub, smul_inv_smul₀ hc.ne',
        smul_zero] using heq
    have hneg : (c • b - a)⁺ = (a - c • b)⁻ := by
      rw [← posPart_neg]; congr 1; abel
    calc c • d ≤ c • (b - c⁻¹ • a)⁺ := smul_le_smul_of_nonneg_left inf_le_right hc.le
      _ = (a - c • b)⁻ := hcb.trans hneg
  let m : ℝ := min 1 c
  have hm : 0 < m := lt_min zero_lt_one hc
  have hm_d0 : 0 ≤ m • d := smul_nonneg hm.le hd0
  have hm_d1 : m • d ≤ (a - c • b)⁺ :=
    (smul_le_smul_of_nonneg_right (min_le_left 1 c) hd0).trans (by simpa only [one_smul] using h1)
  have hm_d2 : m • d ≤ (a - c • b)⁻ :=
    (smul_le_smul_of_nonneg_right (min_le_right 1 c) hd0).trans h2
  have hm_d_eq : m • d = 0 :=
    le_antisymm ((le_inf hm_d1 hm_d2).trans_eq (posPart_inf_negPart_eq_zero _)) hm_d0
  calc d = m⁻¹ • (m • d) := (inv_smul_smul₀ hm.ne' d).symm
    _ = 0 := by rw [hm_d_eq, smul_zero]

private lemma sub_inf_eq_posPart_sub {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (x a : G) : x - (x ⊓ a) = (x - a)⁺ := by
  calc x - (x ⊓ a) = x + -(x ⊓ a) := sub_eq_add_neg x (x ⊓ a)
    _ = x + ((-x) ⊔ (-a)) := by rw [neg_inf]
    _ = (x + (-x)) ⊔ (x + (-a)) := add_sup (-x) (-a) x
    _ = 0 ⊔ (x - a) := by rw [add_neg_cancel, sub_eq_add_neg]
    _ = (x - a)⁺ := sup_comm 0 (x - a)

/-- **Lozanovsky–Meyer-Nieberg `c₀`-copy extraction**: if `E` is a real Banach lattice with
order-continuous norm that is not a KB-space, then there exist a pairwise disjoint sequence
`y : ℕ → E` in `E_+`, a positive lower bound `d > 0`, and an upper bound `M ≥ 0` such that
`d ≤ ‖y n‖` for all `n` and `‖∑ i ∈ s, y i‖ ≤ M` for every `s : Finset ℕ`. -/
theorem exists_disjoint_c0_copy_of_not_isKBSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [HasOrderContinuousNorm E]
    (hnotKB : ¬ IsKBSpace E) :
    ∃ (y : ℕ → E) (d M : ℝ),
      0 < d ∧ 0 ≤ M ∧ (∀ n, 0 ≤ y n) ∧ IsDisjointSeq y ∧
        (∀ n, d ≤ ‖y n‖) ∧ (∀ s : Finset ℕ, ‖∑ i ∈ s, y i‖ ≤ M) := by
  have hnot_seq : ¬ ∀ x : ℕ → E, Monotone x → (∀ n, 0 ≤ x n) →
      Bornology.IsBounded (range x) → ∃ u : E, Tendsto x atTop (𝓝 u) :=
    fun hseq ↦ hnotKB (isKBSpace_of_forall_monotone_norm_bdd hseq)
  push Not at hnot_seq
  obtain ⟨x₀, hx₀_mono, hx₀_nonneg, hx₀_bdd, hx₀_div⟩ := hnot_seq
  have hnot_cauchy : ¬ CauchySeq x₀ := fun hcauchy ↦
    let ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
    hx₀_div u hu
  rw [Metric.cauchySeq_iff] at hnot_cauchy
  push Not at hnot_cauchy
  obtain ⟨ε₀, hε₀, hex_far⟩ := hnot_cauchy
  obtain ⟨B₀, hB₀⟩ := isBounded_iff_forall_norm_le.mp hx₀_bdd
  let M : ℝ := max B₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right B₀ 0
  have hx₀_le_M : ∀ n : ℕ, ‖x₀ n‖ ≤ M := fun n ↦ (hB₀ (x₀ n) ⟨n, rfl⟩).trans (le_max_left B₀ 0)
  have hstep_gen : ∀ (N : ℕ) (R : ℝ),
      ∃ k : ℕ, N < k ∧ ε₀ / 2 < ‖(x₀ k - R • x₀ N)⁺‖ := fun N R ↦ by
    let a : E := R • x₀ N
    have hinf_mono : Monotone (fun n : ℕ ↦ x₀ n ⊓ a) := fun m n hmn ↦
      inf_le_inf_right a (hx₀_mono hmn)
    have hinf_bdd : BddAbove (range fun n : ℕ ↦ x₀ n ⊓ a) :=
      ⟨a, by rintro _ ⟨n, rfl⟩; exact inf_le_right⟩
    obtain ⟨w, hw⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hinf_mono hinf_bdd
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hw.cauchySeq (ε₀ / 2) (half_pos hε₀)
    obtain ⟨u, hu, v, hv, huv⟩ := hex_far (max (N + 1) N₁)
    have hex_pq : ∃ p q : ℕ, max (N + 1) N₁ ≤ p ∧ p < q ∧ ε₀ ≤ ‖x₀ q - x₀ p‖ := by
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact ⟨u, v, hu, hlt, by simpa [dist_eq_norm, norm_sub_rev] using huv⟩
      · simp at huv; linarith
      · exact ⟨v, u, hv, hgt, by simpa [dist_eq_norm] using huv⟩
    obtain ⟨p, q, hp, hpq, hnorm_pq⟩ := hex_pq
    have hpN : N < p := Nat.lt_of_succ_le ((le_max_left (N + 1) N₁).trans hp)
    have hpN₁ : N₁ ≤ p := (le_max_right (N + 1) N₁).trans hp
    have hqN₁ : N₁ ≤ q := hpN₁.trans hpq.le
    refine ⟨q, hpN.trans hpq, ?_⟩
    have hinf_lt : ‖(x₀ q ⊓ a) - (x₀ p ⊓ a)‖ < ε₀ / 2 := by
      simpa [dist_eq_norm] using hN₁ q hqN₁ p hpN₁
    have hdecomp : x₀ q - x₀ p = ((x₀ q - a)⁺ - (x₀ p - a)⁺) + ((x₀ q ⊓ a) - (x₀ p ⊓ a)) := by
      rw [← sub_inf_eq_posPart_sub (x₀ q) a, ← sub_inf_eq_posPart_sub (x₀ p) a]
      abel
    have hdiff_nonneg : 0 ≤ (x₀ q - a)⁺ - (x₀ p - a)⁺ :=
      sub_nonneg.mpr (sup_le_sup_right (sub_le_sub_right (hx₀_mono hpq.le) a) 0)
    have hdiff_le : (x₀ q - a)⁺ - (x₀ p - a)⁺ ≤ (x₀ q - a)⁺ :=
      sub_le_self _ (posPart_nonneg _)
    have hnorm_le : ‖(x₀ q - a)⁺ - (x₀ p - a)⁺‖ ≤ ‖(x₀ q - a)⁺‖ :=
      norm_le_norm_of_nonneg_of_le hdiff_nonneg hdiff_le
    have htri : ‖x₀ q - x₀ p‖ ≤ ‖(x₀ q - a)⁺ - (x₀ p - a)⁺‖ + ‖(x₀ q ⊓ a) - (x₀ p ⊓ a)‖ := by
      rw [hdecomp]; exact norm_add_le _ _
    linarith
  let s : ℝ := ε₀ / (8 * (M + 1))
  have hs_pos : 0 < s := by positivity
  -- Choose `n : ℕ → ℕ` with `n 0 = 0` and `n (j + 1) > n j` satisfying
  -- `ε₀ / 2 < ‖(x₀ (n (j + 1)) - (1 + s⁻¹ * 2 ^ (j + 1)) • x₀ (n j))⁺‖`.
  choose k_fn hk_gt hk_norm using fun (p : ℕ × ℕ) ↦
    hstep_gen p.1 (1 + s⁻¹ * (2 : ℝ) ^ (p.2 + 1))
  let n : ℕ → ℕ := fun j ↦ Nat.recOn j 0 fun i prev ↦ k_fn (prev, i)
  have hn_lt : ∀ j : ℕ, n j < n (j + 1) := fun j ↦ hk_gt (n j, j)
  have hn_strict : StrictMono n := strictMono_nat_of_lt_succ hn_lt
  have hn_norm : ∀ j : ℕ,
      ε₀ / 2 < ‖(x₀ (n (j + 1)) - (1 + s⁻¹ * (2 : ℝ) ^ (j + 1)) • x₀ (n j))⁺‖ :=
    fun j ↦ hk_norm (n j, j)
  let d_raw : ℕ → E := fun j ↦ x₀ (n (j + 1)) - x₀ (n j)
  have hd_raw0 : ∀ j : ℕ, 0 ≤ d_raw j := fun j ↦ sub_nonneg.mpr (hx₀_mono (hn_lt j).le)
  have hd_raw_norm : ∀ j : ℕ, ‖d_raw j‖ ≤ M := fun j ↦
    (norm_le_norm_of_nonneg_of_le (hd_raw0 j) (sub_le_self _ (hx₀_nonneg _))).trans
      (hx₀_le_M (n (j + 1)))
  have htail_summ : ∀ j : ℕ,
      Summable (fun m : ℕ ↦ (s * (2 : ℝ)⁻¹ ^ (j + 1 + m)) • d_raw (j + 1 + m)) := fun j ↦ by
    refine Summable.of_norm_bounded
      (g := fun m : ℕ ↦ (s * (2 : ℝ)⁻¹ ^ (j + 1) * M) * ((1 / 2 : ℝ) ^ m))
      (summable_geometric_two.mul_left _) fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), pow_add, one_div]
    calc s * ((2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ)⁻¹ ^ m) * ‖d_raw (j + 1 + m)‖
        ≤ s * ((2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ)⁻¹ ^ m) * M :=
          mul_le_mul_of_nonneg_left (hd_raw_norm _) (by positivity)
      _ = s * (2 : ℝ)⁻¹ ^ (j + 1) * M * (2 : ℝ)⁻¹ ^ m := by ring
  let tail : ℕ → E := fun j ↦ ∑' m : ℕ, (s * (2 : ℝ)⁻¹ ^ (j + 1 + m)) • d_raw (j + 1 + m)
  have htail0 : ∀ j : ℕ, 0 ≤ tail j := fun j ↦
    tsum_nonneg fun _ ↦ smul_nonneg (by positivity) (hd_raw0 _)
  have htail_norm : ∀ j : ℕ, ‖tail j‖ ≤ ε₀ / 4 := fun j ↦ by
    have hdom : ∀ m : ℕ, ‖(s * (2 : ℝ)⁻¹ ^ (j + 1 + m)) • d_raw (j + 1 + m)‖ ≤
        (s * (2 : ℝ)⁻¹ ^ (j + 1) * M) * ((1 / 2 : ℝ) ^ m) := fun m ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), pow_add, one_div]
      calc s * ((2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ)⁻¹ ^ m) * ‖d_raw (j + 1 + m)‖
          ≤ s * ((2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ)⁻¹ ^ m) * M :=
            mul_le_mul_of_nonneg_left (hd_raw_norm _) (by positivity)
        _ = s * (2 : ℝ)⁻¹ ^ (j + 1) * M * (2 : ℝ)⁻¹ ^ m := by ring
    have hghas : HasSum (fun m : ℕ ↦ (s * (2 : ℝ)⁻¹ ^ (j + 1) * M) * ((1 / 2 : ℝ) ^ m))
        (s * (2 : ℝ)⁻¹ ^ j * M) := by
      have hg := hasSum_geometric_two.mul_left (s * (2 : ℝ)⁻¹ ^ (j + 1) * M)
      rwa [show s * (2 : ℝ)⁻¹ ^ (j + 1) * M * 2 = s * (2 : ℝ)⁻¹ ^ j * M by
        rw [pow_succ]; ring] at hg
    have h1 : ‖tail j‖ ≤ s * (2 : ℝ)⁻¹ ^ j * M := tsum_of_norm_bounded hghas hdom
    have hpow : (2 : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hsM : s * M ≤ ε₀ / 4 := by
      dsimp [s]
      have hpos : (0 : ℝ) < 8 * (M + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos (by norm_num)]
      nlinarith
    calc ‖tail j‖ ≤ s * (2 : ℝ)⁻¹ ^ j * M := h1
      _ ≤ s * 1 * M := by gcongr
      _ = s * M := by ring
      _ ≤ ε₀ / 4 := hsM
  let head : ℕ → E := fun j ↦ (s⁻¹ * (2 : ℝ) ^ (j + 1)) • x₀ (n j)
  let y : ℕ → E := fun j ↦ (d_raw j - head j - tail j)⁺
  have hy0 : ∀ j : ℕ, 0 ≤ y j := fun _ ↦ posPart_nonneg _
  have hy_le_draw : ∀ j : ℕ, y j ≤ d_raw j := fun j ↦ by
    have hhead0 : 0 ≤ head j := smul_nonneg (by positivity) (hx₀_nonneg _)
    have hle : d_raw j - head j - tail j ≤ d_raw j :=
      (sub_le_self _ (htail0 j)).trans (sub_le_self _ hhead0)
    exact sup_le hle (hd_raw0 j)
  -- Disjointness of `y`: for `i < j`, `(s⁻¹ * 2 ^ j) • d_raw i ≤ head j` and
  -- `(s * 2⁻¹ ^ j) • d_raw j` is the `m = j - i - 1` term of `tail i`.
  have hy_disj : IsDisjointSeq y := by
    suffices hlt : ∀ {i j : ℕ}, i < j → y i ⊓ y j = 0 by
      rw [isDisjointSeq_iff]
      intro i j hij
      rw [abs_of_nonneg (hy0 i), abs_of_nonneg (hy0 j)]
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt h
      · exact absurd rfl hij
      · rw [inf_comm]; exact hlt h
    intro i j hij
    let c : ℝ := s * (2 : ℝ)⁻¹ ^ j
    have hc_pos : 0 < c := by positivity
    have hcinv : c⁻¹ = s⁻¹ * (2 : ℝ) ^ j := by
      dsimp [c]; rw [mul_inv, inv_pow, inv_inv]
    have hyi_le : y i ≤ (d_raw i - c • d_raw j)⁺ := by
      have hm_eq : i + 1 + (j - i - 1) = j := by omega
      have hterm_le : c • d_raw j ≤ tail i := by
        have hsingle := (htail_summ i).le_tsum (j - i - 1)
          fun k _ ↦ smul_nonneg (by positivity) (hd_raw0 _)
        simpa only [hm_eq, c] using hsingle
      have hhead0 : 0 ≤ head i := smul_nonneg (by positivity) (hx₀_nonneg _)
      exact sup_le_sup_right
        ((sub_le_sub_left hterm_le _).trans (sub_le_sub_right (sub_le_self _ hhead0) _)) 0
    have hyj_le : y j ≤ (d_raw j - c⁻¹ • d_raw i)⁺ := by
      have hdraw_le_xj : d_raw i ≤ x₀ (n j) :=
        (sub_le_self _ (hx₀_nonneg _)).trans (hx₀_mono (hn_strict.monotone (Nat.succ_le_of_lt hij)))
      have hpow_le : s⁻¹ * (2 : ℝ) ^ j ≤ s⁻¹ * (2 : ℝ) ^ (j + 1) := by
        gcongr <;> norm_num
      have hcinv_le : c⁻¹ • d_raw i ≤ head j := by
        rw [hcinv]
        calc (s⁻¹ * (2 : ℝ) ^ j) • d_raw i
            ≤ (s⁻¹ * (2 : ℝ) ^ (j + 1)) • d_raw i :=
              smul_le_smul_of_nonneg_right hpow_le (hd_raw0 i)
          _ ≤ (s⁻¹ * (2 : ℝ) ^ (j + 1)) • x₀ (n j) :=
              smul_le_smul_of_nonneg_left hdraw_le_xj (by positivity)
      exact sup_le_sup_right
        ((sub_le_self _ (htail0 j)).trans (sub_le_sub_left hcinv_le _)) 0
    exact le_antisymm
      ((inf_le_inf hyi_le hyj_le).trans_eq (posPart_sub_inf_posPart_sub c hc_pos))
      (le_inf (hy0 i) (hy0 j))
  have hy_norm : ∀ j : ℕ, ε₀ / 4 ≤ ‖y j‖ := fun j ↦ by
    have hdh_eq : d_raw j - head j =
        x₀ (n (j + 1)) - (1 + s⁻¹ * (2 : ℝ) ^ (j + 1)) • x₀ (n j) := by
      dsimp [d_raw, head]; rw [add_smul, one_smul]; abel
    have hpos_sub : (d_raw j - head j)⁺ ≤ y j + tail j := by
      have hle : d_raw j - head j ≤ y j + tail j := by
        calc d_raw j - head j = (d_raw j - head j - tail j) + tail j := (sub_add_cancel _ _).symm
          _ ≤ y j + tail j := by gcongr; exact le_posPart _
      exact sup_le hle (add_nonneg (hy0 j) (htail0 j))
    have hnorm_pos : ‖(d_raw j - head j)⁺‖ ≤ ‖y j‖ + ‖tail j‖ :=
      (norm_le_norm_of_nonneg_of_le (posPart_nonneg _) hpos_sub).trans (norm_add_le _ _)
    rw [hdh_eq] at hnorm_pos
    linarith [hn_norm j, htail_norm j]
  have hy_sum : ∀ s_fin : Finset ℕ, ‖∑ i ∈ s_fin, y i‖ ≤ M := fun s_fin ↦ by
    rcases s_fin.eq_empty_or_nonempty with rfl | hne
    · simp [hM_nonneg]
    · let K : ℕ := s_fin.max' hne + 1
      have hsub : s_fin ⊆ Finset.range K := fun i hi ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (s_fin.le_max' i hi))
      have hsum_draw : ∀ m : ℕ, ∑ i ∈ Finset.range m, d_raw i = x₀ (n m) - x₀ (n 0) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; dsimp [d_raw]; abel
      have hsum_le : ∑ i ∈ s_fin, y i ≤ x₀ (n K) := by
        calc ∑ i ∈ s_fin, y i
            ≤ ∑ i ∈ Finset.range K, y i :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hy0 i
          _ ≤ ∑ i ∈ Finset.range K, d_raw i := Finset.sum_le_sum fun i _ ↦ hy_le_draw i
          _ = x₀ (n K) - x₀ (n 0) := hsum_draw K
          _ ≤ x₀ (n K) := sub_le_self _ (hx₀_nonneg _)
      exact (norm_le_norm_of_nonneg_of_le (Finset.sum_nonneg fun i _ ↦ hy0 i) hsum_le).trans
        (hx₀_le_M (n K))
  exact ⟨y, ε₀ / 4, M, by positivity, hM_nonneg, hy0, hy_disj, hy_norm, hy_sum⟩

end BessagaPelczynski

/-! ### 4. Amemiya's Weak-to-Norm Order-Interval Lemma -/

section AmemiyaLemma

/-- **Amemiya–Meyer-Nieberg order-interval weak-to-norm lemma**: in a real normed Riesz space `E`
with order-continuous norm, every sequence `z : ℕ → E` satisfying `0 ≤ z n ≤ u` and `z n → 0`
weakly converges to `0` in norm (proved via dual solid-seminorm approximation and the dual
disjoint weak* property). -/
theorem tendsto_zero_of_le_of_tendsto_toWeakSpace_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [HasOrderContinuousNorm E]
    {u : E} {z : ℕ → E} (hz0 : ∀ n, 0 ≤ z n) (hzu : ∀ n, z n ≤ u)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ E (z n)) atTop (𝓝 0)) :
    Tendsto z atTop (𝓝 0) := by
  have hu : 0 ≤ u := (hz0 0).trans (hzu 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A : Set (OrderedDual E) := Metric.closedBall (0 : OrderedDual E) 1
  have hA_bdd : Bornology.IsBounded A := Metric.isBounded_closedBall
  let ρ : OrderedDual E → ℝ := fun f ↦ OrderedDual.ofOrderedDual |f| u
  have h_add : ∀ f g : OrderedDual E, ρ (f + g) ≤ ρ f + ρ g := fun f g ↦ by
    have hle := OrderedDual.le_iff.mp (abs_add_le f g) u hu
    simpa only [ρ, map_add, add_apply] using hle
  have h_solid : ∀ ⦃f g : OrderedDual E⦄, |f| ≤ |g| → ρ f ≤ ρ g :=
    fun _ _ hfg ↦ OrderedDual.le_iff.mp hfg u hu
  have h_cont : ∃ L ≥ 0, ∀ f : OrderedDual E, ρ f ≤ L * ‖f‖ :=
    ⟨‖u‖, norm_nonneg u, fun f ↦
      (OrderedDual.abs_apply_le_norm_mul f hu).trans_eq (mul_comm ‖f‖ ‖u‖)⟩
  have h_disj : ∀ d : ℕ → OrderedDual E, (∀ n, d n ∈ solidHull A) → IsDisjointSeq d →
      Tendsto (fun n ↦ ρ (d n)) atTop (𝓝 0) := fun d hd_mem hd_disj ↦ by
    have hd_bdd : Bornology.IsBounded (range d) :=
      (isBounded_solidHull_iff.mpr hA_bdd).subset fun _ ⟨n, hn⟩ ↦ hn ▸ hd_mem n
    have hws :=
      abs_isWeakStarNullSeq_of_isDisjointSeq_isBounded_of_hasOrderContinuousNorm hd_disj hd_bdd
    exact (OrderedDual.isWeakStarNullSeq_def _).mp hws u
  obtain ⟨r, f, _, happrox⟩ :=
    exists_le_solidSeminorm_sub_posPart hA_bdd h_add h_solid h_cont h_disj (half_pos hε)
  let φ : OrderedDual E := (4 : ℝ) ^ r • ∑ j : Fin r, |f j|
  have hφ0 : 0 ≤ φ := smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hφ_lim : Tendsto (fun n ↦ OrderedDual.ofOrderedDual φ (z n)) atTop (𝓝 0) := by
    have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak
    simpa using hweak (OrderedDual.ofOrderedDual φ)
  filter_upwards [(Metric.tendsto_nhds.mp hφ_lim) (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (OrderedDual.nonneg_iff.mp hφ0 (z n) (hz0 n))] at hn
  rw [dist_zero_right]
  obtain ⟨g₀, hg₀_norm, hg₀_apply⟩ := exists_dual_vector'' ℝ (z n)
  let g : OrderedDual E := OrderedDual.toOrderedDual g₀
  have hg_mem : g ∈ A := by
    rw [mem_closedBall_zero_iff]
    simpa [g] using hg₀_norm
  have hrem_nonneg : 0 ≤ (|g| - φ)⁺ := posPart_nonneg _
  have hsplit : |g| ≤ φ + (|g| - φ)⁺ := sub_le_iff_le_add'.mp (le_posPart (|g| - φ))
  have h1 : ‖z n‖ = OrderedDual.ofOrderedDual g (z n) := hg₀_apply.symm
  have h2 : OrderedDual.ofOrderedDual g (z n) ≤ OrderedDual.ofOrderedDual |g| (z n) :=
    OrderedDual.le_iff.mp (le_abs_self g) (z n) (hz0 n)
  have h3 : OrderedDual.ofOrderedDual |g| (z n) ≤
      OrderedDual.ofOrderedDual φ (z n) + OrderedDual.ofOrderedDual (|g| - φ)⁺ (z n) := by
    simpa only [map_add, add_apply] using
      OrderedDual.le_iff.mp hsplit (z n) (hz0 n)
  have h4 : OrderedDual.ofOrderedDual (|g| - φ)⁺ (z n) ≤
      OrderedDual.ofOrderedDual (|g| - φ)⁺ u := by
    have hsub := OrderedDual.nonneg_iff.mp hrem_nonneg (u - z n) (sub_nonneg.mpr (hzu n))
    rw [map_sub] at hsub
    linarith
  have h5 : OrderedDual.ofOrderedDual (|g| - φ)⁺ u ≤ ε / 2 := by
    have hρ : OrderedDual.ofOrderedDual (|g| - φ)⁺ u = ρ (|g| - φ)⁺ := by
      dsimp [ρ]; rw [abs_of_nonneg hrem_nonneg]
    exact hρ.symm ▸ happrox g hg_mem
  linarith

end AmemiyaLemma

end BanachLattice

/-! ### 5. Bessaga–Pełczyński Criterion for Order-Weakly Compact Operators -/

namespace ContinuousLinearMap

/-- **Bessaga–Pełczyński `c₀`-free criterion**: every bounded linear operator `T : E →L[ℝ] Y` from
a real Banach lattice `E` into a real Banach space `Y` containing no isomorphic copy of `c₀` is
order-weakly compact. -/
theorem IsOrderWeaklyCompactOperator.of_not_containsIsomorphicCopyOfC0
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (hno : ¬ BanachLattice.ContainsIsomorphicCopyOfC0 Y) (T : E →L[ℝ] Y) :
    T.IsOrderWeaklyCompactOperator := by
  rw [ContinuousLinearMap.isOrderWeaklyCompactOperator_iff_disjoint_Icc_tendsto_zero]
  intro u hu d hd_Icc hd_disj
  by_contra hnot
  refine hno (BanachLattice.containsIsomorphicCopyOfC0_of_c0_bdd_not_tendsto_zero
    (mul_nonneg (norm_nonneg T) (norm_nonneg u)) ?_ hnot)
  intro s c B hB hc
  have hord : |∑ k ∈ s, c k • d k| ≤ B • u :=
    BanachLattice.abs_sum_smul_le_of_disjoint_Icc hu hd_Icc hd_disj s c hB hc
  have hnorm_sum : ‖∑ k ∈ s, c k • d k‖ ≤ B * ‖u‖ := by
    have h1 : ‖∑ k ∈ s, c k • d k‖ ≤ ‖B • u‖ :=
      HasSolidNorm.solid (hord.trans_eq (abs_of_nonneg (smul_nonneg hB hu)).symm)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB] at h1
  calc ‖∑ k ∈ s, c k • T (d k)‖
      = ‖T (∑ k ∈ s, c k • d k)‖ := by simp only [← map_smul, ← map_sum]
    _ ≤ ‖T‖ * ‖∑ k ∈ s, c k • d k‖ := T.le_opNorm _
    _ ≤ ‖T‖ * (B * ‖u‖) := mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg T)
    _ = (‖T‖ * ‖u‖) * B := by ring

end ContinuousLinearMap

end
