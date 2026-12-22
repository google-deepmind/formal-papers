module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Subprojective Banach Spaces, Pełczyński's Theorem, Oikhberg–Spinu Products, and Phillips's Theorem

This module develops the theory of subprojective normed and Banach spaces:

1. **Definition and basic structural API** (`NormedSpace.IsSubprojective`):
   a normed space `X` over a nontrivially normed field `𝕜` is *subprojective* if every
   infinite-dimensional closed subspace `M ≤ X` contains an infinite-dimensional closed
   complemented subspace `N ≤ M` (`N.ClosedComplemented`). We establish isomorphic invariance
   (`NormedSpace.IsSubprojective.of_continuousLinearEquiv`, `NormedSpace.isSubprojective_congr`),
   vacuous subprojectivity of finite-dimensional spaces
   (`NormedSpace.isSubprojective_of_moduleFinite`), and subprojectivity of all Hilbert spaces
   (`NormedSpace.isSubprojective_of_hilbert`) and `ℓ^2(ι, 𝕜)` (`lp.isSubprojective_two`).
2. **Pełczyński's theorem (1960)** (`lp.isSubprojective`,
   `ZeroAtInftyContinuousMap.isSubprojective`): every sequence space `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`)
   and `C₀(ℕ, 𝕜)` over `ℝ` or `ℂ` is subprojective, proved via gliding-hump block bases,
   disjointly supported norming projections, and Neumann-series small-perturbation automorphisms.
3. **Oikhberg–Spinu product permanence (2015)** (`NormedSpace.IsSubprojective.prod`,
   `lp.isSubprojective_prod_zeroAtInfty`): the Cartesian product `X × Y` of two subprojective
   Banach spaces over `ℝ` or `ℂ` is subprojective, proved via the finite-codimension
   bounded-below dichotomy and Mazur's basic-sequence graph construction.
4. **Whitley's proof of Phillips's theorem (1966)** (`lp.not_isSubprojective_top`):
   `ℓ^∞(ℕ, 𝕜)` is not subprojective, because no infinite-dimensional closed subspace of `C₀(ℕ, 𝕜)`
   is complemented in `ℓ^∞(ℕ, 𝕜)`, proved via an uncountable almost-disjoint family on `ℕ`.

## Main declarations

- `NormedSpace.IsSubprojective`, `NormedSpace.isSubprojective_iff`,
  `NormedSpace.IsSubprojective.of_continuousLinearEquiv`, `NormedSpace.isSubprojective_congr`,
  `NormedSpace.isSubprojective_of_moduleFinite`, `NormedSpace.isSubprojective_of_hilbert`,
  `lp.isSubprojective_two`
- `lp.isSubprojective`, `ZeroAtInftyContinuousMap.isSubprojective`
- `NormedSpace.IsSubprojective.prod`, `lp.isSubprojective_prod_zeroAtInfty`
- `lp.not_isSubprojective_top`
-/

public section

open Filter Set Topology
open scoped ENNReal ZeroAtInfty

/-! ### Section 1: Definition and Basic Structural API -/

namespace NormedSpace

/-- A normed space `X` over `𝕜` is **subprojective** if every closed infinite-dimensional
subspace `M` of `X` contains a closed infinite-dimensional subspace `N` that is complemented in
`X`. -/
def IsSubprojective (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
    ∃ N : Submodule 𝕜 X, N ≤ M ∧ IsClosed (N : Set X) ∧ ¬ Module.Finite 𝕜 N ∧
      N.ClosedComplemented

section Basic

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

@[simp, grind =]
theorem isSubprojective_iff :
    IsSubprojective 𝕜 X ↔
      ∀ M : Submodule 𝕜 X, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
        ∃ N : Submodule 𝕜 X, N ≤ M ∧ IsClosed (N : Set X) ∧ ¬ Module.Finite 𝕜 N ∧
          N.ClosedComplemented :=
  Iff.rfl

/-- Subprojectivity is preserved by continuous linear equivalences. -/
theorem IsSubprojective.of_continuousLinearEquiv (hX : IsSubprojective 𝕜 X)
    (e : X ≃L[𝕜] Y) : IsSubprojective 𝕜 Y := by
  intro M hM_closed hM_inf
  let M₀ : Submodule 𝕜 X := M.comap e.toLinearMap
  have hM₀_inf : ¬ Module.Finite 𝕜 M₀ := fun hfin ↦ by
    have hmap : M₀.map e.toLinearMap = M :=
      Submodule.map_comap_eq_self (by simp [LinearMap.range_eq_top.2 e.surjective])
    exact hM_inf (Module.Finite.equiv ((M₀.equivMapOfInjective e.toLinearMap e.injective).trans
      (LinearEquiv.ofEq _ _ hmap)))
  obtain ⟨N₀, hN₀M₀, _, hN₀_inf, P, hP⟩ := hX M₀ (hM_closed.preimage e.continuous) hM₀_inf
  let N : Submodule 𝕜 Y := N₀.map e.toLinearMap
  have hNM : N ≤ M := by rintro _ ⟨x, hx, rfl⟩; exact hN₀M₀ hx
  have hN_inf : ¬ Module.Finite 𝕜 N := fun _ ↦
    hN₀_inf (Module.Finite.equiv (N₀.equivMapOfInjective e.toLinearMap e.injective).symm)
  have hN_compl : N.ClosedComplemented := by
    let eN : N₀ →L[𝕜] N :=
      (e.toContinuousLinearMap.comp N₀.subtypeL).codRestrict N fun x ↦ ⟨x.val, x.property, rfl⟩
    refine ⟨eN.comp (P.comp e.symm.toContinuousLinearMap), fun y ↦ ?_⟩
    rcases y with ⟨_, ⟨x, hx, rfl⟩⟩
    apply Subtype.ext
    change e (P (e.symm (e x))) = e x
    rw [e.symm_apply_apply]
    exact congrArg (fun z : N₀ ↦ e z.val) (hP ⟨x, hx⟩)
  exact ⟨N, hNM, hN_compl.isClosed, hN_inf, hN_compl⟩

/-- Continuous linear equivalences preserve subprojectivity in both directions. -/
theorem isSubprojective_congr (e : X ≃L[𝕜] Y) :
    IsSubprojective 𝕜 X ↔ IsSubprojective 𝕜 Y :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

/-- Every finite-dimensional normed space is vacuously subprojective. -/
theorem isSubprojective_of_moduleFinite [Module.Finite 𝕜 X] : IsSubprojective 𝕜 X :=
  fun _ _ hM_inf ↦ (hM_inf inferInstance).elim

end Basic

section Hilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every Hilbert space over `ℝ` or `ℂ` is subprojective: every closed subspace is orthogonally
complemented. -/
theorem isSubprojective_of_hilbert : IsSubprojective 𝕜 H := by
  intro M hM_closed hM_inf
  have : CompleteSpace M := hM_closed.completeSpace_coe
  exact ⟨M, le_rfl, hM_closed, hM_inf, ⟨M.orthogonalProjectionOnto, fun x ↦ by simp⟩⟩

end Hilbert

end NormedSpace

/-- Every Hilbert sequence space `ℓ^2(ι, 𝕜)` over `ℝ` or `ℂ` is subprojective. -/
theorem lp.isSubprojective_two {ι 𝕜 : Type*} [RCLike 𝕜] :
    NormedSpace.IsSubprojective 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
  NormedSpace.isSubprojective_of_hilbert

/-! ### Private Helpers: Linear Independence, Block Partitions, and Small Perturbations -/

section Helpers

private lemma not_finite_of_biorthogonal {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {N : Submodule 𝕜 X}
    (x : ℕ → X) (φ : ℕ → StrongDual 𝕜 X)
    (hφx : ∀ k j, φ k (x j) = if k = j then 1 else 0) (hxN : ∀ k, x k ∈ N) :
    ¬ Module.Finite 𝕜 N := fun _ ↦ by
  have hli : LinearIndependent 𝕜 (fun k : ℕ ↦ (⟨x k, hxN k⟩ : N)) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h0 : φ i (∑ j ∈ s, c j • x j) = 0 := by
      have hval : (∑ j ∈ s, c j • x j) = 0 := by simpa using congrArg Subtype.val hc
      rw [hval, map_zero]
    rw [map_sum] at h0
    have hsum : ∑ j ∈ s, φ i (c j • x j) = c i := by
      calc ∑ j ∈ s, φ i (c j • x j)
          = ∑ j ∈ s, if i = j then c j else 0 := Finset.sum_congr rfl fun j _ ↦ by
              rw [map_smul, hφx i j]; split_ifs <;> simp
        _ = c i := by simp [hi]
    rwa [hsum] at h0
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

private lemma not_finite_inf_ker {𝕜 X Y : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    [Module.Finite 𝕜 Y] {M : Submodule 𝕜 X} (hM : ¬ Module.Finite 𝕜 M) (f : X →ₗ[𝕜] Y) :
    ¬ Module.Finite 𝕜 (M ⊓ LinearMap.ker f : Submodule 𝕜 X) := fun _ ↦ by
  let g : M →ₗ[𝕜] Y := f.comp M.subtype
  have hker_eq : LinearMap.ker g ≃ₗ[𝕜] (M ⊓ LinearMap.ker f : Submodule 𝕜 X) :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite 𝕜 (LinearMap.ker g) := Module.Finite.equiv hker_eq.symm
  have : Module.Finite 𝕜 (M ⧸ LinearMap.ker g) := Module.Finite.equiv g.quotKerEquivRange.symm
  exact hM (Module.Finite.of_submodule_quotient (LinearMap.ker g))

private lemma exists_unit_mem_ker_of_not_finite {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    [Module.Finite 𝕜 Y] {M : Submodule 𝕜 X} (hM : ¬ Module.Finite 𝕜 M) (f : X →ₗ[𝕜] Y) :
    ∃ u ∈ M, ‖u‖ = 1 ∧ f u = 0 := by
  have hinf := not_finite_inf_ker hM f
  have hne : (M ⊓ LinearMap.ker f : Submodule 𝕜 X) ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hinf; exact hinf inferInstance
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  let c : 𝕜 := ((‖x‖ : ℝ) : 𝕜)⁻¹
  refine ⟨c • x, M.smul_mem c hx.1, ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x),
      inv_mul_cancel₀ hnx]
  · rw [map_smul, LinearMap.mem_ker.1 hx.2, smul_zero]

private lemma summable_half_pow_shift (d : ℕ) :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + d) := by
  have h : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + d)) = fun k ↦ (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k := by
    ext k; rw [pow_add, mul_comm]
  rw [h]
  exact summable_geometric_two.mul_left _

private lemma tsum_half_pow_shift (d : ℕ) :
    ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + d) = (1 / 2 : ℝ) ^ d * 2 := by
  have h : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + d)) = fun k ↦ (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ k := by
    ext k; rw [pow_add, mul_comm]
  rw [h, tsum_mul_left, tsum_geometric_two]

private lemma perturbation_summable_lt_one {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {b x : ℕ → X} {φ : ℕ → StrongDual 𝕜 X}
    (hφ : ∀ k, ‖φ k‖ ≤ 2) (hxb : ∀ k, ‖x k - b k‖ < (1 / 2 : ℝ) ^ (k + 4)) :
    (Summable fun k ↦ ‖φ k‖ * ‖b k - x k‖) ∧ ∑' k, ‖φ k‖ * ‖b k - x k‖ < 1 := by
  have hle : ∀ k, ‖φ k‖ * ‖b k - x k‖ ≤ 2 * (1 / 2 : ℝ) ^ (k + 4) := fun k ↦ by
    rw [norm_sub_rev]
    exact mul_le_mul (hφ k) (hxb k).le (norm_nonneg _) (by norm_num)
  have hs : Summable fun k ↦ ‖φ k‖ * ‖b k - x k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle ((summable_half_pow_shift 4).mul_left 2)
  refine ⟨hs, ?_⟩
  calc ∑' k, ‖φ k‖ * ‖b k - x k‖
      ≤ ∑' k, 2 * (1 / 2 : ℝ) ^ (k + 4) :=
        Summable.tsum_le_tsum hle hs ((summable_half_pow_shift 4).mul_left 2)
    _ = 2 * ∑' k, (1 / 2 : ℝ) ^ (k + 4) := tsum_mul_left
    _ = 1 / 4 := by rw [tsum_half_pow_shift 4]; norm_num
    _ < 1 := by norm_num

/-! #### Block Partitions of `ℕ` -/

private lemma exists_mem_Ico_of_strictMono {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) (i : ℕ) : ∃ k, m k ≤ i ∧ i < m (k + 1) := by
  classical
  have hmono : StrictMono m := strictMono_nat_of_lt_succ hm
  have hex : ∃ k, i < m (k + 1) := ⟨i, lt_of_le_of_lt (hmono.id_le i) (hm i)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0, hm0]; exact Nat.zero_le i
  · have hpos := Nat.pos_of_ne_zero h0
    have hmin := Nat.find_min hex (Nat.sub_lt hpos Nat.zero_lt_one)
    rw [Nat.sub_add_cancel hpos] at hmin
    omega

private noncomputable def blockOf {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) (i : ℕ) : ℕ :=
  Classical.choose (exists_mem_Ico_of_strictMono hm0 hm i)

private lemma mem_Ico_blockOf {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) (i : ℕ) :
    i ∈ Finset.Ico (m (blockOf hm0 hm i)) (m (blockOf hm0 hm i + 1)) :=
  Finset.mem_Ico.2 (Classical.choose_spec (exists_mem_Ico_of_strictMono hm0 hm i))

private lemma blockOf_eq_of_mem_Ico {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) {i k : ℕ} (hi : i ∈ Finset.Ico (m k) (m (k + 1))) :
    blockOf hm0 hm i = k := by
  have hmono : StrictMono m := strictMono_nat_of_lt_succ hm
  have hb := Finset.mem_Ico.1 (mem_Ico_blockOf hm0 hm i)
  have hk := Finset.mem_Ico.1 hi
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : m (blockOf hm0 hm i + 1) ≤ m k := hmono.monotone (by omega)
    omega
  · have : m (k + 1) ≤ m (blockOf hm0 hm i) := hmono.monotone (by omega)
    omega

private lemma blockOf_lt_iff {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) (i K : ℕ) :
    blockOf hm0 hm i < K ↔ i < m K := by
  have hmono : StrictMono m := strictMono_nat_of_lt_succ hm
  have hb := Finset.mem_Ico.1 (mem_Ico_blockOf hm0 hm i)
  refine ⟨fun hlt ↦ lt_of_lt_of_le hb.2 (hmono.monotone (Nat.succ_le_of_lt hlt)), fun hlt ↦ ?_⟩
  by_contra hge
  have := hmono.monotone (Nat.le_of_not_lt hge)
  omega

private lemma tendsto_blockOf_cofinite {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) : Tendsto (blockOf hm0 hm) cofinite cofinite := by
  intro s hs
  rw [Filter.mem_map, Filter.mem_cofinite]
  refine (hs.biUnion fun k _ ↦ (Finset.Ico (m k) (m (k + 1))).finite_toSet).subset fun i hi ↦ ?_
  exact Set.mem_biUnion hi (Finset.mem_coe.2 (mem_Ico_blockOf hm0 hm i))

private lemma biUnion_range_Ico_eq_range {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) (K : ℕ) :
    (Finset.range K).biUnion (fun k ↦ Finset.Ico (m k) (m (k + 1))) = Finset.range (m K) := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_range]
  refine ⟨fun ⟨k, hk, hi⟩ ↦ lt_of_lt_of_le (Finset.mem_Ico.1 hi).2
    ((strictMono_nat_of_lt_succ hm).monotone (Nat.succ_le_of_lt hk)),
    fun hi ↦ ⟨blockOf hm0 hm i, (blockOf_lt_iff hm0 hm i K).2 hi, mem_Ico_blockOf hm0 hm i⟩⟩

private lemma pairwiseDisjoint_Ico {m : ℕ → ℕ} (hm : ∀ k, m k < m (k + 1)) :
    Pairwise fun j k ↦ Disjoint (Finset.Ico (m j) (m (j + 1))) (Finset.Ico (m k) (m (k + 1))) := by
  have hmono : StrictMono m := strictMono_nat_of_lt_succ hm
  intro j k hjk
  rw [Finset.disjoint_left]
  intro i hj hk
  rw [Finset.mem_Ico] at hj hk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have : m (j + 1) ≤ m k := hmono.monotone (by omega)
    omega
  · have : m (k + 1) ≤ m j := hmono.monotone (by omega)
    omega

private lemma sum_block_eq_ite {𝕜 : Type*} [Semiring 𝕜] {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) {b : ℕ → ℕ → 𝕜}
    (hb : ∀ k i, i ∉ Finset.Ico (m k) (m (k + 1)) → b k i = 0)
    (c : ℕ → 𝕜) (s : Finset ℕ) (i : ℕ) :
    ∑ k ∈ s, c k * b k i =
      if blockOf hm0 hm i ∈ s then c (blockOf hm0 hm i) * b (blockOf hm0 hm i) i else 0 := by
  split_ifs with hi
  · exact Finset.sum_eq_single (blockOf hm0 hm i) (fun k _ hne ↦ by
      rw [hb k i fun hmem ↦ hne (blockOf_eq_of_mem_Ico hm0 hm hmem).symm, mul_zero])
      (fun h ↦ (h hi).elim)
  · exact Finset.sum_eq_zero fun k hk ↦ by
      rw [hb k i fun hmem ↦ hi (blockOf_eq_of_mem_Ico hm0 hm hmem ▸ hk), mul_zero]

/-! #### Small-Perturbation Automorphisms -/

private lemma norm_smulRight_le_mul {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (φ : StrongDual 𝕜 X) (v : X) :
    ‖φ.smulRight v‖ ≤ ‖φ‖ * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖φ y‖ * ‖v‖ ≤ (‖φ‖ * ‖y‖) * ‖v‖ := by gcongr; exact φ.le_opNorm y
      _ = ‖φ‖ * ‖v‖ * ‖y‖ := by ring

private lemma summable_smulRight_of_mul {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (φ : ℕ → StrongDual 𝕜 X) (v : ℕ → X) (hs : Summable fun k ↦ ‖φ k‖ * ‖v k‖) :
    Summable fun k ↦ (φ k).smulRight (v k) :=
  Summable.of_norm_bounded hs fun k ↦ norm_smulRight_le_mul (φ k) (v k)

private lemma norm_tsum_smulRight_le {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (φ : ℕ → StrongDual 𝕜 X) (v : ℕ → X) (hs : Summable fun k ↦ ‖φ k‖ * ‖v k‖) :
    ‖∑' k, (φ k).smulRight (v k)‖ ≤ ∑' k, ‖φ k‖ * ‖v k‖ := by
  have hs_norm : Summable fun k ↦ ‖(φ k).smulRight (v k)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ norm_smulRight_le_mul (φ k) (v k)) hs
  exact (norm_tsum_le_tsum_norm hs_norm).trans
    (Summable.tsum_le_tsum (fun k ↦ norm_smulRight_le_mul (φ k) (v k)) hs_norm hs)

private noncomputable def smallPerturbationEquiv {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b x : ℕ → X) (φ : ℕ → StrongDual 𝕜 X)
    (hs : Summable fun k ↦ ‖φ k‖ * ‖b k - x k‖)
    (hsum : ∑' k, ‖φ k‖ * ‖b k - x k‖ < 1) : X ≃L[𝕜] X :=
  ContinuousLinearEquiv.ofUnit
    (Units.oneSub (∑' k, (φ k).smulRight (b k - x k))
      ((norm_tsum_smulRight_le φ (fun k ↦ b k - x k) hs).trans_lt hsum))

private lemma smallPerturbationEquiv_apply {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b x : ℕ → X) (φ : ℕ → StrongDual 𝕜 X)
    (hs : Summable fun k ↦ ‖φ k‖ * ‖b k - x k‖)
    (hsum : ∑' k, ‖φ k‖ * ‖b k - x k‖ < 1) (y : X) :
    smallPerturbationEquiv b x φ hs hsum y = y - ∑' k, φ k y • (b k - x k) := by
  have hs_op := summable_smulRight_of_mul φ (fun k ↦ b k - x k) hs
  change (1 - ∑' k, (φ k).smulRight (b k - x k)) y = _
  simp only [sub_apply, one_apply_eq_self, tsum_apply hs_op, ContinuousLinearMap.smulRight_apply]

private lemma smallPerturbationEquiv_apply_basis {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b x : ℕ → X) (φ : ℕ → StrongDual 𝕜 X)
    (hφb : ∀ k j, φ k (b j) = if k = j then 1 else 0)
    (hs : Summable fun k ↦ ‖φ k‖ * ‖b k - x k‖)
    (hsum : ∑' k, ‖φ k‖ * ‖b k - x k‖ < 1) (j : ℕ) :
    smallPerturbationEquiv b x φ hs hsum (b j) = x j := by
  rw [smallPerturbationEquiv_apply]
  have hfun : (fun k ↦ φ k (b j) • (b k - x k)) = fun k ↦ if k = j then b j - x j else 0 := by
    ext k; rw [hφb k j]; split_ifs with h
    · subst h; simp
    · simp
  rw [hfun, tsum_ite_eq, sub_sub_cancel]

private lemma smallPerturbationEquiv_symm_mem_of_closed {𝕜 X : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {M : Submodule 𝕜 X} (hM : IsClosed (M : Set X))
    (b x : ℕ → X) (φ : ℕ → StrongDual 𝕜 X)
    (hs : Summable fun k ↦ ‖φ k‖ * ‖b k - x k‖)
    (hsum : ∑' k, ‖φ k‖ * ‖b k - x k‖ < 1)
    (hbxM : ∀ k, b k - x k ∈ M) {z : X} (hz : z ∈ M) :
    (smallPerturbationEquiv b x φ hs hsum).symm z ∈ M := by
  set T := smallPerturbationEquiv b x φ hs hsum
  have hs_op := summable_smulRight_of_mul φ (fun k ↦ b k - x k) hs
  have hsum_y : Summable fun k ↦ φ k (T.symm z) • (b k - x k) := by
    simpa [ContinuousLinearMap.smulRight_apply] using
      (ContinuousLinearMap.apply 𝕜 X (T.symm z)).summable hs_op
  have hR_mem : (∑' k, φ k (T.symm z) • (b k - x k)) ∈ M :=
    hM.mem_of_tendsto hsum_y.hasSum <| Eventually.of_forall fun s ↦
      M.sum_mem fun k _ ↦ M.smul_mem _ (hbxM k)
  have hTz : T.symm z - ∑' k, φ k (T.symm z) • (b k - x k) = z := by
    rw [← smallPerturbationEquiv_apply b x φ hs hsum (T.symm z), T.apply_symm_apply]
  rw [eq_add_of_sub_eq hTz]
  exact M.add_mem hz hR_mem

private lemma exists_closedComplemented_of_perturbation
    {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] {M : Submodule 𝕜 X} (hM : IsClosed (M : Set X))
    (Q : X →L[𝕜] X) (hQ_idem : ∀ y, Q (Q y) = Q y)
    (b x : ℕ → X) (φ : ℕ → StrongDual 𝕜 X)
    (hQb : ∀ k, Q (b k) = b k)
    (hQ_mem : ∀ y, Q y ∈ closure (Submodule.span 𝕜 (Set.range b) : Set X))
    (hφb : ∀ k j, φ k (b j) = if k = j then 1 else 0)
    (hxM : ∀ k, x k ∈ M)
    (hs : Summable fun k ↦ ‖φ k‖ * ‖b k - x k‖)
    (hsum : ∑' k, ‖φ k‖ * ‖b k - x k‖ < 1) :
    ∃ N : Submodule 𝕜 X, N ≤ M ∧ IsClosed (N : Set X) ∧ ¬ Module.Finite 𝕜 N ∧
      N.ClosedComplemented := by
  let T := smallPerturbationEquiv b x φ hs hsum
  have hTb : ∀ k, T (b k) = x k := smallPerturbationEquiv_apply_basis b x φ hφb hs hsum
  let P : X →L[𝕜] X := (T : X →L[𝕜] X).comp (Q.comp (T.symm : X →L[𝕜] X))
  have hP_idem : ∀ z, P (P z) = P z := fun z ↦ by
    simp only [P, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply, hQ_idem]
  let N : Submodule 𝕜 X := LinearMap.range (P : X →ₗ[𝕜] X)
  have hN_compl : N.ClosedComplemented :=
    ⟨P.codRestrict N fun z ↦ ⟨z, rfl⟩, fun ⟨_, ⟨w, rfl⟩⟩ ↦ Subtype.ext (hP_idem w)⟩
  have hNM : N ≤ M := by
    rintro _ ⟨w, rfl⟩
    have hspan : Submodule.span 𝕜 (Set.range b) ≤ M.comap T.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      change T (b k) ∈ M
      rw [hTb k]
      exact hxM k
    exact closure_minimal hspan (hM.preimage T.continuous) (hQ_mem (T.symm w))
  have hxN : ∀ k, x k ∈ N := fun k ↦ ⟨x k, by
    change T (Q (T.symm (x k))) = x k
    rw [← hTb k, T.symm_apply_apply, hQb k, hTb k]⟩
  have hN_inf : ¬ Module.Finite 𝕜 N :=
    not_finite_of_biorthogonal x (fun k ↦ (φ k).comp (T.symm : X →L[𝕜] X))
      (fun k j ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ← hTb j, T.symm_apply_apply, hφb k j]) hxN
  exact ⟨N, hNM, hN_compl.isClosed, hN_inf, hN_compl⟩

end Helpers

/-! ### Section 2: Pełczyński's Theorem for `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`) and `C₀(ℕ, 𝕜)` -/

section Pelczynski

private lemma exists_gliding_block_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hM_inf : ¬ Module.Finite 𝕜 M) (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ (m : ℕ) (u b : lp (fun _ : ℕ ↦ 𝕜) p),
      n < m ∧ u ∈ M ∧ ‖u‖ = 1 ∧ (∀ i ∉ Finset.Ico n m, b i = 0) ∧
      ‖u - b‖ < ε ∧ 1 / 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 1 := by
  let f : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun x i ↦ x i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨u, huM, hunorm, hfu⟩ := exists_unit_mem_ker_of_not_finite hM_inf f
  have hu_lt : ∀ i < n, u i = 0 := fun i hi ↦ congrFun hfu ⟨i, hi⟩
  have htend : Tendsto (fun m : ℕ ↦ ∑ i ∈ Finset.range m, lp.single p i (u i)) atTop (𝓝 u) :=
    (lp.hasSum_single hp u).comp (Filter.tendsto_atTop_atTop.2 fun s ↦
      ⟨s.sup id + 1, fun m hm i hi ↦
        Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hi) hm)⟩)
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.1 htend ε hε
  let m : ℕ := max (n + 1) m₀
  let b : lp (fun _ : ℕ ↦ 𝕜) p := ∑ i ∈ Finset.range m, lp.single p i (u i)
  have hb_eq : b = (lp.unconditionalBasis hp).proj (Finset.Ico n m) u := by
    ext i
    rw [lp.unconditionalBasis_proj_apply]
    simp only [b, FunLike.coe_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply]
    rw [Finset.sum_ite_eq (Finset.range m) i (fun j ↦ u j)]
    by_cases hi : i < m
    · by_cases hin : n ≤ i <;> simp [Finset.mem_range, Finset.mem_Ico, hi, hin,
        fun h ↦ hu_lt i (Nat.lt_of_not_ge h)]
    · simp [Finset.mem_range, Finset.mem_Ico, hi]
  have hdist : ‖u - b‖ < ε := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact hm₀ m (le_max_right _ _)
  have hbnorm_le : ‖b‖ ≤ 1 := by
    rw [hb_eq]
    calc ‖(lp.unconditionalBasis hp).proj (Finset.Ico n m) u‖
        ≤ ‖(lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).proj (Finset.Ico n m)‖ * ‖u‖ :=
          ContinuousLinearMap.le_opNorm _ u
      _ ≤ 1 * 1 := by
          gcongr
          · exact lp.norm_unconditionalBasis_proj_le hp _
          · exact hunorm.le
      _ = 1 := one_mul 1
  exact ⟨m, u, b, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), huM, hunorm,
    fun i hi ↦ by rw [hb_eq, lp.unconditionalBasis_proj_apply]; simp [hi],
    hdist, by linarith [norm_le_norm_sub_add u b], hbnorm_le⟩

private lemma exists_blockProjection_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) {m : ℕ → ℕ} (hm0 : m 0 = 0) (hm : ∀ k, m k < m (k + 1))
    {b : ℕ → lp (fun _ : ℕ ↦ 𝕜) p} (hb_supp : ∀ k i, i ∉ Finset.Ico (m k) (m (k + 1)) → b k i = 0)
    (hb_ge : ∀ k, 1 / 2 ≤ ‖b k‖) (hb_le : ∀ k, ‖b k‖ ≤ 1) :
    ∃ (Q : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p)
      (φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p)),
      (∀ y, Q (Q y) = Q y) ∧ (∀ k, Q (b k) = b k) ∧
      (∀ y, Q y ∈ closure (Submodule.span 𝕜 (Set.range b) : Set _)) ∧
      (∀ k j, φ k (b j) = if k = j then 1 else 0) ∧ (∀ k, ‖φ k‖ ≤ 2) := by
  classical
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  let Pblk : ℕ → lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    fun k ↦ (lp.unconditionalBasis hp).proj (Finset.Ico (m k) (m (k + 1)))
  have hPblk_b : ∀ k j, Pblk k (b j) = if k = j then b k else 0 := fun k j ↦ by
    ext i
    rw [lp.unconditionalBasis_proj_apply]
    by_cases hk : k = j
    · subst hk; by_cases hi : i ∈ Finset.Ico (m k) (m (k + 1))
      · simp [hi]
      · simp [hi, hb_supp k i hi]
    · by_cases hi : i ∈ Finset.Ico (m k) (m (k + 1))
      · simp [hk, hi, hb_supp j i (Finset.disjoint_left.1 (pairwiseDisjoint_Ico hm hk) hi)]
      · simp [hk, hi]
  have hdual : ∀ k, ∃ g : StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p), ‖g‖ = 1 ∧ g (b k) = ‖b k‖ :=
    fun k ↦ exists_dual_vector 𝕜 (b k) (by linarith [hb_ge k])
  let φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) :=
    fun k ↦ (((‖b k‖ : ℝ) : 𝕜)⁻¹ • (hdual k).choose).comp (Pblk k)
  have hφ_comp : ∀ k y, φ k (Pblk k y) = φ k y := fun k y ↦ by
    have hPP : Pblk k (Pblk k y) = Pblk k y := by
      ext i; simp only [Pblk, lp.unconditionalBasis_proj_apply]; split_ifs <;> rfl
    simp only [φ, ContinuousLinearMap.comp_apply, hPP]
  have hφb : ∀ k j, φ k (b j) = if k = j then 1 else 0 := fun k j ↦ by
    simp only [φ, ContinuousLinearMap.comp_apply, smul_apply, hPblk_b k j]
    split_ifs with h
    · subst h
      rw [(hdual k).choose_spec.2, smul_eq_mul, inv_mul_cancel₀]
      exact mod_cast (show (‖b k‖ : ℝ) ≠ 0 by linarith [hb_ge k])
    · simp
  have hφ_bound : ∀ k y, ‖φ k y‖ ≤ 2 * ‖Pblk k y‖ := fun k y ↦ by
    simp only [φ, ContinuousLinearMap.comp_apply, smul_apply, norm_smul,
      norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    have hg : ‖(hdual k).choose (Pblk k y)‖ ≤ ‖Pblk k y‖ := by
      simpa [(hdual k).choose_spec.1] using (hdual k).choose.le_opNorm (Pblk k y)
    have hinv : ‖b k‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [hb_ge k]) (by norm_num)]; linarith [hb_ge k]
    gcongr
  have hφ_norm : ∀ k, ‖φ k‖ ≤ 2 := fun k ↦
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦
      (hφ_bound k y).trans (by
        gcongr
        calc ‖Pblk k y‖ ≤ ‖Pblk k‖ * ‖y‖ := (Pblk k).le_opNorm y
          _ ≤ 1 * ‖y‖ := by gcongr; exact lp.norm_unconditionalBasis_proj_le hp _
          _ = ‖y‖ := one_mul _)
  let Qraw : lp (fun _ : ℕ ↦ 𝕜) p → ℕ → 𝕜 :=
    fun y i ↦ φ (blockOf hm0 hm i) y * b (blockOf hm0 hm i) i
  have hQ_rpow_sum : ∀ (y : lp (fun _ : ℕ ↦ 𝕜) p) (K : ℕ),
      ∑ i ∈ Finset.range (m K), ‖Qraw y i‖ ^ p.toReal ≤ (2 * ‖y‖) ^ p.toReal := fun y K ↦ by
    rw [← biUnion_range_Ico_eq_range hm0 hm K,
      Finset.sum_biUnion fun j _ k _ hjk ↦ pairwiseDisjoint_Ico hm hjk]
    have hblk : ∀ k, ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖Qraw y i‖ ^ p.toReal ≤
        2 ^ p.toReal * ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖y i‖ ^ p.toReal := fun k ↦ by
      have heq : ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖Qraw y i‖ ^ p.toReal =
          ‖φ k y‖ ^ p.toReal * ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖b k i‖ ^ p.toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by
          simp only [Qraw, blockOf_eq_of_mem_Ico hm0 hm hi, norm_mul,
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      have hb_sum : ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖b k i‖ ^ p.toReal ≤ 1 :=
        (lp.sum_rpow_le_norm_rpow hp0 (b k) _).trans
          ((Real.rpow_le_rpow (norm_nonneg _) (hb_le k) hp0.le).trans_eq (Real.one_rpow _))
      have hP_rpow : ‖Pblk k y‖ ^ p.toReal =
          ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖y i‖ ^ p.toReal := by
        have hPsum : Pblk k y = ∑ i ∈ Finset.Ico (m k) (m (k + 1)), lp.single p i (y i) := by
          ext i
          rw [lp.unconditionalBasis_proj_apply, FunLike.coe_sum, Finset.sum_apply]
          simp [lp.single_apply, Pi.single_apply]
        rw [hPsum, lp.norm_sum_single hp0]
      rw [heq]
      calc ‖φ k y‖ ^ p.toReal * ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖b k i‖ ^ p.toReal
          ≤ ‖φ k y‖ ^ p.toReal * 1 := by gcongr
        _ = ‖φ k y‖ ^ p.toReal := mul_one _
        _ ≤ (2 * ‖Pblk k y‖) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) (hφ_bound k y) hp0.le
        _ = 2 ^ p.toReal * ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖y i‖ ^ p.toReal := by
            rw [Real.mul_rpow (by norm_num) (norm_nonneg _), hP_rpow]
    calc ∑ k ∈ Finset.range K, ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖Qraw y i‖ ^ p.toReal
        ≤ ∑ k ∈ Finset.range K,
            (2 ^ p.toReal * ∑ i ∈ Finset.Ico (m k) (m (k + 1)), ‖y i‖ ^ p.toReal) :=
          Finset.sum_le_sum fun k _ ↦ hblk k
      _ = 2 ^ p.toReal * ∑ i ∈ Finset.range (m K), ‖y i‖ ^ p.toReal := by
          rw [← Finset.mul_sum, ← Finset.sum_biUnion fun j _ k _ hjk ↦ pairwiseDisjoint_Ico hm hjk,
            biUnion_range_Ico_eq_range hm0 hm K]
      _ ≤ 2 ^ p.toReal * ‖y‖ ^ p.toReal := by gcongr; exact lp.sum_rpow_le_norm_rpow hp0 y _
      _ = (2 * ‖y‖) ^ p.toReal := (Real.mul_rpow (by norm_num) (norm_nonneg _)).symm
  have hQ_finset : ∀ (y : lp (fun _ : ℕ ↦ 𝕜) p) (s : Finset ℕ),
      ∑ i ∈ s, ‖Qraw y i‖ ^ p.toReal ≤ (2 * ‖y‖) ^ p.toReal := fun y s ↦ by
    let K : ℕ := s.sup id + 1
    have hsK : s ⊆ Finset.range (m K) := fun i hi ↦ Finset.mem_range.2
      (lt_of_lt_of_le (lt_of_le_of_lt (Finset.le_sup (f := id) hi) (Nat.lt_succ_self _))
        ((strictMono_nat_of_lt_succ hm).id_le K))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsK fun _ _ _ ↦ by positivity).trans
      (hQ_rpow_sum y K)
  have hQ_memℓp : ∀ y, Memℓp (Qraw y) p := fun y ↦
    (memℓp_gen_iff hp0).2 (summable_of_sum_le (fun _ ↦ by positivity) (hQ_finset y))
  let Qlin : lp (fun _ : ℕ ↦ 𝕜) p →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    { toFun := fun y ↦ ⟨Qraw y, hQ_memℓp y⟩
      map_add' := fun y₁ y₂ ↦ by
        ext i; change Qraw (y₁ + y₂) i = Qraw y₁ i + Qraw y₂ i; simp [Qraw, add_mul]
      map_smul' := fun _ _ ↦ by ext i; simp [Qraw, mul_assoc] }
  let Q : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
    Qlin.mkContinuous 2 fun y ↦ lp.norm_le_of_forall_sum_le hp0 (by positivity) (hQ_finset y)
  have hQ_apply : ∀ y i, Q y i = Qraw y i := fun _ _ ↦ rfl
  have hPQ : ∀ k y, Pblk k (Q y) = φ k y • b k := fun k y ↦ by
    ext i; rw [lp.unconditionalBasis_proj_apply]
    split_ifs with hi
    · simp [hQ_apply, Qraw, blockOf_eq_of_mem_Ico hm0 hm hi]
    · simp [hb_supp k i hi]
  refine ⟨Q, φ, fun y ↦ ?_, fun k ↦ ?_, fun y ↦ ?_, hφb, hφ_norm⟩
  · ext i
    simp only [hQ_apply, Qraw]
    have hφQ : φ (blockOf hm0 hm i) (Q y) = φ (blockOf hm0 hm i) y := by
      rw [← hφ_comp, hPQ, map_smul, hφb]; simp
    rw [hφQ]
  · ext i
    simp only [hQ_apply, Qraw, hφb]
    split_ifs with h
    · rw [h, one_mul]
    · rw [zero_mul]
      exact (hb_supp k i fun hi ↦ h (blockOf_eq_of_mem_Ico hm0 hm hi)).symm
  · have htend : Tendsto (fun K : ℕ ↦ ∑ i ∈ Finset.range (m K), lp.single p i ((Q y) i))
        atTop (𝓝 (Q y)) :=
      (lp.hasSum_single hp (Q y)).comp (Filter.tendsto_atTop_atTop.2 fun s ↦
        ⟨s.sup id + 1, fun K hK i hi ↦ Finset.mem_range.2
          (lt_of_lt_of_le (lt_of_le_of_lt (Finset.le_sup (f := id) hi) hK)
            ((strictMono_nat_of_lt_succ hm).id_le K))⟩)
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun K ↦ ?_)
    have hsum_eq : ∑ i ∈ Finset.range (m K), lp.single p i ((Q y) i) =
        ∑ k ∈ Finset.range K, φ k y • b k := by
      ext i
      rw [FunLike.coe_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply]
      simp only [lp.single_apply, Pi.single_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_ite_eq (Finset.range (m K)) i (fun j ↦ (Q y) j),
        sum_block_eq_ite hm0 hm hb_supp (fun k ↦ φ k y) (Finset.range K) i]
      simp only [Finset.mem_range, blockOf_lt_iff hm0 hm i K, hQ_apply, Qraw]
    rw [hsum_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **Pełczyński's theorem (1960) for `ℓ^p(ℕ, 𝕜)`**: for `1 ≤ p < ∞`, the sequence space
`ℓ^p(ℕ, 𝕜)` over `ℝ` or `ℂ` is subprojective. -/
theorem lp.isSubprojective {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    NormedSpace.IsSubprojective 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) := by
  classical
  intro M hM_closed hM_inf
  let step : ∀ k n : ℕ, { t : ℕ × lp (fun _ : ℕ ↦ 𝕜) p × lp (fun _ : ℕ ↦ 𝕜) p //
      n < t.1 ∧ t.2.1 ∈ M ∧ ‖t.2.1‖ = 1 ∧ (∀ i ∉ Finset.Ico n t.1, t.2.2 i = 0) ∧
      ‖t.2.1 - t.2.2‖ < (1 / 2 : ℝ) ^ (k + 4) ∧ 1 / 2 ≤ ‖t.2.2‖ ∧ ‖t.2.2‖ ≤ 1 } := fun k n ↦ by
    have hε2 : (1 / 2 : ℝ) ^ (k + 4) ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by positivity) (by norm_num)
        (show 1 ≤ k + 4 by omega)
    have hex := exists_gliding_block_lp hp hM_inf n (by positivity) hε2
    exact ⟨(hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose),
      hex.choose_spec.choose_spec.choose_spec⟩
  let m : ℕ → ℕ := Nat.rec 0 fun k mk ↦ (step k mk).val.1
  let x : ℕ → lp (fun _ : ℕ ↦ 𝕜) p := fun k ↦ (step k (m k)).val.2.1
  let b : ℕ → lp (fun _ : ℕ ↦ 𝕜) p := fun k ↦ (step k (m k)).val.2.2
  obtain ⟨Q, φ, hQ_idem, hQb, hQ_mem, hφb, hφ_norm⟩ :=
    exists_blockProjection_lp hp (m := m) rfl (fun k ↦ (step k (m k)).property.1)
      (fun k ↦ (step k (m k)).property.2.2.2.1) (fun k ↦ (step k (m k)).property.2.2.2.2.2.1)
      (fun k ↦ (step k (m k)).property.2.2.2.2.2.2)
  obtain ⟨hs, hsum⟩ :=
    perturbation_summable_lt_one hφ_norm (fun k ↦ (step k (m k)).property.2.2.2.2.1)
  exact exists_closedComplemented_of_perturbation hM_closed Q hQ_idem b x φ hQb hQ_mem hφb
    (fun k ↦ (step k (m k)).property.2.1) hs hsum

/-! #### Gliding-Hump Block Extraction in `C₀(ℕ, 𝕜)` (Shared with Whitley's Theorem) -/

private lemma exists_gliding_block_c0 {𝕜 : Type*} [RCLike 𝕜]
    {M : Submodule 𝕜 C₀(ℕ, 𝕜)} (hM_inf : ¬ Module.Finite 𝕜 M)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∃ (m : ℕ) (u b : C₀(ℕ, 𝕜)) (idx : ℕ),
      n < m ∧ u ∈ M ∧ ‖u‖ = 1 ∧ (∀ i ∉ Finset.Ico n m, b i = 0) ∧
      ‖u - b‖ < ε ∧ 1 / 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 1 ∧ idx ∈ Finset.Ico n m ∧ ‖b idx‖ = ‖b‖ := by
  let f : C₀(ℕ, 𝕜) →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun x i ↦ x i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨u, huM, hunorm, hfu⟩ := exists_unit_mem_ker_of_not_finite hM_inf f
  have hu_lt : ∀ i < n, u i = 0 := fun i hi ↦ congrFun hfu ⟨i, hi⟩
  have htend : Tendsto (fun m : ℕ ↦ ZeroAtInftyContinuousMap.indicatorCLM 𝕜
      (Finset.range m : Set ℕ) u) atTop (𝓝 u) :=
    ZeroAtInftyContinuousMap.tendsto_indicatorCLM 𝕜
      (fun i ↦ Filter.eventually_atTop.2 ⟨i + 1, fun m hm ↦ Finset.mem_range.2 hm⟩) u
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.1 htend ε hε
  let m : ℕ := max (n + 1) m₀
  let b : C₀(ℕ, 𝕜) := ZeroAtInftyContinuousMap.indicatorCLM 𝕜 (Finset.range m : Set ℕ) u
  have hb_supp : ∀ i ∉ Finset.Ico n m, b i = 0 := fun i hi ↦ by
    simp only [b, ZeroAtInftyContinuousMap.coe_indicatorCLM, Set.indicator_apply,
      Finset.mem_coe, Finset.mem_range]
    split_ifs with him
    · exact hu_lt i (by rw [Finset.mem_Ico] at hi; omega)
    · rfl
  have hdist : ‖u - b‖ < ε := by
    rw [norm_sub_rev, ← dist_eq_norm]; exact hm₀ m (le_max_right _ _)
  have hbnorm_le : ‖b‖ ≤ 1 :=
    (ZeroAtInftyContinuousMap.norm_indicatorCLM_apply_le _ u).trans hunorm.le
  have hbnorm_ge : 1 / 2 ≤ ‖b‖ := by linarith [norm_le_norm_sub_add u b]
  obtain ⟨idx, hidx⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm b
  have hidx_mem : idx ∈ Finset.Ico n m := by
    by_contra hnot; rw [hb_supp idx hnot, norm_zero] at hidx; linarith
  exact ⟨m, u, b, idx, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _),
    huM, hunorm, hb_supp, hdist, hbnorm_ge, hbnorm_le, hidx_mem, hidx⟩

private lemma exists_gliding_blocks_c0 {𝕜 : Type*} [RCLike 𝕜]
    {M : Submodule 𝕜 C₀(ℕ, 𝕜)} (hM_inf : ¬ Module.Finite 𝕜 M) :
    ∃ (m : ℕ → ℕ) (x b : ℕ → C₀(ℕ, 𝕜)) (idx : ℕ → ℕ),
      m 0 = 0 ∧ (∀ k, m k < m (k + 1)) ∧ (∀ k, x k ∈ M) ∧ (∀ k, ‖x k‖ = 1) ∧
      (∀ k, ∀ i ∉ Finset.Ico (m k) (m (k + 1)), b k i = 0) ∧
      (∀ k, ‖x k - b k‖ < (1 / 2 : ℝ) ^ (k + 4)) ∧
      (∀ k, 1 / 2 ≤ ‖b k‖) ∧ (∀ k, ‖b k‖ ≤ 1) ∧
      (∀ k, idx k ∈ Finset.Ico (m k) (m (k + 1))) ∧ (∀ k, ‖b k (idx k)‖ = ‖b k‖) := by
  let step : ∀ k n : ℕ, { t : ℕ × C₀(ℕ, 𝕜) × C₀(ℕ, 𝕜) × ℕ //
      n < t.1 ∧ t.2.1 ∈ M ∧ ‖t.2.1‖ = 1 ∧ (∀ i ∉ Finset.Ico n t.1, t.2.2.1 i = 0) ∧
      ‖t.2.1 - t.2.2.1‖ < (1 / 2 : ℝ) ^ (k + 4) ∧ 1 / 2 ≤ ‖t.2.2.1‖ ∧ ‖t.2.2.1‖ ≤ 1 ∧
      t.2.2.2 ∈ Finset.Ico n t.1 ∧ ‖t.2.2.1 t.2.2.2‖ = ‖t.2.2.1‖ } := fun k n ↦ by
    have hε2 : (1 / 2 : ℝ) ^ (k + 4) ≤ 1 / 2 := by
      simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by positivity) (by norm_num)
        (show 1 ≤ k + 4 by omega)
    have hex := exists_gliding_block_c0 hM_inf n (by positivity) hε2
    exact ⟨(hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
      hex.choose_spec.choose_spec.choose_spec.choose),
      hex.choose_spec.choose_spec.choose_spec.choose_spec⟩
  let m : ℕ → ℕ := Nat.rec 0 fun k mk ↦ (step k mk).val.1
  exact ⟨m, fun k ↦ (step k (m k)).val.2.1, fun k ↦ (step k (m k)).val.2.2.1,
    fun k ↦ (step k (m k)).val.2.2.2, rfl, fun k ↦ (step k (m k)).property.1,
    fun k ↦ (step k (m k)).property.2.1, fun k ↦ (step k (m k)).property.2.2.1,
    fun k ↦ (step k (m k)).property.2.2.2.1, fun k ↦ (step k (m k)).property.2.2.2.2.1,
    fun k ↦ (step k (m k)).property.2.2.2.2.2.1, fun k ↦ (step k (m k)).property.2.2.2.2.2.2.1,
    fun k ↦ (step k (m k)).property.2.2.2.2.2.2.2.1,
      fun k ↦ (step k (m k)).property.2.2.2.2.2.2.2.2⟩

/-- **Pełczyński's theorem (1960) for `C₀(ℕ, 𝕜)`**: the space `C₀(ℕ, 𝕜)` of scalar sequences
vanishing at infinity over `ℝ` or `ℂ` is subprojective. -/
theorem ZeroAtInftyContinuousMap.isSubprojective {𝕜 : Type*} [RCLike 𝕜] :
    NormedSpace.IsSubprojective 𝕜 C₀(ℕ, 𝕜) := by
  classical
  intro M hM_closed hM_inf
  obtain ⟨m, x, b, idx, hm0, hm, hxM, _, hb_supp, hxb, hb_ge, hb_le, hidx_mem, hidx_norm⟩ :=
    exists_gliding_blocks_c0 hM_inf
  have hidx_inj : Function.Injective idx := fun j k hjk ↦ by
    by_contra hne
    exact (Finset.disjoint_left.1 (pairwiseDisjoint_Ico hm hne) (hidx_mem j)) (hjk ▸ hidx_mem k)
  let φ : ℕ → StrongDual 𝕜 C₀(ℕ, 𝕜) :=
    fun k ↦ (b k (idx k))⁻¹ • ZeroAtInftyContinuousMap.evalCLM 𝕜 (idx k)
  have hφb : ∀ k j, φ k (b j) = if k = j then 1 else 0 := fun k j ↦ by
    simp only [φ, _root_.smul_apply, ZeroAtInftyContinuousMap.evalCLM_apply, smul_eq_mul]
    split_ifs with h
    · subst h; exact inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [hidx_norm k]; linarith [hb_ge k]))
    · rw [hb_supp j (idx k) (Finset.disjoint_left.1 (pairwiseDisjoint_Ico hm h) (hidx_mem k)),
        mul_zero]
  have hφ_apply_le : ∀ k (y : C₀(ℕ, 𝕜)), ‖φ k y‖ ≤ 2 * ‖y (idx k)‖ := fun k y ↦ by
    simp only [φ, _root_.smul_apply, ZeroAtInftyContinuousMap.evalCLM_apply, smul_eq_mul,
      norm_mul, norm_inv, hidx_norm k]
    have hinv : ‖b k‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [hb_ge k]) (by norm_num)]; linarith [hb_ge k]
    gcongr
  have hφ_norm : ∀ k, ‖φ k‖ ≤ 2 := fun k ↦
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦
      (hφ_apply_le k y).trans (by gcongr; exact ZeroAtInftyContinuousMap.norm_coe_le_norm y _)
  let Qraw : C₀(ℕ, 𝕜) → ℕ → 𝕜 :=
    fun y i ↦ φ (blockOf hm0 hm i) y * b (blockOf hm0 hm i) i
  have hQ_tendsto : ∀ y, Tendsto (Qraw y) cofinite (𝓝 0) := fun y ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcomp : Tendsto (fun i ↦ 2 * ‖y (idx (blockOf hm0 hm i))‖) cofinite (𝓝 0) := by
      have hy0 : Tendsto (fun j ↦ ‖y j‖) cofinite (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1 y.tendsto_cofinite
      simpa using
        (hy0.comp (hidx_inj.tendsto_cofinite.comp (tendsto_blockOf_cofinite hm0 hm))).const_mul 2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hcomp
    simp only [Qraw, norm_mul]
    calc ‖φ (blockOf hm0 hm i) y‖ * ‖b (blockOf hm0 hm i) i‖
        ≤ (2 * ‖y (idx (blockOf hm0 hm i))‖) * 1 := by
          gcongr
          · exact hφ_apply_le _ y
          · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm _ _).trans (hb_le _)
      _ = 2 * ‖y (idx (blockOf hm0 hm i))‖ := mul_one _
  let Qlin : C₀(ℕ, 𝕜) →ₗ[𝕜] C₀(ℕ, 𝕜) :=
    { toFun := fun y ↦ ZeroAtInftyContinuousMap.mkOfDiscrete (Qraw y) (hQ_tendsto y)
      map_add' := fun _ _ ↦ by ext i; simp [Qraw, add_mul]
      map_smul' := fun _ _ ↦ by ext i; simp [Qraw, mul_assoc] }
  let Q : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
    Qlin.mkContinuous 2 fun y ↦
      (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun i ↦ by
        simp only [Qlin, LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
          Qraw, norm_mul]
        calc ‖φ (blockOf hm0 hm i) y‖ * ‖b (blockOf hm0 hm i) i‖
            ≤ (2 * ‖y‖) * 1 := by
              gcongr
              · exact (hφ_apply_le _ y).trans
                  (by gcongr; exact ZeroAtInftyContinuousMap.norm_coe_le_norm y _)
              · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm _ _).trans (hb_le _)
          _ = 2 * ‖y‖ := mul_one _
  have hQ_apply : ∀ y i, Q y i = Qraw y i := fun y i ↦ by simp [Q, Qlin]
  have hQ_idem : ∀ y, Q (Q y) = Q y := fun y ↦ by
    ext i
    simp only [hQ_apply, Qraw]
    set k := blockOf hm0 hm i
    have hφQ : φ k (Q y) = φ k y := by
      conv_lhs => simp only [φ, _root_.smul_apply, ZeroAtInftyContinuousMap.evalCLM_apply,
        smul_eq_mul]
      rw [hQ_apply]
      dsimp only [Qraw]
      rw [blockOf_eq_of_mem_Ico hm0 hm (hidx_mem k)]
      have hbk : b k (idx k) ≠ 0 := norm_ne_zero_iff.1 (by rw [hidx_norm k]; linarith [hb_ge k])
      rw [← mul_assoc, mul_comm (b k (idx k))⁻¹ (φ k y), mul_assoc, inv_mul_cancel₀ hbk, mul_one]
    rw [hφQ]
  have hQb : ∀ k, Q (b k) = b k := fun k ↦ by
    ext i
    simp only [hQ_apply, Qraw, hφb]
    split_ifs with h
    · rw [h, one_mul]
    · rw [zero_mul]
      exact (hb_supp k i fun hi ↦ h (blockOf_eq_of_mem_Ico hm0 hm hi)).symm
  have hQ_mem : ∀ y, Q y ∈ closure (Submodule.span 𝕜 (Set.range b) : Set _) := fun y ↦ by
    have htend : Tendsto (fun K : ℕ ↦ ZeroAtInftyContinuousMap.indicatorCLM 𝕜
        (Finset.range (m K) : Set ℕ) (Q y)) atTop (𝓝 (Q y)) :=
      ZeroAtInftyContinuousMap.tendsto_indicatorCLM 𝕜 (fun i ↦
        Filter.eventually_atTop.2 ⟨i + 1, fun K hK ↦
          Finset.mem_range.2 (lt_of_lt_of_le hK ((strictMono_nat_of_lt_succ hm).id_le K))⟩) (Q y)
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun K ↦ ?_)
    have hsum_eq : ZeroAtInftyContinuousMap.indicatorCLM 𝕜 (Finset.range (m K) : Set ℕ) (Q y) =
        ∑ k ∈ Finset.range K, φ k y • b k := by
      ext i
      rw [← ZeroAtInftyContinuousMap.evalCLM_apply 𝕜 i (∑ k ∈ Finset.range K, φ k y • b k),
        map_sum]
      simp only [ZeroAtInftyContinuousMap.coe_indicatorCLM, Set.indicator_apply, Finset.mem_coe,
        map_smul, ZeroAtInftyContinuousMap.evalCLM_apply, smul_eq_mul]
      rw [sum_block_eq_ite hm0 hm hb_supp (fun k ↦ φ k y) (Finset.range K) i]
      simp only [Finset.mem_range, blockOf_lt_iff hm0 hm i K, hQ_apply, Qraw]
    rw [hsum_eq]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨hs, hsum⟩ := perturbation_summable_lt_one hφ_norm hxb
  exact exists_closedComplemented_of_perturbation hM_closed Q hQ_idem b x φ hQb hQ_mem hφb
    hxM hs hsum

end Pelczynski

/-! ### Section 3: Oikhberg–Spinu Product Permanence (2015) -/

section OikhbergSpinu

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {δ : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ δ i) (h1 : ∀ i ∈ s, δ i ≤ 1) :
    1 - ∑ i ∈ s, δ i ≤ ∏ i ∈ s, (1 - δ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ δ a := h0 a (Finset.mem_insert_self a t)
    have ha1 : δ a ≤ 1 := h1 a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, δ i :=
      Finset.sum_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have := mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 1 - δ a)
    nlinarith

private lemma exists_mazur_step {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {M : Submodule 𝕜 (X × Y)}
    (hB : ∀ (r : ℕ) (ψ : Fin r → StrongDual 𝕜 (X × Y)) {c : ℝ}, 0 < c → c < 1 →
      ∃ z ∈ M, (∀ j, ψ j z = 0) ∧ ‖z.1‖ = 1 ∧ ‖z.2‖ < c)
    (F : Submodule 𝕜 X) [Module.Finite 𝕜 F]
    {δ c : ℝ} (hδ : 0 < δ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ z ∈ M, ‖z.1‖ = 1 ∧ ‖z.2‖ < c ∧
      ∀ u ∈ F, ∀ a : 𝕜, (1 - δ) * ‖u‖ ≤ ‖u + a • z.1‖ := by
  classical
  have hcomp : IsCompact (Metric.sphere (0 : F) 1) := isCompact_sphere (0 : F) 1
  obtain ⟨t, ht_cov⟩ := hcomp.elim_finite_subcover
    (fun v : Metric.sphere (0 : F) 1 ↦ Metric.ball v.val δ) (fun _ ↦ Metric.isOpen_ball)
    (fun v hv ↦ Set.mem_iUnion.2 ⟨⟨v, hv⟩, Metric.mem_ball_self hδ⟩)
  have hdual : ∀ v : t, ∃ φ : StrongDual 𝕜 X, ‖φ‖ = 1 ∧ φ v.val.val.val = ‖(v.val.val.val : X)‖ :=
    fun v ↦
    exists_dual_vector 𝕜 v.val.val.val (by
      have hv1 : ‖v.val.val‖ = 1 :=
        (dist_zero_right _).symm.trans (Metric.mem_sphere.1 v.val.property)
      have hv1' : ‖(v.val.val.val : X)‖ = 1 := hv1
      linarith)
  let e := Fintype.equivFin t
  let ψ : Fin (Fintype.card t) → StrongDual 𝕜 (X × Y) :=
    fun j ↦ ((hdual (e.symm j)).choose).comp (ContinuousLinearMap.fst 𝕜 X Y)
  obtain ⟨z, hzM, hψz, hz1, hz2⟩ := hB (Fintype.card t) ψ hc0 hc1
  refine ⟨z, hzM, hz1, hz2, fun u hu a ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu0
  let u' : F := ⟨((‖u‖ : ℝ) : 𝕜)⁻¹ • u, F.smul_mem _ hu⟩
  have hu'1 : u' ∈ Metric.sphere (0 : F) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖((‖u‖ : ℝ) : 𝕜)⁻¹ • u‖ = 1
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hnu.le, inv_mul_cancel₀ hnu.ne']
  obtain ⟨v, hv_mem, huv⟩ := Set.mem_iUnion₂.1 (ht_cov hu'1)
  have hv1 : ‖(v.val.val : X)‖ = 1 :=
    (dist_zero_right v.val).symm.trans (Metric.mem_sphere.1 v.property)
  have huv_norm : ‖(v.val.val : X) - u'.val‖ < δ := by
    simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using huv
  let φ := (hdual ⟨v, hv_mem⟩).choose
  have hφv : φ v.val.val = 1 := by rw [(hdual ⟨v, hv_mem⟩).choose_spec.2, hv1]; simp
  have hφz : φ z.1 = 0 := by simpa [ψ, e.symm_apply_apply] using hψz (e ⟨v, hv_mem⟩)
  let a' : 𝕜 := ((‖u‖ : ℝ) : 𝕜)⁻¹ * a
  have h1 : (1 : ℝ) ≤ ‖v.val.val + a' • z.1‖ := by
    calc (1 : ℝ) = ‖(1 : 𝕜)‖ := by simp
      _ = ‖φ (v.val.val + a' • z.1)‖ := by rw [map_add, map_smul, hφv, hφz, smul_zero, add_zero]
      _ ≤ ‖φ‖ * ‖v.val.val + a' • z.1‖ := φ.le_opNorm _
      _ = ‖v.val.val + a' • z.1‖ := by rw [(hdual ⟨v, hv_mem⟩).choose_spec.1, one_mul]
  have htri : ‖v.val.val + a' • z.1‖ ≤ ‖v.val.val - u'.val‖ + ‖u'.val + a' • z.1‖ := by
    calc ‖v.val.val + a' • z.1‖ = ‖(v.val.val - u'.val) + (u'.val + a' • z.1)‖ := by abel_nf
      _ ≤ ‖v.val.val - u'.val‖ + ‖u'.val + a' • z.1‖ := norm_add_le _ _
  have hunit : 1 - δ ≤ ‖u'.val + a' • z.1‖ := by linarith
  have hscale : ‖u'.val + a' • z.1‖ = ‖u‖⁻¹ * ‖u + a • z.1‖ := by
    have heq : u'.val + a' • z.1 = ((‖u‖ : ℝ) : 𝕜)⁻¹ • (u + a • z.1) := by
      simp [u', a', smul_add, mul_smul]
    rw [heq, norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hnu.le]
  rw [hscale] at hunit
  have := mul_le_mul_of_nonneg_left hunit hnu.le
  rw [← mul_assoc, mul_inv_cancel₀ hnu.ne', one_mul] at this
  linarith

private lemma prod_case_boundedBelow {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hY : NormedSpace.IsSubprojective 𝕜 Y) {M : Submodule 𝕜 (X × Y)}
    (hM_closed : IsClosed (M : Set (X × Y))) (hM_inf : ¬ Module.Finite 𝕜 M)
    {r : ℕ} (ψ : Fin r → StrongDual 𝕜 (X × Y)) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ z ∈ M, (∀ j, ψ j z = 0) → c * ‖z‖ ≤ ‖z.2‖) :
    ∃ N : Submodule 𝕜 (X × Y), N ≤ M ∧ IsClosed (N : Set (X × Y)) ∧
      ¬ Module.Finite 𝕜 N ∧ N.ClosedComplemented := by
  let Ψ : (X × Y) →ₗ[𝕜] (Fin r → 𝕜) :=
    { toFun := fun z j ↦ ψ j z
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  let M'' : Submodule 𝕜 (X × Y) := M ⊓ LinearMap.ker Ψ
  have hM''_closed : IsClosed (M'' : Set (X × Y)) := by
    have hker : (LinearMap.ker Ψ : Set (X × Y)) = ⋂ j : Fin r, (ψ j).ker := by
      ext z; simp [Ψ, funext_iff]
    exact hM_closed.inter (hker ▸ isClosed_iInter fun j ↦ (ψ j).isClosed_ker)
  have hM''_inf : ¬ Module.Finite 𝕜 M'' := not_finite_inf_ker hM_inf Ψ
  have : CompleteSpace M'' := hM''_closed.completeSpace_coe
  let π₂ : M'' →L[𝕜] Y := (ContinuousLinearMap.snd 𝕜 X Y).comp M''.subtypeL
  have hπ₂_anti : AntilipschitzWith ⟨c⁻¹, inv_nonneg.2 hc.le⟩ π₂ :=
    ContinuousLinearMap.antilipschitz_of_bound π₂ fun z ↦
      (le_inv_mul_iff₀ hc).2 (hbound z.val z.property.1 fun j ↦
        congrFun (LinearMap.mem_ker.1 z.property.2) j)
  have hR_closed : IsClosed (π₂.range : Set Y) :=
    (hπ₂_anti.isUniformInducing π₂.uniformContinuous).isComplete_range.isClosed
  let e : M'' ≃L[𝕜] π₂.range := by
    have : CompleteSpace π₂.range := hR_closed.completeSpace_coe
    exact ContinuousLinearEquiv.ofBijective (π₂.codRestrict π₂.range fun z ↦ ⟨z, rfl⟩)
      (LinearMap.ker_eq_bot.2 fun _ _ h ↦ hπ₂_anti.injective (congrArg Subtype.val h))
      (LinearMap.range_eq_top.2 fun ⟨_, ⟨z, rfl⟩⟩ ↦ ⟨z, rfl⟩)
  have hR_inf : ¬ Module.Finite 𝕜 π₂.range := fun _ ↦
    hM''_inf (Module.Finite.equiv e.symm.toLinearEquiv)
  obtain ⟨N₂, hN₂R, _, hN₂_inf, P₂, hP₂⟩ := hY π₂.range hR_closed hR_inf
  let incl : N₂ →L[𝕜] X × Y :=
    M''.subtypeL.comp ((e.symm : π₂.range →L[𝕜] M'').comp
      ((Submodule.inclusion hN₂R).mkContinuous 1 fun y ↦ by simp))
  have hincl_snd : ∀ y : N₂, (incl y).2 = y.val := fun y ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨y.val, hN₂R y.property⟩)
  have hincl_inj : Function.Injective incl := fun y₁ y₂ h ↦
    Subtype.ext (by rw [← hincl_snd y₁, ← hincl_snd y₂, h])
  let N : Submodule 𝕜 (X × Y) := LinearMap.range (incl : N₂ →ₗ[𝕜] X × Y)
  have hN_compl : N.ClosedComplemented := by
    let Q : (X × Y) →L[𝕜] N :=
      (incl.comp (P₂.comp (ContinuousLinearMap.snd 𝕜 X Y))).codRestrict N fun _ ↦ ⟨_, rfl⟩
    refine ⟨Q, ?_⟩
    rintro ⟨_, ⟨y, rfl⟩⟩
    apply Subtype.ext
    change incl (P₂ (incl y).2) = incl y
    rw [hincl_snd y, hP₂ y]
  exact ⟨N, fun _ ⟨y, hy⟩ ↦ hy ▸ (e.symm ⟨y.val, hN₂R y.property⟩).property.1, hN_compl.isClosed,
    fun _ ↦ hN₂_inf (Module.Finite.equiv (LinearEquiv.ofInjective (incl : N₂ →ₗ[𝕜] X × Y)
      hincl_inj).symm), hN_compl⟩

private lemma exists_mazur_basic_sequence {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {M : Submodule 𝕜 (X × Y)}
    (hB : ∀ (r : ℕ) (ψ : Fin r → StrongDual 𝕜 (X × Y)) {c : ℝ}, 0 < c → c < 1 →
      ∃ z ∈ M, (∀ j, ψ j z = 0) ∧ ‖z.1‖ = 1 ∧ ‖z.2‖ < c) :
    ∃ z : ℕ → X × Y, (∀ n, z n ∈ M) ∧ (∀ n, ‖(z n).2‖ < (1 / 2 : ℝ) ^ (n + 5)) ∧
      (∀ (m : ℕ) (a : ℕ → 𝕜) {k : ℕ}, k < m →
        ‖a k‖ ≤ 4 * ‖∑ j ∈ Finset.range m, a j • (z j).1‖) ∧
      LinearIndependent 𝕜 (fun n ↦ (z n).1) := by
  classical
  let nextStep : ∀ (n : ℕ) (xs : Fin n → X),
      { z : X × Y // z ∈ M ∧ ‖z.1‖ = 1 ∧ ‖z.2‖ < (1 / 2 : ℝ) ^ (n + 5) ∧
        ∀ u ∈ Submodule.span 𝕜 (Set.range xs), ∀ a : 𝕜,
          (1 - (1 / 2 : ℝ) ^ (n + 3)) * ‖u‖ ≤ ‖u + a • z.1‖ } := fun n xs ↦ by
    have : Module.Finite 𝕜 (Submodule.span 𝕜 (Set.range xs)) :=
      Module.Finite.span_of_finite 𝕜 (Set.finite_range xs)
    have hc1 : (1 / 2 : ℝ) ^ (n + 5) < 1 :=
      pow_lt_one₀ (by positivity) (by norm_num) (by omega)
    have hex := exists_mazur_step hB (Submodule.span 𝕜 (Set.range xs))
      (δ := (1 / 2 : ℝ) ^ (n + 3)) (c := (1 / 2 : ℝ) ^ (n + 5))
      (by positivity) (by positivity) hc1
    exact ⟨hex.choose, hex.choose_spec⟩
  let pref : ∀ n : ℕ, Fin n → X × Y := Nat.rec Fin.elim0 fun n prev ↦
    Fin.snoc prev (nextStep n (fun i ↦ (prev i).1)).val
  let z : ℕ → X × Y := fun n ↦ (nextStep n (fun i ↦ (pref n i).1)).val
  have hpref_eq : ∀ n (i : Fin n), pref n i = z i.val := by
    intro n; induction n with
    | zero => intro i; exact i.elim0
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · exact Fin.snoc_last _ _
      · have hstep : pref (n + 1) j.castSucc = pref n j :=
          Fin.snoc_castSucc (α := fun _ ↦ X × Y) (z n) (pref n) j
        rw [hstep, ih j]
  let x : ℕ → X := fun n ↦ (z n).1
  have hx_norm : ∀ n, ‖x n‖ = 1 := fun n ↦ (nextStep n _).property.2.1
  have hmazur_one : ∀ (n : ℕ) (a : ℕ → 𝕜),
      (1 - (1 / 2 : ℝ) ^ (n + 3)) * ‖∑ k ∈ Finset.range n, a k • x k‖ ≤
        ‖∑ k ∈ Finset.range (n + 1), a k • x k‖ := fun n a ↦ by
    rw [Finset.sum_range_succ]
    have hmem : ∑ k ∈ Finset.range n, a k • x k ∈
        Submodule.span 𝕜 (Set.range fun i : Fin n ↦ (pref n i).1) :=
      Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨k, Finset.mem_range.1 hk⟩, by simp [x, hpref_eq]⟩)
    exact (nextStep n _).property.2.2.2 _ hmem (a n)
  have hmazur : ∀ {n m : ℕ}, n ≤ m → ∀ a : ℕ → 𝕜,
      ‖∑ k ∈ Finset.range n, a k • x k‖ ≤ 2 * ‖∑ k ∈ Finset.range m, a k • x k‖ := by
    intro n m hnm a
    have hprod_le : (∏ k ∈ Finset.Ico n m, (1 - (1 / 2 : ℝ) ^ (k + 3))) *
        ‖∑ k ∈ Finset.range n, a k • x k‖ ≤ ‖∑ k ∈ Finset.range m, a k • x k‖ := by
      induction m, hnm using Nat.le_induction with
      | base => simp
      | succ m hnm ih =>
        rw [Finset.prod_Ico_succ_top hnm]
        have h1m : 0 ≤ 1 - (1 / 2 : ℝ) ^ (m + 3) := by
          have : (1 / 2 : ℝ) ^ (m + 3) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          linarith
        calc ((∏ k ∈ Finset.Ico n m, (1 - (1 / 2 : ℝ) ^ (k + 3))) *
              (1 - (1 / 2 : ℝ) ^ (m + 3))) * ‖∑ k ∈ Finset.range n, a k • x k‖
            = (1 - (1 / 2 : ℝ) ^ (m + 3)) *
                ((∏ k ∈ Finset.Ico n m, (1 - (1 / 2 : ℝ) ^ (k + 3))) *
                  ‖∑ k ∈ Finset.range n, a k • x k‖) := by ring
          _ ≤ (1 - (1 / 2 : ℝ) ^ (m + 3)) * ‖∑ k ∈ Finset.range m, a k • x k‖ := by gcongr
          _ ≤ ‖∑ k ∈ Finset.range (m + 1), a k • x k‖ := hmazur_one m a
    have hhalf : (1 / 2 : ℝ) ≤ ∏ k ∈ Finset.Ico n m, (1 - (1 / 2 : ℝ) ^ (k + 3)) := by
      have hbern := one_sub_sum_le_prod_one_sub (Finset.Ico n m)
        (δ := fun k ↦ (1 / 2 : ℝ) ^ (k + 3))
        (fun _ _ ↦ by positivity) (fun _ _ ↦ pow_le_one₀ (by positivity) (by norm_num))
      have hsum_le : ∑ k ∈ Finset.Ico n m, (1 / 2 : ℝ) ^ (k + 3) ≤ 1 / 4 :=
        ((summable_half_pow_shift 3).sum_le_tsum _ fun _ _ ↦ by positivity).trans_eq
          (by rw [tsum_half_pow_shift 3]; norm_num)
      linarith
    linarith [(mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)).trans hprod_le]
  have hcoeff : ∀ (m : ℕ) (a : ℕ → 𝕜) {k : ℕ}, k < m →
      ‖a k‖ ≤ 4 * ‖∑ j ∈ Finset.range m, a j • x j‖ := fun m a k hkm ↦ by
    have hdiff : a k • x k = (∑ j ∈ Finset.range (k + 1), a j • x j) -
        (∑ j ∈ Finset.range k, a j • x j) := by rw [Finset.sum_range_succ, add_sub_cancel_left]
    have htri : ‖a k • x k‖ ≤ ‖∑ j ∈ Finset.range (k + 1), a j • x j‖ +
        ‖∑ j ∈ Finset.range k, a j • x j‖ := hdiff ▸ norm_sub_le _ _
    rw [norm_smul, hx_norm k, mul_one] at htri
    linarith [hmazur (Nat.succ_le_of_lt hkm) a, hmazur hkm.le a]
  have hli : LinearIndependent 𝕜 x := by
    rw [linearIndependent_iff']
    intro s c hc k hk
    let m : ℕ := s.sup id + 1
    have hsm : s ⊆ Finset.range m := fun j hj ↦
      Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hj) (Nat.lt_succ_self _))
    let a : ℕ → 𝕜 := fun j ↦ if j ∈ s then c j else 0
    have hsum0 : ∑ j ∈ Finset.range m, a j • x j = 0 := by
      calc ∑ j ∈ Finset.range m, a j • x j
          = ∑ j ∈ s, a j • x j := (Finset.sum_subset hsm fun j _ hjs ↦ by simp [a, hjs]).symm
        _ = ∑ j ∈ s, c j • x j := Finset.sum_congr rfl fun j hj ↦ by simp [a, hj]
        _ = 0 := hc
    have h0 := hcoeff m a (Finset.mem_range.1 (hsm hk))
    rw [hsum0, norm_zero, mul_zero] at h0
    simpa [a, hk] using norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _))
  exact ⟨z, fun n ↦ (nextStep n _).property.1, fun n ↦ (nextStep n _).property.2.2.1, hcoeff, hli⟩

private lemma prod_case_mazurGraph {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hX : NormedSpace.IsSubprojective 𝕜 X) {M : Submodule 𝕜 (X × Y)}
    (hM_closed : IsClosed (M : Set (X × Y)))
    (hB : ∀ (r : ℕ) (ψ : Fin r → StrongDual 𝕜 (X × Y)) {c : ℝ}, 0 < c → c < 1 →
      ∃ z ∈ M, (∀ j, ψ j z = 0) ∧ ‖z.1‖ = 1 ∧ ‖z.2‖ < c) :
    ∃ N : Submodule 𝕜 (X × Y), N ≤ M ∧ IsClosed (N : Set (X × Y)) ∧
      ¬ Module.Finite 𝕜 N ∧ N.ClosedComplemented := by
  classical
  obtain ⟨z, hzM, hy_norm, hcoeff, hli⟩ := exists_mazur_basic_sequence hB
  let x : ℕ → X := fun n ↦ (z n).1
  let y : ℕ → Y := fun n ↦ (z n).2
  -- Extend `S₀ : span (range x) →L[𝕜] Y` (`x k ↦ y k`) to its closure `W`.
  let V : Submodule 𝕜 X := Submodule.span 𝕜 (Set.range x)
  let W : Submodule 𝕜 X := V.topologicalClosure
  let B : Module.Basis ℕ 𝕜 V := Module.Basis.span hli
  let S₀lin : V →ₗ[𝕜] Y := B.constr 𝕜 y
  have hB_val : ∀ k, (B k : X) = x k := fun k ↦ congrArg Subtype.val (Module.Basis.span_apply hli k)
  have hrepr : ∀ v : V, ∑ k ∈ (B.repr v).support, B.repr v k • B k = v := fun v ↦ by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using B.linearCombination_repr v
  have hS₀_bound : ∀ v : V, ‖S₀lin v‖ ≤ ‖v‖ := fun v ↦ by
    let c := B.repr v
    let m : ℕ := c.support.sup id + 1
    have hsub : c.support ⊆ Finset.range m := fun k hk ↦
      Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hk) (Nat.lt_succ_self _))
    have hv_eq : (v : X) = ∑ k ∈ Finset.range m, c k • x k := by
      have h1 : (v : X) = ∑ k ∈ c.support, c k • x k := by
        change V.subtype v = _
        rw [← hrepr v, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [map_smul]; exact congrArg (c k • ·) (hB_val k)
      rw [h1]
      exact Finset.sum_subset hsub fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.1 hk]
    have hSv_eq : S₀lin v = ∑ k ∈ Finset.range m, c k • y k := by
      conv_lhs => rw [← hrepr v]
      rw [map_sum]
      have h2 : ∑ k ∈ c.support, S₀lin (c k • B k) = ∑ k ∈ c.support, c k • y k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Module.Basis.constr_basis]
      rw [h2]
      exact Finset.sum_subset hsub fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.1 hk]
    rw [hSv_eq]
    calc ‖∑ k ∈ Finset.range m, c k • y k‖
        ≤ ∑ k ∈ Finset.range m, ‖c k‖ * ‖y k‖ :=
          (norm_sum_le _ _).trans (by simp [norm_smul])
      _ ≤ ∑ k ∈ Finset.range m, (4 * ‖(v : X)‖) * (1 / 2 : ℝ) ^ (k + 5) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul
            (hv_eq ▸ hcoeff m (fun j ↦ c j) (Finset.mem_range.1 hk))
            (hy_norm k).le (norm_nonneg _) (by positivity)
      _ = 4 * ‖(v : X)‖ * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + 5) := by rw [← Finset.mul_sum]
      _ ≤ 4 * ‖(v : X)‖ * ∑' k, (1 / 2 : ℝ) ^ (k + 5) := by
          gcongr; exact (summable_half_pow_shift 5).sum_le_tsum _ fun _ _ ↦ by positivity
      _ = 4 * ‖(v : X)‖ * (1 / 16) := by rw [tsum_half_pow_shift 5]; norm_num
      _ ≤ ‖v‖ := by change _ ≤ ‖(v : X)‖; linarith [norm_nonneg (v : X)]
  let S₀ : V →L[𝕜] Y := S₀lin.mkContinuous 1 fun v ↦ by simpa using hS₀_bound v
  let inclVW : V →L[𝕜] W := (Submodule.inclusion V.le_topologicalClosure).mkContinuous 1
    fun _ ↦ by simp
  have hdVW : DenseRange inclVW := fun w ↦ Metric.mem_closure_iff.2 fun ε hε ↦ by
    obtain ⟨u, huV, hwu⟩ := Metric.mem_closure_iff.1 w.property ε hε
    exact ⟨inclVW ⟨u, huV⟩, ⟨⟨u, huV⟩, rfl⟩, hwu⟩
  have huiVW : IsUniformInducing inclVW :=
    (AddMonoidHomClass.isometry_of_norm inclVW fun _ ↦ rfl).isUniformInducing
  let S : W →L[𝕜] Y := S₀.extend inclVW
  have hgraph_mem : ∀ w : W, (w.val, S w) ∈ M := fun w ↦
    hdVW.induction_on w (hM_closed.preimage (continuous_subtypeVal.prodMk S.continuous)) fun v ↦ by
      change (v.val, S (inclVW v)) ∈ M
      rw [ContinuousLinearMap.extend_eq S₀ hdVW huiVW v]
      have hpair : (v.val, S₀ v) = ∑ k ∈ (B.repr v).support, B.repr v k • z k := by
        apply Prod.ext
        · change V.subtype v = (∑ k ∈ (B.repr v).support, B.repr v k • z k).1
          conv_lhs => rw [← hrepr v]
          rw [map_sum, Prod.fst_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [map_smul]; exact congrArg (B.repr v k • ·) (hB_val k)
        · change S₀lin v = (∑ k ∈ (B.repr v).support, B.repr v k • z k).2
          conv_lhs => rw [← hrepr v]
          rw [map_sum, Prod.snd_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [map_smul, Module.Basis.constr_basis]; rfl
      rw [hpair]
      exact M.sum_mem fun k _ ↦ M.smul_mem _ (hzM k)
  have hW_inf : ¬ Module.Finite 𝕜 W := fun _ ↦
    Module.Finite.not_linearIndependent_of_infinite _
      (hli.of_comp W.subtype : LinearIndependent 𝕜
        (fun k : ℕ ↦ (⟨x k, V.le_topologicalClosure (Submodule.subset_span ⟨k, rfl⟩)⟩ : W)))
  obtain ⟨N₁, hN₁W, _, hN₁_inf, P₁, hP₁⟩ := hX W V.isClosed_topologicalClosure hW_inf
  let G : N₁ →L[𝕜] X × Y :=
    N₁.subtypeL.prod (S.comp ((Submodule.inclusion hN₁W).mkContinuous 1 fun _ ↦ by simp))
  have hG_inj : Function.Injective G := fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)
  let N : Submodule 𝕜 (X × Y) := LinearMap.range (G : N₁ →ₗ[𝕜] X × Y)
  have hN_compl : N.ClosedComplemented := by
    let Q : (X × Y) →L[𝕜] N :=
      (G.comp (P₁.comp (ContinuousLinearMap.fst 𝕜 X Y))).codRestrict N fun _ ↦ ⟨_, rfl⟩
    refine ⟨Q, ?_⟩
    rintro ⟨_, ⟨w, rfl⟩⟩
    apply Subtype.ext
    change G (P₁ (G w).1) = G w
    have hGw1 : (G w).1 = w.val := rfl
    rw [hGw1, hP₁ w]
  exact ⟨N, fun _ ⟨w, hw⟩ ↦ hw ▸ hgraph_mem ⟨w.val, hN₁W w.property⟩, hN_compl.isClosed,
    fun _ ↦ hN₁_inf (Module.Finite.equiv (LinearEquiv.ofInjective (G : N₁ →ₗ[𝕜] X × Y)
      hG_inj).symm), hN_compl⟩

/-- **Oikhberg–Spinu product permanence theorem (2015)**: the Cartesian product of two
subprojective Banach spaces over `ℝ` or `ℂ` is subprojective. -/
theorem NormedSpace.IsSubprojective.prod {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (hX : IsSubprojective 𝕜 X) (hY : IsSubprojective 𝕜 Y) :
    IsSubprojective 𝕜 (X × Y) := by
  intro M hM_closed hM_inf
  by_cases hA : ∃ (r : ℕ) (ψ : Fin r → StrongDual 𝕜 (X × Y)) (c : ℝ),
      0 < c ∧ ∀ z ∈ M, (∀ j, ψ j z = 0) → c * ‖z‖ ≤ ‖z.2‖
  · obtain ⟨r, ψ, c, hc, hbound⟩ := hA
    exact prod_case_boundedBelow hY hM_closed hM_inf ψ hc hbound
  · refine prod_case_mazurGraph hX hM_closed fun r ψ c hc0 hc1 ↦ ?_
    push Not at hA
    obtain ⟨z, hzM, hψz, hlt⟩ := hA r ψ c hc0
    have hz1_pos : 0 < ‖z.1‖ := by
      by_contra hle
      have h0 : ‖z.1‖ = 0 := le_antisymm (le_of_not_gt hle) (norm_nonneg _)
      rw [Prod.norm_def, h0, max_eq_right (norm_nonneg _)] at hlt
      nlinarith [norm_nonneg z.2]
    have hzy : ‖z.2‖ < c * ‖z.1‖ := by
      have hle : ‖z.2‖ ≤ ‖z.1‖ := by
        by_contra hgt
        rw [Prod.norm_def, max_eq_right (le_of_not_ge hgt)] at hlt
        nlinarith [norm_nonneg z.2]
      simpa [Prod.norm_def, max_eq_left hle] using hlt
    let α : 𝕜 := ((‖z.1‖ : ℝ) : 𝕜)⁻¹
    refine ⟨α • z, M.smul_mem α hzM, fun j ↦ by rw [map_smul, hψz j, smul_zero], ?_, ?_⟩
    · change ‖α • z.1‖ = 1
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hz1_pos.le,
        inv_mul_cancel₀ hz1_pos.ne']
    · change ‖α • z.2‖ < c
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg hz1_pos.le,
        inv_mul_lt_iff₀ hz1_pos]
      linarith

/-- Every product `ℓ^p(ℕ, 𝕜) × C₀(ℕ, 𝕜)` (`1 ≤ p < ∞`) over `ℝ` or `ℂ` is subprojective. -/
theorem lp.isSubprojective_prod_zeroAtInfty {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    NormedSpace.IsSubprojective 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p × C₀(ℕ, 𝕜)) :=
  (lp.isSubprojective hp).prod ZeroAtInftyContinuousMap.isSubprojective

end OikhbergSpinu

/-! ### Section 4: Whitley's Proof of Phillips's Theorem (`ℓ^∞(ℕ, 𝕜)` is Not Subprojective) -/

section WhitleyPhillips

private lemma exists_almostDisjoint_family :
    ∃ A : (ℕ → Bool) → Set ℕ, (∀ α, (A α).Infinite) ∧
      ∀ {α β}, α ≠ β → (A α ∩ A β).Finite := by
  let enc : (ℕ → Bool) → ℕ → ℕ := fun α n ↦ Encodable.encode (List.ofFn fun i : Fin n ↦ α i)
  have henc_inj : ∀ α, Function.Injective (enc α) := fun α _ _ h ↦ by
    simpa using congrArg List.length (Encodable.encode_injective h)
  refine ⟨fun α ↦ Set.range (enc α), fun α ↦ Set.infinite_range_of_injective (henc_inj α), ?_⟩
  intro α β hne
  have hex : ∃ n₀, α n₀ ≠ β n₀ := by by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨n₀, hn₀⟩ := hex
  refine ((Finset.range (n₀ + 1)).image (enc α)).finite_toSet.subset ?_
  rintro x ⟨⟨m₁, rfl⟩, ⟨m₂, hm₂⟩⟩
  have hlist : List.ofFn (fun i : Fin m₂ ↦ β i) = List.ofFn (fun i : Fin m₁ ↦ α i) :=
    Encodable.encode_injective hm₂
  have hlen : m₂ = m₁ := by simpa using congrArg List.length hlist
  have hlt : m₁ < n₀ + 1 := by
    by_contra hge
    have hget := congrArg (fun l : List Bool ↦ l[n₀]?) hlist
    have hn₀m₁ : n₀ < m₁ := by omega
    have hn₀m₂ : n₀ < m₂ := hlen ▸ hn₀m₁
    simp [hn₀m₁, hn₀m₂] at hget
    exact hn₀ hget.symm
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨m₁, Finset.mem_range.2 hlt, rfl⟩)

private lemma whitley_contradiction {𝕜 : Type*} [RCLike 𝕜] {m : ℕ → ℕ} (hm0 : m 0 = 0)
    (hm : ∀ k, m k < m (k + 1)) {b : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞}
    (hb_supp : ∀ k i, i ∉ Finset.Ico (m k) (m (k + 1)) → b k i = 0) (hb_le : ∀ k, ‖b k‖ ≤ 1)
    (f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
    (hfb : ∀ k n, f k (b n) = if k = n then 1 else 0)
    (hf_tendsto : ∀ y, Tendsto (fun k ↦ f k y) cofinite (𝓝 0)) : False := by
  classical
  let w : Set ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun A ↦
    ⟨fun i ↦ if blockOf hm0 hm i ∈ A then b (blockOf hm0 hm i) i else 0,
      memℓp_infty ⟨1, Set.forall_mem_range.2 fun i ↦ by
        split_ifs
        · exact (lp.norm_apply_le_norm (by simp) _ i).trans (hb_le _)
        · simp⟩⟩
  have hw_union : ∀ {A B : Set ℕ}, Disjoint A B → w (A ∪ B) = w A + w B := fun {A B} hAB ↦ by
    ext i; simp only [w, FunLike.coe_add, Pi.add_apply, Set.mem_union]
    by_cases hA : blockOf hm0 hm i ∈ A
    · simp [hA, Set.disjoint_left.1 hAB hA]
    · by_cases hB : blockOf hm0 hm i ∈ B <;> simp [hA, hB]
  have hw_single : ∀ n, w {n} = b n := fun n ↦ by
    ext i; simp only [w, lp.coe_mk, Set.mem_singleton_iff]
    split_ifs with h
    · rw [h]
    · exact (hb_supp n i fun hi ↦ h (blockOf_eq_of_mem_Ico hm0 hm hi)).symm
  have hw_finset : ∀ s : Finset ℕ, w (s : Set ℕ) = ∑ n ∈ s, b n := fun s ↦ by
    ext i
    simp only [w, Finset.mem_coe, FunLike.coe_sum, Finset.sum_apply]
    simpa using (sum_block_eq_ite hm0 hm hb_supp (fun _ ↦ (1 : 𝕜)) s i).symm
  have hnorm_sum_w : ∀ (s : Finset (ℕ → Bool)) (B : (ℕ → Bool) → Set ℕ) (θ : (ℕ → Bool) → 𝕜),
      (s : Set (ℕ → Bool)).PairwiseDisjoint B → (∀ r ∈ s, ‖θ r‖ ≤ 1) →
      ‖∑ r ∈ s, θ r • w (B r)‖ ≤ 1 := fun s B θ hdisj hθ ↦
    lp.norm_le_of_forall_le zero_le_one fun i ↦ by
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        w, lp.coe_mk]
      by_cases hex : ∃ r ∈ s, blockOf hm0 hm i ∈ B r
      · obtain ⟨r₀, hr₀, hBr₀⟩ := hex
        rw [Finset.sum_eq_single r₀ (fun r hr hne ↦ by
            simp [Set.disjoint_left.1 (hdisj hr₀ hr hne.symm) hBr₀]) (fun h ↦ (h hr₀).elim),
          ite_eq_left hBr₀, norm_mul]
        exact (mul_le_mul (hθ r₀ hr₀)
          ((lp.norm_apply_le_norm (by simp) _ i).trans (hb_le _)) (norm_nonneg _) zero_le_one).trans
          (one_mul 1).le
      · push Not at hex
        rw [Finset.sum_eq_zero fun r hr ↦ by simp [hex r hr], norm_zero]
        exact zero_le_one
  obtain ⟨A, hA_inf, hA_ad⟩ := exists_almostDisjoint_family
  let Tset : ℕ → Set (ℕ → Bool) :=
    fun k ↦ {α | k ∈ A α ∧ (1 / 2 : ℝ) ≤ ‖f k (w (A α \ {k}))‖}
  have hcover : (Set.univ : Set (ℕ → Bool)) = ⋃ k : ℕ, Tset k := by
    ext α
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff, Tset, Set.mem_ofPred_eq]
    have hfin : {k : ℕ | ¬ ‖f k (w (A α))‖ < 1 / 2}.Finite := Filter.eventually_cofinite.1
      (NormedAddGroup.tendsto_nhds_zero.1 (hf_tendsto (w (A α))) (1 / 2) (by norm_num))
    obtain ⟨k, hkA, hk_small⟩ := ((hA_inf α).sdiff hfin).nonempty
    have hlt : ‖f k (w (A α))‖ < 1 / 2 := not_not.1 hk_small
    refine ⟨k, hkA, ?_⟩
    have hsplit : A α = {k} ∪ (A α \ {k}) := by
      ext j; by_cases hj : j = k <;> simp [hj, hkA]
    have hfk : f k (w (A α)) = 1 + f k (w (A α \ {k})) := by
      conv_lhs => rw [hsplit, hw_union (by simp), map_add, hw_single, hfb k k]
      simp
    have htri : (1 : ℝ) ≤ ‖f k (w (A α))‖ + ‖f k (w (A α \ {k}))‖ := by
      calc (1 : ℝ) = ‖f k (w (A α)) - f k (w (A α \ {k}))‖ := by
            rw [hfk, add_sub_cancel_right]; simp
        _ ≤ ‖f k (w (A α))‖ + ‖f k (w (A α \ {k}))‖ := norm_sub_le _ _
    linarith
  have hT_fin : ∀ k, (Tset k).Finite := fun k ↦ by
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (Nat.floor (2 * ‖f k‖) + 1)
    let Fset : Set ℕ :=
      (⋃ α ∈ s, ⋃ β ∈ s, if α = β then (∅ : Set ℕ) else A α ∩ A β) \ {k}
    have hF_fin : Fset.Finite :=
      Set.Finite.sdiff (s.finite_toSet.biUnion fun α _ ↦ s.finite_toSet.biUnion fun β _ ↦ by
        by_cases h : α = β
        · simp [h]
        · simpa [h] using hA_ad h)
    let F : Finset ℕ := hF_fin.toFinset
    have hkF : k ∉ F := by simp [F, Fset]
    let B : (ℕ → Bool) → Set ℕ := fun α ↦ A α \ ((F : Set ℕ) ∪ {k})
    have hB_disj : (s : Set (ℕ → Bool)).PairwiseDisjoint B := fun α hα β hβ hne ↦
      Set.disjoint_left.2 fun n hnα hnβ ↦ hnα.2 (Or.inl (hF_fin.mem_toFinset.2
        ⟨Set.mem_biUnion hα (Set.mem_biUnion hβ (by simp [hne, hnα.1, hnβ.1])),
          fun h ↦ hnα.2 (Or.inr h)⟩))
    have hfB : ∀ α ∈ s, f k (w (B α)) = f k (w (A α \ {k})) := fun α _ ↦ by
      let Fα : Finset ℕ := F.filter (fun n ↦ n ∈ A α)
      have hsplit : A α \ {k} = B α ∪ (Fα : Set ℕ) := by
        ext n; simp only [B, Fα, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union,
          Finset.mem_coe, Finset.mem_filter]
        by_cases hnF : n ∈ F
        · have hnk : n ≠ k := fun h ↦ hkF (h ▸ hnF)
          tauto
        · tauto
      have hdisj : Disjoint (B α) (Fα : Set ℕ) :=
        Set.disjoint_left.2 fun _ hnB hnFα ↦ hnB.2 (Or.inl (Finset.mem_filter.1 hnFα).1)
      have hfFα : f k (w (Fα : Set ℕ)) = 0 := by
        rw [hw_finset, map_sum]
        exact Finset.sum_eq_zero fun n hn ↦ by
          have hkn : k ≠ n := fun h ↦ hkF (h ▸ (Finset.mem_filter.1 hn).1)
          rw [hfb k n]; simp [hkn]
      rw [hsplit, hw_union hdisj, map_add, hfFα, add_zero]
    let θ : (ℕ → Bool) → 𝕜 := fun α ↦
      if f k (w (B α)) = 0 then 0 else ((‖f k (w (B α))‖ : ℝ) : 𝕜) * (f k (w (B α)))⁻¹
    have hθ_norm : ∀ α ∈ s, ‖θ α‖ ≤ 1 := fun α _ ↦ by
      simp only [θ]; split_ifs with h0
      · simp
      · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_inv,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)]
    have hsum_apply : f k (∑ α ∈ s, θ α • w (B α)) =
        ((∑ α ∈ s, ‖f k (w (B α))‖ : ℝ) : 𝕜) := by
      rw [map_sum, RCLike.ofReal_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hne0 : f k (w (B α)) ≠ 0 :=
        norm_ne_zero_iff.1 (by linarith [hfB α hα ▸ (hs_sub hα).2])
      simp only [map_smul, smul_eq_mul, θ, hne0, ↓reduceIte]
      rw [mul_assoc, inv_mul_cancel₀ hne0, mul_one]
    have hcard_le : (s.card : ℝ) * (1 / 2) ≤ ‖f k‖ := by
      calc (s.card : ℝ) * (1 / 2)
          = ∑ _α ∈ s, (1 / 2 : ℝ) := by simp
        _ ≤ ∑ α ∈ s, ‖f k (w (B α))‖ :=
            Finset.sum_le_sum fun α hα ↦ hfB α hα ▸ (hs_sub hα).2
        _ = ‖((∑ α ∈ s, ‖f k (w (B α))‖ : ℝ) : 𝕜)‖ := by
            rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        _ = ‖f k (∑ α ∈ s, θ α • w (B α))‖ := by rw [hsum_apply]
        _ ≤ ‖f k‖ * ‖∑ α ∈ s, θ α • w (B α)‖ := (f k).le_opNorm _
        _ ≤ ‖f k‖ * 1 := by gcongr; exact hnorm_sum_w s B θ hB_disj hθ_norm
        _ = ‖f k‖ := mul_one _
    have hgt : 2 * ‖f k‖ < (s.card : ℝ) := by
      rw [hs_card]; exact_mod_cast Nat.lt_floor_add_one (2 * ‖f k‖)
    linarith
  have : Countable (ℕ → Bool) :=
    Set.countable_univ_iff.1 (hcover ▸ Set.countable_iUnion fun k ↦ (hT_fin k).countable)
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  exact Bool.not_ne_self (g n n) (congrFun hn n).symm

/-- **Whitley's proof of Phillips's theorem (1966)**: `ℓ^∞(ℕ, 𝕜)` over `ℝ` or `ℂ` is not
subprojective; in particular, no infinite-dimensional closed subspace of `C₀(ℕ, 𝕜)` is
complemented in `ℓ^∞(ℕ, 𝕜)`. -/
theorem lp.not_isSubprojective_top (𝕜 : Type*) [RCLike 𝕜] :
    ¬ NormedSpace.IsSubprojective 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := by
  classical
  intro hsub
  let J : C₀(ℕ, 𝕜) →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ := ZeroAtInftyContinuousMap.toLpInfty 𝕜
  let M : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) := LinearMap.range (J : C₀(ℕ, 𝕜) →ₗ[𝕜] _)
  have hM_closed : IsClosed (M : Set (lp (fun _ : ℕ ↦ 𝕜) ∞)) :=
    J.isometry.isUniformInducing.isComplete_range.isClosed
  have hM_inf : ¬ Module.Finite 𝕜 M :=
    not_finite_of_biorthogonal (fun i : ℕ ↦ J (ZeroAtInftyContinuousMap.single i (1 : 𝕜)))
      (fun k : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) ∞ k)
      (fun k j ↦ by simp [J, Pi.single_apply]) (fun i ↦ ⟨_, rfl⟩)
  obtain ⟨N, hNM, _, hN_inf, P, hP⟩ := hsub M hM_closed hM_inf
  let Pamb : lp (fun _ : ℕ ↦ 𝕜) ∞ →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ := N.subtypeL.comp P
  let N₀ : Submodule 𝕜 C₀(ℕ, 𝕜) := N.comap (J : C₀(ℕ, 𝕜) →ₗ[𝕜] _)
  have hN₀_inf : ¬ Module.Finite 𝕜 N₀ := fun _ ↦ by
    have hmap : N₀.map (J : C₀(ℕ, 𝕜) →ₗ[𝕜] _) = N := Submodule.map_comap_eq_self hNM
    exact hN_inf (Module.Finite.equiv
      ((N₀.equivMapOfInjective (J : C₀(ℕ, 𝕜) →ₗ[𝕜] _) J.injective).trans
        (LinearEquiv.ofEq _ _ hmap)))
  obtain ⟨m, u₀, b₀, idx, hm0, hm, hu₀N₀, _, hb₀_supp, hu₀b₀, hb₀_ge, hb₀_le, hidx_mem,
      hidx_norm⟩ := exists_gliding_blocks_c0 hN₀_inf
  have hidx_inj : Function.Injective idx := fun j k hjk ↦ by
    by_contra hne
    exact (Finset.disjoint_left.1 (pairwiseDisjoint_Ico hm hne) (hidx_mem j)) (hjk ▸ hidx_mem k)
  let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun k ↦ J (u₀ k)
  let b : ℕ → lp (fun _ : ℕ ↦ 𝕜) ∞ := fun k ↦ J (b₀ k)
  have hb_supp : ∀ k i, i ∉ Finset.Ico (m k) (m (k + 1)) → b k i = 0 := fun k i hi ↦ by
    simpa [b, J] using hb₀_supp k i hi
  let φ : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
    fun k ↦ (b k (idx k))⁻¹ • lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) ∞ (idx k)
  have hinv_le : ∀ k, ‖b k (idx k)‖⁻¹ ≤ 2 := fun k ↦ by
    have h1 : ‖b k (idx k)‖ = ‖b₀ k‖ := by simpa [b, J] using hidx_norm k
    rw [h1, inv_le_comm₀ (by linarith [hb₀_ge k]) (by norm_num)]; linarith [hb₀_ge k]
  have hφb : ∀ k j, φ k (b j) = if k = j then 1 else 0 := fun k j ↦ by
    simp only [φ, _root_.smul_apply, lp.evalCLM_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      have h1 : ‖b k (idx k)‖ = ‖b₀ k‖ := by simpa [b, J] using hidx_norm k
      exact inv_mul_cancel₀ (norm_ne_zero_iff.1 (by rw [h1]; linarith [hb₀_ge k]))
    · rw [hb_supp j (idx k) (Finset.disjoint_left.1 (pairwiseDisjoint_Ico hm h) (hidx_mem k)),
        mul_zero]
  have hφ_norm : ∀ k, ‖φ k‖ ≤ 2 := fun k ↦
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y ↦ by
      simp only [φ, _root_.smul_apply, lp.evalCLM_apply, smul_eq_mul, norm_mul, norm_inv]
      exact mul_le_mul (hinv_le k) (lp.norm_apply_le_norm (by simp) y (idx k))
        (norm_nonneg _) (by norm_num)
  have hφ_tendsto_M : ∀ z ∈ M, Tendsto (fun k ↦ φ k z) cofinite (𝓝 0) := by
    rintro _ ⟨g, rfl⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcomp : Tendsto (fun k ↦ 2 * ‖g (idx k)‖) cofinite (𝓝 0) := by
      have hg0 : Tendsto (fun i ↦ ‖g i‖) cofinite (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1 g.tendsto_cofinite
      simpa using (hg0.comp hidx_inj.tendsto_cofinite).const_mul 2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hcomp
    simp only [φ, _root_.smul_apply, lp.evalCLM_apply, smul_eq_mul, norm_mul, norm_inv]
    change ‖b k (idx k)‖⁻¹ * ‖(J g) (idx k)‖ ≤ 2 * ‖g (idx k)‖
    rw [ZeroAtInftyContinuousMap.toLpInfty_apply g]
    exact mul_le_mul_of_nonneg_right (hinv_le k) (norm_nonneg (g (idx k)))
  obtain ⟨hs, hsum⟩ := perturbation_summable_lt_one (X := lp (fun _ : ℕ ↦ 𝕜) ∞)
      (b := b) (x := u) hφ_norm fun k ↦ by
    have hsub : u k - b k = J (u₀ k - b₀ k) := (J.map_sub _ _).symm
    rw [hsub, J.norm_map]
    exact hu₀b₀ k
  let T := smallPerturbationEquiv b u φ hs hsum
  have hTb : ∀ k, T (b k) = u k := smallPerturbationEquiv_apply_basis b u φ hφb hs hsum
  have hT_symm_M : ∀ z ∈ M, T.symm z ∈ M := fun z hz ↦
    smallPerturbationEquiv_symm_mem_of_closed hM_closed b u φ hs hsum
      (fun k ↦ M.sub_mem ⟨b₀ k, rfl⟩ ⟨u₀ k, rfl⟩) hz
  let f : ℕ → StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
    fun k ↦ (φ k).comp ((T.symm : _ →L[𝕜] _).comp (Pamb.comp (T : _ →L[𝕜] _)))
  exact whitley_contradiction hm0 hm hb_supp (fun k ↦ by simpa [b, J.norm_map] using hb₀_le k) f
    (fun k n ↦ by
      have hPu : Pamb (u n) = u n := congrArg Subtype.val (hP ⟨u n, hu₀N₀ n⟩)
      simp only [f, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hTb n, hPu]
      rw [← hTb n, T.symm_apply_apply, hφb k n])
    (fun y ↦ hφ_tendsto_M _ (hT_symm_M _ (hNM (P (T y)).property)))

end WhitleyPhillips
