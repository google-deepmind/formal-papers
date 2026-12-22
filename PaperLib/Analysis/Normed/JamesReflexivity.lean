module

public import PaperLib.Analysis.Normed.HomogeneousPoly.Lindenstrauss
public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Helly
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James

/-!
# Simons's Inequality, James's Separable Reflexivity Theorem, and Hirschfeld's Theorem

This module establishes the classical link between norm-attaining functionals, proximinal closed
hyperplanes, and reflexivity of Banach spaces over `ℝ` and `ℂ`:

1. **Distance to a hyperplane and proximinality of kernels**: for any nonzero continuous linear
   functional `f : StrongDual 𝕜 E`, the distance from `x : E` to `ker f` equals `‖f x‖ / ‖f‖`, and
   `ker f` is proximinal in `E` if and only if `f` attains its operator norm on the closed unit
   ball (`StrongDual.infDist_ker_eq_norm_div`, `StrongDual.isProximinal_ker_iff_isNormAttaining`).
2. **Simons's inequality (1972)**: for a uniformly bounded sequence of real-valued functions on a
   nonempty set `A` admitting a boundary `B ⊆ A` on which every countable convex combination
   attains its supremum, if every finite convex combination attains a value `≥ c` on `A`, then
   for every `ε > 0` some point `b ∈ B` has `c - ε < g n b` for infinitely many `n`
   (`NormedSpace.exists_lt_limsup_of_boundary`).
3. **James's reflexivity theorem for separable Banach spaces (1957)**: if every continuous linear
   functional on a separable Banach space `E` attains its norm, then `E` is reflexive
   (`NormedSpace.surjective_inclusionInDoubleDual_of_forall_isNormAttaining_of_separableSpace`).
4. **Hirschfeld's proximinality characterization of reflexivity (1958)**: an arbitrary (not
   necessarily separable) Banach space `E` over `ℝ` or `ℂ` is reflexive if and only if every
   closed linear subspace of `E` is proximinal
   (`NormedSpace.surjective_inclusionInDoubleDual_iff_forall_isClosed_isProximinal`).

## Main declarations

* `StrongDual.infDist_ker_eq_norm_div`: Ascoli's formula
  `Metric.infDist x (LinearMap.ker f.toLinearMap : Set E) = ‖f x‖ / ‖f‖`.
* `StrongDual.isProximinal_ker_iff_isNormAttaining`: `ker f` is proximinal iff `f` is
  norm-attaining.
* `NormedSpace.exists_lt_limsup_of_boundary`: Simons's inequality on boundaries.
* `NormedSpace.surjective_inclusionInDoubleDual_of_forall_isNormAttaining_of_separableSpace`:
  James's reflexivity theorem for separable Banach spaces.
* `NormedSpace.surjective_inclusionInDoubleDual_iff_forall_isClosed_isProximinal`: Hirschfeld's
  characterization of Banach space reflexivity by proximinality of closed subspaces.
* `NormedSpace.not_surjective_inclusionInDoubleDual_zeroAtInfty_nat`,
  `NormedSpace.forall_isClosed_isProximinal_euclideanSpace`: concrete non-reflexive and reflexive
  witnesses in `C₀(ℕ, ℝ)` and `EuclideanSpace ℝ (Fin 2)`.

## Axioms

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## References

* Asuman G. Aksoy, Qidi Peng, *On a theorem of Nikol'skii*, arXiv:2509.16344 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open PaperLib.ContinuousLinearMap (IsNormAttaining isNormAttaining_iff isNormAttaining_zero)
open scoped NNReal ZeroAtInfty

namespace StrongDual

private lemma opNorm_pos {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : StrongDual 𝕜 E} (hf : f ≠ 0) : 0 < ‖f‖ := by
  by_contra h
  push Not at h
  have h0 : ‖f‖ = 0 := le_antisymm h (norm_nonneg f)
  apply hf
  ext x
  have hfx : ‖f x‖ ≤ 0 := by simpa [h0] using f.le_opNorm x
  exact norm_le_zero_iff.mp hfx

/-- **Ascoli's distance formula to a closed hyperplane**: for a nonzero continuous linear
functional `f : StrongDual 𝕜 E`, the distance from `x : E` to `ker f` is `‖f x‖ / ‖f‖`. -/
theorem infDist_ker_eq_norm_div {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : StrongDual 𝕜 E) (hf : f ≠ 0) (x : E) :
    Metric.infDist x (LinearMap.ker f.toLinearMap : Set E) = ‖f x‖ / ‖f‖ := by
  have hf_pos : 0 < ‖f‖ := opNorm_pos hf
  have hne : (LinearMap.ker f.toLinearMap : Set E).Nonempty := ⟨0, Submodule.zero_mem _⟩
  refine le_antisymm ?_ ?_
  · by_cases hfx : f x = 0
    · have hx : x ∈ (LinearMap.ker f.toLinearMap : Set E) := hfx
      rw [Metric.infDist_zero_of_mem hx, hfx, norm_zero, zero_div]
    · have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr hfx
      refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
      have hr_pos : 0 < r := lt_trans (div_pos hfx_pos hf_pos) hr
      have hlt : ‖f x‖ / r < ‖f‖ := (div_lt_iff₀ hr_pos).mpr <| by
        rw [mul_comm]
        exact (div_lt_iff₀ hf_pos).mp hr
      have hnot : ¬ ∀ u : E, ‖f u‖ ≤ (‖f x‖ / r) * ‖u‖ := fun hle ↦
        not_le_of_gt hlt (f.opNorm_le_bound (div_nonneg hfx_pos.le hr_pos.le) hle)
      push Not at hnot
      obtain ⟨u, hu⟩ := hnot
      have hfu_pos : 0 < ‖f u‖ :=
        lt_of_le_of_lt (mul_nonneg (div_nonneg hfx_pos.le hr_pos.le) (norm_nonneg u)) hu
      have hfu_ne : f u ≠ 0 := norm_pos_iff.mp hfu_pos
      let y : E := x - (f x / f u) • u
      have hy : y ∈ (LinearMap.ker f.toLinearMap : Set E) := by
        change f y = 0
        simp [y, map_sub, map_smul, div_mul_cancel₀ _ hfu_ne]
      have hdist : dist x y = (‖f x‖ / ‖f u‖) * ‖u‖ := by
        rw [dist_eq_norm, show x - y = (f x / f u) • u by simp [y], norm_smul, norm_div]
      have hle_r : (‖f x‖ / ‖f u‖) * ‖u‖ ≤ r := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hfu_pos]
        have hmul := (mul_lt_mul_of_pos_right hu hr_pos).le
        have hsimp : (‖f x‖ / r) * ‖u‖ * r = ‖f x‖ * ‖u‖ := by
          field_simp [hr_pos.ne']
        linarith
      exact (Metric.infDist_le_dist_of_mem hy).trans (hdist.le.trans hle_r)
  · refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    have hy0 : f y = 0 := hy
    have hfx_le : ‖f x‖ ≤ ‖f‖ * dist x y := by
      calc ‖f x‖ = ‖f (x - y)‖ := by rw [map_sub, hy0, sub_zero]
        _ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm (x - y)
        _ = ‖f‖ * dist x y := by rw [dist_eq_norm]
    exact (div_le_iff₀ hf_pos).mpr (by linarith)

/-- **Hyperplane proximinality criterion**: the kernel of `f : StrongDual 𝕜 E` is proximinal in
`E` if and only if `f` attains its operator norm on the closed unit ball. -/
theorem isProximinal_ker_iff_isNormAttaining {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (f : StrongDual 𝕜 E) :
    NormedSpace.IsProximinal (LinearMap.ker f.toLinearMap : Set E) ↔ IsNormAttaining f := by
  by_cases hf : f = 0
  · subst hf
    have hker : (LinearMap.ker (0 : StrongDual 𝕜 E).toLinearMap : Set E) = Set.univ := by
      ext x; simp
    rw [hker]
    exact ⟨fun _ ↦ isNormAttaining_zero, fun _ ↦ NormedSpace.isProximinal_univ⟩
  · have hf_pos : 0 < ‖f‖ := opNorm_pos hf
    constructor
    · intro hprox
      have hex : ∃ x : E, f x ≠ 0 := by
        by_contra h
        push Not at h
        exact hf (ContinuousLinearMap.ext h)
      obtain ⟨x, hfx⟩ := hex
      obtain ⟨y, hy_ker, hy_dist⟩ := hprox x
      have hy0 : f y = 0 := hy_ker
      have hnorm_xy : ‖x - y‖ = ‖f x‖ / ‖f‖ := by
        rw [← dist_eq_norm, hy_dist, infDist_ker_eq_norm_div f hf x]
      have hxy_pos : 0 < ‖x - y‖ := by
        rw [hnorm_xy]
        exact div_pos (norm_pos_iff.mpr hfx) hf_pos
      let u : E := ((‖x - y‖⁻¹ : ℝ) : 𝕜) • (x - y)
      rw [isNormAttaining_iff]
      refine ⟨u, ?_, ?_⟩
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxy_pos),
          inv_mul_cancel₀ hxy_pos.ne']
      · rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hxy_pos),
          map_sub, hy0, sub_zero, hnorm_xy]
        field_simp [hf_pos.ne', (norm_pos_iff.mpr hfx).ne']
    · intro hatt
      rw [isNormAttaining_iff] at hatt
      obtain ⟨u, hu_le, hu_eq⟩ := hatt
      have hfu_ne : f u ≠ 0 := norm_pos_iff.mp (hu_eq.symm ▸ hf_pos)
      intro x
      let y : E := x - (f x / f u) • u
      have hy : y ∈ (LinearMap.ker f.toLinearMap : Set E) := by
        change f y = 0
        simp [y, map_sub, map_smul, div_mul_cancel₀ _ hfu_ne]
      refine ⟨y, hy, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hy)⟩
      rw [infDist_ker_eq_norm_div f hf x, dist_eq_norm,
        show x - y = (f x / f u) • u by simp [y], norm_smul, norm_div, hu_eq]
      exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hf_pos.le) hu_le

end StrongDual

namespace NormedSpace

section Simons

private structure ConvexComb where
  supp : Finset ℕ
  coeff : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ coeff i
  support_subset : ∀ i, i ∉ supp → coeff i = 0
  sum_eq_one : ∑ i ∈ supp, coeff i = 1

private def ConvexComb.eval {A : Type*} (u : ConvexComb) (g : ℕ → A → ℝ) (a : A) : ℝ :=
  ∑ i ∈ u.supp, u.coeff i * g i a

private def ConvexComb.next (u : ConvexComb) : ℕ :=
  u.supp.sup id + 1

private def ConvexComb.single (N : ℕ) : ConvexComb where
  supp := {N}
  coeff := fun i ↦ if i = N then 1 else 0
  nonneg := fun i ↦ by split_ifs <;> norm_num
  support_subset := fun i hi ↦ by
    have hne : i ≠ N := by simpa using hi
    simp [hne]
  sum_eq_one := by simp

private lemma ConvexComb.single_ge (N : ℕ) : ∀ i ∈ (ConvexComb.single N).supp, N ≤ i := by
  intro i hi
  have : i = N := by simpa [ConvexComb.single] using hi
  omega

private lemma ConvexComb.supp_nonempty (u : ConvexComb) : u.supp.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := u.sum_eq_one
  rw [h, Finset.sum_empty] at this
  norm_num at this

private lemma ConvexComb.lt_next (u : ConvexComb) {i : ℕ} (hi : i ∈ u.supp) : i < u.next := by
  have hle : i ≤ u.supp.sup id := Finset.le_sup (f := id) hi
  exact Nat.lt_succ_of_le hle

private lemma ConvexComb.start_lt_next (u : ConvexComb) {N : ℕ} (hN : ∀ i ∈ u.supp, N ≤ i) :
    N < u.next := by
  obtain ⟨i, hi⟩ := u.supp_nonempty
  exact lt_of_le_of_lt (hN i hi) (u.lt_next hi)

private lemma ConvexComb.abs_eval_le {A : Type*} (u : ConvexComb) {g : ℕ → A → ℝ} {M : ℝ}
    (hbound : ∀ n a, |g n a| ≤ M) (a : A) : |u.eval g a| ≤ M := by
  calc |u.eval g a|
      = |∑ i ∈ u.supp, u.coeff i * g i a| := rfl
    _ ≤ ∑ i ∈ u.supp, |u.coeff i * g i a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ u.supp, u.coeff i * |g i a| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (u.nonneg i)]
    _ ≤ ∑ i ∈ u.supp, u.coeff i * M :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hbound i a) (u.nonneg i)
    _ = (∑ i ∈ u.supp, u.coeff i) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [u.sum_eq_one, one_mul]

private lemma ConvexComb.sum_coeff_of_subset (u : ConvexComb) {s : Finset ℕ} (hs : u.supp ⊆ s) :
    ∑ i ∈ s, u.coeff i = 1 := by
  rw [← u.sum_eq_one]
  exact (Finset.sum_subset hs fun i _ hi ↦ u.support_subset i hi).symm

private lemma ConvexComb.sum_eval_of_subset {A : Type*} (u : ConvexComb) {s : Finset ℕ}
    (hs : u.supp ⊆ s) (g : ℕ → A → ℝ) (a : A) :
    ∑ i ∈ s, u.coeff i * g i a = u.eval g a := by
  refine (Finset.sum_subset hs fun i _ hi ↦ ?_).symm
  rw [u.support_subset i hi, zero_mul]

private def ConvexComb.mix (u v : ConvexComb) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) : ConvexComb where
  supp := u.supp ∪ v.supp
  coeff := fun i ↦ p * u.coeff i + q * v.coeff i
  nonneg := fun i ↦ add_nonneg (mul_nonneg hp (u.nonneg i)) (mul_nonneg hq (v.nonneg i))
  support_subset := fun i hi ↦ by
    have h1 : i ∉ u.supp := fun h ↦ hi (Finset.mem_union_left _ h)
    have h2 : i ∉ v.supp := fun h ↦ hi (Finset.mem_union_right _ h)
    rw [u.support_subset i h1, v.support_subset i h2, mul_zero, mul_zero, add_zero]
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      u.sum_coeff_of_subset Finset.subset_union_left,
      v.sum_coeff_of_subset Finset.subset_union_right]
    linarith

private lemma ConvexComb.mix_eval {A : Type*} (u v : ConvexComb) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q = 1) (g : ℕ → A → ℝ) (a : A) :
    (u.mix v hp hq hpq).eval g a = p * u.eval g a + q * v.eval g a := by
  change ∑ i ∈ u.supp ∪ v.supp, (p * u.coeff i + q * v.coeff i) * g i a = _
  have hrew : ∀ i, (p * u.coeff i + q * v.coeff i) * g i a =
      p * (u.coeff i * g i a) + q * (v.coeff i * g i a) := fun i ↦ by ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [u.sum_eval_of_subset Finset.subset_union_left,
    v.sum_eval_of_subset Finset.subset_union_right]

private lemma ConvexComb.mix_ge (u v : ConvexComb) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) {N : ℕ} (hu : ∀ i ∈ u.supp, N ≤ i) (hv : ∀ i ∈ v.supp, N ≤ i) :
    ∀ i ∈ (u.mix v hp hq hpq).supp, N ≤ i := by
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact hu i h
  · exact hv i h

private lemma exists_near_inf_comb {A : Type*} [Nonempty A] {g : ℕ → A → ℝ} {M : ℝ}
    (hbound : ∀ n a, |g n a| ≤ M) (N k : ℕ) (w : A → ℝ) {C : ℝ} (hw : ∀ a, |w a| ≤ C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ConvexComb, (∀ i ∈ u.supp, N ≤ i) ∧
      ∀ v : ConvexComb, (∀ i ∈ v.supp, N ≤ i) →
        (⨆ a : A, (w a + (2 : ℝ)⁻¹ ^ (k + 1) * u.eval g a)) ≤
          (⨆ a : A, (w a + (2 : ℝ)⁻¹ ^ (k + 1) * v.eval g a)) + δ / (3 * (4 : ℝ) ^ (k + 1)) := by
  let E : Set ℝ := {r : ℝ | ∃ u : ConvexComb, (∀ i ∈ u.supp, N ≤ i) ∧
    r = ⨆ a : A, (w a + (2 : ℝ)⁻¹ ^ (k + 1) * u.eval g a)}
  have hE_ne : E.Nonempty := ⟨_, ConvexComb.single N, ConvexComb.single_ge N, rfl⟩
  have hM : 0 ≤ M := by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact le_trans (abs_nonneg _) (hbound 0 a₀)
  have hE_bdd : BddBelow E := by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    refine ⟨-(C + M), ?_⟩
    rintro r ⟨u, _, rfl⟩
    have hbdd : BddAbove (Set.range fun a : A ↦ w a + (2 : ℝ)⁻¹ ^ (k + 1) * u.eval g a) := by
      refine ⟨C + M, ?_⟩
      rintro _ ⟨a, rfl⟩
      have h1 : w a ≤ C := (abs_le.mp (hw a)).2
      have h2 : (2 : ℝ)⁻¹ ^ (k + 1) * u.eval g a ≤ M := by
        have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        calc (2 : ℝ)⁻¹ ^ (k + 1) * u.eval g a
            ≤ (2 : ℝ)⁻¹ ^ (k + 1) * M :=
              mul_le_mul_of_nonneg_left (abs_le.mp (u.abs_eval_le hbound a)).2 (by positivity)
          _ ≤ 1 * M := mul_le_mul_of_nonneg_right hpow hM
          _ = M := one_mul M
      linarith
    have hlow : -(C + M) ≤ w a₀ + (2 : ℝ)⁻¹ ^ (k + 1) * u.eval g a₀ := by
      have h1 : -C ≤ w a₀ := (abs_le.mp (hw a₀)).1
      have h2 : -M ≤ (2 : ℝ)⁻¹ ^ (k + 1) * u.eval g a₀ := by
        have hpow : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        have hu : -M ≤ u.eval g a₀ := (abs_le.mp (u.abs_eval_le hbound a₀)).1
        have : -(2 : ℝ)⁻¹ ^ (k + 1) * M ≤ (2 : ℝ)⁻¹ ^ (k + 1) * u.eval g a₀ := by
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
        nlinarith
      linarith
    exact hlow.trans (le_ciSup hbdd a₀)
  have hpos : 0 < δ / (3 * (4 : ℝ) ^ (k + 1)) := by positivity
  obtain ⟨r, ⟨u, huN, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hE_ne (lt_add_of_pos_right (sInf E) hpos)
  refine ⟨u, huN, fun v hvN ↦ ?_⟩
  have hv_mem : (⨆ a : A, (w a + (2 : ℝ)⁻¹ ^ (k + 1) * v.eval g a)) ∈ E := ⟨v, hvN, rfl⟩
  linarith [csInf_le hE_bdd hv_mem]

private structure SimonsState (A : Type*) (g : ℕ → A → ℝ) (M δ : ℝ) (k : ℕ) where
  N : ℕ
  w : A → ℝ
  w_bdd : ∀ a, |w a| ≤ (1 - (2 : ℝ)⁻¹ ^ k) * M
  u : ConvexComb
  u_ge : ∀ i ∈ u.supp, N ≤ i
  u_opt : ∀ v : ConvexComb, (∀ i ∈ v.supp, N ≤ i) →
    (⨆ a : A, (w a + (2 : ℝ)⁻¹ ^ (k + 1) * u.eval g a)) ≤
      (⨆ a : A, (w a + (2 : ℝ)⁻¹ ^ (k + 1) * v.eval g a)) + δ / (3 * (4 : ℝ) ^ (k + 1))

private noncomputable def buildSimonsState {A : Type*} [Nonempty A] {g : ℕ → A → ℝ} {M δ : ℝ}
    (hbound : ∀ n a, |g n a| ≤ M) (hδ : 0 < δ) :
    (k : ℕ) → SimonsState A g M δ k
  | 0 =>
    let hw0 : ∀ a : A, |(0 : ℝ)| ≤ (1 - (2 : ℝ)⁻¹ ^ 0) * M := fun _ ↦ by simp
    let h := exists_near_inf_comb hbound 0 0 (fun _ ↦ 0) hw0 hδ
    { N := 0
      w := fun _ ↦ 0
      w_bdd := hw0
      u := Classical.choose h
      u_ge := (Classical.choose_spec h).1
      u_opt := (Classical.choose_spec h).2 }
  | k + 1 =>
    let prev := buildSimonsState hbound hδ k
    let w' : A → ℝ := fun a ↦ prev.w a + (2 : ℝ)⁻¹ ^ (k + 1) * prev.u.eval g a
    have hw' : ∀ a : A, |w' a| ≤ (1 - (2 : ℝ)⁻¹ ^ (k + 1)) * M := fun a ↦ by
      calc |w' a|
          ≤ |prev.w a| + |(2 : ℝ)⁻¹ ^ (k + 1) * prev.u.eval g a| := abs_add_le _ _
        _ ≤ (1 - (2 : ℝ)⁻¹ ^ k) * M + (2 : ℝ)⁻¹ ^ (k + 1) * M := by
            refine add_le_add (prev.w_bdd a) ?_
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (prev.u.abs_eval_le hbound a) (by positivity)
        _ = (1 - (2 : ℝ)⁻¹ ^ (k + 1)) * M := by ring
    let h := exists_near_inf_comb hbound prev.u.next (k + 1) w' hw' hδ
    { N := prev.u.next
      w := w'
      w_bdd := hw'
      u := Classical.choose h
      u_ge := (Classical.choose_spec h).1
      u_opt := (Classical.choose_spec h).2 }

private lemma geom_half_sum (K : ℕ) :
    ∑ j ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (j + 1) = 1 - (2 : ℝ)⁻¹ ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma geom_quarter_sum (K : ℕ) :
    ∑ j ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (j + 1) * (2 : ℝ)⁻¹ ^ j =
      (2 / 3 : ℝ) * (1 - (4 : ℝ)⁻¹ ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have h4 : (4 : ℝ)⁻¹ ^ K = (2 : ℝ)⁻¹ ^ K * (2 : ℝ)⁻¹ ^ K := by
      rw [← mul_pow]; norm_num
    rw [pow_succ (4 : ℝ)⁻¹ K, h4, pow_succ (2 : ℝ)⁻¹ K]
    ring

private lemma geom_half_Ico (K m : ℕ) (hKm : K ≤ m) :
    ∑ j ∈ Finset.Ico K m, (2 : ℝ)⁻¹ ^ (j + 1) = (2 : ℝ)⁻¹ ^ K - (2 : ℝ)⁻¹ ^ m := by
  have h := Finset.sum_range_add_sum_Ico (f := fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) hKm
  rw [geom_half_sum, geom_half_sum] at h
  linarith

/-- **Simons's inequality (1972)**: let `g : ℕ → A → ℝ` be a uniformly bounded sequence on a
nonempty set `A`, and let `B ⊆ A` be a boundary on which every countable convex combination of
`{g n}` attains its supremum over `A`. If every finite convex combination of `{g n}` takes a value
at least `c` at some point of `A`, then for every `ε > 0` there exists `b ∈ B` such that
`c - ε < g n b` for infinitely many `n`. -/
theorem exists_lt_limsup_of_boundary {A : Type*} [Nonempty A] {B : Set A} {g : ℕ → A → ℝ}
    {M c : ℝ} (hbound : ∀ n a, |g n a| ≤ M)
    (hboundary : ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) → HasSum w 1 →
      ∃ b ∈ B, ∀ a : A, ∑' n, w n * g n a ≤ ∑' n, w n * g n b)
    (hconv : ∀ (s : Finset ℕ) (t : ℕ → ℝ), (∀ i ∈ s, 0 ≤ t i) → ∑ i ∈ s, t i = 1 →
      ∃ a : A, c ≤ ∑ i ∈ s, t i * g i a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ B, ∀ N : ℕ, ∃ n ≥ N, c - ε < g n b := by
  have hM : 0 ≤ M := by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    exact le_trans (abs_nonneg _) (hbound 0 a₀)
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  let st : (k : ℕ) → SimonsState A g M δ k := buildSimonsState hbound hδ
  let N : ℕ → ℕ := fun k ↦ (st k).N
  let w : ℕ → A → ℝ := fun k ↦ (st k).w
  let u : ℕ → ConvexComb := fun k ↦ (st k).u
  let S : ℕ → ℝ := fun k ↦ ⨆ a : A, w k a
  have hN0 : N 0 = 0 := rfl
  have hN_succ : ∀ k, N (k + 1) = (u k).next := fun _ ↦ rfl
  have hw0 : ∀ a, w 0 a = 0 := fun _ ↦ rfl
  have hw_succ : ∀ k a, w (k + 1) a = w k a + (2 : ℝ)⁻¹ ^ (k + 1) * (u k).eval g a :=
    fun _ _ ↦ rfl
  have hN_strictMono : StrictMono N := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hN_succ]
    exact (u k).start_lt_next (st k).u_ge
  have hN_ge_id : ∀ k, k ≤ N k := fun k ↦ hN_strictMono.id_le k
  have hu_lt_next : ∀ k i, i ∈ (u k).supp → i < N (k + 1) := fun k i hi ↦ by
    rw [hN_succ]
    exact (u k).lt_next hi
  have hu_ge : ∀ k i, i ∈ (u k).supp → N k ≤ i := fun k ↦ (st k).u_ge
  have hu_zero_of_lt : ∀ k i, i < N k → (u k).coeff i = 0 := fun k i hi ↦
    (u k).support_subset i fun hmem ↦ not_le_of_gt hi (hu_ge k i hmem)
  have hu_zero_of_ge : ∀ k i, N (k + 1) ≤ i → (u k).coeff i = 0 := fun k i hi ↦
    (u k).support_subset i fun hmem ↦ not_lt_of_ge hi (hu_lt_next k i hmem)
  have hw_bdd_above : ∀ k, BddAbove (Set.range (w k)) := fun k ↦ by
    refine ⟨M, ?_⟩
    rintro _ ⟨a, rfl⟩
    calc w k a ≤ |w k a| := le_abs_self _
      _ ≤ (1 - (2 : ℝ)⁻¹ ^ k) * M := (st k).w_bdd a
      _ ≤ 1 * M := by
            have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k := by positivity
            exact mul_le_mul_of_nonneg_right (by linarith) hM
      _ = M := one_mul M
  have hS0 : S 0 = 0 := by simp [S, hw0]
  -- Define total weights lam : ℕ → ℝ via finite support on each index
  let lam : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), (2 : ℝ)⁻¹ ^ (k + 1) * (u k).coeff n
  have hlam_nonneg : ∀ n, 0 ≤ lam n := fun n ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) ((u k).nonneg n)
  have hlam_eq : ∀ K n, n < N K →
      lam n = ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * (u k).coeff n := by
    intro K n hn
    have hzero_ge_K : ∀ k, K ≤ k → (2 : ℝ)⁻¹ ^ (k + 1) * (u k).coeff n = 0 := fun k hk ↦ by
      have hn' : n < N k := lt_of_lt_of_le hn (hN_strictMono.monotone hk)
      rw [hu_zero_of_lt k n hn', mul_zero]
    have hzero_gt_n : ∀ k, n + 1 ≤ k → (2 : ℝ)⁻¹ ^ (k + 1) * (u k).coeff n = 0 := fun k hk ↦ by
      have hn' : n < N k := lt_of_lt_of_le (Nat.lt_of_succ_le hk) (hN_ge_id k)
      rw [hu_zero_of_lt k n hn', mul_zero]
    by_cases hKn : K ≤ n + 1
    · exact (Finset.sum_subset (Finset.range_mono hKn) fun k _ hk ↦
        hzero_ge_K k (not_lt.mp (by simpa [Finset.mem_range] using hk))).symm
    · exact Finset.sum_subset (Finset.range_mono (le_of_not_ge hKn)) fun k _ hk ↦
        hzero_gt_n k (not_lt.mp (by simpa [Finset.mem_range] using hk))
  have hsum_lam_range : ∀ K, ∑ n ∈ Finset.range (N K), lam n = 1 - (2 : ℝ)⁻¹ ^ K := by
    intro K
    calc ∑ n ∈ Finset.range (N K), lam n
        = ∑ n ∈ Finset.range (N K),
            ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * (u k).coeff n :=
          Finset.sum_congr rfl fun n hn ↦ hlam_eq K n (Finset.mem_range.mp hn)
      _ = ∑ k ∈ Finset.range K,
            (2 : ℝ)⁻¹ ^ (k + 1) * ∑ n ∈ Finset.range (N K), (u k).coeff n := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * 1 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hsub : (u k).supp ⊆ Finset.range (N K) := fun i hi ↦
            Finset.mem_range.mpr (lt_of_lt_of_le (hu_lt_next k i hi)
              (hN_strictMono.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))
          rw [(u k).sum_coeff_of_subset hsub]
      _ = 1 - (2 : ℝ)⁻¹ ^ K := by simpa only [mul_one] using geom_half_sum K
  have hsum_lam_eval : ∀ K a, ∑ n ∈ Finset.range (N K), lam n * g n a = w K a := by
    intro K a
    have hw_eq : w K a = ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * (u k).eval g a := by
      induction K with
      | zero => simp [hw0]
      | succ K ih => rw [hw_succ, ih, Finset.sum_range_succ]
    rw [hw_eq]
    calc ∑ n ∈ Finset.range (N K), lam n * g n a
        = ∑ n ∈ Finset.range (N K),
            ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * ((u k).coeff n * g n a) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [hlam_eq K n (Finset.mem_range.mp hn), Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k ∈ Finset.range K,
            (2 : ℝ)⁻¹ ^ (k + 1) * ∑ n ∈ Finset.range (N K), (u k).coeff n * g n a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * (u k).eval g a := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hsub : (u k).supp ⊆ Finset.range (N K) := fun i hi ↦
            Finset.mem_range.mpr (lt_of_lt_of_le (hu_lt_next k i hi)
              (hN_strictMono.monotone (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))
          rw [(u k).sum_eval_of_subset hsub]
  -- HasSum lam 1
  have hlam_hasSum : HasSum lam 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hlam_nonneg]
    have hmono : Monotone (fun m ↦ ∑ n ∈ Finset.range m, lam n) :=
      fun m₁ m₂ h ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
        fun i _ _ ↦ hlam_nonneg i
    have hsub_tendsto : Tendsto (fun K ↦ ∑ n ∈ Finset.range (N K), lam n) atTop (𝓝 1) := by
      simp_rw [hsum_lam_range]
      have ht : Tendsto (fun K : ℕ ↦ (2 : ℝ)⁻¹ ^ K) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa using tendsto_const_nhds.sub ht
    refine tendsto_order.mpr ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨K, hK⟩ := (hsub_tendsto.eventually (lt_mem_nhds hl)).exists
      refine eventually_atTop.mpr ⟨N K, fun m hm ↦ lt_of_lt_of_le hK (hmono hm)⟩
    · refine Eventually.of_forall fun m ↦ ?_
      have hle : ∑ n ∈ Finset.range m, lam n ≤ 1 := by
        calc ∑ n ∈ Finset.range m, lam n
            ≤ ∑ n ∈ Finset.range (N m), lam n := hmono (hN_ge_id m)
          _ = 1 - (2 : ℝ)⁻¹ ^ m := hsum_lam_range m
          _ ≤ 1 := by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m by positivity]
      exact lt_of_le_of_lt hle hr
  -- Define W a = ∑' n, lam n * g n a and relate to w K a
  let W : A → ℝ := fun a ↦ ∑' n, lam n * g n a
  have hsumm_g : ∀ a, Summable (fun n ↦ lam n * g n a) := fun a ↦ by
    refine Summable.of_norm_bounded (hlam_hasSum.summable.mul_right M) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlam_nonneg n)]
    exact mul_le_mul_of_nonneg_left (hbound n a) (hlam_nonneg n)
  have hw_tendsto_W : ∀ a, Tendsto (fun K ↦ w K a) atTop (𝓝 (W a)) := fun a ↦ by
    have h1 : Tendsto (fun m ↦ ∑ n ∈ Finset.range m, lam n * g n a) atTop (𝓝 (W a)) :=
      (hsumm_g a).hasSum.tendsto_sum_nat
    have h2 := h1.comp hN_strictMono.tendsto_atTop
    simpa only [Function.comp_def, hsum_lam_eval] using h2
  have hW_sub_w : ∀ K a, |W a - w K a| ≤ (2 : ℝ)⁻¹ ^ K * M := fun K a ↦ by
    have htail : W a - w K a = ∑' n, lam (n + N K) * g (n + N K) a := by
      have h := (hsumm_g a).sum_add_tsum_nat_add (N K)
      rw [hsum_lam_eval] at h
      linarith
    have hlam_tail : ∑' n, lam (n + N K) = (2 : ℝ)⁻¹ ^ K := by
      have h := hlam_hasSum.summable.sum_add_tsum_nat_add (N K)
      rw [hlam_hasSum.tsum_eq, hsum_lam_range] at h
      linarith
    have hsum_tail_g : Summable (fun n ↦ lam (n + N K) * g (n + N K) a) :=
      (summable_nat_add_iff (N K)).mpr (hsumm_g a)
    have hsum_tail_lam : Summable (fun n ↦ lam (n + N K)) :=
      (summable_nat_add_iff (N K)).mpr hlam_hasSum.summable
    rw [htail]
    calc |∑' n, lam (n + N K) * g (n + N K) a|
        ≤ ∑' n, |lam (n + N K) * g (n + N K) a| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_tail_g.norm
      _ ≤ ∑' n, lam (n + N K) * M := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_tail_g.abs (hsum_tail_lam.mul_right M)
          rw [abs_mul, abs_of_nonneg (hlam_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hbound _ a) (hlam_nonneg _)
      _ = (2 : ℝ)⁻¹ ^ K * M := by rw [tsum_mul_right, hlam_tail]
  -- Pick b ∈ B maximizing W
  obtain ⟨b, hbB, hb_max⟩ := hboundary lam hlam_nonneg hlam_hasSum
  have hS_sub_Wb : ∀ K, |W b - S K| ≤ (2 : ℝ)⁻¹ ^ K * M := fun K ↦ by
    rw [abs_le]
    constructor
    · have hSK : S K ≤ W b + (2 : ℝ)⁻¹ ^ K * M := ciSup_le fun a ↦ by
        have h1 : w K a - W a ≤ (2 : ℝ)⁻¹ ^ K * M := by
          have := (abs_le.mp (hW_sub_w K a)).1
          linarith
        linarith [hb_max a]
      linarith
    · have hWb : W b ≤ S K + (2 : ℝ)⁻¹ ^ K * M := by
        have h1 : W b - w K b ≤ (2 : ℝ)⁻¹ ^ K * M := (abs_le.mp (hW_sub_w K b)).2
        have h2 : w K b ≤ S K := le_ciSup (hw_bdd_above K) b
        linarith
      linarith
  have hS_tendsto : Tendsto S atTop (𝓝 (W b)) := by
    refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
    have ht : Tendsto (fun K : ℕ ↦ (2 : ℝ)⁻¹ ^ K * M) atTop (𝓝 (0 * M)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const M
    rw [zero_mul] at ht
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hη))
    refine ⟨K₀, fun K hK ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hS_sub_Wb K) (hK₀ K hK)
  -- Show c ≤ W b
  have hc_le_Wb : c ≤ W b := by
    have hstep : ∀ K : ℕ, (1 - (2 : ℝ)⁻¹ ^ (K + 1)) * c ≤ S (K + 1) := fun K ↦ by
      have hden_pos : 0 < 1 - (2 : ℝ)⁻¹ ^ (K + 1) := by
        have hle : (2 : ℝ)⁻¹ ^ (K + 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_pos K)
        linarith
      let t : ℕ → ℝ := fun n ↦ lam n / (1 - (2 : ℝ)⁻¹ ^ (K + 1))
      have ht_nonneg : ∀ i ∈ Finset.range (N (K + 1)), 0 ≤ t i := fun i _ ↦
        div_nonneg (hlam_nonneg i) hden_pos.le
      have ht_sum : ∑ i ∈ Finset.range (N (K + 1)), t i = 1 := by
        simp only [t, ← Finset.sum_div, hsum_lam_range, div_self hden_pos.ne']
      obtain ⟨a, ha⟩ := hconv (Finset.range (N (K + 1))) t ht_nonneg ht_sum
      have heval : ∑ i ∈ Finset.range (N (K + 1)), t i * g i a =
          w (K + 1) a / (1 - (2 : ℝ)⁻¹ ^ (K + 1)) := by
        simp only [t, div_mul_eq_mul_div, ← Finset.sum_div, hsum_lam_eval]
      rw [heval, le_div_iff₀ hden_pos] at ha
      calc (1 - (2 : ℝ)⁻¹ ^ (K + 1)) * c ≤ w (K + 1) a := by linarith
        _ ≤ S (K + 1) := le_ciSup (hw_bdd_above (K + 1)) a
    have hlhs : Tendsto (fun K : ℕ ↦ (1 - (2 : ℝ)⁻¹ ^ (K + 1)) * c) atTop (𝓝 ((1 - 0) * c)) := by
      have ht : Tendsto (fun K : ℕ ↦ (2 : ℝ)⁻¹ ^ (K + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      exact (tendsto_const_nhds.sub ht).mul_const c
    have hrhs : Tendsto (fun K : ℕ ↦ S (K + 1)) atTop (𝓝 (W b)) :=
      hS_tendsto.comp (tendsto_add_atTop_nat 1)
    simpa using le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep)
  -- Key recursion on α k = 2^(k+1) * (S (k+1) - S k) and β k = α k - δ * 2^(-k)
  let α : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 1) * (S (k + 1) - S k)
  let β : ℕ → ℝ := fun k ↦ α k - δ * (2 : ℝ)⁻¹ ^ k
  have hS_rec : ∀ k, S (k + 1) ≤
      (1 / 3 : ℝ) * S k + (2 / 3 : ℝ) * S (k + 2) + δ / (3 * (4 : ℝ) ^ (k + 1)) := fun k ↦ by
    let v : ConvexComb := (u k).mix (u (k + 1)) (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    have hv_ge : ∀ i ∈ v.supp, N k ≤ i := ConvexComb.mix_ge (u k) (u (k + 1)) _ _ _
      (hu_ge k) fun i hi ↦ le_trans (hN_strictMono.monotone (Nat.le_succ k)) (hu_ge (k + 1) i hi)
    have hopt := (st k).u_opt v hv_ge
    have hsup_v : (⨆ a : A, (w k a + (2 : ℝ)⁻¹ ^ (k + 1) * v.eval g a)) ≤
        (1 / 3 : ℝ) * S k + (2 / 3 : ℝ) * S (k + 2) := by
      refine ciSup_le fun a ↦ ?_
      have hmix : w k a + (2 : ℝ)⁻¹ ^ (k + 1) * v.eval g a =
          (1 / 3 : ℝ) * w k a + (2 / 3 : ℝ) * w (k + 2) a := by
        rw [ConvexComb.mix_eval, hw_succ (k + 1) a, hw_succ k a]
        ring
      rw [hmix]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_ciSup (hw_bdd_above k) a) (by norm_num))
        (mul_le_mul_of_nonneg_left (le_ciSup (hw_bdd_above (k + 2)) a) (by norm_num))
    exact hopt.trans (add_le_add hsup_v le_rfl)
  have hβ_mono : Monotone β := monotone_nat_of_le_succ fun k ↦ by
    have h1 := hS_rec k
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have h2 : 3 * S (k + 1) - 3 * ((1 / 3 : ℝ) * S k + (2 / 3 : ℝ) * S (k + 2)) ≤
        3 * (δ / (3 * (4 : ℝ) ^ (k + 1))) := by linarith
    have h3 : S (k + 1) - S k - δ / (4 : ℝ) ^ (k + 1) ≤ 2 * (S (k + 2) - S (k + 1)) := by
      have hsimp : 3 * (δ / (3 * (4 : ℝ) ^ (k + 1))) = δ / (4 : ℝ) ^ (k + 1) := by
        field_simp
      linarith
    have h4 : (2 : ℝ) ^ (k + 1) * (S (k + 1) - S k - δ / (4 : ℝ) ^ (k + 1)) ≤
        (2 : ℝ) ^ (k + 1) * (2 * (S (k + 2) - S (k + 1))) :=
      mul_le_mul_of_nonneg_left h3 hpow_pos.le
    have h5 : (2 : ℝ) ^ (k + 1) * (δ / (4 : ℝ) ^ (k + 1)) = δ * (2 : ℝ)⁻¹ ^ (k + 1) := by
      have h4pow : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by
        rw [← mul_pow]; norm_num
      rw [h4pow, inv_pow]
      field_simp
    have hα : α k - δ * (2 : ℝ)⁻¹ ^ (k + 1) ≤ α (k + 1) := by
      dsimp only [α]
      rw [mul_sub, h5] at h4
      have hrhs : (2 : ℝ) ^ (k + 1) * (2 * (S (k + 2) - S (k + 1))) =
          (2 : ℝ) ^ (k + 1 + 1) * (S (k + 2) - S (k + 1)) := by
        rw [pow_succ]; ring
      linarith
    have hβ_diff : β (k + 1) - β k = α (k + 1) - α k + δ * (2 : ℝ)⁻¹ ^ (k + 1) := by
      dsimp only [β]
      rw [pow_succ]
      ring
    linarith
  have hα_le_M : ∀ k, α k ≤ M := fun k ↦ by
    have hSk1 : S (k + 1) ≤ S k + (2 : ℝ)⁻¹ ^ (k + 1) * M := ciSup_le fun a ↦ by
      rw [hw_succ]
      exact add_le_add (le_ciSup (hw_bdd_above k) a)
        (mul_le_mul_of_nonneg_left (abs_le.mp ((u k).abs_eval_le hbound a)).2 (by positivity))
    dsimp only [α]
    have hmul := mul_le_mul_of_nonneg_left (show S (k + 1) - S k ≤ (2 : ℝ)⁻¹ ^ (k + 1) * M by
      linarith) (show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) by positivity)
    have hcancel : (2 : ℝ) ^ (k + 1) * ((2 : ℝ)⁻¹ ^ (k + 1) * M) = M := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    linarith
  have hβ_bdd : BddAbove (Set.range β) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only [β]
    have : 0 ≤ δ * (2 : ℝ)⁻¹ ^ k := by positivity
    linarith [hα_le_M k]
  let L : ℝ := ⨆ k, β k
  have hS_telescope : ∀ K, S K = ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * α k := by
    intro K
    induction K with
    | zero => simp [hS0]
    | succ K ih =>
      rw [Finset.sum_range_succ, ← ih]
      dsimp only [α]
      have hcancel : (2 : ℝ)⁻¹ ^ (K + 1) * (2 : ℝ) ^ (K + 1) = 1 := by
        rw [← mul_pow]; norm_num
      calc S (K + 1) = S K + 1 * (S (K + 1) - S K) := by ring
        _ = S K + (2 : ℝ)⁻¹ ^ (K + 1) * ((2 : ℝ) ^ (K + 1) * (S (K + 1) - S K)) := by
            rw [← mul_assoc, hcancel]
  have hWb_le : W b ≤ L + (2 / 3 : ℝ) * δ := by
    have hSK_le : ∀ K, S K ≤ (1 - (2 : ℝ)⁻¹ ^ K) * L + (2 / 3 : ℝ) * δ := fun K ↦ by
      rw [hS_telescope K]
      have hsplit : ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * α k =
          ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * β k +
            δ * ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * (2 : ℝ)⁻¹ ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [β]; ring
      rw [hsplit, geom_quarter_sum]
      have h1 : ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * β k ≤
          (1 - (2 : ℝ)⁻¹ ^ K) * L := by
        calc ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * β k
            ≤ ∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1) * L :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (le_ciSup hβ_bdd k) (by positivity)
          _ = (∑ k ∈ Finset.range K, (2 : ℝ)⁻¹ ^ (k + 1)) * L := (Finset.sum_mul _ _ _).symm
          _ = (1 - (2 : ℝ)⁻¹ ^ K) * L := by rw [geom_half_sum]
      have h2 : δ * ((2 / 3 : ℝ) * (1 - (4 : ℝ)⁻¹ ^ K)) ≤ (2 / 3 : ℝ) * δ := by
        have h4 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ K := by positivity
        nlinarith
      linarith
    have hrhs : Tendsto (fun K : ℕ ↦ (1 - (2 : ℝ)⁻¹ ^ K) * L + (2 / 3 : ℝ) * δ)
        atTop (𝓝 ((1 - 0) * L + (2 / 3 : ℝ) * δ)) := by
      have ht : Tendsto (fun K : ℕ ↦ (2 : ℝ)⁻¹ ^ K) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      exact ((tendsto_const_nhds.sub ht).mul_const L).add tendsto_const_nhds
    simpa using le_of_tendsto_of_tendsto hS_tendsto hrhs (Eventually.of_forall hSK_le)
  -- Find K₀ with c - δ < β K₀
  have hlt_L : c - δ < L := by linarith
  obtain ⟨K₀, hK₀⟩ := exists_lt_of_lt_ciSup hlt_L
  -- Conclude for every N₀ : ℕ
  refine ⟨b, hbB, fun N₀ ↦ ?_⟩
  let K : ℕ := max K₀ N₀
  have hKK₀ : K₀ ≤ K := le_max_left _ _
  have hN₀_le : N₀ ≤ N K := le_trans (le_max_right K₀ N₀) (hN_ge_id K)
  -- Show (2 : ℝ)⁻¹ ^ K * β K₀ ≤ W b - S K
  have htail_S : (2 : ℝ)⁻¹ ^ K * β K₀ ≤ W b - S K := by
    have hstep : ∀ m, K ≤ m → ((2 : ℝ)⁻¹ ^ K - (2 : ℝ)⁻¹ ^ m) * β K₀ ≤ S m - S K := by
      intro m hKm
      have hdiff : S m - S K = ∑ j ∈ Finset.Ico K m, (2 : ℝ)⁻¹ ^ (j + 1) * α j := by
        rw [hS_telescope m, hS_telescope K]
        have hadd := Finset.sum_range_add_sum_Ico (f := fun j ↦ (2 : ℝ)⁻¹ ^ (j + 1) * α j) hKm
        linarith
      rw [hdiff, ← geom_half_Ico K m hKm, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjK : K ≤ j := (Finset.mem_Ico.mp hj).1
      have hβle : β K₀ ≤ α j := by
        have h1 : β K₀ ≤ β j := hβ_mono (le_trans hKK₀ hjK)
        have h2 : β j ≤ α j := by
          dsimp only [β]
          linarith [show (0 : ℝ) ≤ δ * (2 : ℝ)⁻¹ ^ j by positivity]
        exact h1.trans h2
      exact mul_le_mul_of_nonneg_left hβle (by positivity)
    have hlhs : Tendsto (fun m ↦ ((2 : ℝ)⁻¹ ^ K - (2 : ℝ)⁻¹ ^ m) * β K₀)
        atTop (𝓝 (((2 : ℝ)⁻¹ ^ K - 0) * β K₀)) := by
      have ht : Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      exact (tendsto_const_nhds.sub ht).mul_const (β K₀)
    have hrhs : Tendsto (fun m ↦ S m - S K) atTop (𝓝 (W b - S K)) :=
      hS_tendsto.sub tendsto_const_nhds
    simpa using le_of_tendsto_of_tendsto hlhs hrhs (eventually_atTop.mpr ⟨K, hstep⟩)
  have hWb_gt : (2 : ℝ)⁻¹ ^ K * (c - ε) < W b - w K b := by
    have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ K := by positivity
    have hwKb : w K b ≤ S K := le_ciSup (hw_bdd_above K) b
    have hce : c - ε < β K₀ := by
      have hδ_lt : δ < ε := by dsimp only [δ]; linarith
      linarith
    calc (2 : ℝ)⁻¹ ^ K * (c - ε) < (2 : ℝ)⁻¹ ^ K * β K₀ := mul_lt_mul_of_pos_left hce hpow
      _ ≤ W b - S K := htail_S
      _ ≤ W b - w K b := by linarith
  by_contra hnone
  push Not at hnone
  have htail_W : W b - w K b = ∑' n, lam (n + N K) * g (n + N K) b := by
    have h := (hsumm_g b).sum_add_tsum_nat_add (N K)
    rw [hsum_lam_eval] at h
    linarith
  have hlam_tail : ∑' n, lam (n + N K) = (2 : ℝ)⁻¹ ^ K := by
    have h := hlam_hasSum.summable.sum_add_tsum_nat_add (N K)
    rw [hlam_hasSum.tsum_eq, hsum_lam_range] at h
    linarith
  have hsum_tail_g : Summable (fun n ↦ lam (n + N K) * g (n + N K) b) :=
    (summable_nat_add_iff (N K)).mpr (hsumm_g b)
  have hsum_tail_lam : Summable (fun n ↦ lam (n + N K)) :=
    (summable_nat_add_iff (N K)).mpr hlam_hasSum.summable
  have hle : W b - w K b ≤ (2 : ℝ)⁻¹ ^ K * (c - ε) := by
    rw [htail_W]
    calc ∑' n, lam (n + N K) * g (n + N K) b
        ≤ ∑' n, lam (n + N K) * (c - ε) := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_tail_g (hsum_tail_lam.mul_right _)
          have hge : N₀ ≤ n + N K := le_trans hN₀_le (Nat.le_add_left _ _)
          exact mul_le_mul_of_nonneg_left (hnone (n + N K) hge) (hlam_nonneg _)
      _ = (2 : ℝ)⁻¹ ^ K * (c - ε) := by rw [tsum_mul_right, hlam_tail]
  linarith

end Simons

section JamesHirschfeld

/-- **James's reflexivity theorem for separable Banach spaces (1957)**: if every continuous linear
functional on a separable Banach space `E` over `ℝ` or `ℂ` attains its norm on the closed unit
ball, then `E` is reflexive. -/
theorem surjective_inclusionInDoubleDual_of_forall_isNormAttaining_of_separableSpace
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (h : ∀ f : StrongDual 𝕜 E, IsNormAttaining f) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E) := by
  by_contra hnot
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ : StrongDual 𝕜 (StrongDual 𝕜 E),
      φ ∉ Set.range (inclusionInDoubleDual 𝕜 E) := by
    simpa [Function.Surjective] using hnot
  let R : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    LinearMap.range (inclusionInDoubleDual 𝕜 E).toLinearMap
  have hR_set : (R : Set (StrongDual 𝕜 (StrongDual 𝕜 E))) =
      Set.range (inclusionInDoubleDual 𝕜 E) := rfl
  have hR_closed : IsClosed (R : Set (StrongDual 𝕜 (StrongDual 𝕜 E))) := by
    have heq : (R : Set (StrongDual 𝕜 (StrongDual 𝕜 E))) =
        Set.range (inclusionInDoubleDualLi (E := E) 𝕜) := rfl
    rw [heq]
    exact (inclusionInDoubleDualLi (E := E) 𝕜).isometry.isUniformInducing.isComplete_range.isClosed
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ hφ₀ ⟨0, by simp [h0]⟩
  have hφ₀_norm_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ₀_ne
  let φ : StrongDual 𝕜 (StrongDual 𝕜 E) := ((‖φ₀‖⁻¹ : ℝ) : 𝕜) • φ₀
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hφ₀_norm_pos),
      inv_mul_cancel₀ hφ₀_norm_pos.ne']
  have hφ_not_mem : φ ∉ (R : Set (StrongDual 𝕜 (StrongDual 𝕜 E))) := by
    intro hmem
    have hsmul : ((‖φ₀‖ : ℝ) : 𝕜) • φ ∈ R := R.smul_mem _ hmem
    have heq : ((‖φ₀‖ : ℝ) : 𝕜) • φ = φ₀ := by
      simp only [φ, smul_smul, ← map_mul, mul_inv_cancel₀ hφ₀_norm_pos.ne', map_one, one_smul]
    rw [heq] at hsmul
    exact hφ₀ hsmul
  let d : ℝ := Metric.infDist φ (R : Set (StrongDual 𝕜 (StrongDual 𝕜 E)))
  have hd_pos : 0 < d := by
    have hne : (R : Set (StrongDual 𝕜 (StrongDual 𝕜 E))).Nonempty := ⟨0, R.zero_mem⟩
    have hge : 0 ≤ d := Metric.infDist_nonneg
    refine lt_of_le_of_ne hge fun h0 ↦ hφ_not_mem ?_
    exact (hR_closed.mem_iff_infDist_zero hne).mpr h0.symm
  obtain ⟨Φ, hΦ_ker, hΦ_norm, hΦ_φ⟩ := Submodule.exists_dual_eq_infDist R φ
  obtain ⟨z, hz_dense⟩ := TopologicalSpace.exists_dense_seq E
  have hstep : ∀ n : ℕ, ∃ f : StrongDual 𝕜 E,
      ‖f‖ ≤ 1 ∧ φ f = ((d / 2 : ℝ) : 𝕜) ∧ ∀ k : Fin (n + 1), f (z k) = 0 := by
    intro n
    let g_fam : Option (Fin (n + 1)) → StrongDual 𝕜 (StrongDual 𝕜 E) :=
      fun o ↦ match o with
        | none => φ
        | some k => inclusionInDoubleDual 𝕜 E (z k)
    obtain ⟨f₀, hf₀_norm, hf₀_eq⟩ :=
      StrongDual.exists_norm_lt_and_forall_apply_eq Φ g_fam (ε := 1) zero_lt_one
    let f : StrongDual 𝕜 E := ((2⁻¹ : ℝ) : 𝕜) • f₀
    refine ⟨f, ?_, ?_, ?_⟩
    · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity)]
      linarith
    · have hnone := hf₀_eq none
      dsimp only [g_fam] at hnone
      rw [map_smul, hnone, hΦ_φ, smul_eq_mul, ← map_mul]
      congr 1; ring
    · intro k
      have hsome := hf₀_eq (some k)
      dsimp only [g_fam] at hsome
      have hzk_mem : inclusionInDoubleDual 𝕜 E (z k) ∈ R := ⟨z k, rfl⟩
      have hzk0 : Φ (inclusionInDoubleDual 𝕜 E (z k)) = 0 := hΦ_ker _ hzk_mem
      have hf₀_zk : f₀ (z k) = 0 := by
        simpa [dual_def] using hsome.trans hzk0
      simp [f, hf₀_zk]
  choose f hf_norm hf_φ hf_zero using hstep
  have hf_tendsto_zero : ∀ x : E, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hz_dense x η hη
    refine ⟨k, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    have hfk : f n (z k) = 0 := hf_zero n ⟨k, Nat.lt_succ_of_le hn⟩
    calc ‖f n x‖ = ‖f n (x - z k)‖ := by rw [map_sub, hfk, sub_zero]
      _ ≤ ‖f n‖ * ‖x - z k‖ := (f n).le_opNorm _
      _ ≤ 1 * ‖x - z k‖ := mul_le_mul_of_nonneg_right (hf_norm n) (norm_nonneg _)
      _ = dist x (z k) := by rw [one_mul, dist_eq_norm]
      _ < η := hk
  -- Apply Simons's inequality on A = closedBall 0 1 in E'' with boundary B = J (closedBall 0 1)
  let A := Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 E)) 1
  have : Nonempty A := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let B : Set A := {ψ : A | ∃ x : E, ‖x‖ ≤ 1 ∧ ψ.val = inclusionInDoubleDual 𝕜 E x}
  let g : ℕ → A → ℝ := fun n ψ ↦ RCLike.re (ψ.val (f n))
  have hbound : ∀ n (ψ : A), |g n ψ| ≤ 1 := fun n ψ ↦ by
    have hψ : ‖ψ.val‖ ≤ 1 := by
        simpa only [dist_zero_right] using Metric.mem_closedBall.mp ψ.property
    calc |RCLike.re (ψ.val (f n))|
        ≤ ‖ψ.val (f n)‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖ψ.val‖ * ‖f n‖ := ψ.val.le_opNorm _
      _ ≤ 1 * 1 := mul_le_mul hψ (hf_norm n) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hboundary : ∀ w : ℕ → ℝ, (∀ n, 0 ≤ w n) → HasSum w 1 →
      ∃ b ∈ B, ∀ a : A, ∑' n, w n * g n a ≤ ∑' n, w n * g n b := by
    intro w hw hw1
    have hsumm_F : Summable (fun n ↦ ((w n : ℝ) : 𝕜) • f n) := by
      refine Summable.of_norm_bounded hw1.summable fun n ↦ ?_
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hw n)]
      exact mul_le_of_le_one_right (hw n) (hf_norm n)
    let F : StrongDual 𝕜 E := ∑' n, ((w n : ℝ) : 𝕜) • f n
    have hre_eval : ∀ ψ : StrongDual 𝕜 (StrongDual 𝕜 E),
        RCLike.re (ψ F) = ∑' n, w n * RCLike.re (ψ (f n)) := fun ψ ↦ by
      have h1 : ψ F = ∑' n, ((w n : ℝ) : 𝕜) * ψ (f n) := by
        simpa only [F, map_smul, smul_eq_mul] using ψ.map_tsum hsumm_F
      have hsumm_ψ : Summable (fun n ↦ ((w n : ℝ) : 𝕜) * ψ (f n)) := by
        simpa only [map_smul, smul_eq_mul] using ψ.summable hsumm_F
      rw [h1, ← RCLike.reCLM_apply, RCLike.reCLM.map_tsum hsumm_ψ]
      refine tsum_congr fun n ↦ ?_
      rw [RCLike.reCLM_apply, RCLike.re_ofReal_mul]
    obtain ⟨x₀, hx₀_le, hx₀_eq⟩ := (isNormAttaining_iff F).mp (h F)
    obtain ⟨x, hx_le, hx_re⟩ : ∃ x : E, ‖x‖ ≤ 1 ∧ RCLike.re (F x) = ‖F‖ := by
      by_cases hFx₀ : F x₀ = 0
      · refine ⟨0, by simp, ?_⟩
        rw [map_zero, map_zero, ← hx₀_eq, hFx₀, norm_zero]
      · let α : 𝕜 := ((‖F x₀‖ : ℝ) : 𝕜) / F x₀
        have hα_norm : ‖α‖ = 1 := by
          rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr hFx₀)]
        refine ⟨α • x₀, ?_, ?_⟩
        · rw [norm_smul, hα_norm, one_mul]; exact hx₀_le
        · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hFx₀, RCLike.ofReal_re, hx₀_eq]
    have hJx_mem : inclusionInDoubleDual 𝕜 E x ∈ A := by
      simp only [A, Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖inclusionInDoubleDual 𝕜 E x‖ = ‖x‖ :=
        (inclusionInDoubleDualLi (E := E) 𝕜).norm_map x
      exact hnorm.le.trans hx_le
    let b : A := ⟨inclusionInDoubleDual 𝕜 E x, hJx_mem⟩
    refine ⟨b, ⟨x, hx_le, rfl⟩, fun a ↦ ?_⟩
    have ha_norm : ‖a.val‖ ≤ 1 := by
        simpa only [dist_zero_right] using Metric.mem_closedBall.mp a.property
    rw [← hre_eval a.val, ← hre_eval b.val]
    have hb_eq : RCLike.re (b.val F) = ‖F‖ := by
      simpa [b, dual_def] using hx_re
    rw [hb_eq]
    calc RCLike.re (a.val F) ≤ ‖a.val F‖ := RCLike.re_le_norm _
      _ ≤ ‖a.val‖ * ‖F‖ := a.val.le_opNorm F
      _ ≤ 1 * ‖F‖ := mul_le_mul_of_nonneg_right ha_norm (norm_nonneg F)
      _ = ‖F‖ := one_mul _
  have hconv : ∀ (s : Finset ℕ) (t : ℕ → ℝ), (∀ i ∈ s, 0 ≤ t i) → ∑ i ∈ s, t i = 1 →
      ∃ a : A, d / 2 ≤ ∑ i ∈ s, t i * g i a := by
    intro s t _ hsum
    have hφ_mem : φ ∈ A := by
      simp [A, Metric.mem_closedBall, dist_zero_right, hφ_norm]
    refine ⟨⟨φ, hφ_mem⟩, ?_⟩
    have hterm : ∀ i ∈ s, t i * g i ⟨φ, hφ_mem⟩ = t i * (d / 2) := fun i _ ↦ by
      simp only [g, hf_φ, RCLike.ofReal_re]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum, one_mul]
  obtain ⟨b, ⟨x, _, hbx⟩, hinf⟩ :=
    exists_lt_limsup_of_boundary hbound hboundary hconv (ε := d / 4) (by positivity)
  have hlim := Metric.tendsto_atTop.mp (hf_tendsto_zero x) (d / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hlim
  obtain ⟨n, hn, hgt⟩ := hinf N₀
  have hlt := hN₀ n hn
  rw [dist_zero_right] at hlt
  have hle_norm : g n b ≤ ‖f n x‖ := by
    dsimp only [g]
    rw [hbx, dual_def]
    exact RCLike.re_le_norm _
  linarith

/-- **Hirschfeld's theorem (1958)**: a Banach space `E` over `ℝ` or `ℂ` is reflexive if and only
if every closed linear subspace of `E` is proximinal. -/
theorem surjective_inclusionInDoubleDual_iff_forall_isClosed_isProximinal
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    (∀ M : Submodule 𝕜 E, IsClosed (M : Set E) → NormedSpace.IsProximinal (M : Set E)) ↔
      Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E) := by
  refine ⟨fun hprox ↦ ?_, fun hE M hM ↦
    M.isProximinal_of_isClosed_of_surjective_inclusionInDoubleDual hM hE⟩
  by_contra hnot
  obtain ⟨S, hS_closed, hS_sep, hS_not⟩ :=
    TauCeti.exists_isClosed_isSeparable_not_surjective_inclusionInDoubleDual hnot
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have : TopologicalSpace.SeparableSpace S := hS_sep.separableSpace
  apply hS_not
  refine surjective_inclusionInDoubleDual_of_forall_isNormAttaining_of_separableSpace fun f ↦ ?_
  rw [← StrongDual.isProximinal_ker_iff_isNormAttaining]
  let K : Submodule 𝕜 S := LinearMap.ker f.toLinearMap
  have hK_closed : IsClosed (K : Set S) := f.isClosed_ker
  let M : Submodule 𝕜 E := K.map S.subtype
  have hM_set : (M : Set E) = Subtype.val '' (K : Set S) := rfl
  have hM_closed : IsClosed (M : Set E) := by
    rw [hM_set]
    exact hS_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hK_closed
  have hM_prox : NormedSpace.IsProximinal (M : Set E) := hprox M hM_closed
  have hM_ne : (M : Set E).Nonempty := ⟨0, M.zero_mem⟩
  have hK_ne : (K : Set S).Nonempty := ⟨0, K.zero_mem⟩
  intro x
  obtain ⟨y, hy⟩ := hM_prox (x : E)
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le hM_ne] at hy
  obtain ⟨hyM, hy_min⟩ := hy
  obtain ⟨y₀, hy₀K, rfl⟩ := hyM
  refine ⟨y₀, (NormedSpace.mem_metricProjSet_iff_forall_dist_le hK_ne).mpr ⟨hy₀K, fun z hz ↦ ?_⟩⟩
  exact hy_min (z : E) ⟨z, hz, rfl⟩

/-- **Non-reflexivity of `c₀`**: the canonical Banach space `C₀(ℕ, ℝ)` is not reflexive, since
the closed hyperplane `LinearMap.ker dyadicFunctional.toLinearMap` is not proximinal. -/
theorem not_surjective_inclusionInDoubleDual_zeroAtInfty_nat :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ)) := fun h ↦
  not_isProximinal_ker_dyadicFunctional
    ((surjective_inclusionInDoubleDual_iff_forall_isClosed_isProximinal.mpr h)
      (LinearMap.ker dyadicFunctional.toLinearMap) isClosed_ker_dyadicFunctional)

/-- **Reflexive proximinality witness**: every closed linear subspace of the 2-dimensional real
Euclidean space `EuclideanSpace ℝ (Fin 2)` is proximinal. -/
theorem forall_isClosed_isProximinal_euclideanSpace
    (M : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsClosed (M : Set (EuclideanSpace ℝ (Fin 2)))) :
    NormedSpace.IsProximinal (M : Set (EuclideanSpace ℝ (Fin 2))) :=
  (surjective_inclusionInDoubleDual_iff_forall_isClosed_isProximinal.mpr
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional) M hM

end JamesHirschfeld

end NormedSpace
