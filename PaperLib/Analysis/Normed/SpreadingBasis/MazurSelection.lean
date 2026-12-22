module

public import PaperLib.Analysis.Normed.SpreadingBasis.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import PaperLib.Analysis.NormedSpace.WeakTopology
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Bases.Basic

/-!
# Mazur's Basic-Sequence Selection Theorem

This module proves Mazur's classical basic-sequence selection theorem over `ℝ`, using standard
Lean axioms and without assuming completeness of the ambient normed space:

1. **Finite-dimensional subspace extension (`PaperLib.NormedSpace.mazur_subspace_extension`)**:
   for any infinite-dimensional real normed space `X`, any finite-dimensional subspace `M ≤ X`,
   and any `ε > 0`, a compactness-and-net argument on the unit sphere of `M`, Hahn–Banach norming
   functionals, and common-kernel extraction yield a unit vector `x : X` satisfying
   `‖y‖ ≤ (1 + ε) * ‖y + t • x‖` for all `y ∈ M` and `t : ℝ`.
2. **Mazur's basic-sequence selection theorem
   (`PaperLib.NormedSpace.exists_normalized_isBasicSequence`)**: iterating
   `mazur_subspace_extension` with `εₙ = exp(2⁻⁽ⁿ⁺¹⁾) - 1` produces a normalized sequence
   `b : ℕ → X` whose partial-sum projections on the finite-dimensional spans inside
   `S = closure (span ℝ (range b))` extend uniformly by `LinearMap.extendOfNorm` to a
   `SchauderBasis.RankOneDecomposition` of `S`, yielding `IsBasicSequence b`.
3. **Linear independence and coefficient uniqueness**: every basic sequence is linearly
   independent (`PaperLib.NormedSpace.IsBasicSequence.linearIndependent`), and any series
   convergent along any nontrivial summation filter below `atTop` lies in `S` with coordinates
   recovered by the basis coordinate functionals
   (`PaperLib.NormedSpace.IsBasicSequence.exists_coord_eq_of_hasSum`,
   `PaperLib.NormedSpace.IsBasicSequence.eq_zero_of_hasSum`).
4. **Examples and finite-dimensional obstruction**: existence of a normalized basic sequence in
   `ℓ²(ℕ; ℝ)` and nonexistence of basic sequences in finite-dimensional real normed spaces.

## Main declarations

- `PaperLib.NormedSpace.mazur_subspace_extension`
- `PaperLib.NormedSpace.exists_normalized_isBasicSequence`
- `PaperLib.NormedSpace.IsBasicSequence.linearIndependent`
- `PaperLib.NormedSpace.IsBasicSequence.exists_coord_eq_of_hasSum`
- `PaperLib.NormedSpace.IsBasicSequence.eq_zero_of_hasSum`
- `PaperLib.NormedSpace.exists_normalized_isBasicSequence_lp_two_nat`
- `PaperLib.NormedSpace.not_exists_isBasicSequence_of_finiteDimensional`

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Springer, 2016, §1.5.
* Tomasz Kania, Jerzy Kąkol, *Pointwise function spaces over compacta are not weak Banach
  spaces*, arXiv:2608.17549 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped BigOperators Topology

namespace PaperLib.NormedSpace

/-! ### 1. Finite-Dimensional Subspace Extension -/

section SubspaceExtension

/-- **Mazur's finite-dimensional subspace extension lemma.** In any infinite-dimensional real
normed space `X`, given a finite-dimensional subspace `M ≤ X` and `ε > 0`, there exists a unit
vector `x : X` such that `‖y‖ ≤ (1 + ε) * ‖y + t • x‖` for all `y ∈ M` and `t : ℝ`. -/
theorem mazur_subspace_extension {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) (M : Submodule ℝ X) [FiniteDimensional ℝ M]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X, ‖x‖ = 1 ∧ ∀ y ∈ M, ∀ t : ℝ, ‖y‖ ≤ (1 + ε) * ‖y + t • x‖ := by
  classical
  by_cases hbot : M = ⊥
  · obtain ⟨v, hv, -⟩ :=
      _root_.NormedSpace.exists_ne_zero_mem_iInter_ker_of_not_finiteDimensional hinf ∅
    refine ⟨‖v‖⁻¹ • v, ?_, fun y hy t ↦ ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · rw [hbot, Submodule.mem_bot] at hy
      subst hy
      rw [norm_zero]
      positivity
  · have hcompact : IsCompact (Metric.sphere (0 : M) 1) := isCompact_sphere (0 : M) 1
    set η : ℝ := ε / (2 * (1 + ε)) with hη_def
    have hη_pos : 0 < η := by positivity
    obtain ⟨T, hT_sub, hT_fin, hT_cover⟩ :=
      Metric.finite_approx_of_totallyBounded hcompact.totallyBounded η hη_pos
    let F_sub : Finset M := hT_fin.toFinset
    have hF_dual : ∀ z : F_sub, ∃ φ : StrongDual ℝ X, ‖φ‖ = 1 ∧ φ (z.val : X) = 1 := by
      intro ⟨z, hz⟩
      have hz_sphere : z ∈ Metric.sphere (0 : M) 1 :=
        hT_sub (hT_fin.mem_toFinset.mp hz)
      have hz_norm : ‖(z : X)‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hz_sphere
      obtain ⟨φ, hφ_norm, hφ_eval⟩ :=
        exists_dual_vector ℝ (z : X) (by rw [hz_norm]; exact one_ne_zero)
      refine ⟨φ, hφ_norm, ?_⟩
      simpa [hz_norm] using hφ_eval
    choose φOf hφ_norm hφ_eval using hF_dual
    let G : Finset (StrongDual ℝ X) := Finset.univ.image φOf
    obtain ⟨v, hv_ne, hv_ker⟩ :=
      _root_.NormedSpace.exists_ne_zero_mem_iInter_ker_of_not_finiteDimensional hinf G
    let x : X := ‖v‖⁻¹ • v
    have hx_norm : ‖x‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    refine ⟨x, hx_norm, fun y hy t ↦ ?_⟩
    by_cases hy0 : y = 0
    · subst hy0
      rw [norm_zero]
      positivity
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : M := ‖y‖⁻¹ • ⟨y, hy⟩
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ hy_pos.ne'
      have hu_sphere : u ∈ Metric.sphere (0 : M) 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hu_norm
      obtain ⟨z, hzT, huz⟩ := Set.mem_iUnion₂.mp (hT_cover hu_sphere)
      have hzF : z ∈ F_sub := hT_fin.mem_toFinset.mpr hzT
      let φ : StrongDual ℝ X := φOf ⟨z, hzF⟩
      have hφ1 : ‖φ‖ = 1 := hφ_norm ⟨z, hzF⟩
      have hφz : φ (z : X) = 1 := hφ_eval ⟨z, hzF⟩
      have hφx : φ x = 0 := by
        have hφ_mem : φ ∈ G :=
          Finset.mem_image_of_mem φOf (Finset.mem_univ (⟨z, hzF⟩ : F_sub))
        simp [x, map_smul, hv_ker φ hφ_mem]
      let s : ℝ := ‖y‖⁻¹ * t
      have h_z_ge : 1 ≤ ‖(z : X) + s • x‖ := by
        have h1 : |φ ((z : X) + s • x)| = 1 := by
          rw [map_add, map_smul, smul_eq_mul, hφz, hφx, mul_zero, add_zero, abs_one]
        have h2 : |φ ((z : X) + s • x)| ≤ ‖φ‖ * ‖(z : X) + s • x‖ := φ.le_opNorm _
        rw [h1, hφ1, one_mul] at h2
        exact h2
      have huz_lt : ‖(u : X) - (z : X)‖ < η := by
        simpa [Metric.mem_ball, dist_eq_norm] using huz
      have h_u_ge : 1 - η ≤ ‖(u : X) + s • x‖ := by
        have htri : ‖(z : X) + s • x‖ ≤ ‖(u : X) + s • x‖ + ‖(u : X) - (z : X)‖ := by
          calc ‖(z : X) + s • x‖
              = ‖((u : X) + s • x) - ((u : X) - (z : X))‖ := by
                congr 1; abel
            _ ≤ ‖(u : X) + s • x‖ + ‖(u : X) - (z : X)‖ := norm_sub_le _ _
        linarith
      have h_inv_le : 1 / (1 + ε) ≤ 1 - η := by
        rw [hη_def, le_sub_iff_add_le]
        calc 1 / (1 + ε) + ε / (2 * (1 + ε))
            = (2 + ε) / (2 * (1 + ε)) := by field_simp
          _ ≤ (2 * (1 + ε)) / (2 * (1 + ε)) := by gcongr; linarith
          _ = 1 := div_self (by positivity)
      have h_unit : 1 / (1 + ε) ≤ ‖(u : X) + s • x‖ := h_inv_le.trans h_u_ge
      have h_scale : (u : X) + s • x = ‖y‖⁻¹ • (y + t • x) := by
        simp only [u, s, SetLike.val_smul, smul_add, smul_smul]
      rw [h_scale, norm_smul, norm_inv, norm_norm] at h_unit
      have hmul := mul_le_mul_of_nonneg_left h_unit
        (mul_nonneg (by positivity : 0 ≤ 1 + ε) hy_pos.le)
      have hlhs : (1 + ε) * ‖y‖ * (1 / (1 + ε)) = ‖y‖ := by
        field_simp
      have hrhs : (1 + ε) * ‖y‖ * (‖y‖⁻¹ * ‖y + t • x‖) = (1 + ε) * ‖y + t • x‖ := by
        rw [mul_assoc (1 + ε) ‖y‖, ← mul_assoc ‖y‖ ‖y‖⁻¹, mul_inv_cancel₀ hy_pos.ne', one_mul]
      linarith

end SubspaceExtension

/-! ### 2. Mazur's Basic-Sequence Selection Theorem -/

section SelectionTheorem

private lemma sum_half_pow_succ_eq (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma prod_exp_half_le_exp_one (m N : ℕ) :
    ∏ j ∈ Finset.Ico m N, Real.exp ((1 / 2 : ℝ) ^ (j + 1)) ≤ Real.exp 1 := by
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  by_cases hmn : m ≤ N
  · calc ∑ j ∈ Finset.Ico m N, (1 / 2 : ℝ) ^ (j + 1)
        ≤ ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            (fun _ _ _ ↦ by positivity)
      _ = 1 - (1 / 2 : ℝ) ^ N := sum_half_pow_succ_eq N
      _ ≤ 1 := sub_le_self _ (by positivity)
  · have h_empty : Finset.Ico m N = ∅ := Finset.Ico_eq_empty (by omega)
    simp [h_empty]

private lemma linearIndependent_of_partial_sum_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {b : ℕ → X} (hb_norm : ∀ n, ‖b n‖ = 1)
    (hbound : ∀ (c : ℕ → ℝ) {m N : ℕ}, m ≤ N →
      ‖∑ i ∈ Finset.range m, c i • b i‖ ≤ Real.exp 1 * ‖∑ i ∈ Finset.range N, c i • b i‖) :
    LinearIndependent ℝ b := by
  refine linearIndependent_iff.mpr fun l hl ↦ ?_
  ext m
  let N : ℕ := max (l.support.sup (· + 1)) (m + 1)
  have hsupp_sub : l.support ⊆ Finset.range N := fun i hi ↦ by
    refine Finset.mem_range.mpr ?_
    have hlt : i + 1 ≤ l.support.sup (· + 1) := Finset.le_sup (f := (· + 1)) hi
    exact lt_of_lt_of_le (Nat.lt_succ_self i) (hlt.trans (le_max_left _ _))
  have hsumN : ∑ i ∈ Finset.range N, l i • b i = 0 := by
    rw [← Finset.sum_subset hsupp_sub fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]]
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hl
  have hm1_le : m + 1 ≤ N := le_max_right _ _
  have hm_le : m ≤ N := (Nat.le_succ m).trans hm1_le
  have hm0 : ‖∑ i ∈ Finset.range m, l i • b i‖ = 0 := by
    have hle := hbound l hm_le
    rw [hsumN, norm_zero, mul_zero] at hle
    exact le_antisymm hle (norm_nonneg _)
  have hm1 : ‖∑ i ∈ Finset.range (m + 1), l i • b i‖ = 0 := by
    have hle := hbound l hm1_le
    rw [hsumN, norm_zero, mul_zero] at hle
    exact le_antisymm hle (norm_nonneg _)
  have hterm : l m • b m = 0 := by
    have h0 := norm_eq_zero.mp hm0
    have h1 := norm_eq_zero.mp hm1
    rw [Finset.sum_range_succ, h0, zero_add] at h1
    exact h1
  have hnorm : |l m| * ‖b m‖ = 0 := by
    simpa [norm_smul, Real.norm_eq_abs] using congrArg norm hterm
  rw [hb_norm m, mul_one, abs_eq_zero] at hnorm
  exact hnorm

/-- **Mazur's basic-sequence selection theorem.** Every infinite-dimensional real normed space
`X` contains a normalized basic sequence `b : ℕ → X`. -/
theorem exists_normalized_isBasicSequence {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hinf : ¬ FiniteDimensional ℝ X) :
    ∃ b : ℕ → X, (∀ n, ‖b n‖ = 1) ∧ IsBasicSequence b := by
  classical
  let ε : ℕ → ℝ := fun n ↦ Real.exp ((1 / 2 : ℝ) ^ (n + 1)) - 1
  have hε_pos (n : ℕ) : 0 < ε n := by
    dsimp [ε]
    linarith [Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1))]
  have h_one_add_ε (n : ℕ) : 1 + ε n = Real.exp ((1 / 2 : ℝ) ^ (n + 1)) := by
    dsimp [ε]; ring
  let nextChoice (n : ℕ) (f : Fin n → X) :
      { x : X // ‖x‖ = 1 ∧
        ∀ y ∈ Submodule.span ℝ (Set.range f), ∀ t : ℝ, ‖y‖ ≤ (1 + ε n) * ‖y + t • x‖ } :=
    have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    ⟨(mazur_subspace_extension hinf (Submodule.span ℝ (Set.range f)) (hε_pos n)).choose,
      (mazur_subspace_extension hinf (Submodule.span ℝ (Set.range f)) (hε_pos n)).choose_spec⟩
  let prefixFin : ∀ n : ℕ, Fin n → X :=
    Nat.rec Fin.elim0 fun n f ↦ Fin.snoc f (nextChoice n f).val
  let b : ℕ → X := fun n ↦ (nextChoice n (prefixFin n)).val
  have hb_norm (n : ℕ) : ‖b n‖ = 1 := (nextChoice n (prefixFin n)).property.1
  have hprefix_eq : ∀ (n : ℕ) (i : Fin n), prefixFin n i = b i.val := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [prefixFin, b]
      · simpa [prefixFin] using ih j
  have hstep_bound (n : ℕ) (c : ℕ → ℝ) :
      ‖∑ i ∈ Finset.range n, c i • b i‖ ≤
        (1 + ε n) * ‖∑ i ∈ Finset.range (n + 1), c i • b i‖ := by
    have hmem : ∑ i ∈ Finset.range n, c i • b i ∈ Submodule.span ℝ (Set.range (prefixFin n)) := by
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, ?_⟩
      exact hprefix_eq n ⟨i, Finset.mem_range.mp hi⟩
    rw [Finset.sum_range_succ]
    exact (nextChoice n (prefixFin n)).property.2 _ hmem (c n)
  have hprod_bound (c : ℕ → ℝ) {m N : ℕ} (hmN : m ≤ N) :
      ‖∑ i ∈ Finset.range m, c i • b i‖ ≤
        (∏ j ∈ Finset.Ico m N, (1 + ε j)) * ‖∑ i ∈ Finset.range N, c i • b i‖ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmN
    induction k with
    | zero => simp
    | succ k ih =>
      have hmk : m ≤ m + k := Nat.le_add_right m k
      have hk1 := hstep_bound (m + k) c
      have hP_nonneg : 0 ≤ ∏ j ∈ Finset.Ico m (m + k), (1 + ε j) :=
        Finset.prod_nonneg fun j _ ↦ by linarith [hε_pos j]
      calc ‖∑ i ∈ Finset.range m, c i • b i‖
          ≤ (∏ j ∈ Finset.Ico m (m + k), (1 + ε j)) *
              ‖∑ i ∈ Finset.range (m + k), c i • b i‖ := ih hmk
        _ ≤ (∏ j ∈ Finset.Ico m (m + k), (1 + ε j)) *
              ((1 + ε (m + k)) * ‖∑ i ∈ Finset.range (m + k + 1), c i • b i‖) :=
            mul_le_mul_of_nonneg_left hk1 hP_nonneg
        _ = (∏ j ∈ Finset.Ico m (m + (k + 1)), (1 + ε j)) *
              ‖∑ i ∈ Finset.range (m + (k + 1)), c i • b i‖ := by
            rw [← mul_assoc, ← Finset.prod_Ico_succ_top hmk, Nat.add_assoc]
  have hbound (c : ℕ → ℝ) {m N : ℕ} (hmN : m ≤ N) :
      ‖∑ i ∈ Finset.range m, c i • b i‖ ≤ Real.exp 1 * ‖∑ i ∈ Finset.range N, c i • b i‖ := by
    have h1 := hprod_bound c hmN
    have h2 : ∏ j ∈ Finset.Ico m N, (1 + ε j) ≤ Real.exp 1 := by
      simp_rw [h_one_add_ε]
      exact prod_exp_half_le_exp_one m N
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hb_li : LinearIndependent ℝ b := linearIndependent_of_partial_sum_bound hb_norm hbound
  let S : Submodule ℝ X := (Submodule.span ℝ (Set.range b)).topologicalClosure
  let bS : ℕ → S := fun i ↦
    ⟨b i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hbS_li : LinearIndependent ℝ bS := hb_li.of_comp S.subtype
  let e : (ℕ →₀ ℝ) →ₗ[ℝ] S := Finsupp.linearCombination ℝ bS
  have he_dense : DenseRange e := by
    rw [DenseRange]
    intro x
    have hx_cl : (x : X) ∈ closure (Submodule.span ℝ (Set.range b) : Set X) := by
      have hx_mem : (x : X) ∈ (Submodule.span ℝ (Set.range b)).topologicalClosure := x.property
      simpa only [← SetLike.mem_coe, Submodule.topologicalClosure_coe] using hx_mem
    have himg : (Subtype.val '' Set.range e) = (Submodule.span ℝ (Set.range b) : Set X) := by
      rw [← Finsupp.range_linearCombination, ← LinearMap.coe_range]
      ext y
      simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_range]
      constructor
      · rintro ⟨w, ⟨c, rfl⟩, rfl⟩
        exact ⟨c, by simp [e, Finsupp.linearCombination_apply, Finsupp.sum, bS]⟩
      · rintro ⟨c, rfl⟩
        exact ⟨e c, ⟨c, rfl⟩, by simp [e, Finsupp.linearCombination_apply, Finsupp.sum, bS]⟩
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage, himg]
    exact hx_cl
  let V (n : ℕ) : Submodule ℝ S := Submodule.span ℝ (Set.range fun i : Fin n ↦ bS i.val)
  let proj₀ (n : ℕ) : (ℕ →₀ ℝ) →ₗ[ℝ] V n :=
    { toFun := fun c ↦
        ⟨∑ i ∈ Finset.range n, c i • bS i, Submodule.sum_mem _ fun i hi ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)⟩
      map_add' := fun c d ↦ by
        ext1
        simp only [Submodule.coe_add, FunLike.coe_add,
          Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext1
        simp only [RingHom.id_apply, SetLike.val_smul,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul] }
  have hproj₀_bound (n : ℕ) (c : ℕ →₀ ℝ) : ‖proj₀ n c‖ ≤ Real.exp 1 * ‖e c‖ := by
    let N : ℕ := max n (c.support.sup (· + 1))
    have hsupp_sub : c.support ⊆ Finset.range N := fun i hi ↦ by
      refine Finset.mem_range.mpr ?_
      exact lt_of_lt_of_le (Nat.lt_succ_self i)
        ((Finset.le_sup (f := (· + 1)) hi).trans (le_max_right _ _))
    have he_val : ‖e c‖ = ‖∑ i ∈ Finset.range N, c i • b i‖ := by
      rw [← Submodule.norm_coe]
      congr 1
      change (S.subtype (Finsupp.linearCombination ℝ bS c) : X) = _
      have hb_sub (i : ℕ) : S.subtype (bS i) = b i := rfl
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      simp_rw [map_smul, hb_sub]
      exact Finset.sum_subset hsupp_sub fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    have hp_val : ‖proj₀ n c‖ = ‖∑ i ∈ Finset.range n, c i • b i‖ := by
      rw [← Submodule.norm_coe, ← Submodule.norm_coe]
      congr 1
      simp [proj₀, bS]
    rw [hp_val, he_val]
    exact hbound c (le_max_left _ _)
  let extProj (n : ℕ) : S →L[ℝ] V n :=
    have : FiniteDimensional ℝ (V n) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    (proj₀ n).extendOfNorm e
  have hext_eq (n : ℕ) (c : ℕ →₀ ℝ) : extProj n (e c) = proj₀ n c :=
    have : FiniteDimensional ℝ (V n) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    LinearMap.extendOfNorm_eq he_dense ⟨Real.exp 1, hproj₀_bound n⟩ c
  let P (n : ℕ) : S →L[ℝ] S := (V n).subtypeL.comp (extProj n)
  have hP_eval (n : ℕ) (c : ℕ →₀ ℝ) : P n (e c) = ∑ i ∈ Finset.range n, c i • bS i := by
    simp only [P, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hext_eq]
    rfl
  have hP_norm_apply (n : ℕ) (z : S) : ‖P n z‖ ≤ Real.exp 1 * ‖z‖ := by
    have : FiniteDimensional ℝ (V n) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    simpa [P] using LinearMap.norm_extendOfNorm_apply_le he_dense (Real.exp 1) (hproj₀_bound n) z
  have hP_zero : P 0 = 0 := by
    ext1 z
    refine he_dense.induction ?_ (isClosed_eq (P 0).continuous continuous_const) z
    rintro w ⟨c, rfl⟩
    simp [hP_eval]
  have hP_basis (n i : ℕ) : P n (bS i) = if i < n then bS i else 0 := by
    have hbi : bS i = e (Finsupp.single i 1) := by
      symm
      simp [e, Finsupp.linearCombination_single]
    conv_lhs => rw [hbi, hP_eval]
    split_ifs with hin
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_range.mpr hin) hi
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : i ≠ j := fun heq ↦ hin (heq ▸ Finset.mem_range.mp hj)
      simp [hji]
  have hP_range (n : ℕ) : (P n).toLinearMap.range = V n := by
    refine le_antisymm ?_ ?_
    · rintro z ⟨w, rfl⟩
      exact (extProj n w).property
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨bS i.val, ?_⟩
      change P n (bS i.val) = bS i.val
      rw [hP_basis, ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h]
  have hP_finrank (n : ℕ) : Module.finrank ℝ (P n).toLinearMap.range = n := by
    rw [hP_range]
    have hli : LinearIndependent ℝ (fun i : Fin n ↦ bS i.val) :=
      hbS_li.comp Fin.val Fin.val_injective
    simpa [V] using finrank_span_eq_card hli
  have hP_comp (n m : ℕ) (z : S) : P n (P m z) = P (min n m) z := by
    refine he_dense.induction ?_
      (isClosed_eq ((P n).comp (P m)).continuous (P (min n m)).continuous) z
    rintro w ⟨c, rfl⟩
    let c' : ℕ →₀ ℝ := ∑ j ∈ Finset.range m, Finsupp.single j (c j)
    have hc'_apply (i : ℕ) : c' i = if i < m then c i else 0 := by
      simp only [c', sum_apply, Finsupp.single_apply]
      split_ifs with him
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact absurd (Finset.mem_range.mpr him) hi
      · exact Finset.sum_eq_zero fun j hj ↦ by
          have hji : j ≠ i := fun h ↦ him (h ▸ Finset.mem_range.mp hj)
          simp [hji.symm]
    have hec' : e c' = P m (e c) := by
      rw [hP_eval]
      simp [c', e, map_sum, Finsupp.linearCombination_single]
    rw [← hec', hP_eval, hP_eval]
    have hmin_eq : Finset.range (min n m) =
        (Finset.range n).filter (fun i ↦ i < m) := by
      ext i; simp [lt_min_iff]
    rw [hmin_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases him : i < m <;> simp [hc'_apply, him]
  have hP_tendsto (z : S) : Tendsto (fun n ↦ P n z) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    let r : ℝ := δ / (Real.exp 1 + 2)
    have hr_pos : 0 < r := by positivity
    obtain ⟨w, hw_range, hw_dist⟩ := Metric.mem_closure_iff.mp (he_dense z) r hr_pos
    obtain ⟨c, rfl⟩ := hw_range
    refine ⟨c.support.sup (· + 1), fun n hn ↦ ?_⟩
    have hc_supp : c.support ⊆ Finset.range n := fun i hi ↦
      Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i)
        ((Finset.le_sup (f := (· + 1)) hi).trans hn))
    have hPnc : P n (e c) = e c := by
      rw [hP_eval]
      change ∑ i ∈ Finset.range n, c i • bS i = Finsupp.linearCombination ℝ bS c
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      symm
      exact Finset.sum_subset hc_supp fun i _ hi ↦ by
        rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    have hdist_le : dist (P n z) z ≤ (Real.exp 1 + 1) * dist z (e c) := by
      calc dist (P n z) z
          = ‖P n z - z‖ := dist_eq_norm _ _
        _ = ‖P n (z - e c) + (e c - z)‖ := by
            congr 1; rw [map_sub, hPnc]; abel
        _ ≤ ‖P n (z - e c)‖ + ‖e c - z‖ := norm_add_le _ _
        _ ≤ Real.exp 1 * ‖z - e c‖ + ‖e c - z‖ :=
            add_le_add (hP_norm_apply n _) le_rfl
        _ = (Real.exp 1 + 1) * dist z (e c) := by
            rw [dist_eq_norm, norm_sub_rev (e c) z]; ring
    have hr_lt : (Real.exp 1 + 1) * dist z (e c) < δ := by
      calc (Real.exp 1 + 1) * dist z (e c)
          < (Real.exp 1 + 1) * r :=
            mul_lt_mul_of_pos_left hw_dist (by positivity)
        _ < (Real.exp 1 + 2) * r := by
            exact mul_lt_mul_of_pos_right (by linarith) hr_pos
        _ = δ := mul_div_cancel₀ δ (by positivity)
    exact hdist_le.trans_lt hr_lt
  have h_succSub_mem (n : ℕ) : bS n ∈ (SchauderBasis.succSub P n).toLinearMap.range := by
    refine ⟨bS n, ?_⟩
    change P (n + 1) (bS n) - P n (bS n) = bS n
    rw [hP_basis, hP_basis, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self n) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl n)), sub_zero]
  have hbS_ne (n : ℕ) : bS n ≠ 0 := by
    intro h0
    have hnorm : ‖bS n‖ = 1 := hb_norm n
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let D : SchauderBasis.RankOneDecomposition ℝ S :=
    { P := P
      e := bS
      proj_zero := hP_zero
      finrank_range := hP_finrank
      proj_comp := hP_comp
      proj_tendsto := hP_tendsto
      e_mem_range := h_succSub_mem
      e_ne_zero := hbS_ne }
  refine ⟨b, hb_norm, isBasicSequence_iff.mpr ⟨D.basis, fun i ↦ ?_⟩⟩
  simp [D, bS]

end SelectionTheorem

/-! ### 3. Linear Independence and Coefficient Uniqueness -/

section Uniqueness

/-- Every basic sequence in a real normed space is linearly independent over `ℝ`. -/
theorem IsBasicSequence.linearIndependent {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : ℕ → Y} (hb : IsBasicSequence b) :
    LinearIndependent ℝ b := by
  obtain ⟨sb, hsb⟩ := isBasicSequence_iff.mp hb
  let S := (Submodule.span ℝ (Set.range b)).topologicalClosure
  have hcomp : S.subtype ∘ sb = b := funext hsb
  rw [← hcomp]
  exact sb.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

/-- If a series `∑ i, a i • b i` along a basic sequence `b` converges to `x` along any nontrivial
summation filter `L'` below `atTop`, then `x` belongs to the closed linear span of `b` and there
exists a Schauder basis of the closed span extending `b` whose coordinate functionals recover
`a`. -/
theorem IsBasicSequence.exists_coord_eq_of_hasSum {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {b : ℕ → Y} (hb : IsBasicSequence b)
    {L' : SummationFilter ℕ} [L'.NeBot] [L'.LeAtTop] {a : ℕ → ℝ} {x : Y}
    (hx : HasSum (fun i ↦ a i • b i) x L') :
    ∃ (sb : SchauderBasis ℝ (Submodule.span ℝ (Set.range b)).topologicalClosure)
      (hxmem : x ∈ (Submodule.span ℝ (Set.range b)).topologicalClosure),
      (∀ i, (sb i : Y) = b i) ∧ ∀ i, sb.coord i ⟨x, hxmem⟩ = a i := by
  obtain ⟨sb, hsb⟩ := isBasicSequence_iff.mp hb
  let S := (Submodule.span ℝ (Set.range b)).topologicalClosure
  have hxmem : x ∈ S := by
    refine (Submodule.span ℝ (Set.range b)).isClosed_topologicalClosure.mem_of_tendsto hx
      (Eventually.of_forall fun s ↦ ?_)
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))
  have hxS : HasSum (fun i ↦ a i • sb i) ⟨x, hxmem⟩ L' := by
    rw [HasSum, Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
    refine hx.congr fun s ↦ ?_
    simp [hsb]
  exact ⟨sb, hxmem, hsb, fun i ↦ sb.coord_eq_of_hasSum hxS i (by simp)⟩

/-- If a series `∑ i, a i • b i` along a basic sequence `b` sums to `0` along any nontrivial
summation filter `L'` below `atTop`, then every coefficient `a i` vanishes. -/
theorem IsBasicSequence.eq_zero_of_hasSum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : ℕ → Y} (hb : IsBasicSequence b) {L' : SummationFilter ℕ} [L'.NeBot] [L'.LeAtTop]
    {a : ℕ → ℝ} (hx : HasSum (fun i ↦ a i • b i) 0 L') :
    ∀ i, a i = 0 := by
  obtain ⟨sb, hx0, -, hcoord⟩ := hb.exists_coord_eq_of_hasSum hx
  intro i
  have hzero : (⟨0, hx0⟩ : (Submodule.span ℝ (Set.range b)).topologicalClosure) = 0 := rfl
  simpa [hzero] using (hcoord i).symm

end Uniqueness

/-! ### 4. Examples and Finite-Dimensional Obstruction -/

section Examples

/-- The real Hilbert sequence space `ℓ²(ℕ; ℝ)` admits a normalized basic sequence. -/
theorem exists_normalized_isBasicSequence_lp_two_nat :
    ∃ b : ℕ → lp (fun _ : ℕ ↦ ℝ) 2, (∀ n, ‖b n‖ = 1) ∧ IsBasicSequence b :=
  exists_normalized_isBasicSequence lp.not_finite

/-- A finite-dimensional real normed space admits no basic sequence. -/
theorem not_exists_isBasicSequence_of_finiteDimensional {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    ¬ ∃ b : ℕ → X, IsBasicSequence b := by
  rintro ⟨b, hb⟩
  exact Module.Finite.not_linearIndependent_of_infinite b hb.linearIndependent

end Examples

end PaperLib.NormedSpace
