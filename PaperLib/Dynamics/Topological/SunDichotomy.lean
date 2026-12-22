module

public import PaperLib.Dynamics.Topological.GluingOrbit
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

import PaperLib.Dynamics.TopologicalEntropy.IterateProduct
import PaperLib.Dynamics.TopologicalEntropy.Metric
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Sun's Zero-Entropy Classification and the Gluing-Orbit Auslander–Yorke Dichotomy

This module formalizes Sun's zero-entropy classification theorem (2020) and the positive-entropy
sensitivity and Auslander–Yorke dichotomy for continuous maps with the gluing-orbit property on
compact metric spaces:
1. **Sun's non-rigidity separation lemma** (`exists_pos_dist_iterate_gt_of_not_isUniformlyRigid`):
   if a continuous map $f : X \to X$ on a pseudometric space fails uniform rigidity, some $\gamma >
   0$ separates every transitive point $p$ from every forward shift $f^m(p)$ ($m \ge 1$) along some
   iterate $\tau \in \mathbb{N}$.
2. **Transitive non-rigid sensitivity and minimal Auslander–Yorke dichotomy**
   (`IsTopologicallyTransitive.isSensitive_of_not_isUniformlyRigid`,
   `IsMinimalMap.equicontinuous_or_isSensitive`,
   `IsTopologicallyTransitive.isMinimalMap_of_equicontinuous`).
3. **Sun's zero-entropy equivalence** (`HasGluingOrbit.zero_entropy_tfae` and its six pairwise `↔`
   corollaries): on a nonempty compact metric space, zero Bowen–Dinaburg topological entropy
   (`Dynamics.coverEntropy f Set.univ = 0`), minimality, equicontinuity, and uniform rigidity are
   all equivalent under `Dynamics.HasGluingOrbit`.
4. **Positive-entropy sensitivity and gluing-orbit Auslander–Yorke dichotomy**
   (`HasGluingOrbit.isSensitive_of_pos_coverEntropy`,
   `HasGluingOrbit.minimal_and_equicontinuous_or_isSensitive`,
   `HasGluingOrbit.dichotomy_of_nonempty`, `HasGluingOrbit.isSensitive_iff_pos_coverEntropy`,
   `HasGluingOrbit.isSensitive_iff_not_minimal_and_equicontinuous`,
   `not_isMinimalMap_and_equicontinuous_and_isSensitive`).
5. **Concrete `[Nontrivial]` witnesses**: $x \mapsto x + 1$ on $\mathrm{ZMod}\,3$ (zero-entropy
   minimal equicontinuous branch) and `Dynamics.twoSidedShift Bool` on `ℤ → Bool` (positive-entropy
   sensitive branch).

## Main declarations

- `Dynamics.exists_pos_dist_iterate_gt_of_not_isUniformlyRigid`,
  `Dynamics.IsTopologicallyTransitive.isSensitive_of_not_isUniformlyRigid`,
  `Dynamics.IsMinimalMap.equicontinuous_or_isSensitive`,
  `Dynamics.IsTopologicallyTransitive.isMinimalMap_of_equicontinuous`.
- `Dynamics.HasGluingOrbit.zero_entropy_tfae`,
  `Dynamics.HasGluingOrbit.coverEntropy_eq_zero_iff_isMinimalMap`,
  `Dynamics.HasGluingOrbit.coverEntropy_eq_zero_iff_equicontinuous`,
  `Dynamics.HasGluingOrbit.coverEntropy_eq_zero_iff_isUniformlyRigid`,
  `Dynamics.HasGluingOrbit.isMinimalMap_iff_equicontinuous`,
  `Dynamics.HasGluingOrbit.isMinimalMap_iff_isUniformlyRigid`,
  `Dynamics.HasGluingOrbit.equicontinuous_iff_isUniformlyRigid`.
- `Dynamics.HasGluingOrbit.isSensitive_of_pos_coverEntropy`,
  `Dynamics.HasGluingOrbit.minimal_and_equicontinuous_or_isSensitive`,
  `Dynamics.HasGluingOrbit.dichotomy_of_nonempty`,
  `Dynamics.HasGluingOrbit.isSensitive_iff_pos_coverEntropy`,
  `Dynamics.HasGluingOrbit.isSensitive_iff_not_minimal_and_equicontinuous`,
  `Dynamics.not_isMinimalMap_and_equicontinuous_and_isSensitive`.
- `Dynamics.zero_entropy_dichotomy_add_one_zmod_three`,
  `Dynamics.hasGluingOrbit_twoSidedShift_bool`,
  `Dynamics.pos_coverEntropy_and_isSensitive_twoSidedShift_bool`,
  `Dynamics.exists_nontrivial_hasGluingOrbit_zero_coverEntropy`,
  `Dynamics.exists_nontrivial_hasGluingOrbit_pos_coverEntropy`.

## References

* Mayara Antunes, Bernardo Carvalho, Welington Cordeiro, José Cueto, *Gluing-orbit property,
  local stable/unstable sets, and induced dynamics on hyperspace*, arXiv:2405.17574 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open ENNReal EReal ExpGrowth Filter Function Set UniformSpace
open scoped Finset SetRel Topology Uniformity

/-! ### 1. Sun's non-rigidity separation lemma -/

section NonRigidSeparation

/-- **Sun's Non-Rigidity Separation Lemma**: if a continuous map `f : X → X` on a pseudometric space
`X` is not uniformly rigid, then there exists `γ > 0` such that for every transitive point `p : X`
of `f` and every `m ≥ 1`, some forward iterate `τ : ℕ` satisfies
`γ < dist (f^[τ] p) (f^[τ] (f^[m] p))`. -/
theorem exists_pos_dist_iterate_gt_of_not_isUniformlyRigid {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (hf : Continuous f) (hnr : ¬ IsUniformlyRigid f) :
    ∃ γ > 0, ∀ p : X, IsTransitivePoint f p → ∀ m : ℕ, 1 ≤ m →
      ∃ τ : ℕ, γ < dist (f^[τ] p) (f^[τ] (f^[m] p)) := by
  rw [isUniformlyRigid_iff_forall_pos_exists_pos_iterate] at hnr; push Not at hnr
  obtain ⟨γ₀, hγ₀_pos, hnr⟩ := hnr
  refine ⟨γ₀ / 2, half_pos hγ₀_pos, fun p hp m hm ↦ ?_⟩
  by_contra! hle
  let S : Set X := {x : X | dist (f^[m] x) x ≤ γ₀ / 2}
  have hS_cl : IsClosed S := isClosed_le ((hf.iterate m).dist continuous_id) continuous_const
  have horb_sub : Set.range (fun τ : ℕ ↦ f^[τ] p) ⊆ S := by
    rintro _ ⟨τ, rfl⟩
    change dist (f^[m] (f^[τ] p)) (f^[τ] p) ≤ γ₀ / 2
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, dist_comm]
    exact hle τ
  have huniv_sub : (Set.univ : Set X) ⊆ S := by
    rw [← (isTransitivePoint_iff.mp hp).closure_eq]; exact closure_minimal horb_sub hS_cl
  obtain ⟨xₘ, hxₘ⟩ := hnr m hm
  have hxS : dist (f^[m] xₘ) xₘ ≤ γ₀ / 2 := huniv_sub (mem_univ xₘ)
  linarith [half_lt_self hγ₀_pos]

end NonRigidSeparation

/-! ### 2. Sensitivity of transitive non-rigid maps and minimal Auslander–Yorke dichotomy -/

section TransitiveSensitivityAndMinimalDichotomy

private lemma dense_setOf_isTransitivePoint {Y : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [BaireSpace Y] {g : Y → Y} (hg_cont : Continuous g)
    (hg_tr : IsTopologicallyTransitive g) :
    Dense {x : Y | IsTransitivePoint g x} := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis Y
  let B' : Set (Set Y) := {U ∈ B | U.Nonempty}
  have hB'_count : B'.Countable := hB_count.mono fun _ h ↦ h.1
  have heq : {x : Y | IsTransitivePoint g x} = ⋂ U ∈ B', ⋃ n : ℕ, g^[n] ⁻¹' U := by
    ext x
    simp only [Set.mem_ofPred_eq, isTransitivePoint_iff, mem_iInter, mem_iUnion, mem_preimage, B']
    refine ⟨fun hdense U ⟨hUB, hUne⟩ ↦ ?_, fun h ↦ dense_iff_inter_open.mpr fun W hW ⟨w, hw⟩ ↦ ?_⟩
    · obtain ⟨_, hnU, ⟨n, rfl⟩⟩ := hdense.inter_open_nonempty U (hB_basis.isOpen hUB) hUne
      exact ⟨n, hnU⟩
    · obtain ⟨U, hUB, hwU, hUW⟩ := hB_basis.isOpen_iff.mp hW w hw
      obtain ⟨n, hnU⟩ := h U ⟨hUB, w, hwU⟩
      exact ⟨g^[n] x, hUW hnU, n, rfl⟩
  have hopen : ∀ U ∈ B', IsOpen (⋃ n : ℕ, g^[n] ⁻¹' U) := fun U hU ↦
    isOpen_iUnion fun n ↦ (hB_basis.isOpen hU.1).preimage (hg_cont.iterate n)
  have hdense : ∀ U ∈ B', Dense (⋃ n : ℕ, g^[n] ⁻¹' U) := fun U hU ↦
    dense_iff_inter_open.mpr fun V hV hVne ↦ by
      obtain ⟨n, _, ⟨x, hxV, rfl⟩, hgxU⟩ :=
        isTopologicallyTransitive_iff.mp hg_tr V U hV hVne (hB_basis.isOpen hU.1) hU.2
      exact ⟨x, hxV, mem_iUnion.mpr ⟨n, hgxU⟩⟩
  rw [heq]; exact dense_biInter_of_isOpen hopen hB'_count hdense

/-- On a compact metric space, every continuous topologically transitive map that is not uniformly
rigid is sensitive. -/
theorem IsTopologicallyTransitive.isSensitive_of_not_isUniformlyRigid {X : Type*}
    [MetricSpace X] [CompactSpace X] {f : X → X} (hf : Continuous f)
    (htr : IsTopologicallyTransitive f) (hnr : ¬ IsUniformlyRigid f) :
    IsSensitive f := by
  have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.mp fun hsub ↦
    hnr (isUniformlyRigid_of_iterate_eq_id le_rfl fun x ↦ Subsingleton.elim _ _)
  obtain ⟨γ, hγ_pos, hsep⟩ := exists_pos_dist_iterate_gt_of_not_isUniformlyRigid hf hnr
  have hdense_tr := dense_setOf_isTransitivePoint hf htr
  rw [isSensitive_iff]
  refine ⟨γ / 4, isSensitiveWith_iff.mpr ⟨by positivity, fun x δ hδ ↦ ?_⟩⟩
  obtain ⟨p, hp_ball, hp_tr⟩ :=
    hdense_tr.inter_open_nonempty (Metric.ball x δ) Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ⟩
  have hex_ret : ∃ m : ℕ, 1 ≤ m ∧ f^[m] p ∈ Metric.ball x δ := by
    by_cases hdiff : (Metric.ball x δ \ {p}).Nonempty
    · obtain ⟨_, ⟨hm_ball, hm_nep⟩, ⟨m, rfl⟩⟩ :=
        (isTransitivePoint_iff.mp hp_tr).inter_open_nonempty (Metric.ball x δ \ {p})
          (Metric.isOpen_ball.sdiff isClosed_singleton) hdiff
      exact ⟨m, by by_contra hm0; exact hm_nep (by simp [show m = 0 by omega]), hm_ball⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hdiff
      have hp_open : IsOpen ({p} : Set X) :=
        Subset.antisymm hdiff (Set.singleton_subset_iff.mpr hp_ball) ▸ Metric.isOpen_ball
      obtain ⟨z, hzp⟩ := exists_ne p
      obtain ⟨k, _, ⟨u, hu_compl, rfl⟩, hfu_p⟩ :=
        isTopologicallyTransitive_iff.mp htr ({p}ᶜ) {p} isClosed_singleton.isOpen_compl
          ⟨z, hzp⟩ hp_open ⟨p, rfl⟩
      rw [mem_singleton_iff] at hfu_p
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        rw [show k = 0 by omega, Function.iterate_zero, id_eq] at hfu_p
        exact hu_compl hfu_p
      obtain ⟨_, hr_pre, ⟨r, rfl⟩⟩ :=
        (isTransitivePoint_iff.mp hp_tr).inter_open_nonempty (f^[k] ⁻¹' {p})
          (hp_open.preimage (hf.iterate k)) ⟨u, hfu_p⟩
      rw [mem_preimage, mem_singleton_iff, ← Function.iterate_add_apply] at hr_pre
      exact ⟨k + r, by omega, hr_pre.symm ▸ hp_ball⟩
  obtain ⟨m, hm1, hm_ball⟩ := hex_ret
  obtain ⟨τ, hτ⟩ := hsep p hp_tr m hm1
  by_cases hxp : γ / 4 < dist (f^[τ] x) (f^[τ] p)
  · exact ⟨p, Metric.mem_ball.mp hp_ball, τ, hxp⟩
  · exact ⟨f^[m] p, Metric.mem_ball.mp hm_ball, τ,
      by linarith [dist_triangle_left (f^[τ] p) (f^[τ] (f^[m] p)) (f^[τ] x)]⟩

/-- **Auslander–Yorke Dichotomy for Minimal Maps**: on any pseudometric space `X`, every continuous
minimal map `f : X → X` either has an equicontinuous iterate family `n ↦ f^[n]` or is sensitive. -/
theorem IsMinimalMap.equicontinuous_or_isSensitive {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : Continuous f) (hmin : IsMinimalMap f) :
    Equicontinuous (fun n : ℕ ↦ f^[n]) ∨ IsSensitive f := by
  by_cases hsens : IsSensitive f
  · exact Or.inr hsens
  left; intro x; rw [Metric.equicontinuousAt_iff]; intro ε hε
  have hnot_w : ¬ IsSensitiveWith f (ε / 3) := fun hw ↦ hsens (isSensitive_iff.mpr ⟨ε / 3, hw⟩)
  rw [isSensitiveWith_iff_not_ball_subset] at hnot_w; push Not at hnot_w
  obtain ⟨x₀, δ₀, hδ₀, hball_stab⟩ := hnot_w (by positivity)
  obtain ⟨_, hkx₀, ⟨k, rfl⟩⟩ :=
    (isTransitivePoint_iff.mp (isMinimalMap_iff.mp hmin x)).inter_open_nonempty
      (Metric.ball x₀ δ₀) Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self hδ₀⟩
  dsimp only at hkx₀
  let W : Set X := (f^[k] ⁻¹' Metric.ball x₀ δ₀) ∩
    ⋂ j ∈ Finset.range k, f^[j] ⁻¹' Metric.ball (f^[j] x) ε
  have hW_open : IsOpen W :=
    (Metric.isOpen_ball.preimage (hf.iterate k)).inter
      (isOpen_biInter_finset fun j _ ↦ Metric.isOpen_ball.preimage (hf.iterate j))
  obtain ⟨δ, hδ_pos, hδW⟩ :=
    Metric.isOpen_iff.mp hW_open x ⟨hkx₀, mem_iInter₂.mpr fun j _ ↦ Metric.mem_ball_self hε⟩
  refine ⟨δ, hδ_pos, fun y hyδ n ↦ ?_⟩
  obtain ⟨hyk, hy_lt⟩ := hδW (Metric.mem_ball.mpr hyδ)
  by_cases hnk : n < k
  · have hmem := mem_iInter₂.mp hy_lt n (Finset.mem_range.mpr hnk)
    rwa [mem_preimage, Metric.mem_ball, dist_comm] at hmem
  · rw [show n = (n - k) + k by omega, Function.iterate_add_apply, Function.iterate_add_apply]
    have hx_st := mem_forwardLocalStableSet_iff.mp (hball_stab hkx₀) (n - k)
    have hy_st := mem_forwardLocalStableSet_iff.mp (hball_stab hyk) (n - k)
    linarith [dist_triangle_right (f^[n - k] (f^[k] x)) (f^[n - k] (f^[k] y)) (f^[n - k] x₀)]

/-- On any pseudometric space `X`, every topologically transitive map `f : X → X` whose iterate
family `n ↦ f^[n]` is equicontinuous is minimal (`Dynamics.IsMinimalMap f`). -/
theorem IsTopologicallyTransitive.isMinimalMap_of_equicontinuous {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (htr : IsTopologicallyTransitive f) (heq : Equicontinuous (fun n : ℕ ↦ f^[n])) :
    IsMinimalMap f := by
  rw [isMinimalMap_iff]; intro x; rw [isTransitivePoint_iff, dense_iff_inter_open]
  intro V hV ⟨y, hyV⟩
  obtain ⟨ε, hε_pos, hballV⟩ := Metric.isOpen_iff.mp hV y hyV
  obtain ⟨δ, hδ_pos, hδ_eq⟩ := Metric.equicontinuousAt_iff.mp (heq x) (ε / 2) (half_pos hε_pos)
  obtain ⟨n, _, ⟨u, hu_ball, rfl⟩, hfu_ball⟩ :=
    isTopologicallyTransitive_iff.mp htr (Metric.ball x δ) (Metric.ball y (ε / 2))
      Metric.isOpen_ball ⟨x, Metric.mem_ball_self hδ_pos⟩
      Metric.isOpen_ball ⟨y, Metric.mem_ball_self (half_pos hε_pos)⟩
  have h1 : dist (f^[n] x) (f^[n] u) < ε / 2 := hδ_eq u (Metric.mem_ball.mp hu_ball) n
  have h2 : dist (f^[n] u) y < ε / 2 := Metric.mem_ball.mp hfu_ball
  exact ⟨f^[n] x, hballV (Metric.mem_ball.mpr (by linarith [dist_triangle (f^[n] x) (f^[n] u) y])),
    n, rfl⟩

end TransitiveSensitivityAndMinimalDichotomy

/-! ### 3. Sun's zero-entropy classification under the gluing-orbit property -/

section SunZeroEntropyTFAE

private lemma exists_gluingStartTime_interval (m t : ℕ → ℕ) (ht : ∀ j, 1 ≤ t j) :
    ∀ n : ℕ, ∃ j : ℕ, gluingStartTime m t j ≤ n ∧ n < gluingStartTime m t (j + 1)
  | 0 => ⟨0, by rw [gluingStartTime_zero],
      by rw [gluingStartTime_succ, gluingStartTime_zero]; have := ht 0; omega⟩
  | n + 1 => by
      obtain ⟨j, hj_le, hj_lt⟩ := exists_gluingStartTime_interval m t ht n
      by_cases hlt : n + 1 < gluingStartTime m t (j + 1)
      · exact ⟨j, by omega, hlt⟩
      · exact ⟨j + 1, by omega, by rw [gluingStartTime_succ]; have := ht (j + 1); omega⟩

private lemma ereal_le_zero_of_forall_pos_real_le {α : EReal}
    (h : ∀ δ : ℝ, 0 < δ → α ≤ (δ : EReal)) : α ≤ 0 := by
  by_contra! hpos
  induction α with
  | bot => exact not_lt_bot hpos
  | top => exact not_top_lt (lt_of_le_of_lt (h 1 zero_lt_one) (EReal.coe_lt_top 1))
  | coe r =>
      have hr : 0 < r := EReal.coe_pos.mp hpos
      linarith [EReal.coe_le_coe_iff.mp (h (r / 2) (half_pos hr))]

private lemma log_linear_div_le_pos {M D : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧
      ENNReal.log (((k + M) * D : ℕ) : ℝ≥0∞) / (k : EReal) ≤ (δ : EReal) := by
  let A : ℕ := (M + 1) * D
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (2 * (A : ℝ) / δ ^ 2)
  let k : ℕ := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right k₀ 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have h1 : (A : ℝ) ≤ (k : ℝ) * (δ ^ 2 / 2) := by
    rw [show (A : ℝ) = (2 * (A : ℝ) / δ ^ 2) * (δ ^ 2 / 2) by field_simp]
    exact mul_le_mul_of_nonneg_right
      (hk₀.trans (Nat.cast_le.mpr (le_max_left k₀ 1))) (by positivity)
  have hnat_le : (k + M) * D ≤ A * k := calc
    (k + M) * D = D * k + M * D := by ring
    _ ≤ D * k + (M * D) * k := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hk1) _
    _ = A * k := by dsimp only [A]; ring
  have hquad : (((k + M) * D : ℕ) : ℝ) ≤ Real.exp (δ * (k : ℝ)) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ δ * (k : ℝ))
    have hstep1 : (((k + M) * D : ℕ) : ℝ) ≤ (A : ℝ) * (k : ℝ) := by exact_mod_cast hnat_le
    have hstep2 : (A : ℝ) * (k : ℝ) ≤ (δ * (k : ℝ)) ^ 2 / 2 := calc
      (A : ℝ) * (k : ℝ) ≤ ((k : ℝ) * (δ ^ 2 / 2)) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hk_pos.le
      _ = (δ * (k : ℝ)) ^ 2 / 2 := by ring
    linarith [show 0 ≤ δ * (k : ℝ) by positivity]
  refine ⟨k, hk1, ?_⟩
  rw [EReal.div_le_iff_le_mul (by exact_mod_cast hk_pos) (EReal.natCast_ne_top k)]
  have hexp_eq :
      EReal.exp ((k : EReal) * (δ : EReal)) = ENNReal.ofReal (Real.exp (δ * (k : ℝ))) := by
    rw [← EReal.coe_natCast, ← EReal.coe_mul, mul_comm (k : ℝ) δ, EReal.exp_coe]
  have hofReal : (((k + M) * D : ℕ) : ℝ≥0∞) ≤ EReal.exp ((k : EReal) * (δ : EReal)) := by
    rw [hexp_eq, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hquad
  exact (ENNReal.log_monotone hofReal).trans_eq (EReal.log_exp _)

private lemma exists_dynCover_of_isMinimalMap {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (hf : Continuous f) (hmin : IsMinimalMap f) {ε : ℝ} (hε : 0 < ε)
    (x₀ : X) (Q : Finset X) (qNear : X → Q) (hqNear : ∀ w : X, dist w (qNear w).val < ε / 2)
    {M k : ℕ} (hk : 1 ≤ k) (t : ℕ → ℕ) (ht : ∀ j, 1 ≤ t j ∧ t j ≤ M) (z : X)
    (hz : TracesOrbitSeq f (ε / 2) (fun _ ↦ (x₀, k)) t z) :
    ∃ Sk : Finset X,
      IsDynCoverOf f Set.univ {p : X × X | dist p.1 p.2 < 2 * ε} k Sk ∧
        Sk.card ≤ (k + M) * (M * Q.card ^ M) := by
  classical
  let s : ℕ → ℕ := gluingStartTime (fun _ ↦ k) t
  have hex_n : ∀ y : X, ∃ n : ℕ, ∀ i < k, dist (f^[n + i] z) (f^[i] y) < ε / 2 := fun y ↦ by
    let Wy : Set X := ⋂ i ∈ Finset.range k, f^[i] ⁻¹' Metric.ball (f^[i] y) (ε / 2)
    have hWy_open : IsOpen Wy :=
      isOpen_biInter_finset fun i _ ↦ Metric.isOpen_ball.preimage (hf.iterate i)
    obtain ⟨_, hnWy, ⟨n, rfl⟩⟩ :=
      (isTransitivePoint_iff.mp (isMinimalMap_iff.mp hmin z)).inter_open_nonempty
        Wy hWy_open ⟨y, mem_iInter₂.mpr fun i _ ↦ Metric.mem_ball_self (half_pos hε)⟩
    refine ⟨n, fun i hi ↦ ?_⟩
    have hmem := mem_iInter₂.mp hnWy i (Finset.mem_range.mpr hi)
    rwa [mem_preimage, Metric.mem_ball, ← Function.iterate_add_apply, add_comm i n] at hmem
  choose ny hny using hex_n
  choose jy hjy_le hjy_lt using fun y : X ↦
    exists_gluingStartTime_interval (fun _ ↦ k) t (fun j ↦ (ht j).1) (ny y)
  have hjy_s : ∀ y : X, s (jy y) ≤ ny y ∧ ny y < s (jy y + 1) := fun y ↦ ⟨hjy_le y, hjy_lt y⟩
  let Code := Fin (k + M) × Fin M × (Fin M → Q)
  let code : X → Code := fun y ↦
    (⟨ny y - s (jy y), by
        have hlt := (hjy_s y).2
        have hsucc : s (jy y + 1) = s (jy y) + (k + t (jy y)) :=
          gluingStartTime_succ (fun _ ↦ k) t (jy y)
        have htM := (ht (jy y)).2; omega⟩,
     ⟨t (jy y) - 1, by have := (ht (jy y)).1; have := (ht (jy y)).2; omega⟩,
     fun b ↦ qNear (f^[s (jy y) + k + (b.val + 1)] z))
  let used : Finset Code := Finset.univ.filter fun c ↦ ∃ y : X, code y = c
  choose rep hrep using fun c : used ↦ (Finset.mem_filter.mp c.property).2
  refine ⟨Finset.univ.image rep, SetRel.IsCover.of_subset_iUnion_ball fun y _ ↦ ?_, ?_⟩
  · rw [mem_iUnion₂]
    let cy : used := ⟨code y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl⟩⟩
    refine ⟨rep cy, Finset.mem_coe.mpr (Finset.mem_image_of_mem rep (Finset.mem_univ cy)), ?_⟩
    rw [mem_ball_dynEntourage]; intro i hi; rw [SetRel.mem_ball]
    change dist (f^[i] y) (f^[i] (rep cy)) < 2 * ε
    have hceq : code (rep cy) = code y := hrep cy
    let y₁ := rep cy
    have hr_eq : ny y₁ - s (jy y₁) = ny y - s (jy y) := congrArg (fun c : Code ↦ c.1.val) hceq
    have ht_eq : t (jy y₁) = t (jy y) := by
      have h1 : t (jy y₁) - 1 = t (jy y) - 1 := congrArg (fun c : Code ↦ c.2.1.val) hceq
      have := (ht (jy y₁)).1; have := (ht (jy y)).1; omega
    let r := ny y - s (jy y)
    let τ := t (jy y)
    have hny₁ : ny y₁ = s (jy y₁) + r := by have := (hjy_s y₁).1; omega
    have hny₂ : ny y = s (jy y) + r := by have := (hjy_s y).1; omega
    have hr_lt : r < k + τ := by
      have hlt := (hjy_s y).2
      have hsucc : s (jy y + 1) = s (jy y) + (k + τ) := gluingStartTime_succ (fun _ ↦ k) t (jy y)
      dsimp only [r]; omega
    have hz_close : dist (f^[ny y₁ + i] z) (f^[ny y + i] z) ≤ ε := by
      by_cases hrik : r + i ≤ k
      · have hz1 := tracesOrbitSeq_iff.mp hz (jy y₁) (r + i) hrik
        have hz2 := tracesOrbitSeq_iff.mp hz (jy y) (r + i) hrik
        rw [show s (jy y₁) + (r + i) = ny y₁ + i by omega] at hz1
        rw [show s (jy y) + (r + i) = ny y + i by omega] at hz2
        linarith [dist_triangle_right (f^[ny y₁ + i] z) (f^[ny y + i] z) (f^[r + i] x₀)]
      · by_cases hrit : r + i < k + τ
        · let b : Fin M := ⟨r + i - k - 1, by have := (ht (jy y)).2; omega⟩
          have hq_eq : (code y₁).2.2 b = (code y).2.2 b :=
            congrFun (congrArg (fun c : Code ↦ c.2.2) hceq) b
          have hidx₁ : s (jy y₁) + k + (b.val + 1) = ny y₁ + i := by dsimp only [b]; omega
          have hidx₂ : s (jy y) + k + (b.val + 1) = ny y + i := by dsimp only [b]; omega
          have hq₁ : dist (f^[ny y₁ + i] z) ((code y).2.2 b).val < ε / 2 := by
            rw [← hidx₁, ← hq_eq]; exact hqNear _
          have hq₂ : dist (f^[ny y + i] z) ((code y).2.2 b).val < ε / 2 := by
            rw [← hidx₂]; exact hqNear _
          linarith [dist_triangle_right (f^[ny y₁ + i] z) (f^[ny y + i] z) ((code y).2.2 b).val]
        · let l' := r + i - (k + τ)
          have hl'_le : l' ≤ k := by dsimp only [l']; omega
          have hz1 := tracesOrbitSeq_iff.mp hz (jy y₁ + 1) l' hl'_le
          have hz2 := tracesOrbitSeq_iff.mp hz (jy y + 1) l' hl'_le
          have hs1 : s (jy y₁ + 1) + l' = ny y₁ + i := by
            have hsucc : s (jy y₁ + 1) = s (jy y₁) + (k + t (jy y₁)) :=
              gluingStartTime_succ (fun _ ↦ k) t (jy y₁)
            dsimp only [l']; omega
          have hs2 : s (jy y + 1) + l' = ny y + i := by
            have hsucc : s (jy y + 1) = s (jy y) + (k + τ) :=
              gluingStartTime_succ (fun _ ↦ k) t (jy y)
            dsimp only [l']; omega
          rw [hs1] at hz1; rw [hs2] at hz2
          linarith [dist_triangle_right (f^[ny y₁ + i] z) (f^[ny y + i] z) (f^[l'] x₀)]
    linarith [hny y₁ i hi, hny y i hi,
      dist_triangle4 (f^[i] y) (f^[ny y + i] z) (f^[ny y₁ + i] z) (f^[i] y₁),
      dist_comm (f^[ny y + i] z) (f^[i] y), dist_comm (f^[ny y₁ + i] z) (f^[ny y + i] z)]
  · calc (Finset.univ.image rep).card
        ≤ Fintype.card used := Finset.card_image_le.trans_eq Finset.card_univ
      _ ≤ Fintype.card Code := Fintype.card_subtype_le _
      _ = (k + M) * (M * Q.card ^ M) := by
          simp only [Code, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_coe]

private lemma coverEntropy_eq_zero_of_isMinimalMap {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f)
    (hmin : IsMinimalMap f) :
    Dynamics.coverEntropy f Set.univ = 0 := by
  classical
  refine le_antisymm ?_ (coverEntropy_nonneg f Set.univ_nonempty)
  rw [coverEntropy_eq_iSup_basis Metric.uniformity_basis_dist f Set.univ]
  refine iSup₂_le fun η hη ↦ ?_
  let ε : ℝ := η / 4
  have hε : 0 < ε := by positivity
  let U : SetRel X X := {p : X × X | dist p.1 p.2 < 2 * ε}
  have _ : U.IsSymm := ⟨fun {a b} (h : dist a b < 2 * ε) ↦ by
    change dist b a < 2 * ε; rwa [dist_comm]⟩
  have hUU_sub : (U ○ U) ⊆ {p : X × X | dist p.1 p.2 < η} := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    change dist a b < 2 * ε at hab; change dist b c < 2 * ε at hbc; change dist a c < η
    linarith [dist_triangle a b c, show ε = η / 4 from rfl]
  refine (coverEntropyEntourage_antitone f Set.univ hUU_sub).trans ?_
  obtain ⟨M, _, htrace⟩ := hgl (ε / 2) (half_pos hε)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨Q, hQ_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun q : X ↦ Metric.ball q (ε / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hε)⟩)
  have hQ_mem : ∀ w : X, ∃ q : Q, dist w q.val < ε / 2 := fun w ↦ by
    have hw := hQ_cov (mem_univ w)
    simp only [mem_iUnion, Metric.mem_ball] at hw
    obtain ⟨q, hqQ, hwq⟩ := hw; exact ⟨⟨q, hqQ⟩, hwq⟩
  choose qNear hqNear using hQ_mem
  refine ereal_le_zero_of_forall_pos_real_le fun δ hδ ↦ ?_
  obtain ⟨k, hk1, hk_le⟩ := log_linear_div_le_pos (M := M) (D := M * Q.card ^ M) hδ
  obtain ⟨t, ht, z, hz⟩ := htrace (fun _ ↦ (x₀, k))
  obtain ⟨Sk, hcov, hcard_le⟩ :=
    exists_dynCover_of_isMinimalMap hf hmin hε x₀ Q qNear hqNear hk1 t ht z hz
  exact ((hcov.coverEntropyEntourage_le_log_card_div (mapsTo_univ f _)
    (Nat.one_le_iff_ne_zero.mp hk1)).trans
    (monotone_div_right_of_nonneg k.cast_nonneg'
      (ENNReal.log_monotone (by exact_mod_cast hcard_le)))).trans hk_le

private lemma exists_first_diff_succ {N : ℕ} {s₁ s₂ : Fin (N + 1) → ℕ} (h0 : s₁ 0 = s₂ 0) :
    ∀ (r : ℕ) (hr : r < N + 1), s₁ ⟨r, hr⟩ ≠ s₂ ⟨r, hr⟩ →
      ∃ (m : ℕ) (hm : m + 1 < N + 1),
        s₁ ⟨m, Nat.lt_of_succ_lt hm⟩ = s₂ ⟨m, Nat.lt_of_succ_lt hm⟩ ∧
        s₁ ⟨m + 1, hm⟩ ≠ s₂ ⟨m + 1, hm⟩
  | 0, _, hne => absurd h0 hne
  | m + 1, hm, hne =>
      if heq : s₁ ⟨m, Nat.lt_of_succ_lt hm⟩ = s₂ ⟨m, Nat.lt_of_succ_lt hm⟩ then ⟨m, hm, heq, hne⟩
      else exists_first_diff_succ h0 m (Nat.lt_of_succ_lt hm) heq

private lemma le_metricSepMaxcard_of_gluing_words {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {p : X} {γ : ℝ} (hγ : 0 < γ) {M L : ℕ} (hfin : ∀ (K : ℕ), 1 ≤ K → ∀ C : Fin K → X × ℕ,
      ∃ t : Fin K → ℕ, (∀ j, 1 ≤ t j ∧ t j ≤ M) ∧ ∃ z : X, TracesFinOrbitSeq f (γ / 5) C t z)
    (τ : Fin (2 * M) → ℕ) (hτ : ∀ r : Fin (2 * M), γ < dist (f^[τ r] p) (f^[τ r] (f^[r.val + 1] p)))
    (hτ_le : ∀ r : Fin (2 * M), τ r ≤ L) (k : ℕ) :
    ((2 ^ k : ℕ) : ℝ≥0∞) ≤
      (metricSepMaxcard f Set.univ ((L + 4 * M) * (k + 1)) (2 * (γ / 5)) : ℝ≥0∞) := by
  classical
  let ε : ℝ := γ / 5
  let B : ℕ := L + 2 * M
  let D : ℕ := L + 4 * M
  let C : (Fin k → Bool) → Fin (k + 1) → X × ℕ := fun w j ↦
    if hj : j.val < k then (p, B + if w ⟨j.val, hj⟩ then M else 0) else (p, B)
  have hC_bounds : ∀ (w : Fin k → Bool) (j : Fin (k + 1)),
      (C w j).1 = p ∧ B ≤ (C w j).2 ∧ (C w j).2 ≤ B + M := fun w j ↦ by
    dsimp only [C]; split_ifs <;> exact ⟨rfl, by omega, by omega⟩
  choose tw htw zw hzw using fun w : Fin k → Bool ↦ hfin (k + 1) (Nat.succ_pos k) (C w)
  let sw : (Fin k → Bool) → Fin (k + 1) → ℕ := fun w ↦
    finGluingStartTime (fun i ↦ (C w i).2) (tw w)
  have hsw_bound : ∀ (w : Fin k → Bool) (j : ℕ) (hj : j < k + 1), sw w ⟨j, hj⟩ ≤ j * D := by
    intro w j; induction j with
    | zero => intro hj; rw [show sw w ⟨0, hj⟩ = 0 from finGluingStartTime_zero hj _ _, Nat.zero_mul]
    | succ j ih =>
        intro hj
        have hsucc : sw w ⟨j + 1, hj⟩ = sw w ⟨j, Nat.lt_of_succ_lt hj⟩ +
            ((C w ⟨j, Nat.lt_of_succ_lt hj⟩).2 + tw w ⟨j, Nat.lt_of_succ_lt hj⟩) :=
          finGluingStartTime_succ (fun i ↦ (C w i).2) (tw w) hj
        have h1 := ih (Nat.lt_of_succ_lt hj)
        have h2 := (hC_bounds w ⟨j, Nat.lt_of_succ_lt hj⟩).2.2
        have h3 := (htw w ⟨j, Nat.lt_of_succ_lt hj⟩).2
        rw [Nat.succ_mul]; dsimp only [D, B] at h1 h2 ⊢; omega
  have hpair_sep : ∀ w₁ w₂ : Fin k → Bool, w₁ ≠ w₂ →
      ∃ T < D * (k + 1), 2 * ε ≤ dist (f^[T] (zw w₁)) (f^[T] (zw w₂)) := by
    intro w₁ w₂ hw_ne
    obtain ⟨j₀, hj₀_ne⟩ := Function.ne_iff.mp hw_ne
    have hex_diff : ∃ (r : ℕ) (hr : r < k + 1), sw w₁ ⟨r, hr⟩ ≠ sw w₂ ⟨r, hr⟩ := by
      by_cases h0 : sw w₁ ⟨j₀.val, by omega⟩ ≠ sw w₂ ⟨j₀.val, by omega⟩
      · exact ⟨j₀.val, by omega, h0⟩
      · push Not at h0
        refine ⟨j₀.val + 1, Nat.succ_lt_succ j₀.isLt, ?_⟩
        have hs1 : sw w₁ ⟨j₀.val + 1, _⟩ = sw w₁ ⟨j₀.val, _⟩ +
            ((C w₁ ⟨j₀.val, _⟩).2 + tw w₁ ⟨j₀.val, _⟩) :=
          finGluingStartTime_succ (fun i ↦ (C w₁ i).2) (tw w₁) (Nat.succ_lt_succ j₀.isLt)
        have hs2 : sw w₂ ⟨j₀.val + 1, _⟩ = sw w₂ ⟨j₀.val, _⟩ +
            ((C w₂ ⟨j₀.val, _⟩).2 + tw w₂ ⟨j₀.val, _⟩) :=
          finGluingStartTime_succ (fun i ↦ (C w₂ i).2) (tw w₂) (Nat.succ_lt_succ j₀.isLt)
        have ht1 := htw w₁ ⟨j₀.val, by omega⟩
        have ht2 := htw w₂ ⟨j₀.val, by omega⟩
        have hC1 : (C w₁ ⟨j₀.val, by omega⟩).2 = B + if w₁ j₀ then M else 0 := by
          dsimp only [C]; rw [dite_eq_left j₀.isLt]
        have hC2 : (C w₂ ⟨j₀.val, by omega⟩).2 = B + if w₂ j₀ then M else 0 := by
          dsimp only [C]; rw [dite_eq_left j₀.isLt]
        rw [hC1] at hs1; rw [hC2] at hs2
        cases hw1 : w₁ j₀ <;> cases hw2 : w₂ j₀
        · exact absurd (hw1.trans hw2.symm) hj₀_ne
        · simp only [hw1, hw2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2; omega
        · simp only [hw1, hw2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2; omega
        · exact absurd (hw1.trans hw2.symm) hj₀_ne
    obtain ⟨r, hr, hr_ne⟩ := hex_diff
    have h0_eq : sw w₁ 0 = sw w₂ 0 :=
      (finGluingStartTime_zero (Nat.succ_pos k) _ _).trans
        (finGluingStartTime_zero (Nat.succ_pos k) _ _).symm
    obtain ⟨m, hm, hm_eq, hm1_ne⟩ := exists_first_diff_succ h0_eq r hr hr_ne
    have hord : ∀ u₁ u₂ : Fin k → Bool,
        sw u₁ ⟨m, Nat.lt_of_succ_lt hm⟩ = sw u₂ ⟨m, Nat.lt_of_succ_lt hm⟩ →
        sw u₁ ⟨m + 1, hm⟩ < sw u₂ ⟨m + 1, hm⟩ →
        ∃ T < D * (k + 1), 2 * ε ≤ dist (f^[T] (zw u₁)) (f^[T] (zw u₂)) := by
      intro u₁ u₂ hmeq hmlt
      have hs1 : sw u₁ ⟨m + 1, hm⟩ = sw u₁ ⟨m, _⟩ + ((C u₁ ⟨m, _⟩).2 + tw u₁ ⟨m, _⟩) :=
        finGluingStartTime_succ (fun i ↦ (C u₁ i).2) (tw u₁) hm
      have hs2 : sw u₂ ⟨m + 1, hm⟩ = sw u₂ ⟨m, _⟩ + ((C u₂ ⟨m, _⟩).2 + tw u₂ ⟨m, _⟩) :=
        finGluingStartTime_succ (fun i ↦ (C u₂ i).2) (tw u₂) hm
      have hC1 := (hC_bounds u₁ ⟨m, Nat.lt_of_succ_lt hm⟩).2
      have hC2 := (hC_bounds u₂ ⟨m, Nat.lt_of_succ_lt hm⟩).2
      have ht1 := htw u₁ ⟨m, Nat.lt_of_succ_lt hm⟩
      have ht2 := htw u₂ ⟨m, Nat.lt_of_succ_lt hm⟩
      let d := sw u₂ ⟨m + 1, hm⟩ - sw u₁ ⟨m + 1, hm⟩
      have hd_bounds : 1 ≤ d ∧ d < 2 * M := by dsimp only [d]; omega
      let rIdx : Fin (2 * M) := ⟨d - 1, by omega⟩
      let T := sw u₂ ⟨m + 1, hm⟩ + τ rIdx
      have hT_lt : T < D * (k + 1) := by
        have hsw_le := hsw_bound u₂ (m + 1) hm
        have hmk : (m + 1) * D ≤ k * D := Nat.mul_le_mul_right D (by omega)
        have hτL := hτ_le rIdx
        dsimp only [T, D] at hsw_le hmk ⊢; nlinarith
      have hτ_le_C2 : τ rIdx ≤ (C u₂ ⟨m + 1, hm⟩).2 := by
        have hB2 := (hC_bounds u₂ ⟨m + 1, hm⟩).2.1; have := hτ_le rIdx; dsimp only [B] at hB2; omega
      have hτd_le_C1 : τ rIdx + d ≤ (C u₁ ⟨m + 1, hm⟩).2 := by
        have hB1 := (hC_bounds u₁ ⟨m + 1, hm⟩).2.1; have := hτ_le rIdx; dsimp only [B] at hB1; omega
      have hz2 := tracesFinOrbitSeq_iff.mp (hzw u₂) ⟨m + 1, hm⟩ (τ rIdx) hτ_le_C2
      have hz1 := tracesFinOrbitSeq_iff.mp (hzw u₁) ⟨m + 1, hm⟩ (τ rIdx + d) hτd_le_C1
      rw [(hC_bounds u₂ ⟨m + 1, hm⟩).1] at hz2
      rw [(hC_bounds u₁ ⟨m + 1, hm⟩).1,
        show finGluingStartTime (fun i ↦ (C u₁ i).2) (tw u₁) ⟨m + 1, hm⟩ + (τ rIdx + d) = T by
          change sw u₁ ⟨m + 1, hm⟩ + (τ rIdx + d) = sw u₂ ⟨m + 1, hm⟩ + τ rIdx
          dsimp only [d]; omega] at hz1
      change dist (f^[T] (zw u₂)) (f^[τ rIdx] p) ≤ ε at hz2
      have hsep_d := hτ rIdx
      rw [show rIdx.val + 1 = d by dsimp only [rIdx]; omega, ← Function.iterate_add_apply] at hsep_d
      refine ⟨T, hT_lt, ?_⟩
      linarith [dist_triangle4 (f^[τ rIdx] p) (f^[T] (zw u₂)) (f^[T] (zw u₁)) (f^[τ rIdx + d] p),
        dist_comm (f^[T] (zw u₂)) (f^[τ rIdx] p), dist_comm (f^[T] (zw u₁)) (f^[T] (zw u₂)),
        show ε = γ / 5 from rfl]
    rcases lt_or_gt_of_ne hm1_ne with hlt | hgt
    · exact hord w₁ w₂ hm_eq hlt
    · obtain ⟨T, hT, hd⟩ := hord w₂ w₁ hm_eq.symm hgt
      exact ⟨T, hT, dist_comm (f^[T] (zw w₂)) (f^[T] (zw w₁)) ▸ hd⟩
  have hinj : Function.Injective zw := fun w₁ w₂ heq ↦ by
    by_contra hne
    obtain ⟨T, _, hd⟩ := hpair_sep w₁ w₂ hne
    rw [heq, dist_self] at hd; linarith [show ε = γ / 5 from rfl]
  let Sk : Finset X := Finset.univ.image zw
  have hSk_sep : IsMetricSeparated f Set.univ (D * (k + 1)) (2 * ε) (Sk : Set X) := by
    rw [isMetricSeparated_iff]
    refine ⟨subset_univ _, fun x₁ hx₁ x₂ hx₂ hne ↦ ?_⟩
    obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₁)
    obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx₂)
    exact hpair_sep w₁ w₂ fun hw ↦ hne (congrArg zw hw)
  have hSk_card : Sk.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  rw [← hSk_card, metricSepMaxcard_def]
  exact ENat.toENNReal_mono
    (le_iSup₂ (f := fun (s : Finset X)
      (_ : IsMetricSeparated f Set.univ (D * (k + 1)) (2 * ε) s) ↦ (s.card : ℕ∞)) Sk hSk_sep)

private lemma pos_coverEntropy_of_not_isUniformlyRigid {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f)
    (hnr : ¬ IsUniformlyRigid f) :
    0 < Dynamics.coverEntropy f Set.univ := by
  classical
  obtain ⟨p, hp⟩ := (dense_setOf_isTransitivePoint hf hgl.isTopologicallyTransitive).nonempty
  obtain ⟨γ, hγ_pos, hsep⟩ := exists_pos_dist_iterate_gt_of_not_isUniformlyRigid hf hnr
  have hε : 0 < γ / 5 := by positivity
  obtain ⟨M, hM_pos, hfin⟩ := hgl.trace_fin hε
  choose τ hτ using fun r : Fin (2 * M) ↦ hsep p hp (r.val + 1) (Nat.succ_pos r.val)
  let L : ℕ := (Finset.univ : Finset (Fin (2 * M))).sup τ
  have hτ_le : ∀ r : Fin (2 * M), τ r ≤ L := fun r ↦ Finset.le_sup (Finset.mem_univ r)
  let D : ℕ := L + 4 * M
  have hD_pos : 1 ≤ D := by dsimp only [D]; omega
  let u : ℕ → ℝ≥0∞ := fun n ↦ (metricSepMaxcard f Set.univ n (2 * (γ / 5)) : ℝ≥0∞)
  have hu_mono : Monotone u := fun a b hab ↦ ENat.toENNReal_mono <| by
    rw [metricSepMaxcard_def, metricSepMaxcard_def]
    exact biSup_mono fun s hs ↦ by
      rw [isMetricSeparated_iff] at hs ⊢
      exact ⟨hs.1, fun x hx y hy hne ↦
        let ⟨j, hj, hdist⟩ := hs.2 hx hy hne; ⟨j, lt_of_lt_of_le hj hab, hdist⟩⟩
  have hcomp_mono : Monotone (fun m ↦ u (D * m)) :=
    fun a b hab ↦ hu_mono (Nat.mul_le_mul_left D hab)
  have hgrowth : ENNReal.log 2 ≤ (D : EReal) * expGrowthSup u := calc
    ENNReal.log 2 = expGrowthSup (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ k) := expGrowthSup_pow.symm
    _ ≤ expGrowthSup (fun k : ℕ ↦ u (D * (k + 1))) :=
        expGrowthSup_eventually_monotone ((eventually_ge_atTop 1).mono fun k _ ↦ by
          change (2 : ℝ≥0∞) ^ k ≤ u (D * (k + 1))
          have h2pow : ((2 ^ k : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ k := by push_cast; rfl
          rw [← h2pow]
          exact le_metricSepMaxcard_of_gluing_words hγ_pos hfin τ hτ hτ_le k)
    _ = expGrowthSup (fun m : ℕ ↦ u (D * m)) := hcomp_mono.expGrowthSup_add_const 1
    _ = (D : EReal) * expGrowthSup u :=
        hu_mono.expGrowthSup_comp_mul (Nat.one_le_iff_ne_zero.mp hD_pos)
  have hlog2_pos : (0 : EReal) < ENNReal.log 2 := ENNReal.zero_lt_log_iff.mpr one_lt_two
  have hu_pos : 0 < expGrowthSup u := by
    by_contra! hle0
    have hmul_le : (D : EReal) * expGrowthSup u ≤ 0 :=
      (mul_le_mul_of_nonneg_left hle0 (Nat.cast_nonneg' D)).trans_eq (mul_zero _)
    exact not_lt_of_ge (hgrowth.trans hmul_le) hlog2_pos
  refine hu_pos.trans_le ?_
  rw [coverEntropy_eq_sSup_metricSep]
  exact le_sSup ⟨2 * (γ / 5), mul_pos zero_lt_two hε, rfl⟩

private lemma isMinimalMap_of_hasGluingOrbit_of_isUniformlyRigid {X : Type*}
    [PseudoMetricSpace X] {f : X → X} (hgl : HasGluingOrbit f) (hrig : IsUniformlyRigid f) :
    IsMinimalMap f := by
  rw [isMinimalMap_iff]; intro x; rw [isTransitivePoint_iff, dense_iff_inter_open]
  intro V hV ⟨y, hyV⟩
  obtain ⟨η, hη_pos, hballV⟩ := Metric.isOpen_iff.mp hV y hyV
  let ε : ℝ := η / 3
  have hε : 0 < ε := by positivity
  obtain ⟨M, _, hpair⟩ := hgl.trace_pair hε
  obtain ⟨m, hmM, _, hfm⟩ := hrig.exists_ge_forall_dist_lt M (half_pos hε)
  obtain ⟨t, _, htM, z, hz0, hzt⟩ := hpair x m y 0
  have h1 : dist (f^[t] z) (f^[t] x) ≤ ε := hz0 t (htM.trans hmM)
  have h2 : dist (f^[m + t] z) (f^[t] z) < ε / 2 := by
    rw [Function.iterate_add_apply]; exact hfm (f^[t] z)
  have h3 : dist (f^[m + t] z) y ≤ ε := by
    simpa only [zero_add, add_zero, Function.iterate_zero, id_eq] using hzt 0 le_rfl
  exact ⟨f^[t] x, hballV (Metric.mem_ball.mpr (by
    linarith [dist_triangle4 (f^[t] x) (f^[t] z) (f^[m + t] z) y,
      dist_comm (f^[t] z) (f^[t] x), dist_comm (f^[m + t] z) (f^[t] z),
      show ε = η / 3 from rfl])), t, rfl⟩

private lemma open_and_dense_iInter_fin {X : Type*} [TopologicalSpace X] {U : ℕ → Set X}
    (hopen : ∀ i, IsOpen (U i)) (hdense : ∀ i, Dense (U i)) :
    ∀ n : ℕ, IsOpen (⋂ i < n, U i) ∧ Dense (⋂ i < n, U i)
  | 0 => by simp [isOpen_univ, dense_univ]
  | n + 1 => by
      obtain ⟨ho, hd⟩ := open_and_dense_iInter_fin hopen hdense n
      rw [Set.biInter_lt_succ]
      refine ⟨ho.inter (hopen n), dense_iff_inter_open.mpr fun W hW hWne ↦ ?_⟩
      obtain ⟨w₁, hw₁W, hw₁I⟩ := hd.inter_open_nonempty W hW hWne
      obtain ⟨w₂, ⟨hw₂W, hw₂I⟩, hw₂U⟩ :=
        (hdense n).inter_open_nonempty (W ∩ ⋂ i < n, U i) (hW.inter ho) ⟨w₁, hw₁W, hw₁I⟩
      exact ⟨w₂, hw₂W, hw₂I, hw₂U⟩

private lemma equicontinuous_of_hasGluingOrbit_of_isUniformlyRigid {X : Type*}
    [PseudoMetricSpace X] [Nonempty X] {f : X → X} (hf : Continuous f)
    (hgl : HasGluingOrbit f) (hrig : IsUniformlyRigid f) :
    Equicontinuous (fun n : ℕ ↦ f^[n]) := by
  classical
  have hmin := isMinimalMap_of_hasGluingOrbit_of_isUniformlyRigid hgl hrig
  rcases hmin.equicontinuous_or_isSensitive hf with heq | hsens
  · exact heq
  obtain ⟨ε₀, hw₀⟩ := isSensitive_iff.mp hsens
  obtain ⟨hε₀_pos, hsens₀⟩ := isSensitiveWith_iff.mp hw₀
  let ε : ℝ := ε₀ / 9
  have hε : 0 < ε := by positivity
  obtain ⟨M, _, hpair⟩ := hgl.trace_pair hε
  obtain ⟨x⟩ := ‹Nonempty X›
  let U : ℕ → Set X := fun i ↦ (forwardLocalStableSet f (4 * ε) (f^[i + 1] x))ᶜ
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦
    (isClosed_forwardLocalStableSet hf (4 * ε) (f^[i + 1] x)).isOpen_compl
  have hU_dense : ∀ i, Dense (U i) := fun i ↦
    dense_iff_inter_open.mpr fun W hW ⟨u, huW⟩ ↦ by
      obtain ⟨δ, hδ_pos, hballW⟩ := Metric.isOpen_iff.mp hW u huW
      by_cases hu_mem : u ∈ U i
      · exact ⟨u, huW, hu_mem⟩
      have hu_st : u ∈ forwardLocalStableSet f (4 * ε) (f^[i + 1] x) := not_not.mp hu_mem
      obtain ⟨v, hvu, n, hsep_uv⟩ := hsens₀ u δ hδ_pos
      refine ⟨v, hballW (Metric.mem_ball.mpr hvu), fun hv_st ↦ ?_⟩
      linarith [mem_forwardLocalStableSet_iff.mp hu_st n, mem_forwardLocalStableSet_iff.mp hv_st n,
        dist_triangle_right (f^[n] u) (f^[n] v) (f^[n] (f^[i + 1] x)),
        show ε = ε₀ / 9 from rfl]
  obtain ⟨x₁, hx₁⟩ := (open_and_dense_iInter_fin hU_open hU_dense M).2.nonempty
  choose kt hkt using fun i : Fin M ↦ by
    have hnot : x₁ ∉ forwardLocalStableSet f (4 * ε) (f^[i.val + 1] x) :=
      mem_iInter₂.mp hx₁ i.val i.isLt
    rw [mem_forwardLocalStableSet_iff] at hnot; push Not at hnot; exact hnot
  let L : ℕ := (Finset.univ : Finset (Fin M)).sup kt
  obtain ⟨m, hmL, _, hfm⟩ := hrig.exists_ge_forall_dist_lt (L + M + 1) (half_pos hε)
  obtain ⟨t, ht1, htM, z, hz0, hzt⟩ := hpair x m x₁ L
  let idx : Fin M := ⟨t - 1, by omega⟩
  let k := kt idx
  have hk_le : k ≤ L := Finset.le_sup (Finset.mem_univ idx)
  have h1 : dist (f^[m + t + k] z) (f^[k] x₁) ≤ ε := hzt k hk_le
  have h2 : dist (f^[m + t + k] z) (f^[t + k] z) < ε / 2 := by
    rw [Nat.add_assoc, Function.iterate_add_apply]; exact hfm (f^[t + k] z)
  have h3 : dist (f^[t + k] z) (f^[t + k] x) ≤ ε := hz0 (t + k) (by omega)
  have h4 : 4 * ε < dist (f^[k] x₁) (f^[t + k] x) := by
    have h := hkt idx
    rwa [show idx.val + 1 = t by dsimp only [idx]; omega, ← Function.iterate_add_apply,
      add_comm k t] at h
  exfalso
  linarith [dist_triangle4 (f^[k] x₁) (f^[m + t + k] z) (f^[t + k] z) (f^[t + k] x),
    dist_comm (f^[m + t + k] z) (f^[k] x₁), dist_comm (f^[m + t + k] z) (f^[t + k] z)]

/-- **Sun's Zero-Entropy Classification**: for a continuous map `f : X → X` with the gluing-orbit
property on a nonempty compact metric space `X`, zero topological entropy, minimality,
equicontinuity of iterates, and uniform rigidity are all equivalent. -/
theorem HasGluingOrbit.zero_entropy_tfae {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f) :
    [Dynamics.coverEntropy f Set.univ = 0,
     IsMinimalMap f,
     Equicontinuous (fun n : ℕ ↦ f^[n]),
     IsUniformlyRigid f].TFAE := by
  tfae_have 2 → 1 := coverEntropy_eq_zero_of_isMinimalMap hf hgl
  tfae_have 1 → 4 := fun h0 ↦ by
    by_contra hnr
    exact (pos_coverEntropy_of_not_isUniformlyRigid hf hgl hnr).ne' h0
  tfae_have 4 → 3 := equicontinuous_of_hasGluingOrbit_of_isUniformlyRigid hf hgl
  tfae_have 3 → 2 := hgl.isTopologicallyTransitive.isMinimalMap_of_equicontinuous
  tfae_finish

/-- Under `Dynamics.HasGluingOrbit` on a nonempty compact metric space, `Dynamics.coverEntropy f
Set.univ = 0` is equivalent to `Dynamics.IsMinimalMap f`. -/
theorem HasGluingOrbit.coverEntropy_eq_zero_iff_isMinimalMap {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f) :
    Dynamics.coverEntropy f Set.univ = 0 ↔ IsMinimalMap f :=
  (hgl.zero_entropy_tfae hf).out 1 2

/-- Under `Dynamics.HasGluingOrbit` on a nonempty compact metric space, `Dynamics.coverEntropy f
Set.univ = 0` is equivalent to `Equicontinuous (fun n : ℕ ↦ f^[n])`. -/
theorem HasGluingOrbit.coverEntropy_eq_zero_iff_equicontinuous {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f) :
    Dynamics.coverEntropy f Set.univ = 0 ↔ Equicontinuous (fun n : ℕ ↦ f^[n]) :=
  (hgl.zero_entropy_tfae hf).out 1 3

/-- Under `Dynamics.HasGluingOrbit` on a nonempty compact metric space, `Dynamics.coverEntropy f
Set.univ = 0` is equivalent to `Dynamics.IsUniformlyRigid f`. -/
theorem HasGluingOrbit.coverEntropy_eq_zero_iff_isUniformlyRigid {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f) :
    Dynamics.coverEntropy f Set.univ = 0 ↔ IsUniformlyRigid f :=
  (hgl.zero_entropy_tfae hf).out 1 4

/-- Under `Dynamics.HasGluingOrbit` on a compact metric space, `Dynamics.IsMinimalMap f` is
equivalent to `Equicontinuous (fun n : ℕ ↦ f^[n])`. -/
theorem HasGluingOrbit.isMinimalMap_iff_equicontinuous {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f) :
    IsMinimalMap f ↔ Equicontinuous (fun n : ℕ ↦ f^[n]) := by
  rcases isEmpty_or_nonempty X with hE | _
  · exact ⟨fun _ x ↦ hE.elim x, fun _ ↦ isMinimalMap_iff.mpr fun x ↦ hE.elim x⟩
  · exact (hgl.zero_entropy_tfae hf).out 2 3

/-- Under `Dynamics.HasGluingOrbit` on a compact metric space, `Dynamics.IsMinimalMap f` is
equivalent to `Dynamics.IsUniformlyRigid f`. -/
theorem HasGluingOrbit.isMinimalMap_iff_isUniformlyRigid {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f) :
    IsMinimalMap f ↔ IsUniformlyRigid f := by
  rcases isEmpty_or_nonempty X with hE | _
  · exact ⟨fun _ ↦ isUniformlyRigid_of_iterate_eq_id le_rfl fun x ↦ hE.elim x,
      fun _ ↦ isMinimalMap_iff.mpr fun x ↦ hE.elim x⟩
  · exact (hgl.zero_entropy_tfae hf).out 2 4

/-- Under `Dynamics.HasGluingOrbit` on a compact metric space, `Equicontinuous (fun n : ℕ ↦ f^[n])`
is equivalent to `Dynamics.IsUniformlyRigid f`. -/
theorem HasGluingOrbit.equicontinuous_iff_isUniformlyRigid {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f) :
    Equicontinuous (fun n : ℕ ↦ f^[n]) ↔ IsUniformlyRigid f := by
  rcases isEmpty_or_nonempty X with hE | _
  · exact ⟨fun _ ↦ isUniformlyRigid_of_iterate_eq_id le_rfl fun x ↦ hE.elim x,
      fun _ x ↦ hE.elim x⟩
  · exact (hgl.zero_entropy_tfae hf).out 3 4

end SunZeroEntropyTFAE

/-! ### 4. Positive-entropy sensitivity and gluing-orbit Auslander–Yorke dichotomy -/

section GluingOrbitDichotomy

/-- On any compact metric space, every continuous map `f : X → X` with `Dynamics.HasGluingOrbit`
and positive topological entropy (`0 < Dynamics.coverEntropy f Set.univ`) is sensitive. -/
theorem HasGluingOrbit.isSensitive_of_pos_coverEntropy {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f)
    (hpos : 0 < Dynamics.coverEntropy f Set.univ) :
    IsSensitive f := by
  rcases isEmpty_or_nonempty X with hE | _
  · rw [Set.univ_eq_empty_iff.mpr hE, coverEntropy_empty] at hpos
    exact absurd hpos not_lt_bot
  · have hnr : ¬ IsUniformlyRigid f :=
      (hgl.coverEntropy_eq_zero_iff_isUniformlyRigid hf).not.mp hpos.ne'
    exact hgl.isTopologicallyTransitive.isSensitive_of_not_isUniformlyRigid hf hnr

/-- **Gluing-Orbit Auslander–Yorke Dichotomy**: on any compact metric space `X`, every continuous
map `f : X → X` satisfying `Dynamics.HasGluingOrbit` is either minimal and equicontinuous or
sensitive. -/
theorem HasGluingOrbit.minimal_and_equicontinuous_or_isSensitive {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f) :
    (IsMinimalMap f ∧ Equicontinuous (fun n : ℕ ↦ f^[n])) ∨ IsSensitive f := by
  rcases isEmpty_or_nonempty X with hE | _
  · exact Or.inl ⟨isMinimalMap_iff.mpr fun x ↦ hE.elim x, fun x ↦ hE.elim x⟩
  · rcases eq_or_lt_of_le (coverEntropy_nonneg f Set.univ_nonempty) with h0 | hpos
    · exact Or.inl ⟨(hgl.coverEntropy_eq_zero_iff_isMinimalMap hf).mp h0.symm,
        (hgl.coverEntropy_eq_zero_iff_equicontinuous hf).mp h0.symm⟩
    · exact Or.inr (hgl.isSensitive_of_pos_coverEntropy hf hpos)

/-- Strengthened gluing-orbit dichotomy on nonempty compact metric spaces: either `f` has zero
topological entropy and is simultaneously minimal, equicontinuous, and uniformly rigid, or `f` has
strictly positive topological entropy and is sensitive. -/
theorem HasGluingOrbit.dichotomy_of_nonempty {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f) :
    (Dynamics.coverEntropy f Set.univ = 0 ∧ IsMinimalMap f ∧
      Equicontinuous (fun n : ℕ ↦ f^[n]) ∧ IsUniformlyRigid f) ∨
    (0 < Dynamics.coverEntropy f Set.univ ∧ IsSensitive f) := by
  rcases eq_or_lt_of_le (coverEntropy_nonneg f Set.univ_nonempty) with h0 | hpos
  · exact Or.inl ⟨h0.symm,
      (hgl.coverEntropy_eq_zero_iff_isMinimalMap hf).mp h0.symm,
      (hgl.coverEntropy_eq_zero_iff_equicontinuous hf).mp h0.symm,
      (hgl.coverEntropy_eq_zero_iff_isUniformlyRigid hf).mp h0.symm⟩
  · exact Or.inr ⟨hpos, hgl.isSensitive_of_pos_coverEntropy hf hpos⟩

/-- Mutual exclusivity of the two Auslander–Yorke alternatives on any nonempty pseudometric space.
-/
theorem not_isMinimalMap_and_equicontinuous_and_isSensitive {X : Type*} [PseudoMetricSpace X]
    [Nonempty X] (f : X → X) :
    ¬ ((IsMinimalMap f ∧ Equicontinuous (fun n : ℕ ↦ f^[n])) ∧ IsSensitive f) :=
  fun ⟨⟨_, heq⟩, hsens⟩ ↦ not_isSensitive_of_equicontinuous heq hsens

/-- Under `Dynamics.HasGluingOrbit` on a nonempty compact metric space, sensitivity is equivalent to
strictly positive topological entropy (`0 < Dynamics.coverEntropy f Set.univ`). -/
theorem HasGluingOrbit.isSensitive_iff_pos_coverEntropy {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f) :
    IsSensitive f ↔ 0 < Dynamics.coverEntropy f Set.univ := by
  refine ⟨fun hsens ↦ ?_, hgl.isSensitive_of_pos_coverEntropy hf⟩
  rcases eq_or_lt_of_le (coverEntropy_nonneg f Set.univ_nonempty) with h0 | hpos
  · exact absurd hsens (not_isSensitive_of_equicontinuous
      ((hgl.coverEntropy_eq_zero_iff_equicontinuous hf).mp h0.symm))
  · exact hpos

/-- Under `Dynamics.HasGluingOrbit` on a nonempty compact metric space, sensitivity is equivalent to
the negation of minimality and equicontinuity. -/
theorem HasGluingOrbit.isSensitive_iff_not_minimal_and_equicontinuous {X : Type*} [MetricSpace X]
    [CompactSpace X] [Nonempty X] {f : X → X} (hf : Continuous f) (hgl : HasGluingOrbit f) :
    IsSensitive f ↔ ¬ (IsMinimalMap f ∧ Equicontinuous (fun n : ℕ ↦ f^[n])) := by
  refine ⟨fun hsens hme ↦ not_isMinimalMap_and_equicontinuous_and_isSensitive f ⟨hme, hsens⟩,
    fun hnot ↦ ?_⟩
  rcases hgl.minimal_and_equicontinuous_or_isSensitive hf with hme | hsens
  · exact absurd hme hnot
  · exact hsens

end GluingOrbitDichotomy

/-! ### 5. Concrete nontrivial witnesses in both dichotomy branches -/

section ConcreteWitnesses

/-- On `ZMod 3` equipped with `Dynamics.zmodDiscreteMetricSpace 3`, the cyclic shift `x ↦ x + 1`
satisfies `HasGluingOrbit`, all four conditions of Sun's zero-entropy theorem, and `¬ IsSensitive`.
-/
theorem zero_entropy_dichotomy_add_one_zmod_three :
    let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
    HasGluingOrbit (fun x : ZMod 3 ↦ x + 1) ∧
      Dynamics.coverEntropy (fun x : ZMod 3 ↦ x + 1) Set.univ = 0 ∧
      IsMinimalMap (fun x : ZMod 3 ↦ x + 1) ∧
      Equicontinuous (fun n : ℕ ↦ (fun x : ZMod 3 ↦ x + 1)^[n]) ∧
      IsUniformlyRigid (fun x : ZMod 3 ↦ x + 1) ∧
      ¬ IsSensitive (fun x : ZMod 3 ↦ x + 1) := by
  let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
  have hf : Continuous (fun x : ZMod 3 ↦ x + 1) := continuous_of_discreteTopology
  have hgl : HasGluingOrbit (fun x : ZMod 3 ↦ x + 1) := hasGluingOrbit_add_one_zmod_three
  have hrig : IsUniformlyRigid (fun x : ZMod 3 ↦ x + 1) :=
    isSinglePeriodicOrbit_add_one_zmod_three.isUniformlyRigid
  exact ⟨hgl, (hgl.coverEntropy_eq_zero_iff_isUniformlyRigid hf).mpr hrig,
    (hgl.isMinimalMap_iff_isUniformlyRigid hf).mpr hrig,
    (hgl.equicontinuous_iff_isUniformlyRigid hf).mpr hrig,
    hrig, not_isSensitive_add_one_zmod_three⟩

/-- Equipped with `Dynamics.twoSidedShiftMetricSpace Bool`, the bilateral full shift
`Dynamics.twoSidedShift Bool` on `ℤ → Bool` satisfies `Dynamics.HasGluingOrbit`. -/
theorem hasGluingOrbit_twoSidedShift_bool :
    let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
    HasGluingOrbit ⇑(twoSidedShift Bool) := by
  have htr : IsTopologicallyTransitive ⇑(twoSidedShift Bool) := by
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    let _ : MetricSpace (ℤ → Bool) := shiftWeightedMetricSpace Bool
    exact (hasSpecification_twoSidedShift_bool_weighted.hasGluingOrbit
      (twoSidedShift Bool).continuous).isTopologicallyTransitive
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  exact (hasTwoSidedShadowing_twoSidedShift Bool).hasGluingOrbit htr

private lemma coverEntropy_twoSidedShift_bool_eq :
    @Dynamics.coverEntropy (ℤ → Bool) (twoSidedShiftMetricSpace Bool).toUniformSpace
      ⇑(twoSidedShift Bool) Set.univ =
    Dynamics.coverEntropy ⇑(twoSidedShift Bool) Set.univ :=
  congrArg (fun u ↦ @Dynamics.coverEntropy (ℤ → Bool) u ⇑(twoSidedShift Bool) Set.univ)
    (unique_uniformity_of_compact rfl rfl)

/-- Equipped with `Dynamics.twoSidedShiftMetricSpace Bool`, `Dynamics.twoSidedShift Bool` has
strictly positive topological entropy, is sensitive, and is not uniformly rigid. -/
theorem pos_coverEntropy_and_isSensitive_twoSidedShift_bool :
    let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
    0 < Dynamics.coverEntropy ⇑(twoSidedShift Bool) Set.univ ∧
      IsSensitive ⇑(twoSidedShift Bool) ∧
      ¬ IsUniformlyRigid ⇑(twoSidedShift Bool) := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  have hf : Continuous ⇑(twoSidedShift Bool) := (twoSidedShift Bool).continuous
  have hgl : HasGluingOrbit ⇑(twoSidedShift Bool) := hasGluingOrbit_twoSidedShift_bool
  have hnr : ¬ IsUniformlyRigid ⇑(twoSidedShift Bool) := by
    intro hrig
    obtain ⟨m, hm1, hdist⟩ :=
      isUniformlyRigid_iff_forall_pos_exists_pos_iterate.mp hrig (1 / 2) (by norm_num)
    let x : ℤ → Bool := fun n ↦ decide (n = 0)
    have hle := hdist x
    let _ : MetricSpace (ℕ → Bool) := oneSidedShiftMetricSpace Bool
    let φ : (ℤ → Bool) → (ℕ → Bool) := fun z k ↦ z (intNatEquiv.symm k)
    have h0_ne : φ ((⇑(twoSidedShift Bool))^[m] x) 0 ≠ φ x 0 := by
      dsimp only [φ, x]
      rw [intNatEquiv_symm_zero, twoSidedShift_iterate_apply, zero_add,
        decide_eq_false (by omega : ¬ ((m : ℤ) = 0))]
      exact Bool.false_ne_true
    have hne : φ ((⇑(twoSidedShift Bool))^[m] x) ≠ φ x := fun h ↦ h0_ne (congrFun h 0)
    have hfd : PiNat.firstDiff (φ ((⇑(twoSidedShift Bool))^[m] x)) (φ x) = 0 := by
      by_contra hpos
      exact h0_ne (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
    have hd1 : dist ((⇑(twoSidedShift Bool))^[m] x) x = 1 := by
      change dist (φ ((⇑(twoSidedShift Bool))^[m] x)) (φ x) = 1
      rw [PiNat.dist_eq_of_ne hne, hfd, pow_zero]
    linarith
  have hpos_m : 0 < @Dynamics.coverEntropy (ℤ → Bool) (twoSidedShiftMetricSpace Bool).toUniformSpace
      ⇑(twoSidedShift Bool) Set.univ := by
    rcases eq_or_lt_of_le
      (@coverEntropy_nonneg (ℤ → Bool) Set.univ
        (twoSidedShiftMetricSpace Bool).toUniformSpace ⇑(twoSidedShift Bool)
        Set.univ_nonempty) with h0 | hpos
    · exact absurd ((hgl.coverEntropy_eq_zero_iff_isUniformlyRigid hf).mp h0.symm) hnr
    · exact hpos
  exact ⟨coverEntropy_twoSidedShift_bool_eq ▸ hpos_m,
    hgl.isSensitive_of_pos_coverEntropy hf hpos_m, hnr⟩

/-- Concrete nontrivial witness realizing the zero-entropy minimal equicontinuous branch of the
gluing-orbit Auslander–Yorke dichotomy. -/
theorem exists_nontrivial_hasGluingOrbit_zero_coverEntropy :
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧ Nontrivial X ∧
      ∃ f : X → X, Continuous f ∧ HasGluingOrbit f ∧
        Dynamics.coverEntropy f Set.univ = 0 ∧ IsMinimalMap f ∧
        Equicontinuous (fun n : ℕ ↦ f^[n]) ∧ IsUniformlyRigid f ∧ ¬ IsSensitive f := by
  let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
  obtain ⟨hgl, h0, hmin, heq, hrig, hns⟩ := zero_entropy_dichotomy_add_one_zmod_three
  exact ⟨ZMod 3, zmodDiscreteMetricSpace 3, inferInstance, inferInstance,
    fun x ↦ x + 1, continuous_of_discreteTopology, hgl, h0, hmin, heq, hrig, hns⟩

/-- Concrete nontrivial witness realizing the positive-entropy sensitive branch of the gluing-orbit
Auslander–Yorke dichotomy. -/
theorem exists_nontrivial_hasGluingOrbit_pos_coverEntropy :
    ∃ (X : Type) (_ : MetricSpace X), CompactSpace X ∧ Nontrivial X ∧
      ∃ f : X → X, Continuous f ∧ HasGluingOrbit f ∧
        0 < Dynamics.coverEntropy f Set.univ ∧ IsSensitive f ∧ ¬ IsUniformlyRigid f := by
  let _ : MetricSpace (ℤ → Bool) := twoSidedShiftMetricSpace Bool
  obtain ⟨hpos, hsens, hnr⟩ := pos_coverEntropy_and_isSensitive_twoSidedShift_bool
  exact ⟨ℤ → Bool, twoSidedShiftMetricSpace Bool, inferInstance,
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h 0)⟩,
    ⇑(twoSidedShift Bool), (twoSidedShift Bool).continuous,
    hasGluingOrbit_twoSidedShift_bool, coverEntropy_twoSidedShift_bool_eq.symm ▸ hpos, hsens, hnr⟩

end ConcreteWitnesses

end Dynamics
