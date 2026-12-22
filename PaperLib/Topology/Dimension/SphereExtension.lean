module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Contractible

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.GeneralPosition
import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Topology.TietzeExtension
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# The Hurewicz–Wallman Sphere Extension Theorem and Nullhomotopy Persistence

1. **Hurewicz–Wallman sphere extension**: on normal $X$ with `HasCoveringDimLT X r` ($S^{-1} =
   \emptyset$ at $r = 0$), every continuous $f : s \to S^{r-1}$ on closed $s \subseteq X$ extends
   continuously to $X \to S^{r-1}$, with `ContinuousMap`, `ContinuousOn`, and countable-closed-cover
   forms.
2. **Compact pseudometric persistence and nullhomotopy**: when `HasCoveringDimLT X m` (or a
   countable closed cover satisfies `HasCoveringDimLT (F i) m`) with $m < r$, every continuous map
   $X \to S^{r-1}$ is nullhomotopic, and nullhomotopic sphere maps on closed subsets of pseudometric
   spaces extend globally without ambient dimension bounds.
3. **No-retraction, closed-ball dimension, and sharpness**: Brouwer's no-retraction theorem,
   $\dim(\overline{B}(0, 1)) = r$, and nontrivial positive/negative witnesses for `HasCoveringDimLT`
   and $m < r$.

## Main declarations

- `HasCoveringDimLT.exists_continuous_sphere_extension`, `HasCoveringDimLT.prod_Icc`,
  `HasCoveringDimLT.nullhomotopic_sphere`, `coveringDim_closedBall_euclideanSpace`,
  `not_exists_continuous_retraction_closedBall_sphere`.

## References

* Dmitry Kerner, Rodrigo Mendes, *Fast vanishing cycles on perturbations of complex
  weighted-homogeneous complete intersection germs*, arXiv:2311.13423 (2023) (source licensed
  under CC BY 4.0).
-/

public section
open Function Set Metric Topology unitInterval

section NormalSphereExtension
variable {X : Type*} [TopologicalSpace X] [NormalSpace X]

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma norm_sub_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : ‖v - ‖v‖⁻¹ • v‖ = |‖v‖ - 1| := by
  have heq : v - ‖v‖⁻¹ • v = (‖v‖ - 1) • (‖v‖⁻¹ • v) := by
    rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, norm_inv_norm_smul hv, mul_one]

private lemma exists_continuous_ne_zero_norm_sub_lt {r : ℕ} (hX : HasCoveringDimLT X r)
    {g : X → EuclideanSpace ℝ (Fin r)} (hg_cont : Continuous g)
    (hg_mem : ∀ x, g x ∈ closedBall (0 : EuclideanSpace ℝ (Fin r)) 1) :
    ∃ h₀ : X → EuclideanSpace ℝ (Fin r),
      Continuous h₀ ∧ (∀ x, h₀ x ≠ 0) ∧ ∀ x, ‖h₀ x - g x‖ < 1 / 4 := by
  let E := EuclideanSpace ℝ (Fin r)
  obtain ⟨t, ht_cov⟩ := (isCompact_closedBall (0 : E) 1).elim_finite_subcover (ball · (1 / 8))
    (fun _ ↦ isOpen_ball) fun y _ ↦ mem_iUnion.mpr ⟨y, mem_ball_self (by norm_num)⟩
  let N := t.card; let et := t.equivFin; let y : Fin N → E := fun j ↦ (et.symm j).val
  let U : Fin N → Set X := fun j ↦ g ⁻¹' ball (y j) (1 / 8)
  have hU_cov : (⋃ j, U j) = univ := eq_univ_of_forall fun x ↦
    let ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov (hg_mem x))
    mem_iUnion.mpr ⟨et ⟨z, hzt⟩, by simpa [U, y] using hxz⟩
  obtain ⟨V, hVo, hV_sub, hVc, hV_card⟩ := hX N U (fun _ ↦ isOpen_ball.preimage hg_cont) hU_cov
  obtain ⟨W, _, -, hW_cov, -, hW_cl⟩ :=
    exists_pointFinite_open_closure_subset hVo (pointFinite_of_finite V) hVc
  choose ψ hψ_zero hψ_one hψ_mem using fun j : Fin N ↦ exists_continuous_zero_one_of_isClosed
    (hVo j).isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.mpr (hW_cl j))
  have hsum_pos (x : X) : 0 < ∑ l : Fin N, ψ l x :=
    let ⟨j, hxj⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ x)
    Finset.sum_pos' (fun l _ ↦ (hψ_mem l x).1)
      ⟨j, Finset.mem_univ j, by rw [hψ_one j (subset_closure hxj)]; exact zero_lt_one⟩
  let α : Fin N → X → ℝ := fun j x ↦ ψ j x / ∑ l : Fin N, ψ l x
  have hα_cont (j : Fin N) : Continuous (α j) := (ψ j).continuous.div
    (continuous_finsetSum _ fun l _ ↦ (ψ l).continuous) fun x ↦ (hsum_pos x).ne'
  have hα_nonneg (j : Fin N) (x : X) : 0 ≤ α j x := div_nonneg (hψ_mem j x).1 (hsum_pos x).le
  have hα_sum (x : X) : ∑ j : Fin N, α j x = 1 := by
    simp_rw [α, ← Finset.sum_div]; exact div_self (hsum_pos x).ne'
  have hα_pos_mem {j : Fin N} {x : X} (hpos : 0 < α j x) : x ∈ V j := by
    by_contra hxV; simp [α, hψ_zero j hxV] at hpos
  obtain ⟨q, hq_gp, hq_dist⟩ := EuclideanSpace.exists_inGeneralPosition_dist_lt
    (Option.elim' (0 : E) y) (η := 1 / 16) (by norm_num)
  let q' : Option (Fin N) → E := fun i ↦ q i - q none
  have hq'_gp : EuclideanSpace.InGeneralPosition q' := hq_gp.sub_const (q none)
  let p : Fin N → E := fun j ↦ q' (some j)
  have hp_dist (j : Fin N) : ‖p j - y j‖ < 1 / 8 := by
    have h1 : ‖q (some j) - y j‖ < 1 / 16 := by simpa [dist_eq_norm] using hq_dist (some j)
    have h2 : ‖q none‖ < 1 / 16 := by simpa [dist_eq_norm] using hq_dist none
    rw [show p j - y j = (q (some j) - y j) - q none by dsimp [p, q']; abel]
    linarith [norm_sub_le (q (some j) - y j) (q none)]
  let h₀ : X → E := fun x ↦ ∑ j : Fin N, α j x • p j
  have hpg_lt {j : Fin N} {x : X} (hpos : 0 < α j x) : ‖p j - g x‖ < 1 / 4 := by
    have hxg : ‖g x - y j‖ < 1 / 8 := by
      simpa [dist_eq_norm] using mem_ball.mp (hV_sub j (hα_pos_mem hpos))
    rw [show p j - g x = (p j - y j) - (g x - y j) by abel]
    linarith [norm_sub_le (p j - y j) (g x - y j), hp_dist j]
  refine ⟨h₀, continuous_finsetSum _ fun j _ ↦ (hα_cont j).smul continuous_const,
    fun x hx0 ↦ ?_, fun x ↦ ?_⟩
  · classical
    let J : Finset (Fin N) := Finset.univ.filter fun j ↦ 0 < α j x
    have hJ_card : J.card ≤ r := by
      have hsub : (J : Set (Fin N)) ⊆ {j : Fin N | x ∈ V j} := fun j hj ↦
        hα_pos_mem (Finset.mem_filter.mp hj).2
      simpa using (Set.ncard_le_ncard hsub (toFinite _)).trans (hV_card x)
    let S : Finset (Option (Fin N)) := insert none (J.map ⟨Option.some, Option.some_injective _⟩)
    have hS_card : S.card ≤ r + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]; omega
    have haff := hq'_gp S hS_card; rw [affineIndependent_iff_of_fintype] at haff
    let w₀ : Option (Fin N) → ℝ := Option.elim' (-1) (fun j ↦ α j x)
    have hJ_zero (j : Fin N) (hj : j ∉ J) : α j x = 0 :=
      le_antisymm (not_lt.mp fun hpos ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩))
        (hα_nonneg j x)
    have hsum_J : ∑ j ∈ J, α j x = 1 :=
      (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ hJ_zero j hj).trans (hα_sum x)
    have hw : ∑ i : S, w₀ i.val = 0 := by rw [Finset.sum_coe_sort S w₀]; simp [S, w₀, hsum_J]
    have hcomb : Finset.univ.weightedVSub (fun i : S ↦ q' i.val) (fun i : S ↦ w₀ i.val) = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : E)]
      simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero]
      rw [Finset.sum_coe_sort S (fun i ↦ w₀ i • q' i)]
      have hJ_vec : ∑ j ∈ J, α j x • p j = h₀ x :=
        Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by simp [hJ_zero j hj]
      simp [S, w₀, q', p, hJ_vec, hx0]
    have hnone := haff (fun i : S ↦ w₀ i.val) hw hcomb ⟨none, Finset.mem_insert_self _ _⟩
    norm_num [w₀] at hnone
  · have hdiff : h₀ x - g x = ∑ j : Fin N, α j x • (p j - g x) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hα_sum x, one_smul]; rfl
    obtain ⟨j₀, hj₀_mem⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ x)
    have hj₀_pos : 0 < α j₀ x :=
      div_pos (by rw [hψ_one j₀ (subset_closure hj₀_mem)]; exact zero_lt_one) (hsum_pos x)
    have hterm_le (j : Fin N) : ‖α j x • (p j - g x)‖ ≤ α j x * (1 / 4) := by
      rw [norm_smul, Real.norm_of_nonneg (hα_nonneg j x)]
      exact (eq_or_lt_of_le (hα_nonneg j x)).elim (fun h0 ↦ by simp [← h0]) fun hpos ↦
        mul_le_mul_of_nonneg_left (hpg_lt hpos).le hpos.le
    have hterm_lt : ‖α j₀ x • (p j₀ - g x)‖ < α j₀ x * (1 / 4) := by
      rw [norm_smul, Real.norm_of_nonneg (hα_nonneg j₀ x)]
      exact mul_lt_mul_of_pos_left (hpg_lt hj₀_pos) hj₀_pos
    calc ‖h₀ x - g x‖ ≤ ∑ j : Fin N, ‖α j x • (p j - g x)‖ := hdiff ▸ norm_sum_le _ _
      _ < ∑ j : Fin N, α j x * (1 / 4) :=
          Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨j₀, Finset.mem_univ j₀, hterm_lt⟩
      _ = 1 / 4 := by rw [← Finset.sum_mul, hα_sum x, one_mul]

/-- **Hurewicz–Wallman sphere extension theorem**: on a normal space $X$ with `HasCoveringDimLT X r`
($r \in \mathbb{N}$), every continuous $f : s \to S^{r-1}$ on closed $s \subseteq X$ extends
continuously to $F : X \to S^{r-1}$. -/
theorem HasCoveringDimLT.exists_continuous_sphere_extension {r : ℕ} (hX : HasCoveringDimLT X r)
    {s : Set X} (hs : IsClosed s) {f : s → sphere (0 : EuclideanSpace ℝ (Fin r)) 1}
    (hf : Continuous f) :
    ∃ F : X → sphere (0 : EuclideanSpace ℝ (Fin r)) 1, Continuous F ∧ ∀ x : s, F x.val = f x := by
  rcases Nat.eq_zero_or_pos r with rfl | _
  · have : IsEmpty X := hasCoveringDimLT_zero_iff.mp hX
    exact ⟨isEmptyElim, continuous_iff_continuousAt.mpr isEmptyElim, fun x ↦ isEmptyElim x.val⟩
  · let E := EuclideanSpace ℝ (Fin r)
    have := TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin r) ℝ).toHomeomorph
    obtain ⟨g₀, hg₀⟩ :=
      (⟨fun x : s ↦ (f x).val, continuous_subtypeVal.comp hf⟩ : C(s, E)).exists_restrict_eq hs
    let g : X → E := TauCeti.radialRetraction 1 ∘ g₀
    have hg_cont : Continuous g :=
      (TauCeti.lipschitzWith_radialRetraction zero_le_one).continuous.comp g₀.continuous_toFun
    have hg_mem (x : X) : g x ∈ closedBall (0 : E) 1 :=
      TauCeti.radialRetraction_mem_closedBall zero_le_one (g₀ x)
    have hg_eq (x : s) : g x.val = (f x).val := by
      have hx0 : g₀ x.val = (f x).val := congr_arg (fun m : C(s, E) ↦ m x) hg₀
      dsimp [g]; rw [hx0, TauCeti.radialRetraction_of_norm_le (norm_eq_of_mem_sphere (f x)).le]
    obtain ⟨h₀, hh₀c, hh₀_ne, hh₀_dist⟩ := exists_continuous_ne_zero_norm_sub_lt hX hg_cont hg_mem
    let h₁ : X → E := fun x ↦ ‖h₀ x‖⁻¹ • h₀ x
    have hh₁_cont := (hh₀c.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (hh₀_ne x)).smul hh₀c
    let Os : Set X := {x : X | 3 / 4 < ‖g x‖}
    have hs_sub : s ⊆ Os := fun x hx ↦ by
      change 3 / 4 < ‖g x‖; rw [hg_eq ⟨x, hx⟩, norm_eq_of_mem_sphere (f ⟨x, hx⟩)]; norm_num
    obtain ⟨τ, hτ_zero, hτ_one, hτ_mem⟩ := exists_continuous_zero_one_of_isClosed
      (isOpen_lt continuous_const hg_cont.norm).isClosed_compl hs
      (disjoint_compl_left_iff_subset.mpr hs_sub)
    let g₁ : X → E := fun x ↦ (max ‖g x‖ (1 / 2))⁻¹ • g x
    have hg₁_cont : Continuous g₁ := ((hg_cont.norm.max continuous_const).inv₀ fun x ↦
      ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).smul hg_cont
    let G : X → E := fun x ↦ (1 - τ x) • h₁ x + τ x • g₁ x
    have hG_cont : Continuous G :=
      ((continuous_const.sub τ.continuous).smul hh₁_cont).add (τ.continuous.smul hg₁_cont)
    have hG_ne (x : X) : G x ≠ 0 := fun hx0 ↦ by
      by_cases hxOs : x ∈ Os
      · have hgn_gt : 3 / 4 < ‖g x‖ := hxOs
        have hgn_le : ‖g x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hg_mem x)
        have hg_ne : g x ≠ 0 := norm_pos_iff.mp (by linarith)
        have hg₁_eq : g₁ x = ‖g x‖⁻¹ • g x := by dsimp [g₁]; rw [max_eq_left (by linarith)]
        have hg₁_sub : ‖g₁ x - g x‖ = 1 - ‖g x‖ := by
          rw [hg₁_eq, norm_sub_rev, norm_sub_inv_norm_smul hg_ne, abs_of_nonpos (by linarith)]; ring
        have hh₀_abs : |‖h₀ x‖ - 1| < 1 / 2 := by
          have h1 := abs_norm_sub_norm_le (h₀ x) (g x); rw [abs_le] at h1
          rw [abs_lt]; constructor <;> linarith [hh₀_dist x]
        have hgh_lt : ‖g₁ x - h₁ x‖ < 1 := by
          have heq : g₁ x - h₁ x = (g₁ x - g x) + (g x - h₀ x) + (h₀ x - h₁ x) := by abel
          have hgh₀ : ‖g x - h₀ x‖ < 1 / 4 := by rw [norm_sub_rev]; exact hh₀_dist x
          calc ‖g₁ x - h₁ x‖ ≤ ‖g₁ x - g x‖ + ‖g x - h₀ x‖ + ‖h₀ x - h₁ x‖ := by
                rw [heq]; exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
            _ < 1 := by linarith [hg₁_sub, norm_sub_inv_norm_smul (hh₀_ne x), hh₀_abs]
        have hG_sub : G x - h₁ x = τ x • (g₁ x - h₁ x) := by
          dsimp [G]; rw [sub_smul, one_smul, smul_sub]; abel
        have hlt : ‖G x - h₁ x‖ < 1 := by
          rw [hG_sub, norm_smul, Real.norm_of_nonneg (hτ_mem x).1]
          nlinarith [(hτ_mem x).1, (hτ_mem x).2, norm_nonneg (g₁ x - h₁ x)]
        rw [hx0, zero_sub, norm_neg, norm_inv_norm_smul (hh₀_ne x)] at hlt; exact lt_irrefl 1 hlt
      · have : ‖G x‖ = 1 := by simp [G, hτ_zero hxOs, h₁, norm_inv_norm_smul (hh₀_ne x)]
        simp [hx0] at this
    refine ⟨fun x ↦ ⟨‖G x‖⁻¹ • G x, mem_sphere_zero_iff_norm.mpr (norm_inv_norm_smul (hG_ne x))⟩,
      ((hG_cont.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (hG_ne x)).smul hG_cont).subtype_mk _,
      fun x ↦ Subtype.ext ?_⟩
    have hfn : ‖(f x).val‖ = 1 := norm_eq_of_mem_sphere (f x)
    have hg₁_x : g₁ x.val = (f x).val := by
      dsimp [g₁]; rw [hg_eq x, hfn, max_eq_left (by norm_num), inv_one, one_smul]
    have hG_x : G x.val = (f x).val := by simp [G, hτ_one x.property, hg₁_x]
    simp [hG_x, hfn]

/-- Bundled `ContinuousMap` form of `HasCoveringDimLT.exists_continuous_sphere_extension`. -/
theorem HasCoveringDimLT.exists_continuousMap_sphere_extension {r : ℕ} (hX : HasCoveringDimLT X r)
    {s : Set X} (hs : IsClosed s) (f : C(s, sphere (0 : EuclideanSpace ℝ (Fin r)) 1)) :
    ∃ F : C(X, sphere (0 : EuclideanSpace ℝ (Fin r)) 1), F.restrict s = f :=
  let ⟨F, hF_cont, hF_eq⟩ := hX.exists_continuous_sphere_extension hs f.continuous
  ⟨⟨F, hF_cont⟩, ContinuousMap.ext hF_eq⟩

/-- Ambient `ContinuousOn` form of `HasCoveringDimLT.exists_continuous_sphere_extension`. -/
theorem HasCoveringDimLT.exists_continuous_sphere_extension_of_continuousOn {r : ℕ}
    (hX : HasCoveringDimLT X r) {s : Set X} (hs : IsClosed s) {f : X → EuclideanSpace ℝ (Fin r)}
    (hf : ContinuousOn f s) (hfs : MapsTo f s (sphere (0 : EuclideanSpace ℝ (Fin r)) 1)) :
    ∃ F : X → EuclideanSpace ℝ (Fin r),
      Continuous F ∧ (∀ x, F x ∈ sphere (0 : EuclideanSpace ℝ (Fin r)) 1) ∧ EqOn F f s :=
  let ⟨F, hF_cont, hF_eq⟩ := hX.exists_continuous_sphere_extension hs (hf.mapsToRestrict hfs)
  ⟨fun x ↦ (F x).val, continuous_subtypeVal.comp hF_cont, fun x ↦ (F x).property,
    fun x hx ↦ congr_arg Subtype.val (hF_eq ⟨x, hx⟩)⟩

/-- Countable-closed-cover sphere extension on a normal space $X$ when $m \le r$. -/
theorem exists_continuous_sphere_extension_of_countable_isClosed_cover {ι : Type*} [Countable ι]
    {F : ι → Set X} (hF_closed : ∀ i, IsClosed (F i)) (hF_cov : (⋃ i, F i) = univ) {m r : ℕ}
    (hF_dim : ∀ i, HasCoveringDimLT (F i) m) (hmr : m ≤ r) {s : Set X} (hs : IsClosed s)
    {f : s → sphere (0 : EuclideanSpace ℝ (Fin r)) 1} (hf : Continuous f) :
    ∃ G : X → sphere (0 : EuclideanSpace ℝ (Fin r)) 1, Continuous G ∧ ∀ x : s, G x.val = f x :=
  ((hasCoveringDimLT_of_countable_isClosed_cover hF_closed hF_cov hF_dim).mono
    hmr).exists_continuous_sphere_extension hs hf
end NormalSphereExtension

section CompactPseudometricNullhomotopy
/-- `HasCoveringDimLT` interval product bound on a compact pseudometric space $X$. -/
theorem HasCoveringDimLT.prod_Icc {X : Type*} [PseudoMetricSpace X] [CompactSpace X] {m : ℕ}
    (hX : HasCoveringDimLT X m) (a b : ℝ) : HasCoveringDimLT (X × Icc a b) (m + 1) := by
  rcases m with _ | _
  · have : IsEmpty X := hasCoveringDimLT_zero_iff.mp hX; exact hasCoveringDimLT_of_isEmpty _ _
  · exact HasCoveringDimLE.prod_Icc hX a b

/-- On compact pseudometric $X$ with `HasCoveringDimLT X m` ($m < r$), $X \to S^{r-1}$ is
nullhomotopic. -/
theorem HasCoveringDimLT.nullhomotopic_sphere {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {m r : ℕ} (hX : HasCoveringDimLT X m) (hmr : m < r)
    (h : C(X, sphere (0 : EuclideanSpace ℝ (Fin r)) 1)) : h.Nullhomotopic := by
  let c : sphere (0 : EuclideanSpace ℝ (Fin r)) 1 :=
    ⟨EuclideanSpace.single ⟨0, Nat.zero_lt_of_lt hmr⟩ 1, by simp⟩
  have hIX : HasCoveringDimLT (I × X) r :=
    (((Homeomorph.prodComm I X).hasCoveringDimLT (m + 1)).mpr (hX.prod_Icc 0 1)).mono hmr
  let A₀ : Set (I × X) := {p | p.1 = 0}; let A₁ : Set (I × X) := {p | p.1 = 1}
  have hA₀ : IsClosed A₀ := isClosed_eq continuous_fst continuous_const
  have hA₁ : IsClosed A₁ := isClosed_eq continuous_fst continuous_const
  let b : I × X → sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := fun p ↦ if p.1 = 0 then h p.2 else c
  have hb₀ : ContinuousOn b A₀ :=
    (h.continuous.comp continuous_snd).continuousOn.congr fun p (hp : p.1 = 0) ↦ by simp [b, hp]
  have hb₁ : ContinuousOn b A₁ :=
    (continuousOn_const (c := c)).congr fun p (hp : p.1 = 1) ↦ by simp [b, hp]
  obtain ⟨H, hH_cont, hH_eq⟩ := hIX.exists_continuous_sphere_extension (hA₀.union hA₁)
    (hb₀.union_of_isClosed hb₁ hA₀ hA₁).domRestrict
  exact ⟨c, ⟨⟨⟨H, hH_cont⟩, fun x ↦ by simpa [b] using hH_eq ⟨(0, x), Or.inl rfl⟩,
    fun x ↦ by simpa [b] using hH_eq ⟨(1, x), Or.inr rfl⟩⟩⟩⟩

/-- Countable-closed-cover nullhomotopy into $S^{r-1}$ on compact pseudometric $X$ ($m < r$). -/
theorem nullhomotopic_sphere_of_countable_isClosed_cover {X ι : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [Countable ι] {F : ι → Set X} (hF_closed : ∀ i, IsClosed (F i))
    (hF_cov : (⋃ i, F i) = univ) {m r : ℕ} (hF_dim : ∀ i, HasCoveringDimLT (F i) m) (hmr : m < r)
    (h : C(X, sphere (0 : EuclideanSpace ℝ (Fin r)) 1)) : h.Nullhomotopic :=
  (hasCoveringDimLT_of_countable_isClosed_cover hF_closed hF_cov hF_dim).nullhomotopic_sphere hmr h

/-- **Borsuk's homotopy extension theorem for spheres**: on any pseudometric space $X$, every
nullhomotopic $f : C(s, S^{r-1})$ on closed $s \subseteq X$ extends continuously to $X$. -/
theorem ContinuousMap.Nullhomotopic.exists_continuous_sphere_extension {X : Type*}
    [PseudoMetricSpace X] {r : ℕ} {s : Set X} (hs : IsClosed s)
    {f : C(s, sphere (0 : EuclideanSpace ℝ (Fin r)) 1)} (hf : f.Nullhomotopic) :
    ∃ F : X → sphere (0 : EuclideanSpace ℝ (Fin r)) 1, Continuous F ∧ ∀ x : s, F x.val = f x := by
  obtain ⟨c, ⟨H'⟩⟩ := hf; let H := H'.symm; let E := EuclideanSpace ℝ (Fin r)
  have := TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin r) ℝ).toHomeomorph
  let ψ : C(I × s, E) := ⟨fun p ↦ (H p).val - c.val, by fun_prop⟩
  obtain ⟨Ψ₀, hΨ₀⟩ := ψ.exists_extension' (.prodMap .id hs.isClosedEmbedding_subtypeVal)
  let G₀ : I × X → E := fun p ↦ c.val + Ψ₀ p - Ψ₀ (0, p.2)
  have hG₀_cont : Continuous G₀ := (continuous_const.add Ψ₀.continuous).sub
    (Ψ₀.continuous.comp (continuous_const.prodMk continuous_snd))
  have hG₀_mem (t : I) (x : s) : G₀ (t, x.val) = (H (t, x)).val := by
    have ht : Ψ₀ (t, x.val) = (H (t, x)).val - c.val := congr_fun hΨ₀ (t, x)
    have h0 : Ψ₀ (0, x.val) = 0 := by simpa [ψ, H.apply_zero] using congr_fun hΨ₀ ((0 : I), x)
    dsimp [G₀]; rw [ht, h0]; abel
  let U : Set (I × X) := {p | 1 / 2 < ‖G₀ p‖}
  have hU_open : IsOpen U := isOpen_lt continuous_const hG₀_cont.norm
  have htube (x : X) (hx : x ∈ s) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ (univ : Set I) ×ˢ V ⊆ U := by
    have hsub : (univ : Set I) ×ˢ ({x} : Set X) ⊆ U := fun ⟨t, x'⟩ ⟨_, hx'⟩ ↦ by
      rw [show x' = x from hx']; change 1 / 2 < ‖G₀ (t, x)‖
      rw [hG₀_mem t ⟨x, hx⟩, norm_eq_of_mem_sphere (H (t, ⟨x, hx⟩))]; norm_num
    obtain ⟨u, v, _, hv_open, hu_univ, hxv, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hU_open hsub
    exact ⟨v, hv_open, hxv rfl, Subset.trans (prod_mono hu_univ Subset.rfl) huv⟩
  choose Vx hVx_open hxVx hVx_sub using htube
  let W : Set X := ⋃ (x : X) (hx : x ∈ s), Vx x hx
  obtain ⟨τ, hτ_zero, hτ_one, hτ_mem⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ hVx_open x hx).isClosed_compl hs
    (disjoint_compl_left_iff_subset.mpr fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hxVx x hx⟩)
  let G : X → E := fun x ↦ G₀ (⟨τ x, hτ_mem x⟩, x)
  have hG_cont := hG₀_cont.comp ((τ.continuous.subtype_mk hτ_mem).prodMk continuous_id)
  have hG_ne (x : X) : G x ≠ 0 := fun hx0 ↦ by
    have hgt : 1 / 2 < ‖G x‖ := by
      by_cases hxW : x ∈ W
      · obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp hxW; exact hVx_sub y hys ⟨mem_univ _, hxy⟩
      · have hτ0 : (⟨τ x, hτ_mem x⟩ : I) = 0 := Subtype.ext (hτ_zero hxW)
        change 1 / 2 < ‖G₀ (⟨τ x, hτ_mem x⟩, x)‖
        rw [hτ0]; dsimp [G₀]; rw [add_sub_cancel_right, norm_eq_of_mem_sphere c]; norm_num
    rw [hx0, norm_zero] at hgt; linarith
  refine ⟨fun x ↦ ⟨‖G x‖⁻¹ • G x, mem_sphere_zero_iff_norm.mpr (norm_inv_norm_smul (hG_ne x))⟩,
    ((hG_cont.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (hG_ne x)).smul hG_cont).subtype_mk _,
    fun x ↦ Subtype.ext ?_⟩
  have hτ1 : (⟨τ x.val, hτ_mem x.val⟩ : I) = 1 := Subtype.ext (hτ_one x.property)
  have hGx : G x.val = (f x).val := by dsimp [G]; rw [hτ1, hG₀_mem 1 x, H.apply_one]
  simp [hGx, norm_eq_of_mem_sphere (f x)]

/-- On pseudometric $X$, any continuous $f : s \to S^{r-1}$ on closed compact $s$ with
`HasCoveringDimLT s m` ($m < r$) extends continuously to $X \to S^{r-1}$. -/
theorem HasCoveringDimLT.exists_continuous_sphere_extension_of_isCompact {X : Type*}
    [PseudoMetricSpace X] {s : Set X} (hs_closed : IsClosed s) (hs_compact : IsCompact s)
    {m r : ℕ} (hs_dim : HasCoveringDimLT s m) (hmr : m < r)
    {f : s → sphere (0 : EuclideanSpace ℝ (Fin r)) 1} (hf : Continuous f) :
    ∃ F : X → sphere (0 : EuclideanSpace ℝ (Fin r)) 1, Continuous F ∧ ∀ x : s, F x.val = f x := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs_compact
  exact (hs_dim.nullhomotopic_sphere hmr ⟨f, hf⟩).exists_continuous_sphere_extension hs_closed
end CompactPseudometricNullhomotopy

section NoRetractionAndSharpness
/-- **Brouwer's no-retraction theorem** (subtype form) on $\overline{B}(0, 1)$. -/
theorem not_exists_continuous_sphere_retraction_closedBall (r : ℕ) :
    ¬ ∃ F : closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 → sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      Continuous F ∧ ∀ x : sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
        F ⟨x.val, sphere_subset_closedBall x.property⟩ = x := by
  rintro ⟨F, hF_cont, hF_id⟩
  let eD : TopCat.disk.{0} r ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 := Homeomorph.ulift
  let eS : TopCat.diskBoundary.{0} r ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin r)) 1 := Homeomorph.ulift
  let ρ : C(TopCat.disk.{0} r, TopCat.diskBoundary.{0} r) :=
    ⟨fun z ↦ eS.symm (F (eD z)), eS.symm.continuous.comp (hF_cont.comp eD.continuous)⟩
  refine (TauCeti.noRetraction_diskBoundary r).false
    ⟨TopCat.diskBoundaryInclusion r, TopCat.ofHom ρ, by
      ext s; exact eS.symm_apply_eq.mpr (hF_id (eS s))⟩

/-- **Brouwer's no-retraction theorem** (`ContinuousOn` form) on $\overline{B}(0, 1)$. -/
theorem not_exists_continuous_retraction_closedBall_sphere (r : ℕ) :
    ¬ ∃ g : EuclideanSpace ℝ (Fin r) → sphere (0 : EuclideanSpace ℝ (Fin r)) 1,
      ContinuousOn g (closedBall 0 1) ∧
          ∀ x : sphere (0 : EuclideanSpace ℝ (Fin r)) 1, g x.val = x :=
  fun ⟨g, hg_cont, hg_id⟩ ↦ not_exists_continuous_sphere_retraction_closedBall r
    ⟨(closedBall 0 1).domRestrict g, hg_cont.domRestrict, hg_id⟩

/-- For every $r \in \mathbb{N}$, the identity map on $S^{r-1}$ is not nullhomotopic. -/
theorem not_nullhomotopic_id_sphere (r : ℕ) :
    ¬ (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin r)) 1)).Nullhomotopic := fun hnull ↦
  let ⟨G, hG⟩ := (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall _).mp hnull
  not_exists_continuous_sphere_retraction_closedBall r ⟨G, G.continuous, hG⟩

/-- $\overline{B}(0, 1) \subseteq \mathbb{R}^r$ satisfies `HasCoveringDimLE` at $r$. -/
theorem hasCoveringDimLE_closedBall_euclideanSpace (r : ℕ) :
    HasCoveringDimLE (closedBall (0 : EuclideanSpace ℝ (Fin r)) 1) r :=
  isClosed_closedBall.hasCoveringDimLE (hasCoveringDimLE_euclideanSpace r)

/-- $\overline{B}(0, 1) \subseteq \mathbb{R}^r$ does not satisfy `HasCoveringDimLT` at $r$. -/
theorem not_hasCoveringDimLT_closedBall_euclideanSpace (r : ℕ) :
    ¬ HasCoveringDimLT (closedBall (0 : EuclideanSpace ℝ (Fin r)) 1) r := fun hdim ↦ by
  let s : Set (closedBall (0 : EuclideanSpace ℝ (Fin r)) 1) :=
    Subtype.val ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin r)) 1
  obtain ⟨F, hF_cont, hF_eq⟩ := hdim.exists_continuous_sphere_extension
    (isClosed_sphere.preimage continuous_subtypeVal) (f := fun x : s ↦ ⟨x.val.val, x.property⟩)
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
  exact not_exists_continuous_sphere_retraction_closedBall r
    ⟨F, hF_cont, fun x ↦ hF_eq ⟨⟨x.val, sphere_subset_closedBall x.property⟩, x.property⟩⟩

/-- Exact Lebesgue covering dimension of $\overline{B}(0, 1) \subseteq \mathbb{R}^r$. -/
@[simp, grind =_] theorem coveringDim_closedBall_euclideanSpace (r : ℕ) :
    coveringDim (closedBall (0 : EuclideanSpace ℝ (Fin r)) 1) = r :=
  coveringDim_eq r (hasCoveringDimLE_closedBall_euclideanSpace r)
    (not_hasCoveringDimLT_closedBall_euclideanSpace r)

private lemma nontrivial_closedBall_fin_one :
    Nontrivial (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩, ⟨EuclideanSpace.single 0 1, by simp⟩, fun h ↦ by
    have h0 := congr_arg (fun z : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ z.val 0) h
    simp at h0⟩⟩

private lemma nontrivial_sphere_fin_one :
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, ⟨-EuclideanSpace.single 0 1, by simp⟩, fun h ↦ by
    have h0 := congr_arg (fun z : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ z.val 0) h
    norm_num at h0⟩⟩

/-- Positive witness on nontrivial $\overline{B}(0, 1) \subseteq \mathbb{R}^1$ into $S^1$. -/
theorem exists_continuous_sphere_extension_closedBall_fin_one_fin_two :
    Nontrivial (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      ∀ (s : Set (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)), IsClosed s →
        ∀ f : s → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Continuous f →
          ∃ F : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 →
              sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Continuous F ∧ ∀ x : s, F x.val = f x :=
  ⟨nontrivial_closedBall_fin_one, fun _ hs _ hf ↦
    (hasCoveringDimLE_closedBall_euclideanSpace 1).exists_continuous_sphere_extension hs hf⟩

/-- Sharpness witness on nontrivial $\overline{B}(0, 1) \subseteq \mathbb{R}^1$ into $S^0$. -/
theorem not_exists_continuous_sphere_retraction_closedBall_fin_one :
    Nontrivial (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      HasCoveringDimLE (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) 1 ∧
      ¬ ∃ F : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        Continuous F ∧ ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          F ⟨x.val, sphere_subset_closedBall x.property⟩ = x :=
  ⟨nontrivial_closedBall_fin_one, hasCoveringDimLE_closedBall_euclideanSpace 1,
    not_exists_continuous_sphere_retraction_closedBall 1⟩

/-- The nontrivial $0$-sphere $S^0 \subseteq \mathbb{R}^1$ satisfies `HasCoveringDimLT S^0 1`. -/
theorem hasCoveringDimLT_sphere_fin_one :
    HasCoveringDimLT (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) 1 := by
  have hmem (x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : x.val 0 ∈ ({1, -1} : Set ℝ) := by
    have h := norm_eq_of_mem_sphere x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs] at h
    exact abs_eq zero_le_one |>.mp h
  have : Finite ({1, -1} : Set ℝ) := ((finite_singleton (-1)).insert 1).to_subtype
  have hinj : Injective (fun x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
      (⟨x.val 0, hmem x⟩ : ({1, -1} : Set ℝ))) := fun _ _ h ↦
    Subtype.ext (PiLp.ext (Fin.forall_fin_one.mpr (Subtype.mk.inj h)))
  have : Finite (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := Finite.of_injective _ hinj
  let _ : DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := Finite.instDiscreteTopology
  exact hasCoveringDimLE_zero_of_discreteTopology _

/-- Positive nullhomotopy witness on nontrivial $S^0$: every map $S^0 \to S^1$ is nullhomotopic. -/
theorem nullhomotopic_sphere_fin_one_fin_two :
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      ∀ h : C(sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        h.Nullhomotopic :=
  ⟨nontrivial_sphere_fin_one, hasCoveringDimLT_sphere_fin_one.nullhomotopic_sphere (by decide)⟩

/-- Sharpness witness for $m < r$: `HasCoveringDimLT S^0 1`, yet $\mathrm{id}_{S^0}$ is not
nullhomotopic. -/
theorem not_nullhomotopic_id_sphere_fin_one :
    Nontrivial (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
      HasCoveringDimLT (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) 1 ∧
      ¬ (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)).Nullhomotopic :=
  ⟨nontrivial_sphere_fin_one, hasCoveringDimLT_sphere_fin_one, not_nullhomotopic_id_sphere 1⟩
end NoRetractionAndSharpness
