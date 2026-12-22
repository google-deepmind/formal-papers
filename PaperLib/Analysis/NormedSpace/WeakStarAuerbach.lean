module

public import PaperLib.Analysis.NormedSpace.Auerbach
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality

/-!
# Krein–Krasnoselskii–Milman Inclination, Day's Weak-* Null Auerbach Systems, and Compact Uniformity

This module develops three foundational results on subspaces, Auerbach biorthogonal systems, and
weak-* null sequences in normed and seminormed spaces:

1. **Krein–Krasnoselskii–Milman inclination lemma**
   (`Submodule.exists_norm_eq_one_and_infDist_eq_one_of_rank_lt`,
   `Submodule.exists_norm_eq_one_and_strongDual_eq_one_of_rank_lt`): whenever `W` and `V` are
   subspaces of a normed space `E` over `ℝ` or `ℂ` with `W` finite-dimensional and
   `Module.rank 𝕜 W < Module.rank 𝕜 V`, there exist a unit vector `e ∈ V` at unit distance from `W`
   and a unit functional `f : StrongDual 𝕜 E` attaining `f e = 1` and vanishing on `W`.
2. **Day's weak-* null Auerbach system**
   (`NormedSpace.exists_isAuerbachSystem_and_tendsto_weakStar_zero`,
   `NormedSpace.not_exists_nat_isAuerbachSystem_of_finiteDimensional`): every infinite-dimensional
   separable normed space over `ℝ` or `ℂ` admits a countable Auerbach system `(eₙ, fₙ)` whose
   dual functionals converge weak-* to `0` (in particular yielding a unit weak-* null sequence and
   almost-biorthogonal systems), whereas finite-dimensional spaces admit no countable Auerbach
   system.
3. **Uniform convergence on compact subsets**
   (`NormedSpace.eventually_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero`,
   `NormedSpace.tendstoUniformlyOn_zero_of_isCompact_of_tendsto_weakStar_zero`,
   `NormedSpace.eventually_sSup_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero`): every
   norm-bounded weak-* null family of continuous linear functionals on a seminormed space over a
   nontrivially normed field converges uniformly to `0` on every compact subset.

## Main declarations

* `Submodule.exists_norm_eq_one_and_infDist_eq_one_of_rank_lt`: unit vector in `V` at unit
  distance from a finite-dimensional subspace `W` of strictly smaller rank.
* `Submodule.exists_norm_eq_one_and_le_norm_sub_of_rank_lt`: lower-bound corollary
  `∀ w ∈ W, 1 ≤ ‖e - w‖`.
* `Submodule.exists_norm_eq_one_and_strongDual_eq_one_of_rank_lt`: unit vector in `V` and unit
  dual functional attaining `1` on `e` and annihilating `W`.
* `NormedSpace.exists_isAuerbachSystem_and_tendsto_weakStar_zero`: Day's construction of a weak-*
  null Auerbach system in any infinite-dimensional separable normed space over `ℝ` or `ℂ`.
* `NormedSpace.tendsto_toWeakDual_zero_iff`: equivalence between pointwise convergence to `0` and
  convergence to `0` in `WeakDual 𝕜 E`.
* `NormedSpace.exists_isAuerbachSystem_and_tendsto_toWeakDual_zero`: `WeakDual 𝕜 E` filter
  restatement of Day's theorem.
* `NormedSpace.exists_almostBiorthogonal_and_tendsto_weakStar_zero`: almost-biorthogonal
  weak-* null system corollary (`‖f m (e n)‖ < ε` for `m ≠ n`).
* `NormedSpace.not_exists_nat_isAuerbachSystem_of_finiteDimensional`: nonexistence of countable
  Auerbach systems in finite-dimensional spaces.
* `NormedSpace.eventually_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero`,
  `NormedSpace.tendstoUniformlyOn_zero_of_isCompact_of_tendsto_weakStar_zero`,
  `NormedSpace.eventually_sSup_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero`: uniform
  convergence of bounded weak-* null families on compact subsets.
* `NormedSpace.eventually_norm_apply_lt_of_isCompact_of_unit_weakStar_zero`,
  `NormedSpace.tendstoUniformlyOn_zero_of_isCompact_of_unit_weakStar_zero`,
  `NormedSpace.eventually_sSup_norm_apply_lt_of_isCompact_of_unit_weakStar_zero`: specializations
  for unit-norm weak-* null families.

## References

* Rubén Medina, Andrés Quilis, *Non-uniformly continuous nearest point maps*, arXiv:2402.04747
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace Submodule

section Inclination

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma exists_finrank_succ_le {W V : Submodule 𝕜 E} [FiniteDimensional 𝕜 W]
    (hdim : Module.rank 𝕜 W < Module.rank 𝕜 V) :
    ∃ V₀ : Submodule 𝕜 E, V₀ ≤ V ∧ FiniteDimensional 𝕜 V₀ ∧
      Module.finrank 𝕜 V₀ = Module.finrank 𝕜 W + 1 := by
  classical
  set m : ℕ := Module.finrank 𝕜 W
  have hm : (m : Cardinal) < Module.rank 𝕜 V := by
    rwa [← Module.finrank_eq_rank 𝕜 W] at hdim
  obtain ⟨vV, hv⟩ := exists_linearIndependent_of_le_rank
    (show ((m + 1 : ℕ) : Cardinal) ≤ Module.rank 𝕜 V by
      rw [Nat.cast_add, Nat.cast_one]
      exact Cardinal.add_one_le_of_lt hm)
  let v : Fin (m + 1) → E := fun i ↦ (vV i).val
  have hv_li : LinearIndependent 𝕜 v := hv.map' V.subtype V.ker_subtype
  refine ⟨Submodule.span 𝕜 (Set.range v),
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (vV i).property),
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v), ?_⟩
  rw [finrank_span_eq_card hv_li, Fintype.card_fin]

/-- **Krein–Krasnoselskii–Milman inclination lemma (distance form)**: if `W` is a
finite-dimensional subspace of a normed space `E` over `ℝ` or `ℂ` and `V` is a subspace with
`Module.rank 𝕜 W < Module.rank 𝕜 V`, then there exists a unit vector `e ∈ V` with
`Metric.infDist e (W : Set E) = 1`. -/
theorem exists_norm_eq_one_and_infDist_eq_one_of_rank_lt {W V : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 W] (hdim : Module.rank 𝕜 W < Module.rank 𝕜 V) :
    ∃ e ∈ V, ‖e‖ = 1 ∧ Metric.infDist e (W : Set E) = 1 := by
  set m : ℕ := Module.finrank 𝕜 W
  obtain ⟨V₀, hV₀_sub, _, hV₀_dim⟩ := exists_finrank_succ_le hdim
  let J : V₀ →L[𝕜] E := V₀.subtypeL
  have hV₀_rank : (m : Cardinal) < Module.rank 𝕜 (⊤ : Submodule 𝕜 V₀) := by
    rw [rank_top, ← Module.finrank_eq_rank, hV₀_dim]
    exact_mod_cast Nat.lt_succ_self m
  have hb : (1 : NNReal) ≤ J.bernsteinNumber m := by
    refine J.le_bernsteinNumber (V := (⊤ : Submodule 𝕜 V₀)) hV₀_rank fun x _ ↦ ?_
    simp [J]
  have hd : J.bernsteinNumber m ≤ J.kolmogorovNumber m :=
    J.bernsteinNumber_le_kolmogorovNumber m
  have hW_rank : Module.rank 𝕜 W ≤ m := by
    rw [← Module.finrank_eq_rank 𝕜 W]
  have hnorm_le : (1 : ℝ) ≤ ‖W.mkQL ∘L J‖ := by
    exact_mod_cast (hb.trans hd).trans (J.kolmogorovNumber_le hW_rank)
  have : ProperSpace V₀ := FiniteDimensional.proper 𝕜 V₀
  have : Nontrivial V₀ := Module.finrank_pos_iff.mp (by rw [hV₀_dim]; exact Nat.succ_pos m)
  have hS_comp : IsCompact (Metric.sphere (0 : V₀) 1) := isCompact_sphere (0 : V₀) 1
  have hS_ne : (Metric.sphere (0 : V₀) 1).Nonempty := by
    obtain ⟨v, hv⟩ := exists_norm_ne_zero V₀
    exact ⟨(algebraMap ℝ 𝕜 ‖v‖⁻¹) • v, mem_sphere_zero_iff_norm.mpr
      (by rw [norm_smul, norm_algebraMap', Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hv])⟩
  let φ : V₀ → ℝ := fun u ↦ ‖(W.mkQL ∘L J) u‖
  have hφ_cont : Continuous φ := (W.mkQL ∘L J).continuous.norm
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hφ_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
  have h_opNorm_le : ‖W.mkQL ∘L J‖ ≤ φ u₀ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun u hu ↦ ?_
    exact hu₀_max (mem_sphere_zero_iff_norm.mpr hu)
  have h_one_le_mkQ : 1 ≤ ‖W.mkQL (J u₀)‖ := hnorm_le.trans h_opNorm_le
  refine ⟨J u₀, hV₀_sub u₀.property, ?_, ?_⟩
  · simpa [J] using hu₀_norm
  · refine le_antisymm ?_ ?_
    · calc Metric.infDist (J u₀) (W : Set E)
          ≤ dist (J u₀) 0 := Metric.infDist_le_dist_of_mem W.zero_mem
        _ = ‖J u₀‖ := dist_zero_right (J u₀)
        _ = 1 := by simpa [J] using hu₀_norm
    · rwa [← W.norm_mkQL_apply]

/-- Corollary of the Krein–Krasnoselskii–Milman inclination lemma: under
`Module.rank 𝕜 W < Module.rank 𝕜 V` with finite-dimensional `W`, there exists a unit vector
`e ∈ V` satisfying `1 ≤ ‖e - w‖` for every `w ∈ W`. -/
theorem exists_norm_eq_one_and_le_norm_sub_of_rank_lt {W V : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 W] (hdim : Module.rank 𝕜 W < Module.rank 𝕜 V) :
    ∃ e ∈ V, ‖e‖ = 1 ∧ ∀ w ∈ W, 1 ≤ ‖e - w‖ := by
  obtain ⟨e, heV, he_norm, he_dist⟩ := exists_norm_eq_one_and_infDist_eq_one_of_rank_lt hdim
  refine ⟨e, heV, he_norm, fun w hw ↦ ?_⟩
  rw [← dist_eq_norm, ← he_dist]
  exact Metric.infDist_le_dist_of_mem hw

/-- **Krein–Krasnoselskii–Milman inclination lemma (dual functional form)**: if `W` is a
finite-dimensional subspace of a normed space `E` over `ℝ` or `ℂ` and `V` is a subspace with
`Module.rank 𝕜 W < Module.rank 𝕜 V`, then there exist `e ∈ V` and `f : StrongDual 𝕜 E` with
`‖e‖ = 1`, `‖f‖ = 1`, `f e = 1`, and `f w = 0` for all `w ∈ W`. -/
theorem exists_norm_eq_one_and_strongDual_eq_one_of_rank_lt {W V : Submodule 𝕜 E}
    [FiniteDimensional 𝕜 W] (hdim : Module.rank 𝕜 W < Module.rank 𝕜 V) :
    ∃ e ∈ V, ∃ f : StrongDual 𝕜 E, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ f e = 1 ∧ ∀ w ∈ W, f w = 0 := by
  obtain ⟨e, heV, he_norm, he_dist⟩ := exists_norm_eq_one_and_infDist_eq_one_of_rank_lt hdim
  have hmkQ_norm : ‖W.mkQL e‖ = 1 := by
    rw [W.norm_mkQL_apply, he_dist]
  obtain ⟨g, hg_norm, hg_apply⟩ :=
    exists_dual_vector 𝕜 (W.mkQL e) (by rw [hmkQ_norm]; exact one_ne_zero)
  let f : StrongDual 𝕜 E := g.comp W.mkQL
  refine ⟨e, heV, f, he_norm, ?_, ?_, ?_⟩
  · simpa [f] using hg_norm
  · change g (W.mkQL e) = 1
    rw [hg_apply, hmkQ_norm]
    simp
  · intro w hw
    change g (W.mkQL w) = 0
    have h0 : W.mkQL w = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hw
    rw [h0, map_zero]

end Inclination

end Submodule

namespace NormedSpace

section DayWeakStarNull

private lemma not_finiteDimensional_iInf_ker {𝕜 : Type*} {E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) {n : ℕ}
    (f : Fin n → E →ₗ[𝕜] 𝕜) :
    ¬ FiniteDimensional 𝕜 ↥(⨅ j : Fin n, LinearMap.ker (f j) : Submodule 𝕜 E) := by
  intro hfin
  set V : Submodule 𝕜 E := ⨅ j : Fin n, LinearMap.ker (f j)
  have : FiniteDimensional 𝕜 V := hfin
  let Φ : E →ₗ[𝕜] (Fin n → 𝕜) := LinearMap.pi f
  have hker : LinearMap.ker Φ = V := by
    ext x
    simp [V, Φ, LinearMap.mem_ker, funext_iff]
  have hrankQ : Module.rank 𝕜 (E ⧸ V) < Cardinal.aleph0 := by
    rw [← hker]
    have hle := Φ.quotKerEquivRange.lift_rank_eq.le.trans
      (Cardinal.lift_le.mpr (Submodule.rank_le (LinearMap.range Φ)))
    have hlt := hle.trans_lt (Cardinal.lift_lt.mpr (Module.rank_lt_aleph0 𝕜 (Fin n → 𝕜)))
    exact Cardinal.lift_lt.mp (hlt.trans_eq (by simp))
  have hrankV : Module.rank 𝕜 V < Cardinal.aleph0 := Module.rank_lt_aleph0 𝕜 V
  have hrankE : Module.rank 𝕜 E < Cardinal.aleph0 := by
    rw [← Submodule.rank_quotient_add_rank V]
    exact Cardinal.add_lt_aleph0 hrankQ hrankV
  exact hinf (Module.rank_lt_aleph0_iff.mp hrankE)

private noncomputable def dayExtend {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) (d : ℕ → E) (n : ℕ)
    (prev :
      { p : (Fin n → E) × (Fin n → StrongDual 𝕜 E) //
        (∀ j, ‖p.1 j‖ = 1) ∧ (∀ j, ‖p.2 j‖ = 1) ∧
        (∀ i j, p.2 i (p.1 j) = if i = j then 1 else 0) ∧
        (∀ j k : Fin n, k.val < j.val → p.2 j (d k.val) = 0) }) :
    { p : (Fin (n + 1) → E) × (Fin (n + 1) → StrongDual 𝕜 E) //
      (∀ j, ‖p.1 j‖ = 1) ∧ (∀ j, ‖p.2 j‖ = 1) ∧
      (∀ i j, p.2 i (p.1 j) = if i = j then 1 else 0) ∧
      (∀ j k : Fin (n + 1), k.val < j.val → p.2 j (d k.val) = 0) } := by
  classical
  let ePrev := prev.val.1
  let fPrev := prev.val.2
  have hePrev := prev.property.1
  have hfPrev := prev.property.2.1
  have hbioPrev := prev.property.2.2.1
  have hdPrev := prev.property.2.2.2
  let V : Submodule 𝕜 E := ⨅ j : Fin n, LinearMap.ker (fPrev j : E →ₗ[𝕜] 𝕜)
  let W : Submodule 𝕜 E :=
    Submodule.span 𝕜 (Set.range ePrev ∪ Set.range (fun k : Fin n ↦ d k.val))
  have hW_fin : FiniteDimensional 𝕜 W :=
    FiniteDimensional.span_of_finite 𝕜
      ((Set.finite_range ePrev).union (Set.finite_range _))
  have hV_not_fin : ¬ FiniteDimensional 𝕜 V :=
    not_finiteDimensional_iInf_ker hinf (fun j ↦ (fPrev j : E →ₗ[𝕜] 𝕜))
  have hdim : Module.rank 𝕜 W < Module.rank 𝕜 V := by
    refine (Module.rank_lt_aleph0 𝕜 W).trans_le ?_
    by_contra! hlt
    exact hV_not_fin (Module.rank_lt_aleph0_iff.mp hlt)
  have hex := Submodule.exists_norm_eq_one_and_strongDual_eq_one_of_rank_lt hdim
  let eNew : E := Classical.choose hex
  have heNew_spec := Classical.choose_spec hex
  have heNew_mem : eNew ∈ V := heNew_spec.1
  let fNew : StrongDual 𝕜 E := Classical.choose heNew_spec.2
  have hfNew_spec := Classical.choose_spec heNew_spec.2
  have heNew_norm : ‖eNew‖ = 1 := hfNew_spec.1
  have hfNew_norm : ‖fNew‖ = 1 := hfNew_spec.2.1
  have hfNew_eNew : fNew eNew = 1 := hfNew_spec.2.2.1
  have hfNew_W : ∀ w ∈ W, fNew w = 0 := hfNew_spec.2.2.2
  refine ⟨(Fin.snoc ePrev eNew, Fin.snoc fPrev fNew), ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa using heNew_norm
    · intro j'
      simpa using hePrev j'
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa using hfNew_norm
    · intro j'
      simpa using hfPrev j'
  · intro i j
    refine Fin.lastCases ?_ ?_ i
    · refine Fin.lastCases ?_ ?_ j
      · simpa using hfNew_eNew
      · intro j'
        have hmem : ePrev j' ∈ W :=
          Submodule.subset_span (Or.inl ⟨j', rfl⟩)
        simpa [(Fin.castSucc_ne_last j').symm] using hfNew_W (ePrev j') hmem
    · intro i'
      refine Fin.lastCases ?_ ?_ j
      · have hker : eNew ∈ LinearMap.ker (fPrev i' : E →ₗ[𝕜] 𝕜) :=
          (Submodule.mem_iInf _).mp heNew_mem i'
        simpa [Fin.castSucc_ne_last] using LinearMap.mem_ker.mp hker
      · intro j'
        simpa [Fin.castSucc_inj] using hbioPrev i' j'
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · intro k hk_lt
      have hk_n : k.val < n := by simpa using hk_lt
      let k' : Fin n := ⟨k.val, hk_n⟩
      have hmem : d k'.val ∈ W := Submodule.subset_span (Or.inr ⟨k', rfl⟩)
      simpa using hfNew_W (d k'.val) hmem
    · intro j' k hk_lt
      have hk_n : k.val < n := hk_lt.trans j'.isLt
      let k' : Fin n := ⟨k.val, hk_n⟩
      simpa using hdPrev j' k' hk_lt

private noncomputable def dayPrefix {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) (d : ℕ → E) :
    (n : ℕ) →
      { p : (Fin n → E) × (Fin n → StrongDual 𝕜 E) //
        (∀ j, ‖p.1 j‖ = 1) ∧ (∀ j, ‖p.2 j‖ = 1) ∧
        (∀ i j, p.2 i (p.1 j) = if i = j then 1 else 0) ∧
        (∀ j k : Fin n, k.val < j.val → p.2 j (d k.val) = 0) }
  | 0 => ⟨(Fin.elim0, Fin.elim0), fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun i ↦ i.elim0, fun j ↦ j.elim0⟩
  | n + 1 => dayExtend hinf d n (dayPrefix hinf d n)

private lemma dayPrefix_fst_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) (d : ℕ → E) :
    ∀ (n m : ℕ) (hm : m < n),
      (dayPrefix hinf d n).val.1 ⟨m, hm⟩ =
        (dayPrefix hinf d (m + 1)).val.1 (Fin.last m)
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, m, hm => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · have hcast : (⟨m, hm⟩ : Fin (n + 1)) = (⟨m, hlt⟩ : Fin n).castSucc := rfl
        rw [hcast]
        change (dayExtend hinf d n (dayPrefix hinf d n)).val.1 (Fin.castSucc ⟨m, hlt⟩) = _
        dsimp only [dayExtend]
        rw [Fin.snoc_castSucc]
        exact dayPrefix_fst_eq hinf d n m hlt
      · rfl

private lemma dayPrefix_snd_eq {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (hinf : ¬ FiniteDimensional 𝕜 E) (d : ℕ → E) :
    ∀ (n m : ℕ) (hm : m < n),
      (dayPrefix hinf d n).val.2 ⟨m, hm⟩ =
        (dayPrefix hinf d (m + 1)).val.2 (Fin.last m)
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, m, hm => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · have hcast : (⟨m, hm⟩ : Fin (n + 1)) = (⟨m, hlt⟩ : Fin n).castSucc := rfl
        rw [hcast]
        change (dayExtend hinf d n (dayPrefix hinf d n)).val.2 (Fin.castSucc ⟨m, hlt⟩) = _
        dsimp only [dayExtend]
        rw [Fin.snoc_castSucc]
        exact dayPrefix_snd_eq hinf d n m hlt
      · rfl

/-- **Day's weak-* null Auerbach system**: every infinite-dimensional separable normed space `E`
over `ℝ` or `ℂ` admits sequences `e : ℕ → E` and `f : ℕ → StrongDual 𝕜 E` forming an Auerbach
system such that `f n x → 0` as `n → ∞` for every `x : E`. -/
theorem exists_isAuerbachSystem_and_tendsto_weakStar_zero (𝕜 : Type*) {E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace.SeparableSpace E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (e : ℕ → E) (f : ℕ → StrongDual 𝕜 E),
      IsAuerbachSystem 𝕜 e f ∧ ∀ x : E, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let e : ℕ → E := fun n ↦ (dayPrefix hinf d (n + 1)).val.1 (Fin.last n)
  let f : ℕ → StrongDual 𝕜 E := fun n ↦ (dayPrefix hinf d (n + 1)).val.2 (Fin.last n)
  refine ⟨e, f, isAuerbachSystem_def.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n
    exact (dayPrefix hinf d (n + 1)).property.1 (Fin.last n)
  · intro n
    exact (dayPrefix hinf d (n + 1)).property.2.1 (Fin.last n)
  · intro i j
    set N := max i j + 1
    have hi : i < N := Nat.lt_succ_of_le (le_max_left i j)
    have hj : j < N := Nat.lt_succ_of_le (le_max_right i j)
    have heq := (dayPrefix hinf d N).property.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩
    rw [dayPrefix_snd_eq hinf d N i hi, dayPrefix_fst_eq hinf d N j hj] at heq
    simpa [Fin.ext_iff] using heq
  · intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hx_mem : x ∈ closure (Set.range d) := hd.closure_eq.symm ▸ Set.mem_univ x
    obtain ⟨_, ⟨k, rfl⟩, hxk⟩ := Metric.mem_closure_iff.mp hx_mem ε hε
    refine ⟨k + 1, fun n hn ↦ ?_⟩
    have hkn : k < n := hn
    have hfn_dk : f n (d k) = 0 := by
      have hprop := (dayPrefix hinf d (n + 1)).property.2.2.2 (Fin.last n)
        ⟨k, Nat.lt_succ_of_lt hkn⟩ hkn
      exact hprop
    have hfn_norm : ‖f n‖ = 1 := (dayPrefix hinf d (n + 1)).property.2.1 (Fin.last n)
    rw [dist_zero_right]
    calc ‖f n x‖
        = ‖f n (x - d k)‖ := by rw [map_sub, hfn_dk, sub_zero]
      _ ≤ ‖f n‖ * ‖x - d k‖ := (f n).le_opNorm (x - d k)
      _ = ‖x - d k‖ := by rw [hfn_norm, one_mul]
      _ < ε := by simpa [dist_eq_norm] using hxk

/-- A family of continuous linear functionals converges to `0` in `WeakDual 𝕜 E` along a filter
if and only if it converges pointwise to `0` at every vector `x : E`. -/
theorem tendsto_toWeakDual_zero_iff {𝕜 E α : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {l : Filter α} {f : α → StrongDual 𝕜 E} :
    Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) l (𝓝 0) ↔
      ∀ x : E, Filter.Tendsto (fun n ↦ f n x) l (𝓝 0) := by
  exact WeakDual.tendsto_iff_forall_eval_tendsto

/-- `WeakDual 𝕜 E` filter restatement of Day's theorem: every infinite-dimensional separable
normed space `E` over `ℝ` or `ℂ` admits an Auerbach system `(eₙ, fₙ)` with
`StrongDual.toWeakDual (f n) → 0` in `WeakDual 𝕜 E`. -/
theorem exists_isAuerbachSystem_and_tendsto_toWeakDual_zero (𝕜 : Type*) {E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace.SeparableSpace E] (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (e : ℕ → E) (f : ℕ → StrongDual 𝕜 E),
      IsAuerbachSystem 𝕜 e f ∧
        Filter.Tendsto (fun n ↦ StrongDual.toWeakDual (f n)) Filter.atTop (𝓝 0) := by
  obtain ⟨e, f, hA, htend⟩ := exists_isAuerbachSystem_and_tendsto_weakStar_zero 𝕜 hinf
  exact ⟨e, f, hA, tendsto_toWeakDual_zero_iff.mpr htend⟩

/-- Almost-biorthogonal weak-* null corollary of Day's theorem: every infinite-dimensional
separable normed space `E` over `ℝ` or `ℂ` admits unit sequences `(eₙ, fₙ)` with `fₙ(eₙ) = 1`,
`‖fₘ(eₙ)‖ < ε` whenever `m ≠ n`, and `fₙ → 0` weak-*. -/
theorem exists_almostBiorthogonal_and_tendsto_weakStar_zero (𝕜 : Type*) {E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace.SeparableSpace E] (hinf : ¬ FiniteDimensional 𝕜 E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : ℕ → E) (f : ℕ → StrongDual 𝕜 E),
      (∀ n, ‖e n‖ = 1) ∧ (∀ n, ‖f n‖ = 1) ∧ (∀ n, f n (e n) = 1) ∧
        (∀ ⦃m n⦄, m ≠ n → ‖f m (e n)‖ < ε) ∧
        ∀ x : E, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 0) := by
  obtain ⟨e, f, hA, htend⟩ := exists_isAuerbachSystem_and_tendsto_weakStar_zero 𝕜 hinf
  refine ⟨e, f, hA.norm_vec, hA.norm_dual, hA.apply_self, fun m n hmn ↦ ?_, htend⟩
  rw [hA.apply_ne hmn, norm_zero]
  exact hε

/-- **Converse to Day's theorem**: no finite-dimensional seminormed space over a nontrivially
normed field admits a countable Auerbach system indexed by `ℕ`. -/
theorem not_exists_nat_isAuerbachSystem_of_finiteDimensional (𝕜 : Type*) {E : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] :
    ¬ ∃ (e : ℕ → E) (f : ℕ → StrongDual 𝕜 E), IsAuerbachSystem 𝕜 e f := by
  rintro ⟨e, f, hA⟩
  have hli : LinearIndependent 𝕜 e := hA.linearIndependent
  have hle := hli.cardinal_lift_le_rank
  rw [Cardinal.mk_nat, Cardinal.lift_aleph0] at hle
  have hlt := Cardinal.lift_lt.mpr (Module.rank_lt_aleph0 𝕜 E)
  rw [Cardinal.lift_aleph0] at hlt
  exact (hle.trans_lt hlt).false

end DayWeakStarNull

section WeakStarCompactUniform

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Uniform convergence of bounded weak-* null sequences on compact subsets**: if
`f : ℕ → StrongDual 𝕜 E` is norm-bounded and `f n x → 0` for every `x : E`, then on every
compact subset `K ⊆ E`, `‖f n x‖ < ε` eventually uniformly for all `x ∈ K`. -/
theorem eventually_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero
    {f : ℕ → StrongDual 𝕜 E} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_tend : ∀ x : E, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ x ∈ K, ‖f n x‖ < ε := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hf_bdd
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hM : ∀ n, ‖f n‖ ≤ M := fun n ↦ (hC (f n) ⟨n, rfl⟩).trans (le_max_left C 1)
  set r : ℝ := ε / (2 * M)
  have hr : 0 < r := div_pos hε (mul_pos two_pos hM_pos)
  obtain ⟨t, hcov⟩ := hK.elim_finite_subcover (fun z : E ↦ Metric.ball z r)
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  have ht_ev : ∀ᶠ n in Filter.atTop, ∀ z ∈ t, ‖f n z‖ < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro z _
    exact ((hf_tend z).eventually (Metric.ball_mem_nhds 0 (half_pos hε))).mono fun n hn ↦ by
      simpa [mem_ball_zero_iff] using hn
  refine ht_ev.mono fun n hn x hx ↦ ?_
  obtain ⟨z, hz_mem, hxz⟩ := Set.mem_iUnion₂.mp (hcov hx)
  have hxz_norm : ‖x - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hxz
  calc ‖f n x‖
      = ‖f n (x - z) + f n z‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖f n (x - z)‖ + ‖f n z‖ := norm_add_le _ _
    _ ≤ ‖f n‖ * ‖x - z‖ + ‖f n z‖ := add_le_add ((f n).le_opNorm _) le_rfl
    _ ≤ M * ‖x - z‖ + ‖f n z‖ := add_le_add (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))
        le_rfl
    _ < M * r + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hxz_norm hM_pos) (hn z hz_mem)
    _ = ε := by
        dsimp [r]
        field_simp
        ring

/-- **Uniform convergence on compact subsets (`TendstoUniformlyOn` form)**: a norm-bounded
weak-* null sequence `f : ℕ → StrongDual 𝕜 E` converges uniformly to `0` on every compact subset
`K ⊆ E`. -/
theorem tendstoUniformlyOn_zero_of_isCompact_of_tendsto_weakStar_zero
    {f : ℕ → StrongDual 𝕜 E} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_tend : ∀ x : E, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ f n x) 0 Filter.atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine (eventually_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero
    hf_bdd hf_tend hK hε).mono fun n hn x hx ↦ ?_
  simpa [dist_zero_left] using hn x hx

/-- **Uniform convergence on compact subsets (supremum form)**: under the hypotheses of
`NormedSpace.eventually_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero`, the supremum
`sSup ((fun x ↦ ‖f n x‖) '' K)` is eventually strictly less than `ε` (including when `K = ∅`). -/
theorem eventually_sSup_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero
    {f : ℕ → StrongDual 𝕜 E} (hf_bdd : Bornology.IsBounded (Set.range f))
    (hf_tend : ∀ x : E, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, sSup ((fun x ↦ ‖f n x‖) '' K) < ε := by
  have hev := eventually_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero
    hf_bdd hf_tend hK (half_pos hε)
  refine hev.mono fun n hn ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simpa using hε
  · refine (csSup_le (hKne.image _) ?_).trans_lt (half_lt_self hε)
    rintro _ ⟨x, hx, rfl⟩
    exact (hn x hx).le

/-- Specialization of `NormedSpace.eventually_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero`
for unit-norm functionals (`∀ n, ‖f n‖ = 1`). -/
theorem eventually_norm_apply_lt_of_isCompact_of_unit_weakStar_zero
    {f : ℕ → StrongDual 𝕜 E} (hf_norm : ∀ n, ‖f n‖ = 1)
    (hf_tend : ∀ x : E, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ x ∈ K, ‖f n x‖ < ε :=
  eventually_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero
    (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact (hf_norm n).le⟩)
    hf_tend hK hε

/-- Specialization of `NormedSpace.tendstoUniformlyOn_zero_of_isCompact_of_tendsto_weakStar_zero`
for unit-norm functionals (`∀ n, ‖f n‖ = 1`). -/
theorem tendstoUniformlyOn_zero_of_isCompact_of_unit_weakStar_zero
    {f : ℕ → StrongDual 𝕜 E} (hf_norm : ∀ n, ‖f n‖ = 1)
    (hf_tend : ∀ x : E, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x ↦ f n x) 0 Filter.atTop K :=
  tendstoUniformlyOn_zero_of_isCompact_of_tendsto_weakStar_zero
    (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact (hf_norm n).le⟩)
    hf_tend hK

/-- Specialization of
`NormedSpace.eventually_sSup_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero` for unit-norm
functionals (`∀ n, ‖f n‖ = 1`). -/
theorem eventually_sSup_norm_apply_lt_of_isCompact_of_unit_weakStar_zero
    {f : ℕ → StrongDual 𝕜 E} (hf_norm : ∀ n, ‖f n‖ = 1)
    (hf_tend : ∀ x : E, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, sSup ((fun x ↦ ‖f n x‖) '' K) < ε :=
  eventually_sSup_norm_apply_lt_of_isCompact_of_tendsto_weakStar_zero
    (isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨n, rfl⟩; exact (hf_norm n).le⟩)
    hf_tend hK hε

end WeakStarCompactUniform

end NormedSpace
