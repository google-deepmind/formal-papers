module

public import PaperLib.Dynamics.IntervalMap.AffineCantorSet

/-!
# Cantor-Tree Gap Lower Bounds for Hausdorff Dimension

Variable-branching uniform product probability measures on
$\prod_{k : \mathbb{N}} \mathrm{Fin}(m_k)$ via `Measure.infinitePi`, prefix-cylinder APIs, and
Hausdorff dimension lower bounds for nested closed-interval Cantor trees in $\mathbb{R}$ separated
by antitone positive sibling gaps $\varepsilon_k > 0$.

For $m_k \ge 2$, nested closed intervals $[a_k(\omega), b_k(\omega)] \subseteq \mathbb{R}$
depending only on $(\omega_0, \dots, \omega_{k - 1})$, and antitone positive sibling gaps
$\varepsilon_k$, root-interval packing forces
$\bigl(\prod_{j = 0}^k m_j\bigr)\varepsilon_k \le 2(b_0 - a_0)$, whence $m_k \varepsilon_k \to 0$
and $\varepsilon_k \to 0$. Pushing the uniform branching measure forward along the measurable limit
map $\omega \mapsto \sup_k a_k(\omega)$ and applying the Mass Distribution Principle yields
$$
  \liminf_{k \to \infty}
    \frac{\log(m_0 \cdots m_{k - 1})}{-\log(m_k \varepsilon_k)}
    \le \dim_{\mathrm{H}}\!\left(\bigcap_{k = 0}^{\infty} E_k\right)
$$
in $0$-indexed (`Finset.range k`), $1$-indexed (`Finset.Ico 1 k` / shifted), and
$\mathbb{R}_{\ge 0}^\infty$-valued forms, with a middle-third Cantor witness achieving
$\log 2 / \log 3$.

## Main declarations

- `MeasureTheory.uniformBranchMeasure`, `MeasureTheory.prefixCylinder`,
  `MeasureTheory.uniformBranchMeasure_prefixCylinder`,
  `MeasureTheory.uniformBranchMeasure_singleton`
- `MeasureTheory.cantorTreeLimit`, `MeasureTheory.measurable_cantorTreeLimit`,
  `MeasureTheory.gap_le_abs_sub_cantorTreeLimit`
- `MeasureTheory.prod_mul_gap_le_two_mul_diam_zero`, `MeasureTheory.tendsto_mul_gap_zero`,
  `MeasureTheory.tendsto_gap_zero`
- `MeasureTheory.ofReal_le_dimH_of_cantor_tree_gaps`,
  `MeasureTheory.ofReal_le_dimH_iInter_of_cantor_tree_gaps`
- `MeasureTheory.ofReal_le_dimH_of_lt_liminf_cantor_tree_gaps`,
  `MeasureTheory.liminf_le_dimH_of_cantor_tree_gaps`,
  `MeasureTheory.liminf_le_dimH_iInter_of_cantor_tree_gaps`,
  `MeasureTheory.ennreal_liminf_le_dimH_iInter_of_cantor_tree_gaps`
- `MeasureTheory.liminf_cantor_gap_ratio_Ico_eq_range`,
  `MeasureTheory.liminf_le_dimH_iInter_of_cantor_tree_gaps_succ`,
  `MeasureTheory.liminf_Ico_le_dimH_iInter_of_cantor_tree_gaps_succ`
- `MeasureTheory.le_dimH_middleThirdCantor_of_cantor_gap`
-/

@[expose] public section

namespace MeasureTheory

open Filter Set
open scoped ENNReal NNReal Topology

section UniformBranchMeasure

/-- The variable-branching uniform product probability measure on
$\prod_{k : \mathbb{N}} \mathrm{Fin}(m_k)$, constructed as the infinite product of uniform
`PMF.ofFintype` probability measures on each factor $\mathrm{Fin}(m_k)$ ($m_k > 0$). -/
noncomputable def uniformBranchMeasure (m : ℕ → ℕ) (hm : ∀ k, 0 < m k) :
    Measure (∀ k : ℕ, Fin (m k)) :=
  Measure.infinitePi fun k : ℕ ↦
    (PMF.ofFintype (fun _ : Fin (m k) ↦ (m k : ℝ≥0∞)⁻¹) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (hm k).ne')
        (ENNReal.natCast_ne_top (m k)))).toMeasure

/-- Explicit unfolding equation for `MeasureTheory.uniformBranchMeasure`. -/
lemma uniformBranchMeasure_def (m : ℕ → ℕ) (hm : ∀ k, 0 < m k) :
    uniformBranchMeasure m hm =
      Measure.infinitePi fun k : ℕ ↦
        (PMF.ofFintype (fun _ : Fin (m k) ↦ (m k : ℝ≥0∞)⁻¹) (by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (hm k).ne')
            (ENNReal.natCast_ne_top (m k)))).toMeasure := rfl

/-- The variable-branching product measure `MeasureTheory.uniformBranchMeasure` is a probability
measure on $\prod_{k : \mathbb{N}} \mathrm{Fin}(m_k)$. -/
instance instIsProbabilityMeasureUniformBranchMeasure (m : ℕ → ℕ) (hm : ∀ k, 0 < m k) :
    IsProbabilityMeasure (uniformBranchMeasure m hm) := by
  rw [uniformBranchMeasure_def]; infer_instance

variable {m : ℕ → ℕ}

/-- The length-$k$ prefix cylinder around $\omega \in \prod_{i : \mathbb{N}} \mathrm{Fin}(m_i)$,
consisting of all paths agreeing with $\omega$ on coordinates $j < k$. -/
def prefixCylinder (k : ℕ) (ω : ∀ i : ℕ, Fin (m i)) : Set (∀ i : ℕ, Fin (m i)) :=
  {η | ∀ j < k, η j = ω j}

/-- Explicit unfolding equation for `MeasureTheory.prefixCylinder`. -/
lemma prefixCylinder_def (k : ℕ) (ω : ∀ i : ℕ, Fin (m i)) :
    prefixCylinder k ω = {η | ∀ j < k, η j = ω j} := rfl

/-- Membership characterization of `MeasureTheory.prefixCylinder`. -/
@[simp, grind =]
lemma mem_prefixCylinder_iff {k : ℕ} {ω η : ∀ i : ℕ, Fin (m i)} :
    η ∈ prefixCylinder k ω ↔ ∀ j < k, η j = ω j := Iff.rfl

/-- The length-$0$ prefix cylinder is the entire product space. -/
@[simp]
lemma prefixCylinder_zero (ω : ∀ i : ℕ, Fin (m i)) : prefixCylinder 0 ω = Set.univ := by
  ext η; simp

/-- Every path belongs to its own length-$k$ prefix cylinder. -/
lemma self_mem_prefixCylinder (k : ℕ) (ω : ∀ i : ℕ, Fin (m i)) : ω ∈ prefixCylinder k ω :=
  fun _ _ ↦ rfl

/-- Representation of `MeasureTheory.prefixCylinder` as a `Set.pi` cylinder over
`Finset.range k`. -/
lemma prefixCylinder_eq_pi (k : ℕ) (ω : ∀ i : ℕ, Fin (m i)) :
    prefixCylinder k ω = (Finset.range k : Set ℕ).pi fun j ↦ ({ω j} : Set (Fin (m j))) := by
  ext η; simp [prefixCylinder_def]

/-- Every prefix cylinder is measurable in the product $\sigma$-algebra. -/
lemma measurableSet_prefixCylinder (k : ℕ) (ω : ∀ i : ℕ, Fin (m i)) :
    MeasurableSet (prefixCylinder k ω) := by
  rw [prefixCylinder_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun j _ ↦ MeasurableSet.singleton (ω j)

/-- Two paths with identical length-$k$ prefixes determine the same prefix cylinder. -/
lemma prefixCylinder_congr {k : ℕ} {ω ω' : ∀ i : ℕ, Fin (m i)} (h : ∀ j < k, ω j = ω' j) :
    prefixCylinder k ω = prefixCylinder k ω' := by
  ext η; simp only [mem_prefixCylinder_iff]
  exact ⟨fun hη j hj ↦ (hη j hj).trans (h j hj), fun hη j hj ↦ (hη j hj).trans (h j hj).symm⟩

/-- Prefix cylinders are nested: length $k + 1$ is contained in length $k$. -/
lemma prefixCylinder_succ_subset (k : ℕ) (ω : ∀ i : ℕ, Fin (m i)) :
    prefixCylinder (k + 1) ω ⊆ prefixCylinder k ω :=
  fun _ hη j hj ↦ hη j (Nat.lt_succ_of_lt hj)

private lemma ennreal_prod_inv_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : (∏ i ∈ s, (f i : ℝ≥0∞)⁻¹) = (∏ i ∈ s, (f i : ℝ≥0∞))⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pos := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr ha_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top (f a)))]

private lemma two_pow_le_prod_range_nat (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    2 ^ k ≤ ∏ j ∈ Finset.range k, m j := by
  simpa using Finset.prod_le_prod fun j (_ : j ∈ Finset.range k) ↦ hm j

/-- Under `MeasureTheory.uniformBranchMeasure`, the cylinder fixing coordinates on a finite set
$s \subseteq \mathbb{N}$ has measure $\bigl(\prod_{j \in s} m_j\bigr)^{-1}$. -/
lemma uniformBranchMeasure_pi_finset_singleton (hm : ∀ k, 0 < m k)
    (s : Finset ℕ) (ω : ∀ i : ℕ, Fin (m i)) :
    uniformBranchMeasure m hm ((s : Set ℕ).pi fun j ↦ ({ω j} : Set (Fin (m j)))) =
      (∏ j ∈ s, (m j : ℝ≥0∞))⁻¹ := by
  rw [uniformBranchMeasure_def, Measure.infinitePi_pi _ (fun j _ ↦ MeasurableSet.singleton (ω j))]
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), PMF.ofFintype_apply]
  exact ennreal_prod_inv_nat s m fun j _ ↦ hm j

/-- Under `MeasureTheory.uniformBranchMeasure`, the length-$k$ prefix cylinder around any path
$\omega$ has measure $\bigl(\prod_{j < k} m_j\bigr)^{-1}$. -/
@[simp]
lemma uniformBranchMeasure_prefixCylinder (hm : ∀ k, 0 < m k) (k : ℕ)
    (ω : ∀ i : ℕ, Fin (m i)) :
    uniformBranchMeasure m hm (prefixCylinder k ω) = (∏ j ∈ Finset.range k, (m j : ℝ≥0∞))⁻¹ := by
  rw [prefixCylinder_eq_pi]
  exact uniformBranchMeasure_pi_finset_singleton hm (Finset.range k) ω

/-- If every branching number satisfies $m_k \ge 2$, every singleton path has measure $0$ under
`MeasureTheory.uniformBranchMeasure`. -/
lemma uniformBranchMeasure_singleton (hm : ∀ k, 2 ≤ m k) (ω : ∀ i : ℕ, Fin (m i)) :
    uniformBranchMeasure m (fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)) {ω} = 0 := by
  let hm' : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)
  have hle : ∀ k : ℕ, uniformBranchMeasure m hm' {ω} ≤ ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
    have hpow : (2 : ℝ≥0∞) ^ k ≤ ∏ j ∈ Finset.range k, (m j : ℝ≥0∞) := by
      exact_mod_cast two_pow_le_prod_range_nat hm k
    calc
      uniformBranchMeasure m hm' {ω} ≤ uniformBranchMeasure m hm' (prefixCylinder k ω) :=
        measure_mono (Set.singleton_subset_iff.mpr (self_mem_prefixCylinder k ω))
      _ = (∏ j ∈ Finset.range k, (m j : ℝ≥0∞))⁻¹ := uniformBranchMeasure_prefixCylinder hm' k ω
      _ ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := ENNReal.inv_le_inv.mpr hpow
      _ = ((2 : ℝ≥0∞)⁻¹) ^ k := by rw [ENNReal.inv_pow]
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [ENNReal.inv_lt_one]; norm_num))
    (Eventually.of_forall hle))

end UniformBranchMeasure

section PrivateHelpers

private lemma card_sub_one_mul_le_of_pairwise_abs_sub_ge {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {δ D : ℝ} (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |g i - g j|)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, |g i - g j| ≤ D) (hs : s.Nonempty) :
    ((s.card : ℝ) - 1) * δ ≤ D := by
  have hsup_sub : ∀ (t : Finset ι) (ht : t.Nonempty),
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → δ ≤ |g i - g j|) →
      ((t.card : ℝ) - 1) * δ ≤ t.sup' ht g - t.inf' ht g := by
    classical
    intro t ht htsep
    induction hn : t.card generalizing t with
    | zero => exact absurd (Finset.card_eq_zero.mp hn) ht.ne_empty
    | succ n ih =>
      rcases n with _ | n
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hn; simp
      · obtain ⟨M, hMs, hMmax⟩ := Finset.exists_max_image t g ht
        let t' := t.erase M
        have ht'_card : t'.card = n + 1 := by rw [Finset.card_erase_of_mem hMs, hn]; omega
        have ht'_ne : t'.Nonempty := Finset.card_pos.mp (by omega)
        have hih := ih t' ht'_ne (fun i hi j hj hij ↦ htsep i (Finset.mem_of_mem_erase hi)
          j (Finset.mem_of_mem_erase hj) hij) ht'_card
        obtain ⟨M', hM's', hM'max⟩ := Finset.exists_max_image t' g ht'_ne
        have hM'in := Finset.mem_of_mem_erase hM's'
        have hgap : δ ≤ g M - g M' := by
          have h := htsep M hMs M' hM'in (Finset.ne_of_mem_erase hM's').symm
          rwa [abs_of_nonneg (sub_nonneg.mpr (hMmax M' hM'in))] at h
        have hsup_eq : t.sup' ht g = g M :=
          le_antisymm (Finset.sup'_le _ _ fun x hx ↦ hMmax x hx) (Finset.le_sup' g hMs)
        have hsup'_eq : t'.sup' ht'_ne g = g M' :=
          le_antisymm (Finset.sup'_le _ _ fun x hx ↦ hM'max x hx) (Finset.le_sup' g hM's')
        have hinf_le : t.inf' ht g ≤ t'.inf' ht'_ne g :=
          Finset.le_inf' ht'_ne _ fun x hx ↦ Finset.inf'_le g (Finset.mem_of_mem_erase hx)
        rw [hsup'_eq] at hih; rw [hsup_eq]
        have : (((n + 1 + 1 : ℕ) : ℝ) - 1) * δ = (((n + 1 : ℕ) : ℝ) - 1) * δ + δ := by
          push_cast; ring
        linarith
  obtain ⟨M, hMs, hMmax⟩ := Finset.exists_max_image s g hs
  obtain ⟨m, hms, hmmin⟩ := Finset.exists_min_image s g hs
  have hsup : s.sup' hs g = g M :=
    le_antisymm (Finset.sup'_le _ _ fun x hx ↦ hMmax x hx) (Finset.le_sup' g hMs)
  have hinf : s.inf' hs g = g m :=
    le_antisymm (Finset.inf'_le g hms) (Finset.le_inf' hs _ fun x hx ↦ hmmin x hx)
  exact (hsup_sub s hs hsep).trans
    (by rw [hsup, hinf]; exact (le_abs_self _).trans (hdiam M hMs m hms))

private lemma card_le_two_mul_div_of_pairwise_abs_sub_ge {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {δ D : ℝ} (hδ : 0 < δ) (hδD : δ ≤ D) (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |g i - g j|)
    (hdiam : ∀ i ∈ s, ∀ j ∈ s, |g i - g j| ≤ D) : (s.card : ℝ) ≤ 2 * D / δ := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.card_empty, Nat.cast_zero]; exact div_nonneg (by linarith) hδ.le
  · have h1 := (le_div_iff₀ hδ).mpr (card_sub_one_mul_le_of_pairwise_abs_sub_ge s g hsep hdiam hs)
    have h2 : (1 : ℝ) ≤ D / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith [show 2 * D / δ = D / δ + D / δ by ring]

private lemma exists_first_ne_of_ne_pi {m : ℕ → ℕ} {k : ℕ} {ω ω' : ∀ j : ℕ, Fin (m j)}
    (h : ∃ j < k, ω j ≠ ω' j) : ∃ j < k, (∀ i < j, ω i = ω' i) ∧ ω j ≠ ω' j := by
  classical
  have hj := Nat.find_spec h
  refine ⟨Nat.find h, hj.1, fun i hi ↦ ?_, hj.2⟩
  by_contra hne; exact Nat.find_min h hi ⟨hi.trans hj.1, hne⟩

private lemma measurable_of_prefix_congr {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) (k : ℕ)
    {g : (∀ j : ℕ, Fin (m j)) → ℝ}
    (hdep : ∀ ω ω', (∀ j < k, ω j = ω' j) → g ω = g ω') : Measurable g := by
  let extend : (∀ j : Fin k, Fin (m j.val)) → (∀ j : ℕ, Fin (m j)) :=
    fun p j ↦ if hj : j < k then p ⟨j, hj⟩ else ⟨0, hm j⟩
  intro s _
  have hpre : g ⁻¹' s =
      ⋃ (p : ∀ j : Fin k, Fin (m j.val)) (_ : g (extend p) ∈ s), prefixCylinder k (extend p) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, mem_prefixCylinder_iff]
    refine ⟨fun hω ↦ ⟨fun j ↦ ω j.val, ?_, fun j hj ↦ by simp [extend, hj]⟩,
      fun ⟨p, hp, hωp⟩ ↦ by rwa [hdep ω (extend p) hωp]⟩
    have heq : g (extend fun j : Fin k ↦ ω j.val) = g ω := hdep _ _ fun j hj ↦ by simp [extend, hj]
    rwa [heq]
  rw [hpre]
  exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_prefixCylinder k (extend p)

private lemma real_ratio_rpow_bound {r M P e d s : ℝ}
    (hM : 0 < M) (hP : 0 < P) (he : 0 < e) (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hrM : r ≤ M) (hre : r ≤ 2 * d / e) (hprod : 1 ≤ P * (M * e) ^ s) :
    r / (P * M) ≤ 2 * d ^ s := by
  have hMe : 0 < M * e := mul_pos hM he
  have hxa : r / M ≤ 2 * d / (M * e) := by
    rw [div_le_div_iff₀ hM hMe]; have := (le_div_iff₀ he).mp hre; nlinarith
  have hmin : r / M ≤ (2 * d / (M * e)) ^ s := by
    rcases le_total (2 * d / (M * e)) 1 with ha1 | ha1
    · exact hxa.trans ((Real.rpow_one _).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_ge (div_pos (by linarith) hMe) ha1 hs1))
    · exact ((div_le_one hM).mpr hrM).trans
        ((Real.one_rpow s).symm.le.trans (Real.rpow_le_rpow (by norm_num) ha1 hs0))
  have h2s : (2 : ℝ) ^ s ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1).trans_eq (Real.rpow_one 2)
  have hdiv : (2 * d / (M * e)) ^ s = (2 : ℝ) ^ s * d ^ s / (M * e) ^ s := by
    rw [Real.div_rpow (by linarith) hMe.le, Real.mul_rpow (by norm_num) hd.le]
  calc
    r / (P * M) = (r / M) / P := by rw [div_div, mul_comm P M]
    _ ≤ (2 * d / (M * e)) ^ s / P := div_le_div_of_nonneg_right hmin hP.le
    _ = (2 : ℝ) ^ s * d ^ s / (P * (M * e) ^ s) := by
      rw [hdiv, div_div, mul_comm ((M * e) ^ s) P]
    _ ≤ (2 : ℝ) ^ s * d ^ s / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hprod
    _ = (2 : ℝ) ^ s * d ^ s := div_one _
    _ ≤ 2 * d ^ s := mul_le_mul_of_nonneg_right h2s (Real.rpow_nonneg hd.le s)

private lemma exists_gap_bracket {ε : ℕ → ℝ} (hε_tend : Tendsto ε atTop (𝓝 0))
    {N₀ : ℕ} {d : ℝ} (hd_pos : 0 < d) (hd_lt : d < ε N₀) :
    ∃ k ≥ N₀, ε (k + 1) ≤ d ∧ d < ε k := by
  classical
  have hex : ∃ n : ℕ, N₀ ≤ n ∧ ε n ≤ d := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hε_tend.eventually (gt_mem_nhds hd_pos))
    exact ⟨max N₀ M, le_max_left _ _, (hM _ (le_max_right _ _)).le⟩
  have hn_spec := Nat.find_spec hex
  have hn_gt : N₀ < Nat.find hex := by
    by_contra hle; have hEq : Nat.find hex = N₀ := le_antisymm (not_lt.mp hle) hn_spec.1
    rw [hEq] at hn_spec; linarith
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find hex ≠ 0)
  have hk_ge : N₀ ≤ k := by omega
  have hnot := Nat.find_min hex (m := k) (by omega)
  exact ⟨k, hk_ge, by simpa [hk_eq] using hn_spec.2, not_le.mp fun h ↦ hnot ⟨hk_ge, h⟩⟩

private lemma two_pow_le_prod_range {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ) :
    (2 : ℝ) ^ k ≤ ∏ j ∈ Finset.range k, (m j : ℝ) := by
  exact_mod_cast two_pow_le_prod_range_nat hm k

private lemma one_le_prod_mul_rpow_of_lt_ratio {m : ℕ → ℕ} {ε : ℕ → ℝ} {s : ℝ} {k : ℕ}
    (hm : ∀ j, 2 ≤ m j) (hε_pos : 0 < ε k) (hdk : 0 < -Real.log ((m k : ℝ) * ε k))
    (hk : s < Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) :
    (1 : ℝ) ≤ (∏ j ∈ Finset.range k, (m j : ℝ)) * ((m k : ℝ) * ε k) ^ s := by
  have hprod_pos : 0 < ∏ j ∈ Finset.range k, (m j : ℝ) :=
    lt_of_lt_of_le (by positivity) (two_pow_le_prod_range hm k)
  have hme_pos : 0 < (m k : ℝ) * ε k :=
    mul_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm k)) hε_pos
  have hmul_lt := (lt_div_iff₀ hdk).mp hk
  have hsum : 0 ≤ Real.log ((∏ j ∈ Finset.range k, (m j : ℝ)) * ((m k : ℝ) * ε k) ^ s) := by
    rw [Real.log_mul hprod_pos.ne' (Real.rpow_pos_of_pos hme_pos s).ne', Real.log_rpow hme_pos]
    linarith
  have hexp := Real.exp_le_exp.mpr hsum
  rwa [Real.exp_zero, Real.exp_log (mul_pos hprod_pos (Real.rpow_pos_of_pos hme_pos s))] at hexp

end PrivateHelpers

section CantorTreeLimit

variable {m : ℕ → ℕ} {a b : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ}

/-- The limit point map $\omega \mapsto \sup_{k \in \mathbb{N}} a_k(\omega)$ of a nested
closed-interval Cantor tree along a path $\omega \in \prod_{j : \mathbb{N}} \mathrm{Fin}(m_j)$. -/
noncomputable def cantorTreeLimit (a : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ)
    (ω : ∀ j : ℕ, Fin (m j)) : ℝ := ⨆ k, a k ω

/-- Explicit unfolding equation for `MeasureTheory.cantorTreeLimit`. -/
lemma cantorTreeLimit_def (a : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ) (ω : ∀ j : ℕ, Fin (m j)) :
    cantorTreeLimit a ω = ⨆ k, a k ω := rfl

/-- For any nested family of closed intervals $[a_k(\omega), b_k(\omega)]$,
`MeasureTheory.cantorTreeLimit` lies in $[a_k(\omega), b_k(\omega)]$ at every level $k$. -/
lemma cantorTreeLimit_mem_Icc (hle : ∀ k ω, a k ω ≤ b k ω)
    (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω) (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ω : ∀ j : ℕ, Fin (m j)) (k : ℕ) : cantorTreeLimit a ω ∈ Set.Icc (a k ω) (b k ω) :=
  Dynamics.iSup_mem_Icc_of_nested (fun n ↦ hle n ω) (fun n ↦ ha_mono n ω) (fun n ↦ hb_anti n ω) k

/-- If each left endpoint $a_k$ depends only on the first $k$ coordinates and the intervals
$[a_k(\omega), b_k(\omega)]$ are nested with $m_j > 0$, then `MeasureTheory.cantorTreeLimit` is
measurable. -/
lemma measurable_cantorTreeLimit (hm : ∀ j, 0 < m j) (hle : ∀ k ω, a k ω ≤ b k ω)
    (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω) (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω') :
    Measurable (cantorTreeLimit a) := by
  refine measurable_of_tendsto_metrizable
    (fun k ↦ measurable_of_prefix_congr hm k (ha_dep k)) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  have hmono : Monotone (fun k ↦ a k ω) := monotone_nat_of_le_succ (fun k ↦ ha_mono k ω)
  have hanti : Antitone (fun k ↦ b k ω) := antitone_nat_of_succ_le (fun k ↦ hb_anti k ω)
  exact tendsto_atTop_ciSup hmono
    ⟨b 0 ω, Set.forall_mem_range.mpr fun k ↦ (hle k ω).trans (hanti (Nat.zero_le k))⟩

/-- Global level separation: if sibling intervals at level $j + 1$ are separated by at least
$\varepsilon_j$ and $\varepsilon$ is antitone, then any two paths disagreeing at some index
$j \le n$ have limit points separated by at least $\varepsilon_n$. -/
lemma gap_le_abs_sub_cantorTreeLimit {ε : ℕ → ℝ} (hle : ∀ k ω, a k ω ≤ b k ω)
    (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω) (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (hε_anti : ∀ k, ε (k + 1) ≤ ε k)
    (hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
      ∀ x ∈ Set.Icc (a (k + 1) ω) (b (k + 1) ω),
      ∀ y ∈ Set.Icc (a (k + 1) ω') (b (k + 1) ω'), ε k ≤ |x - y|)
    {n : ℕ} {ω ω' : ∀ j : ℕ, Fin (m j)} (hdiff : ∃ j < n + 1, ω j ≠ ω' j) :
    ε n ≤ |cantorTreeLimit a ω - cantorTreeLimit a ω'| := by
  obtain ⟨j, hjn, hpre, hne⟩ := exists_first_ne_of_ne_pi hdiff
  exact (antitone_nat_of_succ_le hε_anti (Nat.lt_succ_iff.mp hjn)).trans (hsep j ω ω' hpre hne
    (cantorTreeLimit a ω) (cantorTreeLimit_mem_Icc hle ha_mono hb_anti ω (j + 1))
    (cantorTreeLimit a ω') (cantorTreeLimit_mem_Icc hle ha_mono hb_anti ω' (j + 1)))

private lemma map_uniformBranchMeasure_apply_eq_zero_of_ediam_eq_zero {ε : ℕ → ℝ}
    (hm : ∀ k, 2 ≤ m k) (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    (hε_pos : ∀ k, 0 < ε k) (hε_anti : ∀ k, ε (k + 1) ≤ ε k)
    (hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
      ∀ x ∈ Set.Icc (a (k + 1) ω) (b (k + 1) ω),
      ∀ y ∈ Set.Icc (a (k + 1) ω') (b (k + 1) ω'), ε k ≤ |x - y|)
    {U : Set ℝ} (hdiam : Metric.ediam U = 0) :
    (uniformBranchMeasure m (fun k ↦ lt_of_lt_of_le (by norm_num) (hm k))).map
      (cantorTreeLimit a) U = 0 := by
  let hm' : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)
  let ν := uniformBranchMeasure m hm'
  let f := cantorTreeLimit a
  have hf_meas : Measurable f := measurable_cantorTreeLimit hm' hle ha_mono hb_anti ha_dep
  have hle_V : ν.map f U ≤ ν (f ⁻¹' closure U) := by
    rw [← Measure.map_apply hf_meas isClosed_closure.measurableSet]
    exact measure_mono subset_closure
  rcases Set.eq_empty_or_nonempty (f ⁻¹' closure U) with hemp | ⟨ω₀, hω₀⟩
  · rw [hemp, measure_empty] at hle_V; exact nonpos_iff_eq_zero.mp hle_V
  · have hsub : f ⁻¹' closure U ⊆ {ω₀} := fun ω hω ↦ by
      rw [Set.mem_singleton_iff]; funext k; by_contra hne
      have hgap := gap_le_abs_sub_cantorTreeLimit hle ha_mono hb_anti hε_anti hsep
        (n := k) ⟨k, Nat.lt_succ_self k, hne⟩
      have hedist : edist (f ω) (f ω₀) = 0 := nonpos_iff_eq_zero.mp
        ((Metric.edist_le_ediam_of_mem (x := f ω) (y := f ω₀) hω hω₀).trans
          (by rw [Metric.ediam_closure, hdiam]))
      have : |f ω - f ω₀| = 0 := by rw [edist_eq_zero.mp hedist, sub_self, abs_zero]
      linarith [hε_pos k]
    exact nonpos_iff_eq_zero.mp (hle_V.trans
      ((measure_mono hsub).trans (uniformBranchMeasure_singleton hm ω₀).le))

end CantorTreeLimit

section CantorTreeGaps

variable {m : ℕ → ℕ} {a b : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ} {ε : ℕ → ℝ}
variable (hm : ∀ k, 2 ≤ m k)
variable (hle : ∀ k ω, a k ω ≤ b k ω)
variable (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
variable (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
variable (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
variable (hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → b k ω = b k ω')
variable (hε_pos : ∀ k, 0 < ε k)
variable (hε_anti : ∀ k, ε (k + 1) ≤ ε k)
variable (hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
  ∀ x ∈ Set.Icc (a (k + 1) ω) (b (k + 1) ω),
  ∀ y ∈ Set.Icc (a (k + 1) ω') (b (k + 1) ω'), ε k ≤ |x - y|)

include hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep

/-- **Automatic packing bound**: inside a nested Cantor tree with branching counts $m_j \ge 2$ and
antitone positive sibling gaps $\varepsilon_k$,
$\bigl(\prod_{j = 0}^{k} m_j\bigr) \varepsilon_k \le 2\,(b_0(\omega_0) - a_0(\omega_0))$. -/
theorem prod_mul_gap_le_two_mul_diam_zero (ω₀ : ∀ j : ℕ, Fin (m j)) (k : ℕ) :
    (∏ j ∈ Finset.range (k + 1), (m j : ℝ)) * ε k ≤ 2 * (b 0 ω₀ - a 0 ω₀) := by
  let extend : (∀ j : Fin (k + 1), Fin (m j.val)) → (∀ j : ℕ, Fin (m j)) :=
    fun p j ↦ if hj : j < k + 1 then p ⟨j, hj⟩ else ω₀ j
  let g : (∀ j : Fin (k + 1), Fin (m j.val)) → ℝ := fun p ↦ cantorTreeLimit a (extend p)
  have hmem0 : ∀ p, g p ∈ Set.Icc (a 0 ω₀) (b 0 ω₀) := fun p ↦ by
    have hmem := cantorTreeLimit_mem_Icc hle ha_mono hb_anti (extend p) 0
    rwa [ha_dep 0 (extend p) ω₀ (fun j hj ↦ by omega),
      hb_dep 0 (extend p) ω₀ (fun j hj ↦ by omega)] at hmem
  have hdiam : ∀ p ∈ (Finset.univ : Finset (∀ j : Fin (k + 1), Fin (m j.val))),
      ∀ q ∈ Finset.univ, |g p - g q| ≤ b 0 ω₀ - a 0 ω₀ := fun p _ q _ ↦
    abs_le.mpr ⟨by linarith [(hmem0 p).1, (hmem0 q).2], by linarith [(hmem0 p).2, (hmem0 q).1]⟩
  have hsep_g : ∀ p ∈ (Finset.univ : Finset (∀ j : Fin (k + 1), Fin (m j.val))),
      ∀ q ∈ Finset.univ, p ≠ q → ε k ≤ |g p - g q| := fun p _ q _ hpq ↦ by
    have hex : ∃ j : Fin (k + 1), p j ≠ q j := by by_contra h; push Not at h; exact hpq (funext h)
    obtain ⟨j, hjne⟩ := hex
    refine gap_le_abs_sub_cantorTreeLimit hle ha_mono hb_anti hε_anti hsep ⟨j.val, j.isLt, ?_⟩
    simp only [extend, j.isLt, ↓reduceDIte]; exact hjne
  have hcard_eq : (Finset.univ : Finset (∀ j : Fin (k + 1), Fin (m j.val))).card =
      ∏ j ∈ Finset.range (k + 1), m j := by
    rw [Finset.card_univ, Fintype.card_pi]; simp only [Fintype.card_fin]
    exact Fin.prod_univ_eq_prod_range m (k + 1)
  have hbound := card_sub_one_mul_le_of_pairwise_abs_sub_ge Finset.univ g hsep_g hdiam
    ⟨fun j ↦ ω₀ j.val, Finset.mem_univ _⟩
  rw [hcard_eq, Nat.cast_prod] at hbound
  have hprod_ge : (2 : ℝ) ≤ ∏ j ∈ Finset.range (k + 1), (m j : ℝ) :=
    ((pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.succ_pos k))).trans
      (two_pow_le_prod_range hm (k + 1))
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith : (∏ j ∈ Finset.range (k + 1), (m j : ℝ)) ≤
      2 * ((∏ j ∈ Finset.range (k + 1), (m j : ℝ)) - 1)) (hε_pos k).le
  linarith

/-- Under the Cantor-tree gap hypotheses with $m_k \ge 2$, $m_k \varepsilon_k \to 0$. -/
theorem tendsto_mul_gap_zero : Tendsto (fun k : ℕ ↦ (m k : ℝ) * ε k) atTop (𝓝 0) := by
  let ω₀ : ∀ j : ℕ, Fin (m j) := fun j ↦ ⟨0, lt_of_lt_of_le (by norm_num) (hm j)⟩
  let D := 2 * (b 0 ω₀ - a 0 ω₀)
  refine squeeze_zero (g := fun k : ℕ ↦ D * ((2 : ℝ)⁻¹) ^ k)
    (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (hε_pos k).le) (fun k ↦ ?_) ?_
  · have hpack := prod_mul_gap_le_two_mul_diam_zero hm hle ha_mono hb_anti ha_dep hb_dep
      hε_pos hε_anti hsep ω₀ k
    rw [Finset.prod_range_succ, mul_assoc] at hpack
    have hmul_le : (2 : ℝ) ^ k * ((m k : ℝ) * ε k) ≤ D :=
      (mul_le_mul_of_nonneg_right (two_pow_le_prod_range hm k)
        (mul_nonneg (Nat.cast_nonneg _) (hε_pos k).le)).trans hpack
    calc (m k : ℝ) * ε k ≤ D / (2 : ℝ) ^ k := (le_div_iff₀' (by positivity)).mpr hmul_le
      _ = D * ((2 : ℝ)⁻¹) ^ k := by rw [div_eq_mul_inv, inv_pow]
  · simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul D

/-- Under the Cantor-tree gap hypotheses with $m_k \ge 2$, $\varepsilon_k \to 0$. -/
theorem tendsto_gap_zero : Tendsto ε atTop (𝓝 0) :=
  squeeze_zero (fun k ↦ (hε_pos k).le) (fun k ↦ by
    have : (1 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast (by have := hm k; omega : 1 ≤ m k)
    nlinarith [hε_pos k])
    (tendsto_mul_gap_zero hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep)

private lemma le_one_of_eventually_prod_mul_rpow {s : ℝ}
    (hs : ∀ᶠ k in atTop,
      (1 : ℝ) ≤ (∏ j ∈ Finset.range k, (m j : ℝ)) * ((m k : ℝ) * ε k) ^ s) : s ≤ 1 := by
  by_contra hgt
  have hs1 : 0 < s - 1 := sub_pos.mpr (not_le.mp hgt)
  let ω₀ : ∀ j : ℕ, Fin (m j) := fun j ↦ ⟨0, lt_of_lt_of_le (by norm_num) (hm j)⟩
  let D := 2 * (b 0 ω₀ - a 0 ω₀)
  have hrpow : Tendsto (fun k : ℕ ↦ D * ((m k : ℝ) * ε k) ^ (s - 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((m k : ℝ) * ε k) ^ (s - 1)) atTop (𝓝 ((0 : ℝ) ^ (s - 1))) :=
      (Real.continuous_rpow_const hs1.le).continuousAt.tendsto.comp
        (tendsto_mul_gap_zero hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep)
    rw [Real.zero_rpow hs1.ne'] at h0; simpa only [mul_zero] using h0.const_mul D
  obtain ⟨k, hk1, hk_lt⟩ := (hs.and (hrpow.eventually (gt_mem_nhds zero_lt_one))).exists
  have hme_pos : 0 < (m k : ℝ) * ε k :=
    mul_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm k)) (hε_pos k)
  have hpack := prod_mul_gap_le_two_mul_diam_zero hm hle ha_mono hb_anti ha_dep hb_dep
    hε_pos hε_anti hsep ω₀ k
  rw [Finset.prod_range_succ, mul_assoc] at hpack
  have hsplit : ((m k : ℝ) * ε k) ^ s = ((m k : ℝ) * ε k) * ((m k : ℝ) * ε k) ^ (s - 1) := by
    conv_lhs => rw [show s = 1 + (s - 1) by ring]
    rw [Real.rpow_add hme_pos, Real.rpow_one]
  have hle_D : (∏ j ∈ Finset.range k, (m j : ℝ)) * ((m k : ℝ) * ε k) ^ s ≤
      D * ((m k : ℝ) * ε k) ^ (s - 1) := by
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpack (Real.rpow_nonneg hme_pos.le _)
  linarith

/-- **Non-asymptotic Cantor-tree gap lower bound** on a general subset $S \subseteq \mathbb{R}$:
if every nested intersection lies in $S$ and eventually
$1 \le \bigl(\prod_{j < k} m_j\bigr)(m_k \varepsilon_k)^s$, then
$\mathrm{ofReal}(s) \le \dim_{\mathrm{H}}(S)$. -/
theorem ofReal_le_dimH_of_cantor_tree_gaps {S : Set ℝ} {s : ℝ}
    (hmem : ∀ ω x, (∀ k, x ∈ Set.Icc (a k ω) (b k ω)) → x ∈ S)
    (hs : ∀ᶠ k in atTop,
      (1 : ℝ) ≤ (∏ j ∈ Finset.range k, (m j : ℝ)) * ((m k : ℝ) * ε k) ^ s) :
    ENNReal.ofReal s ≤ dimH S := by
  classical
  rcases le_or_gt s 0 with hs0 | hs_pos
  · rw [ENNReal.ofReal_of_nonpos hs0]; exact zero_le
  · have hs1 := le_one_of_eventually_prod_mul_rpow hm hle ha_mono hb_anti ha_dep hb_dep
      hε_pos hε_anti hsep hs
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hs
    let hm' : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)
    let ν := uniformBranchMeasure m hm'
    let f := cantorTreeLimit a
    have hf_meas : Measurable f := measurable_cantorTreeLimit hm' hle ha_mono hb_anti ha_dep
    let μ := ν.map f
    have hrange : Set.range f ⊆ S := by
      rintro x ⟨ω, rfl⟩; exact hmem ω (f ω) (cantorTreeLimit_mem_Icc hle ha_mono hb_anti ω)
    have hμS : μ S ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (calc
      (1 : ℝ≥0∞) = ν Set.univ := measure_univ.symm
      _ = ν (f ⁻¹' S) := by rw [Set.preimage_eq_univ_iff.mpr hrange]
      _ ≤ μ S := Measure.le_map_apply hf_meas.aemeasurable S))
    have hε_tend := tendsto_gap_zero hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep
    refine Dynamics.le_dimH_of_forall_ediam_le hs_pos.le μ hμS (C := 2) (by norm_num)
      (ENNReal.ofReal_pos.mpr (half_pos (hε_pos N₀))) fun U hU ↦ ?_
    rcases eq_zero_or_pos (Metric.ediam U) with hd0 | hd_pos
    · rw [map_uniformBranchMeasure_apply_eq_zero_of_ediam_eq_zero hm hle ha_mono hb_anti ha_dep
        hε_pos hε_anti hsep hd0]; exact zero_le
    · have hne_top : Metric.ediam U ≠ ⊤ := (hU.trans_lt ENNReal.ofReal_lt_top).ne
      let d := (Metric.ediam U).toReal
      have hd_rpos : 0 < d := ENNReal.toReal_pos hd_pos.ne' hne_top
      have hd_lt : d < ε N₀ := (ENNReal.toReal_le_of_le_ofReal
        (half_pos (hε_pos N₀)).le hU).trans_lt (half_lt_self (hε_pos N₀))
      obtain ⟨k, hk_ge, hk_le, hk_lt⟩ := exists_gap_bracket hε_tend hd_rpos hd_lt
      let V := closure U
      have hle_V : μ U ≤ ν (f ⁻¹' V) := by
        rw [← Measure.map_apply hf_meas isClosed_closure.measurableSet]
        exact measure_mono subset_closure
      rcases Set.eq_empty_or_nonempty (f ⁻¹' V) with hemp | ⟨ω₀, hω₀⟩
      · rw [hemp, measure_empty] at hle_V; exact hle_V.trans zero_le
      · have hdist_V : ∀ x ∈ V, ∀ y ∈ V, |x - y| ≤ d := fun x hx y hy ↦ by
          have hed : edist x y ≤ ENNReal.ofReal d := by
            rw [ENNReal.ofReal_toReal hne_top, ← Metric.ediam_closure U]
            exact Metric.edist_le_ediam_of_mem hx hy
          rw [edist_dist] at hed
          simpa only [Real.dist_eq] using (ENNReal.ofReal_le_ofReal_iff hd_rpos.le).mp hed
        have hcyl_sub : f ⁻¹' V ⊆ prefixCylinder (k + 1) ω₀ := fun ω hω j hj ↦ by
          by_contra hne
          have hgap := gap_le_abs_sub_cantorTreeLimit hle ha_mono hb_anti hε_anti hsep
            (n := k) ⟨j, hj, hne⟩
          linarith [hdist_V (f ω) hω (f ω₀) hω₀]
        let hits : Finset (Fin (m (k + 1))) :=
          Finset.univ.filter fun i ↦ ∃ ω ∈ f ⁻¹' V, ω (k + 1) = i
        have hcard_le_m : (hits.card : ℝ) ≤ (m (k + 1) : ℝ) := by
          have hnat : hits.card ≤ m (k + 1) := (Finset.card_filter_le _ _).trans (by simp)
          exact_mod_cast hnat
        let pick : Fin (m (k + 1)) → (∀ j : ℕ, Fin (m j)) := fun i ↦
          if h : ∃ ω ∈ f ⁻¹' V, ω (k + 1) = i then h.choose else ω₀
        have hpick : ∀ i ∈ hits, pick i ∈ f ⁻¹' V ∧ pick i (k + 1) = i := fun i hi ↦ by
          have hex : ∃ ω ∈ f ⁻¹' V, ω (k + 1) = i := (Finset.mem_filter.mp hi).2
          simpa only [pick, hex, ↓reduceDIte] using hex.choose_spec
        have hcard_le_gap : (hits.card : ℝ) ≤ 2 * d / ε (k + 1) := by
          refine card_le_two_mul_div_of_pairwise_abs_sub_ge hits (fun i ↦ f (pick i))
            (hε_pos (k + 1)) hk_le (fun i hi j hj hij ↦ ?_)
            (fun i hi j hj ↦ hdist_V _ (hpick i hi).1 _ (hpick j hj).1)
          have hi' := hpick i hi; have hj' := hpick j hj
          exact hsep (k + 1) (pick i) (pick j)
            (fun t ht ↦ (hcyl_sub hi'.1 t ht).trans (hcyl_sub hj'.1 t ht).symm)
            (by rwa [hi'.2, hj'.2])
            (f (pick i)) (cantorTreeLimit_mem_Icc hle ha_mono hb_anti (pick i) (k + 2))
            (f (pick j)) (cantorTreeLimit_mem_Icc hle ha_mono hb_anti (pick j) (k + 2))
        let extω : Fin (m (k + 1)) → (∀ j : ℕ, Fin (m j)) :=
          fun i j ↦ if h : j = k + 1 then h ▸ i else ω₀ j
        have hcover : f ⁻¹' V ⊆ ⋃ i ∈ hits, prefixCylinder (k + 2) (extω i) := fun ω hω ↦ by
          refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω, hω, rfl⟩)
            fun j hj ↦ ?_
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · simp only [extω, hlt.ne, ↓reduceDIte]; exact hcyl_sub hω j hlt
          · simp [extω]
        have hmeas_sum : ν (f ⁻¹' V) ≤
            (hits.card : ℝ≥0∞) * (∏ j ∈ Finset.range (k + 2), (m j : ℝ≥0∞))⁻¹ := by
          calc
            ν (f ⁻¹' V) ≤ ν (⋃ i ∈ hits, prefixCylinder (k + 2) (extω i)) := measure_mono hcover
            _ ≤ ∑ i ∈ hits, ν (prefixCylinder (k + 2) (extω i)) := measure_biUnion_finset_le hits _
            _ = ∑ _i ∈ hits, (∏ j ∈ Finset.range (k + 2), (m j : ℝ≥0∞))⁻¹ :=
              Finset.sum_congr rfl fun i _ ↦
                uniformBranchMeasure_prefixCylinder hm' (k + 2) (extω i)
            _ = (hits.card : ℝ≥0∞) * (∏ j ∈ Finset.range (k + 2), (m j : ℝ≥0∞))⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        let P : ℝ := ∏ j ∈ Finset.range (k + 1), (m j : ℝ)
        let M : ℝ := (m (k + 1) : ℝ)
        have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hm' j)
        have hM_pos : 0 < M := Nat.cast_pos.mpr (hm' (k + 1))
        have hreal := real_ratio_rpow_bound hM_pos hP_pos (hε_pos (k + 1)) hd_rpos
          hs_pos.le hs1 hcard_le_m hcard_le_gap (hN₀ (k + 1) (Nat.le_succ_of_le hk_ge))
        have hcast_eq : (hits.card : ℝ≥0∞) * (∏ j ∈ Finset.range (k + 2), (m j : ℝ≥0∞))⁻¹ =
            ENNReal.ofReal ((hits.card : ℝ) / (P * M)) := by
          have hprod_eq : (∏ j ∈ Finset.range (k + 2), (m j : ℝ≥0∞)) = ENNReal.ofReal (P * M) := by
            rw [Finset.prod_range_succ, ENNReal.ofReal_mul hP_pos.le,
              ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Nat.cast_nonneg _)]
            simp [M]
          rw [hprod_eq, div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_inv_of_pos (mul_pos hP_pos hM_pos), ENNReal.ofReal_natCast]
        calc
          μ U ≤ ν (f ⁻¹' V) := hle_V
          _ ≤ ENNReal.ofReal ((hits.card : ℝ) / (P * M)) := hcast_eq ▸ hmeas_sum
          _ ≤ ENNReal.ofReal (2 * d ^ s) := ENNReal.ofReal_le_ofReal hreal
          _ = ((2 : ℝ≥0) : ℝ≥0∞) * Metric.ediam U ^ s := by
            rw [ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_rpow_of_pos hd_rpos,
              ENNReal.ofReal_toReal hne_top]; norm_num

/-- **Non-asymptotic Cantor-tree gap lower bound** for a countable intersection
$\bigcap_{k = 0}^{\infty} E_k$. -/
theorem ofReal_le_dimH_iInter_of_cantor_tree_gaps {E : ℕ → Set ℝ} {s : ℝ}
    (hsub : ∀ k ω, Set.Icc (a k ω) (b k ω) ⊆ E k)
    (hs : ∀ᶠ k in atTop,
      (1 : ℝ) ≤ (∏ j ∈ Finset.range k, (m j : ℝ)) * ((m k : ℝ) * ε k) ^ s) :
    ENNReal.ofReal s ≤ dimH (⋂ k : ℕ, E k) :=
  ofReal_le_dimH_of_cantor_tree_gaps hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep
    (fun ω _ hx ↦ Set.mem_iInter.mpr fun k ↦ hsub k ω (hx k)) hs

private lemma eventually_neg_log_mul_gap_pos :
    ∀ᶠ k : ℕ in atTop, 0 < -Real.log ((m k : ℝ) * ε k) := by
  have hme_tend := tendsto_mul_gap_zero hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep
  filter_upwards [hme_tend.eventually (gt_mem_nhds zero_lt_one)] with k hk
  exact neg_pos.mpr (Real.log_neg
    (mul_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num) (hm k)) (hε_pos k)) hk)

private lemma isBoundedUnder_ge_gap_ratio :
    IsBoundedUnder (· ≥ ·) atTop (fun k : ℕ ↦
      Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) := by
  refine ⟨0, eventually_map.mpr ?_⟩
  filter_upwards [eventually_neg_log_mul_gap_pos hm hle ha_mono hb_anti ha_dep hb_dep
    hε_pos hε_anti hsep] with k hk
  exact div_nonneg (Real.log_nonneg ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans
    (two_pow_le_prod_range hm k))) hk.le

/-- Any real exponent $s$ strictly below the $\liminf$ gap ratio is a lower bound for
$\dim_{\mathrm{H}}(S)$. -/
theorem ofReal_le_dimH_of_lt_liminf_cantor_tree_gaps {S : Set ℝ} {s : ℝ}
    (hmem : ∀ ω x, (∀ k, x ∈ Set.Icc (a k ω) (b k ω)) → x ∈ S)
    (hs : s < Filter.liminf (fun k : ℕ ↦
      Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) atTop) :
    ENNReal.ofReal s ≤ dimH S := by
  have hbdd := isBoundedUnder_ge_gap_ratio hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep
  refine ofReal_le_dimH_of_cantor_tree_gaps hm hle ha_mono hb_anti ha_dep hb_dep
    hε_pos hε_anti hsep hmem ?_
  filter_upwards [eventually_lt_of_lt_liminf hs hbdd,
    eventually_neg_log_mul_gap_pos hm hle ha_mono hb_anti ha_dep hb_dep
      hε_pos hε_anti hsep] with k hk hdk
  exact one_le_prod_mul_rpow_of_lt_ratio hm (hε_pos k) hdk hk

/-- **$0$-indexed Cantor-tree gap Hausdorff dimension lower bound** on $S \subseteq \mathbb{R}$:
$\mathrm{ofReal}\bigl(\liminf_{k \to \infty}
\frac{\log(\prod_{j < k} m_j)}{-\log(m_k \varepsilon_k)}\bigr) \le \dim_{\mathrm{H}}(S)$. -/
theorem liminf_le_dimH_of_cantor_tree_gaps {S : Set ℝ}
    (hmem : ∀ ω x, (∀ k, x ∈ Set.Icc (a k ω) (b k ω)) → x ∈ S) :
    ENNReal.ofReal (Filter.liminf (fun k : ℕ ↦
      Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) atTop) ≤
      dimH S := by
  set L := Filter.liminf (fun k : ℕ ↦
    Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) atTop
  rcases le_or_gt L 0 with hL | hL
  · rw [ENNReal.ofReal_of_nonpos hL]; exact zero_le
  · refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    have hx_ne : x ≠ ⊤ := (hx.trans ENNReal.ofReal_lt_top).ne
    have hx_lt : x.toReal < L := by
      rw [← ENNReal.ofReal_toReal hx_ne] at hx; exact (ENNReal.ofReal_lt_ofReal_iff hL).mp hx
    have hle_s := ofReal_le_dimH_of_lt_liminf_cantor_tree_gaps hm hle ha_mono hb_anti ha_dep hb_dep
      hε_pos hε_anti hsep hmem hx_lt
    rwa [ENNReal.ofReal_toReal hx_ne] at hle_s

/-- **$0$-indexed Cantor-tree gap Hausdorff dimension lower bound** for
$\bigcap_{k = 0}^{\infty} E_k$. -/
theorem liminf_le_dimH_iInter_of_cantor_tree_gaps {E : ℕ → Set ℝ}
    (hsub : ∀ k ω, Set.Icc (a k ω) (b k ω) ⊆ E k) :
    ENNReal.ofReal (Filter.liminf (fun k : ℕ ↦
      Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) atTop) ≤
      dimH (⋂ k : ℕ, E k) :=
  liminf_le_dimH_of_cantor_tree_gaps hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep
    fun ω _ hx ↦ Set.mem_iInter.mpr fun k ↦ hsub k ω (hx k)

/-- **$\mathbb{R}_{\ge 0}^\infty$-valued $\liminf$ Cantor-tree gap lower bound** for
$\bigcap_{k = 0}^{\infty} E_k$. -/
theorem ennreal_liminf_le_dimH_iInter_of_cantor_tree_gaps {E : ℕ → Set ℝ}
    (hsub : ∀ k ω, Set.Icc (a k ω) (b k ω) ⊆ E k) :
    Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
      (Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k)))) atTop ≤
      dimH (⋂ k : ℕ, E k) := by
  refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
  have hev : ∀ᶠ k : ℕ in atTop, x < ENNReal.ofReal
      (Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) :=
    eventually_lt_of_lt_liminf hx
  have hx_ne : x ≠ ⊤ := by obtain ⟨k, hk⟩ := hev.exists; exact (hk.trans ENNReal.ofReal_lt_top).ne
  have hs_ev : ∀ᶠ k in atTop,
      (1 : ℝ) ≤ (∏ j ∈ Finset.range k, (m j : ℝ)) * ((m k : ℝ) * ε k) ^ x.toReal := by
    filter_upwards [hev, eventually_neg_log_mul_gap_pos hm hle ha_mono hb_anti ha_dep hb_dep
      hε_pos hε_anti hsep] with k hk hdk
    have hpos : 0 < Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) /
        (-Real.log ((m k : ℝ) * ε k)) := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hk)
    have hlt_real : x.toReal < Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) /
        (-Real.log ((m k : ℝ) * ε k)) := by
      rw [← ENNReal.ofReal_toReal hx_ne] at hk; exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hk
    exact one_le_prod_mul_rpow_of_lt_ratio hm (hε_pos k) hdk hlt_real
  have hle_dim := ofReal_le_dimH_iInter_of_cantor_tree_gaps hm hle ha_mono hb_anti ha_dep hb_dep
    hε_pos hε_anti hsep hsub hs_ev
  rwa [ENNReal.ofReal_toReal hx_ne] at hle_dim

end CantorTreeGaps

section ShiftedCantorTreeGaps

/-- Index-shift identity relating the $1$-indexed Cantor gap ratio (`Finset.Ico 1 k`) to the
$0$-indexed shifted ratio (`Finset.range k` with $m_{j + 1}$ and $\varepsilon_{k + 1}$). -/
lemma liminf_cantor_gap_ratio_Ico_eq_range (m : ℕ → ℕ) (ε : ℕ → ℝ) :
    Filter.liminf (fun k : ℕ ↦
      Real.log (∏ j ∈ Finset.Ico 1 k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) atTop =
      Filter.liminf (fun k : ℕ ↦
        Real.log (∏ j ∈ Finset.range k, (m (j + 1) : ℝ)) /
          (-Real.log ((m (k + 1) : ℝ) * ε (k + 1)))) atTop := by
  let u : ℕ → ℝ := fun k ↦
    Real.log (∏ j ∈ Finset.Ico 1 k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))
  have hshift : Filter.liminf (fun k : ℕ ↦ u (k + 1)) atTop = Filter.liminf u atTop := by
    change Filter.limsInf (Filter.map (u ∘ (· + 1)) atTop) = Filter.limsInf (Filter.map u atTop)
    rw [← Filter.map_map, Filter.map_add_atTop_eq_nat 1]
  rw [← hshift]; congr 1; ext k
  have hprod : ∏ j ∈ Finset.Ico 1 (k + 1), (m j : ℝ) = ∏ j ∈ Finset.range k, (m (j + 1) : ℝ) := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.add_comm]
  simp only [u, hprod]

variable {m : ℕ → ℕ} {a b : ℕ → (∀ j : ℕ, Fin (m (j + 1))) → ℝ} {ε : ℕ → ℝ} {E : ℕ → Set ℝ}
variable (hm : ∀ k, 2 ≤ m (k + 1))
variable (hle : ∀ k ω, a k ω ≤ b k ω)
variable (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
variable (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
variable (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
variable (hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → b k ω = b k ω')
variable (hε_pos : ∀ k, 0 < ε (k + 1))
variable (hε_anti : ∀ k, ε (k + 2) ≤ ε (k + 1))
variable (hsep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → ω k ≠ ω' k →
  ∀ x ∈ Set.Icc (a (k + 1) ω) (b (k + 1) ω),
  ∀ y ∈ Set.Icc (a (k + 1) ω') (b (k + 1) ω'), ε (k + 1) ≤ |x - y|)
variable (hsub : ∀ k ω, Set.Icc (a k ω) (b k ω) ⊆ E k)

include hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep hsub

/-- **$1$-indexed (shifted) Cantor-tree gap lower bound** (`Finset.range k` form):
$\mathrm{ofReal}\bigl(\liminf_{k \to \infty}
\frac{\log(\prod_{j < k} m_{j + 1})}{-\log(m_{k + 1} \varepsilon_{k + 1})}\bigr)
\le \dim_{\mathrm{H}}\bigl(\bigcap_{k = 0}^{\infty} E_k\bigr)$. -/
theorem liminf_le_dimH_iInter_of_cantor_tree_gaps_succ :
    ENNReal.ofReal (Filter.liminf (fun k : ℕ ↦
      Real.log (∏ j ∈ Finset.range k, (m (j + 1) : ℝ)) /
        (-Real.log ((m (k + 1) : ℝ) * ε (k + 1)))) atTop) ≤ dimH (⋂ k : ℕ, E k) :=
  liminf_le_dimH_iInter_of_cantor_tree_gaps (m := fun k ↦ m (k + 1)) (ε := fun k ↦ ε (k + 1))
    hm hle ha_mono hb_anti ha_dep hb_dep hε_pos hε_anti hsep hsub

/-- **$1$-indexed Cantor-tree gap lower bound** (`Finset.Ico 1 k` form):
$\mathrm{ofReal}\bigl(\liminf_{k \to \infty}
\frac{\log(\prod_{1 \le j < k} m_j)}{-\log(m_k \varepsilon_k)}\bigr)
\le \dim_{\mathrm{H}}\bigl(\bigcap_{k = 0}^{\infty} E_k\bigr)$. -/
theorem liminf_Ico_le_dimH_iInter_of_cantor_tree_gaps_succ :
    ENNReal.ofReal (Filter.liminf (fun k : ℕ ↦
      Real.log (∏ j ∈ Finset.Ico 1 k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k))) atTop) ≤
      dimH (⋂ k : ℕ, E k) := by
  rw [liminf_cantor_gap_ratio_Ico_eq_range]
  exact liminf_le_dimH_iInter_of_cantor_tree_gaps_succ hm hle ha_mono hb_anti ha_dep hb_dep
    hε_pos hε_anti hsep hsub

end ShiftedCantorTreeGaps

section MiddleThirdWitness

/-- **Concrete witness (middle-third Cantor set)**: applying
`MeasureTheory.liminf_le_dimH_iInter_of_cantor_tree_gaps` with $m_k = 2$ and
$\varepsilon_k = 3^{-(k + 1)}$ recovers $\log 2 / \log 3 \le \dim_{\mathrm{H}}(C)$ for the
classical middle-third ternary Cantor set generated by `Dynamics.middleThirdIFS`. -/
theorem le_dimH_middleThirdCantor_of_cantor_gap :
    ENNReal.ofReal (Real.log 2 / Real.log 3) ≤
      dimH (⋂ k : ℕ, ⋃ ω : ℕ → Fin 2,
        Set.Icc (Dynamics.ifsEval Dynamics.middleThirdIFS k ω 0)
          (Dynamics.ifsEval Dynamics.middleThirdIFS k ω 1)) := by
  let T := Dynamics.middleThirdIFS
  have hslope : ∀ i u v, T i u - T i v = (1 / 3 : ℝ) * (u - v) := fun i u v ↦ by
    simp only [T, Dynamics.middleThirdIFS_apply]; split_ifs <;> ring
  have h0 : ∀ i : Fin 2, 0 ≤ T i 0 := fun i ↦ by
    simp only [T, Dynamics.middleThirdIFS_apply]; split_ifs <;> norm_num
  have h1 : ∀ i : Fin 2, T i 1 ≤ 1 := fun i ↦ by
    simp only [T, Dynamics.middleThirdIFS_apply]; split_ifs <;> norm_num
  let m : ℕ → ℕ := fun _ ↦ 2
  let ε : ℕ → ℝ := fun k ↦ ((1 : ℝ) / 3) ^ (k + 1)
  have hcantor := liminf_le_dimH_iInter_of_cantor_tree_gaps (m := m) (ε := ε)
    (a := fun k ω ↦ Dynamics.ifsEval T k ω 0)
    (b := fun k ω ↦ Dynamics.ifsEval T k ω 1)
    (E := fun k ↦ ⋃ ω : ℕ → Fin 2,
      Set.Icc (Dynamics.ifsEval T k ω 0) (Dynamics.ifsEval T k ω 1))
    (fun _ ↦ le_rfl)
    (fun k ω ↦ Dynamics.ifsEval_mono (by norm_num) hslope k ω zero_le_one)
    (fun k ω ↦ by
      rw [Dynamics.ifsEval_succ]; exact Dynamics.ifsEval_mono (by norm_num) hslope k ω (h0 (ω k)))
    (fun k ω ↦ by
      rw [Dynamics.ifsEval_succ]; exact Dynamics.ifsEval_mono (by norm_num) hslope k ω (h1 (ω k)))
    (fun k ω ω' h ↦ Dynamics.ifsEval_congr T h 0)
    (fun k ω ω' h ↦ Dynamics.ifsEval_congr T h 1)
    (fun k ↦ by positivity)
    (fun k ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ (k + 1)))
    (fun k ω ω' hpre hne x hx y hy ↦ by
      rw [Dynamics.ifsEval_succ, Dynamics.ifsEval_succ] at hx hy
      rw [← Dynamics.ifsEval_congr T hpre (T (ω' k) 0),
        ← Dynamics.ifsEval_congr T hpre (T (ω' k) 1)] at hy
      have hpos : (0 : ℝ) < ((1 : ℝ) / 3) ^ k := by positivity
      have hpow : ε k = ((1 : ℝ) / 3) ^ k * (1 / 3) := pow_succ _ k
      have hsub : ∀ i j : Fin 2, i ≠ j →
          (1 / 3 : ℝ) ≤ T j 0 - T i 1 ∨ (1 / 3 : ℝ) ≤ T i 0 - T j 1 := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · left; simp [T, Dynamics.middleThirdIFS_apply]; norm_num
        · right; simp [T, Dynamics.middleThirdIFS_apply]; norm_num
        · exact absurd rfl hij
      rcases hsub (ω k) (ω' k) hne with hgap | hgap
      · have := Dynamics.ifsEval_sub hslope k ω (T (ω' k) 0) (T (ω k) 1)
        have hle : ε k ≤ y - x := by nlinarith [hx.2, hy.1]
        rw [abs_sub_comm, abs_of_nonneg (by linarith [show 0 < ε k by positivity])]; exact hle
      · have := Dynamics.ifsEval_sub hslope k ω (T (ω k) 0) (T (ω' k) 1)
        have hle : ε k ≤ x - y := by nlinarith [hx.1, hy.2]
        rw [abs_of_nonneg (by linarith [show 0 < ε k by positivity])]; exact hle)
    (fun k ω ↦ Set.subset_iUnion
      (fun η : ℕ → Fin 2 ↦ Set.Icc (Dynamics.ifsEval T k η 0) (Dynamics.ifsEval T k η 1)) ω)
  have htend : Tendsto (fun k : ℕ ↦
      Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k)))
      atTop (𝓝 (Real.log 2 / Real.log 3)) := by
    have hseq : ∀ᶠ k : ℕ in atTop,
        Real.log (∏ j ∈ Finset.range k, (m j : ℝ)) / (-Real.log ((m k : ℝ) * ε k)) =
          Real.log 2 / (Real.log 3 + (Real.log 3 - Real.log 2) / (k : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hnum : Real.log (∏ _j ∈ Finset.range k, (2 : ℝ)) = (k : ℝ) * Real.log 2 := by
        rw [Finset.prod_const, Finset.card_range, Real.log_pow]
      have hden : -Real.log ((2 : ℝ) * ((1 : ℝ) / 3) ^ (k + 1)) =
          (k : ℝ) * Real.log 3 + (Real.log 3 - Real.log 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, one_div, Real.log_inv]
        push_cast; ring
      change Real.log (∏ _j ∈ Finset.range k, (2 : ℝ)) /
          (-Real.log ((2 : ℝ) * ((1 : ℝ) / 3) ^ (k + 1))) = _
      rw [hnum, hden]
      have hden_ne : Real.log 3 + (Real.log 3 - Real.log 2) / (k : ℝ) ≠ 0 := by
        have := div_pos (sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) < 3)))
          hk_pos
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]
      field_simp [hk_pos.ne', hden_ne]
    refine Filter.Tendsto.congr' (hseq.mono fun _ h ↦ h.symm) ?_
    have hadd : Tendsto (fun k : ℕ ↦ Real.log 3 + (Real.log 3 - Real.log 2) / (k : ℝ))
        atTop (𝓝 (Real.log 3 + 0)) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).const_add (Real.log 3)
    rw [add_zero] at hadd
    exact tendsto_const_nhds.div hadd (Real.log_pos (by norm_num)).ne'
  rwa [htend.liminf_eq] at hcantor

end MiddleThirdWitness

end MeasureTheory
