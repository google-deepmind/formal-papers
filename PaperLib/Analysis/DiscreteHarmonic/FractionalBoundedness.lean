module

public import PaperLib.Analysis.DiscreteHarmonic.FractionalOperators
public import PaperLib.Analysis.DiscreteHarmonic.TwoWeightMuckenhoupt
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.OffDiagonal

/-!
# Weighted Weak and Strong Boundedness of Discrete Fractional Maximal Operators

This module establishes the weighted norm inequalities for the discrete fractional maximal
operator $M_\alpha$ on $\mathbb{Z}$:

1. **One-dimensional Besicovitch overlap-2 covering lemma** (`exists_besicovitch_overlap_two_int`):
   any finite family of symmetric integer intervals $\{S_{k, N_k}\}_{k \in E}$ admits a
   subcollection covering $E$ with pointwise multiplicity at most $2$.
2. **Weighted weak-type $(1, q)$ and $(p, q)$ boundedness of $M_\alpha$**
   (`discreteIntFractionalMaximal_weak_one_q`, `discreteIntFractionalMaximal_weak_pq`): for
   $0 < \alpha < 1$, $1 \le p < 1 / \alpha$, $1 / q = 1 / p - \alpha$, and
   $\omega \in \mathcal{A}(p, q)$, $M_\alpha$ maps $\ell^p_{\omega^p}(\mathbb{Z})$ into
   $\ell^{q, \mathrm{weak}}_{\omega^q}(\mathbb{Z})$.
3. **Weighted strong-type $(p, q)$ boundedness of $M_\alpha$**
   (`discreteIntFractionalMaximal_strong_pq`, `discreteIntFractionalMaximal_real_strong_pq`): for
   $0 < \alpha < 1$, $1 < p < 1 / \alpha$, $1 / q = 1 / p - \alpha$, and
   $\omega \in \mathcal{A}(p, q)$, $M_\alpha$ is bounded from $\ell^p_{\omega^p}(\mathbb{Z})$ to
   $\ell^q_{\omega^q}(\mathbb{Z})$ via off-diagonal Marcinkiewicz interpolation.

## References

- B. Muckenhoupt and R. L. Wheeden, *Weighted norm inequalities for fractional integrals*,
  Trans. Amer. Math. Soc. **192** (1974), 261–274.
- X. B. Hao, S. Yang, and B. D. Li, *Estimates of discrete Riesz potentials on discrete weighted
  Lebesgue spaces*, Ann. Funct. Anal. **15** (2024), 51.
* Xiong Hu, Xuebing Hao, Baode Li, *Endpoint estimates of discrete fractional operators on
  discrete weighted Lebesgue spaces*, arXiv:2412.19402 (2024) (source licensed under CC BY 4.0).
-/

open scoped ENNReal NNReal

namespace MeasureTheory

public section

/-! ### 1. One-Dimensional Besicovitch Overlap-2 Covering Lemma on `ℤ` -/

private lemma exists_besicovitch_aux (N : ℤ → ℕ) :
    ∀ (n : ℕ) (E U F : Finset ℤ),
      U.card ≤ n →
      U ⊆ E →
      E ⊆ U ∪ F.biUnion (fun k ↦ discreteSymmInterval k (N k)) →
      F ⊆ E →
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b →
        (N b ≤ N a ∧ b ∉ discreteSymmInterval a (N a)) ∨
        (N a ≤ N b ∧ a ∉ discreteSymmInterval b (N b))) →
      (∀ a ∈ F, ∀ u ∈ U, N u ≤ N a ∧ u ∉ discreteSymmInterval a (N a)) →
      ∃ F' ⊆ E,
        E ⊆ F'.biUnion (fun k ↦ discreteSymmInterval k (N k)) ∧
        ∀ a ∈ F', ∀ b ∈ F', a ≠ b →
          (N b ≤ N a ∧ b ∉ discreteSymmInterval a (N a)) ∨
          (N a ≤ N b ∧ a ∉ discreteSymmInterval b (N b))
  | 0, E, U, F, hU0, _, hcov, hFE, hFF, _ => by
    have hUempty : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU0)
    subst hUempty
    simp only [Finset.empty_union] at hcov
    exact ⟨F, hFE, hcov, hFF⟩
  | n + 1, E, U, F, hUn, hUE, hcov, hFE, hFF, hFU => by
    by_cases hU : U.Nonempty
    · obtain ⟨k, hkU, hkmax⟩ := Finset.exists_max_image U N hU
      have hkE : k ∈ E := hUE hkU
      let U' : Finset ℤ := U.filter (fun u ↦ u ∉ discreteSymmInterval k (N k))
      let F' : Finset ℤ := insert k F
      have hk_not_U' : k ∉ U' := by
        simp [U']
      have hU'sub : U' ⊂ U := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ U, ?_⟩
        intro heq
        exact hk_not_U' (heq ▸ hkU)
      have hU'card : U'.card ≤ n := by
        have := Finset.card_lt_card hU'sub
        omega
      have hcov' : E ⊆ U' ∪ F'.biUnion (fun j ↦ discreteSymmInterval j (N j)) := by
        intro x hxE
        rcases Finset.mem_union.mp (hcov hxE) with hxU | hxF
        · by_cases hxk : x ∈ discreteSymmInterval k (N k)
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨k, Finset.mem_insert_self k F, hxk⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxU, hxk⟩)
        · obtain ⟨a, haF, hxa⟩ := Finset.mem_biUnion.mp hxF
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨a, Finset.mem_insert_of_mem haF, hxa⟩)
      have hF'E : F' ⊆ E := Finset.insert_subset hkE hFE
      have hF'F' : ∀ a ∈ F', ∀ b ∈ F', a ≠ b →
          (N b ≤ N a ∧ b ∉ discreteSymmInterval a (N a)) ∨
          (N a ≤ N b ∧ a ∉ discreteSymmInterval b (N b)) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haF <;>
          rcases Finset.mem_insert.mp hb with rfl | hbF
        · exact absurd rfl hab
        · exact Or.inr (hFU b hbF a hkU)
        · exact Or.inl (hFU a haF b hkU)
        · exact hFF a haF b hbF hab
      have hF'U' : ∀ a ∈ F', ∀ u ∈ U', N u ≤ N a ∧ u ∉ discreteSymmInterval a (N a) := by
        intro a ha u hu
        have hu' := Finset.mem_filter.mp hu
        rcases Finset.mem_insert.mp ha with rfl | haF
        · exact ⟨hkmax u hu'.1, hu'.2⟩
        · exact hFU a haF u hu'.1
      exact exists_besicovitch_aux N n E U' F' hU'card ((Finset.filter_subset _ U).trans hUE)
        hcov' hF'E hF'F' hF'U'
    · rw [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      simp only [Finset.empty_union] at hcov
      exact ⟨F, hFE, hcov, hFF⟩

/-- **One-dimensional discrete Besicovitch covering lemma**: given any finite subset `E ⊂ ℤ` and a
radius assignment `N : ℤ → ℕ`, there exists `F ⊆ E` whose symmetric intervals cover `E` with
pointwise overlap at most `2`. -/
theorem exists_besicovitch_overlap_two_int (E : Finset ℤ) (N : ℤ → ℕ) :
    ∃ F ⊆ E,
      E ⊆ F.biUnion (fun k ↦ discreteSymmInterval k (N k)) ∧
      ∀ m : ℤ, (F.filter (fun k ↦ m ∈ discreteSymmInterval k (N k))).card ≤ 2 := by
  obtain ⟨F, hFE, hcov, hFF⟩ :=
    exists_besicovitch_aux N E.card E E ∅ le_rfl Finset.Subset.rfl (by simp)
      (Finset.empty_subset E) (by simp) (by simp)
  refine ⟨F, hFE, hcov, fun m ↦ ?_⟩
  let Fm := F.filter (fun k ↦ m ∈ discreteSymmInterval k (N k))
  let Fleft := Fm.filter (fun k ↦ k ≤ m)
  let Fright := Fm.filter (fun k ↦ ¬ k ≤ m)
  have hcard_split : Fm.card = Fleft.card + Fright.card := by
    have hunion : Fm = Fleft ∪ Fright := by
      ext k; simp only [Fleft, Fright, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Fleft Fright :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hleft_le : Fleft.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    by_contra hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have haF := (Finset.mem_filter.mp ha'.1).1
    have hbF := (Finset.mem_filter.mp hb'.1).1
    have hma := mem_discreteSymmInterval.mp (Finset.mem_filter.mp ha'.1).2
    have hmb := mem_discreteSymmInterval.mp (Finset.mem_filter.mp hb'.1).2
    have hle_a : a ≤ m := ha'.2
    have hle_b : b ≤ m := hb'.2
    rcases hFF a haF b hbF hab with ⟨hN, hnot⟩ | ⟨hN, hnot⟩
    · apply hnot; rw [mem_discreteSymmInterval]; omega
    · apply hnot; rw [mem_discreteSymmInterval]; omega
  have hright_le : Fright.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    by_contra hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have haF := (Finset.mem_filter.mp ha'.1).1
    have hbF := (Finset.mem_filter.mp hb'.1).1
    have hma := mem_discreteSymmInterval.mp (Finset.mem_filter.mp ha'.1).2
    have hmb := mem_discreteSymmInterval.mp (Finset.mem_filter.mp hb'.1).2
    have hgt_a : m < a := lt_of_not_ge ha'.2
    have hgt_b : m < b := lt_of_not_ge hb'.2
    rcases hFF a haF b hbF hab with ⟨hN, hnot⟩ | ⟨hN, hnot⟩
    · apply hnot; rw [mem_discreteSymmInterval]; omega
    · apply hnot; rw [mem_discreteSymmInterval]; omega
  dsimp [Fm] at hcard_split
  omega

/-! ### 2. Weighted Weak-Type `(1, q)` and `(p, q)` Boundedness of `M_α` -/

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, f i ^ r ≤ (∑ i ∈ s, f i) ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set S : ℝ := ∑ i ∈ s, f i
  have hS0 : 0 ≤ S := Finset.sum_nonneg hf
  by_cases hSeq : S = 0
  · have hzero : ∀ i ∈ s, f i = 0 := fun i hi ↦
      le_antisymm ((Finset.single_le_sum hf hi).trans_eq hSeq) (hf i hi)
    rw [hSeq, Real.zero_rpow hr0.ne']
    have hsum_zero : ∑ i ∈ s, f i ^ r = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Real.zero_rpow hr0.ne']
    exact hsum_zero.le
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSeq)
    have hterm : ∀ i ∈ s, (f i / S) ^ r ≤ f i / S := fun i hi ↦
      Real.rpow_le_self_of_le_one (div_nonneg (hf i hi) hSpos.le)
        ((div_le_one hSpos).mpr (Finset.single_le_sum hf hi)) hr
    have hsum1 : ∑ i ∈ s, (f i / S) ^ r ≤ 1 := by
      calc ∑ i ∈ s, (f i / S) ^ r
          ≤ ∑ i ∈ s, f i / S := Finset.sum_le_sum hterm
        _ = (∑ i ∈ s, f i) / S := (Finset.sum_div s f S).symm
        _ = 1 := div_self hSpos.ne'
    have hmul := mul_le_mul_of_nonneg_right hsum1 (Real.rpow_pos_of_pos hSpos r).le
    rw [one_mul, Finset.sum_mul] at hmul
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans hmul
    rw [Real.div_rpow (hf i hi) hSpos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hSpos r).ne']

private lemma overlap_two_sum_le {F : Finset ℤ} {N : ℤ → ℕ} {g : ℤ → ℝ}
    (hg : ∀ j, 0 ≤ g j) (hsum : Summable g)
    (hov : ∀ m : ℤ, (F.filter (fun k ↦ m ∈ discreteSymmInterval k (N k))).card ≤ 2) :
    ∑ k ∈ F, ∑ j ∈ discreteSymmInterval k (N k), g j ≤ 2 * ∑' j : ℤ, g j := by
  let U : Finset ℤ := F.biUnion (fun k ↦ discreteSymmInterval k (N k))
  have hswap : ∑ k ∈ F, ∑ j ∈ discreteSymmInterval k (N k), g j =
      ∑ j ∈ U, ((F.filter (fun k ↦ j ∈ discreteSymmInterval k (N k))).card : ℝ) * g j := by
    calc ∑ k ∈ F, ∑ j ∈ discreteSymmInterval k (N k), g j
        = ∑ k ∈ F, ∑ j ∈ U, if j ∈ discreteSymmInterval k (N k) then g j else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [← Finset.sum_filter, show U.filter (fun j ↦ j ∈ discreteSymmInterval k (N k)) =
            discreteSymmInterval k (N k) by
              ext j
              simp only [U, Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
              exact fun hj ↦ ⟨k, hk, hj⟩]
      _ = ∑ j ∈ U, ∑ k ∈ F, if j ∈ discreteSymmInterval k (N k) then g j else 0 :=
          Finset.sum_comm
      _ = ∑ j ∈ U, ((F.filter (fun k ↦ j ∈ discreteSymmInterval k (N k))).card : ℝ) * g j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc ∑ k ∈ F, ∑ j ∈ discreteSymmInterval k (N k), g j
      = ∑ j ∈ U, ((F.filter (fun k ↦ j ∈ discreteSymmInterval k (N k))).card : ℝ) * g j := hswap
    _ ≤ ∑ j ∈ U, 2 * g j := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hg j)
        exact_mod_cast hov j
    _ = 2 * ∑ j ∈ U, g j := (Finset.mul_sum U g 2).symm
    _ ≤ 2 * ∑' j : ℤ, g j :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum U fun j _ ↦ hg j) zero_le_two

private lemma discreteWeightMeasure_superlevel_eq_iSup {v : ℤ → ℝ} (hv : ∀ k, 0 ≤ v k)
    (P : ℤ → Prop) [DecidablePred P] :
    discreteWeightMeasure v {k : ℤ | P k} =
      ⨆ M : ℕ, ENNReal.ofReal
        (∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter P, v k) := by
  rw [discreteWeightMeasure_def, withDensity_apply _ (MeasurableSet.of_discrete),
    ← lintegral_indicator (MeasurableSet.of_discrete), lintegral_count]
  have htsum : ∑' k : ℤ, ({k : ℤ | P k}.indicator (fun j ↦ ENNReal.ofReal (v j)) k) =
      ⨆ M : ℕ, ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        {k : ℤ | P k}.indicator (fun j ↦ ENNReal.ofReal (v j)) k := by
    refine le_antisymm ?_ ?_
    · rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      let M : ℕ := F.sup (fun k ↦ k.natAbs)
      refine le_iSup_of_le M (Finset.sum_le_sum_of_subset fun k hkF ↦ ?_)
      rw [Finset.mem_Icc]
      have hle : k.natAbs ≤ M := Finset.le_sup (f := fun k ↦ k.natAbs) hkF
      have habs : ((k.natAbs : ℤ)) = |k| := (Int.abs_eq_natAbs k).symm
      omega
    · refine iSup_le fun M ↦ sum_le_tsum _
  rw [htsum]
  refine iSup_congr fun M ↦ ?_
  simp_rw [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [← Finset.sum_filter, ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hv k)]

/-- **Weighted weak-type `(1, q)` inequality for `M_α`**: for `0 < α < 1`, `1 / q = 1 - α`, and
`ω ∈ A(1, q)`,
`λ * (∑_{M_α x(k) > λ} ω(k)^q)^{1/q} ≤ 2 * ‖ω‖_{A(1, q)} * ∑_{k ∈ ℤ} |x(k)| ω(k)`. -/
theorem discreteIntFractionalMaximal_weak_one_q {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq : 1 / q = 1 - α) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hA : IsDiscreteA1q q ω)
    {x : ℤ → ℝ} (hx : Summable (fun k ↦ |x k| * ω k)) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        (discreteWeightMeasure (fun k ↦ ω k ^ q)
          {k : ℤ | ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k}) ^ (1 / q) ≤
      ENNReal.ofReal (2 * discreteA1qNorm q ω * ∑' k : ℤ, |x k| * ω k) := by
  classical
  have hq_inv_pos : 0 < 1 / q := by linarith
  have hq_pos : 0 < q := one_div_pos.mp hq_inv_pos
  have hq_gt : 1 < q := by
    have h1 : 1 < 1 / (1 / q) := (one_lt_div hq_inv_pos).mpr (by linarith)
    rwa [one_div_div, div_one] at h1
  have hA_nonneg : 0 ≤ discreteA1qNorm q ω := by
    rw [discreteA1qNorm_def]; exact ENNReal.toReal_nonneg
  have hx_nonneg : 0 ≤ ∑' k : ℤ, |x k| * ω k :=
    tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _) (hω.nonneg k)
  rw [discreteWeightMeasure_superlevel_eq_iSup (fun k ↦ Real.rpow_nonneg (hω.nonneg k) q)]
  have hsupp_sup : (⨆ M : ℕ, ENNReal.ofReal
      (∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter
        (fun k ↦ ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k), ω k ^ q)) ^ (1 / q) =
      ⨆ M : ℕ, (ENNReal.ofReal
        (∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter
          (fun k ↦ ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k),
          ω k ^ q)) ^ (1 / q) := by
    refine Monotone.map_iSup_of_continuousAt
      (f := fun z : ℝ≥0∞ ↦ z ^ (1 / q))
      (ENNReal.continuous_rpow_const.continuousAt)
      (fun a b hab ↦ ENNReal.rpow_le_rpow hab (one_div_nonneg.mpr hq_pos.le))
      (ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos))
  rw [hsupp_sup, ENNReal.mul_iSup]
  refine iSup_le fun M ↦ ?_
  let EM : Finset ℤ := (Finset.Icc (-(M : ℤ)) M).filter
    (fun k ↦ ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k)
  have hex : ∀ k : ℤ, ∃ N : ℕ,
      k ∈ EM → t * ((discreteSymmInterval k N).card : ℝ) ^ (1 - α) <
        ∑ j ∈ discreteSymmInterval k N, |x j| := by
    intro k
    by_cases hk : k ∈ EM
    · have hlt : ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k :=
        (Finset.mem_filter.mp hk).2
      rw [discreteIntFractionalMaximalENorm_def, lt_iSup_iff] at hlt
      obtain ⟨N, hN⟩ := hlt
      have hlt' : t < (∑ j ∈ discreteSymmInterval k N, |x j|) /
          ((discreteSymmInterval k N).card : ℝ) ^ (1 - α) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp hN
      have hden : 0 < ((discreteSymmInterval k N).card : ℝ) ^ (1 - α) := by
        rw [card_discreteSymmInterval]; positivity
      exact ⟨N, fun _ ↦ (lt_div_iff₀ hden).mp hlt'⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose N hN using hex
  obtain ⟨F, hFEM, hcov, hov⟩ := exists_besicovitch_overlap_two_int EM N
  have hEM_sum : ∑ m ∈ EM, ω m ^ q ≤
      ∑ k ∈ F, ∑ m ∈ discreteSymmInterval k (N k), ω m ^ q := by
    let U : Finset ℤ := F.biUnion (fun k ↦ discreteSymmInterval k (N k))
    calc ∑ m ∈ EM, ω m ^ q
        ≤ ∑ m ∈ U, ω m ^ q :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ Real.rpow_nonneg (hω.nonneg _) q
      _ ≤ ∑ m ∈ U, ∑ k ∈ F,
            if m ∈ discreteSymmInterval k (N k) then ω m ^ q else 0 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          obtain ⟨k, hkF, hmk⟩ := Finset.mem_biUnion.mp hm
          exact (ite_eq_left hmk).symm.trans_le
            (Finset.single_le_sum
              (f := fun k ↦ if m ∈ discreteSymmInterval k (N k) then ω m ^ q else 0)
              (fun _ _ ↦ by
                split_ifs
                · exact Real.rpow_nonneg (hω.nonneg m) q
                · exact le_rfl) hkF)
      _ = ∑ k ∈ F, ∑ m ∈ U,
            if m ∈ discreteSymmInterval k (N k) then ω m ^ q else 0 := Finset.sum_comm
      _ = ∑ k ∈ F, ∑ m ∈ discreteSymmInterval k (N k), ω m ^ q := by
          refine Finset.sum_congr rfl fun k hkF ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext m
          simp only [U, Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
          exact fun hm ↦ ⟨k, hkF, hm⟩
  have hsingle_k : ∀ k ∈ F,
      ∑ m ∈ discreteSymmInterval k (N k), ω m ^ q ≤
        (discreteA1qNorm q ω / t * ∑ j ∈ discreteSymmInterval k (N k), |x j| * ω j) ^ q := by
    intro k hkF
    set S := discreteSymmInterval k (N k)
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
      dsimp [S]; rw [card_discreteSymmInterval]; positivity
    have hratio_gt : 1 < (∑ j ∈ S, |x j|) / (t * (S.card : ℝ) ^ (1 - α)) := by
      have h1 := hN k (hFEM hkF)
      exact (one_lt_div (mul_pos ht (Real.rpow_pos_of_pos hcard_pos _))).mpr h1
    have hprod_le : (discreteWeightSum (fun j ↦ ω j ^ q) S) ^ (1 / q) *
        ((∑ j ∈ S, |x j|) / (t * (S.card : ℝ) ^ (1 - α))) ≤
        discreteA1qNorm q ω / t * ∑ j ∈ S, |x j| * ω j := by
      rw [discreteWeightSum_def]
      have hcard_rpow : (S.card : ℝ) ^ (1 - α) = (S.card : ℝ) ^ (1 / q) := by rw [hq]
      have havg_nonneg : 0 ≤ ((∑ m ∈ S, ω m ^ q) / (S.card : ℝ)) ^ (1 / q) :=
        Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
          (hω.nonneg _) q) hcard_pos.le) _
      calc (∑ m ∈ S, ω m ^ q) ^ (1 / q) * ((∑ j ∈ S, |x j|) / (t * (S.card : ℝ) ^ (1 - α)))
          = (((∑ m ∈ S, ω m ^ q) / (S.card : ℝ)) ^ (1 / q) * ∑ j ∈ S, |x j|) / t := by
            rw [hcard_rpow, Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
              (hω.nonneg _) q) hcard_pos.le]
            field_simp [ht.ne', (Real.rpow_pos_of_pos hcard_pos (1 / q)).ne']
        _ = (∑ j ∈ S, (|x j| * ω j) *
              (((∑ m ∈ S, ω m ^ q) / (S.card : ℝ)) ^ (1 / q) * (ω j)⁻¹)) / t := by
            rw [Finset.mul_sum]
            refine div_left_inj₀ ht.ne' |>.mpr (Finset.sum_congr rfl fun j _ ↦ ?_)
            calc ((∑ m ∈ S, ω m ^ q) / (S.card : ℝ)) ^ (1 / q) * |x j|
                = ((∑ m ∈ S, ω m ^ q) / (S.card : ℝ)) ^ (1 / q) *
                    ((|x j| * ω j) * (ω j)⁻¹) := by
                  rw [mul_assoc, mul_inv_cancel₀ (hω.ne_zero j), mul_one]
              _ = (|x j| * ω j) *
                    (((∑ m ∈ S, ω m ^ q) / (S.card : ℝ)) ^ (1 / q) * (ω j)⁻¹) := by ring
        _ ≤ (∑ j ∈ S, (|x j| * ω j) * discreteA1qNorm q ω) / t := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj ↦ ?_) ht.le
            exact mul_le_mul_of_nonneg_left
              (hA.term_le_norm (isDiscreteInterval_discreteSymmInterval k (N k)) hj)
              (mul_nonneg (abs_nonneg _) (hω.nonneg j))
        _ = discreteA1qNorm q ω / t * ∑ j ∈ S, |x j| * ω j := by
            rw [← Finset.sum_mul]; ring
    have hw_nonneg : 0 ≤ ∑ m ∈ S, ω m ^ q :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hω.nonneg _) q
    calc ∑ m ∈ S, ω m ^ q
        = ((∑ m ∈ S, ω m ^ q) ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul hw_nonneg, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      _ ≤ ((∑ m ∈ S, ω m ^ q) ^ (1 / q) *
            ((∑ j ∈ S, |x j|) / (t * (S.card : ℝ) ^ (1 - α)))) ^ q := by
          refine Real.rpow_le_rpow (Real.rpow_nonneg hw_nonneg _) ?_ hq_pos.le
          exact le_mul_of_one_le_right (Real.rpow_nonneg hw_nonneg _) hratio_gt.le
      _ ≤ (discreteA1qNorm q ω / t * ∑ j ∈ S, |x j| * ω j) ^ q :=
          Real.rpow_le_rpow (by positivity) hprod_le hq_pos.le
  have hreal_bound : t * (∑ m ∈ EM, ω m ^ q) ^ (1 / q) ≤
      2 * discreteA1qNorm q ω * ∑' j : ℤ, |x j| * ω j := by
    have hsum_q : ∑ m ∈ EM, ω m ^ q ≤
        (2 * discreteA1qNorm q ω / t * ∑' j : ℤ, |x j| * ω j) ^ q := by
      calc ∑ m ∈ EM, ω m ^ q
          ≤ ∑ k ∈ F, ∑ m ∈ discreteSymmInterval k (N k), ω m ^ q := hEM_sum
        _ ≤ ∑ k ∈ F, (discreteA1qNorm q ω / t *
              ∑ j ∈ discreteSymmInterval k (N k), |x j| * ω j) ^ q :=
            Finset.sum_le_sum hsingle_k
        _ ≤ (∑ k ∈ F, discreteA1qNorm q ω / t *
              ∑ j ∈ discreteSymmInterval k (N k), |x j| * ω j) ^ q :=
            sum_rpow_le_rpow_sum F (fun _ _ ↦ mul_nonneg (div_nonneg hA_nonneg ht.le)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (hω.nonneg _))) hq_gt.le
        _ = (discreteA1qNorm q ω / t *
              ∑ k ∈ F, ∑ j ∈ discreteSymmInterval k (N k), |x j| * ω j) ^ q := by
            rw [← Finset.mul_sum]
        _ ≤ (discreteA1qNorm q ω / t * (2 * ∑' j : ℤ, |x j| * ω j)) ^ q := by
            refine Real.rpow_le_rpow (mul_nonneg (div_nonneg hA_nonneg ht.le)
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                mul_nonneg (abs_nonneg _) (hω.nonneg _))) ?_ hq_pos.le
            exact mul_le_mul_of_nonneg_left
              (overlap_two_sum_le (fun j ↦ mul_nonneg (abs_nonneg _) (hω.nonneg j)) hx hov)
              (div_nonneg hA_nonneg ht.le)
        _ = (2 * discreteA1qNorm q ω / t * ∑' j : ℤ, |x j| * ω j) ^ q := by
            congr 1; ring
    have hrpow_q := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hω.nonneg _) q)
      hsum_q (one_div_nonneg.mpr hq_pos.le)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hrpow_q
    have hmul := mul_le_mul_of_nonneg_left hrpow_q ht.le
    calc t * (∑ m ∈ EM, ω m ^ q) ^ (1 / q)
        ≤ t * (2 * discreteA1qNorm q ω / t * ∑' j : ℤ, |x j| * ω j) := hmul
      _ = 2 * discreteA1qNorm q ω * ∑' j : ℤ, |x j| * ω j := by field_simp [ht.ne']
  have hofReal_em : ENNReal.ofReal (∑ m ∈ EM, ω m ^ q) ^ (1 / q) =
      ENNReal.ofReal ((∑ m ∈ EM, ω m ^ q) ^ (1 / q)) :=
    ENNReal.ofReal_rpow_of_nonneg (x := ∑ m ∈ EM, ω m ^ q)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hω.nonneg _) q)
      (one_div_nonneg.mpr hq_pos.le)
  change ENNReal.ofReal t * ENNReal.ofReal (∑ m ∈ EM, ω m ^ q) ^ (1 / q) ≤
    ENNReal.ofReal (2 * discreteA1qNorm q ω * ∑' k : ℤ, |x k| * ω k)
  rw [hofReal_em, ← ENNReal.ofReal_mul ht.le]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-- **Weighted weak-type `(p, q)` inequality for `M_α`**: for `0 < α < 1`, `1 < p < 1 / α`,
`1 / q = 1 / p - α`, and `ω ∈ A(p, q)`,
`λ * (∑_{M_α x(k) > λ} ω(k)^q)^{1/q} ≤ 2^{1/p} * ‖ω‖_{A(p, q)} * (∑_{k ∈ ℤ} |x(k)|^p ω(k)^p)^{1/p}`.
-/
theorem discreteIntFractionalMaximal_weak_pq {α p q : ℝ} (hα0 : 0 < α) (hp1 : 1 < p)
    (hpα : p < 1 / α) (hq : 1 / q = 1 / p - α)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hA : IsDiscreteApq p q ω)
    {x : ℤ → ℝ} (hx : Summable (fun k ↦ |x k| ^ p * ω k ^ p)) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t *
        (discreteWeightMeasure (fun k ↦ ω k ^ q)
          {k : ℤ | ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k}) ^ (1 / q) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 / p) * discreteApqNorm p q ω *
        (∑' k : ℤ, |x k| ^ p * ω k ^ p) ^ (1 / p)) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hα1 : α < 1 := by
    have h1 : α < 1 / p := (lt_one_div hp0 hα0).mp hpα
    have h2 : 1 / p < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1
    linarith
  have hq_inv_pos : 0 < 1 / q := by
    have : α < 1 / p := (lt_one_div hp0 hα0).mp hpα
    linarith
  have hq_pos : 0 < q := one_div_pos.mp hq_inv_pos
  have hpq_le : p ≤ q := (one_div_le_one_div hq_pos hp0).mp (by linarith)
  have hqp_ge : 1 ≤ q / p := (one_le_div hp0).mpr hpq_le
  have hA_nonneg : 0 ≤ discreteApqNorm p q ω := by
    rw [discreteApqNorm_def]; exact ENNReal.toReal_nonneg
  have hsum_nonneg : 0 ≤ ∑' k : ℤ, |x k| ^ p * ω k ^ p :=
    tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      (Real.rpow_nonneg (hω.nonneg k) p)
  rw [discreteWeightMeasure_superlevel_eq_iSup (fun k ↦ Real.rpow_nonneg (hω.nonneg k) q)]
  have hsupp_sup : (⨆ M : ℕ, ENNReal.ofReal
      (∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter
        (fun k ↦ ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k), ω k ^ q)) ^ (1 / q) =
      ⨆ M : ℕ, (ENNReal.ofReal
        (∑ k ∈ (Finset.Icc (-(M : ℤ)) M).filter
          (fun k ↦ ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k),
          ω k ^ q)) ^ (1 / q) := by
    refine Monotone.map_iSup_of_continuousAt
      (f := fun z : ℝ≥0∞ ↦ z ^ (1 / q))
      (ENNReal.continuous_rpow_const.continuousAt)
      (fun a b hab ↦ ENNReal.rpow_le_rpow hab (one_div_nonneg.mpr hq_pos.le))
      (ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos))
  rw [hsupp_sup, ENNReal.mul_iSup]
  refine iSup_le fun M ↦ ?_
  let EM : Finset ℤ := (Finset.Icc (-(M : ℤ)) M).filter
    (fun k ↦ ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k)
  have hex : ∀ k : ℤ, ∃ N : ℕ,
      k ∈ EM → t * ((discreteSymmInterval k N).card : ℝ) ^ (1 - α) <
        ∑ j ∈ discreteSymmInterval k N, |x j| := by
    intro k
    by_cases hk : k ∈ EM
    · have hlt : ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k :=
        (Finset.mem_filter.mp hk).2
      rw [discreteIntFractionalMaximalENorm_def, lt_iSup_iff] at hlt
      obtain ⟨N, hN⟩ := hlt
      have hlt' : t < (∑ j ∈ discreteSymmInterval k N, |x j|) /
          ((discreteSymmInterval k N).card : ℝ) ^ (1 - α) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le).mp hN
      have hden : 0 < ((discreteSymmInterval k N).card : ℝ) ^ (1 - α) := by
        rw [card_discreteSymmInterval]; positivity
      exact ⟨N, fun _ ↦ (lt_div_iff₀ hden).mp hlt'⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose N hN using hex
  obtain ⟨F, hFEM, hcov, hov⟩ := exists_besicovitch_overlap_two_int EM N
  have hEM_sum : ∑ m ∈ EM, ω m ^ q ≤
      ∑ k ∈ F, ∑ m ∈ discreteSymmInterval k (N k), ω m ^ q := by
    let U : Finset ℤ := F.biUnion (fun k ↦ discreteSymmInterval k (N k))
    calc ∑ m ∈ EM, ω m ^ q
        ≤ ∑ m ∈ U, ω m ^ q :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ Real.rpow_nonneg (hω.nonneg _) q
      _ ≤ ∑ m ∈ U, ∑ k ∈ F,
            if m ∈ discreteSymmInterval k (N k) then ω m ^ q else 0 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          obtain ⟨k, hkF, hmk⟩ := Finset.mem_biUnion.mp hm
          exact (ite_eq_left hmk).symm.trans_le
            (Finset.single_le_sum
              (f := fun k ↦ if m ∈ discreteSymmInterval k (N k) then ω m ^ q else 0)
              (fun _ _ ↦ by
                split_ifs
                · exact Real.rpow_nonneg (hω.nonneg m) q
                · exact le_rfl) hkF)
      _ = ∑ k ∈ F, ∑ m ∈ U,
            if m ∈ discreteSymmInterval k (N k) then ω m ^ q else 0 := Finset.sum_comm
      _ = ∑ k ∈ F, ∑ m ∈ discreteSymmInterval k (N k), ω m ^ q := by
          refine Finset.sum_congr rfl fun k hkF ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext m
          simp only [U, Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
          exact fun hm ↦ ⟨k, hkF, hm⟩
  set p' : ℝ := Real.conjExponent p
  have hp_conj : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp1
  have hsingle_k : ∀ k ∈ F,
      ∑ m ∈ discreteSymmInterval k (N k), ω m ^ q ≤
        ((discreteApqNorm p q ω / t) ^ p *
          ∑ j ∈ discreteSymmInterval k (N k), |x j| ^ p * ω j ^ p) ^ (q / p) := by
    intro k hkF
    set S := discreteSymmInterval k (N k)
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
      dsimp [S]; rw [card_discreteSymmInterval]; positivity
    have hratio_gt : 1 < (∑ j ∈ S, |x j|) / (t * (S.card : ℝ) ^ (1 - α)) := by
      have h1 := hN k (hFEM hkF)
      exact (one_lt_div (mul_pos ht (Real.rpow_pos_of_pos hcard_pos _))).mpr h1
    have hA_term' : ((∑ j ∈ S, ω j ^ q) / (S.card : ℝ)) ^ (1 / q) *
        ((∑ j ∈ S, ω j ^ (-p')) / (S.card : ℝ)) ^ (1 / p') ≤ discreteApqNorm p q ω :=
      hA.term_le_norm (isDiscreteInterval_discreteSymmInterval k (N k))
    have hholder : ∑ j ∈ S, |x j| ≤
        (∑ j ∈ S, |x j| ^ p * ω j ^ p) ^ (1 / p) *
          (∑ j ∈ S, ω j ^ (-p')) ^ (1 / p') := by
      have hh := Real.inner_le_Lp_mul_Lq S (fun j ↦ |x j| * ω j) (fun j ↦ (ω j)⁻¹) hp_conj
      have h1 : ∑ j ∈ S, |x j| = ∑ j ∈ S, (|x j| * ω j) * (ω j)⁻¹ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, mul_inv_cancel₀ (hω.ne_zero j), mul_one]
      have h2 : ∑ j ∈ S, |(|x j| * ω j)| ^ p = ∑ j ∈ S, |x j| ^ p * ω j ^ p := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_abs, abs_of_nonneg (hω.nonneg j),
          Real.mul_rpow (abs_nonneg _) (hω.nonneg j)]
      have h3 : ∑ j ∈ S, |(ω j)⁻¹| ^ p' = ∑ j ∈ S, ω j ^ (-p') := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_inv, abs_of_nonneg (hω.nonneg j), ← Real.rpow_neg_one,
          ← Real.rpow_mul (hω.nonneg j), neg_one_mul]
      rw [← h1, h2, h3] at hh
      exact hh
    have hexp_id : 1 - α = 1 / q + 1 / p' := by
      have hinv : 1 / p + 1 / p' = 1 := by simpa [one_div] using hp_conj.inv_add_inv_eq_one
      linarith
    have hprod_le : (discreteWeightSum (fun j ↦ ω j ^ q) S) ^ (1 / q) *
        ((∑ j ∈ S, |x j|) / (t * (S.card : ℝ) ^ (1 - α))) ≤
        discreteApqNorm p q ω / t * (∑ j ∈ S, |x j| ^ p * ω j ^ p) ^ (1 / p) := by
      rw [discreteWeightSum_def]
      calc (∑ m ∈ S, ω m ^ q) ^ (1 / q) * ((∑ j ∈ S, |x j|) / (t * (S.card : ℝ) ^ (1 - α)))
          ≤ (∑ m ∈ S, ω m ^ q) ^ (1 / q) *
              (((∑ j ∈ S, |x j| ^ p * ω j ^ p) ^ (1 / p) *
                (∑ j ∈ S, ω j ^ (-p')) ^ (1 / p')) / (t * (S.card : ℝ) ^ (1 - α))) := by
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hholder
                (mul_nonneg ht.le (Real.rpow_nonneg hcard_pos.le _)))
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hω.nonneg _) q) _)
        _ = (((∑ m ∈ S, ω m ^ q) / (S.card : ℝ)) ^ (1 / q) *
              ((∑ j ∈ S, ω j ^ (-p')) / (S.card : ℝ)) ^ (1 / p')) *
              (∑ j ∈ S, |x j| ^ p * ω j ^ p) ^ (1 / p) / t := by
            rw [Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hω.nonneg _) q)
                  hcard_pos.le,
                Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hω.nonneg _) (-p'))
                  hcard_pos.le,
                hexp_id, Real.rpow_add hcard_pos]
            field_simp [ht.ne', (Real.rpow_pos_of_pos hcard_pos (1 / q)).ne',
              (Real.rpow_pos_of_pos hcard_pos (1 / p')).ne']
        _ ≤ discreteApqNorm p q ω * (∑ j ∈ S, |x j| ^ p * ω j ^ p) ^ (1 / p) / t := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hA_term'
                (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
                  (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hω.nonneg _) p)) _))
              ht.le
        _ = discreteApqNorm p q ω / t * (∑ j ∈ S, |x j| ^ p * ω j ^ p) ^ (1 / p) := by ring
    have hw_nonneg : 0 ≤ ∑ m ∈ S, ω m ^ q :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hω.nonneg _) q
    have hrhs_eq : (discreteApqNorm p q ω / t *
        (∑ j ∈ S, |x j| ^ p * ω j ^ p) ^ (1 / p)) ^ q =
        ((discreteApqNorm p q ω / t) ^ p * ∑ j ∈ S, |x j| ^ p * ω j ^ p) ^ (q / p) := by
      have hS_nonneg : 0 ≤ ∑ j ∈ S, |x j| ^ p * ω j ^ p :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (Real.rpow_nonneg (hω.nonneg _) p)
      rw [Real.mul_rpow (div_nonneg hA_nonneg ht.le) (Real.rpow_nonneg hS_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg (div_nonneg hA_nonneg ht.le) p) hS_nonneg,
        ← Real.rpow_mul (div_nonneg hA_nonneg ht.le),
        ← Real.rpow_mul hS_nonneg]
      congr 1
      · congr 1; field_simp [hp0.ne']
      · congr 1; field_simp [hp0.ne']
    calc ∑ m ∈ S, ω m ^ q
        = ((∑ m ∈ S, ω m ^ q) ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul hw_nonneg, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      _ ≤ ((∑ m ∈ S, ω m ^ q) ^ (1 / q) *
            ((∑ j ∈ S, |x j|) / (t * (S.card : ℝ) ^ (1 - α)))) ^ q := by
          refine Real.rpow_le_rpow (Real.rpow_nonneg hw_nonneg _) ?_ hq_pos.le
          exact le_mul_of_one_le_right (Real.rpow_nonneg hw_nonneg _) hratio_gt.le
      _ ≤ (discreteApqNorm p q ω / t * (∑ j ∈ S, |x j| ^ p * ω j ^ p) ^ (1 / p)) ^ q :=
          Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hw_nonneg _)
            (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (mul_nonneg ht.le (Real.rpow_nonneg hcard_pos.le _)))) hprod_le hq_pos.le
      _ = ((discreteApqNorm p q ω / t) ^ p * ∑ j ∈ S, |x j| ^ p * ω j ^ p) ^ (q / p) := hrhs_eq
  have hreal_bound : t * (∑ m ∈ EM, ω m ^ q) ^ (1 / q) ≤
      (2 : ℝ) ^ (1 / p) * discreteApqNorm p q ω *
        (∑' j : ℤ, |x j| ^ p * ω j ^ p) ^ (1 / p) := by
    have hsum_q : ∑ m ∈ EM, ω m ^ q ≤
        ((discreteApqNorm p q ω / t) ^ p * (2 * ∑' j : ℤ, |x j| ^ p * ω j ^ p)) ^ (q / p) := by
      calc ∑ m ∈ EM, ω m ^ q
          ≤ ∑ k ∈ F, ∑ m ∈ discreteSymmInterval k (N k), ω m ^ q := hEM_sum
        _ ≤ ∑ k ∈ F, ((discreteApqNorm p q ω / t) ^ p *
              ∑ j ∈ discreteSymmInterval k (N k), |x j| ^ p * ω j ^ p) ^ (q / p) :=
            Finset.sum_le_sum hsingle_k
        _ ≤ (∑ k ∈ F, (discreteApqNorm p q ω / t) ^ p *
              ∑ j ∈ discreteSymmInterval k (N k), |x j| ^ p * ω j ^ p) ^ (q / p) :=
            sum_rpow_le_rpow_sum F (fun _ _ ↦ mul_nonneg
              (Real.rpow_nonneg (div_nonneg hA_nonneg ht.le) p)
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
                (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hω.nonneg _) p))) hqp_ge
        _ = ((discreteApqNorm p q ω / t) ^ p *
              ∑ k ∈ F, ∑ j ∈ discreteSymmInterval k (N k), |x j| ^ p * ω j ^ p) ^ (q / p) := by
            rw [← Finset.mul_sum]
        _ ≤ ((discreteApqNorm p q ω / t) ^ p * (2 * ∑' j : ℤ, |x j| ^ p * ω j ^ p)) ^ (q / p) := by
            refine Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (div_nonneg hA_nonneg ht.le) p)
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
                  (Real.rpow_nonneg (hω.nonneg _) p))) ?_ (div_nonneg hq_pos.le hp0.le)
            exact mul_le_mul_of_nonneg_left
              (overlap_two_sum_le
                (fun j ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
                  (Real.rpow_nonneg (hω.nonneg j) p)) hx hov)
              (Real.rpow_nonneg (div_nonneg hA_nonneg ht.le) p)
    have hrpow_q := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hω.nonneg _) q)
      hsum_q (one_div_nonneg.mpr hq_pos.le)
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (div_nonneg hA_nonneg ht.le) p)
        (mul_nonneg zero_le_two hsum_nonneg)),
      div_mul_eq_mul_div, mul_one_div_cancel hq_pos.ne', one_div,
      Real.mul_rpow (Real.rpow_nonneg (div_nonneg hA_nonneg ht.le) p)
        (mul_nonneg zero_le_two hsum_nonneg),
      ← Real.rpow_mul (div_nonneg hA_nonneg ht.le), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow zero_le_two hsum_nonneg] at hrpow_q
    have hmul := mul_le_mul_of_nonneg_left hrpow_q ht.le
    calc t * (∑ m ∈ EM, ω m ^ q) ^ (1 / q)
        ≤ t * ((discreteApqNorm p q ω / t) *
            ((2 : ℝ) ^ (1 / p) * (∑' j : ℤ, |x j| ^ p * ω j ^ p) ^ (1 / p))) := by
          simpa only [one_div] using hmul
      _ = (2 : ℝ) ^ (1 / p) * discreteApqNorm p q ω *
            (∑' j : ℤ, |x j| ^ p * ω j ^ p) ^ (1 / p) := by field_simp [ht.ne']
  have hofReal_em : ENNReal.ofReal (∑ m ∈ EM, ω m ^ q) ^ (1 / q) =
      ENNReal.ofReal ((∑ m ∈ EM, ω m ^ q) ^ (1 / q)) :=
    ENNReal.ofReal_rpow_of_nonneg (x := ∑ m ∈ EM, ω m ^ q)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hω.nonneg _) q)
      (one_div_nonneg.mpr hq_pos.le)
  change ENNReal.ofReal t * ENNReal.ofReal (∑ m ∈ EM, ω m ^ q) ^ (1 / q) ≤
    ENNReal.ofReal ((2 : ℝ) ^ (1 / p) * discreteApqNorm p q ω *
      (∑' k : ℤ, |x k| ^ p * ω k ^ p) ^ (1 / p))
  rw [hofReal_em, ← ENNReal.ofReal_mul ht.le]
  exact ENNReal.ofReal_le_ofReal hreal_bound

/-! ### 3. Weighted Strong-Type `(p, q)` Boundedness of `M_α` -/

private noncomputable def discreteUnweightedMaximalENorm (h : ℤ → ℝ) (m : ℤ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal
    ((∑ k ∈ discreteSymmInterval m N, |h k|) / ((discreteSymmInterval m N).card : ℝ))

private lemma discreteUnweightedMaximalENorm_add_le (g h : ℤ → ℝ) (m : ℤ) :
    discreteUnweightedMaximalENorm (g + h) m ≤
      discreteUnweightedMaximalENorm g m + discreteUnweightedMaximalENorm h m := by
  refine iSup_le fun N ↦ ?_
  have hcard : (0 : ℝ) < ((discreteSymmInterval m N).card : ℝ) := by
    rw [card_discreteSymmInterval]; positivity
  have hsum_le : ∑ k ∈ discreteSymmInterval m N, |(g + h) k| ≤
      ∑ k ∈ discreteSymmInterval m N, |g k| + ∑ k ∈ discreteSymmInterval m N, |h k| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ abs_add_le (g k) (h k)
  have hsum :
      (∑ k ∈ discreteSymmInterval m N, |(g + h) k|) / ((discreteSymmInterval m N).card : ℝ) ≤
      (∑ k ∈ discreteSymmInterval m N, |g k|) / ((discreteSymmInterval m N).card : ℝ) +
      (∑ k ∈ discreteSymmInterval m N, |h k|) / ((discreteSymmInterval m N).card : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hsum_le hcard.le
  calc ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m N, |(g + h) k|) /
          ((discreteSymmInterval m N).card : ℝ))
      ≤ ENNReal.ofReal
          ((∑ k ∈ discreteSymmInterval m N, |g k|) / ((discreteSymmInterval m N).card : ℝ) +
           (∑ k ∈ discreteSymmInterval m N, |h k|) / ((discreteSymmInterval m N).card : ℝ)) :=
        ENNReal.ofReal_le_ofReal hsum
    _ = ENNReal.ofReal
          ((∑ k ∈ discreteSymmInterval m N, |g k|) / ((discreteSymmInterval m N).card : ℝ)) +
        ENNReal.ofReal
          ((∑ k ∈ discreteSymmInterval m N, |h k|) / ((discreteSymmInterval m N).card : ℝ)) :=
        ENNReal.ofReal_add
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcard.le)
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcard.le)
    _ ≤ discreteUnweightedMaximalENorm g m + discreteUnweightedMaximalENorm h m :=
        add_le_add
          (le_iSup (fun n : ℕ ↦ ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m n, |g k|) /
            ((discreteSymmInterval m n).card : ℝ))) N)
          (le_iSup (fun n : ℕ ↦ ENNReal.ofReal ((∑ k ∈ discreteSymmInterval m n, |h k|) /
            ((discreteSymmInterval m n).card : ℝ))) N)

private lemma discreteUnweightedMaximalENorm_weak {w : ℤ → ℝ} (hw : IsDiscreteWeight w)
    {r : ℝ} (hr1 : 1 < r) (hwAp : IsDiscreteAp r w) (g : ℤ → ℝ) (t : ℝ≥0∞) :
    t ^ r * discreteWeightMeasure w {m : ℤ | t < discreteUnweightedMaximalENorm g m} ≤
      ENNReal.ofReal (2 * discreteApNorm r w) *
        (∫⁻ k : ℤ, ‖g k‖ₑ ^ r ∂discreteWeightMeasure w) := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr1
  have hK_nonneg : 0 ≤ discreteApNorm r w := by
    rw [discreteApNorm_def]; exact ENNReal.toReal_nonneg
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [ENNReal.zero_rpow_of_pos hr0, zero_mul]; exact bot_le
  rcases eq_or_ne t ⊤ with rfl | htop
  · have hempty : {m : ℤ | (⊤ : ℝ≥0∞) < discreteUnweightedMaximalENorm g m} = ∅ := by
      ext m; simp [not_top_lt]
    rw [hempty, measure_empty, mul_zero]; exact bot_le
  by_cases hsum : Summable (fun k : ℤ ↦ |g k| ^ r * w k)
  · set tr : ℝ := t.toReal
    have htr : 0 < tr := ENNReal.toReal_pos ht0 htop
    have hint_eq : (∫⁻ k : ℤ, ‖g k‖ₑ ^ r ∂discreteWeightMeasure w) =
        ENNReal.ofReal (∑' k : ℤ, |g k| ^ r * w k) := by
      rw [lintegral_discreteWeightMeasure w,
        ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r)
          (hw.nonneg k)) hsum]
      refine tsum_congr fun k ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (x := |g k|) (abs_nonneg _) hr0.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) r)]
    rw [hint_eq, ← ENNReal.ofReal_toReal htop, ENNReal.ofReal_rpow_of_nonneg htr.le hr0.le,
      discreteWeightMeasure_superlevel_eq_iSup (fun k ↦ hw.nonneg k), ENNReal.mul_iSup]
    refine iSup_le fun M ↦ ?_
    let EM : Finset ℤ := (Finset.Icc (-(M : ℤ)) M).filter
      (fun m ↦ ENNReal.ofReal tr < discreteUnweightedMaximalENorm g m)
    have hex : ∀ k : ℤ, ∃ N : ℕ,
        k ∈ EM → tr * ((discreteSymmInterval k N).card : ℝ) <
          ∑ j ∈ discreteSymmInterval k N, |g j| := by
      intro k
      by_cases hk : k ∈ EM
      · have hlt : ENNReal.ofReal tr < discreteUnweightedMaximalENorm g k :=
          (Finset.mem_filter.mp hk).2
        rw [discreteUnweightedMaximalENorm, lt_iSup_iff] at hlt
        obtain ⟨N, hN⟩ := hlt
        have hlt' : tr < (∑ j ∈ discreteSymmInterval k N, |g j|) /
            ((discreteSymmInterval k N).card : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg htr.le).mp hN
        have hden : (0 : ℝ) < ((discreteSymmInterval k N).card : ℝ) := by
          rw [card_discreteSymmInterval]; positivity
        exact ⟨N, fun _ ↦ (lt_div_iff₀ hden).mp hlt'⟩
      · exact ⟨0, fun h ↦ absurd h hk⟩
    choose N hN using hex
    obtain ⟨F, hFEM, hcov, hov⟩ := exists_besicovitch_overlap_two_int EM N
    have hEM_sum : ∑ m ∈ EM, w m ≤ ∑ k ∈ F, ∑ m ∈ discreteSymmInterval k (N k), w m := by
      let U : Finset ℤ := F.biUnion (fun k ↦ discreteSymmInterval k (N k))
      calc ∑ m ∈ EM, w m ≤ ∑ m ∈ U, w m :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov (fun m _ _ ↦ hw.nonneg m)
        _ ≤ ∑ m ∈ U, ∑ k ∈ F, if m ∈ discreteSymmInterval k (N k) then w m else 0 := by
            refine Finset.sum_le_sum fun m hmU ↦ ?_
            obtain ⟨k, hkF, hmk⟩ := Finset.mem_biUnion.mp hmU
            exact (ite_eq_left hmk).symm.trans_le
              (Finset.single_le_sum
                (f := fun k ↦ if m ∈ discreteSymmInterval k (N k) then w m else 0)
                (fun _ _ ↦ by split_ifs <;> [exact hw.nonneg m; exact le_rfl]) hkF)
        _ = ∑ k ∈ F, ∑ m ∈ U, if m ∈ discreteSymmInterval k (N k) then w m else 0 :=
            Finset.sum_comm
        _ = ∑ k ∈ F, ∑ m ∈ discreteSymmInterval k (N k), w m := by
            refine Finset.sum_congr rfl fun k hkF ↦ ?_
            rw [← Finset.sum_filter]; congr 1; ext m
            simp only [U, Finset.mem_filter, Finset.mem_biUnion, and_iff_right_iff_imp]
            exact fun hm ↦ ⟨k, hkF, hm⟩
    set r' : ℝ := Real.conjExponent r
    have hr_conj : r.HolderConjugate r' := Real.HolderConjugate.conjExponent hr1
    have hr'_pos : 0 < r' := hr_conj.symm.pos
    have hsingle_k : ∀ k ∈ F,
        ∑ m ∈ discreteSymmInterval k (N k), w m ≤
          (discreteApNorm r w / tr ^ r) * ∑ j ∈ discreteSymmInterval k (N k), |g j| ^ r * w j := by
      intro k hkF
      set S := discreteSymmInterval k (N k)
      have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
        dsimp [S]; rw [card_discreteSymmInterval]; positivity
      have hratio_gt : 1 < (∑ j ∈ S, |g j|) / (tr * (S.card : ℝ)) :=
        (one_lt_div (mul_pos htr hcard_pos)).mpr (hN k (hFEM hkF))
      have hholder : ∑ j ∈ S, |g j| ≤
          (∑ j ∈ S, |g j| ^ r * w j) ^ (1 / r) *
            (∑ j ∈ S, w j ^ (-(1 / (r - 1)))) ^ (1 / r') := by
        have hh := Real.inner_le_Lp_mul_Lq S
          (fun j ↦ |g j| * w j ^ (1 / r)) (fun j ↦ w j ^ (-(1 / r))) hr_conj
        have h1 : ∑ j ∈ S, |g j| =
            ∑ j ∈ S, (|g j| * w j ^ (1 / r)) * w j ^ (-(1 / r)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, ← Real.rpow_add (hw.pos j), add_neg_cancel, Real.rpow_zero, mul_one]
        have h2 : ∑ j ∈ S, |(|g j| * w j ^ (1 / r))| ^ r = ∑ j ∈ S, |g j| ^ r * w j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_abs, abs_of_nonneg (Real.rpow_nonneg (hw.nonneg j) _),
            Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (hw.nonneg j) _),
            ← Real.rpow_mul (hw.nonneg j), one_div_mul_cancel hr0.ne', Real.rpow_one]
        have h3 : ∑ j ∈ S, |w j ^ (-(1 / r))| ^ r' = ∑ j ∈ S, w j ^ (-(1 / (r - 1))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_of_nonneg (Real.rpow_nonneg (hw.nonneg j) _), ← Real.rpow_mul (hw.nonneg j)]
          congr 1; change -(1 / r) * (r / (r - 1)) = -(1 / (r - 1))
          field_simp [hr0.ne', hr_sub.ne']
        rw [← h1, h2, h3] at hh; exact hh
      have hap_term : discreteApTerm r w S ≤ ENNReal.ofReal (discreteApNorm r w) := by
        rw [discreteApNorm_def, ENNReal.ofReal_toReal hwAp.char_lt_top.ne, discreteApChar_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h hr1.ne']
        exact le_iSup₂ (f := fun J (_ : IsDiscreteInterval J) ↦ discreteApTerm r w J) S
          (isDiscreteInterval_discreteSymmInterval k (N k))
      rw [discreteApTerm_def, discreteWeightSum_def] at hap_term
      have hap_real : ((∑ m ∈ S, w m) / (S.card : ℝ)) *
          ((∑ j ∈ S, w j ^ (-(1 / (r - 1)))) / (S.card : ℝ)) ^ (r - 1) ≤
          discreteApNorm r w :=
        (ENNReal.ofReal_le_ofReal_iff hK_nonneg).mp hap_term
      have hG_nonneg : 0 ≤ ∑ j ∈ S, |g j| ^ r * w j :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (hw.nonneg _)
      have hW_nonneg : 0 ≤ ∑ j ∈ S, w j ^ (-(1 / (r - 1))) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hw.nonneg _) _
      have hr_div_r' : r / r' = r - 1 := by
        change r / (r / (r - 1)) = r - 1; field_simp [hr0.ne', hr_sub.ne']
      calc ∑ m ∈ S, w m
          = (∑ m ∈ S, w m) * (1 : ℝ) ^ r := by rw [Real.one_rpow, mul_one]
        _ ≤ (∑ m ∈ S, w m) * ((∑ j ∈ S, |g j|) / (tr * (S.card : ℝ))) ^ r :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow zero_le_one hratio_gt.le hr0.le)
              (Finset.sum_nonneg fun _ _ ↦ hw.nonneg _)
        _ ≤ (∑ m ∈ S, w m) * (((∑ j ∈ S, |g j| ^ r * w j) ^ (1 / r) *
              (∑ j ∈ S, w j ^ (-(1 / (r - 1)))) ^ (1 / r')) / (tr * (S.card : ℝ))) ^ r :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
              (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                (mul_nonneg htr.le hcard_pos.le))
              (div_le_div_of_nonneg_right hholder (mul_nonneg htr.le hcard_pos.le)) hr0.le)
              (Finset.sum_nonneg fun _ _ ↦ hw.nonneg _)
        _ = (((∑ m ∈ S, w m) / (S.card : ℝ)) *
              ((∑ j ∈ S, w j ^ (-(1 / (r - 1)))) / (S.card : ℝ)) ^ (r - 1)) *
              ((∑ j ∈ S, |g j| ^ r * w j) / tr ^ r) := by
            rw [Real.div_rpow
                (mul_nonneg (Real.rpow_nonneg hG_nonneg _) (Real.rpow_nonneg hW_nonneg _))
                (mul_nonneg htr.le hcard_pos.le),
              Real.mul_rpow (Real.rpow_nonneg hG_nonneg _) (Real.rpow_nonneg hW_nonneg _),
              Real.mul_rpow htr.le hcard_pos.le,
              ← Real.rpow_mul hG_nonneg, one_div_mul_cancel hr0.ne', Real.rpow_one,
              ← Real.rpow_mul hW_nonneg, one_div_mul_eq_div, hr_div_r',
              Real.div_rpow hW_nonneg hcard_pos.le,
              show (S.card : ℝ) ^ r = (S.card : ℝ) * (S.card : ℝ) ^ (r - 1) by
                conv_lhs => rw [show r = 1 + (r - 1) by ring, Real.rpow_add hcard_pos,
                  Real.rpow_one]]
            field_simp [hcard_pos.ne', (Real.rpow_pos_of_pos hcard_pos (r - 1)).ne',
              (Real.rpow_pos_of_pos htr r).ne']
        _ ≤ discreteApNorm r w * ((∑ j ∈ S, |g j| ^ r * w j) / tr ^ r) :=
            mul_le_mul_of_nonneg_right hap_real (div_nonneg hG_nonneg (Real.rpow_nonneg htr.le r))
        _ = (discreteApNorm r w / tr ^ r) * ∑ j ∈ S, |g j| ^ r * w j := by ring
    have hreal_bound : tr ^ r * ∑ m ∈ EM, w m ≤
        2 * discreteApNorm r w * ∑' j : ℤ, |g j| ^ r * w j := by
      have hsum_w : ∑ m ∈ EM, w m ≤
          (discreteApNorm r w / tr ^ r) * (2 * ∑' j : ℤ, |g j| ^ r * w j) := by
        calc ∑ m ∈ EM, w m
            ≤ ∑ k ∈ F, ∑ m ∈ discreteSymmInterval k (N k), w m := hEM_sum
          _ ≤ ∑ k ∈ F, (discreteApNorm r w / tr ^ r) *
                ∑ j ∈ discreteSymmInterval k (N k), |g j| ^ r * w j :=
              Finset.sum_le_sum hsingle_k
          _ = (discreteApNorm r w / tr ^ r) *
                ∑ k ∈ F, ∑ j ∈ discreteSymmInterval k (N k), |g j| ^ r * w j := by
              rw [← Finset.mul_sum]
          _ ≤ (discreteApNorm r w / tr ^ r) * (2 * ∑' j : ℤ, |g j| ^ r * w j) :=
              mul_le_mul_of_nonneg_left
                (overlap_two_sum_le
                  (fun j ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) r) (hw.nonneg j)) hsum hov)
                (div_nonneg hK_nonneg (Real.rpow_nonneg htr.le r))
      calc tr ^ r * ∑ m ∈ EM, w m
          ≤ tr ^ r * ((discreteApNorm r w / tr ^ r) * (2 * ∑' j : ℤ, |g j| ^ r * w j)) :=
            mul_le_mul_of_nonneg_left hsum_w (Real.rpow_nonneg htr.le r)
        _ = 2 * discreteApNorm r w * ∑' j : ℤ, |g j| ^ r * w j := by
            field_simp [(Real.rpow_pos_of_pos htr r).ne']
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg htr.le r),
      ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hK_nonneg)]
    exact ENNReal.ofReal_le_ofReal hreal_bound
  · have htop_int : (∫⁻ k : ℤ, ‖g k‖ₑ ^ r ∂discreteWeightMeasure w) = ⊤ := by
      rw [lintegral_discreteWeightMeasure w]
      by_contra hne
      have hsumm := ENNReal.summable_toReal hne
      apply hsum
      refine hsumm.congr fun k ↦ ?_
      rw [ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (x := |g k|) (abs_nonneg _) hr0.le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) r),
        ENNReal.toReal_ofReal (hw.nonneg k)]
    rw [htop_int, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (mul_pos zero_lt_two (by
        have ht0 : discreteApTerm r w {0} ≤ ENNReal.ofReal (discreteApNorm r w) := by
          rw [discreteApNorm_def, ENNReal.ofReal_toReal hwAp.char_lt_top.ne, discreteApChar_def,
            ite_eq_right_iff.mpr fun h ↦ absurd h hr1.ne']
          exact le_iSup₂ (f := fun J (_ : IsDiscreteInterval J) ↦ discreteApTerm r w J) {0}
            (isDiscreteInterval_singleton 0)
        rw [discreteApTerm_def, Finset.card_singleton, Nat.cast_one, discreteWeightSum_def,
          Finset.sum_singleton, Finset.sum_singleton, div_one, div_one] at ht0
        have hpos : 0 < w 0 * (w 0 ^ (-(1 / (r - 1)))) ^ (r - 1) :=
          mul_pos (hw.pos 0) (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hw.pos 0) _) _)
        exact ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hpos).trans_le ht0)))).ne']
    exact le_top

/-- **Weighted strong-type `(p, q)` boundedness of `M_α`** (`Hao–Yang–Li 2024, Theorem 3.3`):
for `0 < α < 1`, `1 < p < 1 / α`, `1 / q = 1 / p - α`, and `ω ∈ A(p, q)`, there exists `C > 0`
such that `‖M_α x‖_{ℓ^q_{ω^q}} ≤ C ‖x‖_{ℓ^p_{ω^p}}`. -/
theorem discreteIntFractionalMaximal_strong_pq {α p q : ℝ} (hα0 : 0 < α) (hp1 : 1 < p)
    (hpα : p < 1 / α) (hq : 1 / q = 1 / p - α)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hA : IsDiscreteApq p q ω) :
    ∃ C > 0, ∀ x : ℤ → ℝ,
      (∑' m : ℤ, discreteIntFractionalMaximalENorm α x m ^ q * ENNReal.ofReal (ω m ^ q)) ^ (1 / q) ≤
        ENNReal.ofReal C *
          (∑' k : ℤ, ENNReal.ofReal (|x k| ^ p * ω k ^ p)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_inv_lt : 1 / p < 1 := by rw [one_div]; exact inv_lt_one_of_one_lt₀ hp1
  have hα1 : α < 1 := (lt_one_div hp0 hα0).mp hpα |>.trans hp_inv_lt
  have hα_sub : 0 < 1 - α := sub_pos.mpr hα1
  have hq_inv_pos : 0 < 1 / q := by
    have : α < 1 / p := (lt_one_div hp0 hα0).mp hpα; linarith
  have hq_pos : 0 < q := one_div_pos.mp hq_inv_pos
  have hq_gt : 1 < q := by
    have h1 : 1 < 1 / (1 / q) := (one_lt_div hq_inv_pos).mpr (by linarith)
    rwa [one_div_div, div_one] at h1
  set p' : ℝ := Real.conjExponent p
  have hp_conj : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp1
  have hp'_pos : 0 < p' := hp_conj.symm.pos
  let u : ℤ → ℝ := fun k ↦ ω k ^ q
  have hu : IsDiscreteWeight u := fun k ↦ Real.rpow_pos_of_pos (hω.pos k) q
  set r₀ : ℝ := 1 + q / p'
  have hr₀_gt : 1 < r₀ := by
    have : 0 < q / p' := div_pos hq_pos hp'_pos; linarith
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
  have hr₀_eq_q : r₀ = q * (1 - α) := by
    have h1 : 1 - α = 1 / q + 1 / p' := by
      have hinv : 1 / p + 1 / p' = 1 := by simpa [one_div] using hp_conj.inv_add_inv_eq_one
      linarith
    rw [h1]; dsimp [r₀]; field_simp [hq_pos.ne', hp'_pos.ne']
  have huAp : IsDiscreteAp r₀ u := (isDiscreteApq_iff_rpow_right hp1 hq_gt hω).mp hA
  obtain ⟨ε, hε, hr₁_gt, hr₁Ap⟩ := huAp.exists_lt hr₀_gt
  set r₁ : ℝ := r₀ - ε
  have hr₁_r₀ : r₁ < r₀ := sub_lt_self r₀ hε
  set r₂ : ℝ := r₀ + 1
  have hr₀_r₂ : r₀ < r₂ := lt_add_one r₀
  have hr₂Ap : IsDiscreteAp r₂ u := huAp.mono hr₀_r₂.le
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt
  have hr₂_pos : 0 < r₂ := hr₀_pos.trans hr₀_r₂
  have hr₁_r₂ : r₁ ≠ r₂ := (hr₁_r₀.trans hr₀_r₂).ne
  let θ : ℝ := (r₁⁻¹ - r₀⁻¹) / (r₁⁻¹ - r₂⁻¹)
  have hr_inv_lt₂ : r₂⁻¹ < r₀⁻¹ := inv_strictAnti₀ hr₀_pos hr₀_r₂
  have hr_inv_lt₁ : r₀⁻¹ < r₁⁻¹ := inv_strictAnti₀ hr₁_pos hr₁_r₀
  have hθ₀ : 0 < θ := div_pos (sub_pos.mpr hr_inv_lt₁) (sub_pos.mpr (hr_inv_lt₂.trans hr_inv_lt₁))
  have hθ₁ : θ < 1 := (div_lt_one (sub_pos.mpr (hr_inv_lt₂.trans hr_inv_lt₁))).mpr
    (sub_lt_sub_left hr_inv_lt₂ _)
  have hden_ne : r₁⁻¹ - r₂⁻¹ ≠ 0 := (sub_pos.mpr (hr_inv_lt₂.trans hr_inv_lt₁)).ne'
  have hr_interp : r₀⁻¹ = (1 - θ) / r₁ + θ / r₂ := by dsimp [θ]; field_simp [hden_ne]; ring
  let μ : Measure ℤ := discreteWeightMeasure u
  let A₁ : ℝ≥0∞ := ENNReal.ofReal (2 * discreteApNorm r₁ u)
  let A₂ : ℝ≥0∞ := ENNReal.ofReal (2 * discreteApNorm r₂ u)
  let M_int : ℝ := (r₀ / |r₀ - r₁|) * (A₁.toReal * ((1 / 2 : ℝ) ^ (-r₁))) +
    (r₀ / |r₀ - r₂|) * (A₂.toReal * ((1 / 2 : ℝ) ^ (-r₂)))
  have hM_pos : 0 < M_int := by
    have hK₁_pos : 0 < discreteApNorm r₁ u := by
      have ht0 : discreteApTerm r₁ u {0} ≤ ENNReal.ofReal (discreteApNorm r₁ u) := by
        rw [discreteApNorm_def, ENNReal.ofReal_toReal hr₁Ap.char_lt_top.ne, discreteApChar_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h hr₁_gt.ne']
        exact le_iSup₂ (f := fun J (_ : IsDiscreteInterval J) ↦ discreteApTerm r₁ u J) {0}
          (isDiscreteInterval_singleton 0)
      rw [discreteApTerm_def, Finset.card_singleton, Nat.cast_one, discreteWeightSum_def,
        Finset.sum_singleton, Finset.sum_singleton, div_one, div_one] at ht0
      have hpos : 0 < u 0 * (u 0 ^ (-(1 / (r₁ - 1)))) ^ (r₁ - 1) :=
        mul_pos (hu.pos 0) (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hu.pos 0) _) _)
      exact ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hpos).trans_le ht0)
    have hK₂_nonneg : 0 ≤ discreteApNorm r₂ u := by
      rw [discreteApNorm_def]; exact ENNReal.toReal_nonneg
    dsimp [M_int, A₁, A₂]
    rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have h1 : 0 < r₀ / |r₀ - r₁| := div_pos hr₀_pos (abs_pos.mpr (sub_ne_zero.mpr hr₁_r₀.ne'))
    have h2 : 0 < r₀ / |r₀ - r₂| := div_pos hr₀_pos (abs_pos.mpr (sub_ne_zero.mpr hr₀_r₂.ne))
    positivity
  refine ⟨M_int ^ (1 / q), Real.rpow_pos_of_pos hM_pos _, fun x ↦ ?_⟩
  let g : ℤ → ℝ := fun k ↦ |x k| ^ (p / r₀) * ω k ^ (-(p * α / (1 - α)))
  have hdom : ∀ m : ℤ, discreteIntFractionalMaximalENorm α x m ≤
      (∑' k : ℤ, ENNReal.ofReal (|x k| ^ p * ω k ^ p)) ^ α *
        discreteUnweightedMaximalENorm g m ^ (1 - α) := by
    intro m; refine iSup_le fun N ↦ ?_
    set S := discreteSymmInterval m N
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
      dsimp [S]; rw [card_discreteSymmInterval]; positivity
    have hconj_eq : Real.conjExponent (1 / α) = 1 / (1 - α) := by
      change (1 / α) / (1 / α - 1) = 1 / (1 - α); field_simp [hα0.ne', hα_sub.ne']
    have hα_conj : (1 / α).HolderConjugate (1 / (1 - α)) :=
      hconj_eq ▸ Real.HolderConjugate.conjExponent ((one_lt_div hα0).mpr hα1)
    have hh := Real.inner_le_Lp_mul_Lq S (fun k ↦ (|x k| * ω k) ^ (p * α))
      (fun k ↦ g k ^ (1 - α)) hα_conj
    have h1 : ∑ k ∈ S, |x k| =
        ∑ k ∈ S, (|x k| * ω k) ^ (p * α) * g k ^ (1 - α) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [g]
      rw [Real.mul_rpow (abs_nonneg _) (hω.nonneg k),
        Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg k) _),
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (hω.nonneg k)]
      have hexp_x : p * α + (p / r₀) * (1 - α) = 1 := by
        rw [hr₀_eq_q]
        have hq' : 1 / q = 1 / p - α := hq
        field_simp [hq_pos.ne', hα_sub.ne', hp0.ne'] at hq' ⊢; linarith
      have hexp_w : p * α + -(p * α / (1 - α)) * (1 - α) = 0 := by
        field_simp [hα_sub.ne']; ring
      calc |x k| = |x k| ^ (1 : ℝ) * ω k ^ (0 : ℝ) := by rw [Real.rpow_one, Real.rpow_zero, mul_one]
        _ = |x k| ^ (p * α + (p / r₀) * (1 - α)) *
              ω k ^ (p * α + -(p * α / (1 - α)) * (1 - α)) := by rw [hexp_x, hexp_w]
        _ = (|x k| ^ (p * α) * |x k| ^ ((p / r₀) * (1 - α))) *
              (ω k ^ (p * α) * ω k ^ (-(p * α / (1 - α)) * (1 - α))) := by
            rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_add (hω.pos k)]
        _ = (|x k| ^ (p * α) * ω k ^ (p * α)) *
              (|x k| ^ ((p / r₀) * (1 - α)) * ω k ^ (-(p * α / (1 - α)) * (1 - α))) := by ring
    have h2 : ∑ k ∈ S, |(|x k| * ω k) ^ (p * α)| ^ (1 / α) = ∑ k ∈ S, |x k| ^ p * ω k ^ p := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (hω.nonneg k)) _),
        ← Real.rpow_mul (mul_nonneg (abs_nonneg _) (hω.nonneg k)),
        show p * α * (1 / α) = p by field_simp [hα0.ne'],
        Real.mul_rpow (abs_nonneg _) (hω.nonneg k)]
    have h3 : ∑ k ∈ S, |g k ^ (1 - α)| ^ (1 / (1 - α)) = ∑ k ∈ S, |g k| := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hg_nonneg : 0 ≤ g k := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (hω.nonneg k) _)
      rw [abs_of_nonneg (Real.rpow_nonneg hg_nonneg _), abs_of_nonneg hg_nonneg,
        ← Real.rpow_mul hg_nonneg, mul_one_div_cancel hα_sub.ne', Real.rpow_one]
    rw [← h1, h2, h3, one_div_one_div, one_div_one_div] at hh
    have hdiv : (∑ k ∈ S, |x k|) / (S.card : ℝ) ^ (1 - α) ≤
        (∑ k ∈ S, |x k| ^ p * ω k ^ p) ^ α *
          ((∑ k ∈ S, |g k|) / (S.card : ℝ)) ^ (1 - α) := by
      rw [Real.div_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcard_pos.le,
        mul_div_assoc']
      exact div_le_div_of_nonneg_right hh (Real.rpow_nonneg hcard_pos.le _)
    have hS_le_tsum : ENNReal.ofReal (∑ k ∈ S, |x k| ^ p * ω k ^ p) ≤
        ∑' k : ℤ, ENNReal.ofReal (|x k| ^ p * ω k ^ p) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (Real.rpow_nonneg (hω.nonneg _) p))]
      exact sum_le_tsum S
    calc ENNReal.ofReal ((∑ k ∈ S, |x k|) / (S.card : ℝ) ^ (1 - α))
        ≤ ENNReal.ofReal ((∑ k ∈ S, |x k| ^ p * ω k ^ p) ^ α *
            ((∑ k ∈ S, |g k|) / (S.card : ℝ)) ^ (1 - α)) := ENNReal.ofReal_le_ofReal hdiv
      _ = ENNReal.ofReal (∑ k ∈ S, |x k| ^ p * ω k ^ p) ^ α *
            ENNReal.ofReal ((∑ k ∈ S, |g k|) / (S.card : ℝ)) ^ (1 - α) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
              (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hω.nonneg _) p)) _),
            ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
              (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hω.nonneg _) p)) hα0.le,
            ENNReal.ofReal_rpow_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              hcard_pos.le) hα_sub.le]
      _ ≤ (∑' k : ℤ, ENNReal.ofReal (|x k| ^ p * ω k ^ p)) ^ α *
            discreteUnweightedMaximalENorm g m ^ (1 - α) :=
          mul_le_mul' (ENNReal.rpow_le_rpow hS_le_tsum hα0.le)
            (ENNReal.rpow_le_rpow (le_iSup (fun n : ℕ ↦ ENNReal.ofReal
              ((∑ k ∈ discreteSymmInterval m n, |g k|) /
                ((discreteSymmInterval m n).card : ℝ))) N) hα_sub.le)
  have hint := TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow
    (μ := μ) (ν := μ) (T := discreteUnweightedMaximalENorm) (v := g)
    (p₀ := r₁) (p₁ := r₂) (q₀ := r₁) (q₁ := r₂) (p := r₀) (q := r₀)
    (A₀ := A₁) (A₁ := A₂) (d := 1 / 2) (e := 1 / 2)
    (measurable_of_countable g).aemeasurable
    (measurable_of_countable (discreteUnweightedMaximalENorm g)).aemeasurable
    hr₁_r₂ hr₁_pos hr₂_pos le_rfl le_rfl hr₁_r₂ hθ₀ hθ₁ hr_interp hr_interp
    (by norm_num) (by norm_num) (by norm_num)
    (fun f h _ _ ↦ Filter.Eventually.of_forall fun m ↦ discreteUnweightedMaximalENorm_add_le f h m)
    (fun f _ t ↦ by
      simpa only [div_self hr₁_pos.ne', ENNReal.rpow_one] using
        discreteUnweightedMaximalENorm_weak hu hr₁_gt hr₁Ap f t)
    (fun f _ t ↦ by
      simpa only [div_self hr₂_pos.ne', ENNReal.rpow_one] using
        discreteUnweightedMaximalENorm_weak hu (hr₀_gt.trans hr₀_r₂) hr₂Ap f t)
  have hLHS_int : ∫⁻ m, discreteUnweightedMaximalENorm g m ^ r₀ ∂μ =
      ∑' m : ℤ, discreteUnweightedMaximalENorm g m ^ r₀ * ENNReal.ofReal (u m) := by
    rw [lintegral_discreteWeightMeasure u]
  have hRHS_int : ∫⁻ k, ‖g k‖ₑ ^ r₀ ∂μ =
      ∑' k : ℤ, ENNReal.ofReal (|x k| ^ p * ω k ^ p) := by
    rw [lintegral_discreteWeightMeasure u]
    refine tsum_congr fun k ↦ ?_
    have hg_nonneg : 0 ≤ g k := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (hω.nonneg k) _)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hg_nonneg,
      ENNReal.ofReal_rpow_of_nonneg hg_nonneg hr₀_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hg_nonneg r₀)]
    congr 1; dsimp [g, u]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg k) _),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (hω.nonneg k),
      show (p / r₀) * r₀ = p by field_simp [hr₀_pos.ne'],
      mul_assoc, ← Real.rpow_add (hω.pos k)]
    congr 2
    rw [hr₀_eq_q]
    have hq' : 1 / q = 1 / p - α := hq
    field_simp [hq_pos.ne', hα_sub.ne', hp0.ne'] at hq' ⊢; linarith
  have hconst_eq :
      ENNReal.ofReal (r₀ / |r₀ - r₁|) * (A₁ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-r₁))) +
        ENNReal.ofReal (r₀ / |r₀ - r₂|) * (A₂ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-r₂))) =
      ENNReal.ofReal M_int := by
    rw [← ENNReal.ofReal_toReal (a := A₁) ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_toReal (a := A₂) ENNReal.ofReal_ne_top]
    dsimp [M_int]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hLHS_int, hRHS_int, hconst_eq, div_self hr₀_pos.ne', ENNReal.rpow_one] at hint
  set X : ℝ≥0∞ := ∑' k : ℤ, ENNReal.ofReal (|x k| ^ p * ω k ^ p)
  have htsum_bound :
      ∑' m : ℤ, discreteIntFractionalMaximalENorm α x m ^ q * ENNReal.ofReal (ω m ^ q) ≤
        ENNReal.ofReal M_int * X ^ (q / p) := by
    calc ∑' m : ℤ, discreteIntFractionalMaximalENorm α x m ^ q * ENNReal.ofReal (ω m ^ q)
        ≤ ∑' m : ℤ, (X ^ α * discreteUnweightedMaximalENorm g m ^ (1 - α)) ^ q *
            ENNReal.ofReal (u m) :=
          tsum_le_tsum fun m ↦
            mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hdom m) hq_pos.le) bot_le
      _ = X ^ (q * α) *
            ∑' m : ℤ, discreteUnweightedMaximalENorm g m ^ r₀ * ENNReal.ofReal (u m) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun m ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            mul_comm α q, mul_comm (1 - α) q, ← hr₀_eq_q, mul_assoc]
      _ ≤ X ^ (q * α) * (ENNReal.ofReal M_int * X) := mul_le_mul_of_nonneg_left hint bot_le
      _ = ENNReal.ofReal M_int * X ^ (q / p) := by
          rw [mul_left_comm]; congr 1
          have hexp_qp : q * α + 1 = q / p := by
            have hq' : 1 / q = 1 / p - α := hq
            field_simp [hq_pos.ne', hp0.ne'] at hq' ⊢; linarith
          rcases eq_or_ne X 0 with hX0 | hX0
          · rw [hX0, ENNReal.zero_rpow_of_pos (mul_pos hq_pos hα0), mul_zero,
              ENNReal.zero_rpow_of_pos (div_pos hq_pos hp0)]
          rcases eq_or_ne X ⊤ with hXtop | hXtop
          · rw [hXtop, ENNReal.top_rpow_of_pos (mul_pos hq_pos hα0),
              ENNReal.top_mul ENNReal.top_ne_zero,
              ENNReal.top_rpow_of_pos (div_pos hq_pos hp0)]
          calc X ^ (q * α) * X = X ^ (q * α) * X ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = X ^ (q * α + 1) := (ENNReal.rpow_add _ _ hX0 hXtop).symm
            _ = X ^ (q / p) := by rw [hexp_qp]
  have hrpow := ENNReal.rpow_le_rpow htsum_bound (one_div_nonneg.mpr hq_pos.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le),
    ENNReal.ofReal_rpow_of_nonneg hM_pos.le (one_div_nonneg.mpr hq_pos.le),
    ← ENNReal.rpow_mul, div_mul_eq_mul_div, mul_one_div_cancel hq_pos.ne', one_div] at hrpow
  simpa [one_div] using hrpow

/-- **Real-valued weighted strong-type `(p, q)` boundedness of `M_α`**: for `0 < α < 1`,
`1 < p < 1 / α`, `1 / q = 1 / p - α`, and `ω ∈ A(p, q)`, any `x ∈ ℓ^p_{ω^p}(ℤ)` has finite
`M_α x` everywhere and `‖M_α x‖_{ℓ^q_{ω^q}} ≤ C ‖x‖_{ℓ^p_{ω^p}}`. -/
theorem discreteIntFractionalMaximal_real_strong_pq {α p q : ℝ} (hα0 : 0 < α) (hp1 : 1 < p)
    (hpα : p < 1 / α) (hq : 1 / q = 1 / p - α)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hA : IsDiscreteApq p q ω) :
    ∃ C > 0, ∀ x : ℤ → ℝ, Summable (fun k ↦ |x k| ^ p * ω k ^ p) →
      (∀ m, discreteIntFractionalMaximalENorm α x m < ⊤) ∧
      Summable (fun m ↦ discreteIntFractionalMaximal α x m ^ q * ω m ^ q) ∧
      (∑' m : ℤ, discreteIntFractionalMaximal α x m ^ q * ω m ^ q) ^ (1 / q) ≤
        C * (∑' k : ℤ, |x k| ^ p * ω k ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq_pos : 0 < q := one_div_pos.mp (by
    have : α < 1 / p := (lt_one_div hp0 hα0).mp hpα; linarith)
  obtain ⟨C, hC, hbound⟩ := discreteIntFractionalMaximal_strong_pq hα0 hp1 hpα hq hω hA
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hRHS_nonneg : ∀ k : ℤ, 0 ≤ |x k| ^ p * ω k ^ p := fun k ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (Real.rpow_nonneg (hω.nonneg k) p)
  have hRHS_eq : (∑' k : ℤ, ENNReal.ofReal (|x k| ^ p * ω k ^ p)) ^ (1 / p) =
      ENNReal.ofReal ((∑' k : ℤ, |x k| ^ p * ω k ^ p) ^ (1 / p)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hRHS_nonneg hx,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hRHS_nonneg) (one_div_nonneg.mpr hp0.le)]
  have hb := hbound x
  rw [hRHS_eq, ← ENNReal.ofReal_mul hC.le] at hb
  have htsum_lt_top :
      (∑' m : ℤ, discreteIntFractionalMaximalENorm α x m ^ q * ENNReal.ofReal (ω m ^ q)) < ⊤ := by
    have h1 := ENNReal.rpow_le_rpow hb hq_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h1
    exact h1.trans_lt (ENNReal.rpow_lt_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)
  have hfin : ∀ m : ℤ, discreteIntFractionalMaximalENorm α x m < ⊤ := by
    intro m
    have hterm_lt : discreteIntFractionalMaximalENorm α x m ^ q * ENNReal.ofReal (ω m ^ q) < ⊤ :=
      (le_tsum _ m).trans_lt htsum_lt_top
    have hw_pos : 0 < ENNReal.ofReal (ω m ^ q) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hω.pos m) q)
    have hpow_lt : discreteIntFractionalMaximalENorm α x m ^ q < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_mul hw_pos.ne'] at hterm_lt; exact lt_irrefl ⊤ hterm_lt
    by_contra hm_top; rw [not_lt, top_le_iff] at hm_top
    rw [hm_top, ENNReal.top_rpow_of_pos hq_pos] at hpow_lt; exact lt_irrefl ⊤ hpow_lt
  have hsumm : Summable (fun m : ℤ ↦ discreteIntFractionalMaximal α x m ^ q * ω m ^ q) := by
    refine (ENNReal.summable_toReal htsum_lt_top.ne).congr fun m ↦ ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (hω.nonneg m) q), discreteIntFractionalMaximal_def]
  have hLHS_nonneg : ∀ m : ℤ, 0 ≤ discreteIntFractionalMaximal α x m ^ q * ω m ^ q := fun m ↦
    mul_nonneg (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg α x m) q)
      (Real.rpow_nonneg (hω.nonneg m) q)
  refine ⟨hfin, hsumm, ?_⟩
  have hLHS_eq :
      (∑' m : ℤ, discreteIntFractionalMaximalENorm α x m ^ q * ENNReal.ofReal (ω m ^ q)) =
      ENNReal.ofReal (∑' m : ℤ, discreteIntFractionalMaximal α x m ^ q * ω m ^ q) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hLHS_nonneg hsumm]
    refine tsum_congr fun m ↦ ?_
    have hmrpow : ENNReal.ofReal ((discreteIntFractionalMaximalENorm α x m).toReal ^ q) =
        ENNReal.ofReal (discreteIntFractionalMaximalENorm α x m).toReal ^ q :=
      (ENNReal.ofReal_rpow_of_nonneg (x := (discreteIntFractionalMaximalENorm α x m).toReal)
        ENNReal.toReal_nonneg hq_pos.le).symm
    rw [discreteIntFractionalMaximal_def,
      ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg q),
      hmrpow, ENNReal.ofReal_toReal (hfin m).ne]
  have hLHS_rpow : ENNReal.ofReal (∑' m : ℤ, discreteIntFractionalMaximal α x m ^ q * ω m ^ q) ^
      (1 / q) =
      ENNReal.ofReal ((∑' m : ℤ, discreteIntFractionalMaximal α x m ^ q * ω m ^ q) ^ (1 / q)) :=
    ENNReal.ofReal_rpow_of_nonneg (x := ∑' m : ℤ, discreteIntFractionalMaximal α x m ^ q * ω m ^ q)
      (tsum_nonneg hLHS_nonneg) (one_div_nonneg.mpr hq_pos.le)
  rw [hLHS_eq, hLHS_rpow] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le
    (Real.rpow_nonneg (tsum_nonneg hRHS_nonneg) _))).mp hb

end

end MeasureTheory
