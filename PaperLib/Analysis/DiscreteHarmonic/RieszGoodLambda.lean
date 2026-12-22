module

public import PaperLib.Analysis.DiscreteHarmonic.FractionalOperators
public import PaperLib.Analysis.DiscreteHarmonic.ReverseHolder
public import PaperLib.Analysis.DiscreteHarmonic.TwoWeightMuckenhoupt

/-!
# Discrete Good-λ Inequalities and Local $\ell^q_v$ Domination for $I_\alpha$

This module establishes the discrete good-$\lambda$ inequality comparing superlevel sets of
the discrete Riesz potential $I_\alpha$ and the discrete fractional maximal operator $M_\alpha$
under Muckenhoupt $\mathcal{A}_\infty(\mathbb{Z})$ weights, together with its two primary
consequences:

1. **Symmetric-interval good-$\lambda$ inequality**
   (`discreteIntRieszPotential_good_lambda_symmInterval`): for $0 < \alpha < 1$, $q \in \mathbb{R}$,
   $v \in \mathcal{A}_\infty(\mathbb{Z})$, $b \ge 6$, and any nonnegative sequence $x$
   supported in $S_{m, N}$, there exists $c > 0$ depending only on $\alpha, q, v, b$ such that
   for all $a > 0$,
   $$v(\{k \in S_{m, N} : I_\alpha x(k) > a b\})
     \le v(\{k \in S_{m, N} : M_\alpha x(k) > a c\})
         + \frac{b^{-q}}{2} v(\{k \in S_{m, N} : I_\alpha x(k) > a\}).$$
2. **Local $\ell^q_v(S_{m, N})$ domination** (`sum_rpow_discreteIntRieszPotential_le_maximal`):
   for $0 < \alpha < 1$, $q > 0$, $v \in \mathcal{A}_\infty(\mathbb{Z})$, and any sequence $x$
   supported in $S_{m, N}$,
   $$\sum_{k \in S_{m, N}} |I_\alpha x(k)|^q v(k)
     \le C \sum_{k \in S_{m, N}} (M_\alpha x(k))^q v(k).$$
3. **Global weak-type domination** (`discreteIntRieszPotential_weak_le_maximal`):
   for $0 < \alpha < 1$, $q > 0$, $v \in \mathcal{A}_\infty(\mathbb{Z})$, and any
   $x \in \ell^1(\mathbb{Z})$,
   $$\|I_\alpha x\|_{\ell^{q, \mathrm{weak}}_v(\mathbb{Z})}
     \le C \|M_\alpha x\|_{\ell^{q, \mathrm{weak}}_v(\mathbb{Z})}.$$

## References

- B. Muckenhoupt and R. L. Wheeden, *Weighted norm inequalities for fractional integrals*,
  Trans. Amer. Math. Soc. **192** (1974), 261--274.
- X. B. Hao, S. Yang, and B. D. Li, *Estimates of discrete Riesz potentials on discrete weighted
  Lebesgue spaces*, Ann. Funct. Anal. **15** (2024), 51.
* Xiong Hu, Xuebing Hao, Baode Li, *Endpoint estimates of discrete fractional operators on
  discrete weighted Lebesgue spaces*, arXiv:2412.19402 (2024) (source licensed under CC BY 4.0).
-/

open scoped ENNReal NNReal

namespace MeasureTheory

public section

/-! ### 1. Connected-Component Decomposition of Finite Subsets of `ℤ` -/

private noncomputable def finsetLeftDist {A : Finset ℤ} {k : ℤ} (hk : k ∈ A) : ℕ := by
  classical
  exact ((Finset.range (A.card + 1)).filter
    (fun d ↦ ∀ j : ℕ, j ≤ d → k - (j : ℤ) ∈ A)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0; simpa using hk⟩⟩

private noncomputable def finsetRightDist {A : Finset ℤ} {k : ℤ} (hk : k ∈ A) : ℕ := by
  classical
  exact ((Finset.range (A.card + 1)).filter
    (fun d ↦ ∀ j : ℕ, j ≤ d → k + (j : ℤ) ∈ A)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0; simpa using hk⟩⟩

private noncomputable def finsetCompInt {A : Finset ℤ} {k : ℤ} (hk : k ∈ A) : Finset ℤ :=
  Finset.Icc (k - (finsetLeftDist hk : ℤ)) (k + (finsetRightDist hk : ℤ))

private lemma finsetLeftDist_spec {A : Finset ℤ} {k : ℤ} (hk : k ∈ A) :
    (∀ j : ℕ, j ≤ finsetLeftDist hk → k - (j : ℤ) ∈ A) ∧
      (k - (finsetLeftDist hk : ℤ)) - 1 ∉ A := by
  classical
  let F := (Finset.range (A.card + 1)).filter (fun d ↦ ∀ j : ℕ, j ≤ d → k - (j : ℤ) ∈ A)
  have h0 : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj ↦ by
    have hj0 : j = 0 := by omega
    subst hj0; simpa using hk⟩
  have hmem : finsetLeftDist hk ∈ F := Finset.max'_mem F ⟨0, h0⟩
  have hprop := (Finset.mem_filter.mp hmem).2
  refine ⟨hprop, fun hprev ↦ ?_⟩
  set d := finsetLeftDist hk
  have hsub : Finset.Icc (k - ((d + 1 : ℕ) : ℤ)) k ⊆ A := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    by_cases hzeq : z = k - ((d + 1 : ℕ) : ℤ)
    · subst hzeq; push_cast; convert hprev using 1; ring
    · have hle : (k - z).toNat ≤ d := by omega
      have hzq : k - ((k - z).toNat : ℤ) = z := by omega
      rw [← hzq]
      exact hprop (k - z).toNat hle
  have hcard : d + 2 ≤ A.card := by
    have h1 := Finset.card_le_card hsub
    rw [Int.card_Icc] at h1
    omega
  have hd1_mem : d + 1 ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj ↦ ?_⟩
    by_cases hjd : j ≤ d
    · exact hprop j hjd
    · have hjeq : j = d + 1 := by omega
      subst hjeq; push_cast; convert hprev using 1; ring
  have hle_max := Finset.le_max' F (d + 1) hd1_mem
  change d + 1 ≤ d at hle_max
  omega

private lemma finsetRightDist_spec {A : Finset ℤ} {k : ℤ} (hk : k ∈ A) :
    (∀ j : ℕ, j ≤ finsetRightDist hk → k + (j : ℤ) ∈ A) ∧
      (k + (finsetRightDist hk : ℤ)) + 1 ∉ A := by
  classical
  let F := (Finset.range (A.card + 1)).filter (fun d ↦ ∀ j : ℕ, j ≤ d → k + (j : ℤ) ∈ A)
  have h0 : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj ↦ by
    have hj0 : j = 0 := by omega
    subst hj0; simpa using hk⟩
  have hmem : finsetRightDist hk ∈ F := Finset.max'_mem F ⟨0, h0⟩
  have hprop := (Finset.mem_filter.mp hmem).2
  refine ⟨hprop, fun hnext ↦ ?_⟩
  set d := finsetRightDist hk
  have hsub : Finset.Icc k (k + ((d + 1 : ℕ) : ℤ)) ⊆ A := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    by_cases hzeq : z = k + ((d + 1 : ℕ) : ℤ)
    · subst hzeq; push_cast; convert hnext using 1; ring
    · have hle : (z - k).toNat ≤ d := by omega
      have hzq : k + ((z - k).toNat : ℤ) = z := by omega
      rw [← hzq]
      exact hprop (z - k).toNat hle
  have hcard : d + 2 ≤ A.card := by
    have h1 := Finset.card_le_card hsub
    rw [Int.card_Icc] at h1
    omega
  have hd1_mem : d + 1 ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj ↦ ?_⟩
    by_cases hjd : j ≤ d
    · exact hprop j hjd
    · have hjeq : j = d + 1 := by omega
      subst hjeq; push_cast; convert hnext using 1; ring
  have hle_max := Finset.le_max' F (d + 1) hd1_mem
  change d + 1 ≤ d at hle_max
  omega

private lemma mem_finsetCompInt_self {A : Finset ℤ} {k : ℤ} (hk : k ∈ A) :
    k ∈ finsetCompInt hk := by
  rw [finsetCompInt, Finset.mem_Icc]; omega

private lemma finsetCompInt_subset {A : Finset ℤ} {k : ℤ} (hk : k ∈ A) :
    finsetCompInt hk ⊆ A := by
  intro z hz
  rw [finsetCompInt, Finset.mem_Icc] at hz
  by_cases hzk : z ≤ k
  · have hle : (k - z).toNat ≤ finsetLeftDist hk := by omega
    have hzq : k - ((k - z).toNat : ℤ) = z := by omega
    rw [← hzq]
    exact (finsetLeftDist_spec hk).1 (k - z).toNat hle
  · have hle : (z - k).toNat ≤ finsetRightDist hk := by omega
    have hzq : k + ((z - k).toNat : ℤ) = z := by omega
    rw [← hzq]
    exact (finsetRightDist_spec hk).1 (z - k).toNat hle

private lemma exists_finset_interval_components_aux :
    ∀ (n : ℕ) (A : Finset ℤ), A.card ≤ n →
      ∃ 𝒞 : Finset (Finset ℤ),
        (𝒞 : Set (Finset ℤ)).PairwiseDisjoint id ∧
        𝒞.biUnion id = A ∧
        ∀ J ∈ 𝒞, ∃ u v : ℤ, u ≤ v ∧ J = Finset.Icc u v ∧ u - 1 ∉ A ∧ v + 1 ∉ A
  | 0, A, hA0 => by
    have hempty : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA0)
    subst hempty
    exact ⟨∅, by simp, by simp, by simp⟩
  | n + 1, A, hAn => by
    classical
    by_cases hAne : A.Nonempty
    · obtain ⟨k, hk⟩ := hAne
      let J₀ : Finset ℤ := finsetCompInt hk
      have hJ₀_sub : J₀ ⊆ A := finsetCompInt_subset hk
      have hk_J₀ : k ∈ J₀ := mem_finsetCompInt_self hk
      have hu_out : (k - (finsetLeftDist hk : ℤ)) - 1 ∉ A := (finsetLeftDist_spec hk).2
      have hv_out : (k + (finsetRightDist hk : ℤ)) + 1 ∉ A := (finsetRightDist_spec hk).2
      let A' : Finset ℤ := A \ J₀
      have hA'_lt : A'.card < A.card :=
        Finset.card_lt_card (Finset.sdiff_ssubset hJ₀_sub ⟨k, hk_J₀⟩)
      obtain ⟨𝒞', h𝒞'_disj, h𝒞'_union, h𝒞'_comp⟩ :=
        exists_finset_interval_components_aux n A' (by omega)
      have hJ₀_not_mem : J₀ ∉ 𝒞' := by
        intro hmem
        have hsub : J₀ ⊆ A' := by
          rw [← h𝒞'_union]; exact Finset.subset_biUnion_of_mem id hmem
        exact (Finset.mem_sdiff.mp (hsub hk_J₀)).2 hk_J₀
      refine ⟨insert J₀ 𝒞', ?_, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hJ₀_not_mem]
        refine ⟨h𝒞'_disj, fun J hJ ↦ Finset.disjoint_left.mpr fun z hz₀ hzJ ↦ ?_⟩
        have hzA' : z ∈ A' := by
          rw [← h𝒞'_union]; exact Finset.mem_biUnion.mpr ⟨J, hJ, hzJ⟩
        exact (Finset.mem_sdiff.mp hzA').2 hz₀
      · rw [Finset.biUnion_insert, id_eq, h𝒞'_union]
        exact Finset.union_sdiff_of_subset hJ₀_sub
      · intro J hJ
        rcases Finset.mem_insert.mp hJ with rfl | hJ'
        · exact ⟨k - (finsetLeftDist hk : ℤ), k + (finsetRightDist hk : ℤ),
            by omega, rfl, hu_out, hv_out⟩
        · obtain ⟨u, v, huv, rfl, hu', hv'⟩ := h𝒞'_comp J hJ'
          refine ⟨u, v, huv, rfl, fun huA ↦ hu' ?_, fun hvA ↦ hv' ?_⟩
          · rw [Finset.mem_sdiff]; refine ⟨huA, fun huJ₀ ↦ ?_⟩
            have hu_mem : u ∈ A' := by
              rw [← h𝒞'_union]
              exact Finset.mem_biUnion.mpr ⟨_, hJ', Finset.left_mem_Icc.mpr huv⟩
            have hu_not_J₀ : u ∉ J₀ := (Finset.mem_sdiff.mp hu_mem).2
            dsimp only [J₀, finsetCompInt] at huJ₀ hu_not_J₀
            rw [Finset.mem_Icc] at huJ₀ hu_not_J₀
            have hueq : u = k + (finsetRightDist hk : ℤ) + 1 := by omega
            exact hv_out (hueq ▸ (by
              have hu_mem' : u ∈ A' := by
                rw [← h𝒞'_union]
                exact Finset.mem_biUnion.mpr ⟨_, hJ', Finset.left_mem_Icc.mpr huv⟩
              exact (Finset.mem_sdiff.mp hu_mem').1))
          · rw [Finset.mem_sdiff]; refine ⟨hvA, fun hvJ₀ ↦ ?_⟩
            have hv_mem : v ∈ A' := by
              rw [← h𝒞'_union]
              exact Finset.mem_biUnion.mpr ⟨_, hJ', Finset.right_mem_Icc.mpr huv⟩
            have hv_not_J₀ : v ∉ J₀ := (Finset.mem_sdiff.mp hv_mem).2
            dsimp only [J₀, finsetCompInt] at hvJ₀ hv_not_J₀
            rw [Finset.mem_Icc] at hvJ₀ hv_not_J₀
            have hveq : v = k - (finsetLeftDist hk : ℤ) - 1 := by omega
            exact hu_out (hveq ▸ (by
              have hv_mem' : v ∈ A' := by
                rw [← h𝒞'_union]
                exact Finset.mem_biUnion.mpr ⟨_, hJ', Finset.right_mem_Icc.mpr huv⟩
              exact (Finset.mem_sdiff.mp hv_mem').1))
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      subst hAne
      exact ⟨∅, by simp, by simp, by simp⟩

private lemma exists_finset_interval_components (A : Finset ℤ) :
    ∃ 𝒞 : Finset (Finset ℤ),
      (𝒞 : Set (Finset ℤ)).PairwiseDisjoint id ∧
      𝒞.biUnion id = A ∧
      ∀ J ∈ 𝒞, ∃ u v : ℤ, u ≤ v ∧ J = Finset.Icc u v ∧ u - 1 ∉ A ∧ v + 1 ∉ A :=
  exists_finset_interval_components_aux A.card A le_rfl

/-! ### 2. Good-`λ` Decomposition on Connected Components of `{I_α x > a} ∩ S_{m, N}` -/

private lemma discreteIntRieszPotential_eq_sum_supp {α : ℝ}
    {x : ℤ → ℝ} {S : Finset ℤ} (hsupp : ∀ i, i ∉ S → x i = 0) (k : ℤ) :
    discreteIntRieszPotential α x k =
      ∑ i ∈ S, if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α) := by
  rw [discreteIntRieszPotential_def, tsum_eq_sum (s := S) fun i hi ↦ by
    split_ifs <;> simp [hsupp i hi]]

private lemma sum_discreteIntRieszPotential_over_interval_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℤ → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) {B J : Finset ℤ}
    (hsupp : ∀ i, i ∉ B → x i = 0) {R : ℕ}
    (hdist : ∀ i ∈ B, ∀ k ∈ J, (k - i).natAbs ≤ R) :
    ∑ k ∈ J, discreteIntRieszPotential α x k ≤
      (2 / α) * (R : ℝ) ^ α * ∑ i ∈ B, x i := by
  have hswap : ∑ k ∈ J, discreteIntRieszPotential α x k =
      ∑ i ∈ B, x i * ∑ k ∈ J, (if i = k then (0 : ℝ) else ((k - i).natAbs : ℝ) ^ (α - 1)) := by
    calc ∑ k ∈ J, discreteIntRieszPotential α x k
        = ∑ k ∈ J, ∑ i ∈ B, if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α) :=
          Finset.sum_congr rfl fun k _ ↦ discreteIntRieszPotential_eq_sum_supp hsupp k
      _ = ∑ i ∈ B, ∑ k ∈ J,
            if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α) := Finset.sum_comm
      _ = ∑ i ∈ B, x i *
            ∑ k ∈ J, (if i = k then (0 : ℝ) else ((k - i).natAbs : ℝ) ^ (α - 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs
          · ring
          · rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]
  have hkern : ∀ i ∈ B,
      ∑ k ∈ J, (if i = k then (0 : ℝ) else ((k - i).natAbs : ℝ) ^ (α - 1)) ≤
        (2 / α) * (R : ℝ) ^ α := by
    intro i hi
    let J' : Finset ℤ := J.filter (fun k ↦ i ≠ k)
    have heq : ∑ k ∈ J, (if i = k then (0 : ℝ) else ((k - i).natAbs : ℝ) ^ (α - 1)) =
        ∑ k ∈ J', ((k - i).natAbs : ℝ) ^ (α - 1) := by
      simp only [J', Finset.sum_filter, ite_not]
    rw [heq]
    let f : ℤ → ℕ := fun k ↦ (k - i).natAbs
    have hmaps : Set.MapsTo f (J' : Set ℤ) (Finset.Icc 1 R : Set ℕ) := by
      intro k hk
      rw [Finset.mem_coe, Finset.mem_filter] at hk
      rw [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hk.2)), hdist i hi k hk.1⟩
    have hfib : ∀ d ∈ Finset.Icc 1 R,
        ∑ k ∈ J' with f k = d, ((k - i).natAbs : ℝ) ^ (α - 1) ≤ 2 * (d : ℝ) ^ (α - 1) := by
      intro d _
      have hsub_pair : J'.filter (fun k ↦ f k = d) ⊆ ({i + (d : ℤ), i - (d : ℤ)} : Finset ℤ) := by
        intro k hk
        rw [Finset.mem_filter] at hk
        rw [Finset.mem_insert, Finset.mem_singleton]
        have habs : ((k - i).natAbs : ℤ) = (d : ℤ) := by exact_mod_cast hk.2
        have h1 : |k - i| = (d : ℤ) := (Int.abs_eq_natAbs _).trans habs
        rcases le_total 0 (k - i) with h | h
        · rw [abs_of_nonneg h] at h1; left; omega
        · rw [abs_of_nonpos h] at h1; right; omega
      have hcard2 : (J'.filter (fun k ↦ f k = d)).card ≤ 2 :=
        (Finset.card_le_card hsub_pair).trans (Finset.card_le_two)
      calc ∑ k ∈ J' with f k = d, ((k - i).natAbs : ℝ) ^ (α - 1)
          = ∑ _k ∈ J' with f _k = d, (d : ℝ) ^ (α - 1) :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hfk : f k = d := (Finset.mem_filter.mp hk).2
              dsimp [f] at hfk
              rw [hfk]
        _ = ((J'.filter (fun k ↦ f k = d)).card : ℝ) * (d : ℝ) ^ (α - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (d : ℝ) ^ (α - 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard2)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc ∑ k ∈ J', ((k - i).natAbs : ℝ) ^ (α - 1)
        = ∑ d ∈ Finset.Icc 1 R, ∑ k ∈ J' with f k = d, ((k - i).natAbs : ℝ) ^ (α - 1) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ d ∈ Finset.Icc 1 R, 2 * (d : ℝ) ^ (α - 1) := Finset.sum_le_sum hfib
      _ = 2 * ∑ d ∈ Finset.Icc 1 R, (d : ℝ) ^ (α - 1) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ((R : ℝ) ^ α / α) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_sub_one_le hα0 hα1 R) zero_le_two
      _ = (2 / α) * (R : ℝ) ^ α := by ring
  rw [hswap]
  calc ∑ i ∈ B, x i * ∑ k ∈ J, (if i = k then (0 : ℝ) else ((k - i).natAbs : ℝ) ^ (α - 1))
      ≤ ∑ i ∈ B, x i * ((2 / α) * (R : ℝ) ^ α) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hkern i hi) (hx_nonneg i)
    _ = (2 / α) * (R : ℝ) ^ α * ∑ i ∈ B, x i := by rw [← Finset.sum_mul]; ring

private lemma outer_tail_bound_of_adj {α a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {x : ℤ → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i) {S : Finset ℤ} (hsupp : ∀ i, i ∉ S → x i = 0)
    {k₀ kStar : ℤ} {L : ℕ} (hL : 1 ≤ L) (hkStar : kStar ∈ discreteSymmInterval k₀ L)
    (hk₀ : discreteIntRieszPotential α x k₀ ≤ a) :
    ∀ k ∈ discreteSymmInterval k₀ L,
      discreteIntRieszPotential α
          (fun i ↦ if i ∉ discreteSymmInterval k₀ (2 * L) then x i else 0) k ≤
        a + 6 * (1 - α) * (6 : ℝ) ^ (2 - α) * (9 : ℝ) ^ (1 - α) *
          discreteIntFractionalMaximal α x kStar := by
  intro k hk
  let Ibig : Finset ℤ := discreteSymmInterval k₀ (2 * L)
  let x₂ : ℤ → ℝ := fun i ↦ if i ∉ Ibig then x i else 0
  have hx₂_supp : ∀ i, i ∉ S.filter (fun i ↦ i ∉ Ibig) → x₂ i = 0 := fun i hi ↦ by
    dsimp [x₂]; split_ifs with hmem
    · rfl
    · by_cases hiS : i ∈ S
      · exfalso; exact hi (Finset.mem_filter.mpr ⟨hiS, hmem⟩)
      · exact hsupp i hiS
  let B : Finset ℤ := S.filter (fun i ↦ i ∉ Ibig)
  have hx_summ : Summable (fun i ↦ |x i|) :=
    summable_of_ne_finset_zero (s := S) fun i hi ↦ by simp [hsupp i hi]
  have hM_fin := discreteIntFractionalMaximalENorm_lt_top_of_summable hα1.le hx_summ kStar
  let M₀ : ℕ := B.sup (fun i ↦ (k₀ - i).natAbs) + 1
  have hB_shells : ∀ i ∈ B, ∃ ℓ ∈ Finset.range (M₀ + 1),
      2 ^ ℓ * L < (k₀ - i).natAbs ∧ (k₀ - i).natAbs ≤ 2 ^ (ℓ + 1) * L := by
    intro i hi
    have hiB := Finset.mem_filter.mp hi
    have hi_out : 2 * L < (k₀ - i).natAbs := by
      have h1 := hiB.2
      rw [mem_discreteSymmInterval_iff_abs] at h1
      have habs : |i - k₀| = ((k₀ - i).natAbs : ℤ) := by
        rw [abs_sub_comm]; exact Int.abs_eq_natAbs _
      omega
    have hi_le : (k₀ - i).natAbs ≤ 2 ^ (M₀ + 1) * L := by
      have hsup : (k₀ - i).natAbs ≤ M₀ :=
        Nat.le_succ_of_le (Finset.le_sup (f := fun j ↦ (k₀ - j).natAbs) hi)
      have hpow : M₀ ≤ 2 ^ (M₀ + 1) :=
        le_trans (by omega : M₀ ≤ M₀ + 1) (Nat.le_of_lt (Nat.lt_two_pow_self))
      nlinarith
    have hex : ∀ m : ℕ, (k₀ - i).natAbs ≤ 2 ^ (m + 1) * L →
        ∃ ℓ ∈ Finset.range (m + 1),
          2 ^ ℓ * L < (k₀ - i).natAbs ∧ (k₀ - i).natAbs ≤ 2 ^ (ℓ + 1) * L := by
      intro m
      induction m with
      | zero =>
        intro hm
        exfalso; omega
      | succ n ih =>
        intro hm
        by_cases hgt : 2 ^ (n + 1) * L < (k₀ - i).natAbs
        · exact ⟨n + 1, Finset.mem_range.mpr (by omega), hgt, hm⟩
        · push Not at hgt
          obtain ⟨ℓ, hℓ, hlo, hhi⟩ := ih hgt
          rw [Finset.mem_range] at hℓ
          exact ⟨ℓ, Finset.mem_range.mpr (by omega), hlo, hhi⟩
    exact hex M₀ hi_le
  let shell : ℕ → Finset ℤ := fun ℓ ↦ B.filter fun i ↦
    2 ^ ℓ * L < (k₀ - i).natAbs ∧ (k₀ - i).natAbs ≤ 2 ^ (ℓ + 1) * L
  have hshell_sum : ∀ ℓ : ℕ,
      ∑ i ∈ shell ℓ, x i ≤
        (9 * (2 : ℝ) ^ ℓ * (L : ℝ)) ^ (1 - α) * discreteIntFractionalMaximal α x kStar := by
    intro ℓ
    let Rℓ : ℕ := 2 ^ (ℓ + 2) * L
    have hsub : shell ℓ ⊆ discreteSymmInterval kStar Rℓ := by
      intro i hi
      have hi_mem := (Finset.mem_filter.mp hi).2
      have hkStar' := mem_discreteSymmInterval.mp hkStar
      rw [mem_discreteSymmInterval]
      have hi_le : |k₀ - i| ≤ (2 : ℤ) ^ (ℓ + 1) * (L : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hi_mem.2
      have hpow : 2 ^ (ℓ + 1) * L + L ≤ Rℓ := by
        have h1 : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_two_pow
        have h2 : L ≤ 2 ^ (ℓ + 1) * L := Nat.le_mul_of_pos_left L (by omega)
        calc 2 ^ (ℓ + 1) * L + L ≤ 2 ^ (ℓ + 1) * L + 2 ^ (ℓ + 1) * L := Nat.add_le_add_left h2 _
          _ = 2 ^ (ℓ + 2) * L := by ring
      have hpow' : ((2 ^ (ℓ + 1) * L : ℕ) : ℤ) + (L : ℤ) ≤ (Rℓ : ℤ) := by exact_mod_cast hpow
      push_cast at hpow'
      omega
    have hcard_le : ((discreteSymmInterval kStar Rℓ).card : ℝ) ≤ 9 * (2 : ℝ) ^ ℓ * (L : ℝ) := by
      rw [card_discreteSymmInterval]
      dsimp [Rℓ]; push_cast
      have h2l : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ one_le_two
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
      have hpow2 : (2 : ℝ) ^ (ℓ + 2) = 4 * (2 : ℝ) ^ ℓ := by ring
      rw [hpow2]
      nlinarith
    have hmax := sum_abs_div_rpow_le_discreteIntFractionalMaximal (α := α) hM_fin Rℓ
    rw [div_le_iff₀
      (Real.rpow_pos_of_pos (by rw [card_discreteSymmInterval]; positivity) _)] at hmax
    have hrpow : ((discreteSymmInterval kStar Rℓ).card : ℝ) ^ (1 - α) ≤
        (9 * (2 : ℝ) ^ ℓ * (L : ℝ)) ^ (1 - α) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (sub_pos.mpr hα1).le
    calc ∑ i ∈ shell ℓ, x i
        = ∑ i ∈ shell ℓ, |x i| := Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (hx_nonneg i)).symm
      _ ≤ ∑ i ∈ discreteSymmInterval kStar Rℓ, |x i| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
      _ ≤ discreteIntFractionalMaximal α x kStar *
            ((discreteSymmInterval kStar Rℓ).card : ℝ) ^ (1 - α) := hmax
      _ ≤ discreteIntFractionalMaximal α x kStar * (9 * (2 : ℝ) ^ ℓ * (L : ℝ)) ^ (1 - α) :=
          mul_le_mul_of_nonneg_left hrpow (discreteIntFractionalMaximal_nonneg _ _ _)
      _ = (9 * (2 : ℝ) ^ ℓ * (L : ℝ)) ^ (1 - α) * discreteIntFractionalMaximal α x kStar := by ring
  have hk₀_self := self_mem_discreteSymmInterval k₀ L
  have hdiff_pt : ∀ i ∈ B,
      x i / ((k - i).natAbs : ℝ) ^ (1 - α) ≤
        x i / ((k₀ - i).natAbs : ℝ) ^ (1 - α) +
          (1 - α) * (6 : ℝ) ^ (2 - α) * ((discreteSymmInterval k₀ L).card : ℝ) *
            (((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i) := by
    intro i hi
    have hi_not : i ∉ discreteSymmInterval k₀ (2 * L) := (Finset.mem_filter.mp hi).2
    have hlip := abs_rpow_sub_rpow_le_of_mem_symmInterval hα0 hα1 hk hk₀_self hi_not
    have hcen := abs_rpow_le_two_rpow_mul_center_of_not_mem (α := α) (by linarith) hk hi_not
    have hsub_le : ((k - i).natAbs : ℝ) ^ (α - 1) - ((k₀ - i).natAbs : ℝ) ^ (α - 1) ≤
        (1 - α) * (6 : ℝ) ^ (2 - α) * ((discreteSymmInterval k₀ L).card : ℝ) *
          ((k₀ - i).natAbs : ℝ) ^ (α - 2) := by
      have h1 := (le_abs_self _).trans hlip
      have h6 : (3 : ℝ) ^ (2 - α) * (2 : ℝ) ^ (2 - α) = (6 : ℝ) ^ (2 - α) := by
        rw [← Real.mul_rpow zero_le_three zero_le_two]; norm_num
      calc ((k - i).natAbs : ℝ) ^ (α - 1) - ((k₀ - i).natAbs : ℝ) ^ (α - 1)
          ≤ (1 - α) * (3 : ℝ) ^ (2 - α) * ((discreteSymmInterval k₀ L).card : ℝ) *
              ((k - i).natAbs : ℝ) ^ (α - 2) := h1
        _ ≤ (1 - α) * (3 : ℝ) ^ (2 - α) * ((discreteSymmInterval k₀ L).card : ℝ) *
              ((2 : ℝ) ^ (2 - α) * ((k₀ - i).natAbs : ℝ) ^ (α - 2)) :=
            mul_le_mul_of_nonneg_left hcen (by positivity)
        _ = (1 - α) * ((3 : ℝ) ^ (2 - α) * (2 : ℝ) ^ (2 - α)) *
              ((discreteSymmInterval k₀ L).card : ℝ) * ((k₀ - i).natAbs : ℝ) ^ (α - 2) := by ring
        _ = (1 - α) * (6 : ℝ) ^ (2 - α) * ((discreteSymmInterval k₀ L).card : ℝ) *
              ((k₀ - i).natAbs : ℝ) ^ (α - 2) := by rw [h6]
    have hmul := mul_le_mul_of_nonneg_right hsub_le (hx_nonneg i)
    have hpow1 : x i / ((k - i).natAbs : ℝ) ^ (1 - α) =
        ((k - i).natAbs : ℝ) ^ (α - 1) * x i := by
      rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]
    have hpow0 : x i / ((k₀ - i).natAbs : ℝ) ^ (1 - α) =
        ((k₀ - i).natAbs : ℝ) ^ (α - 1) * x i := by
      rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg (Nat.cast_nonneg _), neg_sub]
    rw [hpow1, hpow0]
    linarith [show (((k - i).natAbs : ℝ) ^ (α - 1) - ((k₀ - i).natAbs : ℝ) ^ (α - 1)) * x i =
      ((k - i).natAbs : ℝ) ^ (α - 1) * x i - ((k₀ - i).natAbs : ℝ) ^ (α - 1) * x i by ring]
  have hsum_k₀ : ∑ i ∈ B, x i / ((k₀ - i).natAbs : ℝ) ^ (1 - α) ≤ a := by
    have heq : ∑ i ∈ B, x i / ((k₀ - i).natAbs : ℝ) ^ (1 - α) =
        discreteIntRieszPotential α x₂ k₀ := by
      rw [discreteIntRieszPotential_eq_sum_supp hx₂_supp k₀]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_not : i ∉ Ibig := (Finset.mem_filter.mp hi).2
      have hik₀ : i ≠ k₀ := fun h ↦ hi_not (h ▸ self_mem_discreteSymmInterval k₀ (2 * L))
      simp [x₂, hi_not, hik₀]
    rw [heq]
    refine le_trans ?_ hk₀
    rw [discreteIntRieszPotential_def, discreteIntRieszPotential_def]
    refine (summable_of_ne_finset_zero (s := B) fun i hi ↦ by
      split_ifs <;> simp [hx₂_supp i hi]).tsum_le_tsum (fun i ↦ ?_)
      (summable_of_ne_finset_zero (s := S) fun i hi ↦ by
        split_ifs <;> simp [hsupp i hi])
    split_ifs with hik
    · exact le_rfl
    · refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      dsimp [x₂]
      split_ifs <;> [exact hx_nonneg i; exact le_rfl]
  have htail_sum : ∑ i ∈ B, ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i ≤
      2 * ((9 : ℝ) ^ (1 - α) * (L : ℝ)⁻¹ * discreteIntFractionalMaximal α x kStar) := by
    have hpart : ∀ i ∈ B, ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i ≤
        ∑ ℓ ∈ Finset.range (M₀ + 1),
          if i ∈ shell ℓ then ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i else 0 := by
      intro i hi
      obtain ⟨ℓ, hℓ, hlo, hhi⟩ := hB_shells i hi
      have hmem : i ∈ shell ℓ := Finset.mem_filter.mpr ⟨hi, hlo, hhi⟩
      calc ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i
          = if i ∈ shell ℓ then ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i else 0 :=
            (ite_eq_left hmem).symm
        _ ≤ ∑ ℓ' ∈ Finset.range (M₀ + 1),
              if i ∈ shell ℓ' then ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i else 0 :=
            Finset.single_le_sum (f := fun ℓ' ↦
              if i ∈ shell ℓ' then ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i else 0)
              (fun _ _ ↦ by split_ifs <;> positivity [hx_nonneg i]) hℓ
    have hshell_est : ∀ ℓ ∈ Finset.range (M₀ + 1),
        (∑ i ∈ B, if i ∈ shell ℓ then ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i else 0) ≤
          (9 : ℝ) ^ (1 - α) * (L : ℝ)⁻¹ * discreteIntFractionalMaximal α x kStar *
            ((1 / 2 : ℝ) ^ ℓ) := by
      intro ℓ _
      rw [← Finset.sum_filter, show B.filter (fun i ↦ i ∈ shell ℓ) = shell ℓ by
        ext i; simp [shell]]
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have hterm : ∀ i ∈ shell ℓ, ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i ≤
          ((2 : ℝ) ^ ℓ * (L : ℝ)) ^ (α - 2) * x i := by
        intro i hi
        have hlo := (Finset.mem_filter.mp hi).2.1
        have hloR : (2 : ℝ) ^ ℓ * (L : ℝ) ≤ ((k₀ - i).natAbs : ℝ) := by exact_mod_cast hlo.le
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by positivity) hloR (by linarith)) (hx_nonneg i)
      calc ∑ i ∈ shell ℓ, ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i
          ≤ ∑ i ∈ shell ℓ, ((2 : ℝ) ^ ℓ * (L : ℝ)) ^ (α - 2) * x i := Finset.sum_le_sum hterm
        _ = ((2 : ℝ) ^ ℓ * (L : ℝ)) ^ (α - 2) * ∑ i ∈ shell ℓ, x i := by rw [← Finset.mul_sum]
        _ ≤ ((2 : ℝ) ^ ℓ * (L : ℝ)) ^ (α - 2) *
              ((9 * (2 : ℝ) ^ ℓ * (L : ℝ)) ^ (1 - α) * discreteIntFractionalMaximal α x kStar) :=
            mul_le_mul_of_nonneg_left (hshell_sum ℓ) (by positivity)
        _ = (9 : ℝ) ^ (1 - α) *
              (((2 : ℝ) ^ ℓ) ^ (α - 2) * ((2 : ℝ) ^ ℓ) ^ (1 - α)) *
              ((L : ℝ) ^ (α - 2) * (L : ℝ) ^ (1 - α)) * discreteIntFractionalMaximal α x kStar := by
            rw [Real.mul_rpow (by positivity) hL_pos.le,
              show 9 * (2 : ℝ) ^ ℓ * (L : ℝ) = 9 * ((2 : ℝ) ^ ℓ * (L : ℝ)) by ring,
              Real.mul_rpow (by norm_num) (by positivity),
              Real.mul_rpow (by positivity) hL_pos.le]
            ring
        _ = (9 : ℝ) ^ (1 - α) * (L : ℝ)⁻¹ * discreteIntFractionalMaximal α x kStar *
              ((1 / 2 : ℝ) ^ ℓ) := by
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
            rw [← Real.rpow_add h2pos, ← Real.rpow_add hL_pos,
              show α - 2 + (1 - α) = -1 by ring, Real.rpow_neg_one, Real.rpow_neg_one,
              ← inv_pow]
            norm_num; ring
    have hgeom : ∑ ℓ ∈ Finset.range (M₀ + 1), (1 / 2 : ℝ) ^ ℓ ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M₀ + 1) by positivity,
        show (((1 / 2 : ℝ) ^ (M₀ + 1) - 1) / (1 / 2 - 1)) =
          2 * (1 - (1 / 2 : ℝ) ^ (M₀ + 1)) by ring]
    have hMnn := discreteIntFractionalMaximal_nonneg α x kStar
    calc ∑ i ∈ B, ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i
        ≤ ∑ i ∈ B, ∑ ℓ ∈ Finset.range (M₀ + 1),
            if i ∈ shell ℓ then ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i else 0 :=
          Finset.sum_le_sum hpart
      _ = ∑ ℓ ∈ Finset.range (M₀ + 1), ∑ i ∈ B,
            if i ∈ shell ℓ then ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i else 0 := Finset.sum_comm
      _ ≤ ∑ ℓ ∈ Finset.range (M₀ + 1),
            (9 : ℝ) ^ (1 - α) * (L : ℝ)⁻¹ * discreteIntFractionalMaximal α x kStar *
              ((1 / 2 : ℝ) ^ ℓ) := Finset.sum_le_sum hshell_est
      _ = (9 : ℝ) ^ (1 - α) * (L : ℝ)⁻¹ * discreteIntFractionalMaximal α x kStar *
            ∑ ℓ ∈ Finset.range (M₀ + 1), (1 / 2 : ℝ) ^ ℓ := by rw [← Finset.mul_sum]
      _ ≤ (9 : ℝ) ^ (1 - α) * (L : ℝ)⁻¹ * discreteIntFractionalMaximal α x kStar * 2 :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * ((9 : ℝ) ^ (1 - α) * (L : ℝ)⁻¹ * discreteIntFractionalMaximal α x kStar) := by ring
  have hx₂_eq : discreteIntRieszPotential α x₂ k =
      ∑ i ∈ B, x i / ((k - i).natAbs : ℝ) ^ (1 - α) := by
    rw [discreteIntRieszPotential_eq_sum_supp hx₂_supp k]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_not : i ∉ Ibig := (Finset.mem_filter.mp hi).2
    simp [x₂, hi_not, show i ≠ k from
      fun h ↦ hi_not (h ▸ discreteSymmInterval_mono k₀ (by omega) hk)]
  have hcard_L : ((discreteSymmInterval k₀ L).card : ℝ) * (L : ℝ)⁻¹ ≤ 3 := by
    rw [card_discreteSymmInterval, mul_inv_le_iff₀ (Nat.cast_pos.mpr hL)]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
    push_cast; linarith
  calc discreteIntRieszPotential α x₂ k
      = ∑ i ∈ B, x i / ((k - i).natAbs : ℝ) ^ (1 - α) := hx₂_eq
    _ ≤ ∑ i ∈ B, (x i / ((k₀ - i).natAbs : ℝ) ^ (1 - α) +
          (1 - α) * (6 : ℝ) ^ (2 - α) * ((discreteSymmInterval k₀ L).card : ℝ) *
            (((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i)) := Finset.sum_le_sum hdiff_pt
    _ = (∑ i ∈ B, x i / ((k₀ - i).natAbs : ℝ) ^ (1 - α)) +
          (1 - α) * (6 : ℝ) ^ (2 - α) * ((discreteSymmInterval k₀ L).card : ℝ) *
            ∑ i ∈ B, ((k₀ - i).natAbs : ℝ) ^ (α - 2) * x i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a + (1 - α) * (6 : ℝ) ^ (2 - α) * ((discreteSymmInterval k₀ L).card : ℝ) *
          (2 * ((9 : ℝ) ^ (1 - α) * (L : ℝ)⁻¹ * discreteIntFractionalMaximal α x kStar)) :=
          add_le_add hsum_k₀ (mul_le_mul_of_nonneg_left htail_sum (by positivity))
    _ = a + 2 * (((discreteSymmInterval k₀ L).card : ℝ) * (L : ℝ)⁻¹) *
          ((1 - α) * (6 : ℝ) ^ (2 - α) * (9 : ℝ) ^ (1 - α) *
            discreteIntFractionalMaximal α x kStar) := by ring
    _ ≤ a + 2 * 3 * ((1 - α) * (6 : ℝ) ^ (2 - α) * (9 : ℝ) ^ (1 - α) *
          discreteIntFractionalMaximal α x kStar) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard_L zero_le_two)
            (by positivity [discreteIntFractionalMaximal_nonneg α x kStar]))
    _ = a + 6 * (1 - α) * (6 : ℝ) ^ (2 - α) * (9 : ℝ) ^ (1 - α) *
          discreteIntFractionalMaximal α x kStar := by ring

private lemma component_good_lambda_bound {α q r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {v : ℤ → ℝ} (hRH : IsDiscreteRH r v) {m : ℤ} {N : ℕ}
    {x : ℤ → ℝ} (hx_nonneg : ∀ i, 0 ≤ x i)
    (hx_supp : ∀ i, i ∉ discreteSymmInterval m N → x i = 0)
    {b c : ℝ} (hb : 6 ≤ b) (hc0 : 0 < c)
    (hc_tail : 6 * (1 - α) * (6 : ℝ) ^ (2 - α) * (9 : ℝ) ^ (1 - α) * c ≤ 2)
    (hc_loc : discreteRHNorm r v * ((4 * (3 : ℝ) ^ α * (7 : ℝ) ^ (1 - α) * c / (α * b)) ^
      (1 - 1 / r)) ≤ b ^ (-q) / 2)
    {a : ℝ} (ha : 0 < a) {J : Finset ℤ} (hJ_int : IsDiscreteInterval J)
    (hJ_sub : J ⊆ discreteSymmInterval m N)
    (hJ_adj : J = discreteSymmInterval m N ∨
      ∃ k₀ : ℤ, discreteIntRieszPotential α x k₀ ≤ a ∧ ∀ k ∈ J, (k - k₀).natAbs ≤ J.card) :
    discreteWeightMeasure v ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ (J : Set ℤ)) ≤
      discreteWeightMeasure v
          ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α x k} ∩
            (J : Set ℤ)) +
        ENNReal.ofReal (b ^ (-q) / 2) * discreteWeightMeasure v (J : Set ℤ) := by
  have hv_wt := hRH.isDiscreteWeight
  have hx_summ : Summable (fun i ↦ |x i|) :=
    summable_of_ne_finset_zero (s := discreteSymmInterval m N) fun i hi ↦ by simp [hx_supp i hi]
  by_cases hall : ∀ k ∈ J, ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α x k
  · have hsub1 : ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ (J : Set ℤ)) ⊆
        ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α x k} ∩
          (J : Set ℤ)) :=
      fun k hk ↦ ⟨hall k hk.2, hk.2⟩
    exact (measure_mono hsub1).trans le_self_add
  push Not at hall
  obtain ⟨kStar, hkStarJ, hkStarM⟩ := hall
  have hM_fin := discreteIntFractionalMaximalENorm_lt_top_of_summable hα1.le hx_summ kStar
  have hkStarM_real : discreteIntFractionalMaximal α x kStar ≤ a * c := by
    rw [discreteIntFractionalMaximal_def]
    exact ((ENNReal.toReal_le_toReal hM_fin.ne ENNReal.ofReal_ne_top).mpr hkStarM).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  let L : ℕ := J.card
  have hL : 1 ≤ L := hJ_int.card_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  obtain ⟨k₀, hJ_k₀, hx₂_le⟩ :
      ∃ k₀ : ℤ,
        (∀ k ∈ J, (k - k₀).natAbs ≤ L) ∧
        ∀ k ∈ J,
          discreteIntRieszPotential α
              (fun i ↦ if i ∉ discreteSymmInterval k₀ (2 * L) then x i else 0) k ≤
            (b / 2) * a := by
    rcases hJ_adj with rfl | ⟨k₀, hk₀, hdist⟩
    · refine ⟨m, fun k hk ↦ ?_, fun k _ ↦ ?_⟩
      · have hk' := mem_discreteSymmInterval.mp hk
        dsimp [L]; rw [card_discreteSymmInterval]; omega
      · have hzero : (fun i ↦ if i ∉ discreteSymmInterval m (2 * (discreteSymmInterval m N).card)
            then x i else 0) = 0 := by
          ext i
          simp only [Pi.zero_apply]
          split_ifs with hmem
          · rfl
          · by_cases hiS : i ∈ discreteSymmInterval m N
            · exfalso
              have hle : N ≤ 2 * (discreteSymmInterval m N).card := by
                rw [card_discreteSymmInterval]; omega
              exact hmem (discreteSymmInterval_mono m hle hiS)
            · exact hx_supp i hiS
        rw [hzero, discreteIntRieszPotential_zero]
        positivity
    · refine ⟨k₀, hdist, fun k hk ↦ ?_⟩
      have hk_in : k ∈ discreteSymmInterval k₀ L := by
        rw [mem_discreteSymmInterval_iff_abs]
        have habs : |k - k₀| = ((k - k₀).natAbs : ℤ) := Int.abs_eq_natAbs _
        have := hdist k hk
        omega
      have hkStar_in : kStar ∈ discreteSymmInterval k₀ L := by
        rw [mem_discreteSymmInterval_iff_abs]
        have habs : |kStar - k₀| = ((kStar - k₀).natAbs : ℤ) := Int.abs_eq_natAbs _
        have := hdist kStar hkStarJ
        omega
      have htail := outer_tail_bound_of_adj hα0 hα1 hx_nonneg hx_supp hL hkStar_in hk₀ k hk_in
      set C_tail : ℝ := 6 * (1 - α) * (6 : ℝ) ^ (2 - α) * (9 : ℝ) ^ (1 - α)
      have h1 : C_tail * discreteIntFractionalMaximal α x kStar ≤ (C_tail * c) * a := by
        calc C_tail * discreteIntFractionalMaximal α x kStar
            ≤ C_tail * (a * c) := mul_le_mul_of_nonneg_left hkStarM_real (by positivity)
          _ = (C_tail * c) * a := by ring
      have h2 : (C_tail * c) * a ≤ 2 * a := mul_le_mul_of_nonneg_right hc_tail ha.le
      have hb3 : 3 * a ≤ (b / 2) * a := mul_le_mul_of_nonneg_right (by linarith) ha.le
      linarith
  let Ibig : Finset ℤ := discreteSymmInterval k₀ (2 * L)
  let x₁ : ℤ → ℝ := fun i ↦ if i ∈ Ibig then x i else 0
  let x₂ : ℤ → ℝ := fun i ↦ if i ∉ Ibig then x i else 0
  have hx₁_nonneg : ∀ i, 0 ≤ x₁ i := fun i ↦ by
    dsimp [x₁]; split_ifs <;> [exact hx_nonneg i; exact le_rfl]
  have hx₁_supp : ∀ i, i ∉ Ibig → x₁ i = 0 := fun i hi ↦ by dsimp [x₁]; simp [hi]
  have hsplit_eq : ∀ k : ℤ, discreteIntRieszPotential α x k =
      discreteIntRieszPotential α x₁ k + discreteIntRieszPotential α x₂ k := by
    intro k
    rw [discreteIntRieszPotential_def, discreteIntRieszPotential_def, discreteIntRieszPotential_def]
    have hs1 : Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else x₁ i / ((k - i).natAbs : ℝ) ^ (1 - α)) :=
      summable_of_ne_finset_zero (s := Ibig) fun i hi ↦ by split_ifs <;> simp [hx₁_supp i hi]
    have hs2 : Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else x₂ i / ((k - i).natAbs : ℝ) ^ (1 - α)) :=
      summable_of_ne_finset_zero (s := discreteSymmInterval m N) fun i hi ↦ by
        split_ifs <;> simp [x₂, hx_supp i hi]
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun i ↦ ?_
    dsimp [x₁, x₂]
    split_ifs <;> simp
  let E_ab : Finset ℤ := J.filter (fun k ↦ a * b < discreteIntRieszPotential α x k)
  have hE_gt : ∀ k ∈ E_ab, (a * b) / 2 < discreteIntRieszPotential α x₁ k := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hsp := hsplit_eq k
    have hx₂ := hx₂_le k hk'.1
    linarith [hk'.2]
  have hsum_Ibig : ∑ i ∈ Ibig, x₁ i ≤ (7 * (L : ℝ)) ^ (1 - α) * (a * c) := by
    have hsub_kStar : Ibig ⊆ discreteSymmInterval kStar (3 * L) := by
      intro i hi
      have hi' := mem_discreteSymmInterval.mp hi
      have hkStar_d := hJ_k₀ kStar hkStarJ
      rw [mem_discreteSymmInterval]
      have habs : ((kStar - k₀).natAbs : ℤ) = |kStar - k₀| := (Int.abs_eq_natAbs _).symm
      push_cast; omega
    have hcard_3L : ((discreteSymmInterval kStar (3 * L)).card : ℝ) ≤ 7 * (L : ℝ) := by
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL
      rw [card_discreteSymmInterval]; push_cast; linarith
    have hmax := sum_abs_div_rpow_le_discreteIntFractionalMaximal (α := α) hM_fin (3 * L)
    rw [div_le_iff₀
      (Real.rpow_pos_of_pos (by rw [card_discreteSymmInterval]; positivity) _)] at hmax
    have hrpow : ((discreteSymmInterval kStar (3 * L)).card : ℝ) ^ (1 - α) ≤
        (7 * (L : ℝ)) ^ (1 - α) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_3L (sub_pos.mpr hα1).le
    calc ∑ i ∈ Ibig, x₁ i
        = ∑ i ∈ Ibig, |x i| :=
          Finset.sum_congr rfl fun i hi ↦ by simp [x₁, hi, abs_of_nonneg (hx_nonneg i)]
      _ ≤ ∑ i ∈ discreteSymmInterval kStar (3 * L), |x i| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_kStar fun _ _ _ ↦ abs_nonneg _
      _ ≤ discreteIntFractionalMaximal α x kStar *
            ((discreteSymmInterval kStar (3 * L)).card : ℝ) ^ (1 - α) := hmax
      _ ≤ discreteIntFractionalMaximal α x kStar * (7 * (L : ℝ)) ^ (1 - α) :=
          mul_le_mul_of_nonneg_left hrpow (discreteIntFractionalMaximal_nonneg _ _ _)
      _ ≤ (a * c) * (7 * (L : ℝ)) ^ (1 - α) :=
          mul_le_mul_of_nonneg_right hkStarM_real (by positivity)
      _ = (7 * (L : ℝ)) ^ (1 - α) * (a * c) := by ring
  have hdist_IJ : ∀ i ∈ Ibig, ∀ k ∈ J, (k - i).natAbs ≤ 3 * L := by
    intro i hi k hk
    have hi' := mem_discreteSymmInterval.mp hi
    have hk_d := hJ_k₀ k hk
    have habs : ((k - k₀).natAbs : ℤ) = |k - k₀| := (Int.abs_eq_natAbs _).symm
    omega
  have hsum_J_x₁ : ∑ k ∈ J, discreteIntRieszPotential α x₁ k ≤
      (2 / α) * (3 : ℝ) ^ α * (7 : ℝ) ^ (1 - α) * (L : ℝ) * (a * c) := by
    have h1 := sum_discreteIntRieszPotential_over_interval_le hα0 hα1 hx₁_nonneg hx₁_supp hdist_IJ
    calc ∑ k ∈ J, discreteIntRieszPotential α x₁ k
        ≤ (2 / α) * ((3 * L : ℕ) : ℝ) ^ α * ∑ i ∈ Ibig, x₁ i := h1
      _ ≤ (2 / α) * ((3 * L : ℕ) : ℝ) ^ α * ((7 * (L : ℝ)) ^ (1 - α) * (a * c)) :=
          mul_le_mul_of_nonneg_left hsum_Ibig (by positivity)
      _ = (2 / α) * ((3 : ℝ) ^ α * (L : ℝ) ^ α) *
            ((7 : ℝ) ^ (1 - α) * (L : ℝ) ^ (1 - α) * (a * c)) := by
          push_cast
          rw [Real.mul_rpow zero_le_three hL_pos.le,
            Real.mul_rpow (by norm_num) hL_pos.le]
      _ = (2 / α) * (3 : ℝ) ^ α * (7 : ℝ) ^ (1 - α) *
            ((L : ℝ) ^ α * (L : ℝ) ^ (1 - α)) * (a * c) := by ring
      _ = (2 / α) * (3 : ℝ) ^ α * (7 : ℝ) ^ (1 - α) * (L : ℝ) * (a * c) := by
          rw [← Real.rpow_add hL_pos, add_sub_cancel, Real.rpow_one]
  have hcard_E : (E_ab.card : ℝ) / (J.card : ℝ) ≤
      4 * (3 : ℝ) ^ α * (7 : ℝ) ^ (1 - α) * c / (α * b) := by
    have hab_pos : 0 < (a * b) / 2 := by positivity
    have hmarkov : ((a * b) / 2) * (E_ab.card : ℝ) ≤ ∑ k ∈ J, discreteIntRieszPotential α x₁ k := by
      calc ((a * b) / 2) * (E_ab.card : ℝ)
          = ∑ _k ∈ E_ab, ((a * b) / 2) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ E_ab, discreteIntRieszPotential α x₁ k :=
            Finset.sum_le_sum fun k hk ↦ (hE_gt k hk).le
        _ ≤ ∑ k ∈ J, discreteIntRieszPotential α x₁ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ J) fun k _ _ ↦
              discreteIntRieszPotential_nonneg hx₁_nonneg k
    have hcard_le : (E_ab.card : ℝ) ≤
        (4 * (3 : ℝ) ^ α * (7 : ℝ) ^ (1 - α) * c / (α * b)) * (L : ℝ) := by
      rw [← le_div_iff₀' hab_pos] at hmarkov
      calc (E_ab.card : ℝ)
          ≤ (∑ k ∈ J, discreteIntRieszPotential α x₁ k) / ((a * b) / 2) := hmarkov
        _ ≤ ((2 / α) * (3 : ℝ) ^ α * (7 : ℝ) ^ (1 - α) * (L : ℝ) * (a * c)) / ((a * b) / 2) :=
            div_le_div_of_nonneg_right hsum_J_x₁ hab_pos.le
        _ = (4 * (3 : ℝ) ^ α * (7 : ℝ) ^ (1 - α) * c / (α * b)) * (L : ℝ) := by
            field_simp [hα0.ne', ha.ne', (by linarith : b ≠ 0)]
            norm_num
    dsimp [L] at hcard_le
    rwa [div_le_iff₀ hL_pos]
  have hr_pos : 0 < r := zero_lt_one.trans hRH.one_lt
  have hexp_pos : 0 < 1 - 1 / r := sub_pos.mpr ((div_lt_one hr_pos).mpr hRH.one_lt)
  have hrh_bd := hRH.weightSum_div_le hJ_int
    (Finset.filter_subset (fun k ↦ a * b < discreteIntRieszPotential α x k) J)
  have hwt_div : discreteWeightSum v E_ab / discreteWeightSum v J ≤ b ^ (-q) / 2 := by
    refine hrh_bd.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hL_pos.le) hcard_E hexp_pos.le)
      (zero_le_one.trans (one_le_discreteRHNorm hRH))).trans hc_loc)
  have hJ_wt_pos : 0 < discreteWeightSum v J := hv_wt.discreteWeightSum_pos hJ_int.nonempty
  have hwt_mul : discreteWeightSum v E_ab ≤ (b ^ (-q) / 2) * discreteWeightSum v J :=
    (div_le_iff₀ hJ_wt_pos).mp hwt_div
  have hset_eq :
      ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ (J : Set ℤ)) = (E_ab : Set ℤ) := by
    ext k; simp [E_ab, and_comm]
  rw [hset_eq,
    discreteWeightMeasure_coe_finset fun k _ ↦ hv_wt.nonneg k,
    discreteWeightMeasure_coe_finset fun k _ ↦ hv_wt.nonneg k,
    ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal hwt_mul).trans le_add_self

/-- **Discrete good-$\lambda$ inequality on symmetric intervals**: for $0 < \alpha < 1$,
$q \in \mathbb{R}$, $v \in \mathcal{A}_\infty(\mathbb{Z})$, $b \ge 6$, and any nonnegative
sequence $x$ supported in $S_{m, N}$, there exists $c > 0$ depending only on $\alpha, q, v, b$ such
that for every $a > 0$,
$$v(\{k \in S_{m, N} : I_\alpha x(k) > a b\})
  \le v(\{k \in S_{m, N} : M_\alpha x(k) > a c\})
      + \frac{b^{-q}}{2} v(\{k \in S_{m, N} : I_\alpha x(k) > a\}).$$ -/
theorem discreteIntRieszPotential_good_lambda_symmInterval {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {v : ℤ → ℝ} (hv : IsDiscreteAInfty v) {b : ℝ} (hb : 6 ≤ b) :
    ∃ c > 0, ∀ (m : ℤ) (N : ℕ) (x : ℤ → ℝ),
      (∀ k, 0 ≤ x k) →
      (∀ i, i ∉ discreteSymmInterval m N → x i = 0) →
      ∀ a > 0,
        discreteWeightMeasure v
            ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ discreteSymmInterval m N) ≤
          discreteWeightMeasure v
              ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α x k} ∩
                discreteSymmInterval m N) +
            ENNReal.ofReal (b ^ (-q) / 2) *
              discreteWeightMeasure v
                ({k : ℤ | a < discreteIntRieszPotential α x k} ∩ discreteSymmInterval m N) := by
  obtain ⟨r, hr1, hRH⟩ := hv.exists_isDiscreteRH
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hexp : 0 < 1 - 1 / r := sub_pos.mpr ((div_lt_one hr0).mpr hr1)
  have hb_pos : 0 < b := by linarith
  set C_tail : ℝ := 6 * (1 - α) * (6 : ℝ) ^ (2 - α) * (9 : ℝ) ^ (1 - α)
  set C_loc : ℝ := 4 * (3 : ℝ) ^ α * (7 : ℝ) ^ (1 - α)
  have hC_tail : 0 < C_tail := by dsimp [C_tail]; have : 0 < 1 - α := sub_pos.mpr hα1; positivity
  have hC_loc : 0 < C_loc := by dsimp [C_loc]; positivity
  set R_norm : ℝ := discreteRHNorm r v
  have hR_norm : 1 ≤ R_norm := one_le_discreteRHNorm hRH
  set c₁ : ℝ := 2 / C_tail
  set c₂ : ℝ := ((b ^ (-q) / 2) / R_norm) ^ (1 / (1 - 1 / r)) * (α * b) / C_loc
  set c : ℝ := min c₁ c₂
  have hc₁ : 0 < c₁ := div_pos zero_lt_two hC_tail
  have hc₂ : 0 < c₂ := by
    dsimp [c₂]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (div_pos (div_pos (Real.rpow_pos_of_pos hb_pos _)
      zero_lt_two) (zero_lt_one.trans_le hR_norm)) _) (mul_pos hα0 hb_pos)) hC_loc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  have hc_tail : C_tail * c ≤ 2 := by
    calc C_tail * c ≤ C_tail * c₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) hC_tail.le
      _ = 2 := mul_div_cancel₀ 2 hC_tail.ne'
  have hc_loc : R_norm * ((C_loc * c / (α * b)) ^ (1 - 1 / r)) ≤ b ^ (-q) / 2 := by
    have hcle : C_loc * c / (α * b) ≤ ((b ^ (-q) / 2) / R_norm) ^ (1 / (1 - 1 / r)) := by
      rw [div_le_iff₀ (mul_pos hα0 hb_pos)]
      calc C_loc * c ≤ C_loc * c₂ := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_loc.le
        _ = ((b ^ (-q) / 2) / R_norm) ^ (1 / (1 - 1 / r)) * (α * b) := by
            dsimp [c₂]; field_simp [hC_loc.ne']
    have hpow := Real.rpow_le_rpow (div_nonneg (mul_nonneg hC_loc.le hc0.le)
      (mul_pos hα0 hb_pos).le) hcle hexp.le
    rw [← Real.rpow_mul (div_nonneg (div_nonneg (Real.rpow_nonneg hb_pos.le _) zero_le_two)
      (zero_le_one.trans hR_norm)), one_div_mul_cancel hexp.ne', Real.rpow_one] at hpow
    calc R_norm * ((C_loc * c / (α * b)) ^ (1 - 1 / r))
        ≤ R_norm * ((b ^ (-q) / 2) / R_norm) :=
          mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hR_norm)
      _ = b ^ (-q) / 2 := mul_div_cancel₀ _ (zero_lt_one.trans_le hR_norm).ne'
  refine ⟨c, hc0, fun m N x hx_nonneg hx_supp a ha ↦ ?_⟩
  let S : Finset ℤ := discreteSymmInterval m N
  let A : Finset ℤ := S.filter (fun k ↦ a < discreteIntRieszPotential α x k)
  obtain ⟨𝒞, h𝒞_disj, h𝒞_union, h𝒞_comp⟩ := exists_finset_interval_components A
  have hA_set : (A : Set ℤ) = {k : ℤ | a < discreteIntRieszPotential α x k} ∩ (S : Set ℤ) := by
    ext k; simp [A, and_comm]
  have hEab_sub :
      ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ (S : Set ℤ)) ⊆ (A : Set ℤ) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨hk.2, (lt_mul_of_one_lt_right ha (by linarith)).trans hk.1⟩
  have hA_biUnion : (A : Set ℤ) = ⋃ J ∈ 𝒞, (J : Set ℤ) := by
    ext k; simp [← h𝒞_union]
  have hA_meas : discreteWeightMeasure v (A : Set ℤ) =
      ∑ J ∈ 𝒞, discreteWeightMeasure v (J : Set ℤ) := by
    rw [hA_biUnion]
    exact measure_biUnion_finset
      (fun J₁ hJ₁ J₂ hJ₂ hne ↦ Finset.disjoint_coe.mpr (h𝒞_disj hJ₁ hJ₂ hne))
      fun _ _ ↦ MeasurableSet.of_discrete
  have hEab_eq : ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ (S : Set ℤ)) =
      ⋃ J ∈ 𝒞, ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ (J : Set ℤ)) := by
    rw [← Set.inter_iUnion₂, ← hA_biUnion]
    exact Set.Subset.antisymm (fun k hk ↦ ⟨hk.1, hEab_sub hk⟩)
      fun k hk ↦ ⟨hk.1, (hA_set ▸ hk.2).2⟩
  have hEab_meas :
      discreteWeightMeasure v ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ (S : Set ℤ)) =
        ∑ J ∈ 𝒞, discreteWeightMeasure v
          ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ (J : Set ℤ)) := by
    rw [hEab_eq]
    refine measure_biUnion_finset (fun J₁ hJ₁ J₂ hJ₂ hne ↦ ?_) fun _ _ ↦ MeasurableSet.of_discrete
    exact (Finset.disjoint_coe.mpr (h𝒞_disj hJ₁ hJ₂ hne)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hM_eq :
      discreteWeightMeasure v
          ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α x k} ∩
            (A : Set ℤ)) =
        ∑ J ∈ 𝒞, discreteWeightMeasure v
          ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α x k} ∩
            (J : Set ℤ)) := by
    rw [hA_biUnion, Set.inter_iUnion₂]
    refine measure_biUnion_finset (fun J₁ hJ₁ J₂ hJ₂ hne ↦ ?_) fun _ _ ↦ MeasurableSet.of_discrete
    exact (Finset.disjoint_coe.mpr (h𝒞_disj hJ₁ hJ₂ hne)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hcomp_sum : ∀ J ∈ 𝒞,
      discreteWeightMeasure v ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ (J : Set ℤ)) ≤
        discreteWeightMeasure v
            ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α x k} ∩
              (J : Set ℤ)) +
          ENNReal.ofReal (b ^ (-q) / 2) * discreteWeightMeasure v (J : Set ℤ) := by
    intro J hJ
    obtain ⟨u, v₀, huv, rfl, hu_out, hv_out⟩ := h𝒞_comp J hJ
    have hJ_sub_A : Finset.Icc u v₀ ⊆ A := by
      rw [← h𝒞_union]
      exact Finset.subset_biUnion_of_mem id hJ
    have hJ_sub_S : Finset.Icc u v₀ ⊆ S := hJ_sub_A.trans (Finset.filter_subset _ S)
    have hJ_int : IsDiscreteInterval (Finset.Icc u v₀) := isDiscreteInterval_Icc huv
    have hJ_adj : Finset.Icc u v₀ = S ∨
        ∃ k₀ : ℤ, discreteIntRieszPotential α x k₀ ≤ a ∧
          ∀ k ∈ Finset.Icc u v₀, (k - k₀).natAbs ≤ (Finset.Icc u v₀).card := by
      have hu_ge : m - (N : ℤ) ≤ u := by
        have := mem_discreteSymmInterval.mp (hJ_sub_S (Finset.left_mem_Icc.mpr huv))
        omega
      have hv_le : v₀ ≤ m + (N : ℤ) := by
        have := mem_discreteSymmInterval.mp (hJ_sub_S (Finset.right_mem_Icc.mpr huv))
        omega
      by_cases hu_eq : u = m - (N : ℤ)
      · by_cases hv_eq : v₀ = m + (N : ℤ)
        · left; subst hu_eq; subst hv_eq; rfl
        · right
          refine ⟨v₀ + 1, ?_, fun k hk ↦ ?_⟩
          · have hv_mem_S : v₀ + 1 ∈ S := by rw [mem_discreteSymmInterval]; omega
            by_contra hgt; push Not at hgt
            exact hv_out (Finset.mem_filter.mpr ⟨hv_mem_S, hgt⟩)
          · rw [Finset.mem_Icc] at hk; rw [Int.card_Icc]; omega
      · right
        refine ⟨u - 1, ?_, fun k hk ↦ ?_⟩
        · have hu_mem_S : u - 1 ∈ S := by rw [mem_discreteSymmInterval]; omega
          by_contra hgt; push Not at hgt
          exact hu_out (Finset.mem_filter.mpr ⟨hu_mem_S, hgt⟩)
        · rw [Finset.mem_Icc] at hk; rw [Int.card_Icc]; omega
    exact component_good_lambda_bound hα0 hα1 hRH hx_nonneg hx_supp hb hc0 hc_tail hc_loc
      ha hJ_int hJ_sub_S hJ_adj
  calc discreteWeightMeasure v
        ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ (S : Set ℤ))
      = ∑ J ∈ 𝒞, discreteWeightMeasure v
          ({k : ℤ | a * b < discreteIntRieszPotential α x k} ∩ (J : Set ℤ)) := hEab_meas
    _ ≤ ∑ J ∈ 𝒞, (discreteWeightMeasure v
          ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α x k} ∩
            (J : Set ℤ)) +
          ENNReal.ofReal (b ^ (-q) / 2) * discreteWeightMeasure v (J : Set ℤ)) :=
        Finset.sum_le_sum hcomp_sum
    _ = discreteWeightMeasure v
          ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α x k} ∩
            (A : Set ℤ)) +
        ENNReal.ofReal (b ^ (-q) / 2) * discreteWeightMeasure v (A : Set ℤ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hM_eq, hA_meas]
    _ ≤ discreteWeightMeasure v
          ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α x k} ∩
            (S : Set ℤ)) +
        ENNReal.ofReal (b ^ (-q) / 2) *
          discreteWeightMeasure v
            ({k : ℤ | a < discreteIntRieszPotential α x k} ∩ (S : Set ℤ)) := by
        exact add_le_add
          (measure_mono (Set.inter_subset_inter_right _
            (Finset.coe_subset.mpr (Finset.filter_subset _ S))))
          (by rw [hA_set])

/-- **Local $\ell^q_v(S_{m, N})$ domination of $I_\alpha$ by $M_\alpha$ under
$\mathcal{A}_\infty(\mathbb{Z})$**: for $0 < \alpha < 1$, $q > 0$,
$v \in \mathcal{A}_\infty(\mathbb{Z})$, there exists $C > 0$ depending only on $\alpha, q, v$ such
that for every $m \in \mathbb{Z}$, $N \in \mathbb{N}$, and sequence $x$ supported in $S_{m, N}$,
$$\sum_{k \in S_{m, N}} |I_\alpha x(k)|^q v(k)
  \le C \sum_{k \in S_{m, N}} (M_\alpha x(k))^q v(k).$$ -/
theorem sum_rpow_discreteIntRieszPotential_le_maximal {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq : 0 < q) {v : ℤ → ℝ} (hv : IsDiscreteAInfty v) :
    ∃ C > 0, ∀ (m : ℤ) (N : ℕ) (x : ℤ → ℝ),
      (∀ i, i ∉ discreteSymmInterval m N → x i = 0) →
      ∑ k ∈ discreteSymmInterval m N, |discreteIntRieszPotential α x k| ^ q * v k ≤
        C * ∑ k ∈ discreteSymmInterval m N, (discreteIntFractionalMaximal α x k) ^ q * v k := by
  have ⟨p, _, hp⟩ := hv
  have hv_wt := hp.isDiscreteWeight
  obtain ⟨c, hc0, hgl⟩ :=
    discreteIntRieszPotential_good_lambda_symmInterval hα0 hα1 (q := q) (v := v) hv (b := 6) le_rfl
  refine ⟨2 * (6 : ℝ) ^ q * c ^ (-q), by positivity, fun m N x hx_supp ↦ ?_⟩
  let S : Finset ℤ := discreteSymmInterval m N
  let y : ℤ → ℝ := fun k ↦ |x k|
  have hy_nonneg : ∀ k, 0 ≤ y k := fun _ ↦ abs_nonneg _
  have hy_supp : ∀ i, i ∉ S → y i = 0 := fun i hi ↦ by simp [y, hx_supp i hi]
  have hy_summ : Summable (fun k ↦ |y k|) :=
    summable_of_ne_finset_zero (s := S) fun i hi ↦ by simp [y, hy_supp i hi]
  let f : ℤ → ℝ≥0∞ := fun k ↦ if k ∈ S then ENNReal.ofReal (discreteIntRieszPotential α y k) else 0
  let fb : ℤ → ℝ≥0∞ :=
    fun k ↦ if k ∈ S then ENNReal.ofReal (discreteIntRieszPotential α y k / 6) else 0
  let gc : ℤ → ℝ≥0∞ :=
    fun k ↦ if k ∈ S then ENNReal.ofReal c⁻¹ * discreteIntFractionalMaximalENorm α y k else 0
  have hint_gl :
      ∑' k : ℤ, fb k ^ q * ENNReal.ofReal (v k) ≤
        ∑' k : ℤ, gc k ^ q * ENNReal.ofReal (v k) +
          ENNReal.ofReal ((6 : ℝ) ^ (-q) / 2) * ∑' k : ℤ, f k ^ q * ENNReal.ofReal (v k) := by
    have hmeas1 : Measurable (fun a : ℝ ↦
        ENNReal.ofReal (q * a ^ (q - 1)) *
          discreteWeightMeasure v {k : ℤ | ENNReal.ofReal a < gc k}) := by
      refine Measurable.mul
        (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_id.pow_const (q - 1)))) ?_
      exact Antitone.measurable fun a₁ a₂ hle ↦
        measure_mono fun k hk ↦ (ENNReal.ofReal_le_ofReal hle).trans_lt hk
    rw [tsum_rpow_mul_weight_eq_lintegral hq v fb,
      tsum_rpow_mul_weight_eq_lintegral hq v gc,
      tsum_rpow_mul_weight_eq_lintegral hq v f,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left hmeas1]
    refine setLIntegral_mono' measurableSet_Ioi fun a ha ↦ ?_
    have ha_pos : 0 < a := ha
    have hset1 : {k : ℤ | ENNReal.ofReal a < fb k} =
        {k : ℤ | a * 6 < discreteIntRieszPotential α y k} ∩ (S : Set ℤ) := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe, fb]
      by_cases hk : k ∈ S
      · simp only [hk, ↓reduceIte, and_true,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha_pos.le, lt_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
      · simp [hk]
    have hset2 : {k : ℤ | ENNReal.ofReal a < gc k} =
        {k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α y k} ∩
          (S : Set ℤ) := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe, gc]
      by_cases hk : k ∈ S
      · simp only [hk, ↓reduceIte, and_true]
        rw [ENNReal.ofReal_mul ha_pos.le, ENNReal.ofReal_inv_of_pos hc0]
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
        · have h1 := ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hc0).ne'
            ENNReal.ofReal_ne_top hlt
          rwa [mul_right_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc0).ne'
            ENNReal.ofReal_ne_top, one_mul] at h1
        · have h1 := ENNReal.mul_lt_mul_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
            (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc0).ne') hlt
          rwa [mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc0).ne'
            ENNReal.ofReal_ne_top, mul_one, mul_comm _ (ENNReal.ofReal c)⁻¹] at h1
      · simp [hk]
    have hset3 : {k : ℤ | ENNReal.ofReal a < f k} =
        {k : ℤ | a < discreteIntRieszPotential α y k} ∩ (S : Set ℤ) := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe, f]
      by_cases hk : k ∈ S
      · simp only [hk, ↓reduceIte, and_true,
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha_pos.le]
      · simp [hk]
    rw [hset1, hset2, hset3]
    have hpt := hgl m N y hy_nonneg hy_supp a ha_pos
    calc ENNReal.ofReal (q * a ^ (q - 1)) *
          discreteWeightMeasure v ({k : ℤ | a * 6 < discreteIntRieszPotential α y k} ∩ (S : Set ℤ))
        ≤ ENNReal.ofReal (q * a ^ (q - 1)) *
            (discreteWeightMeasure v
                ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α y k} ∩
                  (S : Set ℤ)) +
              ENNReal.ofReal ((6 : ℝ) ^ (-q) / 2) *
                discreteWeightMeasure v
                  ({k : ℤ | a < discreteIntRieszPotential α y k} ∩ (S : Set ℤ))) :=
          mul_le_mul_right hpt _
      _ = ENNReal.ofReal (q * a ^ (q - 1)) *
            discreteWeightMeasure v
              ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α y k} ∩
                (S : Set ℤ)) +
          ENNReal.ofReal ((6 : ℝ) ^ (-q) / 2) *
            (ENNReal.ofReal (q * a ^ (q - 1)) *
              discreteWeightMeasure v
                ({k : ℤ | a < discreteIntRieszPotential α y k} ∩ (S : Set ℤ))) := by
          rw [mul_add]; ring
  set SI : ℝ := ∑ k ∈ S, discreteIntRieszPotential α y k ^ q * v k
  set SM : ℝ := ∑ k ∈ S, (discreteIntFractionalMaximal α x k) ^ q * v k
  have hSI_nonneg : 0 ≤ SI := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg (discreteIntRieszPotential_nonneg hy_nonneg k) q) (hv_wt.nonneg k)
  have hSM_nonneg : 0 ≤ SM := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg α x k) q) (hv_wt.nonneg k)
  have hf_eq : ∑' k : ℤ, f k ^ q * ENNReal.ofReal (v k) = ENNReal.ofReal SI := by
    rw [tsum_eq_sum (s := S) (fun k hk ↦ by simp [f, hk, ENNReal.zero_rpow_of_pos hq]),
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (discreteIntRieszPotential_nonneg hy_nonneg k) q)
          (hv_wt.nonneg k)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hnonneg : 0 ≤ discreteIntRieszPotential α y k :=
      discreteIntRieszPotential_nonneg hy_nonneg k
    dsimp [f]
    rw [ite_eq_left hk, ENNReal.ofReal_rpow_of_nonneg hnonneg hq.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hnonneg q)]
  have hfb_eq : ∑' k : ℤ, fb k ^ q * ENNReal.ofReal (v k) =
      ENNReal.ofReal ((6 : ℝ) ^ (-q) * SI) := by
    rw [tsum_eq_sum (s := S) (fun k hk ↦ by simp [fb, hk, ENNReal.zero_rpow_of_pos hq]),
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg (discreteIntRieszPotential_nonneg hy_nonneg k) q)
            (hv_wt.nonneg k))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hnonneg : 0 ≤ discreteIntRieszPotential α y k :=
      discreteIntRieszPotential_nonneg hy_nonneg k
    have hdiv_nonneg : 0 ≤ discreteIntRieszPotential α y k / 6 := div_nonneg hnonneg (by norm_num)
    dsimp [fb]
    rw [ite_eq_left hk, ENNReal.ofReal_rpow_of_nonneg hdiv_nonneg hq.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hdiv_nonneg q)]
    congr 1
    rw [Real.div_rpow hnonneg (by norm_num), div_eq_inv_mul,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
    ring
  have hgc_eq : ∑' k : ℤ, gc k ^ q * ENNReal.ofReal (v k) =
      ENNReal.ofReal (c ^ (-q) * SM) := by
    rw [tsum_eq_sum (s := S) (fun k hk ↦ by simp [gc, hk, ENNReal.zero_rpow_of_pos hq]),
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg (discreteIntFractionalMaximal_nonneg α x k) q)
            (hv_wt.nonneg k))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hfin_k := discreteIntFractionalMaximalENorm_lt_top_of_summable hα1.le hy_summ k
    have hM_eq : discreteIntFractionalMaximalENorm α y k =
        ENNReal.ofReal (discreteIntFractionalMaximal α x k) := by
      have hy_enorm :
          discreteIntFractionalMaximalENorm α y k = discreteIntFractionalMaximalENorm α x k := by
        simp [discreteIntFractionalMaximalENorm_def, y]
      rw [hy_enorm, discreteIntFractionalMaximal_def, ENNReal.ofReal_toReal (hy_enorm ▸ hfin_k).ne]
    have hnonneg : 0 ≤ c⁻¹ * discreteIntFractionalMaximal α x k :=
      mul_nonneg (inv_nonneg.mpr hc0.le) (discreteIntFractionalMaximal_nonneg α x k)
    dsimp [gc]
    rw [ite_eq_left hk, hM_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc0.le),
      ENNReal.ofReal_rpow_of_nonneg hnonneg hq.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hnonneg q)]
    congr 1
    rw [Real.mul_rpow (inv_nonneg.mpr hc0.le) (discreteIntFractionalMaximal_nonneg α x k),
      ← Real.rpow_neg_one, ← Real.rpow_mul hc0.le, neg_one_mul]
    ring
  rw [hf_eq, hfb_eq, hgc_eq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hint_gl
  have hSI_le : SI ≤ 2 * (6 : ℝ) ^ q * c ^ (-q) * SM := by
    have hhalf : ((6 : ℝ) ^ (-q) / 2) * SI ≤ c ^ (-q) * SM := by linarith
    have hpos6 : 0 < (6 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : (0 : ℝ) ≤ 2 * (6 : ℝ) ^ q)
    calc SI = (2 * (6 : ℝ) ^ q) * (((6 : ℝ) ^ (-q) / 2) * SI) := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
          field_simp [hpos6.ne']
      _ ≤ (2 * (6 : ℝ) ^ q) * (c ^ (-q) * SM) := hmul
      _ = 2 * (6 : ℝ) ^ q * c ^ (-q) * SM := by ring
  calc ∑ k ∈ S, |discreteIntRieszPotential α x k| ^ q * v k
      ≤ ∑ k ∈ S, discreteIntRieszPotential α y k ^ q * v k := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (hv_wt.nonneg k)
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq.le
        refine discreteIntRieszPotential_abs_le k ?_
        refine summable_of_ne_finset_zero (s := S) fun i hi ↦ ?_
        simp [hx_supp i hi]
    _ = SI := rfl
    _ ≤ 2 * (6 : ℝ) ^ q * c ^ (-q) * SM := hSI_le

private lemma trunc_good_lambda_weak_bound {α q : ℝ} (hα1 : α < 1) (hq : 0 < q)
    {v : ℤ → ℝ} (hv_wt : IsDiscreteWeight v) {c : ℝ} (hc0 : 0 < c)
    (hgl : ∀ (m : ℤ) (N : ℕ) (x : ℤ → ℝ),
      (∀ k, 0 ≤ x k) →
      (∀ i, i ∉ discreteSymmInterval m N → x i = 0) →
      ∀ a > 0,
        discreteWeightMeasure v
            ({k : ℤ | a * 6 < discreteIntRieszPotential α x k} ∩ discreteSymmInterval m N) ≤
          discreteWeightMeasure v
              ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α x k} ∩
                discreteSymmInterval m N) +
            ENNReal.ofReal ((6 : ℝ) ^ (-q) / 2) *
              discreteWeightMeasure v
                ({k : ℤ | a < discreteIntRieszPotential α x k} ∩ discreteSymmInterval m N))
    {x : ℤ → ℝ} (hx : Summable (fun k ↦ |x k|)) {u : ℝ} (hu : 0 < u) (N : ℕ) :
    ENNReal.ofReal u *
        discreteWeightMeasure v
          ({k : ℤ | u < discreteIntRieszPotential α
            (fun i ↦ if i ∈ discreteSymmInterval 0 N then |x i| else 0) k} ∩
            discreteSymmInterval 0 N) ^ (1 / q) ≤
      ENNReal.ofReal ((2 * (6 : ℝ) ^ q * c ^ (-q)) ^ (1 / q)) *
        discreteWeakLpENorm q v (discreteIntFractionalMaximal α x) := by
  let S : Finset ℤ := discreteSymmInterval 0 N
  let yN : ℤ → ℝ := fun i ↦ if i ∈ discreteSymmInterval 0 N then |x i| else 0
  have hy_nonneg : ∀ i, 0 ≤ yN i := fun i ↦ by
    dsimp [yN]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]
  have hy_supp : ∀ i, i ∉ discreteSymmInterval 0 N → yN i = 0 := fun i hi ↦ by
    dsimp [yN]; simp [hi]
  let W : ℝ≥0∞ := discreteWeakLpENorm q v (discreteIntFractionalMaximal α x)
  have hM_bound : ∀ t > 0,
      ENNReal.ofReal (t ^ q) *
          discreteWeightMeasure v
            ({k : ℤ | ENNReal.ofReal t < discreteIntFractionalMaximalENorm α yN k} ∩ (S : Set ℤ)) ≤
        W ^ q := by
    intro t ht
    have hsub :
        {k : ℤ | ENNReal.ofReal t < discreteIntFractionalMaximalENorm α yN k} ∩ (S : Set ℤ) ⊆
        {k : ℤ | t < |discreteIntFractionalMaximal α x k|} := by
      intro k hk
      rw [Set.mem_ofPred_eq, abs_of_nonneg (discreteIntFractionalMaximal_nonneg α x k)]
      have hfin := discreteIntFractionalMaximalENorm_lt_top_of_summable hα1.le hx k
      have hle :
          discreteIntFractionalMaximalENorm α yN k ≤ discreteIntFractionalMaximalENorm α x k :=
        discreteIntFractionalMaximalENorm_mono_abs (fun i ↦ by
          dsimp [yN]
          split_ifs
          · rw [abs_abs]
          · rw [abs_zero]; exact abs_nonneg _) k
      have hlt : ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k := hk.1.trans_le hle
      rw [discreteIntFractionalMaximal_def]
      exact (ENNReal.ofReal_lt_iff_lt_toReal ht.le hfin.ne).mp hlt
    have h1 : ENNReal.ofReal t *
        discreteWeightMeasure v
          {k : ℤ | t < |discreteIntFractionalMaximal α x k|} ^ (1 / q) ≤ W := by
      dsimp [W]; rw [discreteWeakLpENorm_def]
      exact le_iSup₂_of_le t ht le_rfl
    have h2 : ENNReal.ofReal (t ^ q) *
        discreteWeightMeasure v {k : ℤ | t < |discreteIntFractionalMaximal α x k|} ≤ W ^ q := by
      calc ENNReal.ofReal (t ^ q) *
            discreteWeightMeasure v {k : ℤ | t < |discreteIntFractionalMaximal α x k|}
          = (ENNReal.ofReal t) ^ q *
              ((discreteWeightMeasure v {k : ℤ | t < |discreteIntFractionalMaximal α x k|} ^
                (1 / q)) ^ q) := by
            rw [ENNReal.ofReal_rpow_of_nonneg ht.le hq.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq.ne', ENNReal.rpow_one]
        _ = (ENNReal.ofReal t *
              discreteWeightMeasure v {k : ℤ | t < |discreteIntFractionalMaximal α x k|} ^
                (1 / q)) ^ q :=
            (ENNReal.mul_rpow_of_nonneg _ _ hq.le).symm
        _ ≤ W ^ q := ENNReal.rpow_le_rpow h1 hq.le
    exact (mul_le_mul_right (measure_mono hsub) _).trans h2
  have hA_bound : ∀ A : ℝ, u < A →
      ENNReal.ofReal (u ^ q) *
          discreteWeightMeasure v
            ({k : ℤ | u < discreteIntRieszPotential α yN k} ∩ (S : Set ℤ)) ≤
        ENNReal.ofReal (2 * (6 : ℝ) ^ q * c ^ (-q)) * W ^ q := by
    intro A hA
    let M_A : ℝ≥0∞ := ⨆ (t : ℝ) (_ : 0 < t ∧ t < A * 6),
      ENNReal.ofReal (t ^ q) *
        discreteWeightMeasure v
          ({k : ℤ | t < discreteIntRieszPotential α yN k} ∩ (S : Set ℤ))
    have hM_fin : M_A < ⊤ := by
      refine lt_of_le_of_lt (iSup_le fun t ↦ iSup_le fun ht ↦ ?_)
        (ENNReal.mul_lt_top (a := ENNReal.ofReal ((A * 6) ^ q))
          (b := discreteWeightMeasure v (S : Set ℤ)) ENNReal.ofReal_lt_top ?_)
      · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht.1.le ht.2.le hq.le))
          (measure_mono Set.inter_subset_right)
      · rw [discreteWeightMeasure_coe_finset fun k _ ↦ hv_wt.nonneg k]
        exact ENNReal.ofReal_lt_top
    have hsup_le : ENNReal.ofReal ((6 : ℝ) ^ (-q)) * M_A ≤
        ENNReal.ofReal (c ^ (-q)) * W ^ q + ENNReal.ofReal ((6 : ℝ) ^ (-q) / 2) * M_A := by
      rw [ENNReal.mul_iSup]
      refine iSup_le fun t ↦ ?_
      rw [ENNReal.mul_iSup]
      refine iSup_le fun ht ↦ ?_
      let a : ℝ := t / 6
      have ha : 0 < a := div_pos ht.1 (by norm_num)
      have haA : a < A := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr ht.2
      have ha6 : a * 6 = t := div_mul_cancel₀ t (by norm_num)
      have hgl_a := hgl 0 N yN hy_nonneg hy_supp a ha
      have hpow6 : ENNReal.ofReal ((6 : ℝ) ^ (-q)) * ENNReal.ofReal (t ^ q) =
          ENNReal.ofReal (a ^ q) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
        congr 1
        dsimp [a]
        rw [Real.div_rpow ht.1.le (by norm_num), div_eq_inv_mul,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
      have hterm1 : ENNReal.ofReal (a ^ q) *
          discreteWeightMeasure v
            ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α yN k} ∩
              (S : Set ℤ)) ≤ ENNReal.ofReal (c ^ (-q)) * W ^ q := by
        have hac : 0 < a * c := mul_pos ha hc0
        have hpowc : ENNReal.ofReal (a ^ q) =
            ENNReal.ofReal (c ^ (-q)) * ENNReal.ofReal ((a * c) ^ q) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc0.le _)]
          congr 1
          calc a ^ q = (c ^ (-q) * c ^ q) * a ^ q := by
                rw [← Real.rpow_add hc0, neg_add_cancel, Real.rpow_zero, one_mul]
            _ = c ^ (-q) * (a * c) ^ q := by
                rw [Real.mul_rpow ha.le hc0.le]; ring
        rw [hpowc, mul_assoc]
        exact mul_le_mul_right (hM_bound (a * c) hac) _
      have hterm2 : ENNReal.ofReal (a ^ q) *
          discreteWeightMeasure v
            ({k : ℤ | a < discreteIntRieszPotential α yN k} ∩ (S : Set ℤ)) ≤ M_A := by
        dsimp [M_A]
        exact le_iSup₂_of_le a ⟨ha, haA.trans (lt_mul_of_one_lt_right (ha.trans haA)
          (by norm_num))⟩ le_rfl
      calc ENNReal.ofReal ((6 : ℝ) ^ (-q)) *
            (ENNReal.ofReal (t ^ q) *
              discreteWeightMeasure v
                ({k : ℤ | t < discreteIntRieszPotential α yN k} ∩ (S : Set ℤ)))
          = ENNReal.ofReal (a ^ q) *
              discreteWeightMeasure v
                ({k : ℤ | a * 6 < discreteIntRieszPotential α yN k} ∩ (S : Set ℤ)) := by
            rw [← mul_assoc, hpow6, ha6]
        _ ≤ ENNReal.ofReal (a ^ q) *
              (discreteWeightMeasure v
                  ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α yN k} ∩
                    (S : Set ℤ)) +
                ENNReal.ofReal ((6 : ℝ) ^ (-q) / 2) *
                  discreteWeightMeasure v
                    ({k : ℤ | a < discreteIntRieszPotential α yN k} ∩ (S : Set ℤ))) :=
            mul_le_mul_right hgl_a _
        _ = ENNReal.ofReal (a ^ q) *
              discreteWeightMeasure v
                ({k : ℤ | ENNReal.ofReal (a * c) < discreteIntFractionalMaximalENorm α yN k} ∩
                  (S : Set ℤ)) +
            ENNReal.ofReal ((6 : ℝ) ^ (-q) / 2) *
              (ENNReal.ofReal (a ^ q) *
                discreteWeightMeasure v
                  ({k : ℤ | a < discreteIntRieszPotential α yN k} ∩ (S : Set ℤ))) := by
            rw [mul_add]; ring
        _ ≤ ENNReal.ofReal (c ^ (-q)) * W ^ q + ENNReal.ofReal ((6 : ℝ) ^ (-q) / 2) * M_A :=
            add_le_add hterm1 (mul_le_mul_right hterm2 _)
    have hsplit6 : ENNReal.ofReal ((6 : ℝ) ^ (-q)) * M_A =
        ENNReal.ofReal ((6 : ℝ) ^ (-q) / 2) * M_A + ENNReal.ofReal ((6 : ℝ) ^ (-q) / 2) * M_A := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [hsplit6] at hsup_le
    have hhalf_le : ENNReal.ofReal ((6 : ℝ) ^ (-q) / 2) * M_A ≤ ENNReal.ofReal (c ^ (-q)) * W ^ q :=
      (ENNReal.add_le_add_iff_right
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_fin.ne)).mp hsup_le
    have hM_le : M_A ≤ ENNReal.ofReal (2 * (6 : ℝ) ^ q * c ^ (-q)) * W ^ q := by
      have hpos6 : 0 < (6 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
      have hmul := mul_le_mul_right hhalf_le (ENNReal.ofReal (2 * (6 : ℝ) ^ q))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        show (2 * (6 : ℝ) ^ q) * ((6 : ℝ) ^ (-q) / 2) = 1 by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]; field_simp [hpos6.ne'],
        ENNReal.ofReal_one, one_mul, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity)] at hmul
      exact hmul
    have hu_le_M : ENNReal.ofReal (u ^ q) *
        discreteWeightMeasure v
          ({k : ℤ | u < discreteIntRieszPotential α yN k} ∩ (S : Set ℤ)) ≤ M_A := by
      dsimp [M_A]
      exact le_iSup₂_of_le u ⟨hu, hA.trans (lt_mul_of_one_lt_right (hu.trans hA)
        (by norm_num))⟩ le_rfl
    exact hu_le_M.trans hM_le
  have hpow := hA_bound (u + 1) (by linarith)
  calc ENNReal.ofReal u *
        discreteWeightMeasure v
          ({k : ℤ | u < discreteIntRieszPotential α yN k} ∩ discreteSymmInterval 0 N) ^ (1 / q)
      = (ENNReal.ofReal (u ^ q)) ^ (1 / q) *
          (discreteWeightMeasure v
            ({k : ℤ | u < discreteIntRieszPotential α yN k} ∩ (S : Set ℤ))) ^ (1 / q) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hu.le q) (one_div_nonneg.mpr hq.le),
          ← Real.rpow_mul hu.le, mul_one_div_cancel hq.ne', Real.rpow_one]
    _ = (ENNReal.ofReal (u ^ q) *
          discreteWeightMeasure v
            ({k : ℤ | u < discreteIntRieszPotential α yN k} ∩ (S : Set ℤ))) ^ (1 / q) :=
        (ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le)).symm
    _ ≤ (ENNReal.ofReal (2 * (6 : ℝ) ^ q * c ^ (-q)) * W ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hq.le)
    _ = ENNReal.ofReal ((2 * (6 : ℝ) ^ q * c ^ (-q)) ^ (1 / q)) *
          discreteWeakLpENorm q v (discreteIntFractionalMaximal α x) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le),
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- **Global weak-type domination of $I_\alpha$ by $M_\alpha$ under
$\mathcal{A}_\infty(\mathbb{Z})$**: for $0 < \alpha < 1$, $q > 0$,
$v \in \mathcal{A}_\infty(\mathbb{Z})$, and any $x \in \ell^1(\mathbb{Z})$,
$$\|I_\alpha x\|_{\ell^{q, \mathrm{weak}}_v(\mathbb{Z})}
  \le C \|M_\alpha x\|_{\ell^{q, \mathrm{weak}}_v(\mathbb{Z})}.$$ -/
theorem discreteIntRieszPotential_weak_le_maximal {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq : 0 < q) {v : ℤ → ℝ} (hv : IsDiscreteAInfty v) :
    ∃ C > 0, ∀ x : ℤ → ℝ, Summable (fun k ↦ |x k|) →
      discreteWeakLpENorm q v (discreteIntRieszPotential α x) ≤
        ENNReal.ofReal C * discreteWeakLpENorm q v (discreteIntFractionalMaximal α x) := by
  have ⟨p, _, hp⟩ := hv
  have hv_wt := hp.isDiscreteWeight
  obtain ⟨c, hc0, hgl⟩ :=
    discreteIntRieszPotential_good_lambda_symmInterval hα0 hα1 (q := q) (v := v) hv (b := 6) le_rfl
  refine ⟨(2 * (6 : ℝ) ^ q * c ^ (-q)) ^ (1 / q), by positivity, fun x hx ↦ ?_⟩
  rw [discreteWeakLpENorm_le_iff]
  intro u hu
  let y : ℕ → ℤ → ℝ := fun N i ↦ if i ∈ discreteSymmInterval 0 N then |x i| else 0
  have hy_supp : ∀ N i, i ∉ discreteSymmInterval 0 N → y N i = 0 := fun N i hi ↦ by
    dsimp [y]; simp [hi]
  have htrunc_weak : ∀ N : ℕ,
      ENNReal.ofReal u *
          discreteWeightMeasure v
            ({k : ℤ | u < discreteIntRieszPotential α (y N) k} ∩
              discreteSymmInterval 0 N) ^ (1 / q) ≤
        ENNReal.ofReal ((2 * (6 : ℝ) ^ q * c ^ (-q)) ^ (1 / q)) *
          discreteWeakLpENorm q v (discreteIntFractionalMaximal α x) :=
    fun N ↦ trunc_good_lambda_weak_bound hα1 hq hv_wt hc0 hgl hx hu N
  let E_N : ℕ → Set ℤ := fun N ↦
    {k : ℤ | u < discreteIntRieszPotential α (y N) k} ∩ discreteSymmInterval 0 N
  have hE_mono : Monotone E_N := by
    intro N₁ N₂ hN k hk
    rw [Set.mem_inter_iff, Set.mem_ofPred_eq] at hk ⊢
    refine ⟨hk.1.trans_le ?_, discreteSymmInterval_mono 0 hN hk.2⟩
    rw [discreteIntRieszPotential_def, discreteIntRieszPotential_def]
    refine (summable_of_ne_finset_zero (s := discreteSymmInterval 0 N₁) fun i hi ↦ by
      split_ifs <;> simp [hy_supp N₁ i hi]).tsum_le_tsum (fun i ↦ ?_)
      (summable_of_ne_finset_zero (s := discreteSymmInterval 0 N₂) fun i hi ↦ by
        split_ifs <;> simp [hy_supp N₂ i hi])
    dsimp [y]
    split_ifs with h1 h2 h3 h3
    · exact le_rfl
    · exact le_rfl
    · exfalso; exact h3 (discreteSymmInterval_mono 0 hN h2)
    · exact div_le_div_of_nonneg_right (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  have hE_cov : {k : ℤ | u < |discreteIntRieszPotential α x k|} ⊆ ⋃ N : ℕ, E_N N := by
    intro k hk
    rw [Set.mem_ofPred_eq] at hk
    have hsum_abs : Summable (fun i : ℤ ↦
        if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) := by
      refine Summable.of_nonneg_of_le (fun i ↦ by
        split_ifs <;>
          [exact le_rfl; exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)])
        (fun i ↦ ?_) hx
      split_ifs with hik
      · exact abs_nonneg _
      · have h1 : (1 : ℝ) ≤ ((k - i).natAbs : ℝ) :=
          Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hik)))
        exact div_le_self (abs_nonneg _) (Real.one_le_rpow h1 (sub_nonneg.mpr hα1.le))
    have hle_tsum : |discreteIntRieszPotential α x k| ≤
        ∑' i : ℤ, if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) := by
      have h := discreteIntRieszPotential_abs_le (α := α) k (by
        refine Summable.of_nonneg_of_le (fun i ↦ div_nonneg (abs_nonneg _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (fun i ↦ ?_) hx
        by_cases hik : i = k
        · subst hik
          rw [sub_self, Int.natAbs_zero, Nat.cast_zero,
            Real.zero_rpow (sub_ne_zero.mpr hα1.ne'), div_zero]
          exact abs_nonneg _
        · have h1 : (1 : ℝ) ≤ ((k - i).natAbs : ℝ) :=
            Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hik)))
          exact div_le_self (abs_nonneg _) (Real.one_le_rpow h1 (sub_nonneg.mpr hα1.le)))
      rwa [discreteIntRieszPotential_def] at h
    let L : ℝ := ∑' i : ℤ, if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)
    have hδ : 0 < L - u := by dsimp [L]; linarith
    obtain ⟨G, hG⟩ := (Metric.tendsto_nhds.1 hsum_abs.hasSum (L - u) hδ).exists
    let N : ℕ := max k.natAbs (G.sup (fun i ↦ i.natAbs))
    rw [Set.mem_iUnion]
    refine ⟨N, ?_, ?_⟩
    · have hS_eq : discreteIntRieszPotential α (y N) k =
          ∑ i ∈ discreteSymmInterval 0 N,
            if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) := by
        rw [discreteIntRieszPotential_eq_sum_supp (hy_supp N) k]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : -(N : ℤ) ≤ i ∧ i ≤ (N : ℤ) := by
          have := mem_discreteSymmInterval.mp hi
          omega
        split_ifs <;> simp [y, hi']
      have hG_sub : G ⊆ discreteSymmInterval 0 N := fun i hiG ↦ by
        rw [mem_discreteSymmInterval_iff_abs, sub_zero]
        have h1 : i.natAbs ≤ N :=
          (Finset.le_sup (f := fun j ↦ j.natAbs) hiG).trans (le_max_right _ _)
        have habs : ((i.natAbs : ℤ)) = |i| := (Int.abs_eq_natAbs i).symm
        omega
      have hG_le : ∑ i ∈ G, (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) ≤
          discreteIntRieszPotential α (y N) k := by
        rw [hS_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hG_sub fun i _ _ ↦ by
          split_ifs <;>
            [exact le_rfl; exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      rw [Real.dist_eq, abs_lt] at hG
      change -(L - u) < _ - L ∧ _ - L < L - u at hG
      dsimp only at hG
      calc u = L - (L - u) := by ring
        _ < ∑ b ∈ G, if b = k then (0 : ℝ) else |x b| / ((k - b).natAbs : ℝ) ^ (1 - α) := by
            linarith [hG.1]
        _ ≤ discreteIntRieszPotential α (y N) k := hG_le
    · rw [Finset.mem_coe, mem_discreteSymmInterval_iff_abs, sub_zero]
      have h1 : k.natAbs ≤ N := le_max_left _ _
      have habs : ((k.natAbs : ℤ)) = |k| := (Int.abs_eq_natAbs k).symm
      omega
  have hsup_meas : discreteWeightMeasure v {k : ℤ | u < |discreteIntRieszPotential α x k|} ≤
      ⨆ N : ℕ, discreteWeightMeasure v (E_N N) :=
    (measure_mono hE_cov).trans_eq (hE_mono.measure_iUnion (μ := discreteWeightMeasure v))
  have hmon : Monotone (fun z : ℝ≥0∞ ↦ z ^ (1 / q)) :=
    fun _ _ hab ↦ ENNReal.rpow_le_rpow hab (one_div_nonneg.mpr hq.le)
  have hrpow_sup : (⨆ N : ℕ, discreteWeightMeasure v (E_N N)) ^ (1 / q) ≤
      ⨆ N : ℕ, discreteWeightMeasure v (E_N N) ^ (1 / q) :=
    (hmon.map_iSup_of_continuousAt ENNReal.continuous_rpow_const.continuousAt
      (ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq))).le
  calc ENNReal.ofReal u *
        discreteWeightMeasure v {k : ℤ | u < |discreteIntRieszPotential α x k|} ^ (1 / q)
      ≤ ENNReal.ofReal u * (⨆ N : ℕ, discreteWeightMeasure v (E_N N)) ^ (1 / q) :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hsup_meas (one_div_nonneg.mpr hq.le)) _
    _ ≤ ENNReal.ofReal u * ⨆ N : ℕ, discreteWeightMeasure v (E_N N) ^ (1 / q) :=
        mul_le_mul_right hrpow_sup _
    _ = ⨆ N : ℕ, ENNReal.ofReal u * discreteWeightMeasure v (E_N N) ^ (1 / q) :=
        ENNReal.mul_iSup _ _
    _ ≤ ENNReal.ofReal ((2 * (6 : ℝ) ^ q * c ^ (-q)) ^ (1 / q)) *
          discreteWeakLpENorm q v (discreteIntFractionalMaximal α x) := iSup_le htrunc_weak

end

end MeasureTheory
