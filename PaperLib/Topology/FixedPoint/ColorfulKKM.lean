module

public import PaperLib.Topology.FixedPoint.KyFanEquilibrium

import Mathlib.Combinatorics.Hall.Finite
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Gale's Colorful KKM Theorem

This module formalizes simplicial faces of the standard probability simplex `kkmSimplex` and
Gale's (1984) colorful Knaster–Kuratowski–Mazurkiewicz (KKM) covering theorem in both open-cover
and closed-cover forms, together with the open-cover and closed-cover single-family KKM
specializations and sharp positive and negative witnesses on `kkmSimplex (Fin 2)`.

## Main declarations

- `simplicialFace`, `simplicialFace_def`, `mem_simplicialFace_iff`,
  `simplicialFace_subset_kkmSimplex`, `simplicialFace_univ`, `simplicialFace_empty`,
  `mem_simplicialFace_support`, `simplicialFace_mono`, `single_mem_simplicialFace`:
  faces of `kkmSimplex` spanned by subsets of standard basis vertices.
- `gale_colorful_kkm_open`, `gale_colorful_kkm_open_perm_row`, `gale_colorful_kkm_open_subtype`,
  `gale_colorful_kkm_open_fin`: open-cover forms of Gale's colorful KKM theorem.
- `gale_colorful_kkm_closed`, `gale_colorful_kkm_closed_perm_row`,
  `gale_colorful_kkm_closed_subtype`, `gale_colorful_kkm_closed_fin`: closed-cover forms of
  Gale's colorful KKM theorem deduced via open metric thickenings, finite pigeonhole on
  `Equiv.Perm ι`, and compactness of `kkmSimplex`.
- `gale_kkm_open_of_colorful`, `gale_kkm_closed_of_colorful`: single-family open- and closed-cover
  KKM theorems deduced from Gale's colorful KKM theorem.
- `colorfulKKMPosCover`, `colorfulKKMNoTopoCover`, `colorfulKKMNoFullCover`: concrete positive
  and hypothesis-sharpness witnesses on `kkmSimplex (Fin 2)`.

## References

* Daniel McGinnis, Shira Zerbib, *Line transversals in families of connected sets in the plane*,
  arXiv:2103.05565 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section SimplicialFaces

/-- The simplicial face of `kkmSimplex ι` spanned by the standard basis vectors indexed by
$I \subseteq \iota$, defined as
$\mathrm{conv}(\{e_i \mid i \in I\}) \subseteq \iota \to \mathbb{R}$. -/
def simplicialFace (ι : Type*) [DecidableEq ι] (I : Set ι) : Set (ι → ℝ) :=
  convexHull ℝ ((fun i : ι ↦ Pi.single i (1 : ℝ)) '' I)

/-- Definitional unfolding of `simplicialFace`. -/
lemma simplicialFace_def (ι : Type*) [DecidableEq ι] (I : Set ι) :
    simplicialFace ι I = convexHull ℝ ((fun i : ι ↦ Pi.single i (1 : ℝ)) '' I) :=
  rfl

/-- A vector $x : \iota \to \mathbb{R}$ belongs to `simplicialFace ι I` if and only if all its
coordinates are nonnegative, sum to $1$, and vanish outside $I$. -/
@[simp, grind =]
lemma mem_simplicialFace_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Set ι} {x : ι → ℝ} :
    x ∈ simplicialFace ι I ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i ∉ I, x i = 0 := by
  classical
  constructor
  · intro hx
    let S : Set (ι → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ ∀ i ∉ I, y i = 0}
    refine show x ∈ S from convexHull_min ?_ ?_ hx
    · rintro _ ⟨j, hjI, rfl⟩
      refine ⟨fun i ↦ ?_, ?_, fun i hi ↦ ?_⟩
      · by_cases hij : i = j <;> simp [hij]
      · simp
      · exact Pi.single_eq_of_ne (fun hij ↦ by subst hij; exact hi hjI) _
    · intro u hu v hv a b ha hb hab
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_,
        fun i hi ↦ ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hu.2.1, hv.2.1, mul_one, hab]
      · simp [hu.2.2 i hi, hv.2.2 i hi]
  · rintro ⟨hx_nn, hx_sum, hx_supp⟩
    let s : Finset ι := Finset.univ.filter fun i ↦ 0 < x i
    have hs_zero : ∀ i ∉ s, x i = 0 := fun i hi ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hx_nn i)
    have hs_sum : ∑ i ∈ s, x i = 1 := by
      rw [← hx_sum]
      exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ hs_zero i hi
    have hcomb : ∑ i ∈ s, x i • Pi.single i (1 : ℝ) = x := by
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [hs_zero i hi]]
      simp [Pi.single_apply]
    rw [← hcomb]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hx_nn i) hs_sum fun i hi ↦ ?_
    have hi_pos : 0 < x i := (Finset.mem_filter.mp hi).2
    have hiI : i ∈ I := by
      by_contra hi_not
      linarith [hx_supp i hi_not]
    exact subset_convexHull ℝ _ ⟨i, hiI, rfl⟩

/-- Every simplicial face `simplicialFace ι I` is a subset of `kkmSimplex ι`. -/
lemma simplicialFace_subset_kkmSimplex (ι : Type*) [Fintype ι] [DecidableEq ι] (I : Set ι) :
    simplicialFace ι I ⊆ kkmSimplex ι := fun _ hx ↦ by
  rw [mem_simplicialFace_iff] at hx
  exact ⟨hx.1, hx.2.1⟩

/-- The simplicial face indexed by `Set.univ` coincides with `kkmSimplex ι`. -/
@[simp]
lemma simplicialFace_univ (ι : Type*) [Fintype ι] [DecidableEq ι] :
    simplicialFace ι Set.univ = kkmSimplex ι := by
  ext x
  simp

/-- The simplicial face indexed by `∅` is empty. -/
@[simp]
lemma simplicialFace_empty (ι : Type*) [DecidableEq ι] :
    simplicialFace ι ∅ = ∅ := by
  simp [simplicialFace]

/-- Every point $x \in \mathrm{kkmSimplex}\,\iota$ lies in the simplicial face indexed by its
strictly positive support $\{i \mid 0 < x_i\}$. -/
lemma mem_simplicialFace_support {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
    (hx : x ∈ kkmSimplex ι) :
    x ∈ simplicialFace ι {i | 0 < x i} := by
  rw [mem_simplicialFace_iff]
  refine ⟨hx.1, hx.2, fun i hi ↦ ?_⟩
  exact le_antisymm (not_lt.mp hi) (hx.1 i)

/-- Monotonicity of `simplicialFace` under subset inclusion of index sets. -/
lemma simplicialFace_mono {ι : Type*} [DecidableEq ι] {I J : Set ι} (hIJ : I ⊆ J) :
    simplicialFace ι I ⊆ simplicialFace ι J :=
  convexHull_mono (Set.image_mono hIJ)

/-- If $i \in I$, the standard basis vector `Pi.single i 1` belongs to `simplicialFace ι I`. -/
lemma single_mem_simplicialFace {ι : Type*} [DecidableEq ι] {I : Set ι} {i : ι}
    (hi : i ∈ I) :
    Pi.single i (1 : ℝ) ∈ simplicialFace ι I :=
  subset_convexHull ℝ _ ⟨i, hi, rfl⟩

/-- Every simplicial face `simplicialFace ι I` is convex over $\mathbb{R}$. -/
lemma convex_simplicialFace (ι : Type*) [DecidableEq ι] (I : Set ι) :
    Convex ℝ (simplicialFace ι I) :=
  convex_convexHull ℝ _

/-- Every simplicial face `simplicialFace ι I` is compact in $\iota \to \mathbb{R}$. -/
lemma isCompact_simplicialFace (ι : Type*) [Finite ι] [DecidableEq ι] (I : Set ι) :
    IsCompact (simplicialFace ι I) := by
  have := Fintype.ofFinite ι
  have hclosed : IsClosed (simplicialFace ι I) := by
    have heq : simplicialFace ι I =
        kkmSimplex ι ∩ ⋂ (i : ι) (_ : i ∉ I), {x : ι → ℝ | x i = 0} := by
      ext x
      simp [mem_kkmSimplex_iff, and_assoc]
    rw [heq]
    exact (isCompact_kkmSimplex ι).isClosed.inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply i) continuous_const)
  exact (isCompact_kkmSimplex ι).of_isClosed_subset hclosed
    (simplicialFace_subset_kkmSimplex ι I)

end SimplicialFaces

section GaleColorfulKKM

private noncomputable def openDistanceWeight {X : Type*} [MetricSpace X] (U : Set X) (x : X) :
    ℝ := by
  classical
  exact if Uᶜ = ∅ then 1 else Metric.infDist x Uᶜ

private lemma openDistanceWeight_nonneg {X : Type*} [MetricSpace X] (U : Set X) (x : X) :
    0 ≤ openDistanceWeight U x := by
  classical
  unfold openDistanceWeight
  split_ifs
  · exact zero_le_one
  · exact Metric.infDist_nonneg

private lemma continuous_openDistanceWeight {X : Type*} [MetricSpace X] (U : Set X) :
    Continuous (openDistanceWeight U) := by
  classical
  unfold openDistanceWeight
  split_ifs
  · exact continuous_const
  · exact Metric.continuous_infDist_pt Uᶜ

private lemma openDistanceWeight_pos_iff {X : Type*} [MetricSpace X] {U : Set X} (hU : IsOpen U)
    (x : X) :
    0 < openDistanceWeight U x ↔ x ∈ U := by
  classical
  unfold openDistanceWeight
  split_ifs with h
  · have hU_univ : U = Set.univ := Set.compl_empty_iff.mp h
    simp [hU_univ]
  · have hne : (Uᶜ).Nonempty := Set.ne_empty_iff_nonempty.mp h
    simpa only [Set.mem_compl_iff, not_not] using
      (hU.isClosed_compl.notMem_iff_infDist_pos hne).symm

private noncomputable def rowDenom {ι : Type*} [Fintype ι] (B : ι → ι → Set (kkmSimplex ι))
    (i : ι) (x : kkmSimplex ι) : ℝ :=
  ∑ j, openDistanceWeight (B i j) x

private lemma rowDenom_pos {ι : Type*} [Fintype ι] {B : ι → ι → Set (kkmSimplex ι)}
    (hB_open : ∀ i j, IsOpen (B i j)) (hB_cov : ∀ i (x : kkmSimplex ι), ∃ j, x ∈ B i j)
    (i : ι) (x : kkmSimplex ι) :
    0 < rowDenom B i x := by
  obtain ⟨j₀, hj₀⟩ := hB_cov i x
  have hpos : 0 < openDistanceWeight (B i j₀) x :=
    (openDistanceWeight_pos_iff (hB_open i j₀) x).mpr hj₀
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun j _ ↦ openDistanceWeight_nonneg (B i j) x) (Finset.mem_univ j₀))

private lemma continuous_rowDenom {ι : Type*} [Fintype ι] (B : ι → ι → Set (kkmSimplex ι))
    (i : ι) :
    Continuous (rowDenom B i) :=
  continuous_finsetSum _ fun j _ ↦ continuous_openDistanceWeight (B i j)

private noncomputable def rowStochWeight {ι : Type*} [Fintype ι] (B : ι → ι → Set (kkmSimplex ι))
    (x : kkmSimplex ι) (i j : ι) : ℝ :=
  openDistanceWeight (B i j) x / rowDenom B i x

private lemma rowStochWeight_nonneg {ι : Type*} [Fintype ι] (B : ι → ι → Set (kkmSimplex ι))
    (x : kkmSimplex ι) (i j : ι) :
    0 ≤ rowStochWeight B x i j :=
  div_nonneg (openDistanceWeight_nonneg (B i j) x)
    (Finset.sum_nonneg fun _ _ ↦ openDistanceWeight_nonneg _ x)

private lemma rowStochWeight_pos_iff {ι : Type*} [Fintype ι] {B : ι → ι → Set (kkmSimplex ι)}
    (hB_open : ∀ i j, IsOpen (B i j)) (hB_cov : ∀ i (x : kkmSimplex ι), ∃ j, x ∈ B i j)
    (x : kkmSimplex ι) (i j : ι) :
    0 < rowStochWeight B x i j ↔ x ∈ B i j := by
  rw [rowStochWeight, div_pos_iff_of_pos_right (rowDenom_pos hB_open hB_cov i x)]
  exact openDistanceWeight_pos_iff (hB_open i j) x

private lemma rowStochWeight_sum {ι : Type*} [Fintype ι] {B : ι → ι → Set (kkmSimplex ι)}
    (hB_open : ∀ i j, IsOpen (B i j)) (hB_cov : ∀ i (x : kkmSimplex ι), ∃ j, x ∈ B i j)
    (x : kkmSimplex ι) (i : ι) :
    ∑ j, rowStochWeight B x i j = 1 := by
  simp only [rowStochWeight, ← Finset.sum_div]
  exact div_self (rowDenom_pos hB_open hB_cov i x).ne'

private lemma continuous_rowStochWeight {ι : Type*} [Fintype ι] {B : ι → ι → Set (kkmSimplex ι)}
    (hB_open : ∀ i j, IsOpen (B i j)) (hB_cov : ∀ i (x : kkmSimplex ι), ∃ j, x ∈ B i j)
    (i j : ι) :
    Continuous (fun x ↦ rowStochWeight B x i j) :=
  (continuous_openDistanceWeight (B i j)).div (continuous_rowDenom B i)
    fun x ↦ (rowDenom_pos hB_open hB_cov i x).ne'

private noncomputable def colStochAvg {ι : Type*} [Fintype ι] (B : ι → ι → Set (kkmSimplex ι))
    (x : kkmSimplex ι) (j : ι) : ℝ :=
  (∑ i, rowStochWeight B x i j) / (Fintype.card ι : ℝ)

private lemma colStochAvg_sum {ι : Type*} [Fintype ι] [Nonempty ι]
    {B : ι → ι → Set (kkmSimplex ι)} (hB_open : ∀ i j, IsOpen (B i j))
    (hB_cov : ∀ i (x : kkmSimplex ι), ∃ j, x ∈ B i j) (x : kkmSimplex ι) :
    ∑ j, colStochAvg B x j = 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    ∑ j, colStochAvg B x j
        = (∑ j, ∑ i, rowStochWeight B x i j) / (Fintype.card ι : ℝ) := by
          simp [colStochAvg, Finset.sum_div]
    _ = (∑ i, ∑ j, rowStochWeight B x i j) / (Fintype.card ι : ℝ) := by rw [Finset.sum_comm]
    _ = (∑ _i : ι, (1 : ℝ)) / (Fintype.card ι : ℝ) := by
      simp [rowStochWeight_sum hB_open hB_cov x]
    _ = 1 := by simp [hcard]

private lemma exists_fixed_colStochAvg_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    {B : ι → ι → Set (kkmSimplex ι)} (hB_open : ∀ i j, IsOpen (B i j))
    (hB_cov : ∀ i (x : kkmSimplex ι), ∃ j, x ∈ B i j)
    (hB_supp : ∀ i j (x : kkmSimplex ι), x ∈ B i j → 0 < x.val j) :
    ∃ xStar : kkmSimplex ι, ∀ j, (1 : ℝ) ≤ ∑ i, rowStochWeight B xStar i j := by
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let g : kkmSimplex ι → ι → ℝ := fun x j ↦ max 0 (1 / n - colStochAvg B x j)
  let S : kkmSimplex ι → ℝ := fun x ↦ ∑ k, g x k
  have hg_nn : ∀ x j, 0 ≤ g x j := fun _ _ ↦ le_max_left 0 _
  have hS_pos : ∀ x, 0 < 1 + S x := fun x ↦ by
    have hnn : 0 ≤ S x := Finset.sum_nonneg fun k _ ↦ hg_nn x k
    linarith
  have hg_cont : ∀ j, Continuous (fun x ↦ g x j) := fun j ↦
    continuous_const.max
      (continuous_const.sub ((continuous_finsetSum _ fun i _ ↦
        continuous_rowStochWeight hB_open hB_cov i j).div_const n))
  let fVal : kkmSimplex ι → ι → ℝ := fun x j ↦ (x.val j + g x j) / (1 + S x)
  have hf_mem : ∀ x, fVal x ∈ kkmSimplex ι := fun x ↦ by
    refine ⟨fun j ↦ div_nonneg (add_nonneg (x.property.1 j) (hg_nn x j)) (hS_pos x).le, ?_⟩
    simp only [fVal, ← Finset.sum_div, Finset.sum_add_distrib, x.property.2]
    exact div_self (hS_pos x).ne'
  have hf_cont : Continuous fVal := continuous_pi fun j ↦
    (((continuous_apply j).comp continuous_subtypeVal).add (hg_cont j)).div
      (continuous_const.add (continuous_finsetSum _ fun k _ ↦ hg_cont k))
      fun x ↦ (hS_pos x).ne'
  let f : C(kkmSimplex ι, kkmSimplex ι) :=
    ⟨fun x ↦ ⟨fVal x, hf_mem x⟩, hf_cont.subtype_mk hf_mem⟩
  obtain ⟨xStar, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex
    (isCompact_kkmSimplex ι) (convex_kkmSimplex ι) (kkmSimplex_nonempty ι) f
  have hfix_coord : ∀ j, S xStar * xStar.val j = g xStar j := fun j ↦ by
    have heq : (xStar.val j + g xStar j) / (1 + S xStar) = xStar.val j :=
      congr_fun (congr_arg Subtype.val hfix.eq) j
    have hmul := (div_eq_iff (hS_pos xStar).ne').mp heq
    linarith
  have hS_zero : S xStar = 0 := by
    by_contra hne
    have hS_gt : 0 < S xStar :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ hg_nn xStar k) (Ne.symm hne)
    have hlt_inv : ∀ j, colStochAvg B xStar j < 1 / n := fun j ↦ by
      have hx_pos : 0 < xStar.val j := by
        refine lt_of_le_of_ne (xStar.property.1 j) fun hj0 ↦ ?_
        have hcol_zero : colStochAvg B xStar j = 0 := by
          have hzero_row : ∀ i, rowStochWeight B xStar i j = 0 := fun i ↦ by
            by_contra hrow_ne
            have hrow_pos : 0 < rowStochWeight B xStar i j :=
              lt_of_le_of_ne (rowStochWeight_nonneg B xStar i j) (Ne.symm hrow_ne)
            have hmem : xStar ∈ B i j :=
              (rowStochWeight_pos_iff hB_open hB_cov xStar i j).mp hrow_pos
            have hpos_coord : 0 < xStar.val j := hB_supp i j xStar hmem
            linarith [hj0]
          simp [colStochAvg, hzero_row]
        have hEq := hfix_coord j
        rw [← hj0, mul_zero] at hEq
        have hpos_rhs : 0 < g xStar j := by
          simp only [g, hcol_zero, sub_zero]
          exact lt_max_of_lt_right (one_div_pos.mpr hn_pos)
        linarith
      have hpos_g : 0 < g xStar j := by
        rw [← hfix_coord j]
        exact mul_pos hS_gt hx_pos
      rcases lt_max_iff.mp hpos_g with hbad | hsub
      · linarith
      · linarith
    have hsum_lt : ∑ j, colStochAvg B xStar j < ∑ _j : ι, (1 / n) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hlt_inv j
    rw [colStochAvg_sum hB_open hB_cov xStar] at hsum_lt
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n,
      mul_one_div_cancel hn_pos.ne'] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  have hg_zero : ∀ j, g xStar j = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hg_nn xStar k).mp hS_zero j (Finset.mem_univ j)
  refine ⟨xStar, fun j ↦ ?_⟩
  have hle_zero : 1 / n - colStochAvg B xStar j ≤ 0 :=
    (le_max_right (0 : ℝ) (1 / n - colStochAvg B xStar j)).trans_eq (hg_zero j)
  have hle : 1 / n ≤ colStochAvg B xStar j := by linarith
  rw [colStochAvg, le_div_iff₀ hn_pos, one_div_mul_cancel hn_pos.ne'] at hle
  exact hle

private lemma exists_perm_pos_of_row_eq_one_col_ge_one {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (hnn : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (hcol : ∀ j, 1 ≤ ∑ i, P i j) :
    ∃ π : Equiv.Perm ι, ∀ j, 0 < P (π j) j := by
  classical
  let t : ι → Finset ι := fun j ↦ Finset.univ.filter fun i ↦ 0 < P i j
  have hhall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := fun s ↦ by
    have hle : (s.card : ℝ) ≤ ((s.biUnion t).card : ℝ) := by
      calc
        (s.card : ℝ) = ∑ _j ∈ s, (1 : ℝ) := by simp
        _ ≤ ∑ j ∈ s, ∑ i : ι, P i j := Finset.sum_le_sum fun j _ ↦ hcol j
        _ = ∑ j ∈ s, ∑ i ∈ s.biUnion t, P i j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have hnot : i ∉ t j := fun hij ↦ hi (Finset.mem_biUnion.mpr ⟨j, hj, hij⟩)
          simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
          exact le_antisymm hnot (hnn i j)
        _ = ∑ i ∈ s.biUnion t, ∑ j ∈ s, P i j := Finset.sum_comm
        _ ≤ ∑ i ∈ s.biUnion t, ∑ j : ι, P i j :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun j _ _ ↦ hnn i j
        _ = ∑ _i ∈ s.biUnion t, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hrow i
        _ = ((s.biUnion t).card : ℝ) := by simp
    exact Nat.cast_le.mp hle
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  have hfbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
  refine ⟨Equiv.ofBijective f hfbij, fun j ↦ ?_⟩
  exact (Finset.mem_filter.mp (hft j)).2

/-- **Gale's Colorful KKM Theorem (Subtype Open-Cover Form)**: let $\iota$ be a nonempty finite
index type and let $(A_{i, j})_{i, j \in \iota}$ be a matrix of open subsets of the standard
probability simplex $\Delta_\iota = \mathrm{kkmSimplex}\,\iota$. If for every $i \in \iota$ and
every $I \subseteq \iota$, the face $\Delta_I$ is covered by $\bigcup_{j \in I} A_{i, j}$, then
there exists a permutation $\pi \in \mathfrak{S}_\iota$ such that
$\bigcap_{j \in \iota} A_{\pi(j), j} \ne \emptyset$. -/
theorem gale_colorful_kkm_open_subtype {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : ι → ι → Set (kkmSimplex ι)} (hopen : ∀ i j, IsOpen (A i j))
    (hcover : ∀ i (I : Set ι),
      ((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' simplicialFace ι I ⊆ ⋃ j ∈ I, A i j) :
    ∃ π : Equiv.Perm ι, (⋂ j, A (π j) j).Nonempty := by
  let B : ι → ι → Set (kkmSimplex ι) := fun i j ↦ A i j ∩ {x : kkmSimplex ι | 0 < x.val j}
  have hB_open : ∀ i j, IsOpen (B i j) := fun i j ↦
    (hopen i j).inter
      (isOpen_lt continuous_const ((continuous_apply j).comp continuous_subtypeVal))
  have hB_cov : ∀ i (x : kkmSimplex ι), ∃ j, x ∈ B i j := fun i x ↦ by
    have hx_face : x ∈ ((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' simplicialFace ι {j | 0 < x.val j} :=
      mem_simplicialFace_support x.property
    rcases Set.mem_iUnion₂.mp (hcover i {j | 0 < x.val j} hx_face) with ⟨j, hj_pos, hj_mem⟩
    exact ⟨j, hj_mem, hj_pos⟩
  have hB_supp : ∀ i j (x : kkmSimplex ι), x ∈ B i j → 0 < x.val j := fun _ _ _ hx ↦ hx.2
  obtain ⟨xStar, hxStar⟩ := exists_fixed_colStochAvg_ge hB_open hB_cov hB_supp
  obtain ⟨π, hπ⟩ := exists_perm_pos_of_row_eq_one_col_ge_one (rowStochWeight B xStar)
    (rowStochWeight_nonneg B xStar) (rowStochWeight_sum hB_open hB_cov xStar) hxStar
  refine ⟨π, xStar, Set.mem_iInter.mpr fun j ↦ ?_⟩
  exact ((rowStochWeight_pos_iff hB_open hB_cov xStar (π j) j).mp (hπ j)).1

/-- **Gale's Colorful KKM Theorem (Open-Cover Form)**: let $\iota$ be a nonempty finite index type
and let $(A_{i, j})_{i, j \in \iota}$ be a family of subsets of $\iota \to \mathbb{R}$ whose
traces on $\Delta_\iota = \mathrm{kkmSimplex}\,\iota$ are open. If for every $i \in \iota$ and
every $I \subseteq \iota$, $\mathrm{simplicialFace}\,\iota\,I \subseteq \bigcup_{j \in I} A_{i, j}$,
then there exists a permutation $\pi \in \mathfrak{S}_\iota$ such that
$\bigl(\bigcap_{j \in \iota} A_{\pi(j), j}\bigr) \cap \mathrm{kkmSimplex}\,\iota \ne \emptyset$.
-/
theorem gale_colorful_kkm_open {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : ι → ι → Set (ι → ℝ)}
    (hopen : ∀ i j, IsOpen (((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' A i j))
    (hcover : ∀ i (I : Set ι), simplicialFace ι I ⊆ ⋃ j ∈ I, A i j) :
    ∃ π : Equiv.Perm ι, ((⋂ j, A (π j) j) ∩ kkmSimplex ι).Nonempty := by
  let A' : ι → ι → Set (kkmSimplex ι) := fun i j ↦ ((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' A i j
  have hcover' : ∀ i (I : Set ι),
      ((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' simplicialFace ι I ⊆ ⋃ j ∈ I, A' i j := by
    intro i I x hx
    rcases Set.mem_iUnion₂.mp (hcover i I hx) with ⟨j, hjI, hjA⟩
    exact Set.mem_iUnion₂.mpr ⟨j, hjI, hjA⟩
  obtain ⟨π, ⟨x, hx⟩⟩ := gale_colorful_kkm_open_subtype hopen hcover'
  exact ⟨π, x.val, Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mp hx j, x.property⟩

/-- Row-indexed permutation form of **Gale's Colorful KKM Theorem (Open-Cover Form)**: under the
hypotheses of `gale_colorful_kkm_open`, there exists a permutation $\pi \in \mathfrak{S}_\iota$ such
that
$\bigl(\bigcap_{i \in \iota} A_{i, \pi(i)}\bigr) \cap \mathrm{kkmSimplex}\,\iota \ne \emptyset$.
-/
theorem gale_colorful_kkm_open_perm_row {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : ι → ι → Set (ι → ℝ)}
    (hopen : ∀ i j, IsOpen (((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' A i j))
    (hcover : ∀ i (I : Set ι), simplicialFace ι I ⊆ ⋃ j ∈ I, A i j) :
    ∃ π : Equiv.Perm ι, ((⋂ i, A i (π i)) ∩ kkmSimplex ι).Nonempty := by
  obtain ⟨π, x, hx_inter, hx_simplex⟩ := gale_colorful_kkm_open hopen hcover
  refine ⟨π.symm, x, Set.mem_iInter.mpr fun i ↦ ?_, hx_simplex⟩
  have hmem := Set.mem_iInter.mp hx_inter (π.symm i)
  simpa using hmem

/-- `Fin n` specialization of **Gale's Colorful KKM Theorem (Open-Cover Form)** for any positive
dimension $n \ge 1$. -/
theorem gale_colorful_kkm_open_fin {n : ℕ} [NeZero n] {A : Fin n → Fin n → Set (Fin n → ℝ)}
    (hopen : ∀ i j, IsOpen (((↑) : kkmSimplex (Fin n) → Fin n → ℝ) ⁻¹' A i j))
    (hcover : ∀ i (I : Set (Fin n)), simplicialFace (Fin n) I ⊆ ⋃ j ∈ I, A i j) :
    ∃ π : Equiv.Perm (Fin n), ((⋂ j, A (π j) j) ∩ kkmSimplex (Fin n)).Nonempty :=
  gale_colorful_kkm_open hopen hcover

/-- **Gale's Colorful KKM Theorem (Subtype Closed-Cover Form)**: let $\iota$ be a nonempty finite
index type and let $(A_{i, j})_{i, j \in \iota}$ be a family of closed subsets of
$\Delta_\iota = \mathrm{kkmSimplex}\,\iota$. If for every $i \in \iota$ and every
$I \subseteq \iota$, the face $\Delta_I$ is covered by $\bigcup_{j \in I} A_{i, j}$, then there
exists a permutation $\pi \in \mathfrak{S}_\iota$ such that
$\bigcap_{j \in \iota} A_{\pi(j), j} \ne \emptyset$. -/
theorem gale_colorful_kkm_closed_subtype {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : ι → ι → Set (kkmSimplex ι)} (hclosed : ∀ i j, IsClosed (A i j))
    (hcover : ∀ i (I : Set ι),
      ((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' simplicialFace ι I ⊆ ⋃ j ∈ I, A i j) :
    ∃ π : Equiv.Perm ι, (⋂ j, A (π j) j).Nonempty := by
  classical
  have hA_ne : ∀ i j, (A i j).Nonempty := fun i j ↦ by
    let e_j : kkmSimplex ι :=
      ⟨Pi.single j (1 : ℝ), simplicialFace_subset_kkmSimplex ι {j}
        (single_mem_simplicialFace (Set.mem_singleton j))⟩
    have he_face : e_j ∈ ((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' simplicialFace ι {j} :=
      single_mem_simplicialFace (Set.mem_singleton j)
    rcases Set.mem_iUnion₂.mp (hcover i {j} he_face) with ⟨k, hk, hmem⟩
    rw [Set.mem_singleton_iff] at hk
    exact ⟨e_j, hk ▸ hmem⟩
  let U : ℕ → ι → ι → Set (kkmSimplex ι) := fun m i j ↦
    {x : kkmSimplex ι | Metric.infDist x (A i j) < 1 / ((m : ℝ) + 1)}
  have hU_open : ∀ m i j, IsOpen (U m i j) := fun m i j ↦
    isOpen_lt (Metric.continuous_infDist_pt (A i j)) continuous_const
  have hU_sub : ∀ m i j, A i j ⊆ U m i j := fun m i j x hx ↦ by
    have hdist : Metric.infDist x (A i j) = 0 := Metric.infDist_zero_of_mem hx
    change Metric.infDist x (A i j) < 1 / ((m : ℝ) + 1)
    rw [hdist]
    positivity
  have hU_cov : ∀ m i (I : Set ι),
      ((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' simplicialFace ι I ⊆ ⋃ j ∈ I, U m i j := by
    intro m i I x hx
    rcases Set.mem_iUnion₂.mp (hcover i I hx) with ⟨j, hjI, hjA⟩
    exact Set.mem_iUnion₂.mpr ⟨j, hjI, hU_sub m i j hjA⟩
  have hex : ∀ m : ℕ, ∃ π : Equiv.Perm ι, ∃ x : kkmSimplex ι, ∀ j, x ∈ U m (π j) j := fun m ↦ by
    obtain ⟨π, ⟨x, hx⟩⟩ := gale_colorful_kkm_open_subtype (hU_open m) (hU_cov m)
    exact ⟨π, x, Set.mem_iInter.mp hx⟩
  choose π x hx using hex
  obtain ⟨σ, hσ_inf⟩ := Finite.exists_infinite_fiber π
  have : Infinite ↥(π ⁻¹' {σ}) := hσ_inf
  let φ : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet (π ⁻¹' {σ})
  have hφ_strict : StrictMono φ := φ.strictMono
  have hφ_eq : ∀ k : ℕ, π (φ k) = σ := fun k ↦ by
    have hmem : φ k ∈ Set.range φ := Set.mem_range_self k
    rwa [Nat.orderEmbeddingOfSet_range] at hmem
  have : CompactSpace (kkmSimplex ι) := isCompact_iff_compactSpace.mp (isCompact_kkmSimplex ι)
  obtain ⟨xStar, -, ψ, hψ_strict, hψ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (fun k ↦ Set.mem_univ (x (φ k)))
  refine ⟨σ, xStar, Set.mem_iInter.mpr fun j ↦ ?_⟩
  have hdist_tendsto : Filter.Tendsto (fun r ↦ Metric.infDist (x (φ (ψ r))) (A (σ j) j))
      Filter.atTop (nhds (Metric.infDist xStar (A (σ j) j))) :=
    (Metric.continuous_infDist_pt (A (σ j) j)).continuousAt.tendsto.comp hψ_tendsto
  have hbound : ∀ r : ℕ, Metric.infDist (x (φ (ψ r))) (A (σ j) j) ≤ 1 / ((r : ℝ) + 1) := fun r ↦ by
    have hm : x (φ (ψ r)) ∈ U (φ (ψ r)) (π (φ (ψ r)) j) j := hx (φ (ψ r)) j
    rw [hφ_eq (ψ r)] at hm
    have hge : r ≤ φ (ψ r) := (hφ_strict.comp hψ_strict).id_le r
    have hden : (r : ℝ) + 1 ≤ ((φ (ψ r) : ℕ) : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hge
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    exact hm.le.trans (one_div_le_one_div_of_le hr_pos hden)
  have hzero_tendsto : Filter.Tendsto (fun r : ℕ ↦ (1 : ℝ) / ((r : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hdist_le : Metric.infDist xStar (A (σ j) j) ≤ 0 :=
    le_of_tendsto_of_tendsto' hdist_tendsto hzero_tendsto hbound
  have hdist_zero : Metric.infDist xStar (A (σ j) j) = 0 :=
    le_antisymm hdist_le Metric.infDist_nonneg
  exact ((hclosed (σ j) j).mem_iff_infDist_zero (hA_ne (σ j) j)).mpr hdist_zero

/-- **Gale's Colorful KKM Theorem (Closed-Cover Form)**: let $\iota$ be a nonempty finite index type
and let $(A_{i, j})_{i, j \in \iota}$ be a family of subsets of $\iota \to \mathbb{R}$ whose
traces on $\Delta_\iota = \mathrm{kkmSimplex}\,\iota$ are closed. If for every $i \in \iota$ and
every $I \subseteq \iota$, $\mathrm{simplicialFace}\,\iota\,I \subseteq \bigcup_{j \in I} A_{i, j}$,
then there exists a permutation $\pi \in \mathfrak{S}_\iota$ such that
$\bigl(\bigcap_{j \in \iota} A_{\pi(j), j}\bigr) \cap \mathrm{kkmSimplex}\,\iota \ne \emptyset$.
-/
theorem gale_colorful_kkm_closed {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : ι → ι → Set (ι → ℝ)}
    (hclosed : ∀ i j, IsClosed (((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' A i j))
    (hcover : ∀ i (I : Set ι), simplicialFace ι I ⊆ ⋃ j ∈ I, A i j) :
    ∃ π : Equiv.Perm ι, ((⋂ j, A (π j) j) ∩ kkmSimplex ι).Nonempty := by
  let A' : ι → ι → Set (kkmSimplex ι) := fun i j ↦ ((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' A i j
  have hcover' : ∀ i (I : Set ι),
      ((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' simplicialFace ι I ⊆ ⋃ j ∈ I, A' i j := by
    intro i I x hx
    rcases Set.mem_iUnion₂.mp (hcover i I hx) with ⟨j, hjI, hjA⟩
    exact Set.mem_iUnion₂.mpr ⟨j, hjI, hjA⟩
  obtain ⟨π, ⟨x, hx⟩⟩ := gale_colorful_kkm_closed_subtype hclosed hcover'
  exact ⟨π, x.val, Set.mem_iInter.mpr fun j ↦ Set.mem_iInter.mp hx j, x.property⟩

/-- Row-indexed permutation form of **Gale's Colorful KKM Theorem (Closed-Cover Form)**. -/
theorem gale_colorful_kkm_closed_perm_row {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : ι → ι → Set (ι → ℝ)}
    (hclosed : ∀ i j, IsClosed (((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' A i j))
    (hcover : ∀ i (I : Set ι), simplicialFace ι I ⊆ ⋃ j ∈ I, A i j) :
    ∃ π : Equiv.Perm ι, ((⋂ i, A i (π i)) ∩ kkmSimplex ι).Nonempty := by
  obtain ⟨π, x, hx_inter, hx_simplex⟩ := gale_colorful_kkm_closed hclosed hcover
  refine ⟨π.symm, x, Set.mem_iInter.mpr fun i ↦ ?_, hx_simplex⟩
  have hmem := Set.mem_iInter.mp hx_inter (π.symm i)
  simpa using hmem

/-- `Fin n` specialization of **Gale's Colorful KKM Theorem (Closed-Cover Form)** for any positive
dimension $n \ge 1$. -/
theorem gale_colorful_kkm_closed_fin {n : ℕ} [NeZero n] {A : Fin n → Fin n → Set (Fin n → ℝ)}
    (hclosed : ∀ i j, IsClosed (((↑) : kkmSimplex (Fin n) → Fin n → ℝ) ⁻¹' A i j))
    (hcover : ∀ i (I : Set (Fin n)), simplicialFace (Fin n) I ⊆ ⋃ j ∈ I, A i j) :
    ∃ π : Equiv.Perm (Fin n), ((⋂ j, A (π j) j) ∩ kkmSimplex (Fin n)).Nonempty :=
  gale_colorful_kkm_closed hclosed hcover

/-- **Open-Cover KKM Theorem** deduced from **Gale's Colorful KKM Theorem**: if
$(C_j)_{j \in \iota}$ is a family of subsets of $\iota \to \mathbb{R}$ with open traces on
$\mathrm{kkmSimplex}\,\iota$ covering every simplicial face $\Delta_I$ by
$\bigcup_{j \in I} C_j$, then
$\bigl(\bigcap_{j \in \iota} C_j\bigr) \cap \mathrm{kkmSimplex}\,\iota \ne \emptyset$. -/
theorem gale_kkm_open_of_colorful {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {C : ι → Set (ι → ℝ)}
    (hopen : ∀ j, IsOpen (((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' C j))
    (hcover : ∀ I : Set ι, simplicialFace ι I ⊆ ⋃ j ∈ I, C j) :
    ((⋂ j, C j) ∩ kkmSimplex ι).Nonempty := by
  obtain ⟨_, x, hx_inter, hx_simplex⟩ :=
    gale_colorful_kkm_open (A := fun _ j ↦ C j) (fun _ j ↦ hopen j) (fun _ I ↦ hcover I)
  exact ⟨x, hx_inter, hx_simplex⟩

/-- **Closed-Cover KKM Theorem** deduced from **Gale's Colorful KKM Theorem**: if
$(C_j)_{j \in \iota}$ is a family of subsets of $\iota \to \mathbb{R}$ with closed traces on
$\mathrm{kkmSimplex}\,\iota$ covering every simplicial face $\Delta_I$ by
$\bigcup_{j \in I} C_j$, then
$\bigl(\bigcap_{j \in \iota} C_j\bigr) \cap \mathrm{kkmSimplex}\,\iota \ne \emptyset$. -/
theorem gale_kkm_closed_of_colorful {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {C : ι → Set (ι → ℝ)}
    (hclosed : ∀ j, IsClosed (((↑) : kkmSimplex ι → ι → ℝ) ⁻¹' C j))
    (hcover : ∀ I : Set ι, simplicialFace ι I ⊆ ⋃ j ∈ I, C j) :
    ((⋂ j, C j) ∩ kkmSimplex ι).Nonempty := by
  obtain ⟨_, x, hx_inter, hx_simplex⟩ :=
    gale_colorful_kkm_closed (A := fun _ j ↦ C j) (fun _ j ↦ hclosed j) (fun _ I ↦ hcover I)
  exact ⟨x, hx_inter, hx_simplex⟩

end GaleColorfulKKM

section ColorfulKKMWitnesses

private lemma mem_simplicialFace_fin2_cases {I : Set (Fin 2)} {x : Fin 2 → ℝ}
    (hx : x ∈ simplicialFace (Fin 2) I) :
    ((0 : Fin 2) ∈ I ∧ (1 : Fin 2) ∈ I ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1) ∨
      ((0 : Fin 2) ∈ I ∧ x 0 = 1) ∨
      ((1 : Fin 2) ∈ I ∧ x 0 = 0) := by
  rw [mem_simplicialFace_iff] at hx
  rcases hx with ⟨hx_nn, hx_sum, hx_supp⟩
  rw [Fin.sum_univ_two] at hx_sum
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · exact Or.inl ⟨h0, h1, hx_nn 0, hx_nn 1, hx_sum⟩
  · exact Or.inr (Or.inl ⟨h0, by linarith [hx_supp 1 h1]⟩)
  · exact Or.inr (Or.inr ⟨h1, hx_supp 0 h0⟩)
  · exfalso; linarith [hx_supp 0 h0, hx_supp 1 h1]

/-- Concrete asymmetric open colorful KKM family on `kkmSimplex (Fin 2)` for which only the swap
permutation has a nonempty colorful intersection. -/
def colorfulKKMPosCover (i j : Fin 2) : Set (Fin 2 → ℝ) :=
  if i = 0 then
    if j = 0 then {x | (3 : ℝ) / 4 < x 0} else {x | x 0 < (4 : ℝ) / 5}
  else
    if j = 0 then {x | (1 : ℝ) / 5 < x 0} else {x | x 0 < (1 : ℝ) / 4}

/-- Every set in `colorfulKKMPosCover` is open in `Fin 2 → ℝ`, hence open in `kkmSimplex (Fin 2)`.
-/
lemma isOpen_colorfulKKMPosCover (i j : Fin 2) :
    IsOpen (((↑) : kkmSimplex (Fin 2) → Fin 2 → ℝ) ⁻¹' colorfulKKMPosCover i j) := by
  refine IsOpen.preimage continuous_subtypeVal ?_
  fin_cases i <;> fin_cases j <;> simp only [colorfulKKMPosCover]
  · exact isOpen_lt continuous_const (continuous_apply 0)
  · exact isOpen_lt (continuous_apply 0) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply 0)
  · exact isOpen_lt (continuous_apply 0) continuous_const

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- `colorfulKKMPosCover` satisfies the simplicial face-covering condition for both colors. -/
lemma simplicialFace_subset_colorfulKKMPosCover (i : Fin 2) (I : Set (Fin 2)) :
    simplicialFace (Fin 2) I ⊆ ⋃ j ∈ I, colorfulKKMPosCover i j := by
  intro x hx
  rcases mem_simplicialFace_fin2_cases hx with ⟨h0, h1, -, -, -⟩ | ⟨h0, hx0⟩ | ⟨h1, hx0⟩
  · rcases fin_two_eq_zero_or_one i with rfl | rfl
    · by_cases hlt : (3 : ℝ) / 4 < x 0
      · exact Set.mem_iUnion₂.mpr ⟨0, h0, by simpa [colorfulKKMPosCover] using hlt⟩
      · refine Set.mem_iUnion₂.mpr ⟨1, h1, ?_⟩
        simp only [colorfulKKMPosCover, ↓reduceIte, one_ne_zero, Set.mem_ofPred_eq]
        linarith
    · by_cases hlt : (1 : ℝ) / 5 < x 0
      · exact Set.mem_iUnion₂.mpr ⟨0, h0, by simpa [colorfulKKMPosCover] using hlt⟩
      · refine Set.mem_iUnion₂.mpr ⟨1, h1, ?_⟩
        simp only [colorfulKKMPosCover, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq]
        linarith
  · refine Set.mem_iUnion₂.mpr ⟨0, h0, ?_⟩
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      simp [colorfulKKMPosCover, hx0] <;> norm_num
  · refine Set.mem_iUnion₂.mpr ⟨1, h1, ?_⟩
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      simp [colorfulKKMPosCover, hx0]

/-- Positive witness: `colorfulKKMPosCover` admits a permutation with nonempty colorful
intersection on `kkmSimplex (Fin 2)`. -/
theorem exists_perm_colorfulKKMPosCover :
    ∃ π : Equiv.Perm (Fin 2),
      ((⋂ j, colorfulKKMPosCover (π j) j) ∩ kkmSimplex (Fin 2)).Nonempty :=
  gale_colorful_kkm_open_fin isOpen_colorfulKKMPosCover simplicialFace_subset_colorfulKKMPosCover

/-- For the identity permutation `1 : Equiv.Perm (Fin 2)`, the colorful intersection of
`colorfulKKMPosCover` is empty. -/
lemma iInter_colorfulKKMPosCover_one_eq_empty :
    (⋂ j, colorfulKKMPosCover ((1 : Equiv.Perm (Fin 2)) j) j) ∩ kkmSimplex (Fin 2) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Equiv.Perm.coe_one, id_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hx _
  have h0 := hx 0
  have h1 := hx 1
  simp only [colorfulKKMPosCover, ↓reduceIte, one_ne_zero, Set.mem_ofPred_eq] at h0 h1
  linarith

/-- For the swap permutation `Equiv.swap 0 1`, the midpoint `(1/2, 1/2)` belongs to the colorful
intersection of `colorfulKKMPosCover` on `kkmSimplex (Fin 2)`. -/
lemma mem_iInter_colorfulKKMPosCover_swap :
    (fun _ : Fin 2 ↦ (1 : ℝ) / 2) ∈
      (⋂ j, colorfulKKMPosCover ((Equiv.swap (0 : Fin 2) 1) j) j) ∩ kkmSimplex (Fin 2) := by
  refine ⟨Set.mem_iInter.mpr fun j ↦ ?_, fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
    simp [colorfulKKMPosCover] <;> norm_num

/-- Mixed closed/open KKM family on `kkmSimplex (Fin 2)` satisfying all face-covering conditions
whose colorful intersection is empty for every permutation, demonstrating sharpness of the openness
and closedness hypotheses. -/
def colorfulKKMNoTopoCover (_ j : Fin 2) : Set (Fin 2 → ℝ) :=
  if j = 0 then {x | x 0 = 1} else {x | x 0 < 1}

/-- `colorfulKKMNoTopoCover` satisfies every simplicial face-covering condition on `Fin 2`. -/
lemma simplicialFace_subset_colorfulKKMNoTopoCover (i : Fin 2) (I : Set (Fin 2)) :
    simplicialFace (Fin 2) I ⊆ ⋃ j ∈ I, colorfulKKMNoTopoCover i j := by
  intro x hx
  rcases mem_simplicialFace_fin2_cases hx with ⟨h0, h1, -, hx1, hx_sum⟩ | ⟨h0, hx0⟩ | ⟨h1, hx0⟩
  · have hle : x 0 ≤ 1 := by linarith
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Set.mem_iUnion₂.mpr ⟨1, h1, by simp [colorfulKKMNoTopoCover, hlt]⟩
    · exact Set.mem_iUnion₂.mpr ⟨0, h0, by simp [colorfulKKMNoTopoCover, heq]⟩
  · exact Set.mem_iUnion₂.mpr ⟨0, h0, by simp [colorfulKKMNoTopoCover, hx0]⟩
  · exact Set.mem_iUnion₂.mpr ⟨1, h1, by simp [colorfulKKMNoTopoCover, hx0]⟩

/-- The `(0, 0)` set of `colorfulKKMNoTopoCover` is not open in `kkmSimplex (Fin 2)`. -/
lemma not_isOpen_colorfulKKMNoTopoCover_zero :
    ¬ IsOpen (((↑) : kkmSimplex (Fin 2) → Fin 2 → ℝ) ⁻¹' colorfulKKMNoTopoCover 0 0) := by
  intro hopen
  let e₀ : kkmSimplex (Fin 2) :=
    ⟨Pi.single 0 (1 : ℝ), simplicialFace_subset_kkmSimplex (Fin 2) {0}
      (single_mem_simplicialFace (Set.mem_singleton 0))⟩
  have he₀ : e₀ ∈ ((↑) : kkmSimplex (Fin 2) → Fin 2 → ℝ) ⁻¹' colorfulKKMNoTopoCover 0 0 := by
    simp [e₀, colorfulKKMNoTopoCover]
  rcases Metric.isOpen_iff.mp hopen e₀ he₀ with ⟨ε, hε_pos, hball⟩
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_ε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε_pos)
  let xVec : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 - δ else δ
  have hx_mem : xVec ∈ kkmSimplex (Fin 2) := by
    refine ⟨fun j ↦ ?_, by rw [Fin.sum_univ_two]; simp [xVec]⟩
    rcases fin_two_eq_zero_or_one j with rfl | rfl <;> simp [xVec] <;> linarith
  let x : kkmSimplex (Fin 2) := ⟨xVec, hx_mem⟩
  have hdist : dist x e₀ < ε := by
    change dist xVec (Pi.single 0 (1 : ℝ)) < ε
    rw [dist_pi_lt_iff hε_pos]
    intro j
    rcases fin_two_eq_zero_or_one j with rfl | rfl
    · simp [xVec, abs_of_pos hδ_pos, hδ_lt_ε]
    · simp [xVec, abs_of_pos hδ_pos, hδ_lt_ε]
  have hx_in := hball hdist
  simp only [Set.mem_preimage, colorfulKKMNoTopoCover, ↓reduceIte, Set.mem_ofPred_eq,
    x, xVec] at hx_in
  linarith

/-- The `(0, 1)` set of `colorfulKKMNoTopoCover` is not closed in `kkmSimplex (Fin 2)`. -/
lemma not_isClosed_colorfulKKMNoTopoCover_one :
    ¬ IsClosed (((↑) : kkmSimplex (Fin 2) → Fin 2 → ℝ) ⁻¹' colorfulKKMNoTopoCover 0 1) := by
  intro hclosed
  let S : Set (kkmSimplex (Fin 2)) :=
    ((↑) : kkmSimplex (Fin 2) → Fin 2 → ℝ) ⁻¹' colorfulKKMNoTopoCover 0 1
  let e₀ : kkmSimplex (Fin 2) :=
    ⟨Pi.single 0 (1 : ℝ), simplicialFace_subset_kkmSimplex (Fin 2) {0}
      (single_mem_simplicialFace (Set.mem_singleton 0))⟩
  have he₀_cl : e₀ ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε_pos
    let δ : ℝ := min (1 / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε_pos)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_lt_ε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε_pos)
    let xVec : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 - δ else δ
    have hx_mem : xVec ∈ kkmSimplex (Fin 2) := by
      refine ⟨fun j ↦ ?_, by rw [Fin.sum_univ_two]; simp [xVec]⟩
      rcases fin_two_eq_zero_or_one j with rfl | rfl <;> simp [xVec] <;> linarith
    refine ⟨⟨xVec, hx_mem⟩, ?_, ?_⟩
    · simp only [S, Set.mem_preimage, colorfulKKMNoTopoCover, one_ne_zero, ↓reduceIte,
        Set.mem_ofPred_eq, xVec]
      linarith
    · change dist (Pi.single 0 (1 : ℝ)) xVec < ε
      rw [dist_pi_lt_iff hε_pos]
      intro j
      rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
        simp [xVec, abs_of_pos hδ_pos, hδ_lt_ε]
  have he₀_in : e₀ ∈ S := hclosed.closure_subset he₀_cl
  simp only [S, Set.mem_preimage, colorfulKKMNoTopoCover, one_ne_zero, ↓reduceIte,
    Set.mem_ofPred_eq, e₀, Pi.single_eq_same, lt_self_iff_false] at he₀_in

/-- Sharpness witness 1: dropping both openness and closedness allows a full face-covering family
with empty colorful intersection for every permutation `π : Equiv.Perm (Fin 2)`. -/
theorem not_exists_perm_colorfulKKMNoTopoCover :
    ¬ ∃ π : Equiv.Perm (Fin 2),
      ((⋂ j, colorfulKKMNoTopoCover (π j) j) ∩ kkmSimplex (Fin 2)).Nonempty := by
  rintro ⟨π, x, hx_inter, -⟩
  have h0 := Set.mem_iInter.mp hx_inter 0
  have h1 := Set.mem_iInter.mp hx_inter 1
  simp only [colorfulKKMNoTopoCover, ↓reduceIte, one_ne_zero, Set.mem_ofPred_eq] at h0 h1
  linarith

/-- Open family on `kkmSimplex (Fin 2)` satisfying all face-covering conditions for row `0` and all
proper-face covering conditions (`I ≠ Set.univ`) for row `1`, whose colorful intersection is empty
for every permutation. -/
def colorfulKKMNoFullCover (i j : Fin 2) : Set (Fin 2 → ℝ) :=
  if i = 0 then
    if j = 0 then {x | (1 : ℝ) / 3 < x 0} else {x | x 0 < (2 : ℝ) / 3}
  else
    if j = 0 then {x | (3 : ℝ) / 4 < x 0} else {x | x 0 < (1 : ℝ) / 4}

/-- Every set in `colorfulKKMNoFullCover` is open in `kkmSimplex (Fin 2)`. -/
lemma isOpen_colorfulKKMNoFullCover (i j : Fin 2) :
    IsOpen (((↑) : kkmSimplex (Fin 2) → Fin 2 → ℝ) ⁻¹' colorfulKKMNoFullCover i j) := by
  refine IsOpen.preimage continuous_subtypeVal ?_
  fin_cases i <;> fin_cases j <;> simp only [colorfulKKMNoFullCover]
  · exact isOpen_lt continuous_const (continuous_apply 0)
  · exact isOpen_lt (continuous_apply 0) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply 0)
  · exact isOpen_lt (continuous_apply 0) continuous_const

/-- Row `0` of `colorfulKKMNoFullCover` satisfies all simplicial face-covering conditions on
`Fin 2`. -/
lemma simplicialFace_subset_colorfulKKMNoFullCover_zero (I : Set (Fin 2)) :
    simplicialFace (Fin 2) I ⊆ ⋃ j ∈ I, colorfulKKMNoFullCover 0 j := by
  intro x hx
  rcases mem_simplicialFace_fin2_cases hx with ⟨h0, h1, -, -, -⟩ | ⟨h0, hx0⟩ | ⟨h1, hx0⟩
  · by_cases hlt : (1 : ℝ) / 3 < x 0
    · exact Set.mem_iUnion₂.mpr ⟨0, h0, by simpa [colorfulKKMNoFullCover] using hlt⟩
    · refine Set.mem_iUnion₂.mpr ⟨1, h1, ?_⟩
      simp only [colorfulKKMNoFullCover, ↓reduceIte, one_ne_zero, Set.mem_ofPred_eq]
      linarith
  · exact Set.mem_iUnion₂.mpr ⟨0, h0, by simp [colorfulKKMNoFullCover, hx0]; norm_num⟩
  · exact Set.mem_iUnion₂.mpr ⟨1, h1, by simp [colorfulKKMNoFullCover, hx0]⟩

/-- Both rows of `colorfulKKMNoFullCover` cover every proper simplicial face (`I ≠ Set.univ`) on
`Fin 2`. -/
lemma simplicialFace_subset_colorfulKKMNoFullCover_ne_univ (i : Fin 2) {I : Set (Fin 2)}
    (hI : I ≠ Set.univ) :
    simplicialFace (Fin 2) I ⊆ ⋃ j ∈ I, colorfulKKMNoFullCover i j := by
  intro x hx
  rcases mem_simplicialFace_fin2_cases hx with ⟨h0, h1, -, -, -⟩ | ⟨h0, hx0⟩ | ⟨h1, hx0⟩
  · exfalso
    apply hI
    ext k
    fin_cases k <;> simp [h0, h1]
  · refine Set.mem_iUnion₂.mpr ⟨0, h0, ?_⟩
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      simp [colorfulKKMNoFullCover, hx0] <;> norm_num
  · refine Set.mem_iUnion₂.mpr ⟨1, h1, ?_⟩
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
      simp [colorfulKKMNoFullCover, hx0]

/-- Row `1` of `colorfulKKMNoFullCover` fails the full-simplex cover condition (`I = Set.univ`),
witnessed by the midpoint `(1/2, 1/2)`. -/
lemma not_simplicialFace_univ_subset_colorfulKKMNoFullCover_one :
    ¬ (simplicialFace (Fin 2) Set.univ ⊆ ⋃ j ∈ Set.univ, colorfulKKMNoFullCover 1 j) := by
  intro hsub
  let m : Fin 2 → ℝ := fun _ ↦ (1 : ℝ) / 2
  have hm_face : m ∈ simplicialFace (Fin 2) Set.univ := by
    rw [simplicialFace_univ]
    exact ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  rcases Set.mem_iUnion₂.mp (hsub hm_face) with ⟨j, -, hj⟩
  rcases fin_two_eq_zero_or_one j with rfl | rfl <;>
    simp only [colorfulKKMNoFullCover, one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, m] at hj <;>
    norm_num at hj

/-- Sharpness witness 2: dropping only the full-simplex cover condition (`I = Set.univ`) for row
`1` allows an open family covering all proper faces with empty colorful intersection for every
permutation `π : Equiv.Perm (Fin 2)`. -/
theorem not_exists_perm_colorfulKKMNoFullCover :
    ¬ ∃ π : Equiv.Perm (Fin 2),
      ((⋂ j, colorfulKKMNoFullCover (π j) j) ∩ kkmSimplex (Fin 2)).Nonempty := by
  rintro ⟨π, x, hx_inter, -⟩
  have h0 := Set.mem_iInter.mp hx_inter 0
  have h1 := Set.mem_iInter.mp hx_inter 1
  have hπ_ne : π 0 ≠ π 1 := π.injective.ne (by decide)
  rcases fin_two_eq_zero_or_one (π 0) with h0_eq | h0_eq <;>
      rcases fin_two_eq_zero_or_one (π 1) with h1_eq | h1_eq
  · exact absurd (h0_eq.trans h1_eq.symm) hπ_ne
  · simp only [h0_eq, h1_eq, colorfulKKMNoFullCover, ↓reduceIte, one_ne_zero,
      Set.mem_ofPred_eq] at h0 h1
    linarith
  · simp only [h0_eq, h1_eq, colorfulKKMNoFullCover, ↓reduceIte, one_ne_zero,
      Set.mem_ofPred_eq] at h0 h1
    linarith
  · exact absurd (h0_eq.trans h1_eq.symm) hπ_ne

end ColorfulKKMWitnesses
