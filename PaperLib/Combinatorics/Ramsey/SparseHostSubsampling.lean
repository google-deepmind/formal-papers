module

public import PaperLib.Combinatorics.HypergraphRegularity.SparseRegularityKlr

/-!
# Bernoulli Conditioning, Weighted Chernoff Bounds, and Sparse Right-Subsampling

Product-weight conditioning identities, `[0, 1]`-weighted multiplicative Chernoff bounds,
disjoint-bundle moment generating functions, and probabilistic right-subsampling of sparse-density
and sparse-regularity pairs in upper-uniform host graphs.

## Main declarations

- `PaperLib.Finset.sum_union_bernoulliWeight_le`,
  `PaperLib.Finset.sum_biUnion_bernoulliWeight_le`,
  `PaperLib.Finset.exists_mem_powerset_notMem_of_sum_lt`.
- `PaperLib.Finset.bernoulliWeight_weighted_sum_approx`,
  `PaperLib.Finset.sum_bernoulliWeight_prod_disjoint_bundles`,
  `PaperLib.Finset.sum_bernoulliWeight_conditioned_stars`.
- `PaperLib.Nat.choose_mul_pow_le`.
- `PaperLib.SimpleGraph.IsGoodSparsePair`, `PaperLib.SimpleGraph.isGoodSparsePair_iff`,
  `PaperLib.SimpleGraph.isGoodSparsePair_comm`, `PaperLib.SimpleGraph.isGoodSparsePair_mono`.
- `PaperLib.SimpleGraph.sum_deg_eq_card_interedges`,
  `PaperLib.SimpleGraph.bernoulliWeight_sparseDensity_approx`,
  `PaperLib.SimpleGraph.exists_right_subsample`.

## References

* Yaping Mao, *The Erdős-Faudree Problems and the Isolate-Free Core*, arXiv:2604.16012 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Finset

attribute [local instance] Classical.propDecidable

namespace PaperLib

/-! ### 1. Bernoulli Conditioning, Weighted Chernoff Bounds, and Disjoint-Bundle MGFs -/

section BernoulliHelpers

/-- Finite union subadditivity for `Finset.bernoulliWeight`. -/
lemma Finset.sum_union_bernoulliWeight_le {α : Type*} [DecidableEq α] {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (V : Finset α) (s₁ s₂ : Finset (Finset α)) :
    ∑ A ∈ s₁ ∪ s₂, _root_.Finset.bernoulliWeight p V A ≤
      ∑ A ∈ s₁, _root_.Finset.bernoulliWeight p V A +
        ∑ A ∈ s₂, _root_.Finset.bernoulliWeight p V A := by
  linarith [sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := _root_.Finset.bernoulliWeight p V),
    sum_nonneg fun A (_ : A ∈ s₁ ∩ s₂) ↦ _root_.Finset.bernoulliWeight_nonneg hp₀ hp₁ V A]

/-- Indexed union bound (`biUnion`) for `Finset.bernoulliWeight`. -/
lemma Finset.sum_biUnion_bernoulliWeight_le {ι α : Type*} [DecidableEq α]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (V : Finset α)
    (I : Finset ι) (g : ι → Finset (Finset α)) :
    ∑ A ∈ I.biUnion g, _root_.Finset.bernoulliWeight p V A ≤
      ∑ i ∈ I, ∑ A ∈ g i, _root_.Finset.bernoulliWeight p V A := by
  classical
  induction I using _root_.Finset.induction with
  | empty => simp
  | insert i₀ J hi₀ ih =>
    rw [biUnion_insert, sum_insert hi₀]
    linarith [Finset.sum_union_bernoulliWeight_le hp₀ hp₁ V (g i₀) (J.biUnion g)]

/-- Probabilistic existence of a subset avoiding a bad event of total `bernoulliWeight` `< 1`. -/
lemma Finset.exists_mem_powerset_notMem_of_sum_lt {α : Type*} [DecidableEq α]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {V : Finset α} {Bad : Finset (Finset α)}
    (hBad : Bad ⊆ V.powerset) (hlt : ∑ A ∈ Bad, _root_.Finset.bernoulliWeight p V A < 1) :
    ∃ A ∈ V.powerset, A ∉ Bad := by
  have hsum : ∑ A ∈ V.powerset,
      _root_.Finset.bernoulliWeight p V A * (if A ∈ Bad then (1 : ℝ) else 0) < 1 := by
    simpa only [mul_boole, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hBad] using hlt
  obtain ⟨A, hAp, hind⟩ :=
    _root_.Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ V hsum
  exact ⟨A, hAp, fun hm ↦ lt_irrefl (1 : ℝ) (by rwa [ite_eq_left hm] at hind)⟩

private lemma bernoulliWeight_union_disjoint {α : Type*} [DecidableEq α] (p : ℝ)
    {F₁ F₂ A₁ A₂ : Finset α} (hdF : Disjoint F₁ F₂) (hA₁ : A₁ ⊆ F₁) (hA₂ : A₂ ⊆ F₂) :
    _root_.Finset.bernoulliWeight p (F₁ ∪ F₂) (A₁ ∪ A₂) =
      _root_.Finset.bernoulliWeight p F₁ A₁ * _root_.Finset.bernoulliWeight p F₂ A₂ := by
  have hsdiff : (F₁ ∪ F₂) \ (A₁ ∪ A₂) = (F₁ \ A₁) ∪ (F₂ \ A₂) := by
    ext x
    simp only [mem_sdiff, mem_union]
    have hne : ¬ (x ∈ F₁ ∧ x ∈ F₂) :=
      fun ⟨hx₁, hx₂⟩ ↦ _root_.Finset.disjoint_left.mp hdF hx₁ hx₂
    grind
  rw [_root_.Finset.bernoulliWeight_def, _root_.Finset.bernoulliWeight_def,
    _root_.Finset.bernoulliWeight_def, hsdiff,
    card_union_of_disjoint (Disjoint.mono hA₁ hA₂ hdF),
    card_union_of_disjoint (Disjoint.mono sdiff_subset sdiff_subset hdF), pow_add, pow_add]
  ring

private lemma sum_bernoulliWeight_split {α : Type*} [DecidableEq α] {U W : Finset α}
    (hWU : W ⊆ U) (p : ℝ) (f : Finset α → ℝ) :
    ∑ X ∈ U.powerset, _root_.Finset.bernoulliWeight p U X * f X =
      ∑ A ∈ W.powerset, _root_.Finset.bernoulliWeight p W A *
        ∑ B ∈ (U \ W).powerset, _root_.Finset.bernoulliWeight p (U \ W) B * f (A ∪ B) := by
  simp_rw [mul_sum, ← sum_product', ← mul_assoc]
  refine sum_bij (fun X _ ↦ (X ∩ W, X \ W))
    (fun X hX ↦ mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hX) Subset.rfl)⟩)
    (fun X₁ _ X₂ _ hEq ↦ by
      rw [← sdiff_union_inter X₁ W, (Prod.mk.inj hEq).1, (Prod.mk.inj hEq).2, sdiff_union_inter])
    (fun ⟨A, B⟩ hAB ↦ by
      have hA : A ⊆ W := mem_powerset.mp (mem_product.mp hAB).1
      have hB : B ⊆ U \ W := mem_powerset.mp (mem_product.mp hAB).2
      have hdBW : Disjoint B W := Disjoint.mono_left hB sdiff_disjoint
      refine ⟨A ∪ B, mem_powerset.mpr (union_subset (hA.trans hWU) (hB.trans sdiff_subset)),
        Prod.ext ?_ ?_⟩
      · rw [union_inter_distrib_right, inter_eq_left.mpr hA,
          disjoint_iff_inter_eq_empty.mp hdBW, union_empty]
      · rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hA, empty_union,
          sdiff_eq_self_of_disjoint hdBW])
    (fun X hX ↦ by
      have hunion : (X ∩ W) ∪ (X \ W) = X := by rw [union_comm, sdiff_union_inter]
      have hw : _root_.Finset.bernoulliWeight p U X =
          _root_.Finset.bernoulliWeight p W (X ∩ W) *
            _root_.Finset.bernoulliWeight p (U \ W) (X \ W) := by
        nth_rw 1 [← union_sdiff_of_subset hWU, ← hunion]
        exact bernoulliWeight_union_disjoint p disjoint_sdiff_self_right inter_subset_right
          (sdiff_subset_sdiff (mem_powerset.mp hX) Subset.rfl)
      rw [hw, hunion])

private lemma sum_bernoulliWeight_prod_disjoint {ι α : Type*} [DecidableEq α]
    (p : ℝ) (I : Finset ι) (S : ι → Finset α) (f : ι → Finset α → ℝ)
    (hdisj : (I : Set ι).PairwiseDisjoint S) :
    ∀ {V : Finset α}, (∀ i ∈ I, S i ⊆ V) →
      ∑ A ∈ V.powerset, _root_.Finset.bernoulliWeight p V A * (∏ i ∈ I, f i (A ∩ S i)) =
        ∏ i ∈ I, ∑ B ∈ (S i).powerset, _root_.Finset.bernoulliWeight p (S i) B * f i B := by
  classical
  induction I using _root_.Finset.induction with
  | empty =>
    intro V _
    simp [_root_.Finset.sum_bernoulliWeight_powerset]
  | insert i₀ J hi₀ ih =>
    intro V hSV
    have hSi₀ : S i₀ ⊆ V := hSV i₀ (mem_insert_self i₀ J)
    have hSJ : ∀ j ∈ J, S j ⊆ V \ S i₀ := fun j hj ↦
      subset_sdiff.mpr ⟨hSV j (mem_insert_of_mem hj),
        hdisj (mem_insert_of_mem hj) (mem_insert_self i₀ J) (fun hEq ↦ hi₀ (hEq ▸ hj))⟩
    rw [sum_bernoulliWeight_split hSi₀ p, prod_insert hi₀, sum_mul]
    refine sum_congr rfl fun A₁ hA₁ ↦ ?_
    have hA₁_sub : A₁ ⊆ S i₀ := mem_powerset.mp hA₁
    have hrew : ∀ A₂ ∈ (V \ S i₀).powerset,
        _root_.Finset.bernoulliWeight p (V \ S i₀) A₂ *
            (∏ i ∈ insert i₀ J, f i ((A₁ ∪ A₂) ∩ S i)) =
          f i₀ A₁ * (_root_.Finset.bernoulliWeight p (V \ S i₀) A₂ *
            ∏ j ∈ J, f j (A₂ ∩ S j)) := by
      intro A₂ hA₂
      have hi₀_eq : (A₁ ∪ A₂) ∩ S i₀ = A₁ := by
        rw [union_inter_distrib_right, inter_eq_left.mpr hA₁_sub,
          disjoint_iff_inter_eq_empty.mp
            (Disjoint.mono_left (mem_powerset.mp hA₂) sdiff_disjoint),
          union_empty]
      have hj_eq : ∀ j ∈ J, (A₁ ∪ A₂) ∩ S j = A₂ ∩ S j := fun j hj ↦ by
        rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp
          (Disjoint.mono_left hA₁_sub
            (Disjoint.mono_right (hSJ j hj) disjoint_sdiff_self_right)),
          empty_union]
      rw [prod_insert hi₀, hi₀_eq, prod_congr rfl fun j hj ↦ by rw [hj_eq j hj]]
      ring
    rw [sum_congr rfl hrew, ← mul_sum,
      ih (hdisj.subset (coe_subset.mpr (subset_insert i₀ J))) hSJ, mul_assoc]

private lemma sum_bernoulliWeight_prod_inter {α : Type*} [DecidableEq α]
    (p : ℝ) (V S : Finset α) (g : α → ℝ) :
    ∑ A ∈ V.powerset, _root_.Finset.bernoulliWeight p V A * (∏ x ∈ S ∩ A, g x) =
      ∏ x ∈ V ∩ S, (1 - p + p * g x) := by
  have hdisj : ((V ∩ S : Finset α) : Set α).PairwiseDisjoint (fun x : α ↦ ({x} : Finset α)) :=
    fun _ _ _ _ hne ↦ disjoint_singleton.mpr hne
  have hSV : ∀ x ∈ V ∩ S, ({x} : Finset α) ⊆ V :=
    fun _ hx ↦ singleton_subset_iff.mpr (mem_inter.mp hx).1
  have hlhs : ∀ A ∈ V.powerset, ∏ x ∈ S ∩ A, g x =
      ∏ x ∈ V ∩ S, (if x ∈ A ∩ {x} then g x else 1) := fun A hA ↦ by
    have hsub : S ∩ A = (V ∩ S).filter (fun x ↦ x ∈ A ∩ {x}) := by
      ext x
      simp only [mem_inter, mem_filter, mem_singleton, and_true]
      exact ⟨fun ⟨hxS, hxA⟩ ↦ ⟨⟨mem_powerset.mp hA hxA, hxS⟩, hxA⟩,
        fun ⟨⟨_, hxS⟩, hxA⟩ ↦ ⟨hxS, hxA⟩⟩
    rw [hsub, prod_filter]
  rw [sum_congr rfl fun A hA ↦ by rw [hlhs A hA],
    sum_bernoulliWeight_prod_disjoint p (V ∩ S) (fun x ↦ {x})
      (fun x X ↦ if x ∈ X then g x else 1) hdisj hSV]
  refine prod_congr rfl fun x _ ↦ ?_
  have hps : ({x} : Finset α).powerset = {∅, {x}} := by
    ext B
    simp [subset_singleton_iff]
  rw [hps, sum_pair (singleton_nonempty x).ne_empty.symm,
    _root_.Finset.bernoulliWeight_empty_right, _root_.Finset.bernoulliWeight_self, card_singleton,
    pow_one, pow_one, ite_eq_right (notMem_empty x), ite_eq_left (mem_singleton_self x)]
  ring

private lemma exp_le_one_add_add_two_sq {z : ℝ} (hz₁ : z ≤ 1 / 2) :
    Real.exp z ≤ 1 + z + 2 * z ^ 2 := by
  have hpos : 0 < 1 - z := by linarith
  have hinv : Real.exp z ≤ (1 - z)⁻¹ := by
    have h := inv_anti₀ hpos (show 1 - z ≤ Real.exp (-z) by linarith [Real.add_one_le_exp (-z)])
    rwa [← Real.exp_neg, neg_neg] at h
  have hprod : 1 ≤ (1 - z) * (1 + z + 2 * z ^ 2) := by
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 - 2 * z by linarith)]
  exact hinv.trans ((mul_one (1 - z)⁻¹).symm.trans_le
    ((mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel_left₀ hpos.ne' _)))

private lemma bernoulliWeight_signed_tail {α : Type*} [DecidableEq α]
    {V S : Finset α} (hSV : S ⊆ V) {w : α → ℝ}
    (hw₀ : ∀ x ∈ S, 0 ≤ w x) (hw₁ : ∀ x ∈ S, w x ≤ 1)
    {p δ m ξ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hξ : ξ ^ 2 = 1) (hm : p * (#S : ℝ) ≤ m) :
    ∑ A ∈ V.powerset.filter
          (fun A ↦ δ * m ≤ ξ * ((∑ x ∈ S ∩ A, w x) - p * (∑ x ∈ S, w x))),
        _root_.Finset.bernoulliWeight p V A ≤
      Real.exp (-(δ ^ 2 / 8) * m) := by
  let t : ℝ := δ / 4
  let μ : ℝ := p * ∑ x ∈ S, w x
  have ht₀ : 0 < t := by positivity
  have ht_le : t ≤ 1 / 4 := by
    dsimp only [t]
    linarith
  have hξ_hi : ξ ≤ 1 := by nlinarith
  have hmarkov : Real.exp (t * (ξ * μ + δ * m)) *
      ∑ A ∈ V.powerset.filter (fun A ↦ δ * m ≤ ξ * ((∑ x ∈ S ∩ A, w x) - μ)),
        _root_.Finset.bernoulliWeight p V A ≤
      ∑ A ∈ V.powerset,
        _root_.Finset.bernoulliWeight p V A * (∏ x ∈ S ∩ A, Real.exp (t * ξ * w x)) := by
    rw [mul_sum]
    refine (sum_le_sum fun A hA ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun A _ _ ↦ mul_nonneg (_root_.Finset.bernoulliWeight_nonneg hp₀ hp₁ V A)
        (prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    rw [← Real.exp_sum, ← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (_root_.Finset.bernoulliWeight_nonneg hp₀ hp₁ V A)
    have h1 := mul_le_mul_of_nonneg_left (mem_filter.mp hA).2 ht₀.le
    linarith
  rw [sum_bernoulliWeight_prod_inter, inter_eq_right.mpr hSV] at hmarkov
  have hprod_le : ∏ x ∈ S, (1 - p + p * Real.exp (t * ξ * w x)) ≤
      Real.exp (t * ξ * μ + 2 * t ^ 2 * m) := by
    have hp_sub : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
    calc ∏ x ∈ S, (1 - p + p * Real.exp (t * ξ * w x))
        ≤ ∏ x ∈ S, Real.exp (t * ξ * p * w x + 2 * t ^ 2 * p) := by
          gcongr with x hx
          have hwx0 := hw₀ x hx
          have hwx1 := hw₁ x hx
          have hξw : ξ * w x ≤ 1 := by nlinarith
          have hexp := exp_le_one_add_add_two_sq
            (show t * ξ * w x ≤ 1 / 2 by nlinarith [mul_le_mul_of_nonneg_left hξw ht₀.le])
          have hsq : (t * ξ * w x) ^ 2 ≤ t ^ 2 := by
            calc (t * ξ * w x) ^ 2 = t ^ 2 * ξ ^ 2 * (w x) ^ 2 := by ring
              _ = t ^ 2 * (w x) ^ 2 := by rw [hξ, mul_one]
              _ ≤ t ^ 2 := (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)).trans_eq
                  (mul_one _)
          have hexp2 : Real.exp (t * ξ * w x) ≤ 1 + t * ξ * w x + 2 * t ^ 2 := by linarith
          linarith [mul_le_mul_of_nonneg_left hexp2 hp₀,
            Real.add_one_le_exp (t * ξ * p * w x + 2 * t ^ 2 * p)]
      _ = Real.exp (∑ x ∈ S, (t * ξ * p * w x + 2 * t ^ 2 * p)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (t * ξ * μ + 2 * t ^ 2 * m) := by
          apply Real.exp_le_exp.mpr
          rw [sum_add_distrib, sum_const, nsmul_eq_mul,
            show ∑ x ∈ S, t * ξ * p * w x = t * ξ * μ by
              dsimp only [μ]
              rw [← mul_assoc, mul_sum]]
          linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * t ^ 2)]
  have hmul := mul_le_mul_of_nonneg_left (hmarkov.trans hprod_le)
    (Real.exp_pos (-(t * (ξ * μ + δ * m)))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
  have ht_eq : -(t * (ξ * μ + δ * m)) + (t * ξ * μ + 2 * t ^ 2 * m) = -(δ ^ 2 / 8) * m := by
    dsimp only [t]
    ring
  rwa [ht_eq] at hmul

/-- Two-sided `[0, 1]`-weighted multiplicative Chernoff bound under `Finset.bernoulliWeight`. -/
lemma Finset.bernoulliWeight_weighted_sum_approx {α : Type*} [DecidableEq α]
    {V S : Finset α} (hSV : S ⊆ V) {w : α → ℝ}
    (hw₀ : ∀ x ∈ S, 0 ≤ w x) (hw₁ : ∀ x ∈ S, w x ≤ 1)
    {p δ m : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hm : p * (#S : ℝ) ≤ m) :
    ∑ A ∈ V.powerset.filter
          (fun A ↦ δ * m < |(∑ x ∈ S ∩ A, w x) - p * (∑ x ∈ S, w x)|),
        _root_.Finset.bernoulliWeight p V A ≤
      2 * Real.exp (-(δ ^ 2 / 8) * m) := by
  let diff : Finset α → ℝ := fun A ↦ (∑ x ∈ S ∩ A, w x) - p * (∑ x ∈ S, w x)
  have hsub : V.powerset.filter (fun A ↦ δ * m < |diff A|) ⊆
      V.powerset.filter (fun A ↦ δ * m ≤ 1 * diff A) ∪
        V.powerset.filter (fun A ↦ δ * m ≤ (-1 : ℝ) * diff A) := fun A hA ↦ by
    rcases mem_filter.mp hA with ⟨hAp, habs⟩
    rcases lt_abs.mp habs with hhi | hlo
    · exact mem_union_left _ (mem_filter.mpr ⟨hAp, by linarith⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hAp, by linarith⟩)
  exact ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
    _root_.Finset.bernoulliWeight_nonneg hp₀ hp₁ V _).trans
      (Finset.sum_union_bernoulliWeight_le hp₀ hp₁ V _ _)).trans
    (by linarith [bernoulliWeight_signed_tail hSV hw₀ hw₁ hp₀ hp₁ hδ₀ hδ₁ (ξ := 1) (by norm_num) hm,
      bernoulliWeight_signed_tail hSV hw₀ hw₁ hp₀ hp₁ hδ₀ hδ₁ (ξ := -1) (by norm_num) hm])

/-- Product generating function for indicators of pairwise disjoint bundles. -/
lemma Finset.sum_bernoulliWeight_prod_disjoint_bundles {ι α : Type*} [DecidableEq α]
    (p c : ℝ) (I : Finset ι) (B : ι → Finset α) (hdisj : (I : Set ι).PairwiseDisjoint B)
    {V : Finset α} (hBV : ∀ i ∈ I, B i ⊆ V) :
    ∑ A ∈ V.powerset, _root_.Finset.bernoulliWeight p V A * (∏ i ∈ I, if B i ⊆ A then c else 1) =
      ∏ i ∈ I, (1 + (c - 1) * p ^ #(B i)) := by
  have hlhs : ∀ A ∈ V.powerset, (∏ i ∈ I, if B i ⊆ A then c else 1) =
      ∏ i ∈ I, (if A ∩ B i = B i then c else 1) :=
    fun _ _ ↦ prod_congr rfl fun _ _ ↦ if_congr inter_eq_right.symm rfl rfl
  rw [sum_congr rfl fun A hA ↦ by rw [hlhs A hA],
    sum_bernoulliWeight_prod_disjoint p I B (fun i X ↦ if X = B i then c else 1) hdisj hBV]
  refine prod_congr rfl fun i _ ↦ ?_
  have hsplit : ∑ X ∈ (B i).powerset, _root_.Finset.bernoulliWeight p (B i) X *
        (if X = B i then c else 1) =
      ∑ X ∈ (B i).powerset, _root_.Finset.bernoulliWeight p (B i) X +
        ∑ X ∈ (B i).powerset,
          if X = B i then _root_.Finset.bernoulliWeight p (B i) X * (c - 1) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun _ _ ↦ ?_
    split_ifs
    · ring
    · ring
  rw [hsplit, _root_.Finset.sum_bernoulliWeight_powerset, sum_ite_eq' (B i).powerset (B i),
    ite_eq_left (mem_powerset_self (B i)), _root_.Finset.bernoulliWeight_self]
  ring

/-- Conditional independence bound for disjoint star events outside a conditioned set `S₀`. -/
lemma Finset.sum_bernoulliWeight_conditioned_stars {ι α : Type*} [DecidableEq α]
    {V S₀ : Finset α} (hS₀ : S₀ ⊆ V) {E₀ : Finset α} (hE₀ : E₀ ⊆ S₀)
    {p b : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (Z₀ : Finset ι) (S : ι → Finset α) (P : ι → Finset α → Prop)
    (hSV : ∀ z ∈ Z₀, S z ⊆ V \ S₀) (hdisj : (Z₀ : Set ι).PairwiseDisjoint S)
    (hprob : ∀ z ∈ Z₀,
      ∑ B ∈ (S z).powerset.filter (P z), _root_.Finset.bernoulliWeight p (S z) B ≤ b) :
    ∑ A ∈ V.powerset.filter (fun A ↦ A ∩ S₀ = E₀ ∧ ∀ z ∈ Z₀, P z (A ∩ S z)),
        _root_.Finset.bernoulliWeight p V A ≤
      _root_.Finset.bernoulliWeight p S₀ E₀ * b ^ #Z₀ := by
  classical
  have hrew : ∑ A ∈ V.powerset.filter (fun A ↦ A ∩ S₀ = E₀ ∧ ∀ z ∈ Z₀, P z (A ∩ S z)),
      _root_.Finset.bernoulliWeight p V A =
    ∑ A ∈ V.powerset, _root_.Finset.bernoulliWeight p V A *
      (if A ∩ S₀ = E₀ ∧ ∀ z ∈ Z₀, P z (A ∩ S z) then 1 else 0) := by
    simp only [mul_boole, sum_filter]
  rw [hrew, sum_bernoulliWeight_split hS₀ p, sum_eq_single E₀]
  · refine mul_le_mul_of_nonneg_left ?_ (_root_.Finset.bernoulliWeight_nonneg hp₀ hp₁ S₀ E₀)
    have hinner : ∑ C ∈ (V \ S₀).powerset, _root_.Finset.bernoulliWeight p (V \ S₀) C *
          (if (E₀ ∪ C) ∩ S₀ = E₀ ∧ ∀ z ∈ Z₀, P z ((E₀ ∪ C) ∩ S z) then 1 else 0) =
        ∑ C ∈ (V \ S₀).powerset, _root_.Finset.bernoulliWeight p (V \ S₀) C *
          ∏ z ∈ Z₀, (if P z (C ∩ S z) then (1 : ℝ) else 0) := by
      refine sum_congr rfl fun C hC ↦ ?_
      have hE₀_eq : (E₀ ∪ C) ∩ S₀ = E₀ := by
        rw [union_inter_distrib_right, inter_eq_left.mpr hE₀, disjoint_iff_inter_eq_empty.mp
          (Disjoint.mono_left (mem_powerset.mp hC) sdiff_disjoint), union_empty]
      have hz_eq : ∀ z ∈ Z₀, (E₀ ∪ C) ∩ S z = C ∩ S z := fun z hz ↦ by
        rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp
          (Disjoint.mono_left hE₀ (Disjoint.mono_right (hSV z hz) disjoint_sdiff_self_right)),
          empty_union]
      have hiff : ((E₀ ∪ C) ∩ S₀ = E₀ ∧ ∀ z ∈ Z₀, P z ((E₀ ∪ C) ∩ S z)) ↔
          ∀ z ∈ Z₀, P z (C ∩ S z) := by
        simp only [hE₀_eq, true_and]
        exact forall₂_congr fun z hz ↦ by rw [hz_eq z hz]
      rw [if_congr hiff rfl rfl, prod_boole]
    rw [hinner, sum_bernoulliWeight_prod_disjoint p Z₀ S
      (fun z X ↦ if P z X then (1 : ℝ) else 0) hdisj hSV]
    have hprod_eq : (∏ i ∈ Z₀, ∑ B ∈ (S i).powerset,
          _root_.Finset.bernoulliWeight p (S i) B * (if P i B then (1 : ℝ) else 0)) =
        ∏ i ∈ Z₀,
          ∑ B ∈ (S i).powerset.filter (P i), _root_.Finset.bernoulliWeight p (S i) B :=
      prod_congr rfl fun i _ ↦ by
        rw [sum_congr rfl fun B _ ↦ mul_boole (P i B) _, ← sum_filter]
    rw [hprod_eq]
    calc (∏ i ∈ Z₀,
            ∑ B ∈ (S i).powerset.filter (P i), _root_.Finset.bernoulliWeight p (S i) B)
        ≤ ∏ _i ∈ Z₀, b := by
          gcongr with z hz
          · exact fun z _ ↦
              sum_nonneg fun B _ ↦ _root_.Finset.bernoulliWeight_nonneg hp₀ hp₁ (S z) B
          · exact hprob z hz
      _ = b ^ #Z₀ := prod_const b
  · intro B hB hne
    refine mul_eq_zero.mpr (Or.inr (sum_eq_zero fun C hC ↦ ?_))
    have hB_eq : (B ∪ C) ∩ S₀ = B := by
      rw [union_inter_distrib_right, inter_eq_left.mpr (mem_powerset.mp hB),
        disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left (mem_powerset.mp hC) sdiff_disjoint),
        union_empty]
    rw [hB_eq, ite_eq_right (fun h ↦ hne h.1), mul_zero]
  · exact fun hnot ↦ absurd (mem_powerset.mpr hE₀) hnot

/-- Binomial-times-power upper bound `(m.choose q) * p ^ q ≤ (e * p * m / q) ^ q`. -/
lemma Nat.choose_mul_pow_le {m q : ℕ} (hq : 1 ≤ q) {p : ℝ} (hp₀ : 0 ≤ p) :
    (m.choose q : ℝ) * p ^ q ≤ (Real.exp 1 * p * (m : ℝ) / (q : ℝ)) ^ q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := _root_.Nat.cast_pos.mpr hq
  have hfac_pos : (0 : ℝ) < (q.factorial : ℝ) :=
    _root_.Nat.cast_pos.mpr (_root_.Nat.factorial_pos q)
  have hchoose : (m.choose q : ℝ) ≤ (m : ℝ) ^ q / (q.factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_comm]
    exact_mod_cast
      (_root_.Nat.descFactorial_eq_factorial_mul_choose m q ▸ _root_.Nat.descFactorial_le_pow m q)
  have hinv_fac : ((q.factorial : ℝ))⁻¹ ≤ (Real.exp 1 / (q : ℝ)) ^ q := by
    rw [div_pow, le_div_iff₀ (pow_pos hq_pos q), inv_mul_eq_div]
    exact (Real.pow_div_factorial_le_exp (q : ℝ) hq_pos.le q).trans_eq
      (by rw [← Real.exp_natCast_mul, mul_one])
  calc (m.choose q : ℝ) * p ^ q
      ≤ ((m : ℝ) ^ q / (q.factorial : ℝ)) * p ^ q :=
        mul_le_mul_of_nonneg_right hchoose (pow_nonneg hp₀ q)
    _ = ((m : ℝ) * p) ^ q * ((q.factorial : ℝ))⁻¹ := by
        rw [mul_pow, div_eq_mul_inv]
        ring
    _ ≤ ((m : ℝ) * p) ^ q * (Real.exp 1 / (q : ℝ)) ^ q :=
        mul_le_mul_of_nonneg_left hinv_fac
          (pow_nonneg (mul_nonneg (_root_.Nat.cast_nonneg m) hp₀) q)
    _ = (Real.exp 1 * p * (m : ℝ) / (q : ℝ)) ^ q := by
        rw [← mul_pow]
        congr 1
        ring

end BernoulliHelpers

/-! ### 2. Good Sparse Pairs and Sparse Right-Subsampling -/

section RightSubsampling

/-- Combined `(γ, p)`-sparse regularity and lower sparse-density `d₀ - γ` predicate. -/
@[expose] def SimpleGraph.IsGoodSparsePair {V : Type*} (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (γ d₀ p : ℝ) (U W : Finset V) : Prop :=
  G.IsSparseRegular γ p U W ∧ d₀ - γ ≤ G.sparseDensity p U W

/-- Equivalence characterization of `PaperLib.SimpleGraph.IsGoodSparsePair`. -/
lemma SimpleGraph.isGoodSparsePair_iff {V : Type*} {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    {γ d₀ p : ℝ} {U W : Finset V} :
    SimpleGraph.IsGoodSparsePair G γ d₀ p U W ↔
      G.IsSparseRegular γ p U W ∧ d₀ - γ ≤ G.sparseDensity p U W := Iff.rfl

/-- Symmetry of `PaperLib.SimpleGraph.IsGoodSparsePair` in `(U, W)`. -/
lemma SimpleGraph.isGoodSparsePair_comm {V : Type*} (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (γ d₀ p : ℝ) (U W : Finset V) :
    SimpleGraph.IsGoodSparsePair G γ d₀ p U W ↔ SimpleGraph.IsGoodSparsePair G γ d₀ p W U :=
  and_congr (G.isSparseRegular_comm γ p U W) (by rw [G.sparseDensity_comm p U W])

/-- Monotonicity of `PaperLib.SimpleGraph.IsGoodSparsePair` in the tolerance `γ`. -/
lemma SimpleGraph.isGoodSparsePair_mono {V : Type*} {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    {γ₁ γ₂ d₀ p : ℝ} {U W : Finset V}
    (h : SimpleGraph.IsGoodSparsePair G γ₁ d₀ p U W) (hγ : γ₁ ≤ γ₂) :
    SimpleGraph.IsGoodSparsePair G γ₂ d₀ p U W :=
  ⟨h.1.mono_eps hγ, by linarith [h.2]⟩

example :
    SimpleGraph.IsGoodSparsePair (⊤ : _root_.SimpleGraph (Fin 4)) (3 / 4) (1 / 2) 1 {0} {1} := by
  have hint : (⊤ : _root_.SimpleGraph (Fin 4)).interedges {0} {1} = {(0, 1)} := by
    ext ⟨x, y⟩
    simp only [_root_.SimpleGraph.mem_interedges_iff, _root_.SimpleGraph.top_adj,
      mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, by
      rw [hx, hy]
      decide⟩⟩
  have hd : (⊤ : _root_.SimpleGraph (Fin 4)).sparseDensity 1 {0} {1} = 1 := by
    rw [(⊤ : _root_.SimpleGraph (Fin 4)).sparseDensity_def, _root_.SimpleGraph.edgeDensity_def,
      hint]
    norm_num
  refine ⟨_root_.SimpleGraph.isSparseRegular_iff.mpr fun X' hX' Y' hY' hcX hcY ↦ ?_, by linarith⟩
  have hXeq : X' = {0} := by
    rcases subset_singleton_iff.mp hX' with rfl | rfl
    · simp at hcX
      linarith
    · rfl
  have hYeq : Y' = {1} := by
    rcases subset_singleton_iff.mp hY' with rfl | rfl
    · simp at hcY
      linarith
    · rfl
  subst hXeq hYeq
  norm_num

example :
    ¬ SimpleGraph.IsGoodSparsePair (⊥ : _root_.SimpleGraph (Fin 4)) (1 / 4) 1 1 {0} {1} := by
  rintro ⟨_, hd⟩
  have hint : (⊥ : _root_.SimpleGraph (Fin 4)).interedges {0} {1} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ he ↦
      ((⊥ : _root_.SimpleGraph (Fin 4)).mem_interedges_iff.mp he).2.2
  rw [(⊥ : _root_.SimpleGraph (Fin 4)).sparseDensity_def, _root_.SimpleGraph.edgeDensity_def,
    hint] at hd
  norm_num at hd

private lemma not_isGoodSparsePair_witness {V : Type*} {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {γ d₀ p : ℝ} {U W : Finset V} (hγ₁ : γ ≤ 1)
    (hbad : ¬ SimpleGraph.IsGoodSparsePair G γ d₀ p U W) :
    ∃ X ⊆ U, ∃ Y ⊆ W, γ * (#U : ℝ) ≤ (#X : ℝ) ∧ γ * (#W : ℝ) ≤ (#Y : ℝ) ∧
      (G.sparseDensity p U W < d₀ - γ ∨
        γ < |G.sparseDensity p X Y - G.sparseDensity p U W|) := by
  by_cases hd : d₀ - γ ≤ G.sparseDensity p U W
  · have hirr : ¬ G.IsSparseRegular γ p U W := fun hreg ↦ hbad ⟨hreg, hd⟩
    rw [_root_.SimpleGraph.isSparseRegular_iff] at hirr
    push Not at hirr
    rcases hirr with ⟨X, hXU, Y, hYW, hcX, hcY, hgap⟩
    exact ⟨X, hXU, Y, hYW, hcX, hcY, Or.inr hgap⟩
  · refine ⟨U, Subset.rfl, W, Subset.rfl, ?_, ?_, Or.inl (lt_of_not_ge hd)⟩
    · nlinarith [_root_.Nat.cast_nonneg (α := ℝ) #U]
    · nlinarith [_root_.Nat.cast_nonneg (α := ℝ) #W]

private lemma not_isGoodSparsePair_of_approx {V : Type*} {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] [DecidableEq V] {γ d₀ p τ : ℝ} {U W X Y R' : Finset V}
    (hγ₀ : 0 < γ) (hτ : 4 * τ ≤ γ)
    (hXU : X ⊆ U) (hYW : Y ⊆ W) (hcX : γ * (#U : ℝ) ≤ (#X : ℝ))
    (hcY' : (γ / 2) * (#(W ∩ R') : ℝ) ≤ (#(Y ∩ R') : ℝ))
    (hwit : G.sparseDensity p U W < d₀ - γ ∨
      γ < |G.sparseDensity p X Y - G.sparseDensity p U W|)
    (hdUW : |G.sparseDensity p U (W ∩ R') - G.sparseDensity p U W| ≤ τ)
    (hdXY : |G.sparseDensity p X (Y ∩ R') - G.sparseDensity p X Y| ≤ τ) :
    ¬ SimpleGraph.IsGoodSparsePair G (γ / 2) d₀ p U (W ∩ R') := by
  rintro ⟨hreg, hd⟩
  rw [_root_.SimpleGraph.isSparseRegular_iff] at hreg
  have h1 := (abs_le.mp hdUW).2
  have h2 := (abs_le.mp hdUW).1
  rcases hwit with hlow | hgap
  · linarith
  · have hcX' : (γ / 2) * (#U : ℝ) ≤ (#X : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith) (_root_.Nat.cast_nonneg _)).trans hcX
    have hstep := hreg X hXU (Y ∩ R') (inter_subset_inter_right hYW) hcX' hcY'
    have htri1 := abs_sub_le (G.sparseDensity p X Y)
      (G.sparseDensity p X (Y ∩ R')) (G.sparseDensity p U W)
    have htri2 := abs_sub_le (G.sparseDensity p X (Y ∩ R'))
      (G.sparseDensity p U (W ∩ R')) (G.sparseDensity p U W)
    rw [abs_sub_comm (G.sparseDensity p X Y) (G.sparseDensity p X (Y ∩ R'))] at htri1
    linarith

/-- Sum of degrees from `S` into `U` equals `#(G.interedges U S)`. -/
lemma SimpleGraph.sum_deg_eq_card_interedges {V : Type*}
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) :
    ∑ y ∈ S, #(U.filter fun x ↦ G.Adj x y) = #(G.interedges U S) := by
  classical
  rw [← card_sigma]
  refine card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ G.mem_interedges_iff.mpr
      ⟨(mem_filter.mp (mem_sigma.mp hp).2).1, (mem_sigma.mp hp).1,
        (mem_filter.mp (mem_sigma.mp hp).2).2⟩)
    (fun _ _ _ _ hEq ↦ Sigma.ext (Prod.mk.inj hEq).2 (heq_of_eq (Prod.mk.inj hEq).1))
    (fun e he ↦ ⟨⟨e.2, e.1⟩, mem_sigma.mpr ⟨(G.mem_interedges_iff.mp he).2.1,
      mem_filter.mpr ⟨(G.mem_interedges_iff.mp he).1, (G.mem_interedges_iff.mp he).2.2⟩⟩, rfl⟩)

private lemma mul_sparseDensity_eq_interedges {V : Type*} (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) (U W : Finset V) :
    G.sparseDensity p U W * (p * (#U : ℝ) * (#W : ℝ)) = (#(G.interedges U W) : ℝ) := by
  by_cases hU : U = ∅
  · subst hU
    simp [eq_empty_iff_forall_notMem.mpr fun _ hx ↦ notMem_empty _ (G.mem_interedges_iff.mp hx).1,
      G.sparseDensity_empty_left]
  · by_cases hW : W = ∅
    · subst hW
      simp [eq_empty_iff_forall_notMem.mpr fun _ hx ↦
        notMem_empty _ (G.mem_interedges_iff.mp hx).2.1, G.sparseDensity_empty_right]
    · have hU0 : (#U : ℝ) ≠ 0 :=
        _root_.Nat.cast_ne_zero.mpr (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hU))
      have hW0 : (#W : ℝ) ≠ 0 :=
        _root_.Nat.cast_ne_zero.mpr (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hW))
      rw [G.sparseDensity_def, _root_.SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
      field_simp [hp.ne', hU0, hW0]

private lemma sum_deg_heavy_le {V : Type*} [DecidableEq V]
    {F G : _root_.SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj] (hGF : G ≤ F)
    {s_min : ℕ} (hs_min : 1 ≤ s_min) {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    (hF_up : ∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
      (F.edgeDensity X Y : ℝ) ≤ b * p)
    {U W : Finset V} (hdisj : Disjoint U W) (hU : s_min ≤ #U) (hW : s_min ≤ #W)
    (R' : Finset V) :
    (∑ y ∈ (W.filter fun y ↦ 2 * b * p * (#U : ℝ) < (#(U.filter fun x ↦ G.Adj x y) : ℝ)) ∩ R',
      (#(U.filter fun x ↦ G.Adj x y) : ℝ)) ≤ b * p * (#U : ℝ) * (s_min : ℝ) := by
  let Wh := W.filter fun y ↦ 2 * b * p * (#U : ℝ) < (#(U.filter fun x ↦ G.Adj x y) : ℝ)
  have hinter_up : ∀ S ⊆ W, s_min ≤ #S →
      (#(G.interedges U S) : ℝ) ≤ b * p * (#U : ℝ) * (#S : ℝ) := fun S hSW hSc ↦ by
    have hUpos : (0 : ℝ) < (#U : ℝ) := _root_.Nat.cast_pos.mpr (by omega)
    have hSpos : (0 : ℝ) < (#S : ℝ) := _root_.Nat.cast_pos.mpr (by omega)
    have hed := hF_up U S (Disjoint.mono_right hSW hdisj) hU hSc
    rw [_root_.SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_natCast, div_le_iff₀ (mul_pos hUpos hSpos)] at hed
    have hle : (#(G.interedges U S) : ℝ) ≤ (#(F.interedges U S) : ℝ) := by
      exact_mod_cast card_le_card fun e he ↦ F.mem_interedges_iff.mpr
        ⟨(G.mem_interedges_iff.mp he).1, (G.mem_interedges_iff.mp he).2.1,
          hGF (G.mem_interedges_iff.mp he).2.2⟩
    linarith
  have hWh_lt : #Wh < s_min := by
    by_contra! hge
    have hne : Wh.Nonempty := card_pos.mp (by omega)
    have hgt : (#Wh : ℝ) * (2 * b * p * (#U : ℝ)) <
        ∑ y ∈ Wh, (#(U.filter fun x ↦ G.Adj x y) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_lt_sum_of_nonempty hne fun y hy ↦ (mem_filter.mp hy).2
    rw [← _root_.Nat.cast_sum, SimpleGraph.sum_deg_eq_card_interedges] at hgt
    have hup := hinter_up Wh (filter_subset _ W) hge
    have hpos_prod : 0 < b * p * (#U : ℝ) * (#Wh : ℝ) :=
      mul_pos (mul_pos (mul_pos hb hp) (_root_.Nat.cast_pos.mpr (by omega)))
        (_root_.Nat.cast_pos.mpr hne.card_pos)
    linarith
  have hWh_sub : Wh ⊆ W := filter_subset _ W
  obtain ⟨D, hDW, hDc⟩ := exists_subset_card_eq (show s_min - #Wh ≤ #(W \ Wh) by
    rw [card_sdiff_of_subset hWh_sub]
    omega)
  have hpad_sub : Wh ∪ D ⊆ W := union_subset hWh_sub (hDW.trans sdiff_subset)
  have hpad_card : #(Wh ∪ D) = s_min := by
    rw [card_union_of_disjoint (Disjoint.mono_right hDW disjoint_sdiff_self_right), hDc]
    omega
  calc (∑ y ∈ Wh ∩ R', (#(U.filter fun x ↦ G.Adj x y) : ℝ))
      ≤ ∑ y ∈ Wh ∪ D, (#(U.filter fun x ↦ G.Adj x y) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (inter_subset_left.trans subset_union_left)
          fun _ _ _ ↦ _root_.Nat.cast_nonneg _
    _ = (#(G.interedges U (Wh ∪ D)) : ℝ) := by
        rw [← _root_.Nat.cast_sum, SimpleGraph.sum_deg_eq_card_interedges]
    _ ≤ b * p * (#U : ℝ) * (#(Wh ∪ D) : ℝ) := hinter_up (Wh ∪ D) hpad_sub hpad_card.ge
    _ = b * p * (#U : ℝ) * (s_min : ℝ) := by rw [hpad_card]

private lemma sparseDensity_diff_le_of_approx {p b u m w' d d' r e_uw e_r δ : ℝ}
    (hp : 0 < p) (hb : 0 < b) (hu : 0 < u) (hm : 0 < m) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hd₀ : 0 ≤ d) (hdb : d ≤ b) (hcard : |w' - m| ≤ δ * m)
    (h1 : d' * (p * u * w') = e_r) (h2 : d * (p * u) * m = r * e_uw)
    (hdiff : |e_r - r * e_uw| ≤ (3 * b * δ) * (p * u * m)) :
    |d' - d| ≤ 8 * b * δ := by
  have hw'_ge : (1 / 2 : ℝ) * m ≤ w' := by
    have hδm := mul_le_mul_of_nonneg_right hδ₁ hm.le
    linarith [(abs_le.mp hcard).1]
  have hw' : 0 < w' := by linarith
  have hpu : 0 < p * u := mul_pos hp hu
  have hden : 0 < p * u * w' := mul_pos hpu hw'
  have hId : (d' - d) * (p * u * w') = (e_r - r * e_uw) + d * (p * u) * (m - w') := by
    linear_combination h1 - h2
  have hterm2 : |d * (p * u) * (m - w')| ≤ (b * δ) * (p * u * m) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hd₀ hpu.le), abs_sub_comm]
    calc d * (p * u) * |w' - m|
        ≤ (b * (p * u)) * (δ * m) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hdb hpu.le) hcard (abs_nonneg _) (by positivity)
      _ = (b * δ) * (p * u * m) := by ring
  have hmw : m ≤ 2 * w' := by linarith
  have hsum : (3 * b * δ + b * δ) * (p * u * m) ≤ (8 * b * δ) * (p * u * w') := by
    calc (3 * b * δ + b * δ) * (p * u * m)
        = (4 * b * δ) * (p * u) * m := by ring
      _ ≤ (4 * b * δ) * (p * u) * (2 * w') :=
          mul_le_mul_of_nonneg_left hmw (by positivity)
      _ = (8 * b * δ) * (p * u * w') := by ring
  have hrhs_le : |(e_r - r * e_uw) + d * (p * u) * (m - w')| ≤ (8 * b * δ) * (p * u * w') := by
    linarith [abs_add_le (e_r - r * e_uw) (d * (p * u) * (m - w'))]
  rw [← hId, abs_mul, abs_of_pos hden] at hrhs_le
  exact le_of_mul_le_mul_right hrhs_le hden

/-- Probabilistic right-subsampling concentration for bipartite sparse density under
`(b, p)`-upper-uniformity of a host graph `F ≥ G`. -/
theorem SimpleGraph.bernoulliWeight_sparseDensity_approx {V : Type*} [DecidableEq V]
    {F G : _root_.SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj] (hGF : G ≤ F)
    {s_min : ℕ} (hs_min : 1 ≤ s_min) {p b r δ : ℝ}
    (hp : 0 < p) (hb : 0 < b) (hr₀ : 0 < r) (hr₁ : r ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hF_up : ∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
      (F.edgeDensity X Y : ℝ) ≤ b * p)
    {R_set U W : Finset V} (hWR : W ⊆ R_set) (hdisj : Disjoint U W) (hU : s_min ≤ #U)
    (hm_ge : (s_min : ℝ) ≤ δ * (r * (#W : ℝ))) :
    ∑ R' ∈ R_set.powerset.filter (fun R' ↦
          ¬ (|(#(W ∩ R') : ℝ) - r * (#W : ℝ)| ≤ δ * (r * (#W : ℝ)) ∧
            |G.sparseDensity p U (W ∩ R') - G.sparseDensity p U W| ≤ 8 * b * δ)),
        _root_.Finset.bernoulliWeight r R_set R' ≤
      4 * Real.exp (-(δ ^ 2 / 8) * (r * (#W : ℝ))) := by
  have hs_min_pos : (0 : ℝ) < (s_min : ℝ) := _root_.Nat.cast_pos.mpr hs_min
  have hδ_le1 : δ ≤ 1 := by linarith
  have hm_smin : (s_min : ℝ) ≤ r * (#W : ℝ) :=
    hm_ge.trans (mul_le_of_le_one_left (mul_nonneg hr₀.le (_root_.Nat.cast_nonneg _)) hδ_le1)
  have hW_smin : s_min ≤ #W := by
    have hrW : r * (#W : ℝ) ≤ (#W : ℝ) :=
      (mul_le_mul_of_nonneg_right hr₁ (_root_.Nat.cast_nonneg _)).trans_eq (one_mul _)
    exact_mod_cast (show (s_min : ℝ) ≤ (#W : ℝ) by linarith)
  have hU_pos : (0 : ℝ) < (#U : ℝ) := _root_.Nat.cast_pos.mpr (by omega)
  let deg : V → ℝ := fun y ↦ (#(U.filter fun x ↦ G.Adj x y) : ℝ)
  let Wh := W.filter fun y ↦ 2 * b * p * (#U : ℝ) < deg y
  let Wl := W \ Wh
  let w_deg : V → ℝ := fun y ↦ deg y / (2 * b * p * (#U : ℝ))
  have hw₀ : ∀ y ∈ Wl, 0 ≤ w_deg y :=
    fun _ _ ↦ div_nonneg (_root_.Nat.cast_nonneg _) (by positivity)
  have hw₁ : ∀ y ∈ Wl, w_deg y ≤ 1 := fun y hy ↦ (div_le_one (by positivity)).mpr
    (le_of_not_gt fun hgt ↦ (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hgt⟩))
  let Bad₁ := R_set.powerset.filter fun R' ↦
    δ * (r * (#W : ℝ)) < |(∑ y ∈ W ∩ R', (1 : ℝ)) - r * (∑ y ∈ W, (1 : ℝ))|
  let Bad₂ := R_set.powerset.filter fun R' ↦
    δ * (r * (#W : ℝ)) < |(∑ y ∈ Wl ∩ R', w_deg y) - r * (∑ y ∈ Wl, w_deg y)|
  have hb1 := Finset.bernoulliWeight_weighted_sum_approx hWR (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ le_rfl) hr₀.le hr₁ hδ₀ hδ_le1 (le_rfl : r * (#W : ℝ) ≤ r * (#W : ℝ))
  have hb2 := Finset.bernoulliWeight_weighted_sum_approx (sdiff_subset.trans hWR) hw₀ hw₁
    hr₀.le hr₁ hδ₀ hδ_le1 (mul_le_mul_of_nonneg_left
      (_root_.Nat.cast_le.mpr (card_le_card sdiff_subset) : (#Wl : ℝ) ≤ (#W : ℝ)) hr₀.le)
  have hsub : R_set.powerset.filter (fun R' ↦
        ¬ (|(#(W ∩ R') : ℝ) - r * (#W : ℝ)| ≤ δ * (r * (#W : ℝ)) ∧
          |G.sparseDensity p U (W ∩ R') - G.sparseDensity p U W| ≤ 8 * b * δ)) ⊆ Bad₁ ∪ Bad₂ := by
    intro R' hR'
    rcases mem_filter.mp hR' with ⟨hR'p, hnot⟩
    by_contra hnot_mem
    have hcard : |(#(W ∩ R') : ℝ) - r * (#W : ℝ)| ≤ δ * (r * (#W : ℝ)) := by
      have hc := not_lt.mp fun h ↦ hnot_mem (mem_union_left _ (mem_filter.mpr ⟨hR'p, h⟩))
      simp only [sum_const, nsmul_eq_mul, mul_one] at hc
      exact hc
    have hlight_raw : |(∑ y ∈ Wl ∩ R', w_deg y) - r * (∑ y ∈ Wl, w_deg y)| ≤
        δ * (r * (#W : ℝ)) :=
      not_lt.mp fun h ↦ hnot_mem (mem_union_right _ (mem_filter.mpr ⟨hR'p, h⟩))
    have hlight : |(∑ y ∈ Wl ∩ R', deg y) - r * (∑ y ∈ Wl, deg y)| ≤
        (2 * b * δ) * (p * (#U : ℝ) * (r * (#W : ℝ))) := by
      have hpos2b : 0 < 2 * b * p * (#U : ℝ) := by positivity
      have hm2b := mul_le_mul_of_nonneg_left hlight_raw hpos2b.le
      have hsc : (2 * b * p * (#U : ℝ)) * |(∑ y ∈ Wl ∩ R', w_deg y) - r * (∑ y ∈ Wl, w_deg y)| =
          |(∑ y ∈ Wl ∩ R', deg y) - r * (∑ y ∈ Wl, deg y)| := by
        rw [← abs_of_pos hpos2b, ← abs_mul, mul_sub, mul_sum, mul_left_comm _ r, mul_sum,
          sum_congr rfl fun x _ ↦ mul_div_cancel₀ (deg x) hpos2b.ne',
          sum_congr rfl fun x _ ↦ mul_div_cancel₀ (deg x) hpos2b.ne']
      rw [hsc] at hm2b
      linarith
    have hsmin_bound : b * p * (#U : ℝ) * (s_min : ℝ) ≤
        (b * δ) * (p * (#U : ℝ) * (r * (#W : ℝ))) := by
      calc b * p * (#U : ℝ) * (s_min : ℝ)
          ≤ b * p * (#U : ℝ) * (δ * (r * (#W : ℝ))) :=
            mul_le_mul_of_nonneg_left hm_ge (by positivity)
        _ = (b * δ) * (p * (#U : ℝ) * (r * (#W : ℝ))) := by ring
    have hEh' := (sum_deg_heavy_le hGF hs_min hp hb hF_up hdisj hU hW_smin R').trans hsmin_bound
    have hWhW : Wh ⊆ W := filter_subset _ W
    have hEh : r * (∑ y ∈ Wh, deg y) ≤ (b * δ) * (p * (#U : ℝ) * (r * (#W : ℝ))) := by
      have h1 := sum_deg_heavy_le hGF hs_min hp hb hF_up hdisj hU hW_smin W
      rw [inter_eq_left.mpr hWhW] at h1
      exact ((mul_le_mul_of_nonneg_right hr₁
        (sum_nonneg fun _ _ ↦ _root_.Nat.cast_nonneg _)).trans_eq (one_mul _)).trans
        (h1.trans hsmin_bound)
    have hsplit_W : (#(G.interedges U W) : ℝ) = (∑ y ∈ Wl, deg y) + ∑ y ∈ Wh, deg y := by
      rw [← SimpleGraph.sum_deg_eq_card_interedges, _root_.Nat.cast_sum,
        ← sdiff_union_of_subset hWhW, sum_union disjoint_sdiff_self_left]
    have hsplit_R : (#(G.interedges U (W ∩ R')) : ℝ) =
        (∑ y ∈ Wl ∩ R', deg y) + ∑ y ∈ Wh ∩ R', deg y := by
      have hu : (Wl ∩ R') ∪ (Wh ∩ R') = W ∩ R' := by
        rw [← union_inter_distrib_right, sdiff_union_of_subset hWhW]
      rw [← SimpleGraph.sum_deg_eq_card_interedges, _root_.Nat.cast_sum, ← hu,
        sum_union (Disjoint.mono inter_subset_left inter_subset_left disjoint_sdiff_self_left)]
    have hEtot : |(#(G.interedges U (W ∩ R')) : ℝ) - r * (#(G.interedges U W) : ℝ)| ≤
        (3 * b * δ) * (p * (#U : ℝ) * (r * (#W : ℝ))) := by
      rw [hsplit_R, hsplit_W, mul_add]
      have hnn1 : 0 ≤ ∑ y ∈ Wh ∩ R', deg y := sum_nonneg fun _ _ ↦ _root_.Nat.cast_nonneg _
      have hnn2 : 0 ≤ r * ∑ y ∈ Wh, deg y :=
        mul_nonneg hr₀.le (sum_nonneg fun _ _ ↦ _root_.Nat.cast_nonneg _)
      rw [abs_le] at hlight ⊢
      exact ⟨by linarith, by linarith⟩
    have hd_leb : G.sparseDensity p U W ≤ b := by
      have hW_pos : (0 : ℝ) < (#W : ℝ) := _root_.Nat.cast_pos.mpr (by omega)
      have hed := hF_up U W hdisj hU hW_smin
      rw [_root_.SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_natCast, div_le_iff₀ (mul_pos hU_pos hW_pos)] at hed
      have hle_i : (#(G.interedges U W) : ℝ) ≤ (#(F.interedges U W) : ℝ) := by
        exact_mod_cast card_le_card fun e he ↦ F.mem_interedges_iff.mpr
          ⟨(G.mem_interedges_iff.mp he).1, (G.mem_interedges_iff.mp he).2.1,
            hGF (G.mem_interedges_iff.mp he).2.2⟩
      have hmul_eq := mul_sparseDensity_eq_interedges G hp U W
      exact le_of_mul_le_mul_right (by linarith) (show 0 < p * (#U : ℝ) * (#W : ℝ) by positivity)
    exact hnot ⟨hcard, sparseDensity_diff_le_of_approx hp hb hU_pos (by linarith) hδ₀ hδ₁
      (G.sparseDensity_nonneg hp.le U W) hd_leb hcard
      (mul_sparseDensity_eq_interedges G hp U (W ∩ R'))
      (by linear_combination r * mul_sparseDensity_eq_interedges G hp U W) hEtot⟩
  exact ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
    _root_.Finset.bernoulliWeight_nonneg hr₀.le hr₁ R_set _).trans
      (Finset.sum_union_bernoulliWeight_le hr₀.le hr₁ R_set Bad₁ Bad₂)).trans (by linarith)

/-- Simultaneous right-subsampling of `R_set` to size `[s_target, K * s_target]` preserving an
abstract subset property `P`, upper densities of a family of subsets `S_fam`, and non-goodness of
a family of sparse pairs `(U_fam i, W_fam i)`. -/
theorem SimpleGraph.exists_right_subsample {V ι₁ ι₂ : Type*} [DecidableEq V]
    {F G : _root_.SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj] (hGF : G ≤ F)
    {s_min s_target K : ℕ} (hs_min : 1 ≤ s_min) (hs_target : 1 ≤ s_target) (hK : 5 ≤ K)
    {p b η_P α γ d₀ ρ δ : ℝ}
    (hp₀ : 0 < p) (hb : 0 < b) (hη_P : 0 ≤ η_P) (hα : 0 ≤ α)
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hρ : 0 < ρ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 3) (hδ_gap : 32 * b * δ ≤ γ)
    (hF_up : ∀ X Y : Finset V, Disjoint X Y → s_min ≤ #X → s_min ≤ #Y →
      (F.edgeDensity X Y : ℝ) ≤ b * p)
    {L_set R_set : Finset V} (hdisj : Disjoint L_set R_set) (hR_ge : s_target ≤ #R_set)
    (P : Finset V → Prop) (hP_full : P R_set)
    (hP_bad : ∀ {q : ℕ}, s_target ≤ q → 2 * q ≤ #R_set →
      (#((R_set.powersetCard q).filter fun Q ↦ ¬ P Q) : ℝ) ≤ η_P * ((#R_set).choose q : ℝ))
    (I_deg : Finset ι₁) (S_fam : ι₁ → Finset V)
    (hS_sub : ∀ i ∈ I_deg, S_fam i ⊆ R_set ∧ (#(S_fam i) : ℝ) ≤ α * (#R_set : ℝ))
    (I_bad : Finset ι₂) (U_fam W_fam : ι₂ → Finset V)
    (hU_sub : ∀ i ∈ I_bad, U_fam i ⊆ L_set ∧ (s_min : ℝ) ≤ γ * (#(U_fam i) : ℝ))
    (hW_sub : ∀ i ∈ I_bad, W_fam i ⊆ R_set ∧ ρ * (#R_set : ℝ) ≤ (#(W_fam i) : ℝ))
    (hbad_fam : ∀ i ∈ I_bad, ¬ SimpleGraph.IsGoodSparsePair G γ d₀ p (U_fam i) (W_fam i))
    (hsmin_ρ : (s_min : ℝ) ≤ δ * (γ * (2 * ρ * (s_target : ℝ))))
    (hprob_lt :
      2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 8) * (2 * (s_target : ℝ))) +
      η_P +
      (#I_deg : ℝ) * (2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 8) * (2 * α * (s_target : ℝ)))) +
      (#I_bad : ℝ) *
        (8 * Real.exp (-(δ ^ 2 / 8) * (γ * (2 * ρ * (s_target : ℝ))))) < 1) :
    ∃ R_star : Finset V,
      R_star ⊆ R_set ∧ s_target ≤ #R_star ∧ #R_star ≤ K * s_target ∧
      P R_star ∧
      (∀ i ∈ I_deg, (#(S_fam i ∩ R_star) : ℝ) ≤ 2 * α * (#R_star : ℝ)) ∧
      (∀ i ∈ I_bad, (ρ / 2) * (#R_star : ℝ) ≤ (#(W_fam i ∩ R_star) : ℝ) ∧
        ¬ SimpleGraph.IsGoodSparsePair G (γ / 2) d₀ p (U_fam i) (W_fam i ∩ R_star)) := by
  by_cases hsmall : #R_set ≤ K * s_target
  · refine ⟨R_set, Subset.rfl, hR_ge, hsmall, hP_full, ?_, ?_⟩
    · intro i hi
      rw [inter_eq_left.mpr (hS_sub i hi).1]
      linarith [(hS_sub i hi).2, mul_nonneg hα (_root_.Nat.cast_nonneg (α := ℝ) #R_set)]
    · intro i hi
      rw [inter_eq_left.mpr (hW_sub i hi).1]
      exact
        ⟨by linarith [(hW_sub i hi).2, mul_nonneg hρ.le (_root_.Nat.cast_nonneg (α := ℝ) #R_set)],
          fun hgood ↦ hbad_fam i hi (SimpleGraph.isGoodSparsePair_mono hgood (by linarith))⟩
  push Not at hsmall
  have hR_pos : (0 : ℝ) < (#R_set : ℝ) := _root_.Nat.cast_pos.mpr (by omega)
  let r : ℝ := 2 * (s_target : ℝ) / (#R_set : ℝ)
  have hr₀ : 0 < r := div_pos (by positivity) hR_pos
  have hr₁ : r ≤ 1 :=
    (div_le_one hR_pos).mpr (by exact_mod_cast (show 2 * s_target ≤ #R_set by nlinarith))
  have hr_mul : r * (#R_set : ℝ) = 2 * (s_target : ℝ) := div_mul_cancel₀ _ hR_pos.ne'
  let BadA := R_set.powerset.filter fun R' ↦
    (1 / 4 : ℝ) * (2 * (s_target : ℝ)) < |(#R' : ℝ) - 2 * (s_target : ℝ)|
  have hwA : ∑ R' ∈ BadA, _root_.Finset.bernoulliWeight r R_set R' ≤
      2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 8) * (2 * (s_target : ℝ))) := by
    have hrew : BadA = R_set.powerset.filter (fun R' ↦
        (1 / 4 : ℝ) * (2 * (s_target : ℝ)) <
          |(∑ _x ∈ R_set ∩ R', (1 : ℝ)) - r * (∑ _x ∈ R_set, (1 : ℝ))|) := by
      ext R'
      simp only [BadA, mem_filter, mem_powerset]
      exact and_congr_right fun hsub ↦ by
        rw [inter_eq_right.mpr hsub, sum_const, nsmul_eq_mul, mul_one, sum_const, nsmul_eq_mul,
          mul_one, hr_mul]
    rw [hrew]
    exact Finset.bernoulliWeight_weighted_sum_approx Subset.rfl (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ le_rfl) hr₀.le hr₁ (by norm_num) (by norm_num) hr_mul.le
  let BadB := R_set.powerset.filter fun R' ↦
    s_target ≤ #R' ∧ 2 * #R' ≤ #R_set ∧ ¬ P R'
  have hwB : ∑ R' ∈ BadB, _root_.Finset.bernoulliWeight r R_set R' ≤ η_P := by
    let badQ : ℕ → Finset (Finset V) := fun q ↦
      (R_set.powersetCard q).filter fun Q ↦ ¬ P Q
    have hpart : BadB ⊆ (Icc s_target (#R_set / 2)).biUnion badQ := fun R' hR' ↦ by
      rcases mem_filter.mp hR' with ⟨hR'p, hlo, hhi, hnot⟩
      exact mem_biUnion.mpr ⟨#R', mem_Icc.mpr ⟨hlo, by omega⟩,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨mem_powerset.mp hR'p, rfl⟩, hnot⟩⟩
    have hq_le : ∀ q ∈ Icc s_target (#R_set / 2),
        ∑ Q ∈ badQ q, _root_.Finset.bernoulliWeight r R_set Q ≤
          η_P * ∑ Q ∈ R_set.powersetCard q, _root_.Finset.bernoulliWeight r R_set Q := by
      intro q hq
      rcases mem_Icc.mp hq with ⟨hq_lo, hq_hi⟩
      have hconst : ∀ Q ∈ R_set.powersetCard q,
          _root_.Finset.bernoulliWeight r R_set Q = r ^ q * (1 - r) ^ (#R_set - q) :=
        fun Q hQ ↦ by
          rcases mem_powersetCard.mp hQ with ⟨hQR, hQc⟩
          rw [_root_.Finset.bernoulliWeight_def, card_sdiff_of_subset hQR, hQc]
      have hbad_q := hP_bad hq_lo (by omega)
      let wq := r ^ q * (1 - r) ^ (#R_set - q)
      have hwq : 0 ≤ wq := mul_nonneg (pow_nonneg hr₀.le q) (pow_nonneg (sub_nonneg.mpr hr₁) _)
      calc ∑ Q ∈ badQ q, _root_.Finset.bernoulliWeight r R_set Q
          = (#(badQ q) : ℝ) * wq := by
            rw [sum_congr rfl fun Q hQ ↦ hconst Q (mem_filter.mp hQ).1, sum_const, nsmul_eq_mul]
        _ ≤ (η_P * ((#R_set).choose q : ℝ)) * wq := mul_le_mul_of_nonneg_right hbad_q hwq
        _ = η_P * ∑ Q ∈ R_set.powersetCard q, _root_.Finset.bernoulliWeight r R_set Q := by
            rw [sum_congr rfl hconst, sum_const, card_powersetCard, nsmul_eq_mul, mul_assoc]
    have hdisj_pc : (Icc s_target (#R_set / 2) : Set ℕ).PairwiseDisjoint
        (fun q ↦ R_set.powersetCard q) := fun _ _ _ _ hne ↦
      _root_.Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    have hsub_ps : (Icc s_target (#R_set / 2)).biUnion (fun q ↦ R_set.powersetCard q) ⊆
        R_set.powerset := biUnion_subset.mpr fun _ _ _ hQq ↦
      mem_powerset.mpr (mem_powersetCard.mp hQq).1
    calc ∑ R' ∈ BadB, _root_.Finset.bernoulliWeight r R_set R'
        ≤ η_P * ∑ q ∈ Icc s_target (#R_set / 2),
            ∑ Q ∈ R_set.powersetCard q, _root_.Finset.bernoulliWeight r R_set Q := by
          rw [mul_sum]
          exact ((sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ ↦
            _root_.Finset.bernoulliWeight_nonneg hr₀.le hr₁ R_set _).trans
              (Finset.sum_biUnion_bernoulliWeight_le hr₀.le hr₁ R_set _ _)).trans
            (sum_le_sum hq_le)
      _ = η_P * ∑ Q ∈ (Icc s_target (#R_set / 2)).biUnion (fun q ↦ R_set.powersetCard q),
            _root_.Finset.bernoulliWeight r R_set Q := by rw [sum_biUnion hdisj_pc]
      _ ≤ η_P * ∑ Q ∈ R_set.powerset, _root_.Finset.bernoulliWeight r R_set Q :=
          mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub_ps fun _ _ _ ↦
            _root_.Finset.bernoulliWeight_nonneg hr₀.le hr₁ R_set _) hη_P
      _ = η_P := by rw [_root_.Finset.sum_bernoulliWeight_powerset, mul_one]
  let BadC_i : ι₁ → Finset (Finset V) := fun i ↦
    R_set.powerset.filter fun R' ↦
      (1 / 4 : ℝ) * (2 * α * (s_target : ℝ)) <
        |(∑ _x ∈ S_fam i ∩ R', (1 : ℝ)) - r * (∑ _x ∈ S_fam i, (1 : ℝ))|
  have hwC : ∑ R' ∈ I_deg.biUnion BadC_i, _root_.Finset.bernoulliWeight r R_set R' ≤
      (#I_deg : ℝ) * (2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 8) * (2 * α * (s_target : ℝ)))) := by
    have hi_le : ∀ i ∈ I_deg, ∑ R' ∈ BadC_i i, _root_.Finset.bernoulliWeight r R_set R' ≤
        2 * Real.exp (-((1 / 4 : ℝ) ^ 2 / 8) * (2 * α * (s_target : ℝ))) := fun i hi ↦
      Finset.bernoulliWeight_weighted_sum_approx (hS_sub i hi).1
        (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) hr₀.le hr₁ (by norm_num) (by norm_num)
        ((mul_le_mul_of_nonneg_left (hS_sub i hi).2 hr₀.le).trans_eq
          (by linear_combination α * hr_mul))
    exact (Finset.sum_biUnion_bernoulliWeight_le hr₀.le hr₁ R_set I_deg BadC_i).trans
      ((sum_le_sum hi_le).trans_eq (by rw [sum_const, nsmul_eq_mul]))
  have hex_wit : ∀ i : ι₂, ∃ X Y : Finset V, i ∈ I_bad →
      X ⊆ U_fam i ∧ Y ⊆ W_fam i ∧ γ * (#(U_fam i) : ℝ) ≤ (#X : ℝ) ∧
        γ * (#(W_fam i) : ℝ) ≤ (#Y : ℝ) ∧
        (G.sparseDensity p (U_fam i) (W_fam i) < d₀ - γ ∨
          γ < |G.sparseDensity p X Y - G.sparseDensity p (U_fam i) (W_fam i)|) := fun i ↦ by
    by_cases hi : i ∈ I_bad
    · rcases not_isGoodSparsePair_witness hγ₁ (hbad_fam i hi) with ⟨X, hXU, Y, hYW, hcX, hcY, hw⟩
      exact ⟨X, Y, fun _ ↦ ⟨hXU, hYW, hcX, hcY, hw⟩⟩
    · exact ⟨∅, ∅, fun h ↦ absurd h hi⟩
  choose X_fam Y_fam hXY_fam using hex_wit
  let approxOk : Finset V → Finset V → Finset V → Prop := fun U W R' ↦
    |(#(W ∩ R') : ℝ) - r * (#W : ℝ)| ≤ δ * (r * (#W : ℝ)) ∧
      |G.sparseDensity p U (W ∩ R') - G.sparseDensity p U W| ≤ 8 * b * δ
  let approxBad : Finset V → Finset V → Finset (Finset V) := fun U W ↦
    R_set.powerset.filter fun R' ↦ ¬ approxOk U W R'
  have h_pair : ∀ (U W : Finset V), U ⊆ L_set → s_min ≤ #U → W ⊆ R_set →
      γ * ρ * (#R_set : ℝ) ≤ (#W : ℝ) →
      ∑ R' ∈ approxBad U W, _root_.Finset.bernoulliWeight r R_set R' ≤
        4 * Real.exp (-(δ ^ 2 / 8) * (γ * (2 * ρ * (s_target : ℝ)))) := by
    intro U W hUL hUc hWR hWc
    have hrW : γ * (2 * ρ * (s_target : ℝ)) ≤ r * (#W : ℝ) :=
      (by linear_combination -γ * ρ * hr_mul :
        γ * (2 * ρ * (s_target : ℝ)) = r * (γ * ρ * (#R_set : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left hWc hr₀.le)
    have hm_W : (s_min : ℝ) ≤ δ * (r * (#W : ℝ)) :=
      hsmin_ρ.trans (mul_le_mul_of_nonneg_left hrW hδ₀.le)
    refine (SimpleGraph.bernoulliWeight_sparseDensity_approx hGF hs_min hp₀ hb hr₀ hr₁ hδ₀
      (by linarith) hF_up hWR (Disjoint.mono hUL hWR hdisj) hUc hm_W).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hrW (neg_nonpos.mpr (by positivity)))
  let BadD_i : ι₂ → Finset (Finset V) := fun i ↦
    approxBad (U_fam i) (W_fam i) ∪ approxBad (X_fam i) (Y_fam i)
  have hwD : ∑ R' ∈ I_bad.biUnion BadD_i, _root_.Finset.bernoulliWeight r R_set R' ≤
      (#I_bad : ℝ) * (8 * Real.exp (-(δ ^ 2 / 8) * (γ * (2 * ρ * (s_target : ℝ))))) := by
    have hi_le : ∀ i ∈ I_bad, ∑ R' ∈ BadD_i i, _root_.Finset.bernoulliWeight r R_set R' ≤
        8 * Real.exp (-(δ ^ 2 / 8) * (γ * (2 * ρ * (s_target : ℝ)))) := fun i hi ↦ by
      rcases hXY_fam i hi with ⟨hXU, hYW, hcX, hcY, _⟩
      have hU_smin : s_min ≤ #(U_fam i) := by
        exact_mod_cast (hU_sub i hi).2.trans (mul_le_of_le_one_left (_root_.Nat.cast_nonneg _) hγ₁)
      have hX_smin : s_min ≤ #(X_fam i) := by exact_mod_cast (hU_sub i hi).2.trans hcX
      have hWc1 : γ * ρ * (#R_set : ℝ) ≤ (#(W_fam i) : ℝ) :=
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ₁ hρ.le)
          (_root_.Nat.cast_nonneg _)).trans_eq (by ring)).trans (hW_sub i hi).2
      have hYc1 : γ * ρ * (#R_set : ℝ) ≤ (#(Y_fam i) : ℝ) :=
        (by ring : γ * ρ * (#R_set : ℝ) = γ * (ρ * (#R_set : ℝ))).trans_le
          ((mul_le_mul_of_nonneg_left (hW_sub i hi).2 hγ₀.le).trans hcY)
      have hb_UW := h_pair (U_fam i) (W_fam i) (hU_sub i hi).1 hU_smin (hW_sub i hi).1 hWc1
      have hb_XY := h_pair (X_fam i) (Y_fam i) (hXU.trans (hU_sub i hi).1) hX_smin
        (hYW.trans (hW_sub i hi).1) hYc1
      linarith [Finset.sum_union_bernoulliWeight_le hr₀.le hr₁ R_set
        (approxBad (U_fam i) (W_fam i)) (approxBad (X_fam i) (Y_fam i))]
    exact (Finset.sum_biUnion_bernoulliWeight_le hr₀.le hr₁ R_set I_bad BadD_i).trans
      ((sum_le_sum hi_le).trans_eq (by rw [sum_const, nsmul_eq_mul]))
  let BadAll := BadA ∪ BadB ∪ I_deg.biUnion BadC_i ∪ I_bad.biUnion BadD_i
  have hsub_ps : BadAll ⊆ R_set.powerset :=
    union_subset (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _))
      (biUnion_subset.mpr fun _ _ ↦ union_subset (filter_subset _ _) (filter_subset _ _))
  have hsum_lt : ∑ R' ∈ BadAll, _root_.Finset.bernoulliWeight r R_set R' < 1 := by
    linarith [Finset.sum_union_bernoulliWeight_le hr₀.le hr₁ R_set
      (BadA ∪ BadB ∪ I_deg.biUnion BadC_i) (I_bad.biUnion BadD_i),
      Finset.sum_union_bernoulliWeight_le hr₀.le hr₁ R_set (BadA ∪ BadB) (I_deg.biUnion BadC_i),
      Finset.sum_union_bernoulliWeight_le hr₀.le hr₁ R_set BadA BadB]
  obtain ⟨R_star, hRp, hnot_all⟩ :=
    Finset.exists_mem_powerset_notMem_of_sum_lt hr₀.le hr₁ hsub_ps hsum_lt
  have hnA : R_star ∉ BadA := fun h ↦
    hnot_all (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
  have hnB : R_star ∉ BadB := fun h ↦
    hnot_all (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
  have hnC : ∀ i ∈ I_deg, R_star ∉ BadC_i i := fun i hi h ↦
    hnot_all (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i, hi, h⟩)))
  have hnD : ∀ i ∈ I_bad, R_star ∉ BadD_i i := fun i hi h ↦
    hnot_all (mem_union_right _ (mem_biUnion.mpr ⟨i, hi, h⟩))
  have hcard_R : |(#R_star : ℝ) - 2 * (s_target : ℝ)| ≤ (1 / 4 : ℝ) * (2 * (s_target : ℝ)) :=
    not_lt.mp fun hlt ↦ hnA (mem_filter.mpr ⟨hRp, hlt⟩)
  have hR_lo_real : (3 / 2 : ℝ) * (s_target : ℝ) ≤ (#R_star : ℝ) := by
    linarith [(abs_le.mp hcard_R).1]
  have hR_hi_real : (#R_star : ℝ) ≤ (5 / 2 : ℝ) * (s_target : ℝ) := by
    linarith [(abs_le.mp hcard_R).2]
  have hR_lo : s_target ≤ #R_star := by
    exact_mod_cast (show (s_target : ℝ) ≤ (#R_star : ℝ) by
      linarith [_root_.Nat.cast_nonneg (α := ℝ) s_target])
  have h5 : 2 * #R_star ≤ 5 * s_target := by
    exact_mod_cast (show 2 * (#R_star : ℝ) ≤ 5 * (s_target : ℝ) by linarith)
  have h2R_le : 2 * #R_star ≤ #R_set := by nlinarith
  have hR_le_K : #R_star ≤ K * s_target := by nlinarith
  have hP_out : P R_star := by
    by_contra hnot
    exact hnB (mem_filter.mpr ⟨hRp, hR_lo, h2R_le, hnot⟩)
  refine ⟨R_star, mem_powerset.mp hRp, hR_lo, hR_le_K, hP_out, ?_, ?_⟩
  · intro i hi
    have hci : |(#(S_fam i ∩ R_star) : ℝ) - r * (#(S_fam i) : ℝ)| ≤
        (1 / 4 : ℝ) * (2 * α * (s_target : ℝ)) := by
      have h1 := not_lt.mp fun hlt ↦ hnC i hi (mem_filter.mpr ⟨hRp, hlt⟩)
      simp only [sum_const, nsmul_eq_mul, mul_one] at h1
      exact h1
    have hr_deg : r * (#(S_fam i) : ℝ) ≤ 2 * α * (s_target : ℝ) :=
      (mul_le_mul_of_nonneg_left (hS_sub i hi).2 hr₀.le).trans_eq
        (by linear_combination α * hr_mul)
    have h5a : (#(S_fam i ∩ R_star) : ℝ) ≤ (5 / 2 : ℝ) * α * (s_target : ℝ) := by
      linarith [(abs_le.mp hci).2]
    have h3a : 3 * α * (s_target : ℝ) ≤ 2 * α * (#R_star : ℝ) :=
      (by ring : 3 * α * (s_target : ℝ) = 2 * α * ((3 / 2 : ℝ) * (s_target : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left hR_lo_real (by positivity))
    linarith [mul_nonneg hα (_root_.Nat.cast_nonneg (α := ℝ) s_target)]
  · intro i hi
    rcases hXY_fam i hi with ⟨hXU, hYW, hcX, hcY, hwit⟩
    have hUW : approxOk (U_fam i) (W_fam i) R_star :=
      Decidable.byContradiction fun hnot ↦ hnD i hi (mem_union_left _ (mem_filter.mpr ⟨hRp, hnot⟩))
    have hXY : approxOk (X_fam i) (Y_fam i) R_star :=
      Decidable.byContradiction fun hnot ↦
        hnD i hi (mem_union_right _ (mem_filter.mpr ⟨hRp, hnot⟩))
    have habs_bd : ∀ {u v : ℝ}, 0 ≤ v → |u - v| ≤ δ * v →
        (2 / 3 : ℝ) * v ≤ u ∧ u ≤ (4 / 3 : ℝ) * v := fun {u v} hv habs ↦ by
      have hδv := mul_le_mul_of_nonneg_right hδ₁ hv
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    rcases habs_bd (mul_nonneg hr₀.le (_root_.Nat.cast_nonneg _)) hUW.1 with ⟨hW_lo, hW_hi⟩
    have hY_lo := (habs_bd (mul_nonneg hr₀.le (_root_.Nat.cast_nonneg _)) hXY.1).1
    have hrW_ge : 2 * ρ * (s_target : ℝ) ≤ r * (#(W_fam i) : ℝ) :=
      (by linear_combination -ρ * hr_mul :
        2 * ρ * (s_target : ℝ) = r * (ρ * (#R_set : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left (hW_sub i hi).2 hr₀.le)
    refine ⟨?_, not_isGoodSparsePair_of_approx hγ₀ (by linarith) hXU hYW hcX ?_ hwit hUW.2 hXY.2⟩
    · calc (ρ / 2) * (#R_star : ℝ)
          ≤ (ρ / 2) * ((5 / 2 : ℝ) * (s_target : ℝ)) :=
            mul_le_mul_of_nonneg_left hR_hi_real (div_nonneg hρ.le (by norm_num))
        _ ≤ (2 / 3 : ℝ) * (2 * ρ * (s_target : ℝ)) := by
            have hcs : 0 ≤ ρ * (s_target : ℝ) := mul_nonneg hρ.le (_root_.Nat.cast_nonneg _)
            linarith
        _ ≤ (2 / 3 : ℝ) * (r * (#(W_fam i) : ℝ)) :=
            mul_le_mul_of_nonneg_left hrW_ge (by norm_num)
        _ ≤ (#(W_fam i ∩ R_star) : ℝ) := hW_lo
    · calc (γ / 2) * (#(W_fam i ∩ R_star) : ℝ)
          ≤ (γ / 2) * ((4 / 3 : ℝ) * (r * (#(W_fam i) : ℝ))) :=
            mul_le_mul_of_nonneg_left hW_hi (div_nonneg hγ₀.le (by norm_num))
        _ = (2 / 3 : ℝ) * (r * (γ * (#(W_fam i) : ℝ))) := by ring
        _ ≤ (2 / 3 : ℝ) * (r * (#(Y_fam i) : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcY hr₀.le) (by norm_num)
        _ ≤ (#(Y_fam i ∩ R_star) : ℝ) := hY_lo

end RightSubsampling

end PaperLib

end
