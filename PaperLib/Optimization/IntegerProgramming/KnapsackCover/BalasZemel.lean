module

public import PaperLib.Optimization.IntegerProgramming.KnapsackCover.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Balas--Zemel Facet Characterization for Minimal Cover Inequalities

Polyhedral characterization of facets of the 0--1 knapsack polytope arising from lifting a minimal
cover inequality (Balas and Zemel 1978; Conforti, Cornuéjols, and Zambelli 2014):
- `tierIndex`, `balasZemelJ`, `balasZemelI`: tier index $h(z)$ and partition $(I, J)$ of
  $\iota \setminus C$.
- `balasZemelSubsets`, `balasZemelMatrix`, `balasZemelRhs`, `balasZemelPolyhedron`: half-space
  polyhedron $T = \{\delta \in \mathbb{R}^J : M\delta \le r\}$ via `Matrix.halfspacePolyhedron`
  and `TauCeti.polyhedron`.
- `balasZemelOuterCoeffs`, `balasZemelLift_valid_knapsackPoints`,
  `balasZemelLift_valid_of_mem_polyhedron`, `balas_zemel_isFacet_iff`,
  `balas_zemel_facet_witness_fin_four`: validity, facet characterization, and `Fin 4` witness.

## References

* Siddharth Prasad, Ellen Vitercik, Maria-Florina Balcan, Tuomas Sandholm, *New
  Sequence-Independent Lifting Techniques for Cutting Planes and When They Induce Facets*,
  arXiv:2401.13773 (2024) (source licensed under CC BY 4.0).
-/

public section
namespace Optimization.KnapsackCover

section TierIndex
variable {ι : Type*}

/-- Deterministic tier index $h(z)$ satisfying $\mu_h \le z < \mu_{h+1}$ for a cover $C$. -/
noncomputable def tierIndex (a : ι → ℕ) (C : Finset ι) (z : ℕ) : ℕ :=
  (Finset.range C.card).sup fun h ↦ if prefixSum a C h ≤ z then h else 0

lemma tierIndex_def (a : ι → ℕ) (C : Finset ι) (z : ℕ) : tierIndex a C z =
    (Finset.range C.card).sup fun h ↦ if prefixSum a C h ≤ z then h else 0 := by rfl

/-- For any cover `C`, `tierIndex a C z < C.card`. -/
theorem tierIndex_lt_card {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsCover a b C) {z : ℕ} :
    tierIndex a C z < C.card := (Finset.sup_lt_iff hC.nonempty.card_pos).mpr fun _ hh ↦ by
  split_ifs; exacts [Finset.mem_range.mp hh, hC.nonempty.card_pos]

/-- For every `z : ℕ`, `prefixSum a C (tierIndex a C z) ≤ z`. -/
theorem prefixSum_tierIndex_le (a : ι → ℕ) (C : Finset ι) (z : ℕ) :
    prefixSum a C (tierIndex a C z) ≤ z := by
  classical
  rcases (Finset.range C.card).eq_empty_or_nonempty with hem | hne
  · simp [tierIndex_def, hem]
  · obtain ⟨_, _, hs⟩ := Finset.exists_mem_eq_sup (Finset.range C.card) hne
      fun h ↦ if prefixSum a C h ≤ z then h else 0
    rw [tierIndex_def, hs]; split_ifs with hle; exacts [hle, by simp]

/-- For a cover `C` and `z ≤ b`, `z < prefixSum a C (tierIndex a C z + 1)`. -/
theorem lt_prefixSum_tierIndex_succ {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {z : ℕ} (hz : z ≤ b) : z < prefixSum a C (tierIndex a C z + 1) := by
  by_contra hle; push Not at hle
  rcases lt_or_eq_of_le (show tierIndex a C z + 1 ≤ C.card from tierIndex_lt_card hC) with h | heq
  · have hs := Finset.le_sup (f := fun h ↦ if prefixSum a C h ≤ z then h else 0)
      (Finset.mem_range.mpr h)
    rw [ite_eq_left_iff.mpr (absurd hle), ← tierIndex_def] at hs; omega
  · have := heq ▸ prefixSum_card_eq_sum a C; have := isCover_iff.mp hC; omega

/-- Characterization of `tierIndex a C z = h` for `h < C.card` when `C` is a cover and `z ≤ b`. -/
theorem tierIndex_eq_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsCover a b C)
    {z : ℕ} (hz : z ≤ b) {h : ℕ} (hh : h < C.card) :
    tierIndex a C z = h ↔ prefixSum a C h ≤ z ∧ z < prefixSum a C (h + 1) := by
  refine ⟨by rintro rfl; exact ⟨prefixSum_tierIndex_le a C z, lt_prefixSum_tierIndex_succ hC hz⟩,
    fun ⟨h1, _⟩ ↦ ?_⟩
  have hge : h ≤ tierIndex a C z := by
    have hs := Finset.le_sup (f := fun k ↦ if prefixSum a C k ≤ z then k else 0)
      (Finset.mem_range.mpr hh)
    rwa [ite_eq_left_iff.mpr (absurd h1)] at hs
  have hle : tierIndex a C z ≤ h := by
    by_contra hgt; push Not at hgt
    have := prefixSum_mono a C (show h + 1 ≤ tierIndex a C z by omega)
    have := prefixSum_tierIndex_le a C z; omega
  omega

/-- `tierIndex a C` is monotone in `z`. -/
theorem monotone_tierIndex (a : ι → ℕ) (C : Finset ι) : Monotone (tierIndex a C) :=
  fun _ _ hz ↦ Finset.sup_mono_fun fun _ _ ↦ by
    split_ifs with h1 h2 h2; exacts [le_rfl, absurd (h1.trans hz) h2, Nat.zero_le _, le_rfl]

lemma tierIndex_le_of_le {a : ι → ℕ} {C : Finset ι} {z₁ z₂ : ℕ} (hz : z₁ ≤ z₂) :
    tierIndex a C z₁ ≤ tierIndex a C z₂ := monotone_tierIndex a C hz

private lemma sum_subset_le_prefixSum (a : ι → ℕ) (C : Finset ι) {T : Finset ι} (hTC : T ⊆ C) :
    ∑ j ∈ T, a j ≤ prefixSum a C T.card := by
  classical
  obtain ⟨c, hc⟩ := exists_coverOrder a C; let I := Finset.univ.filter fun k ↦ (c k : ι) ∈ T
  let eIT : T ≃ I := ⟨fun j ↦ ⟨c.symm ⟨j.val, hTC j.property⟩, by simp [I]⟩,
    fun k ↦ ⟨c k.val, (Finset.mem_filter.mp k.property).2⟩,
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (by simp)⟩
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  have hmono : ∀ m : Fin I.card, (m : ℕ) ≤ (e m : ℕ) := fun ⟨m, hm⟩ ↦ by
    induction m with | zero => exact Nat.zero_le _ | succ m ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hm))
        (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))))
  rw [← Finset.sum_coe_sort T a, Fintype.sum_equiv eIT _ (fun k ↦ sortedWeights a C k.val)
      fun j ↦ by simp [eIT, sortedWeights_eq_of_bij a C c hc],
    ← Fintype.sum_equiv e.toEquiv _ (fun k ↦ sortedWeights a C k.val) fun _ ↦ rfl]
  refine (Finset.sum_le_sum fun m _ ↦ sortedWeights_antitone a C (hmono m)).trans_eq ?_
  rw [Fin.sum_univ_eq_sum_range, ← prefixSum_def, ← Fintype.card_coe I,
    ← Fintype.card_congr eIT, Fintype.card_coe]

private lemma prefixSum_add_le (a : ι → ℕ) (C : Finset ι) (m n : ℕ) :
    prefixSum a C (m + n) ≤ prefixSum a C m + prefixSum a C n := by
  simp only [prefixSum_def, Finset.sum_range_add]; exact Nat.add_le_add_left
    (Finset.sum_le_sum fun k _ ↦ sortedWeights_antitone a C (Nat.le_add_left k m)) _

private lemma card_add_tierIndex_add_liftingFn_le {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {S Q_I Q_J : Finset ι} (hSC : S ⊆ C)
    (hsum : ∑ j ∈ S, a j + ∑ i ∈ Q_I, a i + ∑ j ∈ Q_J, a j ≤ b) :
    (S.card : ℝ) + (∑ i ∈ Q_I, (tierIndex a C (a i) : ℝ)) +
        liftingFn a b C (∑ j ∈ Q_J, (a j : ℝ)) ≤ (C.card : ℝ) - 1 := by
  classical
  have hspec (z : ℝ) (hzb : z ≤ (b : ℝ)) (hz0 : 0 ≤ z) : ∃ k < C.card, liftingFn a b C z = (k : ℝ) ∧
      (prefixSum a C k : ℝ) - coverExcess a b C < z ∧
      z ≤ (prefixSum a C (k + 1) : ℝ) - coverExcess a b C := by
    let f : ℕ → ℕ := fun h ↦ if (prefixSum a C h : ℝ) - coverExcess a b C < z then h else 0
    have hpos := hC.nonempty.card_pos; let k := (Finset.range C.card).sup f
    have hk_lt : k < C.card := (Finset.sup_lt_iff hpos).mpr fun _ hh ↦ by
      dsimp only [f]; split_ifs; exacts [Finset.mem_range.mp hh, hpos]
    have hk_lo : (prefixSum a C k : ℝ) - coverExcess a b C < z := by
      obtain ⟨_, _, hs⟩ := Finset.exists_mem_eq_sup (Finset.range C.card)
        ⟨0, Finset.mem_range.mpr hpos⟩ f
      rw [show k = f _ from hs]; dsimp only [f]; split_ifs with hlt
      exacts [hlt, by rw [prefixSum_zero, Nat.cast_zero, zero_sub]; linarith [coverExcess_pos hC]]
    have hk_hi : z ≤ (prefixSum a C (k + 1) : ℝ) - coverExcess a b C := by
      by_contra hlt; push Not at hlt
      rcases lt_or_eq_of_le (show k + 1 ≤ C.card from hk_lt) with hlt1 | heq
      · have hs := Finset.le_sup (f := f) (Finset.mem_range.mpr hlt1)
        rw [show f (k + 1) = k + 1 by simp [f, hlt]] at hs; omega
      · rw [heq, coverExcess_def] at hlt; linarith
    exact ⟨k, hk_lt, balas_liftingFn_eq_of_mem_Ioc hk_lt hk_lo hk_hi, hk_lo, hk_hi⟩
  let zJ : ℝ := ∑ j ∈ Q_J, (a j : ℝ); let zI : ℝ := ∑ i ∈ Q_I, (a i : ℝ)
  obtain ⟨k, _, hfk, hk_lo, _⟩ := hspec zJ (by
    simpa [zJ, Nat.cast_sum] using Nat.cast_le (α := ℝ).mpr (by omega : ∑ j ∈ Q_J, a j ≤ b))
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  obtain ⟨m, _, hfm, _, hm_hi⟩ := hspec (zJ + zI) (by
    simpa [zJ, zI, Nat.cast_add, Nat.cast_sum] using
      Nat.cast_le (α := ℝ).mpr (by omega : ∑ j ∈ Q_J, a j + ∑ i ∈ Q_I, a i ≤ b))
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
  have hpsum (A : Finset ι) : prefixSum a C (∑ i ∈ A, tierIndex a C (a i)) ≤
      ∑ i ∈ A, prefixSum a C (tierIndex a C (a i)) := by
    induction A using Finset.induction_on with | empty => simp | @insert j Q hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact (prefixSum_add_le a C _ _).trans (Nat.add_le_add_left ih _)
  let H_I := ∑ i ∈ Q_I, tierIndex a C (a i)
  have hHI : (prefixSum a C H_I : ℝ) ≤ zI := by
    simpa [zI, Nat.cast_sum] using Nat.cast_le (α := ℝ).mpr
      ((hpsum Q_I).trans (Finset.sum_le_sum fun i _ ↦ prefixSum_tierIndex_le a C (a i)))
  have hadd : (prefixSum a C (k + H_I) : ℝ) ≤ (prefixSum a C k : ℝ) + (prefixSum a C H_I : ℝ) :=
    by exact_mod_cast prefixSum_add_le a C k H_I
  have hkHI : k + H_I ≤ m := by
    have : prefixSum a C (k + H_I) < prefixSum a C (m + 1) := Nat.cast_lt (α := ℝ).mp (by linarith)
    by_contra hgt; push Not at hgt
    have := prefixSum_mono a C (show m + 1 ≤ k + H_I by omega); omega
  have hSsum : (∑ j ∈ S, (a j : ℝ)) ≤ (b : ℝ) - (zJ + zI) := by
    have := Nat.cast_le (α := ℝ).mpr hsum; simp only [zJ, zI, Nat.cast_add, Nat.cast_sum] at *
    linarith
  have hScard : (S.card : ℝ) ≤ (C.card : ℝ) - 1 - (m : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr (card_le_maxCoverPack hSC hSsum)
    rw [← hfm, liftingFn_def] at *; linarith
  have hkm : (k : ℝ) + ∑ i ∈ Q_I, (tierIndex a C (a i) : ℝ) ≤ (m : ℝ) := by
    simpa [H_I, Nat.cast_add, Nat.cast_sum] using Nat.cast_le (α := ℝ).mpr hkHI
  rw [show ∑ j ∈ Q_J, (a j : ℝ) = zJ from rfl, hfk]; linarith
end TierIndex

section Helpers
private lemma sum_coe_ite_eq {ι : Type*} [DecidableEq ι] {J Q : Finset ι} (hQJ : Q ⊆ J)
    (f : J → ℝ) : (∑ j : J, if (j : ι) ∈ Q then f j else 0) =
      ∑ j ∈ Q, if hj : j ∈ J then f ⟨j, hj⟩ else 0 := by
  have h1 : (∑ j : J, if (j : ι) ∈ Q then f j else 0) =
      ∑ j ∈ J, if j ∈ Q then (if hj : j ∈ J then f ⟨j, hj⟩ else 0) else 0 := by
    rw [← Finset.sum_coe_sort J]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with _ hj <;> first | rfl | exact absurd j.property hj
  rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hQJ]

private lemma sum_mul_indicator_eq {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx01 : ∀ j, x j = 0 ∨ x j = 1) (f : ι → ℝ) :
    ∑ j : ι, f j * x j = ∑ j ∈ Finset.univ.filter (fun k ↦ x k = 1), f j := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ x j = 1), add_comm,
    Finset.sum_eq_zero fun j hj ↦ by
      rw [(hx01 j).resolve_right (Finset.mem_filter.mp hj).2, mul_zero], zero_add]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2, mul_one]

private lemma sum_mul_ite_univ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (S : Finset ι) :
    ∑ k : ι, f k * (if k ∈ S then (1 : ℝ) else 0) = ∑ k ∈ S, f k := by simp [mul_ite]
end Helpers

section BalasZemelPartition
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Balas--Zemel flexible set $J \subseteq \iota \setminus C$ where $f(a_j) = h(a_j) + 1$. -/
noncomputable def balasZemelJ (a : ι → ℕ) (b : ℕ) (C : Finset ι) : Finset ι := Finset.univ.filter
  fun j ↦ j ∉ C ∧ (prefixSum a C (tierIndex a C (a j) + 1) : ℝ) - coverExcess a b C < (a j : ℝ)

lemma balasZemelJ_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) : balasZemelJ a b C =
    Finset.univ.filter fun j ↦ j ∉ C ∧
      (prefixSum a C (tierIndex a C (a j) + 1) : ℝ) - coverExcess a b C < (a j : ℝ) := by rfl

@[simp, grind =] lemma mem_balasZemelJ_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι} {j : ι} :
    j ∈ balasZemelJ a b C ↔ j ∉ C ∧
      (prefixSum a C (tierIndex a C (a j) + 1) : ℝ) - coverExcess a b C < (a j : ℝ) := by
  simp [balasZemelJ_def]

/-- Balas--Zemel fixed set $I = (\iota \setminus C) \setminus J$ where $f(a_j) = h(a_j)$. -/
noncomputable def balasZemelI (a : ι → ℕ) (b : ℕ) (C : Finset ι) : Finset ι :=
  (Finset.univ \ C) \ balasZemelJ a b C

lemma balasZemelI_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    balasZemelI a b C = (Finset.univ \ C) \ balasZemelJ a b C := by rfl

@[simp, grind =] lemma mem_balasZemelI_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι} {j : ι} :
    j ∈ balasZemelI a b C ↔ j ∉ C ∧
      (a j : ℝ) ≤ (prefixSum a C (tierIndex a C (a j) + 1) : ℝ) - coverExcess a b C := by
  simp only [balasZemelI_def, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_balasZemelJ_iff,
    not_and, not_lt]; exact ⟨fun ⟨h, g⟩ ↦ ⟨h, g h⟩, fun ⟨h, g⟩ ↦ ⟨h, fun _ ↦ g⟩⟩

lemma balasZemelJ_disjoint_cover (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    Disjoint (balasZemelJ a b C) C :=
  Finset.disjoint_left.mpr fun _ h ↦ (mem_balasZemelJ_iff.mp h).1

lemma balasZemelI_disjoint_cover (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    Disjoint (balasZemelI a b C) C :=
  Finset.disjoint_left.mpr fun _ h ↦ (mem_balasZemelI_iff.mp h).1

lemma balasZemelI_disjoint_balasZemelJ (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    Disjoint (balasZemelI a b C) (balasZemelJ a b C) := Finset.sdiff_disjoint

lemma balasZemelI_union_balasZemelJ (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    balasZemelI a b C ∪ balasZemelJ a b C = Finset.univ \ C := by
  ext j; simp only [Finset.mem_union, mem_balasZemelI_iff, mem_balasZemelJ_iff, Finset.mem_sdiff,
    Finset.mem_univ, true_and]
  exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦
    (le_or_gt _ _).elim (fun h1 ↦ Or.inl ⟨h, h1⟩) (fun h1 ↦ Or.inr ⟨h, h1⟩)⟩

/-- On `balasZemelI a b C`, the lifting function evaluates to `tierIndex a C (a j)`. -/
theorem liftingFn_eq_tierIndex_of_mem_balasZemelI {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {j : ι} (hjI : j ∈ balasZemelI a b C) :
    liftingFn a b C (a j : ℝ) = (tierIndex a C (a j) : ℝ) :=
  balas_liftingFn_eq_of_mem_Ioc (tierIndex_lt_card hC) (by
    linarith [coverExcess_pos hC, Nat.cast_le (α := ℝ).mpr (prefixSum_tierIndex_le a C (a j))])
    (mem_balasZemelI_iff.mp hjI).2

/-- For every `j ∈ balasZemelJ a b C` with `a j ≤ b`, `tierIndex a C (a j) + 1 < C.card`. -/
theorem tierIndex_succ_lt_card_of_mem_balasZemelJ {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsCover a b C) {j : ι} (haj : a j ≤ b) (hjJ : j ∈ balasZemelJ a b C) :
    tierIndex a C (a j) + 1 < C.card := lt_of_le_of_ne (tierIndex_lt_card hC) fun heq ↦ by
  have hgt := (mem_balasZemelJ_iff.mp hjJ).2; rw [heq, coverExcess_def] at hgt
  exact not_lt_of_ge (Nat.cast_le (α := ℝ).mpr haj) (by linarith : (b : ℝ) < (a j : ℝ))

/-- On `balasZemelJ a b C` (`C` minimal, `a j ≤ b`), `liftingFn` evaluates to `tierIndex + 1`. -/
theorem liftingFn_eq_tierIndex_add_one_of_mem_balasZemelJ {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {j : ι} (haj : a j ≤ b) (hjJ : j ∈ balasZemelJ a b C) :
    liftingFn a b C (a j : ℝ) = (tierIndex a C (a j) : ℝ) + 1 := by
  have hlt1 := tierIndex_succ_lt_card_of_mem_balasZemelJ hC.isCover haj hjJ
  have : (a j : ℝ) < (prefixSum a C (tierIndex a C (a j) + 1) : ℝ) :=
    Nat.cast_lt.mpr (lt_prefixSum_tierIndex_succ hC.isCover haj)
  have h2 := prefixSum_succ a C (tierIndex a C (a j) + 1)
  have := coverExcess_le_sortedWeights hC hlt1
  simpa [Nat.cast_add, Nat.cast_one] using balas_liftingFn_eq_of_mem_Ioc hlt1
    (mem_balasZemelJ_iff.mp hjJ).2 (by rw [h2, Nat.cast_add]; linarith)
end BalasZemelPartition

section BalasZemelPolyhedron
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonempty subsets `Q ⊆ balasZemelJ a b C` satisfying `∑ j ∈ Q, a j ≤ b`. -/
noncomputable def balasZemelSubsets (a : ι → ℕ) (b : ℕ) (C : Finset ι) : Finset (Finset ι) :=
  (balasZemelJ a b C).powerset.filter fun Q ↦ Q.Nonempty ∧ ∑ j ∈ Q, a j ≤ b

lemma balasZemelSubsets_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) : balasZemelSubsets a b C =
    (balasZemelJ a b C).powerset.filter fun Q ↦ Q.Nonempty ∧ ∑ j ∈ Q, a j ≤ b := by rfl

@[simp, grind =] lemma mem_balasZemelSubsets_iff {a : ι → ℕ} {b : ℕ} {C Q : Finset ι} :
    Q ∈ balasZemelSubsets a b C ↔ Q ⊆ balasZemelJ a b C ∧ Q.Nonempty ∧ ∑ j ∈ Q, a j ≤ b := by
  simp [balasZemelSubsets_def, Finset.mem_powerset]

lemma singleton_mem_balasZemelSubsets {a : ι → ℕ} {b : ℕ} {C : Finset ι} {j : ι}
    (hj : j ∈ balasZemelJ a b C) (haj : a j ≤ b) : {j} ∈ balasZemelSubsets a b C :=
  mem_balasZemelSubsets_iff.mpr
    ⟨Finset.singleton_subset_iff.mpr hj, Finset.singleton_nonempty j, by simpa⟩

/-- Incidence matrix `M : Matrix (balasZemelSubsets a b C) (balasZemelJ a b C) ℝ`. -/
noncomputable def balasZemelMatrix (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    Matrix (balasZemelSubsets a b C) (balasZemelJ a b C) ℝ :=
  fun Q j ↦ if (j : ι) ∈ (Q : Finset ι) then 1 else 0

lemma balasZemelMatrix_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) : balasZemelMatrix a b C =
    fun (Q : balasZemelSubsets a b C) (j : balasZemelJ a b C) ↦
      if (j : ι) ∈ (Q : Finset ι) then 1 else 0 := by rfl

@[simp] lemma balasZemelMatrix_apply (a : ι → ℕ) (b : ℕ) (C : Finset ι)
    (Q : balasZemelSubsets a b C) (j : balasZemelJ a b C) :
    balasZemelMatrix a b C Q j = if (j : ι) ∈ (Q : Finset ι) then 1 else 0 := by rfl

lemma balasZemelMatrix_mulVec_apply (a : ι → ℕ) (b : ℕ) (C : Finset ι)
    (δ : balasZemelJ a b C → ℝ) (Q : balasZemelSubsets a b C) :
    (balasZemelMatrix a b C).mulVec δ Q =
      ∑ j : balasZemelJ a b C, if (j : ι) ∈ (Q : Finset ι) then δ j else 0 := by
  rw [Matrix.mulVec]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Right-hand side `r Q = f(a(Q)) - ∑ j ∈ Q, h(a j)` of the Balas--Zemel polyhedron. -/
noncomputable def balasZemelRhs (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    balasZemelSubsets a b C → ℝ := fun Q ↦
  liftingFn a b C (∑ j ∈ (Q : Finset ι), (a j : ℝ)) -
    ∑ j ∈ (Q : Finset ι), (tierIndex a C (a j) : ℝ)

lemma balasZemelRhs_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) : balasZemelRhs a b C =
    fun (Q : balasZemelSubsets a b C) ↦ liftingFn a b C (∑ j ∈ (Q : Finset ι), (a j : ℝ)) -
      ∑ j ∈ (Q : Finset ι), (tierIndex a C (a j) : ℝ) := by rfl

@[simp] lemma balasZemelRhs_apply (a : ι → ℕ) (b : ℕ) (C : Finset ι)
    (Q : balasZemelSubsets a b C) : balasZemelRhs a b C Q =
    liftingFn a b C (∑ j ∈ (Q : Finset ι), (a j : ℝ)) -
      ∑ j ∈ (Q : Finset ι), (tierIndex a C (a j) : ℝ) := by rfl

/-- Balas--Zemel polyhedron $T = \{\delta \in \mathbb{R}^J \mid M \delta \le r\}$ via
`Matrix.halfspacePolyhedron`. -/
noncomputable def balasZemelPolyhedron (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    Set (balasZemelJ a b C → ℝ) :=
  (balasZemelMatrix a b C).halfspacePolyhedron (balasZemelRhs a b C)

lemma balasZemelPolyhedron_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) : balasZemelPolyhedron a b C =
    (balasZemelMatrix a b C).halfspacePolyhedron (balasZemelRhs a b C) := by rfl

theorem balasZemelPolyhedron_eq_tauCeti_polyhedron (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    balasZemelPolyhedron a b C = TauCeti.polyhedron
      (fun Q ↦ -(LinearMap.proj Q ∘ₗ (balasZemelMatrix a b C).mulVecLin))
      (-(balasZemelRhs a b C)) := (balasZemelPolyhedron_def a b C) ▸
  (balasZemelMatrix a b C).halfspacePolyhedron_eq_tauCeti_polyhedron (balasZemelRhs a b C)

theorem convex_balasZemelPolyhedron (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    Convex ℝ (balasZemelPolyhedron a b C) :=
  (balasZemelPolyhedron_def a b C) ▸ (balasZemelMatrix a b C).convex_halfspacePolyhedron _

theorem isClosed_balasZemelPolyhedron (a : ι → ℕ) (b : ℕ) (C : Finset ι) :
    IsClosed (balasZemelPolyhedron a b C) :=
  (balasZemelPolyhedron_def a b C) ▸ (balasZemelMatrix a b C).isClosed_halfspacePolyhedron _

@[simp, grind =] lemma mem_balasZemelPolyhedron_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    {δ : balasZemelJ a b C → ℝ} : δ ∈ balasZemelPolyhedron a b C ↔
      ∀ Q : balasZemelSubsets a b C,
        (∑ j : balasZemelJ a b C, if (j : ι) ∈ (Q : Finset ι) then δ j else 0) ≤
          balasZemelRhs a b C Q := by
  rw [balasZemelPolyhedron_def, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
  exact forall_congr' fun Q ↦ by rw [balasZemelMatrix_mulVec_apply]

/-- Extreme-point characterization of `balasZemelPolyhedron a b C`. -/
theorem mem_extremePoints_balasZemelPolyhedron_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    {δ : balasZemelJ a b C → ℝ} :
    δ ∈ Set.extremePoints ℝ (balasZemelPolyhedron a b C) ↔
      δ ∈ balasZemelPolyhedron a b C ∧ ∀ w : balasZemelJ a b C → ℝ,
        (∀ Q : balasZemelSubsets a b C,
          (∑ j : balasZemelJ a b C, if (j : ι) ∈ (Q : Finset ι) then δ j else 0) =
              balasZemelRhs a b C Q →
            (∑ j : balasZemelJ a b C, if (j : ι) ∈ (Q : Finset ι) then w j else 0) = 0) →
        w = 0 := by
  rw [balasZemelPolyhedron_def, Matrix.mem_extremePoints_halfspacePolyhedron_iff,
    ← balasZemelPolyhedron_def]; simp_rw [balasZemelMatrix_mulVec_apply]
end BalasZemelPolyhedron

section BalasZemelFacet
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Outer lifting coefficients constructed from `δ : balasZemelJ a b C → ℝ`. -/
noncomputable def balasZemelOuterCoeffs (a : ι → ℕ) (b : ℕ) (C : Finset ι)
    (δ : balasZemelJ a b C → ℝ) (j : ι) : ℝ :=
  (tierIndex a C (a j) : ℝ) + if hj : j ∈ balasZemelJ a b C then δ ⟨j, hj⟩ else 0

lemma balasZemelOuterCoeffs_def (a : ι → ℕ) (b : ℕ) (C : Finset ι)
    (δ : balasZemelJ a b C → ℝ) (j : ι) : balasZemelOuterCoeffs a b C δ j =
    (tierIndex a C (a j) : ℝ) + if hj : j ∈ balasZemelJ a b C then δ ⟨j, hj⟩ else 0 := by rfl

@[simp] lemma balasZemelOuterCoeffs_of_mem {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    {δ : balasZemelJ a b C → ℝ} {j : ι} (hj : j ∈ balasZemelJ a b C) :
    balasZemelOuterCoeffs a b C δ j = (tierIndex a C (a j) : ℝ) + δ ⟨j, hj⟩ := by
  rw [balasZemelOuterCoeffs_def]; simp [hj]

@[simp] lemma balasZemelOuterCoeffs_of_notMem {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    {δ : balasZemelJ a b C → ℝ} {j : ι} (hj : j ∉ balasZemelJ a b C) :
    balasZemelOuterCoeffs a b C δ j = (tierIndex a C (a j) : ℝ) := by
  rw [balasZemelOuterCoeffs_def, dite_eq_right_iff.mpr (absurd · hj), add_zero]

private lemma tight_sum_decomp {a : ι → ℕ} {b : ℕ} {C : Finset ι} {α : ι → ℝ}
    {x : ι → ℝ} (hx : x ∈ knapsackPoints a b) :
    let T := Finset.univ.filter fun j ↦ x j = 1
    let S := T ∩ C; let Q_I := T ∩ balasZemelI a b C; let Q_J := T ∩ balasZemelJ a b C
    S ⊆ C ∧ Q_I ⊆ balasZemelI a b C ∧ Q_J ⊆ balasZemelJ a b C ∧
      ∑ j ∈ S, a j + ∑ i ∈ Q_I, a i + ∑ j ∈ Q_J, a j ≤ b ∧
      ∑ j : ι, liftedCutCoeffs C α j * x j = (S.card : ℝ) + ∑ i ∈ Q_I, α i + ∑ j ∈ Q_J, α j := by
  intro T S Q_I Q_J
  have hSC : S ⊆ C := Finset.inter_subset_right
  have hQI : Q_I ⊆ balasZemelI a b C := Finset.inter_subset_right
  have hQJ : Q_J ⊆ balasZemelJ a b C := Finset.inter_subset_right
  have hSI := (balasZemelI_disjoint_cover a b C).symm.mono hSC hQI
  have hSJ := (balasZemelJ_disjoint_cover a b C).symm.mono hSC hQJ
  have hIJ := (balasZemelI_disjoint_balasZemelJ a b C).mono hQI hQJ
  have hT_eq : T = S ∪ Q_I ∪ Q_J := by
    ext j; simp only [Finset.mem_union, S, Q_I, Q_J, Finset.mem_inter]
    refine ⟨fun hjT ↦ ?_, by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
    by_cases hjC : j ∈ C; · exact Or.inl (Or.inl ⟨hjT, hjC⟩)
    rcases Finset.mem_union.mp (balasZemelI_union_balasZemelJ a b C ▸
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjC⟩) with h | h
    exacts [Or.inl (Or.inr ⟨hjT, h⟩), Or.inr ⟨hjT, h⟩]
  refine ⟨hSC, hQI, hQJ, ?_, ?_⟩
  · have hTa : ∑ j ∈ T, a j = ∑ j ∈ S, a j + ∑ i ∈ Q_I, a i + ∑ j ∈ Q_J, a j := by
      conv_lhs => rw [hT_eq]
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hSJ, hIJ⟩), Finset.sum_union hSI]
    exact hTa ▸ Nat.cast_le (α := ℝ).mp (by
      rw [Nat.cast_sum, ← sum_mul_indicator_eq (mem_knapsackPoints_iff.mp hx).1 fun j ↦ (a j : ℝ)]
      exact (mem_knapsackPoints_iff.mp hx).2)
  · rw [sum_mul_indicator_eq (mem_knapsackPoints_iff.mp hx).1]
    change ∑ j ∈ T, liftedCutCoeffs C α j = _; conv_lhs => rw [hT_eq]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hSJ, hIJ⟩), Finset.sum_union hSI,
      Finset.sum_congr rfl fun j hj ↦ liftedCutCoeffs_of_mem (hSC hj), Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.sum_congr rfl fun i hi ↦ liftedCutCoeffs_of_notMem
        (Finset.disjoint_left.mp (balasZemelI_disjoint_cover a b C) (hQI hi)),
      Finset.sum_congr rfl fun j hj ↦ liftedCutCoeffs_of_notMem
        (Finset.disjoint_left.mp (balasZemelJ_disjoint_cover a b C) (hQJ hj))]

private lemma sum_outerCoeffs_eq_of_active {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    {δ : balasZemelJ a b C → ℝ} {Q_I Q_J : Finset ι}
    (hQI : Q_I ⊆ balasZemelI a b C) (hQJ : Q_J ⊆ balasZemelJ a b C) :
    ∑ i ∈ Q_I, balasZemelOuterCoeffs a b C δ i = ∑ i ∈ Q_I, (tierIndex a C (a i) : ℝ) ∧
      ∑ j ∈ Q_J, balasZemelOuterCoeffs a b C δ j = ∑ j ∈ Q_J, (tierIndex a C (a j) : ℝ) +
        ∑ j : balasZemelJ a b C, if (j : ι) ∈ Q_J then δ j else 0 :=
  ⟨Finset.sum_congr rfl fun i hi ↦ balasZemelOuterCoeffs_of_notMem
      (Finset.disjoint_left.mp (balasZemelI_disjoint_balasZemelJ a b C) (hQI hi)),
    by rw [Finset.sum_congr rfl fun j _ ↦ balasZemelOuterCoeffs_def a b C δ j,
        Finset.sum_add_distrib, sum_coe_ite_eq hQJ]⟩

private lemma sum_eq_tierIndex_add_coe {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    {α : ι → ℝ} {δ : balasZemelJ a b C → ℝ} (hα : ∀ j ∉ C, α j = balasZemelOuterCoeffs a b C δ j)
    {Q : Finset ι} (hQJ : Q ⊆ balasZemelJ a b C) :
    ∑ j ∈ Q, α j = ∑ j ∈ Q, (tierIndex a C (a j) : ℝ) +
      ∑ j : balasZemelJ a b C, if (j : ι) ∈ Q then δ j else 0 := by
  rw [Finset.sum_congr rfl fun j hj ↦
    hα j (Finset.disjoint_left.mp (balasZemelJ_disjoint_cover a b C) (hQJ hj))]
  exact (sum_outerCoeffs_eq_of_active (δ := δ) (Finset.Subset.refl _) hQJ).2

private lemma exists_knapsackPoint_of_subset {a : ι → ℕ} {b : ℕ} {C Q : Finset ι}
    (hQC : Disjoint Q C) (hQ_sum : ∑ j ∈ Q, a j ≤ b) :
    ∃ S ⊆ C, Disjoint S Q ∧ (fun k ↦ if k ∈ S ∪ Q then (1 : ℝ) else 0) ∈ knapsackPoints a b ∧
      (S.card : ℝ) + liftingFn a b C (∑ j ∈ Q, (a j : ℝ)) = (C.card : ℝ) - 1 ∧
      ∀ α : ι → ℝ, ∑ k, liftedCutCoeffs C α k * (if k ∈ S ∪ Q then (1 : ℝ) else 0) =
        (S.card : ℝ) + ∑ j ∈ Q, α j := by
  obtain ⟨S, hSC, hSsum, hScard⟩ := exists_subset_sum_le_and_card_eq (a := a) (b := b) (C := C)
    (z := ∑ j ∈ Q, (a j : ℝ)) (by simpa [Nat.cast_sum] using Nat.cast_le (α := ℝ).mpr hQ_sum)
  have hSQ : Disjoint S Q := hQC.symm.mono_left hSC
  refine ⟨S, hSC, hSQ, ?_, by rw [liftingFn_def, hScard]; ring, fun α ↦ ?_⟩
  · rw [indicator_mem_knapsackPoints_iff, Finset.sum_union hSQ]
    exact Nat.cast_le (α := ℝ).mp (by simp only [Nat.cast_add, Nat.cast_sum]; linarith)
  · rw [sum_mul_ite_univ, Finset.sum_union hSQ,
      Finset.sum_congr rfl fun j hj ↦ liftedCutCoeffs_of_mem (hSC hj), Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.sum_congr rfl fun j hj ↦
        liftedCutCoeffs_of_notMem (Finset.disjoint_left.mp hQC hj)]

/-- Validity of `balasZemelOuterCoeffs a b C δ` on `knapsackPoints a b`. -/
theorem balasZemelLift_valid_knapsackPoints {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {δ : balasZemelJ a b C → ℝ}
    (hδ : δ ∈ balasZemelPolyhedron a b C) {x : ι → ℝ} (hx : x ∈ knapsackPoints a b) :
    ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, balasZemelOuterCoeffs a b C δ j * x j ≤
      (C.card : ℝ) - 1 := by
  rw [← sum_liftedCutCoeffs_mul]
  obtain ⟨hSC, hQI, hQJ, hsum_a, hcut⟩ := tight_sum_decomp (α := balasZemelOuterCoeffs a b C δ) hx
  obtain ⟨hI_eq, hJ_eq⟩ := sum_outerCoeffs_eq_of_active (δ := δ) hQI hQJ
  rw [hcut, hI_eq, hJ_eq]; have hbound := card_add_tierIndex_add_liftingFn_le hC.isCover hSC hsum_a
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter (fun j ↦ x j = 1) ∩ balasZemelJ a b C)
      with hQemp | hQne
  · simp only [hQemp, Finset.sum_empty, Finset.notMem_empty, ↓reduceIte, Finset.sum_const_zero,
      add_zero] at hbound ⊢
    have := coverExcess_le_sortedWeights hC hC.nonempty.card_pos
    have hf0 : liftingFn a b C 0 = 0 := balas_liftingFn_eq_zero hC.isCover le_rfl
      (by rw [prefixSum_def, Finset.range_one, Finset.sum_singleton]; linarith)
    linarith
  · have hδQ := mem_balasZemelPolyhedron_iff.mp hδ
      ⟨_, mem_balasZemelSubsets_iff.mpr ⟨hQJ, hQne, by omega⟩⟩
    rw [balasZemelRhs_apply] at hδQ; linarith

/-- Validity of `balasZemelOuterCoeffs a b C δ` on `knapsackPolytope a b`. -/
theorem balasZemelLift_valid_of_mem_polyhedron {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {δ : balasZemelJ a b C → ℝ}
    (hδ : δ ∈ balasZemelPolyhedron a b C) {x : ι → ℝ} (hx : x ∈ knapsackPolytope a b) :
    ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, balasZemelOuterCoeffs a b C δ j * x j ≤
      (C.card : ℝ) - 1 := by
  rw [← sum_liftedCutCoeffs_mul]; exact knapsackPolytope_linear_le _ _ (fun y hy ↦ by
    rw [sum_liftedCutCoeffs_mul]; exact balasZemelLift_valid_knapsackPoints hC hδ hy) hx

private lemma valid_of_isFacet_cutHyperplaneFace {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (ha : ∀ j, a j ≤ b) (hC : IsMinimalCover a b C) (hβ : 0 < (C.card : ℝ) - 1) {α : ι → ℝ}
    (hfacet : Convex.IsFacet (knapsackPolytope a b)
      (cutHyperplaneFace a b (liftedCutCoeffs C α) ((C.card : ℝ) - 1))) :
    ∀ x ∈ knapsackPoints a b, ∑ j, liftedCutCoeffs C α j * x j ≤ (C.card : ℝ) - 1 := by
  let γ := liftedCutCoeffs C α; let β : ℝ := (C.card : ℝ) - 1; let F := cutHyperplaneFace a b γ β
  obtain ⟨hface, ⟨x₀, hx₀F⟩, _, hdimF⟩ := Convex.isFacet_iff.mp hfacet
  obtain ⟨L, hFeq⟩ := hface ⟨x₀, hx₀F⟩
  have hL_le (y : ι → ℝ) (hy : y ∈ knapsackPolytope a b) : L y ≤ L x₀ := (hFeq ▸ hx₀F).2 y hy
  have hc_pos : 0 < L x₀ := lt_of_le_of_ne
    (by simpa only [map_zero] using hL_le 0 (zero_mem_knapsackPolytope a b)) fun hc0 ↦ by
      have h0eq := (mem_cutHyperplaneFace_iff.mp (show (0 : ι → ℝ) ∈ F by
        dsimp only [F, γ, β]; rw [hFeq]; exact ⟨zero_mem_knapsackPolytope a b,
          fun y hy ↦ by rw [map_zero]; linarith [hL_le y hy]⟩)).2
      simp at h0eq; linarith
  let M : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ j, γ j • LinearMap.proj j
  have hM (y : ι → ℝ) : M y = ∑ j, γ j * y j := by simp [M, smul_eq_mul]
  have hker (φ : (ι → ℝ) →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (hφeq : ∀ x ∈ F, φ x = φ x₀) :
      vectorSpan ℝ F = LinearMap.ker φ := Submodule.eq_of_le_of_finrank_eq
    (by rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hxF, y, hyF, rfl⟩
        change φ (x -ᵥ y) = 0; rw [vsub_eq_sub, map_sub, hφeq x hxF, hφeq y hyF, sub_self])
    (by have h1 : Module.finrank ℝ (LinearMap.ker φ) + 1 = Fintype.card ι := by
          simpa [Module.finrank_fintype_fun_eq_card] using
            Module.Dual.finrank_ker_add_one_of_ne_zero hφ
        have h2 : Module.finrank ℝ (vectorSpan ℝ F) + 1 = Fintype.card ι := by
          have h := hdimF; rw [Convex.affineDim_def, affineDim_knapsackPolytope ha] at h; exact h
        omega)
  have hker_eq : LinearMap.ker M = LinearMap.ker L.toLinearMap :=
    (hker M (fun h0 ↦ by obtain ⟨i, hiC⟩ := hC.nonempty; simpa [M, smul_eq_mul, Pi.single_apply,
        γ, liftedCutCoeffs_of_mem hiC] using LinearMap.congr_fun h0 (Pi.single i (1 : ℝ)))
      fun x hxF ↦ by rw [hM, hM, (mem_cutHyperplaneFace_iff.mp hxF).2,
        (mem_cutHyperplaneFace_iff.mp hx₀F).2]).symm.trans
      (hker L.toLinearMap (fun h0 ↦ by have := LinearMap.congr_fun h0 x₀; simp at this; linarith)
        fun x hxF ↦ le_antisymm (hL_le x (mem_cutHyperplaneFace_iff.mp hxF).1) (by
          have h := hxF; dsimp only [F] at h; rw [hFeq] at h
          exact h.2 x₀ (mem_cutHyperplaneFace_iff.mp hx₀F).1))
  intro x hx
  have hsub : x - (M x / β) • x₀ ∈ LinearMap.ker L.toLinearMap := by
    rw [← hker_eq, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hM x₀,
      (mem_cutHyperplaneFace_iff.mp hx₀F).2, div_mul_cancel₀ _ hβ.ne', sub_self]
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul] at hsub
  have hLx : L x = (M x / β) * L x₀ := by change L x - M x / β * L x₀ = 0 at hsub; linarith
  rw [← hM]; exact (div_le_one hβ).mp ((mul_le_iff_le_one_left hc_pos).mp
    (hLx ▸ hL_le x (knapsackPoints_subset_knapsackPolytope a b hx)))

private lemma tierIndex_le_of_isFacet {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (ha : ∀ j, a j ≤ b) (hC : IsMinimalCover a b C) (hβ : 0 < (C.card : ℝ) - 1) {α : ι → ℝ}
    (hvalid : ∀ x ∈ knapsackPoints a b, ∑ k, liftedCutCoeffs C α k * x k ≤ (C.card : ℝ) - 1)
    (hfacet : Convex.IsFacet (knapsackPolytope a b)
      (cutHyperplaneFace a b (liftedCutCoeffs C α) ((C.card : ℝ) - 1)))
    {j : ι} (hjC : j ∉ C) : (tierIndex a C (a j) : ℝ) ≤ α j := by
  have : Nonempty ι := ⟨hC.nonempty.choose⟩
  have hnot : ¬ ∀ x ∈ tightKnapsackPoints a b (liftedCutCoeffs C α) ((C.card : ℝ) - 1),
      ∑ k : ι, (Pi.single j (1 : ℝ) : ι → ℝ) k * x k = 0 := fun hw ↦ by
    have := congrFun ((isFacet_cutHyperplaneFace_iff_forall_eq_zero ha hβ hvalid).mp hfacet
      (Pi.single j (1 : ℝ)) hw) j; simp at this
  push Not at hnot; obtain ⟨x, hxT, hxj_ne⟩ := hnot
  obtain ⟨hxP, hxeq⟩ := mem_tightKnapsackPoints_iff.mp hxT
  obtain ⟨hx01, _⟩ := mem_knapsackPoints_iff.mp hxP; let T := Finset.univ.filter fun k ↦ x k = 1
  have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hx01 j).resolve_left fun h0 ↦
    hxj_ne (Finset.sum_eq_zero fun k _ ↦ by by_cases hkj : k = j <;> simp [hkj, h0])⟩
  have hTa_le : ∑ k ∈ T, a k ≤ b := Nat.cast_le (α := ℝ).mp (by
    rw [Nat.cast_sum, ← sum_mul_indicator_eq hx01 fun k ↦ (a k : ℝ)]
    exact (mem_knapsackPoints_iff.mp hxP).2)
  have hTcut : ∑ k ∈ T, liftedCutCoeffs C α k = (C.card : ℝ) - 1 := by
    rw [← hxeq, sum_mul_indicator_eq hx01]
  have hh_lt : tierIndex a C (a j) < (C \ T).card := by
    by_contra hle; push Not at hle
    have hdiff : ∑ k ∈ C \ T, a k ≤ a j := (sum_subset_le_prefixSum a C Finset.sdiff_subset).trans
      ((prefixSum_mono a C hle).trans (prefixSum_tierIndex_le a C (a j)))
    have hC_sum : ∑ k ∈ C, a k = ∑ k ∈ C ∩ T, a k + ∑ k ∈ C \ T, a k := by
      rw [show C \ T = C \ (C ∩ T) by ext k; simp [Finset.mem_sdiff],
        ← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := C) (s₂ := T)), add_comm]
    have hins_le : a j + ∑ k ∈ C ∩ T, a k ≤ ∑ k ∈ T, a k := by
      rw [← Finset.sum_insert fun hmem ↦ hjC (Finset.mem_inter.mp hmem).1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk'; exacts [hjT, (Finset.mem_inter.mp hk').2])
        fun _ _ _ ↦ Nat.zero_le _
    have := isCover_iff.mp hC.isCover; omega
  obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hh_lt.le
  have hUC : U ⊆ C := hU_sub.trans Finset.sdiff_subset
  have hU_disj : Disjoint (T.erase j) U := Finset.disjoint_left.mpr fun k hk1 hk2 ↦
    (Finset.mem_sdiff.mp (hU_sub hk2)).2 (Finset.erase_subset j T hk1)
  have hUa_le : ∑ k ∈ U, a k ≤ a j :=
    (hU_card ▸ sum_subset_le_prefixSum a C hUC).trans (prefixSum_tierIndex_le a C (a j))
  have hz_val := hvalid _ ((indicator_mem_knapsackPoints_iff a b ((T.erase j) ∪ U)).mpr (by
    rw [Finset.sum_union hU_disj]; have := Finset.add_sum_erase T a hjT; omega))
  have hTer_cut : ∑ k ∈ T.erase j, liftedCutCoeffs C α k = (C.card : ℝ) - 1 - α j := by
    have hadd := Finset.add_sum_erase T (liftedCutCoeffs C α) hjT
    rw [hTcut, liftedCutCoeffs_of_notMem hjC] at hadd; linarith
  have hU_cut : ∑ k ∈ U, liftedCutCoeffs C α k = (tierIndex a C (a j) : ℝ) := by
    rw [Finset.sum_congr rfl fun k hk ↦ liftedCutCoeffs_of_mem (hUC hk)]; simp [hU_card]
  rw [sum_mul_ite_univ, Finset.sum_union hU_disj, hTer_cut, hU_cut] at hz_val; linarith

/-- **Balas--Zemel (1978) Facet Characterization Theorem**: for `a j ≤ b` everywhere and a minimal
cover `C`, the lifted inequality `∑ j ∈ C, x j + ∑ j ∉ C, α j * x j ≤ |C| - 1` defines a facet of
`knapsackPolytope a b` iff `(α j)_{j ∉ C}` is `balasZemelOuterCoeffs a b C δ` for some extreme
point `δ ∈ [0, 1]^J` of `balasZemelPolyhedron a b C`. -/
theorem balas_zemel_isFacet_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (ha : ∀ j, a j ≤ b) (hC : IsMinimalCover a b C) {α : ι → ℝ} :
    Convex.IsFacet (knapsackPolytope a b)
        (cutHyperplaneFace a b (liftedCutCoeffs C α) ((C.card : ℝ) - 1)) ↔
      ∃ δ : balasZemelJ a b C → ℝ, (∀ j, δ j ∈ Set.Icc (0 : ℝ) 1) ∧
        δ ∈ Set.extremePoints ℝ (balasZemelPolyhedron a b C) ∧
        ∀ j ∉ C, α j = balasZemelOuterCoeffs a b C δ j := by
  have : Nonempty ι := ⟨hC.nonempty.choose⟩
  have hβ : 0 < (C.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ C.card := Nat.cast_le.mpr (hC.two_le_card fun j _ ↦ ha j); linarith
  refine ⟨fun hfacet ↦ ?_, fun ⟨δ, _, hδ_ext, hα_eq⟩ ↦ ?_⟩
  · have hvalid := valid_of_isFacet_cutHyperplaneFace ha hC hβ hfacet
    have hlo (j : ι) (hjC : j ∉ C) := tierIndex_le_of_isFacet ha hC hβ hvalid hfacet hjC
    have hhi (j : ι) (hjC : j ∉ C) : α j ≤ liftingFn a b C (a j : ℝ) := by
      obtain ⟨_, _, _, hx_mem, hScard, hcut⟩ := exists_knapsackPoint_of_subset
        (Finset.disjoint_singleton_left.mpr hjC) (by simpa using ha j)
      have hval := (hcut α).symm.trans_le (hvalid _ hx_mem)
      simp only [Finset.sum_singleton] at hval hScard; linarith
    let δ : balasZemelJ a b C → ℝ := fun j ↦ α j - (tierIndex a C (a j) : ℝ)
    have hα_eq (j : ι) (hjC : j ∉ C) : α j = balasZemelOuterCoeffs a b C δ j := by
      by_cases hjJ : j ∈ balasZemelJ a b C
      · rw [balasZemelOuterCoeffs_of_mem hjJ]; dsimp [δ]; ring
      · have hjI : j ∈ balasZemelI a b C := (Finset.mem_union.mp (balasZemelI_union_balasZemelJ
          a b C ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjC⟩)).resolve_right hjJ
        rw [balasZemelOuterCoeffs_of_notMem hjJ]
        have h2 := hhi j hjC; rw [liftingFn_eq_tierIndex_of_mem_balasZemelI hC.isCover hjI] at h2
        linarith [hlo j hjC]
    have hδ_poly : δ ∈ balasZemelPolyhedron a b C := by
      rw [mem_balasZemelPolyhedron_iff]; intro Q
      have hQ_sub := (mem_balasZemelSubsets_iff.mp Q.property).1
      obtain ⟨_, _, _, hx_mem, hScard, hcut_x⟩ := exists_knapsackPoint_of_subset
        ((balasZemelJ_disjoint_cover a b C).mono_left hQ_sub)
            (mem_balasZemelSubsets_iff.mp Q.property).2.2
      have hval := (hcut_x α).symm.trans_le (hvalid _ hx_mem)
      rw [sum_eq_tierIndex_add_coe hα_eq hQ_sub] at hval; rw [balasZemelRhs_apply]; linarith
    refine ⟨δ, fun j ↦ by
      have hjC := (mem_balasZemelJ_iff.mp j.property).1; have h2 := hhi j hjC
      rw [liftingFn_eq_tierIndex_add_one_of_mem_balasZemelJ hC (ha j) j.property] at h2
      exact ⟨by dsimp [δ]; linarith [hlo j hjC], by dsimp [δ]; linarith⟩,
      mem_extremePoints_balasZemelPolyhedron_iff.mpr ⟨hδ_poly, fun wJ hwJ ↦ ?_⟩, hα_eq⟩
    let w : ι → ℝ := fun j ↦ if hj : j ∈ balasZemelJ a b C then wJ ⟨j, hj⟩ else 0
    have hw_zero := (isFacet_cutHyperplaneFace_iff_forall_eq_zero ha hβ hvalid).mp hfacet w
        fun x hxT ↦ by
      obtain ⟨hxP, hxeq⟩ := mem_tightKnapsackPoints_iff.mp hxT
      let T := Finset.univ.filter fun j ↦ x j = 1
      let S := T ∩ C; let Q_I := T ∩ balasZemelI a b C; let Q_J := T ∩ balasZemelJ a b C
      obtain ⟨hSC, hQI, hQJ, hsum_a, hcut⟩ := tight_sum_decomp (α := α) hxP
      have hwx : ∑ j : ι, w j * x j = ∑ j ∈ Q_J, w j := by
        rw [sum_mul_indicator_eq (mem_knapsackPoints_iff.mp hxP).1,
          ← Finset.sum_filter_add_sum_filter_not T (fun j ↦ j ∈ balasZemelJ a b C), add_comm,
          Finset.sum_eq_zero fun j hj ↦
            dite_eq_right_iff.mpr (absurd · (Finset.mem_filter.mp hj).2), zero_add]; rfl
      rw [hwx]; rcases Q_J.eq_empty_or_nonempty with hQemp | hQne
      · simp [hQemp]
      · have hQ_mem : Q_J ∈ balasZemelSubsets a b C :=
          mem_balasZemelSubsets_iff.mpr ⟨hQJ, hQne, by dsimp only [Q_J, T]; omega⟩
        have hI_eq : ∑ i ∈ Q_I, α i = ∑ i ∈ Q_I, (tierIndex a C (a i) : ℝ) := by
          rw [Finset.sum_congr rfl fun i hi ↦ hα_eq i (Finset.disjoint_left.mp
            (balasZemelI_disjoint_cover a b C) (hQI hi))]
          exact (sum_outerCoeffs_eq_of_active (δ := δ) hQI hQJ).1
        have hJ_eq := sum_eq_tierIndex_add_coe hα_eq hQJ
        have hbound := card_add_tierIndex_add_liftingFn_le hC.isCover hSC hsum_a
        have hδ_le := mem_balasZemelPolyhedron_iff.mp hδ_poly ⟨Q_J, hQ_mem⟩
        rw [balasZemelRhs_apply] at hδ_le
        have hw_act := hwJ ⟨Q_J, hQ_mem⟩ (by rw [balasZemelRhs_apply]; linarith)
        dsimp only at hw_act; rwa [sum_coe_ite_eq hQJ wJ] at hw_act
    ext j; have hj := congrFun hw_zero j; dsimp only [w, Pi.zero_apply] at hj
    split_ifs at hj with hj'; exacts [hj, absurd j.property hj']
  · have hδ_poly := (mem_extremePoints_balasZemelPolyhedron_iff.mp hδ_ext).1
    have hlifted_eq : liftedCutCoeffs C α = liftedCutCoeffs C (balasZemelOuterCoeffs a b C δ) := by
      ext j; by_cases hjC : j ∈ C <;> simp [hjC, hα_eq]
    have hvalid : ∀ x ∈ knapsackPoints a b,
        ∑ j, liftedCutCoeffs C α j * x j ≤ (C.card : ℝ) - 1 := fun x hx ↦ by
      rw [hlifted_eq, sum_liftedCutCoeffs_mul]
      exact balasZemelLift_valid_knapsackPoints hC hδ_poly hx
    rw [isFacet_cutHyperplaneFace_iff_forall_eq_zero ha hβ hvalid]; intro w hw
    have hC_zero : ∀ i ∈ C, w i = 0 := by
      have hsum_eq (i : ι) (hi : i ∈ C) : w i = ∑ j ∈ C, w j := by
        have hwx := hw _ (mem_tightKnapsackPoints_iff.mpr
          ⟨(indicator_mem_knapsackPoints_iff a b (C.erase i)).mpr (hC.erase_sum_le hi), by
            rw [sum_mul_ite_univ, Finset.sum_congr rfl fun j hj ↦
                liftedCutCoeffs_of_mem (Finset.erase_subset i C hj)]
            simp [Finset.card_erase_of_mem hi, Nat.cast_sub hC.nonempty.card_pos]⟩)
        rw [sum_mul_ite_univ] at hwx; linarith [Finset.add_sum_erase C w hi]
      have htot : ∑ i ∈ C, w i = (C.card : ℝ) * ∑ j ∈ C, w j :=
        (Finset.sum_congr rfl hsum_eq).trans (by simp [nsmul_eq_mul])
      have hsumC0 : ∑ j ∈ C, w j = 0 :=
        (mul_eq_zero.mp (by linarith : ((C.card : ℝ) - 1) * ∑ j ∈ C, w j = 0)).resolve_left hβ.ne'
      intro i hi; rw [hsum_eq i hi, hsumC0]
    have hI_zero (i : ι) (hiI : i ∈ balasZemelI a b C) : w i = 0 := by
      have hiC := (mem_balasZemelI_iff.mp hiI).1
      have hiJ := Finset.disjoint_left.mp (balasZemelI_disjoint_balasZemelJ a b C) hiI
      obtain ⟨S, hSC, hSi, hx_mem, hScard, hcut⟩ := exists_knapsackPoint_of_subset
        (Finset.disjoint_singleton_left.mpr hiC) (by simpa using ha i)
      have hwx := hw _ (mem_tightKnapsackPoints_iff.mpr ⟨hx_mem, by
        rw [hcut α, Finset.sum_singleton, hα_eq i hiC, balasZemelOuterCoeffs_of_notMem hiJ,
          ← liftingFn_eq_tierIndex_of_mem_balasZemelI hC.isCover hiI]
        simpa using hScard⟩)
      rw [sum_mul_ite_univ, Finset.sum_union hSi,
        Finset.sum_eq_zero fun k hk ↦ hC_zero k (hSC hk), zero_add, Finset.sum_singleton] at hwx
      exact hwx
    have hJ_zero (j : ι) (hj : j ∈ balasZemelJ a b C) : w j = 0 := congrFun
      ((mem_extremePoints_balasZemelPolyhedron_iff.mp hδ_ext).2 (fun j ↦ w j) fun Q hQact ↦ by
        have hQ_sub := (mem_balasZemelSubsets_iff.mp Q.property).1
        obtain ⟨S, hSC, hSQ, hx_mem, hScard, hcut⟩ := exists_knapsackPoint_of_subset
          ((balasZemelJ_disjoint_cover a b C).mono_left hQ_sub)
          (mem_balasZemelSubsets_iff.mp Q.property).2.2
        have hQ_α : ∑ j ∈ (Q : Finset ι), α j =
            liftingFn a b C (∑ j ∈ (Q : Finset ι), (a j : ℝ)) := by
          rw [sum_eq_tierIndex_add_coe hα_eq hQ_sub, hQact, balasZemelRhs_apply]; ring
        have hwx := hw _ (mem_tightKnapsackPoints_iff.mpr
          ⟨hx_mem, by rw [hcut α, hQ_α]; exact hScard⟩)
        rw [sum_mul_ite_univ, Finset.sum_union hSQ,
          Finset.sum_eq_zero fun k hk ↦ hC_zero k (hSC hk), zero_add] at hwx
        rw [sum_coe_ite_eq hQ_sub, ← hwx]
        exact Finset.sum_congr rfl fun j hj ↦ by
          split_ifs with hj'; exacts [rfl, absurd (hQ_sub hj) hj']) ⟨j, hj⟩
    ext j; by_cases hjC : j ∈ C
    · exact hC_zero j hjC
    · rcases Finset.mem_union.mp (balasZemelI_union_balasZemelJ a b C ▸
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjC⟩) with hjI | hjJ
      exacts [hI_zero j hjI, hJ_zero j hjJ]
end BalasZemelFacet

section Witnesses

/-- Concrete non-degenerate `Fin 4` witness instantiating `balas_zemel_isFacet_iff`: for
`a = ![7, 6, 5, 5]`, `b = 10`, and `C = {0, 1}`, `J = {2, 3}`, `δ₀ = (1, 0)` is extreme and gives
the facet `x 0 + x 1 + x 2 ≤ 1`, whereas `δ₁ = (1/2, 1/2)` is non-extreme. -/
theorem balas_zemel_facet_witness_fin_four :
    let a : Fin 4 → ℕ := ![7, 6, 5, 5]; let C : Finset (Fin 4) := {0, 1}
    let δ₀ : balasZemelJ a 10 C → ℝ := fun j ↦ if (j : Fin 4) = 2 then 1 else 0
    let δ₁ : balasZemelJ a 10 C → ℝ := fun _ ↦ 1 / 2
    IsMinimalCover a 10 C ∧ (∀ j, a j ≤ 10) ∧
      (2 : Fin 4) ∈ balasZemelJ a 10 C ∧ (3 : Fin 4) ∈ balasZemelJ a 10 C ∧
      (∀ j, δ₀ j ∈ Set.Icc (0 : ℝ) 1) ∧
      δ₀ ∈ Set.extremePoints ℝ (balasZemelPolyhedron a 10 C) ∧
      Convex.IsFacet (knapsackPolytope a 10)
        (cutHyperplaneFace a 10 (liftedCutCoeffs C (balasZemelOuterCoeffs a 10 C δ₀))
          ((C.card : ℝ) - 1)) ∧
      (∀ j, δ₁ j ∈ Set.Icc (0 : ℝ) 1) ∧ δ₁ ∈ balasZemelPolyhedron a 10 C ∧
      δ₁ ∉ Set.extremePoints ℝ (balasZemelPolyhedron a 10 C) ∧
      ¬ Convex.IsFacet (knapsackPolytope a 10)
        (cutHyperplaneFace a 10 (liftedCutCoeffs C (balasZemelOuterCoeffs a 10 C δ₁))
          ((C.card : ℝ) - 1)) := by
  intro a C δ₀ δ₁
  have hC : IsMinimalCover a 10 C := isMinimalCover_iff.mpr
    ⟨isCover_iff.mpr (by decide), fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
  have ha : ∀ j, a j ≤ 10 := fun j ↦ by fin_cases j <;> decide
  let c : Fin C.card ≃ C := ⟨fun k ↦ if k.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩,
    fun i ↦ if i.val.val =
        0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, fun k ↦ by fin_cases k <;> rfl,
    fun ⟨i, hi⟩ ↦ by fin_cases i <;> revert hi <;> decide⟩
  have hc : Antitone (fun k ↦ a (c k)) := fun k₁ k₂ hle ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> first | decide | exact absurd hle (by decide)
  have hps0 := prefixSum_zero a C
  have hps1 : prefixSum a C 1 = 7 := by
    rw [prefixSum_succ, hps0, zero_add, sortedWeights_eq_of_bij a C c hc ⟨0, by decide⟩]; rfl
  have hps2 : prefixSum a C 2 = 13 := by
    rw [prefixSum_succ, hps1, sortedWeights_eq_of_bij a C c hc ⟨1, by decide⟩]; rfl
  have hex : coverExcess a 10 C = 3 := by
    rw [coverExcess_def, show C.card = 2 by decide, hps2]; norm_num
  have hti5 : tierIndex a C 5 = 0 := (tierIndex_eq_iff hC.isCover (by decide)
    (by decide : 0 < C.card)).mpr (by rw [hps0, hps1]; omega)
  have hj2 : (2 : Fin 4) ∈ balasZemelJ a 10 C := mem_balasZemelJ_iff.mpr
    ⟨by decide, by rw [show a 2 = 5 from rfl, hti5, hps1, hex]; norm_num⟩
  have hj3 : (3 : Fin 4) ∈ balasZemelJ a 10 C := mem_balasZemelJ_iff.mpr
    ⟨by decide, by rw [show a 3 = 5 from rfl, hti5, hps1, hex]; norm_num⟩
  have hj_mem (j : balasZemelJ a 10 C) : (j : Fin 4) = 2 ∨ (j : Fin 4) = 3 := by
    have hnotC := (mem_balasZemelJ_iff.mp j.property).1; rcases j with ⟨⟨k, _⟩, _⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    exacts [absurd (by decide : (⟨0, by decide⟩ : Fin 4) ∈ C) hnotC,
      absurd (by decide : (⟨1, by decide⟩ : Fin 4) ∈ C) hnotC, Or.inl rfl, Or.inr rfl]
  have hrhs_eq (Q : balasZemelSubsets a 10 C) : balasZemelRhs a 10 C Q = 1 := by
    obtain ⟨k₀, hk₀⟩ := (mem_balasZemelSubsets_iff.mp Q.property).2.1
    have hQa (k) (hk : k ∈ (Q : Finset (Fin 4))) : a k = 5 := by
      rcases hj_mem ⟨k, (mem_balasZemelSubsets_iff.mp Q.property).1 hk⟩ with rfl | rfl <;> rfl
    have hlo : (5 : ℝ) ≤ ∑ j ∈ (Q : Finset (Fin 4)), (a j : ℝ) := by
      simpa [hQa k₀ hk₀] using
        Finset.single_le_sum (f := fun j ↦ (a j : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) hk₀
    have hhi : ∑ j ∈ (Q : Finset (Fin 4)), (a j : ℝ) ≤ 10 := by
      simpa [Nat.cast_sum] using Nat.cast_le (α :=
          ℝ).mpr (mem_balasZemelSubsets_iff.mp Q.property).2.2
    have hlift : liftingFn a 10 C (∑ j ∈ (Q : Finset (Fin 4)), (a j : ℝ)) = 1 := by
      simpa using balas_liftingFn_eq_of_mem_Ioc (h := 1)
        (z := ∑ j ∈ (Q : Finset (Fin 4)), (a j : ℝ)) (by decide)
        (by rw [hps1, hex]; norm_num; linarith) (by rw [hps2, hex]; norm_num; linarith)
    rw [balasZemelRhs_apply, hlift,
      Finset.sum_eq_zero fun k hk ↦ by simp [hQa k hk, hti5], sub_zero]
  have hsum_J (f : balasZemelJ a 10 C → ℝ) (Q : balasZemelSubsets a 10 C) :
      (∑ j : balasZemelJ a 10 C, if (j : Fin 4) ∈ (Q : Finset (Fin 4)) then f j else 0) =
        (if (2 : Fin 4) ∈ (Q : Finset (Fin 4)) then f ⟨2, hj2⟩ else 0) +
          (if (3 : Fin 4) ∈ (Q : Finset (Fin 4)) then f ⟨3, hj3⟩ else 0) := by
    have hU : (Finset.univ : Finset (balasZemelJ a 10 C)) = {⟨2, hj2⟩, ⟨3, hj3⟩} := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hj_mem j with hj | hj; exacts [Or.inl (Subtype.ext hj), Or.inr (Subtype.ext hj)]
    rw [hU, Finset.sum_pair fun h ↦ by have : (2 : Fin 4) = 3 := congrArg Subtype.val h; omega]
  have hδ₀_ext : δ₀ ∈ Set.extremePoints ℝ (balasZemelPolyhedron a 10 C) := by
    refine mem_extremePoints_balasZemelPolyhedron_iff.mpr
      ⟨mem_balasZemelPolyhedron_iff.mpr fun Q ↦ by
        rw [hsum_J, hrhs_eq]; by_cases h2 : (2 : Fin 4) ∈ (Q : Finset (Fin 4)) <;>
          by_cases h3 : (3 : Fin 4) ∈ (Q : Finset (Fin 4)) <;> simp [δ₀, h2, h3], fun w hw ↦ ?_⟩
    have hQ23 : ({2, 3} : Finset (Fin 4)) ∈ balasZemelSubsets a 10 C :=
      mem_balasZemelSubsets_iff.mpr ⟨fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        exacts [hj2, (Finset.mem_singleton.mp hk') ▸ hj3], ⟨2, by decide⟩, by decide⟩
    have hw2 :=
      hw ⟨{2}, singleton_mem_balasZemelSubsets hj2 (ha 2)⟩ (by rw [hsum_J, hrhs_eq]; simp [δ₀])
    have hw23 := hw ⟨{2, 3}, hQ23⟩ (by rw [hsum_J, hrhs_eq]; simp [δ₀])
    rw [hsum_J] at hw2 hw23; simp only [Fin.isValue, Finset.mem_singleton, ↓reduceIte, Fin.reduceEq,
      add_zero, Finset.mem_insert, or_false, or_true] at hw2 hw23
    ext j; simp only [Pi.zero_apply]; rcases hj_mem j with hj | hj
    exacts [(show j = ⟨2, hj2⟩ from Subtype.ext hj) ▸ hw2,
      by rw [show j = ⟨3, hj3⟩ from Subtype.ext hj]; linarith]
  have hδ₁_poly : δ₁ ∈ balasZemelPolyhedron a 10 C := mem_balasZemelPolyhedron_iff.mpr fun Q ↦ by
    rw [hsum_J, hrhs_eq]; by_cases h2 : (2 : Fin 4) ∈ (Q : Finset (Fin 4)) <;>
      by_cases h3 : (3 : Fin 4) ∈ (Q : Finset (Fin 4)) <;> simp [δ₁, h2, h3] <;> norm_num
  have hδ₁_not_ext : δ₁ ∉ Set.extremePoints ℝ (balasZemelPolyhedron a 10 C) := by
    rw [mem_extremePoints_balasZemelPolyhedron_iff]; rintro ⟨_, hw⟩
    let w : balasZemelJ a 10 C → ℝ := fun j ↦ if (j : Fin 4) = 2 then 1 else -1
    have hw0 : w = 0 := hw w fun Q hact ↦ by
      rw [hsum_J, hrhs_eq] at hact; rw [hsum_J]
      by_cases h2 : (2 : Fin 4) ∈ (Q : Finset (Fin 4)) <;>
        by_cases h3 : (3 : Fin 4) ∈ (Q : Finset (Fin 4))
      · simp [w, h2, h3]
      all_goals simp [δ₁, h2, h3] at hact
    have := congrFun hw0 ⟨2, hj2⟩; simp [w] at this
  have hnot_facet₁ : ¬ Convex.IsFacet (knapsackPolytope a 10) (cutHyperplaneFace a 10
      (liftedCutCoeffs C (balasZemelOuterCoeffs a 10 C δ₁)) ((C.card : ℝ) - 1)) := fun hf ↦ by
    obtain ⟨δ', _, hδ'_ext, hα_eq⟩ := (balas_zemel_isFacet_iff ha hC).mp hf
    have hEq : δ' = δ₁ := by
      ext j; have h := hα_eq j (mem_balasZemelJ_iff.mp j.property).1
      rw [balasZemelOuterCoeffs_of_mem j.property, balasZemelOuterCoeffs_of_mem j.property] at h;
          linarith
    exact hδ₁_not_ext (hEq ▸ hδ'_ext)
  exact ⟨hC, ha, hj2, hj3, fun j ↦ by rcases hj_mem j with hj | hj <;> simp [δ₀, hj],
    hδ₀_ext, (balas_zemel_isFacet_iff ha hC).mpr ⟨δ₀, fun j ↦ by
      rcases hj_mem j with hj | hj <;> simp [δ₀, hj], hδ₀_ext, fun _ _ ↦ rfl⟩,
    fun _ ↦ ⟨by norm_num [δ₁], by norm_num [δ₁]⟩, hδ₁_poly, hδ₁_not_ext, hnot_facet₁⟩
end Witnesses

end Optimization.KnapsackCover
