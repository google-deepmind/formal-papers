module

public import PaperLib.Optimization.IntegerProgramming.KnapsackCover.Basic
public import PaperLib.Analysis.Convex.PhiConvexity

/-!
# Sequence-Independent Lifting for 0--1 Knapsack Cover Cuts

Sequence-independent superadditive lifting for 0--1 knapsack minimal cover cuts (Wolsey 1977;
Gu--Nemhauser--Savelsbergh 2000).

## References

* Siddharth Prasad, Ellen Vitercik, Maria-Florina Balcan, Tuomas Sandholm, *New
  Sequence-Independent Lifting Techniques for Cutting Planes and When They Induce Facets*,
  arXiv:2401.13773 (2024) (source licensed under CC BY 4.0).
-/

public section
namespace Optimization.KnapsackCover

section WolseyLifting
variable {ι : Type*}

private lemma sum_le_of_isSuperadditiveOn {g : ℝ → ℝ} {B : ℝ}
    (hg : PaperLib.Function.IsSuperadditiveOn g (Set.Icc 0 B)) {f : ι → ℝ} {S : Finset ι}
    (hSne : S.Nonempty) (hf : ∀ j ∈ S, 0 ≤ f j) (hB : ∑ j ∈ S, f j ≤ B) :
    ∑ j ∈ S, g (f j) ≤ g (∑ j ∈ S, f j) := by
  classical
  induction hSne using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j S hjS _ ih =>
    have hf' : ∀ k ∈ S, 0 ≤ f k := fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)
    have hj0 := hf j (Finset.mem_cons_self j S); have hS0 := Finset.sum_nonneg hf'
    simp only [Finset.sum_cons hjS] at hB ⊢
    linarith [(PaperLib.Function.isSuperadditiveOn_iff g (Set.Icc 0 B)).mp hg
      ⟨hj0, by linarith⟩ ⟨hS0, by linarith⟩ ⟨by linarith, hB⟩, ih hf' (by linarith)]

/-- **Wolsey (1977) superadditive lifting validity on `knapsackPoints`**. -/
theorem wolsey_superadditive_lifting_valid_knapsackPoints [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} {g : ℝ → ℝ} (hC : IsCover a b C)
    (hg_super : PaperLib.Function.IsSuperadditiveOn g (Set.Icc 0 (b : ℝ)))
    (hg_le : ∀ z ∈ Set.Icc 0 (b : ℝ), g z ≤ liftingFn a b C z)
    {x : ι → ℝ} (hx : x ∈ knapsackPoints a b) :
    ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, g (a j : ℝ) * x j ≤ (C.card : ℝ) - 1 := by
  classical
  obtain ⟨hx01, hxsum⟩ := mem_knapsackPoints_iff.mp hx
  have hmul (S : Finset ι) (φ : ι → ℝ) : ∑ j ∈ S, φ j * x j =
      ∑ j ∈ S.filter (fun j ↦ x j = 1), φ j := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by rcases hx01 j with h | h <;> simp [h]
  let T := (Finset.univ \ C).filter fun j ↦ x j = 1
  rw [hmul (Finset.univ \ C) (fun j ↦ g (a j : ℝ))]
  by_cases hTe : T.Nonempty
  · let SC := C.filter fun j ↦ x j = 1
    have hwt : ∑ j ∈ SC, (a j : ℝ) + ∑ j ∈ T, (a j : ℝ) ≤ (b : ℝ) := by
      rw [← hmul C _, ← hmul (Finset.univ \ C) _, add_comm,
        Finset.sum_sdiff (Finset.subset_univ C)]; exact hxsum
    have hnn (S) : 0 ≤ ∑ j ∈ S, (a j : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hsup := sum_le_of_isSuperadditiveOn hg_super hTe (fun _ _ ↦ Nat.cast_nonneg _)
      (by linarith [hnn SC])
    have hle := hg_le _ ⟨hnn T, by linarith [hnn SC]⟩; rw [liftingFn_def] at hle
    have hpack : (SC.card : ℝ) ≤ maxCoverPack a b C (∑ j ∈ T, (a j : ℝ)) :=
      Nat.cast_le.mpr (card_le_maxCoverPack (Finset.filter_subset _ _) (by linarith))
    rw [show ∑ j ∈ C, x j = SC.card by simpa [SC] using hmul C (fun _ ↦ 1)]; linarith
  · change ∑ j ∈ C, x j + ∑ j ∈ T, g (a j : ℝ) ≤ (C.card : ℝ) - 1
    rw [Finset.not_nonempty_iff_eq_empty.mp hTe, Finset.sum_empty, add_zero]
    exact coverCut_valid_knapsackPoints hC hx

/-- **Wolsey (1977) superadditive lifting validity on `knapsackPolytope`**. -/
theorem wolsey_superadditive_lifting_valid [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} {g : ℝ → ℝ} (hC : IsCover a b C)
    (hg_super : PaperLib.Function.IsSuperadditiveOn g (Set.Icc 0 (b : ℝ)))
    (hg_le : ∀ z ∈ Set.Icc 0 (b : ℝ), g z ≤ liftingFn a b C z)
    {x : ι → ℝ} (hx : x ∈ knapsackPolytope a b) :
    ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, g (a j : ℝ) * x j ≤ (C.card : ℝ) - 1 :=
  (sum_liftedCutCoeffs_mul C (fun j ↦ g (a j : ℝ)) x).symm ▸ knapsackPolytope_linear_le
    (liftedCutCoeffs C fun j ↦ g (a j : ℝ)) ((C.card : ℝ) - 1) (fun y hy ↦
      (sum_liftedCutCoeffs_mul C (fun j ↦ g (a j : ℝ)) y).symm ▸
        wolsey_superadditive_lifting_valid_knapsackPoints hC hg_super hg_le hy) hx
end WolseyLifting

section Undominated
variable {ι : Type*}

/-- `g` is **undominated on `D`** for `(a, b, C)` if superadditive and `≤ liftingFn` on `[0, b]`,
and any superadditive `g'` with `g ≤ g' ≤ liftingFn` on `[0, b]` agrees with `g` on `D`. -/
def IsUndominatedLiftingFnOn (a : ι → ℕ) (b : ℕ) (C : Finset ι) (g : ℝ → ℝ) (D : Set ℝ) : Prop :=
  PaperLib.Function.IsSuperadditiveOn g (Set.Icc 0 (b : ℝ)) ∧
    (∀ z ∈ Set.Icc 0 (b : ℝ), g z ≤ liftingFn a b C z) ∧
    ∀ g', PaperLib.Function.IsSuperadditiveOn g' (Set.Icc 0 (b : ℝ)) →
      (∀ z ∈ Set.Icc 0 (b : ℝ), g' z ≤ liftingFn a b C z) →
      (∀ z ∈ Set.Icc 0 (b : ℝ), g z ≤ g' z) → ∀ z ∈ D, g' z = g z

lemma isUndominatedLiftingFnOn_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) (g : ℝ → ℝ) (D : Set ℝ) :
    IsUndominatedLiftingFnOn a b C g D =
      (PaperLib.Function.IsSuperadditiveOn g (Set.Icc 0 (b : ℝ)) ∧
        (∀ z ∈ Set.Icc 0 (b : ℝ), g z ≤ liftingFn a b C z) ∧ ∀ g',
        PaperLib.Function.IsSuperadditiveOn g' (Set.Icc 0 (b : ℝ)) →
        (∀ z ∈ Set.Icc 0 (b : ℝ), g' z ≤ liftingFn a b C z) →
        (∀ z ∈ Set.Icc 0 (b : ℝ), g z ≤ g' z) → ∀ z ∈ D, g' z = g z) := by rfl

@[simp, grind =] lemma isUndominatedLiftingFnOn_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    {g : ℝ → ℝ} {D : Set ℝ} :
    IsUndominatedLiftingFnOn a b C g D ↔
      PaperLib.Function.IsSuperadditiveOn g (Set.Icc 0 (b : ℝ)) ∧
        (∀ z ∈ Set.Icc 0 (b : ℝ), g z ≤ liftingFn a b C z) ∧ ∀ g',
        PaperLib.Function.IsSuperadditiveOn g' (Set.Icc 0 (b : ℝ)) →
        (∀ z ∈ Set.Icc 0 (b : ℝ), g' z ≤ liftingFn a b C z) →
        (∀ z ∈ Set.Icc 0 (b : ℝ), g z ≤ g' z) → ∀ z ∈ D, g' z = g z := by rfl

lemma IsUndominatedLiftingFnOn.isSuperadditiveOn {a : ι → ℕ} {b : ℕ} {C : Finset ι} {g : ℝ → ℝ}
    {D : Set ℝ} (hg : IsUndominatedLiftingFnOn a b C g D) :
    PaperLib.Function.IsSuperadditiveOn g (Set.Icc 0 (b : ℝ)) :=
  (isUndominatedLiftingFnOn_iff.mp hg).1

lemma IsUndominatedLiftingFnOn.le_liftingFn {a : ι → ℕ} {b : ℕ} {C : Finset ι} {g : ℝ → ℝ}
    {D : Set ℝ} (hg : IsUndominatedLiftingFnOn a b C g D) {z : ℝ} (hz : z ∈ Set.Icc 0 (b : ℝ)) :
    g z ≤ liftingFn a b C z := (isUndominatedLiftingFnOn_iff.mp hg).2.1 z hz

lemma IsUndominatedLiftingFnOn.mono {a : ι → ℕ} {b : ℕ} {C : Finset ι} {g : ℝ → ℝ}
    {D₁ D₂ : Set ℝ} (hg : IsUndominatedLiftingFnOn a b C g D₂) (hD : D₁ ⊆ D₂) :
    IsUndominatedLiftingFnOn a b C g D₁ :=
  isUndominatedLiftingFnOn_iff.mpr ⟨hg.isSuperadditiveOn, fun _ hz ↦ hg.le_liftingFn hz,
    fun g' h1 h2 h3 z hz ↦ (isUndominatedLiftingFnOn_iff.mp hg).2.2 g' h1 h2 h3 z (hD hz)⟩

/-- `g` is **undominated** for `(a, b, C)` if it is undominated on `[0, b]`. -/
def IsUndominatedLiftingFn (a : ι → ℕ) (b : ℕ) (C : Finset ι) (g : ℝ → ℝ) : Prop :=
  IsUndominatedLiftingFnOn a b C g (Set.Icc 0 (b : ℝ))

lemma isUndominatedLiftingFn_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) (g : ℝ → ℝ) :
    IsUndominatedLiftingFn a b C g = IsUndominatedLiftingFnOn a b C g (Set.Icc 0 (b : ℝ)) := by
  rfl

@[simp, grind =] lemma isUndominatedLiftingFn_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι} {g : ℝ → ℝ} :
    IsUndominatedLiftingFn a b C g ↔ PaperLib.Function.IsSuperadditiveOn g (Set.Icc 0 (b : ℝ)) ∧
      (∀ z ∈ Set.Icc 0 (b : ℝ), g z ≤ liftingFn a b C z) ∧ ∀ g',
      PaperLib.Function.IsSuperadditiveOn g' (Set.Icc 0 (b : ℝ)) →
      (∀ z ∈ Set.Icc 0 (b : ℝ), g' z ≤ liftingFn a b C z) →
      (∀ z ∈ Set.Icc 0 (b : ℝ), g z ≤ g' z) →
      ∀ z ∈ Set.Icc 0 (b : ℝ), g' z = g z := by rfl

lemma IsUndominatedLiftingFn.isSuperadditiveOn {a : ι → ℕ} {b : ℕ} {C : Finset ι} {g : ℝ → ℝ}
    (hg : IsUndominatedLiftingFn a b C g) :
    PaperLib.Function.IsSuperadditiveOn g (Set.Icc 0 (b : ℝ)) :=
  (isUndominatedLiftingFn_iff.mp hg).1

lemma IsUndominatedLiftingFn.le_liftingFn {a : ι → ℕ} {b : ℕ} {C : Finset ι} {g : ℝ → ℝ}
    (hg : IsUndominatedLiftingFn a b C g) {z : ℝ} (hz : z ∈ Set.Icc 0 (b : ℝ)) :
    g z ≤ liftingFn a b C z := (isUndominatedLiftingFn_iff.mp hg).2.1 z hz
end Undominated

section GNSParametersAndIntervals
variable {ι : Type*}

/-- GNS overlap parameter $\rho_h = \max(0, a_{(h+1)} - (a_{(1)} - \lambda))$. -/
noncomputable def guRho (a : ι → ℕ) (b : ℕ) (C : Finset ι) (h : ℕ) : ℝ :=
  max 0 ((sortedWeights a C h : ℝ) - ((sortedWeights a C 0 : ℝ) - coverExcess a b C))

lemma guRho_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) (h : ℕ) : guRho a b C h =
    max 0 ((sortedWeights a C h : ℝ) - ((sortedWeights a C 0 : ℝ) - coverExcess a b C)) := by rfl

lemma guRho_nonneg (a : ι → ℕ) (b : ℕ) (C : Finset ι) (h : ℕ) : 0 ≤ guRho a b C h :=
  guRho_def a b C h ▸ le_max_left _ _

theorem guRho_zero {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsCover a b C) :
    guRho a b C 0 = coverExcess a b C := by
  rw [guRho_def, sub_sub_cancel]; exact max_eq_right (coverExcess_pos hC).le

theorem guRho_antitone (a : ι → ℕ) (b : ℕ) (C : Finset ι) : Antitone (guRho a b C) :=
  fun _ _ hh ↦ guRho_def a b C _ ▸ guRho_def a b C _ ▸
    max_le_max_left 0 (sub_le_sub_right (Nat.cast_le.mpr (sortedWeights_antitone a C hh)) _)

theorem guRho_le_sortedWeights [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) (h : ℕ) : guRho a b C h ≤ (sortedWeights a C h : ℝ) :=
  guRho_def a b C h ▸ max_le (Nat.cast_nonneg _)
    (by linarith [coverExcess_le_sortedWeights hC hC.nonempty.card_pos])

theorem guRho_eq_zero_of_le [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {h : ℕ} (hh : C.card ≤ h) : guRho a b C h = 0 :=
  le_antisymm (by simpa [sortedWeights_eq_zero_of_le a C hh] using guRho_le_sortedWeights hC h)
    (guRho_nonneg a b C h)

private lemma guRho_eq_of_pos {a : ι → ℕ} {b : ℕ} {C : Finset ι} {h : ℕ}
    (hr : 0 < guRho a b C h) : guRho a b C h =
      (sortedWeights a C h : ℝ) - ((sortedWeights a C 0 : ℝ) - coverExcess a b C) := by
  rw [guRho_def] at hr ⊢; exact max_eq_right (not_lt.mp fun hlt ↦ by simp [hlt.le] at hr)

/-- Flat interval $(\mu_h - \lambda + \rho_h,\, \mu_{h+1} - \lambda]$ of the GNS function. -/
noncomputable def flatInterval (a : ι → ℕ) (b : ℕ) (C : Finset ι) (h : ℕ) : Set ℝ :=
  Set.Ioc ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h)
    ((prefixSum a C (h + 1) : ℝ) - coverExcess a b C)

lemma flatInterval_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) (h : ℕ) :
    flatInterval a b C h = Set.Ioc ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h)
      ((prefixSum a C (h + 1) : ℝ) - coverExcess a b C) := by rfl

@[simp, grind =] lemma mem_flatInterval_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι} {h : ℕ} {z : ℝ} :
    z ∈ flatInterval a b C h ↔ (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h < z ∧
      z ≤ (prefixSum a C (h + 1) : ℝ) - coverExcess a b C := by rfl

/-- Sloped interval $(\mu_h - \lambda,\, \mu_h - \lambda + \rho_h]$ of the GNS function. -/
noncomputable def slopedInterval (a : ι → ℕ) (b : ℕ) (C : Finset ι) (h : ℕ) : Set ℝ :=
  Set.Ioc ((prefixSum a C h : ℝ) - coverExcess a b C)
    ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h)

lemma slopedInterval_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) (h : ℕ) :
    slopedInterval a b C h = Set.Ioc ((prefixSum a C h : ℝ) - coverExcess a b C)
      ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h) := by rfl

@[simp, grind =] lemma mem_slopedInterval_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι} {h : ℕ} {z : ℝ} :
    z ∈ slopedInterval a b C h ↔ (prefixSum a C h : ℝ) - coverExcess a b C < z ∧
      z ≤ (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h := by rfl

theorem slopedInterval_nonempty_iff {a : ι → ℕ} {b : ℕ} {C : Finset ι} {h : ℕ} :
    (slopedInterval a b C h).Nonempty ↔ 0 < guRho a b C h := by
  rw [slopedInterval_def, Set.nonempty_Ioc]; constructor <;> intro <;> linarith

theorem flatInterval_subset_Ioc_balas (a : ι → ℕ) (b : ℕ) (C : Finset ι) (h : ℕ) :
    flatInterval a b C h ⊆ Set.Ioc ((prefixSum a C h : ℝ) - coverExcess a b C)
      ((prefixSum a C (h + 1) : ℝ) - coverExcess a b C) :=
  fun _ hz ↦ ⟨lt_of_le_of_lt (le_add_of_nonneg_right (guRho_nonneg a b C h)) hz.1, hz.2⟩

theorem slopedInterval_subset_Ioc_balas [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) (h : ℕ) : slopedInterval a b C h ⊆ Set.Ioc
      ((prefixSum a C h : ℝ) - coverExcess a b C)
      ((prefixSum a C (h + 1) : ℝ) - coverExcess a b C) := fun _ hz ↦ by
  rw [mem_slopedInterval_iff] at hz; rw [prefixSum_succ, Nat.cast_add]
  exact ⟨hz.1, hz.2.trans (by linarith [guRho_le_sortedWeights hC h])⟩

private lemma balas_Ioc_subset_Ioc [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card) :
    Set.Ioc ((prefixSum a C h : ℝ) - coverExcess a b C)
      ((prefixSum a C (h + 1) : ℝ) - coverExcess a b C) ⊆ Set.Ioc 0 (b : ℝ) := fun _ hz ↦ by
  have hm1 : (sortedWeights a C 0 : ℝ) ≤ prefixSum a C h := by
    simpa [prefixSum_succ, prefixSum_zero] using Nat.cast_le (α := ℝ).mpr (prefixSum_mono a C h1)
  have h0 := coverExcess_le_sortedWeights hC hC.nonempty.card_pos; rw [coverExcess_def] at h0 hz
  exact ⟨by linarith [hz.1], by linarith [hz.2, Nat.cast_le (α := ℝ).mpr (prefixSum_mono a C hh)]⟩

theorem flatInterval_subset_Ioc [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {h : ℕ} (hh : h < C.card) :
    flatInterval a b C h ⊆ Set.Ioc 0 (b : ℝ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · exact fun _ hz ↦ by
      simp only [mem_flatInterval_iff, prefixSum_zero, Nat.cast_zero, zero_sub,
        guRho_zero hC.isCover, neg_add_cancel, coverExcess_def] at hz
      exact ⟨hz.1, by linarith [Nat.cast_le (α := ℝ).mpr (prefixSum_mono a C hh), hz.2]⟩
  · exact (flatInterval_subset_Ioc_balas a b C h).trans (balas_Ioc_subset_Ioc hC hpos hh)

theorem slopedInterval_subset_Ioc [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card) :
    slopedInterval a b C h ⊆ Set.Ioc 0 (b : ℝ) :=
  (slopedInterval_subset_Ioc_balas hC h).trans (balas_Ioc_subset_Ioc hC h1 hh)

theorem sortedWeights_pos_of_mem [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {k : ℕ} (hk : k < C.card) : 0 < sortedWeights a C k :=
  Nat.cast_pos.mp ((coverExcess_pos hC.isCover).trans_le (coverExcess_le_sortedWeights hC hk))

theorem prefixSum_strictMonoOn [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) : StrictMonoOn (prefixSum a C) (Set.Iic C.card) :=
  fun _ _ _ hh₂ hlt ↦ have := sortedWeights_pos_of_mem hC (lt_of_lt_of_le hlt hh₂)
    lt_of_lt_of_le (by rw [prefixSum_succ]; omega) (prefixSum_mono a C hlt)

private lemma disjoint_balas_Ioc (a : ι → ℕ) (b : ℕ) (C : Finset ι) {h₁ h₂ : ℕ} (hlt : h₁ < h₂) :
    Disjoint (Set.Ioc ((prefixSum a C h₁ : ℝ) - coverExcess a b C)
        ((prefixSum a C (h₁ + 1) : ℝ) - coverExcess a b C))
      (Set.Ioc ((prefixSum a C h₂ : ℝ) - coverExcess a b C)
        ((prefixSum a C (h₂ + 1) : ℝ) - coverExcess a b C)) := Set.disjoint_left.mpr fun _ h1 h2 ↦
  by linarith [Nat.cast_le (α := ℝ).mpr (prefixSum_mono a C hlt), h1.2, h2.1]

theorem flatInterval_disjoint_flatInterval (a : ι → ℕ) (b : ℕ) (C : Finset ι) {h₁ h₂ : ℕ}
    (hne : h₁ ≠ h₂) : Disjoint (flatInterval a b C h₁) (flatInterval a b C h₂) := by
  wlog hlt : h₁ < h₂; · exact (this a b C hne.symm (by omega)).symm
  exact (disjoint_balas_Ioc a b C hlt).mono
    (flatInterval_subset_Ioc_balas _ _ _ _) (flatInterval_subset_Ioc_balas _ _ _ _)

theorem slopedInterval_disjoint_slopedInterval [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {h₁ h₂ : ℕ} (hne : h₁ ≠ h₂) :
    Disjoint (slopedInterval a b C h₁) (slopedInterval a b C h₂) := by
  wlog hlt : h₁ < h₂; · exact (this hC hne.symm (by omega)).symm
  exact (disjoint_balas_Ioc a b C hlt).mono
    (slopedInterval_subset_Ioc_balas hC _) (slopedInterval_subset_Ioc_balas hC _)

theorem flatInterval_disjoint_slopedInterval [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) (h₁ h₂ : ℕ) :
    Disjoint (flatInterval a b C h₁) (slopedInterval a b C h₂) := by
  rcases lt_trichotomy h₁ h₂ with hlt | rfl | hgt
  · exact (disjoint_balas_Ioc a b C hlt).mono
      (flatInterval_subset_Ioc_balas _ _ _ _) (slopedInterval_subset_Ioc_balas hC _)
  · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.2]
  · exact (disjoint_balas_Ioc a b C hgt).symm.mono
      (flatInterval_subset_Ioc_balas _ _ _ _) (slopedInterval_subset_Ioc_balas hC _)

private lemma exists_step_partition {N : ℕ} (hN : 1 ≤ N) {M u : ℕ → ℝ} (hM0 : M 0 = 0) {z : ℝ}
    (hz : z ∈ Set.Ioc 0 (M (N - 1) + u (N - 1))) : (∃ h < N, z ∈ Set.Ioc (M h) (M h + u h)) ∨
      (∃ h, 1 ≤ h ∧ h < N ∧ z ∈ Set.Ioc (M (h - 1) + u (h - 1)) (M h)) := by
  classical
  let S := (Finset.range N).filter fun h ↦ M h < z
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, hM0 ▸ hz.1⟩
  let h := S.max' ⟨0, h0⟩; have hhS := Finset.mem_filter.mp (S.max'_mem ⟨0, h0⟩)
  by_cases hf : z ≤ M h + u h; · exact Or.inl ⟨h, Finset.mem_range.mp hhS.1, hhS.2, hf⟩
  have hltN : h + 1 < N := by_contra fun hge ↦ by
    have := Finset.mem_range.mp hhS.1
    exact not_lt_of_ge hz.2 (by rw [show N - 1 = h by omega]; exact not_le.mp hf)
  exact Or.inr ⟨h + 1, Nat.le_add_left 1 h, hltN, ⟨by simpa using hf, by_contra fun hgt ↦
    absurd (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltN,
      not_le.mp hgt⟩)) (by omega)⟩⟩

/-- Every `z ∈ Set.Ioc 0 (b : ℝ)` lies in `flatInterval a b C h` (`h < C.card`) or
`slopedInterval a b C h` (`1 ≤ h < C.card`). -/
theorem exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {z : ℝ} (hz : z ∈ Set.Ioc 0 (b : ℝ)) :
    (∃ h < C.card, z ∈ flatInterval a b C h) ∨
      (∃ h, 1 ≤ h ∧ h < C.card ∧ z ∈ slopedInterval a b C h) := by
  let M : ℕ → ℝ := fun h ↦ (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h
  let u : ℕ → ℝ := fun h ↦ (prefixSum a C (h + 1) : ℝ) - coverExcess a b C - M h
  have htop : M (C.card - 1) + u (C.card - 1) = (b : ℝ) := by
    have := hC.nonempty.card_pos; simp only [M, u, add_sub_cancel]
    rw [show C.card - 1 + 1 = C.card by omega, coverExcess_def]; ring
  rcases exists_step_partition hC.nonempty.card_pos (by simp [M, prefixSum_zero,
    guRho_zero hC.isCover]) (htop ▸ hz) with ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
  · exact Or.inl ⟨h, hh, by simpa [flatInterval_def, M, u] using hzf⟩
  · exact Or.inr ⟨h, h1, hh, by simpa [slopedInterval_def, M, u, Nat.sub_add_cancel h1] using hzs⟩

private lemma interval_ite_flat {N : ℕ} {I : ℕ → Set ℝ} (J : ℕ → Set ℝ) (f₂ : ℕ → ℝ) (fb : ℝ)
    {z : ℝ} (hz : 0 < z) (hdisj : ∀ {h₁ h₂}, h₁ ≠ h₂ → Disjoint (I h₁) (I h₂)) {h : ℕ}
    (hh : h < N) (hzm : z ∈ I h) : @ite ℝ (z ≤ 0) (Classical.propDecidable _) 0
      (@dite ℝ (∃ k ∈ Finset.range N, z ∈ I k) (Classical.propDecidable _) (fun hf ↦
        (hf.choose : ℝ)) fun _ ↦ @dite ℝ (∃ k ∈ Finset.Ico 1 N, z ∈ J k)
        (Classical.propDecidable _) (fun hs ↦ f₂ hs.choose) fun _ ↦ fb) = (h : ℝ) := by
  classical
  have hex : ∃ k ∈ Finset.range N, z ∈ I k := ⟨h, Finset.mem_range.mpr hh, hzm⟩
  rw [ite_eq_right_iff.mpr fun hle ↦ absurd hz (not_lt.mpr hle), dite_eq_left hex]; congr 1
  by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec.2 hzm

private lemma interval_ite_sloped {N : ℕ} (I : ℕ → Set ℝ) {J : ℕ → Set ℝ} (f₂ : ℕ → ℝ) (fb : ℝ)
    {z : ℝ} (hz : 0 < z) (hdisjJ : ∀ {h₁ h₂}, 1 ≤ h₁ → 1 ≤ h₂ → h₁ ≠ h₂ → Disjoint (J h₁) (J h₂))
    {h : ℕ} (hdisjIJ : ∀ k, Disjoint (I k) (J h)) (h1 : 1 ≤ h) (hh : h < N) (hzm : z ∈ J h) :
    @ite ℝ (z ≤ 0) (Classical.propDecidable _) 0 (@dite ℝ (∃ k ∈ Finset.range N, z ∈ I k)
      (Classical.propDecidable _) (fun hf ↦ (hf.choose : ℝ)) fun _ ↦ @dite ℝ (∃ k ∈ Finset.Ico 1
        N, z ∈ J k) (Classical.propDecidable _) (fun hs ↦ f₂ hs.choose) fun _ ↦ fb) = f₂ h := by
  classical
  have hex : ∃ k ∈ Finset.Ico 1 N, z ∈ J k := ⟨h, Finset.mem_Ico.mpr ⟨h1, hh⟩, hzm⟩
  rw [ite_eq_right_iff.mpr fun hle ↦ absurd hz (not_lt.mpr hle), dite_eq_right fun ⟨k, _, hzk⟩ ↦
    Set.disjoint_left.mp (hdisjIJ k) hzk hzm, dite_eq_left hex]; congr 1
  by_contra hne; exact Set.disjoint_left.mp
    (hdisjJ (Finset.mem_Ico.mp hex.choose_spec.1).1 h1 hne) hex.choose_spec.2 hzm

/-- The Gu--Nemhauser--Savelsbergh (2000) lifting function parameterized by weight `w : ℝ → ℝ`. -/
noncomputable def gnsLiftingFn (a : ι → ℕ) (b : ℕ) (C : Finset ι) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  @ite ℝ (z ≤ 0) (Classical.propDecidable _) 0 (@dite ℝ (∃ h ∈ Finset.range C.card,
    z ∈ flatInterval a b C h) (Classical.propDecidable _) (fun hf ↦ (hf.choose : ℝ)) fun _ ↦
    @dite ℝ (∃ h ∈ Finset.Ico 1 C.card, z ∈ slopedInterval a b C h) (Classical.propDecidable _)
      (fun hs ↦ (hs.choose : ℝ) - w ((prefixSum a C hs.choose : ℝ) - coverExcess a b C +
        guRho a b C hs.choose - z)) fun _ ↦ liftingFn a b C z)

lemma gnsLiftingFn_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) (w : ℝ → ℝ) (z : ℝ) :
    gnsLiftingFn a b C w z = @ite ℝ (z ≤ 0) (Classical.propDecidable _) 0 (@dite ℝ
      (∃ h ∈ Finset.range C.card, z ∈ flatInterval a b C h) (Classical.propDecidable _)
      (fun hf ↦ (hf.choose : ℝ)) fun _ ↦ @dite ℝ (∃ h ∈ Finset.Ico 1 C.card,
        z ∈ slopedInterval a b C h) (Classical.propDecidable _) (fun hs ↦ (hs.choose : ℝ) -
          w ((prefixSum a C hs.choose : ℝ) - coverExcess a b C + guRho a b C hs.choose - z))
      fun _ ↦ liftingFn a b C z) := by rfl

lemma gnsLiftingFn_eq_zero_of_nonpos (a : ι → ℕ) (b : ℕ) (C : Finset ι) (w : ℝ → ℝ)
    {z : ℝ} (hz : z ≤ 0) : gnsLiftingFn a b C w z = 0 :=
  gnsLiftingFn_def a b C w z ▸ ite_eq_left_iff.mpr fun h ↦ absurd hz h

@[simp] lemma gnsLiftingFn_zero (a : ι → ℕ) (b : ℕ) (C : Finset ι) (w : ℝ → ℝ) :
    gnsLiftingFn a b C w 0 = 0 := gnsLiftingFn_eq_zero_of_nonpos a b C w le_rfl

theorem gnsLiftingFn_eq_of_mem_flatInterval [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) (w : ℝ → ℝ) {h : ℕ} (hh : h < C.card) {z : ℝ}
    (hz : z ∈ flatInterval a b C h) : gnsLiftingFn a b C w z = (h : ℝ) :=
  gnsLiftingFn_def a b C w z ▸ interval_ite_flat (slopedInterval a b C)
    (fun k ↦ (k : ℝ) - w ((prefixSum a C k : ℝ) - coverExcess a b C + guRho a b C k - z))
    (liftingFn a b C z) (flatInterval_subset_Ioc hC hh hz).1
    (flatInterval_disjoint_flatInterval a b C) hh hz

theorem gnsLiftingFn_eq_of_mem_slopedInterval [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) (w : ℝ → ℝ) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card) {z : ℝ}
    (hz : z ∈ slopedInterval a b C h) : gnsLiftingFn a b C w z =
      (h : ℝ) - w ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - z) :=
  gnsLiftingFn_def a b C w z ▸ interval_ite_sloped (flatInterval a b C)
    (fun k ↦ (k : ℝ) - w ((prefixSum a C k : ℝ) - coverExcess a b C + guRho a b C k - z)) _
    (slopedInterval_subset_Ioc hC h1 hh hz).1
    (fun _ _ hne ↦ slopedInterval_disjoint_slopedInterval hC hne)
    (fun k ↦ flatInterval_disjoint_slopedInterval hC k h) h1 hh hz

private lemma gnsLiftingFn_eq_liftingFn_of_gt [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) (w : ℝ → ℝ) {z : ℝ} (hz : (b : ℝ) < z) :
    gnsLiftingFn a b C w z = liftingFn a b C z := by
  classical
  rw [gnsLiftingFn_def, ite_eq_right_iff.mpr fun h ↦ absurd ((Nat.cast_nonneg b).trans_lt hz)
    (not_lt.mpr h), dite_eq_right fun ⟨_, hk, hzk⟩ ↦ not_lt_of_ge (flatInterval_subset_Ioc hC
      (Finset.mem_range.mp hk) hzk).2 hz, dite_eq_right fun ⟨_, hk, hzk⟩ ↦ not_lt_of_ge
      (slopedInterval_subset_Ioc hC (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 hzk).2 hz]

private lemma mem_Ico_sloped_arg {a : ι → ℕ} {b : ℕ} {C : Finset ι} {h : ℕ} (h1 : 1 ≤ h) {z : ℝ}
    (hz : z ∈ slopedInterval a b C h) : (prefixSum a C h : ℝ) - coverExcess a b C +
      guRho a b C h - z ∈ Set.Ico 0 (guRho a b C 1) :=
  ⟨by linarith [(mem_slopedInterval_iff.mp hz).2],
    by linarith [(mem_slopedInterval_iff.mp hz).1, guRho_antitone a b C h1]⟩

theorem gnsLiftingFn_le_liftingFn [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {w : ℝ → ℝ} (hw : ∀ x ∈ Set.Ico 0 (guRho a b C 1), 0 ≤ w x)
    {z : ℝ} (hz : 0 ≤ z) : gnsLiftingFn a b C w z ≤ liftingFn a b C z := by
  rcases eq_or_lt_of_le hz with rfl | hzp; · simpa using liftingFn_nonneg hC.isCover le_rfl
  by_cases hzb : z ≤ (b : ℝ); swap; · rw [gnsLiftingFn_eq_liftingFn_of_gt hC w (not_le.mp hzb)]
  rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC ⟨hzp, hzb⟩ with
    ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
  · have hb := flatInterval_subset_Ioc_balas a b C h hzf; rw [gnsLiftingFn_eq_of_mem_flatInterval
      hC w hh hzf, balas_liftingFn_eq_of_mem_Ioc hh hb.1 hb.2]
  · have hb := slopedInterval_subset_Ioc_balas hC h hzs; rw [gnsLiftingFn_eq_of_mem_slopedInterval
      hC w h1 hh hzs, balas_liftingFn_eq_of_mem_Ioc hh hb.1 hb.2]
    linarith [hw _ (mem_Ico_sloped_arg h1 hzs)]

theorem gnsLiftingFn_nonneg [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {w : ℝ → ℝ} (hw : ∀ x ∈ Set.Ico 0 (guRho a b C 1), w x ≤ 1)
    {z : ℝ} (hz : 0 ≤ z) : 0 ≤ gnsLiftingFn a b C w z := by
  rcases eq_or_lt_of_le hz with rfl | hzp; · rw [gnsLiftingFn_zero]
  by_cases hzb : z ≤ (b : ℝ); swap
  · rw [gnsLiftingFn_eq_liftingFn_of_gt hC w (not_le.mp hzb)]
    exact liftingFn_nonneg hC.isCover hz
  rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC ⟨hzp, hzb⟩ with
    ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
  · rw [gnsLiftingFn_eq_of_mem_flatInterval hC w hh hzf]; exact Nat.cast_nonneg h
  · rw [gnsLiftingFn_eq_of_mem_slopedInterval hC w h1 hh hzs]
    linarith [hw _ (mem_Ico_sloped_arg h1 hzs), Nat.one_le_cast (α := ℝ).mpr h1]

end GNSParametersAndIntervals

section StepSequenceAndGNS
variable {ι : Type*}

/-- Prefix sum $M_h = \sum_{i < h} (u_i + v_i)$ for a generalized step-interval sequence. -/
def stepPrefixSum (u v : ℕ → ℝ) (h : ℕ) : ℝ := ∑ i ∈ Finset.range h, (u i + v i)

lemma stepPrefixSum_def (u v : ℕ → ℝ) (h : ℕ) :
    stepPrefixSum u v h = ∑ i ∈ Finset.range h, (u i + v i) := by rfl

@[simp] lemma stepPrefixSum_zero (u v : ℕ → ℝ) : stepPrefixSum u v 0 = 0 := by
  rw [stepPrefixSum_def, Finset.range_zero, Finset.sum_empty]

lemma stepPrefixSum_succ (u v : ℕ → ℝ) (h : ℕ) :
    stepPrefixSum u v (h + 1) = stepPrefixSum u v h + u h + v h := by
  rw [stepPrefixSum_def, Finset.sum_range_succ, stepPrefixSum_def, add_assoc]

lemma stepPrefixSum_mono {u v : ℕ → ℝ} (huv : ∀ i, 0 ≤ u i + v i) :
    Monotone (stepPrefixSum u v) := fun _ _ hh ↦ stepPrefixSum_def u v _ ▸
  stepPrefixSum_def u v _ ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hh)
    fun i _ _ ↦ huv i

/-- Generalized step-sequence lifting function on `[0, stepPrefixSum u v (N - 1) + u (N - 1)]`. -/
noncomputable def stepLiftingFn (N : ℕ) (u v : ℕ → ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  @ite ℝ (z ≤ 0) (Classical.propDecidable _) 0 (@dite ℝ (∃ h ∈ Finset.range N,
    z ∈ Set.Ioc (stepPrefixSum u v h) (stepPrefixSum u v h + u h)) (Classical.propDecidable _)
    (fun hf ↦ (hf.choose : ℝ)) fun _ ↦ @dite ℝ (∃ h ∈ Finset.Ico 1 N,
      z ∈ Set.Ioc (stepPrefixSum u v (h - 1) + u (h - 1)) (stepPrefixSum u v h))
      (Classical.propDecidable _) (fun hs ↦ (hs.choose : ℝ) - w (stepPrefixSum u v hs.choose - z))
      fun _ ↦ 0)

lemma stepLiftingFn_def (N : ℕ) (u v : ℕ → ℝ) (w : ℝ → ℝ) (z : ℝ) :
    stepLiftingFn N u v w z = @ite ℝ (z ≤ 0) (Classical.propDecidable _) 0 (@dite ℝ
      (∃ h ∈ Finset.range N, z ∈ Set.Ioc (stepPrefixSum u v h) (stepPrefixSum u v h + u h))
      (Classical.propDecidable _) (fun hf ↦ (hf.choose : ℝ)) fun _ ↦ @dite ℝ
        (∃ h ∈ Finset.Ico 1 N, z ∈ Set.Ioc (stepPrefixSum u v (h - 1) + u (h - 1))
          (stepPrefixSum u v h)) (Classical.propDecidable _)
        (fun hs ↦ (hs.choose : ℝ) - w (stepPrefixSum u v hs.choose - z)) fun _ ↦ 0) := by rfl

lemma stepLiftingFn_eq_zero_of_nonpos (N : ℕ) (u v : ℕ → ℝ) (w : ℝ → ℝ) {z : ℝ} (hz : z ≤ 0) :
    stepLiftingFn N u v w z = 0 :=
  stepLiftingFn_def N u v w z ▸ ite_eq_left_iff.mpr fun h ↦ absurd hz h

@[simp] lemma stepLiftingFn_zero (N : ℕ) (u v : ℕ → ℝ) (w : ℝ → ℝ) :
    stepLiftingFn N u v w 0 = 0 := stepLiftingFn_eq_zero_of_nonpos N u v w le_rfl

private lemma stepPrefixSum_nonneg {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ℕ) : 0 ≤ stepPrefixSum u v h :=
  stepPrefixSum_zero u v ▸ stepPrefixSum_mono (fun i ↦ add_nonneg (hu i) (hv i)) (Nat.zero_le h)

private lemma step_flat_disjoint {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {h₁ h₂ : ℕ} (hne : h₁ ≠ h₂) : Disjoint (Set.Ioc (stepPrefixSum u v h₁)
      (stepPrefixSum u v h₁ + u h₁))
      (Set.Ioc (stepPrefixSum u v h₂) (stepPrefixSum u v h₂ + u h₂)) := by
  wlog hlt : h₁ < h₂; · exact (this hu hv hne.symm (by omega)).symm
  exact Set.disjoint_left.mpr fun _ a b ↦ by
    have hm := stepPrefixSum_mono (fun i ↦ add_nonneg (hu i) (hv i)) hlt
    rw [stepPrefixSum_succ] at hm; linarith [a.2, b.1, hv h₁]

private lemma step_sloped_disjoint {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {h₁ h₂ : ℕ} (h1 : 1 ≤ h₁) (h2 : 1 ≤ h₂) (hne : h₁ ≠ h₂) :
    Disjoint (Set.Ioc (stepPrefixSum u v (h₁ - 1) + u (h₁ - 1)) (stepPrefixSum u v h₁))
      (Set.Ioc (stepPrefixSum u v (h₂ - 1) + u (h₂ - 1)) (stepPrefixSum u v h₂)) := by
  wlog hlt : h₁ < h₂; · exact (this hu hv h2 h1 hne.symm (by omega)).symm
  exact Set.disjoint_left.mpr fun _ a b ↦ by
    have hm := stepPrefixSum_mono (fun i ↦ add_nonneg (hu i) (hv i)) (show h₁ ≤ h₂ - 1 by omega)
    linarith [a.2, b.1, hu (h₂ - 1)]

private lemma step_flat_sloped_disjoint {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {h₁ h₂ : ℕ} (h2 : 1 ≤ h₂) : Disjoint (Set.Ioc (stepPrefixSum u v h₁)
      (stepPrefixSum u v h₁ + u h₁))
      (Set.Ioc (stepPrefixSum u v (h₂ - 1) + u (h₂ - 1)) (stepPrefixSum u v h₂)) :=
  Set.disjoint_left.mpr fun _ a b ↦ by
    have hm := stepPrefixSum_mono fun i ↦ add_nonneg (hu i) (hv i)
    rcases lt_trichotomy h₁ (h₂ - 1) with hlt | rfl | hgt
    · have := hm hlt; rw [stepPrefixSum_succ] at this; linarith [a.2, b.1, hv h₁, hu (h₂ - 1)]
    · linarith [a.2, b.1]
    · have := hm (show h₂ ≤ h₁ by omega); linarith [a.1, b.2]

theorem stepLiftingFn_eq_of_mem_flat {N : ℕ} {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (w : ℝ → ℝ) {h : ℕ} (hh : h < N) {z : ℝ}
    (hz : z ∈ Set.Ioc (stepPrefixSum u v h) (stepPrefixSum u v h + u h)) :
    stepLiftingFn N u v w z = (h : ℝ) :=
  stepLiftingFn_def N u v w z ▸ interval_ite_flat
    (fun k ↦ Set.Ioc (stepPrefixSum u v (k - 1) + u (k - 1)) (stepPrefixSum u v k))
    (fun k ↦ (k : ℝ) - w (stepPrefixSum u v k - z)) 0
    (lt_of_le_of_lt (stepPrefixSum_nonneg hu hv h) hz.1) (step_flat_disjoint hu hv) hh hz

theorem stepLiftingFn_eq_of_mem_sloped {N : ℕ} {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (w : ℝ → ℝ) {h : ℕ} (h1 : 1 ≤ h) (hh : h < N) {z : ℝ}
    (hz : z ∈ Set.Ioc (stepPrefixSum u v (h - 1) + u (h - 1)) (stepPrefixSum u v h)) :
    stepLiftingFn N u v w z = (h : ℝ) - w (stepPrefixSum u v h - z) :=
  stepLiftingFn_def N u v w z ▸ interval_ite_sloped
    (fun k ↦ Set.Ioc (stepPrefixSum u v k) (stepPrefixSum u v k + u k))
    (fun k ↦ (k : ℝ) - w (stepPrefixSum u v k - z)) _
    (lt_of_le_of_lt (add_nonneg (stepPrefixSum_nonneg hu hv (h - 1)) (hu (h - 1))) hz.1)
    (step_sloped_disjoint hu hv) (fun _ ↦ step_flat_sloped_disjoint hu hv h1) h1 hh hz

private lemma step_sloped_arg_mem {u v : ℕ → ℝ} (hv_anti : Antitone v) {h : ℕ} (h1 : 1 ≤ h)
    {z : ℝ} (hz : z ∈ Set.Ioc (stepPrefixSum u v (h - 1) + u (h - 1)) (stepPrefixSum u v h)) :
    stepPrefixSum u v h - z ∈ Set.Ico 0 (v 0) := by
  have hm := stepPrefixSum_succ u v (h - 1); rw [show h - 1 + 1 = h by omega] at hm
  exact ⟨sub_nonneg.mpr hz.2, by linarith [hz.1, hv_anti (Nat.zero_le (h - 1))]⟩

private lemma le_stepLiftingFn_of_lt {N : ℕ} (hN : 1 ≤ N) {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (hv_anti : Antitone v) {w : ℝ → ℝ} (hw : ∀ x ∈ Set.Ico 0 (v 0), w x ≤ 1)
    {k : ℕ} {z : ℝ} (hzl : stepPrefixSum u v k < z)
    (hzr : z ≤ stepPrefixSum u v (N - 1) + u (N - 1)) : (k : ℝ) ≤ stepLiftingFn N u v w z := by
  have hM := stepPrefixSum_mono fun i ↦ add_nonneg (hu i) (hv i)
  rcases exists_step_partition hN (stepPrefixSum_zero u v)
    ⟨lt_of_le_of_lt (stepPrefixSum_nonneg hu hv k) hzl, hzr⟩ with ⟨r, hrN, hr⟩ | ⟨r, hr1, hrN, hr⟩
  · rw [stepLiftingFn_eq_of_mem_flat hu hv w hrN hr]
    exact Nat.cast_le.mpr (Nat.le_of_not_lt fun hlt ↦ by
      have hm := hM hlt; rw [stepPrefixSum_succ] at hm; linarith [hr.2, hv r])
  · rw [stepLiftingFn_eq_of_mem_sloped hu hv w hr1 hrN hr]
    have : (k : ℝ) + 1 ≤ r := by
      exact_mod_cast Nat.lt_of_not_le fun hle ↦ by linarith [hM hle, hr.2]
    linarith [hw _ (step_sloped_arg_mem hv_anti hr1 hr)]

private lemma stepPrefixSum_add_le {u v : ℕ → ℝ} (hu_anti : Antitone u) (hv_anti : Antitone v)
    (a b : ℕ) : stepPrefixSum u v (a + b) ≤ stepPrefixSum u v a + stepPrefixSum u v b := by
  rw [stepPrefixSum_def, Finset.sum_range_add, stepPrefixSum_def, stepPrefixSum_def]
  exact add_le_add_right (Finset.sum_le_sum fun i _ ↦
    add_le_add (hu_anti (Nat.le_add_left i a)) (hv_anti (Nat.le_add_left i a))) _

private lemma stepPrefixSum_add_sub_le {u v : ℕ → ℝ} (hu_anti : Antitone u) (hv_anti : Antitone v)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    stepPrefixSum u v (a + b - 1) + u 0 + v 0 ≤ stepPrefixSum u v a + stepPrefixSum u v b := by
  have hsum (f : ℕ → ℝ) (hf : Antitone f) : f 0 + ∑ i ∈ Finset.range (a + b - 1), f i ≤
      ∑ i ∈ Finset.range a, f i + ∑ i ∈ Finset.range b, f i := by
    rw [show a + b - 1 = a + (b - 1) by omega, Finset.sum_range_add]
    conv_rhs => rw [show b = b - 1 + 1 by omega, Finset.sum_range_succ']
    linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.range (b - 1)) ↦
      hf (show i + 1 ≤ a + i by omega)]
  simp only [stepPrefixSum_def, Finset.sum_add_distrib]; linarith [hsum u hu_anti, hsum v hv_anti]

/-- Superadditivity of `stepLiftingFn` when `v 0 = 0` (empty sloped intervals). -/
theorem stepLiftingFn_isSuperadditiveOn_of_v_zero {N : ℕ} (hN : 1 ≤ N) {u v : ℕ → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hv_nn : ∀ i, 0 ≤ v i) (hu_anti : Antitone u) (hv_anti : Antitone v)
    (hv0 : v 0 = 0) (w : ℝ → ℝ) :
    PaperLib.Function.IsSuperadditiveOn (stepLiftingFn N u v w)
      (Set.Icc 0 (stepPrefixSum u v (N - 1) + u (N - 1))) := by
  have no_sl {z} (hz : z ∈ Set.Icc 0 (stepPrefixSum u v (N - 1) + u (N - 1))) (hzp : 0 < z) :
      ∃ h < N, z ∈ Set.Ioc (stepPrefixSum u v h) (stepPrefixSum u v h + u h) :=
    (exists_step_partition hN (stepPrefixSum_zero u v) ⟨hzp, hz.2⟩).elim id fun ⟨h, _, _, hs⟩ ↦
      by rw [show h = h - 1 + 1 by omega, stepPrefixSum_succ, le_antisymm (hv0 ▸ hv_anti
        (Nat.zero_le _)) (hv_nn _), add_zero] at hs; exact absurd hs.2 (not_le_of_gt hs.1)
  rw [PaperLib.Function.isSuperadditiveOn_iff]; intro z₁ hz₁ z₂ hz₂ hz₃
  rcases eq_or_lt_of_le hz₁.1 with rfl | hz₁p; · simp
  rcases eq_or_lt_of_le hz₂.1 with rfl | hz₂p; · simp
  obtain ⟨h₁, hh₁, hz₁f⟩ := no_sl hz₁ hz₁p; obtain ⟨h₂, hh₂, hz₂f⟩ := no_sl hz₂ hz₂p
  rw [stepLiftingFn_eq_of_mem_flat hu_nn hv_nn w hh₁ hz₁f,
    stepLiftingFn_eq_of_mem_flat hu_nn hv_nn w hh₂ hz₂f]
  simpa using le_stepLiftingFn_of_lt hN hu_nn hv_nn hv_anti (fun _ hx ↦ absurd (hv0 ▸ hx).2
    (not_lt_of_ge hx.1)) (lt_of_le_of_lt (stepPrefixSum_add_le hu_anti hv_anti h₁ h₂)
      (add_lt_add hz₁f.1 hz₂f.1)) hz₃.2

/-- **Gu--Nemhauser--Savelsbergh (2000) generalized step-sequence superadditivity theorem**. -/
theorem stepLiftingFn_isSuperadditiveOn {N : ℕ} (hN : 1 ≤ N) {u v : ℕ → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hv_nn : ∀ i, 0 ≤ v i) (hu_anti : Antitone u) (hv_anti : Antitone v)
    (hv0 : 0 < v 0) {k : ℝ} (hk : k ∈ Set.Icc 0 (1 / v 0))
    (hk_cond : v 0 ≤ u 0 ∨ 1 / (v 0 + 2 * u 0) ≤ k) :
    PaperLib.Function.IsSuperadditiveOn
      (stepLiftingFn N u v fun x ↦ k * x + (1 - k * v 0) / 2)
      (Set.Icc 0 (stepPrefixSum u v (N - 1) + u (N - 1))) := by
  let w : ℝ → ℝ := fun x ↦ k * x + (1 - k * v 0) / 2; let M := stepPrefixSum u v
  change PaperLib.Function.IsSuperadditiveOn (stepLiftingFn N u v w)
    (Set.Icc 0 (M (N - 1) + u (N - 1)))
  have hM_mono := stepPrefixSum_mono fun i ↦ add_nonneg (hu_nn i) (hv_nn i)
  have hkv0 : k * v 0 ≤ 1 := (le_div_iff₀ hv0).mp hk.2
  have hw_nn : ∀ x ∈ Set.Ico 0 (v 0), 0 ≤ w x := fun _ hx ↦ by dsimp [w]; nlinarith [hk.1, hx.1]
  have hw_le1 : ∀ x ∈ Set.Ico 0 (v 0), w x ≤ 1 := fun _ hx ↦ by dsimp [w]; nlinarith [hk.1, hx.2]
  have hw_mono : Monotone w := fun _ _ hx ↦ by dsimp [w]; nlinarith [hk.1]
  have hflat {h} (hh : h < N) {z} := stepLiftingFn_eq_of_mem_flat hu_nn hv_nn w hh (z := z)
  have hsloped {h} (h1 : 1 ≤ h) (hh : h < N) {z} :=
    stepLiftingFn_eq_of_mem_sloped hu_nn hv_nn w h1 hh (z := z)
  have hlow_lt {r} {z} := le_stepLiftingFn_of_lt hN hu_nn hv_nn hv_anti hw_le1 (k := r) (z := z)
  have hsloped_bd {m : ℕ} {z y δ : ℝ} (hm1 : 1 ≤ m) (hmN : m < N) (hlow : M (m - 1) +
      u (m - 1) < z) (hz : z ≤ M (N - 1) + u (N - 1)) (hMy : M m - z ≤ y) (hδ0 : 0 ≤ δ)
      (hδ : w y ≤ δ) : (m : ℝ) - δ ≤ stepLiftingFn N u v w z := by
    by_cases hgt : M m < z; · linarith [hlow_lt hgt hz]
    rw [hsloped hm1 hmN ⟨hlow, not_lt.mp hgt⟩]; linarith [hw_mono hMy]
  have flat_sloped {h₁ h₂ : ℕ} {a b : ℝ} (hh₁ : h₁ < N) (h2 : 1 ≤ h₂) (hh₂ : h₂ < N)
      (ha : a ∈ Set.Ioc (M h₁) (M h₁ + u h₁)) (hb : b ∈ Set.Ioc (M (h₂ - 1) + u (h₂ - 1)) (M h₂))
      (hab : a + b ≤ M (N - 1) + u (N - 1)) :
      stepLiftingFn N u v w a + stepLiftingFn N u v w b ≤ stepLiftingFn N u v w (a + b) := by
    rw [hflat hh₁ ha, hsloped h2 hh₂ hb]
    have hsub1 : M (h₁ + h₂ - 1) ≤ M h₁ + M (h₂ - 1) :=
      (by omega : h₁ + h₂ - 1 = h₁ + (h₂ - 1)) ▸ stepPrefixSum_add_le hu_anti hv_anti _ _
    have hh12 : h₁ + h₂ < N := by_contra fun _ ↦ by
      linarith [hM_mono (show N - 1 ≤ h₁ + h₂ - 1 by omega), ha.1, hb.1,
        hu_anti (show h₂ - 1 ≤ N - 1 by omega)]
    have hMy : M (h₁ + h₂) - (a + b) ≤ M h₂ - b := by
      rw [add_comm h₁ h₂]; linarith [stepPrefixSum_add_le hu_anti hv_anti h₂ h₁, ha.1]
    linarith [hsloped_bd (by omega) hh12 (by
        linarith [ha.1, hb.1, hu_anti (show h₂ - 1 ≤ h₁ + h₂ - 1 by omega)]) hab hMy
      (hw_nn _ (step_sloped_arg_mem hv_anti h2 hb)) le_rfl, Nat.cast_add (R := ℝ) h₁ h₂]
  rw [PaperLib.Function.isSuperadditiveOn_iff]; intro z₁ hz₁ z₂ hz₂ hz₃
  rcases eq_or_lt_of_le hz₁.1 with rfl | hz₁p; · simp
  rcases eq_or_lt_of_le hz₂.1 with rfl | hz₂p; · simp
  rcases exists_step_partition hN (stepPrefixSum_zero u v) ⟨hz₁p, hz₁.2⟩ with
    ⟨h₁, hh₁, hz₁f⟩ | ⟨h₁, h1, hh₁, hz₁s⟩ <;>
    rcases exists_step_partition hN (stepPrefixSum_zero u v) ⟨hz₂p, hz₂.2⟩ with
      ⟨h₂, hh₂, hz₂f⟩ | ⟨h₂, h2, hh₂, hz₂s⟩
  · rw [hflat hh₁ hz₁f, hflat hh₂ hz₂f]; simpa using hlow_lt (lt_of_le_of_lt
      (stepPrefixSum_add_le hu_anti hv_anti h₁ h₂) (add_lt_add hz₁f.1 hz₂f.1)) hz₃.2
  · exact flat_sloped hh₁ h2 hh₂ hz₁f hz₂s hz₃.2
  · rw [add_comm (stepLiftingFn N u v w z₁), add_comm z₁ z₂]
    exact flat_sloped hh₂ h1 hh₁ hz₂f hz₁s (by linarith [hz₃.2])
  · rw [hsloped h1 hh₁ hz₁s, hsloped h2 hh₂ hz₂s]
    let y₁ := M h₁ - z₁; let y₂ := M h₂ - z₂
    have hm_sub : M (h₁ + h₂ - 2) ≤ M (h₁ - 1) + M (h₂ - 1) :=
      (by omega : h₁ + h₂ - 2 = (h₁ - 1) + (h₂ - 1)) ▸ stepPrefixSum_add_le hu_anti hv_anti _ _
    have hh12_le : h₁ + h₂ ≤ N := by_contra fun _ ↦ by
      linarith [hM_mono (show N - 1 ≤ h₁ + h₂ - 2 by omega), hm_sub, hz₁s.1, hz₂s.1,
        hu_anti (show h₁ - 1 ≤ N - 1 by omega), hu_nn (h₂ - 1), hz₃.2]
    have hD := stepPrefixSum_add_sub_le hu_anti hv_anti h1 h2
    have hu_last := hu_anti (Nat.zero_le (h₁ + h₂ - 1))
    by_cases hy_lt : y₁ + y₂ < v 0
    · have hh12_lt : h₁ + h₂ < N := by_contra fun _ ↦ by
        rw [show h₁ + h₂ = N by omega] at hD hu_last; linarith [hz₃.2]
      linarith [hsloped_bd (by omega) hh12_lt (by linarith) hz₃.2
        (by linarith [stepPrefixSum_add_le hu_anti hv_anti h₁ h₂])
        (add_nonneg (hw_nn _ (step_sloped_arg_mem hv_anti h1 hz₁s))
          (hw_nn _ (step_sloped_arg_mem hv_anti h2 hz₂s)))
        (show w (y₁ + y₂) ≤ w y₁ + w y₂ by dsimp [w]; linarith), Nat.cast_add (R := ℝ) h₁ h₂]
    · have hw_sum : 1 ≤ w y₁ + w y₂ := by dsimp [w]; nlinarith [hk.1, not_lt.mp hy_lt]
      have hcast : ((h₁ + h₂ - 1 : ℕ) : ℝ) = h₁ + h₂ - 1 := by rw [Nat.cast_sub (by omega)]; simp
      by_cases hgt : M (h₁ + h₂ - 1) < z₁ + z₂; · linarith [hlow_lt hgt hz₃.2, hcast]
      rw [hsloped (by omega) (by omega) ⟨by
        rw [show h₁ + h₂ - 1 - 1 = h₁ + h₂ - 2 by omega]
        linarith [hm_sub, hz₁s.1, hz₂s.1, hu_nn (h₂ - 1),
          hu_anti (show h₁ - 1 ≤ h₁ + h₂ - 2 by omega)], not_lt.mp hgt⟩, hcast]
      rcases hk_cond with hvu | hk_lo
      · have hm (n) (hn : 1 ≤ n) : M n = M (n - 1) + u (n - 1) + v (n - 1) := by
          simpa [Nat.sub_add_cancel hn] using stepPrefixSum_succ u v (n - 1)
        linarith [hm h₁ h1, hm h₂ h2, hz₁s.1, hz₂s.1, hv_anti (Nat.zero_le (h₁ - 1)),
          hv_anti (Nat.zero_le (h₂ - 1))]
      · have := (div_le_iff₀ (by linarith [hu_nn 0])).mp hk_lo; have := mul_le_mul_of_nonneg_left
          (show u 0 ≤ M h₁ + M h₂ - M (h₁ + h₂ - 1) - v 0 by linarith) hk.1; dsimp [w]; linarith

/-- Bridge equating `gnsLiftingFn a b C w` with `stepLiftingFn C.card u v w` on `[0, b]`. -/
theorem gnsLiftingFn_eq_stepLiftingFn [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) (w : ℝ → ℝ) :
    let u : ℕ → ℝ := fun k ↦ (sortedWeights a C k : ℝ) - guRho a b C k
    let v : ℕ → ℝ := fun k ↦ guRho a b C (k + 1)
    stepPrefixSum u v (C.card - 1) + u (C.card - 1) = (b : ℝ) ∧
      ∀ z ∈ Set.Icc 0 (b : ℝ), gnsLiftingFn a b C w z = stepLiftingFn C.card u v w z := by
  intro u v
  have hM (h : ℕ) : stepPrefixSum u v h = (prefixSum a C h : ℝ) - coverExcess a b C +
      guRho a b C h := by induction h with
    | zero => simp [prefixSum_zero, guRho_zero hC.isCover]
    | succ h ih => rw [stepPrefixSum_succ, ih, prefixSum_succ, Nat.cast_add]; dsimp [u, v]; ring
  have hMu (h : ℕ) : stepPrefixSum u v h + u h = (prefixSum a C (h + 1) : ℝ) -
      coverExcess a b C := by rw [hM h, prefixSum_succ, Nat.cast_add]; dsimp [u]; ring
  refine ⟨by rw [hMu (C.card - 1), show C.card - 1 + 1 = C.card by
    have := hC.nonempty.card_pos; omega, coverExcess_def]; ring, fun z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hzpos; · simp
  have hu_nn (i) : 0 ≤ u i := sub_nonneg.mpr (guRho_le_sortedWeights hC i)
  have hv_nn (i) : 0 ≤ v i := guRho_nonneg a b C (i + 1)
  rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC ⟨hzpos, hz.2⟩ with
    ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
  · rw [gnsLiftingFn_eq_of_mem_flatInterval hC w hh hzf, mem_flatInterval_iff, ← hM h, ← hMu h]
      at *; exact (stepLiftingFn_eq_of_mem_flat hu_nn hv_nn w hh hzf).symm
  · rw [gnsLiftingFn_eq_of_mem_slopedInterval hC w h1 hh hzs]
    have hMu' := hMu (h - 1); rw [show h - 1 + 1 = h by omega] at hMu'
    rw [mem_slopedInterval_iff, ← hM h, ← hMu'] at hzs
    rw [stepLiftingFn_eq_of_mem_sloped hu_nn hv_nn w h1 hh hzs, hM h]

/-- Standard GNS linear weight $w_{\mathrm{GNS}}(x) = x / \rho_1$. -/
noncomputable def gnsStandardWeight (a : ι → ℕ) (b : ℕ) (C : Finset ι) (x : ℝ) : ℝ :=
  x / guRho a b C 1

lemma gnsStandardWeight_def (a : ι → ℕ) (b : ℕ) (C : Finset ι) (x : ℝ) :
    gnsStandardWeight a b C x = x / guRho a b C 1 := by rfl

/-- **Gu--Nemhauser--Savelsbergh (2000) superadditivity theorem**. -/
theorem gnsLiftingFn_superadditiveOn_gns [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) :
    PaperLib.Function.IsSuperadditiveOn
      (gnsLiftingFn a b C (gnsStandardWeight a b C)) (Set.Icc 0 (b : ℝ)) := by
  let u : ℕ → ℝ := fun k ↦ (sortedWeights a C k : ℝ) - guRho a b C k
  let v : ℕ → ℝ := fun k ↦ guRho a b C (k + 1)
  have hu_nn (i) : 0 ≤ u i := sub_nonneg.mpr (guRho_le_sortedWeights hC i)
  have hv_nn (i) : 0 ≤ v i := guRho_nonneg a b C (i + 1)
  have hu_anti : Antitone u := fun i j hi ↦ by
    have eqm (k : ℕ) : u k = min (sortedWeights a C k : ℝ) ((sortedWeights a C 0 : ℝ) -
        coverExcess a b C) := by
      dsimp [u]; rw [guRho_def]; simp only [max_def, min_def]; split_ifs <;> linarith
    rw [eqm, eqm]; exact min_le_min (Nat.cast_le.mpr (sortedWeights_antitone a C hi)) le_rfl
  have hv_anti : Antitone v := fun _ _ hi ↦ guRho_antitone a b C (Nat.add_le_add_right hi 1)
  obtain ⟨htop, heq⟩ := gnsLiftingFn_eq_stepLiftingFn hC (gnsStandardWeight a b C)
  rw [PaperLib.Function.isSuperadditiveOn_iff]; intro x hx y hy hxy
  rw [heq x hx, heq y hy, heq (x + y) hxy]
  refine (PaperLib.Function.isSuperadditiveOn_iff _ _).mp ?_ (htop ▸ hx) (htop ▸ hy) (htop ▸ hxy)
  rcases eq_or_lt_of_le (guRho_nonneg a b C 1) with hr0 | hrpos
  · exact stepLiftingFn_isSuperadditiveOn_of_v_zero hC.nonempty.card_pos hu_nn hv_nn
      hu_anti hv_anti hr0.symm _
  · have hv0 : 0 < v 0 := hrpos
    rw [show gnsStandardWeight a b C = fun z ↦ (1 / v 0) * z + (1 - (1 / v 0) * v 0) / 2 by
      ext z; rw [gnsStandardWeight_def]; field_simp [hv0.ne']; ring]
    exact stepLiftingFn_isSuperadditiveOn hC.nonempty.card_pos hu_nn hv_nn hu_anti hv_anti hv0
      ⟨div_nonneg zero_le_one hv0.le, le_rfl⟩
      (Or.inr (one_div_le_one_div_of_le hv0 (by linarith [hu_nn 0])))

/-- **Gu--Nemhauser--Savelsbergh (2000) undominatedness theorem**. -/
theorem gnsLiftingFn_undominated_gns [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) :
    IsUndominatedLiftingFn a b C (gnsLiftingFn a b C (gnsStandardWeight a b C)) := by
  let g := gnsLiftingFn a b C (gnsStandardWeight a b C)
  refine isUndominatedLiftingFn_iff.mpr ⟨gnsLiftingFn_superadditiveOn_gns hC,
    fun z hz ↦ gnsLiftingFn_le_liftingFn hC (fun _ hx ↦ gnsStandardWeight_def a b C _ ▸
      div_nonneg hx.1 (guRho_nonneg a b C 1)) hz.1, fun g' hg'_sup hg'_le hg_le' z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hzpos
  · have h0 := (PaperLib.Function.isSuperadditiveOn_iff g' _).mp hg'_sup hz hz (by simp)
    rw [add_zero] at h0; linarith [hg_le' 0 hz, gnsLiftingFn_zero a b C (gnsStandardWeight a b C)]
  rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC ⟨hzpos, hz.2⟩ with
    ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
  · have hb := flatInterval_subset_Ioc_balas a b C h hzf
    linarith [(hg'_le z hz).trans_eq (balas_liftingFn_eq_of_mem_Ioc hh hb.1 hb.2),
      gnsLiftingFn_eq_of_mem_flatInterval hC (gnsStandardWeight a b C) hh hzf, hg_le' z hz]
  · have hb := slopedInterval_subset_Ioc_balas hC h hzs; have hzm := mem_slopedInterval_iff.mp hzs
    have hrp : 0 < guRho a b C h := slopedInterval_nonempty_iff.mp ⟨z, hzs⟩
    have hr1 : 0 < guRho a b C 1 := lt_of_lt_of_le hrp (guRho_antitone a b C h1)
    rcases eq_or_lt_of_le hzm.2 with hzr | _
    · have : g z = (h : ℝ) := by dsimp [g]; rw [gnsLiftingFn_eq_of_mem_slopedInterval hC _ h1 hh
        hzs, hzr, sub_self, gnsStandardWeight_def, zero_div, sub_zero]
      linarith [(hg'_le z hz).trans_eq (balas_liftingFn_eq_of_mem_Ioc hh hb.1 hb.2), hg_le' z hz]
    · let z' := (prefixSum a C 1 : ℝ) - coverExcess a b C +
        ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - z)
      have hz's : z' ∈ slopedInterval a b C 1 := mem_slopedInterval_iff.mpr
        ⟨by dsimp [z']; linarith, by dsimp [z']; linarith [hzm.1, guRho_antitone a b C h1]⟩
      have hz'_Ioc := slopedInterval_subset_Ioc hC le_rfl (lt_of_le_of_lt h1 hh) hz's
      have hz_sum : z + z' = (prefixSum a C (h + 1) : ℝ) - coverExcess a b C := by
        dsimp [z']; rw [prefixSum_succ a C h, Nat.cast_add,
          show prefixSum a C 1 = sortedWeights a C 0 by simp [prefixSum_succ],
          guRho_eq_of_pos hrp]; ring
      have hsm : z + z' ∈ Set.Icc 0 (b : ℝ) := ⟨add_nonneg hz.1 hz'_Ioc.1.le, by
        rw [hz_sum, coverExcess_def]; linarith [Nat.cast_le (α := ℝ).mpr (prefixSum_mono a C hh)]⟩
      have hg_sum : g z + g z' = (h : ℝ) := by
        dsimp [g]; rw [gnsLiftingFn_eq_of_mem_slopedInterval hC _ h1 hh hzs,
          gnsLiftingFn_eq_of_mem_slopedInterval hC _ le_rfl (lt_of_le_of_lt h1 hh) hz's,
          gnsStandardWeight_def, gnsStandardWeight_def]; dsimp [z']; field_simp [hr1.ne']; ring
      linarith [(PaperLib.Function.isSuperadditiveOn_iff g' _).mp hg'_sup hz
          ⟨hz'_Ioc.1.le, hz'_Ioc.2⟩ hsm,
        (hg'_le (z + z') hsm).trans_eq (balas_liftingFn_eq_of_mem_Ioc hh
          (lt_add_of_lt_of_pos hzm.1 hz'_Ioc.1) hz_sum.le), hg_le' z hz,
        hg_le' z' ⟨hz'_Ioc.1.le, hz'_Ioc.2⟩]

/-- **Gu--Nemhauser--Savelsbergh (2000) valid lifted cover inequality** on `knapsackPolytope`. -/
theorem gns_lifting_valid [Fintype ι] [DecidableEq ι] {a : ι → ℕ} {b : ℕ} {C : Finset ι}
    (hC : IsMinimalCover a b C) {x : ι → ℝ} (hx : x ∈ knapsackPolytope a b) :
    ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C,
        gnsLiftingFn a b C (gnsStandardWeight a b C) (a j : ℝ) * x j ≤ (C.card : ℝ) - 1 :=
  wolsey_superadditive_lifting_valid hC.isCover (gnsLiftingFn_superadditiveOn_gns hC)
    (fun _ hz ↦ (gnsLiftingFn_undominated_gns hC).le_liftingFn hz) hx
end StepSequenceAndGNS

section Witnesses

/-- Non-degenerate `Fin 4` witness instantiating `IsMinimalCover`,
`gnsLiftingFn_superadditiveOn_gns`, `gnsLiftingFn_undominated_gns`, and `gns_lifting_valid`. -/
theorem gns_lifting_witness_fin_four :
    let a : Fin 4 → ℕ := ![6, 5, 4, 4]; let C : Finset (Fin 4) := {0, 1}
    let g := gnsLiftingFn a 8 C (gnsStandardWeight a 8 C)
    let xFrac : Fin 4 → ℝ := ![1 / 3, 1 / 3, 1, 0]
    IsMinimalCover a 8 C ∧ guRho a 8 C 1 = 2 ∧ g 4 = 1 / 2 ∧
      PaperLib.Function.IsSuperadditiveOn g (Set.Icc 0 8) ∧ IsUndominatedLiftingFn a 8 C g ∧
      (∀ x ∈ knapsackPolytope a 8, ∑ j ∈ C, x j + ∑ j ∈ Finset.univ \ C, g (a j : ℝ) * x j ≤ 1) ∧
      (∀ j, 0 ≤ xFrac j ∧ xFrac j ≤ 1) ∧ ∑ j : Fin 4, (a j : ℝ) * xFrac j ≤ 8 ∧
      1 < ∑ j ∈ C, xFrac j + ∑ j ∈ Finset.univ \ C, g (a j : ℝ) * xFrac j ∧
      xFrac ∉ knapsackPolytope a 8 := by
  intro a C g xFrac
  have hC : IsMinimalCover a 8 C := isMinimalCover_iff.mpr
    ⟨isCover_iff.mpr (by decide), fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
  have hcard : C.card = 2 := by decide
  let c : Fin 2 ≃ C := ⟨fun k ↦ ⟨⟨k.val, by omega⟩, by fin_cases k <;> decide⟩,
    fun ⟨i, hi⟩ ↦ ⟨i.val, by fin_cases i <;> revert hi <;> decide⟩,
    fun k ↦ by fin_cases k <;> rfl, fun ⟨i, hi⟩ ↦ by fin_cases i <;> revert hi <;> decide⟩
  have hc_anti : Antitone (fun k ↦ a (c k)) := fun k₁ k₂ hk ↦ by
    fin_cases k₁ <;> fin_cases k₂ <;> revert hk <;> decide
  have hsw (k : Fin 2) : sortedWeights a C k.val = a (c k) := by
    rw [sortedWeights_eq_of_bij a C ((finCongr hcard).trans c) (fun _ _ hk ↦
      hc_anti (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hk))) ⟨k.val, by omega⟩]; fin_cases k <;> rfl
  have hsw0 : sortedWeights a C 0 = 6 := hsw 0; have hsw1 : sortedWeights a C 1 = 5 := hsw 1
  have hex : coverExcess a 8 C = 3 := by
    rw [coverExcess_def, prefixSum_card_eq_sum, show ∑ j ∈ C, a j = 11 by decide]; norm_num
  have hrho1 : guRho a 8 C 1 = 2 := by rw [guRho_def, hsw0, hsw1, hex]; norm_num
  have hg4 : g 4 = 1 / 2 := by
    have h4 : (4 : ℝ) ∈ slopedInterval a 8 C 1 := by
      rw [mem_slopedInterval_iff, prefixSum_succ, prefixSum_zero, zero_add, hsw0, hex, hrho1]
      norm_num
    dsimp [g]; rw [gnsLiftingFn_eq_of_mem_slopedInterval hC _ le_rfl (by omega) h4,
      gnsStandardWeight_def, prefixSum_succ, prefixSum_zero, zero_add, hsw0, hex, hrho1]
    norm_num
  have hvalid : ∀ x ∈ knapsackPolytope a 8, ∑ j ∈ C, x j +
      ∑ j ∈ Finset.univ \ C, g (a j : ℝ) * x j ≤ 1 := fun x hx ↦ by
    simpa [show (C.card : ℝ) - 1 = 1 by rw [hcard]; norm_num] using gns_lifting_valid hC hx
  have hsep : 1 < ∑ j ∈ C, xFrac j + ∑ j ∈ Finset.univ \ C, g (a j : ℝ) * xFrac j := by
    rw [show C = {0, 1} from rfl, show Finset.univ \ C = {2, 3} by decide, Finset.sum_pair
      (by decide : (0 : Fin 4) ≠ 1), Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
    norm_num [a, hg4, xFrac]
  exact ⟨hC, hrho1, hg4, gnsLiftingFn_superadditiveOn_gns hC, gnsLiftingFn_undominated_gns hC,
    hvalid, fun j ↦ by fin_cases j <;> norm_num [xFrac], by rw [Fin.sum_univ_four]; norm_num
      [a, xFrac], hsep, fun hx ↦ not_lt_of_ge (hvalid xFrac hx) hsep⟩
end Witnesses
end Optimization.KnapsackCover
