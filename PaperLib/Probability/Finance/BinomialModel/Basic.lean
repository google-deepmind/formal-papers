module

public import PaperLib.Probability.Finance.FundamentalTheorem

/-!
# Cox--Ross--Rubinstein Binomial Market Definitions and Bernoulli Measure

This module defines the basic objects of the multi-period Cox--Ross--Rubinstein (CRR) binomial
asset pricing model on the binary path space `Fin N → Bool` (`true` = up step `u`, `false` = down
step `d`, riskless gross return `R > 0` per period), building on
`PaperLib.Probability.Finance.Defs` and `PaperLib.Probability.Finance.FundamentalTheorem`:

1. Coordinate prefix projection `ProbabilityTheory.crrPrefix` and coordinate prefix filtration
   `ProbabilityTheory.crrFiltration`, with exact measurability characterizations
   `ProbabilityTheory.measurableSet_crrFiltration_iff` and
   `ProbabilityTheory.stronglyMeasurable_crrFiltration_iff`.
2. Deterministic bond numéraire `ProbabilityTheory.crrBond`, step factor
   `ProbabilityTheory.crrStepFactor`, up-move count `ProbabilityTheory.crrUpCount`, and
   multiplicative CRR stock price process `ProbabilityTheory.crrStock`, with closed-form up-count
   powers (`ProbabilityTheory.crrStock_eq_pow_crrUpCount`) and adaptedness of both nominal and
   discounted prices.
3. Risk-neutral single-step up-probability `ProbabilityTheory.crrRiskNeutralProb`, product
   Bernoulli path weights `ProbabilityTheory.crrPathWeight`, and product Bernoulli measure
   `ProbabilityTheory.crrMeasure` with probability-measure normalization
   `ProbabilityTheory.isProbabilityMeasure_crrMeasure`.

## Main declarations

* `ProbabilityTheory.crrPrefix`, `ProbabilityTheory.crrFiltration`,
  `ProbabilityTheory.measurableSet_crrFiltration_iff`,
  `ProbabilityTheory.stronglyMeasurable_crrFiltration_iff`, `ProbabilityTheory.crrFiltration_zero`,
  `ProbabilityTheory.stronglyMeasurable_crrFiltration_of_ge`: coordinate prefix filtration on
  `Fin N → Bool`.
* `ProbabilityTheory.crrBond`, `ProbabilityTheory.crrStepFactor`, `ProbabilityTheory.crrUpCount`,
  `ProbabilityTheory.crrStock`, `ProbabilityTheory.crrStock_eq_pow_crrUpCount`,
  `ProbabilityTheory.stronglyMeasurable_crrStock`,
  `ProbabilityTheory.stronglyMeasurable_discounted_crrStock`: bond numéraire, up-move count, and
  multiplicative CRR stock price process.
* `ProbabilityTheory.crrRiskNeutralProb`, `ProbabilityTheory.one_sub_crrRiskNeutralProb`,
  `ProbabilityTheory.crrRiskNeutralProb_mul_add`,
  `ProbabilityTheory.crrRiskNeutralProb_mem_Ioo_iff`: risk-neutral up-weight `(R - d) / (u - d)`.
* `ProbabilityTheory.crrPathWeight`, `ProbabilityTheory.crrPathWeight_eq_prod`,
  `ProbabilityTheory.sum_crrPathWeight`, `ProbabilityTheory.crrMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_crrMeasure`: product Bernoulli weights and measure.

## References

* Wanchaloem Wunkaew, Yuqing Liu, Kirill V. Golubnichiy, *Using the Newton-Raphson Method with
  Automatic Differentiation to Numerically Solve the Implied Volatility of Stock Options via the
  Binomial Model*, arXiv:2207.09033 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Finset
open scoped MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### Coordinate filtration, bond numéraire, CRR stock process, and Bernoulli measure -/

section MarketDefinitions

/-- Coordinate prefix projection restricting a binary path `ω : Fin N → Bool` to coordinates
`j : Fin N` with `j.val < k`. -/
def crrPrefix (N k : ℕ) (ω : Fin N → Bool) : {j : Fin N // j.val < k} → Bool :=
  fun j ↦ ω j.val

/-- Evaluation formula for `crrPrefix`. -/
@[simp, grind =]
theorem crrPrefix_apply (N k : ℕ) (ω : Fin N → Bool) (j : {j : Fin N // j.val < k}) :
    crrPrefix N k ω j = ω j.val :=
  (rfl)

/-- The coordinate prefix filtration on the binary path space `Fin N → Bool`: at date `k`,
`(crrFiltration N) k` is pulled back along `crrPrefix N k` from the discrete measurable space on
`{j : Fin N // j.val < k} → Bool`. -/
noncomputable def crrFiltration (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin N → Bool)) where
  seq k := MeasurableSpace.comap (crrPrefix N k) inferInstance
  mono' := by
    intro k m hkm
    dsimp only
    have hmeas : Measurable
        (fun (g : {j : Fin N // j.val < m} → Bool) (j : {j : Fin N // j.val < k}) ↦
          g ⟨j.val, j.property.trans_le hkm⟩) := Measurable.of_discrete
    have hcomp : crrPrefix N k =
        (fun (g : {j : Fin N // j.val < m} → Bool) (j : {j : Fin N // j.val < k}) ↦
          g ⟨j.val, j.property.trans_le hkm⟩) ∘ crrPrefix N m := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hmeas.comap_le
  le' := fun k ↦ (Measurable.of_discrete (f := crrPrefix N k)).comap_le

/-- Definitional formula for `crrFiltration N k` as a comap along `crrPrefix N k`. -/
theorem crrFiltration_def (N k : ℕ) :
    crrFiltration N k = MeasurableSpace.comap (crrPrefix N k) inferInstance :=
  (rfl)

/-- An event `A ⊆ Fin N → Bool` is `crrFiltration N k`-measurable if and only if membership in `A`
depends only on the first `k` coordinates. -/
theorem measurableSet_crrFiltration_iff {N k : ℕ} {A : Set (Fin N → Bool)} :
    MeasurableSet[crrFiltration N k] A ↔
      ∀ ω₁ ω₂ : Fin N → Bool, (∀ j : Fin N, j.val < k → ω₁ j = ω₂ j) → (ω₁ ∈ A ↔ ω₂ ∈ A) := by
  constructor
  · rintro ⟨B, _, rfl⟩ ω₁ ω₂ hpre
    have heq : crrPrefix N k ω₁ = crrPrefix N k ω₂ := funext fun j ↦ hpre j.val j.property
    simp only [Set.mem_preimage, heq]
  · intro hpre
    refine ⟨crrPrefix N k '' A, DiscreteMeasurableSpace.forall_measurableSet _, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨ω', hω', heq⟩ ↦ (hpre ω' ω fun j hj ↦ congrFun heq ⟨j, hj⟩).mp hω',
      fun hω ↦ ⟨ω, hω, rfl⟩⟩

/-- A real-valued function `f : (Fin N → Bool) → ℝ` is `crrFiltration N k`-strongly measurable if
and only if `f ω₁ = f ω₂` whenever `ω₁` and `ω₂` agree on all coordinates `j.val < k`. -/
theorem stronglyMeasurable_crrFiltration_iff {N k : ℕ} {f : (Fin N → Bool) → ℝ} :
    StronglyMeasurable[crrFiltration N k] f ↔
      ∀ ω₁ ω₂ : Fin N → Bool, (∀ j : Fin N, j.val < k → ω₁ j = ω₂ j) → f ω₁ = f ω₂ := by
  constructor
  · intro hf ω₁ ω₂ hpre
    have hset : MeasurableSet[crrFiltration N k] (f ⁻¹' ({f ω₂} : Set ℝ)) :=
      hf.measurable (measurableSet_singleton _)
    have hmem := (measurableSet_crrFiltration_iff.mp hset ω₁ ω₂ hpre).mpr (Set.mem_singleton _)
    exact Set.mem_singleton_iff.mp hmem
  · intro hpre
    classical
    let g : ({j : Fin N // j.val < k} → Bool) → ℝ := fun p ↦
      f (fun j ↦ if h : j.val < k then p ⟨j, h⟩ else false)
    have hfg : f = g ∘ crrPrefix N k := by
      ext ω
      refine hpre ω _ fun j hj ↦ ?_
      simp [crrPrefix_apply, hj]
    rw [hfg]
    exact (Measurable.of_discrete (f := g)).stronglyMeasurable.comp_measurable
      (measurable_iff_comap_le.mpr le_rfl)

/-- At date `0`, `crrFiltration N 0` is the trivial σ-algebra `⊥`. -/
@[simp]
theorem crrFiltration_zero (N : ℕ) : crrFiltration N 0 = ⊥ := by
  ext A
  rw [measurableSet_crrFiltration_iff, MeasurableSpace.measurableSet_bot_iff]
  constructor
  · intro h
    by_cases hempty : A = ∅
    · exact Or.inl hempty
    · obtain ⟨ω₀, hω₀⟩ := Set.ne_empty_iff_nonempty.mp hempty
      refine Or.inr (Set.eq_univ_of_forall fun ω ↦ ?_)
      exact (h ω₀ ω fun _ hj ↦ absurd hj (Nat.not_lt_zero _)).mp hω₀
  · rintro (rfl | rfl) <;> intro _ _ _ <;> simp

/-- For `N ≤ k`, every real-valued function on `Fin N → Bool` is `crrFiltration N k`-strongly
measurable. -/
theorem stronglyMeasurable_crrFiltration_of_ge {N k : ℕ} (hk : N ≤ k)
    (f : (Fin N → Bool) → ℝ) :
    StronglyMeasurable[crrFiltration N k] f := by
  rw [stronglyMeasurable_crrFiltration_iff]
  intro ω₁ ω₂ hpre
  congr 1
  ext j
  exact hpre j (j.isLt.trans_le hk)

/-- The deterministic riskless bond numéraire `R ^ k` on `Fin N → Bool`. -/
def crrBond {N : ℕ} (R : ℝ) (k : ℕ) : (Fin N → Bool) → ℝ :=
  fun _ ↦ R ^ k

/-- Evaluation formula for `crrBond`. -/
@[simp, grind =]
theorem crrBond_apply {N : ℕ} (R : ℝ) (k : ℕ) (ω : Fin N → Bool) :
    crrBond R k ω = R ^ k :=
  (rfl)

/-- At date `0`, `crrBond R` equals `1`. -/
theorem crrBond_zero {N : ℕ} (R : ℝ) (ω : Fin N → Bool) :
    crrBond R 0 ω = 1 :=
  pow_zero R

/-- One-step compounding identity for `crrBond`. -/
theorem crrBond_succ {N : ℕ} (R : ℝ) (k : ℕ) (ω : Fin N → Bool) :
    crrBond R (k + 1) ω = R ^ k * R :=
  pow_succ R k

/-- Positivity of the CRR bond price when `0 < R`. -/
theorem crrBond_pos {N : ℕ} {R : ℝ} (hR : 0 < R) (k : ℕ) (ω : Fin N → Bool) :
    0 < crrBond R k ω :=
  pow_pos hR k

/-- Single-step multiplicative return factor: `u` on `true` and `d` on `false`. -/
def crrStepFactor (u d : ℝ) (b : Bool) : ℝ :=
  if b then u else d

/-- Definitional formula for `crrStepFactor`. -/
theorem crrStepFactor_def (u d : ℝ) (b : Bool) :
    crrStepFactor u d b = if b then u else d :=
  (rfl)

/-- On an up-move (`true`), `crrStepFactor u d` evaluates to `u`. -/
@[simp, grind =]
theorem crrStepFactor_true (u d : ℝ) : crrStepFactor u d true = u :=
  (rfl)

/-- On a down-move (`false`), `crrStepFactor u d` evaluates to `d`. -/
@[simp, grind =]
theorem crrStepFactor_false (u d : ℝ) : crrStepFactor u d false = d :=
  (rfl)

/-- Positivity of `crrStepFactor u d b` whenever `0 < u` and `0 < d`. -/
theorem crrStepFactor_pos {u d : ℝ} (hu : 0 < u) (hd : 0 < d) (b : Bool) :
    0 < crrStepFactor u d b := by
  cases b <;> assumption

/-- Number of up-moves (`ω j = true`) strictly before date `k` along path `ω : Fin N → Bool`. -/
def crrUpCount {N : ℕ} (k : ℕ) (ω : Fin N → Bool) : ℕ :=
  (univ.filter fun j : Fin N ↦ j.val < k ∧ ω j = true).card

/-- Definitional formula for `crrUpCount`. -/
theorem crrUpCount_def {N : ℕ} (k : ℕ) (ω : Fin N → Bool) :
    crrUpCount k ω = (univ.filter fun j : Fin N ↦ j.val < k ∧ ω j = true).card :=
  (rfl)

/-- At date `0`, the up-move count `crrUpCount 0 ω` is `0`. -/
@[simp, grind =]
theorem crrUpCount_zero {N : ℕ} (ω : Fin N → Bool) :
    crrUpCount 0 ω = 0 := by
  simp [crrUpCount_def]

/-- Upper bound `crrUpCount k ω ≤ k` for `k ≤ N`. -/
theorem crrUpCount_le {N k : ℕ} (hk : k ≤ N) (ω : Fin N → Bool) :
    crrUpCount k ω ≤ k := by
  have hsub : (univ.filter fun j : Fin N ↦ j.val < k ∧ ω j = true) ⊆
      univ.filter (fun j : Fin N ↦ j.val < k) :=
    fun _ hj ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩
  calc crrUpCount k ω ≤ (univ.filter fun j : Fin N ↦ j.val < k).card := card_le_card hsub
    _ = k := by
      have hbij : (univ.filter fun j : Fin N ↦ j.val < k).card = (range k).card := by
        refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
        · intro j hj
          exact mem_range.mpr (mem_filter.mp hj).2
        · intro _ _ _ _ heq
          exact Fin.ext heq
        · intro m hm
          have hmk : m < k := mem_range.mp hm
          exact ⟨⟨m, hmk.trans_le hk⟩, mem_filter.mpr ⟨mem_univ _, hmk⟩, rfl⟩
      rw [hbij, card_range]

/-- One-step recurrence of `crrUpCount` for `k < N`. -/
theorem crrUpCount_succ_of_lt {N k : ℕ} (hk : k < N) (ω : Fin N → Bool) :
    crrUpCount (k + 1) ω = crrUpCount k ω + (if ω ⟨k, hk⟩ then 1 else 0) := by
  rw [crrUpCount_def, crrUpCount_def]
  by_cases hω : ω ⟨k, hk⟩ = true
  · have hins : (univ.filter fun j : Fin N ↦ j.val < k + 1 ∧ ω j = true) =
        insert ⟨k, hk⟩ (univ.filter fun j : Fin N ↦ j.val < k ∧ ω j = true) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hjk, hjω⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
        · exact Or.inr ⟨hlt, hjω⟩
        · exact Or.inl heq
      · rintro (heq | ⟨hlt, hjω⟩)
        · have hj : j = ⟨k, hk⟩ := Fin.ext heq
          subst hj
          exact ⟨Nat.lt_succ_self k, hω⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hjω⟩
    have hnotMem : (⟨k, hk⟩ : Fin N) ∉ univ.filter (fun j : Fin N ↦ j.val < k ∧ ω j = true) := by
      simp
    rw [hins, card_insert_of_notMem hnotMem, ite_eq_left_of_eq_true _ _ (eq_true hω)]
  · have heq_set : (univ.filter fun j : Fin N ↦ j.val < k + 1 ∧ ω j = true) =
        univ.filter (fun j : Fin N ↦ j.val < k ∧ ω j = true) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨hjk, hjω⟩ ↦ ⟨?_, hjω⟩, fun ⟨hlt, hjω⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hjω⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
      · exact hlt
      · have hj : j = ⟨k, hk⟩ := Fin.ext heq
        subst hj
        exact absurd hjω hω
    rw [heq_set, ite_eq_right_of_eq_false _ _ (eq_false hω), add_zero]

/-- The CRR stock price process on `Fin N → Bool`: for `k ≤ N` it multiplies `S₀` by the step
factors `crrStepFactor u d (ω j)` over `j < k`, and after horizon `N` it grows at the riskless rate
`R ^ (k - N)`. -/
def crrStock {N : ℕ} (S₀ R u d : ℝ) (k : ℕ) (ω : Fin N → Bool) : ℝ :=
  S₀ * (∏ j ∈ univ.filter (fun j : Fin N ↦ j.val < k), crrStepFactor u d (ω j)) * R ^ (k - N)

/-- Definitional expansion of `crrStock`. -/
theorem crrStock_def {N : ℕ} (S₀ R u d : ℝ) (k : ℕ) (ω : Fin N → Bool) :
    crrStock S₀ R u d k ω =
      S₀ * (∏ j ∈ univ.filter (fun j : Fin N ↦ j.val < k), crrStepFactor u d (ω j)) *
        R ^ (k - N) :=
  (rfl)

/-- At date `0`, `crrStock S₀ R u d` equals the initial spot price `S₀`. -/
@[simp, grind =]
theorem crrStock_zero {N : ℕ} (S₀ R u d : ℝ) (ω : Fin N → Bool) :
    crrStock S₀ R u d 0 ω = S₀ := by
  simp [crrStock_def]

/-- One-step multiplicative recurrence of `crrStock` for `k < N`. -/
theorem crrStock_succ_of_lt {N : ℕ} (S₀ R u d : ℝ) {k : ℕ} (hk : k < N) (ω : Fin N → Bool) :
    crrStock S₀ R u d (k + 1) ω =
      crrStock S₀ R u d k ω * crrStepFactor u d (ω ⟨k, hk⟩) := by
  have hsub0 : k - N = 0 := Nat.sub_eq_zero_of_le hk.le
  have hsub1 : k + 1 - N = 0 := Nat.sub_eq_zero_of_le hk
  have hins : univ.filter (fun j : Fin N ↦ j.val < k + 1) =
      insert ⟨k, hk⟩ (univ.filter fun j : Fin N ↦ j.val < k) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hnotMem : (⟨k, hk⟩ : Fin N) ∉ univ.filter (fun j : Fin N ↦ j.val < k) := by simp
  rw [crrStock_def, crrStock_def, hsub0, hsub1, pow_zero, mul_one, mul_one, hins,
    prod_insert hnotMem]
  ring

/-- Positivity of `crrStock` when `0 < S₀`, `0 < R`, `0 < u`, and `0 < d`. -/
theorem crrStock_pos {N : ℕ} {S₀ R u d : ℝ} (hS₀ : 0 < S₀) (hR : 0 < R) (hu : 0 < u)
    (hd : 0 < d) (k : ℕ) (ω : Fin N → Bool) :
    0 < crrStock S₀ R u d k ω := by
  rw [crrStock_def]
  refine mul_pos (mul_pos hS₀ ?_) (pow_pos hR _)
  exact prod_pos fun j _ ↦ crrStepFactor_pos hu hd (ω j)

/-- Closed-form up-count power formula for `crrStock`: for `k ≤ N`,
`crrStock S₀ R u d k ω = S₀ * u ^ crrUpCount k ω * d ^ (k - crrUpCount k ω)`. -/
theorem crrStock_eq_pow_crrUpCount {N : ℕ} (S₀ R u d : ℝ) {k : ℕ} (hk : k ≤ N)
    (ω : Fin N → Bool) :
    crrStock S₀ R u d k ω = S₀ * u ^ crrUpCount k ω * d ^ (k - crrUpCount k ω) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < N := hk
    have hle : crrUpCount m ω ≤ m := crrUpCount_le hm.le ω
    rw [crrStock_succ_of_lt S₀ R u d hm, ih hm.le, crrUpCount_succ_of_lt hm]
    cases hω : ω ⟨m, hm⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, crrStepFactor_false]
      have hsub : m + 1 - crrUpCount m ω = (m - crrUpCount m ω) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · simp only [↓reduceIte, crrStepFactor_true]
      have hsub : m + 1 - (crrUpCount m ω + 1) = m - crrUpCount m ω := by omega
      rw [hsub, pow_succ]
      ring

/-- Adaptedness of `crrStock` to `crrFiltration N`. -/
theorem stronglyMeasurable_crrStock {N : ℕ} (S₀ R u d : ℝ) (k : ℕ) :
    StronglyMeasurable[crrFiltration N k] (crrStock S₀ R u d k) := by
  rw [stronglyMeasurable_crrFiltration_iff]
  intro ω₁ ω₂ hpre
  simp only [crrStock_def]
  congr 2
  refine prod_congr rfl fun j hj ↦ ?_
  rw [hpre j (mem_filter.mp hj).2]

/-- Adaptedness of the discounted CRR stock price `discountedAssetPrice (crrBond R) ...` to
`crrFiltration N`. -/
theorem stronglyMeasurable_discounted_crrStock {N : ℕ} (S₀ R u d : ℝ) (k : ℕ) :
    StronglyMeasurable[crrFiltration N k]
      (discountedAssetPrice (crrBond R) (fun _ : Unit ↦ crrStock S₀ R u d) () k) := by
  have hfn : discountedAssetPrice (crrBond (N := N) R)
      (fun _ : Unit ↦ crrStock (N := N) S₀ R u d) () k =
      fun ω : Fin N → Bool ↦ crrStock S₀ R u d k ω / R ^ k := by
    ext ω
    simp
  rw [hfn]
  exact (stronglyMeasurable_crrStock S₀ R u d k).div stronglyMeasurable_const

/-- The CRR risk-neutral single-step up-probability `q* = (R - d) / (u - d)`. -/
noncomputable def crrRiskNeutralProb (R u d : ℝ) : ℝ :=
  (R - d) / (u - d)

/-- Definitional formula for `crrRiskNeutralProb`. -/
theorem crrRiskNeutralProb_def (R u d : ℝ) :
    crrRiskNeutralProb R u d = (R - d) / (u - d) :=
  (rfl)

/-- Complementary down-probability `1 - crrRiskNeutralProb R u d = (u - R) / (u - d)` when
`u ≠ d`. -/
theorem one_sub_crrRiskNeutralProb {R u d : ℝ} (hud : u ≠ d) :
    1 - crrRiskNeutralProb R u d = (u - R) / (u - d) := by
  have hne : u - d ≠ 0 := sub_ne_zero.mpr hud
  rw [crrRiskNeutralProb_def]
  field_simp [hne]
  ring

/-- One-step risk-neutral expectation identity `q* * u + (1 - q*) * d = R` when `u ≠ d`. -/
theorem crrRiskNeutralProb_mul_add {R u d : ℝ} (hud : u ≠ d) :
    crrRiskNeutralProb R u d * u + (1 - crrRiskNeutralProb R u d) * d = R := by
  have hne : u - d ≠ 0 := sub_ne_zero.mpr hud
  rw [one_sub_crrRiskNeutralProb hud, crrRiskNeutralProb_def]
  field_simp [hne]
  ring

/-- When `d < u`, `crrRiskNeutralProb R u d ∈ (0, 1)` if and only if `d < R ∧ R < u`. -/
theorem crrRiskNeutralProb_mem_Ioo_iff {R u d : ℝ} (hdu : d < u) :
    (0 < crrRiskNeutralProb R u d ∧ crrRiskNeutralProb R u d < 1) ↔ (d < R ∧ R < u) := by
  have hsub : 0 < u - d := sub_pos.mpr hdu
  rw [crrRiskNeutralProb_def, div_pos_iff_of_pos_right hsub, div_lt_one hsub]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Product Bernoulli weight `q ^ crrUpCount N ω * (1 - q) ^ (N - crrUpCount N ω)` of a binary
path `ω : Fin N → Bool`. -/
noncomputable def crrPathWeight {N : ℕ} (q : ℝ) (ω : Fin N → Bool) : ℝ :=
  q ^ crrUpCount N ω * (1 - q) ^ (N - crrUpCount N ω)

/-- Definitional formula for `crrPathWeight`. -/
theorem crrPathWeight_def {N : ℕ} (q : ℝ) (ω : Fin N → Bool) :
    crrPathWeight q ω = q ^ crrUpCount N ω * (1 - q) ^ (N - crrUpCount N ω) :=
  (rfl)

/-- Product factorization of `crrPathWeight`:
`crrPathWeight q ω = ∏ j : Fin N, if ω j then q else 1 - q`. -/
theorem crrPathWeight_eq_prod {N : ℕ} (q : ℝ) (ω : Fin N → Bool) :
    crrPathWeight q ω = ∏ j : Fin N, (if ω j then q else 1 - q) := by
  classical
  have hpart : (univ : Finset (Fin N)) =
      univ.filter (fun j : Fin N ↦ ω j = true) ∪ univ.filter (fun j : Fin N ↦ ω j = false) := by
    ext j
    cases ω j <;> simp
  have hdisj : Disjoint (univ.filter fun j : Fin N ↦ ω j = true)
      (univ.filter fun j : Fin N ↦ ω j = false) := by
    rw [disjoint_filter]
    intro j _ h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have hcard_t : (univ.filter fun j : Fin N ↦ ω j = true).card = crrUpCount N ω := by
    rw [crrUpCount_def]
    congr 1
    ext j
    simp
  have hcard_f : (univ.filter fun j : Fin N ↦ ω j = false).card = N - crrUpCount N ω := by
    have hsum : (univ.filter fun j : Fin N ↦ ω j = true).card +
        (univ.filter fun j : Fin N ↦ ω j = false).card = N := by
      rw [← card_union_of_disjoint hdisj, ← hpart, card_fin]
    omega
  conv_rhs => rw [hpart, prod_union hdisj]
  have hp1 : (∏ j ∈ univ.filter (fun j : Fin N ↦ ω j = true), (if ω j then q else 1 - q)) =
      q ^ crrUpCount N ω := by
    calc (∏ j ∈ univ.filter (fun j : Fin N ↦ ω j = true), (if ω j then q else 1 - q))
        = ∏ _j ∈ univ.filter (fun j : Fin N ↦ ω j = true), q :=
          prod_congr rfl fun j hj ↦ by simp [(mem_filter.mp hj).2]
      _ = q ^ crrUpCount N ω := by rw [prod_const, hcard_t]
  have hp2 : (∏ j ∈ univ.filter (fun j : Fin N ↦ ω j = false), (if ω j then q else 1 - q)) =
      (1 - q) ^ (N - crrUpCount N ω) := by
    calc (∏ j ∈ univ.filter (fun j : Fin N ↦ ω j = false), (if ω j then q else 1 - q))
        = ∏ _j ∈ univ.filter (fun j : Fin N ↦ ω j = false), (1 - q) :=
          prod_congr rfl fun j hj ↦ by simp [(mem_filter.mp hj).2]
      _ = (1 - q) ^ (N - crrUpCount N ω) := by rw [prod_const, hcard_f]
  rw [hp1, hp2, crrPathWeight_def]

/-- Total sum of `crrPathWeight q` over all `2 ^ N` binary paths is `1` for every `q : ℝ`. -/
@[simp]
theorem sum_crrPathWeight (N : ℕ) (q : ℝ) :
    ∑ ω : Fin N → Bool, crrPathWeight q ω = 1 := by
  classical
  simp_rw [crrPathWeight_eq_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) ↦ if b then q else 1 - q)]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel, prod_const_one]

/-- The product Bernoulli measure on `Fin N → Bool` with single-step up-weight `q`. -/
noncomputable def crrMeasure (N : ℕ) (q : ℝ) : Measure (Fin N → Bool) :=
  finiteWeightMeasure (crrPathWeight (N := N) q)

/-- Definitional formula for `crrMeasure` as a `finiteWeightMeasure`. -/
theorem crrMeasure_def (N : ℕ) (q : ℝ) :
    crrMeasure N q = finiteWeightMeasure (crrPathWeight (N := N) q) :=
  (rfl)

/-- When `0 ≤ q` and `q ≤ 1`, `crrMeasure N q` is a probability measure on `Fin N → Bool`. -/
theorem isProbabilityMeasure_crrMeasure (N : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (crrMeasure N q) := by
  refine isProbabilityMeasure_finiteWeightMeasure (fun ω ↦ ?_) (sum_crrPathWeight N q)
  rw [crrPathWeight_def]
  exact mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (sub_nonneg.mpr hq1) _)

end MarketDefinitions

end ProbabilityTheory
