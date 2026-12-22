module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ScrambledNet.DigitalNet
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure

/-!
# Owen Nested Uniform Scrambling and Single-Point Uniformity

This module formalizes Owen's nested uniform scrambling on base-`b` digital expansions in
`[0, 1)^s` (`QMC.owenMeasure`, `QMC.scrambledDigit`, `QMC.owenScramble`) and proves single-point
Lebesgue uniformity (`QMC.map_owenScramble_eq_volume_restrict`,
`QMC.measurePreserving_owenScramble`).

## Main declarations

- `QMC.OwenNode`, `QMC.OwenSpace`, `QMC.uniformPermMeasure`, `QMC.owenMeasure`: tree-indexed
  permutation space and its canonical i.i.d. uniform product probability measure.
- `QMC.uniformPermMeasure_eval_eq`, `QMC.uniformPermMeasure_pair_eq`: one-point and two-point
  marginals of uniform random permutations on `Fin b`.
- `QMC.owenNodeOf`, `QMC.scrambledDigit`, `QMC.owenScramble`, `QMC.measurable_owenScramble`:
  Owen tree addressing, scrambled base-`b` digits, and measurability of the scrambling map.
- `QMC.realDigit_tsum_b_adic`, `QMC.ae_no_all_max_digit`,
  `QMC.ae_owenScramble_mem_halfOpenUnitCube`, `QMC.ae_realDigit_owenScramble`,
  `QMC.mem_bAdicCell_iff_realDigit_eq`: fractional-digit recovery and `b`-adic cell
  characterization.
- `QMC.map_owenScramble_eq_volume_restrict`, `QMC.measurePreserving_owenScramble`: single-point
  Lebesgue uniformity on `[0, 1]^s`.

## References

* Yang Liu, *Integrability of weak mixed first-order derivatives and convergence rates of
  scrambled digital nets*, arXiv:2502.02266 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Set
open PaperLib.MeasureTheory

namespace QMC

/-! ### Scrambling space and product probability measure -/

/-- Tree node indexing Owen permutations: coordinate `j : Fin s`, digit depth `a : ℕ`, and prefix
of `a` base-`b` digits `Fin a → Fin b`. -/
abbrev OwenNode (b s : ℕ) : Type := Fin s × Σ a : ℕ, (Fin a → Fin b)

lemma owenNode_def (b s : ℕ) : OwenNode b s = (Fin s × Σ a : ℕ, (Fin a → Fin b)) := rfl

/-- Outcome space of Owen's nested uniform scrambling, assigning a permutation of `Fin b` to each
node in `OwenNode b s`. -/
abbrev OwenSpace (b s : ℕ) : Type := OwenNode b s → Equiv.Perm (Fin b)

lemma owenSpace_def (b s : ℕ) : OwenSpace b s = (OwenNode b s → Equiv.Perm (Fin b)) := rfl

/-- Discrete `⊤` measurable space on the finite symmetric group `Equiv.Perm (Fin b)`. -/
scoped instance instMeasurableSpacePerm (b : ℕ) : MeasurableSpace (Equiv.Perm (Fin b)) := ⊤

/-- Singletons in `Equiv.Perm (Fin b)` are measurable under `instMeasurableSpacePerm`. -/
scoped instance instMeasurableSingletonClassPerm (b : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin b)) := ⟨fun _ ↦ trivial⟩

/-- Uniform probability measure on `Equiv.Perm (Fin b)`. -/
noncomputable def uniformPermMeasure (b : ℕ) : Measure (Equiv.Perm (Fin b)) :=
  Measure.uniformOfFinset Finset.univ

lemma uniformPermMeasure_def (b : ℕ) :
    uniformPermMeasure b = Measure.uniformOfFinset Finset.univ := rfl

/-- `uniformPermMeasure b` is a probability measure for every `b : ℕ`. -/
instance instIsProbabilityMeasure_uniformPermMeasure (b : ℕ) :
    IsProbabilityMeasure (uniformPermMeasure b) := by
  constructor; rw [uniformPermMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- Canonical Owen scrambling product probability measure on `OwenSpace b s`. -/
noncomputable def owenMeasure (b s : ℕ) : Measure (OwenSpace b s) :=
  Measure.infinitePi fun _ ↦ uniformPermMeasure b

lemma owenMeasure_def (b s : ℕ) :
    owenMeasure b s = Measure.infinitePi fun _ ↦ uniformPermMeasure b := rfl

/-- `owenMeasure b s` is a probability measure for all `b, s : ℕ`. -/
instance instIsProbabilityMeasure_owenMeasure (b s : ℕ) :
    IsProbabilityMeasure (owenMeasure b s) := by rw [owenMeasure_def]; infer_instance

private lemma uniformPermMeasure_of_card_mul {b m : ℕ} (hm : m ≠ 0)
    (s : Set (Equiv.Perm (Fin b))) [DecidablePred (· ∈ s)]
    (hsum : Fintype.card (Equiv.Perm (Fin b)) =
      m * (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π ∈ s).card) :
    uniformPermMeasure b s = (m : ℝ≥0∞)⁻¹ := by
  rw [uniformPermMeasure_def, Measure.uniformOfFinset_apply, Finset.card_univ]
  have hk0 : (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π ∈ s).card ≠ 0 := by
    intro hk; rw [hk, mul_zero] at hsum; exact Fintype.card_ne_zero hsum
  rw [hsum, Nat.cast_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 hm)) (Or.inl (ENNReal.natCast_ne_top m)), mul_assoc]
  convert mul_one ((m : ℝ≥0∞)⁻¹)
  convert ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hk0) (ENNReal.natCast_ne_top _)

/-- One-point marginal of a uniform random permutation on `Fin b`: `ℙ(π d₀ = d₁) = b⁻¹`. -/
theorem uniformPermMeasure_eval_eq {b : ℕ} (d₀ d₁ : Fin b) :
    uniformPermMeasure b {π : Equiv.Perm (Fin b) | π d₀ = d₁} = (b : ℝ≥0∞)⁻¹ := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun π : Equiv.Perm (Fin b) ↦ π d₀) (s := Finset.univ) (t := Finset.univ)
    fun π _ ↦ Finset.mem_univ (π d₀)
  have hconst : ∀ c ∈ (Finset.univ : Finset (Fin b)),
      (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π d₀ = c).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π d₀ = d₁).card := fun c _ ↦
    Finset.card_bij (fun π _ ↦ Equiv.swap c d₁ * π)
      (fun π hπ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢; simp [hπ])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      fun π hπ ↦ ⟨Equiv.swap c d₁ * π, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢; simp [hπ],
        by simp [← mul_assoc]⟩
  refine uniformPermMeasure_of_card_mul (Nat.ne_of_gt d₀.pos) _ ?_
  calc Fintype.card (Equiv.Perm (Fin b))
      = (Finset.univ : Finset (Equiv.Perm (Fin b))).card := Finset.card_univ.symm
    _ = ∑ c : Fin b, (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π d₀ = c).card := hfib
    _ = ∑ _c : Fin b, (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π d₀ = d₁).card :=
        Finset.sum_congr rfl hconst
    _ = b * (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π d₀ = d₁).card := by simp

/-- Two-point marginal of a uniform random permutation on `Fin b`: for `d₀ ≠ d₀'` and `d₁ ≠ d₁'`,
`ℙ(π d₀ = d₁ ∧ π d₀' = d₁') = (b * (b - 1))⁻¹`. -/
theorem uniformPermMeasure_pair_eq {b : ℕ} {d₀ d₀' d₁ d₁' : Fin b}
    (hd₀ : d₀ ≠ d₀') (hd₁ : d₁ ≠ d₁') :
    uniformPermMeasure b {π : Equiv.Perm (Fin b) | π d₀ = d₁ ∧ π d₀' = d₁'} =
      ((b * (b - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let offDiag : Finset (Fin b × Fin b) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun π : Equiv.Perm (Fin b) ↦ (π d₀, π d₀')) (s := Finset.univ) (t := offDiag)
    fun π _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, fun heq ↦ hd₀ (π.injective heq)⟩
  have hconst : ∀ p ∈ offDiag,
      (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ (π d₀, π d₀') = p).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ (π d₀, π d₀') = (d₁, d₁')).card := by
    intro p hp; have hpne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    let σ₁ : Equiv.Perm (Fin b) := Equiv.swap p.1 d₁
    have hσ₁_1 : σ₁ p.1 = d₁ := Equiv.swap_apply_left p.1 d₁
    have hσ₁_2ne : σ₁ p.2 ≠ d₁ := by rw [← hσ₁_1]; exact fun h ↦ hpne (σ₁.injective h).symm
    let σ : Equiv.Perm (Fin b) := Equiv.swap (σ₁ p.2) d₁' * σ₁
    have hσ_1 : σ p.1 = d₁ := by
      simp [σ, Equiv.Perm.mul_apply, hσ₁_1, Equiv.swap_apply_of_ne_of_ne hσ₁_2ne.symm hd₁]
    have hσ_2 : σ p.2 = d₁' := by simp [σ, Equiv.Perm.mul_apply]
    refine Finset.card_bij (fun π _ ↦ σ * π) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro π hπ
      have hp1 : π d₀ = p.1 := congrArg Prod.fst (Finset.mem_filter.1 hπ).2
      have hp2 : π d₀' = p.2 := congrArg Prod.snd (Finset.mem_filter.1 hπ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      simp [Equiv.Perm.mul_apply, hp1, hp2, hσ_1, hσ_2]
    · intro π hπ
      have hp1 : π d₀ = d₁ := congrArg Prod.fst (Finset.mem_filter.1 hπ).2
      have hp2 : π d₀' = d₁' := congrArg Prod.snd (Finset.mem_filter.1 hπ).2
      refine ⟨σ⁻¹ * π, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hp1, hp2]
      exact Prod.ext (by rw [← hσ_1]; simp) (by rw [← hσ_2]; simp)
  have hoff_card : offDiag.card = b * (b - 1) := by
    have hdiag : (Finset.univ.filter fun p : Fin b × Fin b ↦ p.1 = p.2).card = b :=
      (Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ hp₁ _ hp₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext h (hp₁.symm.trans (h.trans hp₂)))
        fun c _ ↦ ⟨(c, c), by simp, rfl⟩).trans (by simp)
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin b × Fin b))) (p := fun p ↦ p.1 ≠ p.2)
    have hnot : (Finset.univ.filter fun p : Fin b × Fin b ↦ ¬ p.1 ≠ p.2) =
        Finset.univ.filter fun p : Fin b × Fin b ↦ p.1 = p.2 := by ext p; simp
    rw [hnot, hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
    have hsub : b * b - b = b * (b - 1) := by
      have h := (Nat.mul_sub_left_distrib b b 1).symm; simp only [mul_one] at h; exact h
    have h1 : offDiag.card = b * b - b := Nat.eq_sub_of_add_eq hpart
    change offDiag.card = b * (b - 1); rw [h1, hsub]
  have hb2 : 2 ≤ b := Nat.succ_le_of_lt (by simpa using Fintype.one_lt_card_iff.2 ⟨d₀, d₀', hd₀⟩)
  refine uniformPermMeasure_of_card_mul (Nat.mul_ne_zero (by omega) (by omega)) _ ?_
  have heq_card : (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ (π d₀, π d₀') = (d₁, d₁')).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ π ∈ {π | π d₀ = d₁ ∧ π d₀' = d₁'}).card :=
    congrArg Finset.card (by ext π; simp [Prod.ext_iff])
  calc Fintype.card (Equiv.Perm (Fin b))
      = (Finset.univ : Finset (Equiv.Perm (Fin b))).card := Finset.card_univ.symm
    _ = ∑ p ∈ offDiag,
          (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ (π d₀, π d₀') = p).card := hfib
    _ = ∑ _p ∈ offDiag,
          (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦ (π d₀, π d₀') = (d₁, d₁')).card :=
        Finset.sum_congr rfl hconst
    _ = (b * (b - 1)) * (Finset.univ.filter fun π : Equiv.Perm (Fin b) ↦
          π ∈ {π | π d₀ = d₁ ∧ π d₀' = d₁'}).card := by
        rw [Finset.sum_const, hoff_card, smul_eq_mul, heq_card]

/-! ### Owen scrambling map and single-point Lebesgue uniformity -/

/-- Tree node `(j, ⟨a, prefix⟩)` indexing the permutation applied to the `a`-th base-`b` digit of
coordinate `j` of `x`. -/
noncomputable def owenNodeOf {b s : ℕ} (hb : 0 < b) (x : Fin s → ℝ) (j : Fin s) (a : ℕ) :
    OwenNode b s :=
  (j, ⟨a, fun i : Fin a ↦ ⟨realDigit b (x j) i.val, realDigit_lt hb (x j) i.val⟩⟩)

lemma owenNodeOf_def {b s : ℕ} (hb : 0 < b) (x : Fin s → ℝ) (j : Fin s) (a : ℕ) :
    owenNodeOf hb x j a =
      (j, ⟨a, fun i : Fin a ↦ ⟨realDigit b (x j) i.val, realDigit_lt hb (x j) i.val⟩⟩) := rfl

@[simp, grind =]
lemma owenNodeOf_fst {b s : ℕ} (hb : 0 < b) (x : Fin s → ℝ) (j : Fin s) (a : ℕ) :
    (owenNodeOf hb x j a).1 = j := rfl

@[simp, grind =]
lemma owenNodeOf_depth {b s : ℕ} (hb : 0 < b) (x : Fin s → ℝ) (j : Fin s) (a : ℕ) :
    (owenNodeOf hb x j a).2.1 = a := rfl

/-- Different depths `a` at the same point `x` and coordinate `j` map to distinct Owen nodes. -/
lemma owenNodeOf_injective {b s : ℕ} (hb : 0 < b) (x : Fin s → ℝ) (j : Fin s) :
    Function.Injective (owenNodeOf hb x j) := fun _ _ h ↦ by
  simpa [owenNodeOf_def] using congrArg (fun p : OwenNode b s ↦ p.2.1) h

/-- Two points with identical first `a` fractional digits in coordinate `j` share the same Owen
node at `(j, a)`. -/
lemma owenNodeOf_eq_of_digit_eq {b s : ℕ} (hb : 0 < b) {x y : Fin s → ℝ} {j : Fin s} {a : ℕ}
    (h : ∀ i < a, realDigit b (x j) i = realDigit b (y j) i) :
    owenNodeOf hb x j a = owenNodeOf hb y j a := by
  simp only [owenNodeOf_def]
  exact Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun i ↦ Fin.ext (h i.val i.isLt))))

/-- Equality of Owen nodes at `(j, a)` holds iff the first `a` fractional digits of coordinate `j`
agree. -/
lemma owenNodeOf_eq_iff {b s : ℕ} (hb : 0 < b) {x y : Fin s → ℝ} {j : Fin s} {a : ℕ} :
    owenNodeOf hb x j a = owenNodeOf hb y j a ↔
      ∀ i < a, realDigit b (x j) i = realDigit b (y j) i := by
  constructor
  · intro heq i hi
    have hsig : (owenNodeOf hb x j a).2 = (owenNodeOf hb y j a).2 := congrArg Prod.snd heq
    have hfun := eq_of_heq (Sigma.ext_iff.1 hsig).2
    exact congrArg Fin.val (congrFun hfun ⟨i, hi⟩)
  · exact owenNodeOf_eq_of_digit_eq hb

/-- The `a`-th base-`b` Owen-scrambled digit of coordinate `j` of `x` under outcome `ω`.
Defaults to `0` when `b = 0`. -/
noncomputable def scrambledDigit (b : ℕ) {s : ℕ} (ω : OwenSpace b s) (x : Fin s → ℝ)
    (j : Fin s) (a : ℕ) : ℕ :=
  if hb : 0 < b then
    (ω (owenNodeOf hb x j a) ⟨realDigit b (x j) a, realDigit_lt hb (x j) a⟩).val
  else 0

lemma scrambledDigit_def (b : ℕ) {s : ℕ} (ω : OwenSpace b s) (x : Fin s → ℝ)
    (j : Fin s) (a : ℕ) :
    scrambledDigit b ω x j a =
      if hb : 0 < b then
        (ω (owenNodeOf hb x j a) ⟨realDigit b (x j) a, realDigit_lt hb (x j) a⟩).val
      else 0 := rfl

/-- Evaluation of `scrambledDigit` when `0 < b` in terms of `owenNodeOf`. -/
lemma scrambledDigit_eq_perm_apply {b s : ℕ} (hb : 0 < b) (ω : OwenSpace b s) (x : Fin s → ℝ)
    (j : Fin s) (a : ℕ) :
    scrambledDigit b ω x j a =
      (ω (owenNodeOf hb x j a) ⟨realDigit b (x j) a, realDigit_lt hb (x j) a⟩).val := by
  simp [scrambledDigit_def, hb]

/-- Every scrambled digit is strictly less than `b` when `0 < b`. -/
lemma scrambledDigit_lt {b s : ℕ} (hb : 0 < b) (ω : OwenSpace b s) (x : Fin s → ℝ)
    (j : Fin s) (a : ℕ) : scrambledDigit b ω x j a < b := by
  simp only [scrambledDigit_def, hb, ↓reduceDIte]; exact Fin.isLt _

/-- `ω ↦ scrambledDigit b ω x j a` is measurable on `OwenSpace b s`. -/
lemma measurable_scrambledDigit (b s : ℕ) (x : Fin s → ℝ) (j : Fin s) (a : ℕ) :
    Measurable (fun ω : OwenSpace b s ↦ scrambledDigit b ω x j a) := by
  by_cases hb : 0 < b
  · have hfun : (fun ω : OwenSpace b s ↦ scrambledDigit b ω x j a) =
        (fun π : Equiv.Perm (Fin b) ↦
          (π ⟨realDigit b (x j) a, realDigit_lt hb (x j) a⟩).val) ∘
          (fun ω ↦ ω (owenNodeOf hb x j a)) := by
      ext ω; simp [scrambledDigit, hb]
    rw [hfun]
    exact Measurable.of_discrete.comp (measurable_pi_apply (owenNodeOf hb x j a))
  · have hfun : (fun ω : OwenSpace b s ↦ scrambledDigit b ω x j a) = fun _ ↦ 0 := by
      ext ω; simp [scrambledDigit, hb]
    rw [hfun]; exact measurable_const

/-- Owen's nested uniform scramble of `x : Fin s → ℝ` under outcome `ω : OwenSpace b s`. -/
noncomputable def owenScramble (b : ℕ) {s : ℕ} (ω : OwenSpace b s) (x : Fin s → ℝ) :
    Fin s → ℝ :=
  fun j ↦ ∑' a : ℕ, (scrambledDigit b ω x j a : ℝ) / (b : ℝ) ^ (a + 1)

lemma owenScramble_def (b : ℕ) {s : ℕ} (ω : OwenSpace b s) (x : Fin s → ℝ) :
    owenScramble b ω x =
      fun j ↦ ∑' a : ℕ, (scrambledDigit b ω x j a : ℝ) / (b : ℝ) ^ (a + 1) := rfl

@[simp, grind =]
lemma owenScramble_apply (b : ℕ) {s : ℕ} (ω : OwenSpace b s) (x : Fin s → ℝ) (j : Fin s) :
    owenScramble b ω x j = ∑' a : ℕ, (scrambledDigit b ω x j a : ℝ) / (b : ℝ) ^ (a + 1) := rfl

private lemma summable_b_adic_geom {b : ℕ} (hb : 1 < b) :
    Summable fun a : ℕ ↦ ((b : ℝ) - 1) / (b : ℝ) ^ (a + 1) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hinv_lt : (1 : ℝ) / (b : ℝ) < 1 := (div_lt_one hbpos).2 (by exact_mod_cast hb)
  rw [show (fun a : ℕ ↦ ((b : ℝ) - 1) / (b : ℝ) ^ (a + 1)) =
      fun a : ℕ ↦ (((b : ℝ) - 1) / (b : ℝ)) * ((1 : ℝ) / (b : ℝ)) ^ a from
    funext fun a ↦ by rw [one_div_pow, pow_succ']; ring]
  exact (summable_geometric_of_lt_one (by positivity) hinv_lt).mul_left _

private lemma tsum_b_adic_geom {b : ℕ} (hb : 1 < b) :
    (∑' a : ℕ, ((b : ℝ) - 1) / (b : ℝ) ^ (a + 1)) = 1 := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (b : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hb.ne')
  have hinv_lt : (1 : ℝ) / (b : ℝ) < 1 := (div_lt_one hbpos).2 (by exact_mod_cast hb)
  rw [show (fun a : ℕ ↦ ((b : ℝ) - 1) / (b : ℝ) ^ (a + 1)) =
      fun a : ℕ ↦ (((b : ℝ) - 1) / (b : ℝ)) * ((1 : ℝ) / (b : ℝ)) ^ a from
    funext fun a ↦ by rw [one_div_pow, pow_succ']; ring,
    tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hinv_lt]
  field_simp

private lemma summable_b_adic_digits {b : ℕ} (hb : 1 < b) {ξ : ℕ → ℕ} (hξ : ∀ a, ξ a < b) :
    Summable fun a : ℕ ↦ (ξ a : ℝ) / (b : ℝ) ^ (a + 1) := by
  refine (summable_b_adic_geom hb).of_nonneg_of_le (fun _ ↦ by positivity) fun a ↦ ?_
  have hcast : (ξ a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hξ a
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- For `1 < b`, every Owen-scrambled point lies in `[0, 1]^s`. -/
lemma owenScramble_mem_unitCube {b s : ℕ} (hb : 1 < b) (ω : OwenSpace b s) (x : Fin s → ℝ) :
    owenScramble b ω x ∈ unitCube s := by
  rw [unitCube_def, Set.mem_pi]; intro j _
  have hbpos : 0 < b := by omega
  have hlt := fun a ↦ scrambledDigit_lt hbpos ω x j a
  refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
  calc ∑' a : ℕ, (scrambledDigit b ω x j a : ℝ) / (b : ℝ) ^ (a + 1)
      ≤ ∑' a : ℕ, ((b : ℝ) - 1) / (b : ℝ) ^ (a + 1) :=
        (summable_b_adic_digits hb hlt).tsum_le_tsum (fun a ↦ by
          have hcast : (scrambledDigit b ω x j a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt a
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)) (summable_b_adic_geom hb)
    _ = 1 := tsum_b_adic_geom hb

/-- `ω ↦ owenScramble b ω x` is measurable for every `b, s : ℕ` and `x : Fin s → ℝ`. -/
lemma measurable_owenScramble (b s : ℕ) (x : Fin s → ℝ) :
    Measurable (fun ω : OwenSpace b s ↦ owenScramble b ω x) := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  by_cases hb : 1 < b
  · have hbpos : 0 < b := by omega
    refine measurable_of_tendsto_metrizable (f := fun N ω ↦
        ∑ a ∈ Finset.range N, (scrambledDigit b ω x j a : ℝ) / (b : ℝ) ^ (a + 1))
      (fun N ↦ Finset.measurable_sum _ fun a _ ↦
        (measurable_from_top : Measurable (fun n : ℕ ↦ (n : ℝ) / (b : ℝ) ^ (a + 1))).comp
          (measurable_scrambledDigit b s x j a))
      (tendsto_pi_nhds.2 fun ω ↦
        (summable_b_adic_digits hb
          (fun a ↦ scrambledDigit_lt hbpos ω x j a)).hasSum.tendsto_sum_nat)
  · have hzero : (fun ω : OwenSpace b s ↦ owenScramble b ω x j) = fun _ ↦ 0 := by
      ext ω; simp only [owenScramble_apply]
      have hterm : ∀ a : ℕ, (scrambledDigit b ω x j a : ℝ) / (b : ℝ) ^ (a + 1) = 0 := fun a ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.not_lt.1 hb) with rfl | rfl
        · simp [scrambledDigit]
        · have : scrambledDigit 1 ω x j a = 0 := by
            have h0 := scrambledDigit_lt Nat.zero_lt_one ω x j a; omega
          simp [this]
      simp [hterm]
    rw [hzero]; exact measurable_const

private lemma tsum_b_adic_tail_lt_one {b : ℕ} (hb : 1 < b) {ξ : ℕ → ℕ}
    (hξ : ∀ a, ξ a < b) (hξ_inf : ∀ n, ∃ a ≥ n, ξ a + 1 < b) (m : ℕ) :
    0 ≤ (∑' k : ℕ, (ξ (m + k) : ℝ) / (b : ℝ) ^ (k + 1)) ∧
      (∑' k : ℕ, (ξ (m + k) : ℝ) / (b : ℝ) ^ (k + 1)) < 1 := by
  have hsum := summable_b_adic_digits hb fun k ↦ hξ (m + k)
  refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
  obtain ⟨a, ha, hlt⟩ := hξ_inf m
  let k₀ := a - m
  have hak : m + k₀ = a := Nat.add_sub_of_le ha
  have hle : ∀ k : ℕ, (ξ (m + k) : ℝ) / (b : ℝ) ^ (k + 1) ≤ ((b : ℝ) - 1) / (b : ℝ) ^ (k + 1) := by
    intro k; have h1 : (ξ (m + k) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hξ (m + k)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hstrict : (ξ (m + k₀) : ℝ) / (b : ℝ) ^ (k₀ + 1) < ((b : ℝ) - 1) / (b : ℝ) ^ (k₀ + 1) := by
    rw [hak]; have hbpos : (0 : ℝ) < (b : ℝ) ^ (k₀ + 1) := by positivity
    have h1 : (ξ a : ℝ) + 1 < (b : ℝ) := by exact_mod_cast hlt
    exact div_lt_div_of_pos_right (by linarith) hbpos
  calc ∑' k : ℕ, (ξ (m + k) : ℝ) / (b : ℝ) ^ (k + 1)
      < ∑' k : ℕ, ((b : ℝ) - 1) / (b : ℝ) ^ (k + 1) :=
        hsum.tsum_lt_tsum hle hstrict (summable_b_adic_geom hb)
    _ = 1 := tsum_b_adic_geom hb

/-- Digit-tail recovery: the `a₀`-th base-`b` fractional digit of `∑' a, ξ a / b ^ (a + 1)`
equals `ξ a₀` whenever `ξ a + 1 < b` infinitely often. -/
theorem realDigit_tsum_b_adic {b : ℕ} (hb : 1 < b) {ξ : ℕ → ℕ}
    (hξ : ∀ a, ξ a < b) (hξ_inf : ∀ n, ∃ a ≥ n, ξ a + 1 < b) (a₀ : ℕ) :
    realDigit b (∑' a : ℕ, (ξ a : ℝ) / (b : ℝ) ^ (a + 1)) a₀ = ξ a₀ := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hsum := summable_b_adic_digits hb hξ
  have hsplit := (hsum.sum_add_tsum_nat_add (a₀ + 1)).symm
  set tail := ∑' k : ℕ, (ξ (a₀ + 1 + k) : ℝ) / (b : ℝ) ^ (k + 1)
  have htail := tsum_b_adic_tail_lt_one hb hξ hξ_inf (a₀ + 1)
  have htsum_tail : (∑' k : ℕ, (ξ (k + (a₀ + 1)) : ℝ) / (b : ℝ) ^ (k + (a₀ + 1) + 1)) *
      (b : ℝ) ^ (a₀ + 1) = tail := by
    have hrew : (fun k : ℕ ↦ (ξ (k + (a₀ + 1)) : ℝ) / (b : ℝ) ^ (k + (a₀ + 1) + 1)) =
        fun k : ℕ ↦ ((b : ℝ) ^ (a₀ + 1))⁻¹ * ((ξ (a₀ + 1 + k) : ℝ) / (b : ℝ) ^ (k + 1)) := by
      ext k; rw [Nat.add_comm k (a₀ + 1), show a₀ + 1 + k + 1 = (a₀ + 1) + (k + 1) by omega,
        pow_add]; field_simp
    rw [hrew, tsum_mul_left]; dsimp only [tail]; field_simp
  let intPart : ℕ := ∑ a ∈ Finset.range (a₀ + 1), ξ a * b ^ (a₀ - a)
  have hsum_int : (∑ a ∈ Finset.range (a₀ + 1), (ξ a : ℝ) / (b : ℝ) ^ (a + 1)) *
      (b : ℝ) ^ (a₀ + 1) = (intPart : ℝ) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : a ≤ a₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rw [show a₀ + 1 = (a + 1) + (a₀ - a) by omega, pow_add]; push_cast [pow_add]; field_simp
  have hfl : Nat.floor ((∑' a : ℕ, (ξ a : ℝ) / (b : ℝ) ^ (a + 1)) * (b : ℝ) ^ (a₀ + 1)) =
      intPart := by
    rw [hsplit, add_mul, hsum_int, htsum_tail, Nat.floor_eq_iff (by positivity)]
    exact ⟨le_add_of_nonneg_right htail.1, by linarith [htail.2]⟩
  rw [realDigit_def, hfl]
  have hrev : intPart = ∑ d ∈ Finset.range (a₀ + 1), ξ (a₀ - d) * b ^ d := by
    have hr := Finset.sum_range_reflect (fun i ↦ ξ i * b ^ (a₀ - i)) (a₀ + 1)
    dsimp only [intPart]; rw [← hr]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd' : d ≤ a₀ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hd']
  rw [hrev]
  simpa [digit_def] using digit_sum_mul_pow (by omega : 0 < b) (m := a₀ + 1)
    (g := fun d ↦ ξ (a₀ - d)) (fun d _ ↦ hξ (a₀ - d)) (r := 0) (Nat.zero_lt_succ a₀)

/-- Under `owenMeasure b s` (`1 < b`), almost surely no coordinate ends in infinitely many
all-`(b - 1)` digits. -/
theorem ae_no_all_max_digit {b s : ℕ} (hb : 1 < b) (x : Fin s → ℝ) :
    ∀ᵐ ω ∂(owenMeasure b s),
      ∀ j : Fin s, ∀ n : ℕ, ∃ a ≥ n, scrambledDigit b ω x j a + 1 < b := by
  have hbpos : 0 < b := by omega
  rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro n
  let target : Fin b := ⟨b - 1, Nat.sub_lt hbpos Nat.zero_lt_one⟩
  let cyl : ℕ → Set (OwenSpace b s) := fun N ↦
    ((Finset.Ico n (n + N)).image (owenNodeOf hbpos x j) : Set (OwenNode b s)).pi
      fun node ↦ {π : Equiv.Perm (Fin b) |
        π ⟨realDigit b (x j) node.2.1, realDigit_lt hbpos (x j) node.2.1⟩ = target}
  have hsub : ∀ N : ℕ,
      {ω : OwenSpace b s | ∀ a ≥ n, ¬ scrambledDigit b ω x j a + 1 < b} ⊆ cyl N := by
    intro N ω hω node hnode
    rw [Finset.mem_coe, Finset.mem_image] at hnode; rcases hnode with ⟨a, ha, rfl⟩
    have hnot := hω a (Finset.mem_Ico.1 ha).1
    have hlt := scrambledDigit_lt hbpos ω x j a
    have heq : scrambledDigit b ω x j a = b - 1 := by omega
    simp only [scrambledDigit_def, hbpos, ↓reduceDIte] at heq; exact Fin.ext heq
  have hmeas_cyl : ∀ N : ℕ, owenMeasure b s (cyl N) = ((b : ℝ≥0∞)⁻¹) ^ N := fun N ↦ by
    rw [owenMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSpace.measurableSet_top)]
    rw [Finset.prod_image (fun _ _ _ _ h ↦ owenNodeOf_injective hbpos x j h),
      Finset.prod_congr rfl fun _ _ ↦ uniformPermMeasure_eval_eq _ target,
      Finset.prod_const, Nat.card_Ico]; simp
  have hinv_lt : (b : ℝ≥0∞)⁻¹ < 1 := by rw [ENNReal.inv_lt_one]; exact_mod_cast hb
  have hnull : owenMeasure b s
      {ω : OwenSpace b s | ∀ a ≥ n, ¬ scrambledDigit b ω x j a + 1 < b} = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hinv_lt)
      (Filter.Eventually.of_forall fun N ↦ (measure_mono (hsub N)).trans_eq (hmeas_cyl N)))
  simpa only [ae_iff, not_exists, not_and] using hnull

/-- Almost surely under `owenMeasure b s` (`1 < b`), `owenScramble b ω x` lies in `[0, 1)^s`. -/
theorem ae_owenScramble_mem_halfOpenUnitCube {b s : ℕ} (hb : 1 < b) (x : Fin s → ℝ) :
    ∀ᵐ ω ∂(owenMeasure b s), owenScramble b ω x ∈ halfOpenUnitCube s := by
  have hbpos : 0 < b := by omega
  filter_upwards [ae_no_all_max_digit hb x] with ω hω
  rw [halfOpenUnitCube_def, Set.mem_pi]
  exact fun j _ ↦ by
    have h0 := tsum_b_adic_tail_lt_one hb (fun a ↦ scrambledDigit_lt hbpos ω x j a) (hω j) 0
    simp only [Nat.zero_add] at h0; exact h0

/-- Almost surely under `owenMeasure b s` (`1 < b`), the fractional digits of `owenScramble b ω x`
agree everywhere with `scrambledDigit b ω x`. -/
theorem ae_realDigit_owenScramble {b s : ℕ} (hb : 1 < b) (x : Fin s → ℝ) :
    ∀ᵐ ω ∂(owenMeasure b s), ∀ j : Fin s, ∀ a : ℕ,
      realDigit b (owenScramble b ω x j) a = scrambledDigit b ω x j a := by
  have hbpos : 0 < b := by omega
  filter_upwards [ae_no_all_max_digit hb x] with ω hω j a
  exact realDigit_tsum_b_adic hb (fun i ↦ scrambledDigit_lt hbpos ω x j i) (hω j) a

/-- Digit characterization of membership in `[k / b ^ ℓ, (k + 1) / b ^ ℓ)` for `x ∈ [0, 1)`,
`1 < b`, and `k < b ^ ℓ`. -/
lemma mem_bAdicCell_iff_realDigit_eq {b ℓ k : ℕ} (hb : 1 < b) (hk : k < b ^ ℓ) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ((k : ℝ) / (b : ℝ) ^ ℓ ≤ x ∧ x < ((k + 1 : ℕ) : ℝ) / (b : ℝ) ^ ℓ) ↔
      ∀ a < ℓ, realDigit b x a = digit b k (ℓ - 1 - a) := by
  constructor
  · intro hcell a ha; exact realDigit_of_mem_cell hb ha hcell.1 hcell.2
  · intro hdig
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hbp : (0 : ℝ) < (b : ℝ) ^ ℓ := by positivity
    have hnonneg : 0 ≤ x * (b : ℝ) ^ ℓ := mul_nonneg hx.1 hbp.le
    set c := Nat.floor (x * (b : ℝ) ^ ℓ)
    have hc_lt : c < b ^ ℓ :=
      (Nat.floor_lt hnonneg).2 (by simpa using mul_lt_of_lt_one_left hbp hx.2)
    have hxc1 : (c : ℝ) / (b : ℝ) ^ ℓ ≤ x := (div_le_iff₀ hbp).2 (Nat.floor_le hnonneg)
    have hxc2 : x < ((c + 1 : ℕ) : ℝ) / (b : ℝ) ^ ℓ := by
      rw [lt_div_iff₀ hbp]; push_cast; exact Nat.lt_floor_add_one _
    have hck : c = k := by
      refine nat_eq_of_digit_eq hb fun j ↦ ?_
      by_cases hj : j < ℓ
      · have hc_dig := realDigit_of_mem_cell hb (by omega : ℓ - 1 - j < ℓ) hxc1 hxc2
        rw [hdig (ℓ - 1 - j) (by omega), show ℓ - 1 - (ℓ - 1 - j) = j by omega] at hc_dig
        exact hc_dig.symm
      · push Not at hj; have hbpow : b ^ ℓ ≤ b ^ j := Nat.pow_le_pow_right (by omega) hj
        rw [digit_eq_zero_of_lt (hc_lt.trans_le hbpow), digit_eq_zero_of_lt (hk.trans_le hbpow)]
    subst hck; exact ⟨hxc1, hxc2⟩

private lemma owenMeasure_preimage_elemInterval {b s : ℕ} (hb : 1 < b) (x : Fin s → ℝ)
    {ℓ k : Fin s → ℕ} (hk : ∀ j, k j < b ^ ℓ j) :
    owenMeasure b s {ω : OwenSpace b s | owenScramble b ω x ∈ elemInterval b s k ℓ} =
      (volume : Measure (Fin s → ℝ)) (elemInterval b s k ℓ) := by
  classical
  have hbpos : 0 < b := by omega
  let idx : Finset ((j : Fin s) × Fin (ℓ j)) := Finset.univ
  let toNode : ((j : Fin s) × Fin (ℓ j)) → OwenNode b s := fun p ↦ owenNodeOf hbpos x p.1 p.2.val
  have hinj : Function.Injective toNode := by
    rintro ⟨j₁, ⟨a₁, ha₁⟩⟩ ⟨j₂, ⟨a₂, ha₂⟩⟩ h
    have h1 : j₁ = j₂ := congrArg Prod.fst h
    have h2 : a₁ = a₂ := congrArg (fun q : OwenNode b s ↦ q.2.1) h
    subst h1; subst h2; rfl
  let targetOf : OwenNode b s → Fin b := fun node ↦
    ⟨digit b (k node.1) (ℓ node.1 - 1 - node.2.1), digit_lt hbpos (k node.1) _⟩
  let cyl : Set (OwenSpace b s) :=
    ((idx.image toNode : Finset (OwenNode b s)) : Set (OwenNode b s)).pi fun node ↦
      {π : Equiv.Perm (Fin b) |
        π ⟨realDigit b (x node.1) node.2.1, realDigit_lt hbpos (x node.1) node.2.1⟩ =
          targetOf node}
  have hae : {ω : OwenSpace b s | owenScramble b ω x ∈ elemInterval b s k ℓ} =ᵐ[owenMeasure b s]
      cyl := by
    filter_upwards [ae_owenScramble_mem_halfOpenUnitCube hb x, ae_realDigit_owenScramble hb x] with
      ω hcube hdig
    simp only [mem_elemInterval, Set.mem_Ico]
    have hiff1 : (∀ j : Fin s,
        (k j : ℝ) / (b : ℝ) ^ (ℓ j) ≤ owenScramble b ω x j ∧
          owenScramble b ω x j < ((k j + 1 : ℕ) : ℝ) / (b : ℝ) ^ (ℓ j)) ↔
        ∀ j : Fin s, ∀ a < ℓ j, scrambledDigit b ω x j a = digit b (k j) (ℓ j - 1 - a) := by
      refine forall_congr' fun j ↦ ?_
      have hjcube : owenScramble b ω x j ∈ Set.Ico (0 : ℝ) 1 := by
        rw [halfOpenUnitCube_def, Set.mem_pi] at hcube; exact hcube j (Set.mem_univ j)
      rw [mem_bAdicCell_iff_realDigit_eq hb (hk j) hjcube]
      exact forall₂_congr fun a _ ↦ by rw [hdig j a]
    push_cast at hiff1
    rw [hiff1]
    constructor
    · intro h node hnode
      rw [Finset.mem_coe, Finset.mem_image] at hnode; rcases hnode with ⟨⟨j, ⟨a, ha⟩⟩, _, rfl⟩
      have hja := h j a ha; simp only [scrambledDigit_def, hbpos, ↓reduceDIte] at hja
      exact Fin.ext hja
    · intro h j a ha
      have hnode := h (toNode ⟨j, ⟨a, ha⟩⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      simpa [scrambledDigit_def, hbpos, toNode, owenNodeOf, targetOf] using congrArg Fin.val hnode
  have hmeas_cyl : owenMeasure b s cyl = ((b : ℝ≥0∞) ^ (∑ j : Fin s, ℓ j))⁻¹ := by
    rw [owenMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSpace.measurableSet_top),
      Finset.prod_image (fun _ _ _ _ h ↦ hinj h),
      Finset.prod_congr rfl fun _ _ ↦ uniformPermMeasure_eval_eq _ _, Finset.prod_const]
    have hcard : idx.card = ∑ j : Fin s, ℓ j := by simp [idx, Fintype.card_sigma, Fintype.card_fin]
    rw [hcard, ← ENNReal.inv_pow]
  rw [measure_congr hae, hmeas_cyl, volume_elemInterval hbpos]

private lemma finset_prod_sub_abs_le {s : ℕ} (f g : Fin s → ℝ)
    (hf : ∀ j, f j ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ j, g j ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : ∀ j, |f j - g j| ≤ δ) :
    |∏ j : Fin s, f j - ∏ j : Fin s, g j| ≤ (s : ℝ) * δ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hid : f 0 * ∏ j : Fin s, f j.succ - g 0 * ∏ j : Fin s, g j.succ =
        (f 0 - g 0) * ∏ j : Fin s, f j.succ +
          g 0 * (∏ j : Fin s, f j.succ - ∏ j : Fin s, g j.succ) := by ring
    have h1 : |f 0 * ∏ j : Fin s, f j.succ - g 0 * ∏ j : Fin s, g j.succ| ≤
        |f 0 - g 0| * |∏ j : Fin s, f j.succ| +
          |g 0| * |∏ j : Fin s, f j.succ - ∏ j : Fin s, g j.succ| := by
      rw [hid]; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have hp_le : |∏ j : Fin s, f j.succ| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (hf j.succ).1)]
      exact (Finset.prod_induction (fun j : Fin s ↦ f j.succ) (fun x ↦ 0 ≤ x ∧ x ≤ 1)
        (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
          (mul_le_mul_of_nonneg_right ha.2 hb.1).trans (by simpa using hb.2)⟩)
        ⟨zero_le_one, le_rfl⟩ fun j _ ↦ ⟨(hf j.succ).1, (hf j.succ).2⟩).2
    have hg0_le : |g 0| ≤ 1 := by rw [abs_of_nonneg (hg 0).1]; exact (hg 0).2
    have htail := ih (fun j ↦ f j.succ) (fun j ↦ g j.succ) (fun j ↦ hf j.succ)
      (fun j ↦ hg j.succ) (fun j ↦ hδ j.succ)
    have ht1 : |f 0 - g 0| * |∏ j : Fin s, f j.succ| ≤ δ * 1 :=
      mul_le_mul (hδ 0) hp_le (abs_nonneg _) (le_trans (abs_nonneg _) (hδ 0))
    have ht2 : |g 0| * |∏ j : Fin s, f j.succ - ∏ j : Fin s, g j.succ| ≤ 1 * ((s : ℝ) * δ) :=
      mul_le_mul hg0_le htail (abs_nonneg _) zero_le_one
    calc |f 0 * ∏ j : Fin s, f j.succ - g 0 * ∏ j : Fin s, g j.succ|
        ≤ δ * 1 + 1 * ((s : ℝ) * δ) := h1.trans (add_le_add ht1 ht2)
      _ = ((s + 1 : ℕ) : ℝ) * δ := by push_cast; ring

private lemma volume_cellUnion_eq {b s : ℕ} (hb : 0 < b) (N : ℕ) (w : Fin s → ℕ) :
    (volume : Measure (Fin s → ℝ))
      (⋃ k ∈ Fintype.piFinset (fun j : Fin s ↦ Finset.range (w j)),
        elemInterval b s k (fun _ ↦ N)) =
      ENNReal.ofReal (∏ j : Fin s, (w j : ℝ) / (b : ℝ) ^ N) := by
  have hdisj : Set.PairwiseDisjoint
      (Fintype.piFinset (fun j : Fin s ↦ Finset.range (w j)) : Set (Fin s → ℕ))
      (fun k ↦ elemInterval b s k (fun _ ↦ N)) := fun _ _ _ _ hne ↦
    elemInterval_disjoint hb (fun _ ↦ N) hne
  rw [measure_biUnion_finset hdisj (fun k _ ↦ measurableSet_elemInterval b s k _)]
  have hterm : ∀ k ∈ Fintype.piFinset (fun j : Fin s ↦ Finset.range (w j)),
      (volume : Measure (Fin s → ℝ)) (elemInterval b s k (fun _ ↦ N)) =
        ENNReal.ofReal (((b : ℝ) ^ (s * N))⁻¹) := fun _ _ ↦ by
    rw [volume_elemInterval hb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Fintype.card_piFinset]
  simp only [Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; congr 1
  have hpow : ((b : ℝ) ^ (s * N))⁻¹ = ∏ _j : Fin s, ((b : ℝ) ^ N)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow, ← inv_pow,
      mul_comm s N, pow_mul]
  rw [Nat.cast_prod, hpow, ← Finset.prod_mul_distrib]; simp [div_eq_mul_inv]

private lemma measure_eq_of_b_adic_squeeze {b s : ℕ} (hb : 1 < b) (μ ν : Measure (Fin s → ℝ))
    (hν_top : ∀ S, ν S ≠ ⊤) (hμ_top : ∀ S, μ S ≠ ⊤) (B : Set (Fin s → ℝ))
    (hL_vol : ∀ N : ℕ, ∃ L U : Set (Fin s → ℝ), ∃ u v : Fin s → ℕ,
      (∀ j, u j ≤ v j ∧ v j ≤ u j + 1 ∧ v j ≤ b ^ N) ∧
      volume L = ENNReal.ofReal (∏ j : Fin s, (u j : ℝ) / (b : ℝ) ^ N) ∧
      volume U = ENNReal.ofReal (∏ j : Fin s, (v j : ℝ) / (b : ℝ) ^ N) ∧
      volume L ≤ ν B ∧ ν B ≤ volume U ∧ volume L ≤ μ B ∧ μ B ≤ volume U) :
    ν B = μ B := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hreal_diff : ∀ N : ℕ, |(ν B).toReal - (μ B).toReal| ≤ (s : ℝ) * (1 / (b : ℝ) ^ N) := by
    intro N; rcases hL_vol N with ⟨L, U, u, v, huv, hLv, hUv, hLν, hνU, hLμ, hμU⟩
    have hL_fin : volume L ≠ ⊤ := by rw [hLv]; exact ENNReal.ofReal_ne_top
    have hU_fin : volume U ≠ ⊤ := by rw [hUv]; exact ENNReal.ofReal_ne_top
    have h1 := ENNReal.toReal_mono (hν_top B) hLν
    have h2 := ENNReal.toReal_mono hU_fin hνU
    have h3 := ENNReal.toReal_mono (hμ_top B) hLμ
    have h4 := ENNReal.toReal_mono hU_fin hμU
    have habs : |(ν B).toReal - (μ B).toReal| ≤ (volume U).toReal - (volume L).toReal :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    rw [hLv, hUv, ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ by positivity),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ by positivity)] at habs
    refine habs.trans (le_trans (le_abs_self _) (finset_prod_sub_abs_le _ _
      (fun j ↦ ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast (huv j).2.2)⟩)
      (fun j ↦ ⟨by positivity, (div_le_one (by positivity)).2
        (by exact_mod_cast (huv j).1.trans (huv j).2.2)⟩)
      fun j ↦ ?_))
    have hnonneg : 0 ≤ (v j : ℝ) / (b : ℝ) ^ N - (u j : ℝ) / (b : ℝ) ^ N := by
      rw [← sub_div]; exact div_nonneg (sub_nonneg.2 (by exact_mod_cast (huv j).1)) (by positivity)
    rw [abs_of_nonneg hnonneg, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hv_le : (v j : ℝ) ≤ (u j : ℝ) + 1 := by exact_mod_cast (huv j).2.1
    linarith
  have htend : Filter.Tendsto (fun N : ℕ ↦ (s : ℝ) * (1 / (b : ℝ) ^ N)) Filter.atTop (nhds 0) := by
    have h1b : (1 : ℝ) / (b : ℝ) < 1 := (div_lt_one hbpos).2 (by exact_mod_cast hb)
    simpa only [one_div_pow, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1b).const_mul (s : ℝ)
  exact (ENNReal.toReal_eq_toReal_iff' (hν_top B) (hμ_top B)).1 (sub_eq_zero.1
    (abs_nonpos_iff.1 (ge_of_tendsto htend (Filter.Eventually.of_forall hreal_diff))))

/-- **Single-point uniformity of Owen scrambling**: for `1 < b` and any `x : Fin s → ℝ`, the
pushforward of `owenMeasure b s` under `ω ↦ owenScramble b ω x` equals Lebesgue measure
restricted to `[0, 1]^s`. -/
theorem map_owenScramble_eq_volume_restrict {b s : ℕ} (hb : 1 < b) (x : Fin s → ℝ) :
    (owenMeasure b s).map (fun ω ↦ owenScramble b ω x) = volume.restrict (unitCube s) := by
  classical
  have hbpos : 0 < b := by omega
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀]⟩
  have hpi : volume.restrict (unitCube s) = Measure.pi (fun _ : Fin s ↦ μ₀) := by
    change (Measure.pi fun _ : Fin s ↦ (volume : Measure ℝ)).restrict (unitCube s) = _
    rw [unitCube_def, Measure.restrict_pi_pi]
  let ν : Measure (Fin s → ℝ) := (owenMeasure b s).map (fun ω ↦ owenScramble b ω x)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by
      dsimp only [ν]
      rw [Measure.map_apply (measurable_owenScramble b s x) MeasurableSet.univ]
      simp⟩
  have hho_meas : MeasurableSet (halfOpenUnitCube s) := by
    rw [halfOpenUnitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hcube_meas : MeasurableSet (unitCube s) := by
    rw [unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hν_compl : ν (halfOpenUnitCube s)ᶜ = 0 := by
    dsimp only [ν]; rw [Measure.map_apply (measurable_owenScramble b s x) hho_meas.compl]
    have hcompl : (fun ω ↦ owenScramble b ω x) ⁻¹' (halfOpenUnitCube s)ᶜ =
        {ω | ¬ owenScramble b ω x ∈ halfOpenUnitCube s} := rfl
    rw [hcompl, ← ae_iff]; exact ae_owenScramble_mem_halfOpenUnitCube hb x
  have hpi_ho : Measure.pi (fun _ : Fin s ↦ μ₀) (halfOpenUnitCube s) = 1 := by
    rw [halfOpenUnitCube_def, Measure.pi_pi]
    exact Finset.prod_eq_one fun _ _ ↦ by
      simp [μ₀, Measure.restrict_apply measurableSet_Ico,
        Set.inter_eq_left.2 Set.Ico_subset_Icc_self]
  have h_ae_ho : ∀ᵐ y ∂ν, y ∈ halfOpenUnitCube s := by rwa [ae_iff]
  have hpi_ae_ho : ∀ᵐ y ∂(Measure.pi (fun _ : Fin s ↦ μ₀)), y ∈ halfOpenUnitCube s := by
    rw [ae_iff, show {y | ¬ y ∈ halfOpenUnitCube s} = (halfOpenUnitCube s)ᶜ from rfl,
      measure_compl hho_meas (measure_ne_top _ _), measure_univ, hpi_ho, tsub_self]
  have hmeas_ν : ∀ S : Fin s → Set ℝ, (∀ j, S j ∈ Set.range Set.Iio) →
      ν (Set.pi Set.univ S) = ∏ j : Fin s, μ₀ (S j) := by
    intro S hS; choose r hr using hS
    rw [Set.pi_congr rfl (fun j _ ↦ (hr j).symm : ∀ j ∈ Set.univ, S j = Set.Iio (r j)),
      Finset.prod_congr rfl fun j _ ↦ by rw [← hr j]]
    let B := Set.pi Set.univ (fun j ↦ Set.Iio (r j))
    have hνB_eq : ν B = ν (B ∩ halfOpenUnitCube s) :=
      measure_congr (h_ae_ho.mono fun y hy ↦ by simp [hy])
    have hpiB_eq : Measure.pi (fun _ : Fin s ↦ μ₀) B =
        Measure.pi (fun _ : Fin s ↦ μ₀) (B ∩ halfOpenUnitCube s) :=
      measure_congr (hpi_ae_ho.mono fun y hy ↦ by simp [hy])
    let cellUnion : (Fin s → ℕ) → ℕ → Set (Fin s → ℝ) := fun w N ↦
      ⋃ k ∈ Fintype.piFinset (fun j : Fin s ↦ Finset.range (w j)),
        elemInterval b s k (fun _ ↦ N)
    have hsqueeze := measure_eq_of_b_adic_squeeze hb (Measure.pi fun _ : Fin s ↦ μ₀) ν
      (fun S ↦ measure_ne_top ν S) (fun S ↦ measure_ne_top _ S) B fun N ↦ ?_
    · dsimp only [B] at hsqueeze; rw [hsqueeze, Measure.pi_pi]
    · let u : Fin s → ℕ :=
        fun j ↦ if r j ≤ 0 then 0 else min (b ^ N) (Nat.floor (r j * (b : ℝ) ^ N))
      let v : Fin s → ℕ :=
        fun j ↦ if r j ≤ 0 then 0 else min (b ^ N) (Nat.floor (r j * (b : ℝ) ^ N) + 1)
      have huv : ∀ j, u j ≤ v j ∧ v j ≤ u j + 1 ∧ v j ≤ b ^ N := fun j ↦ by
        dsimp only [u, v]; split_ifs <;> [exact ⟨le_rfl, by omega, Nat.zero_le _⟩;
          exact ⟨min_le_min_left _ (Nat.le_succ _), by omega, Nat.min_le_left _ _⟩]
      have hu_le : ∀ j, u j ≤ b ^ N := fun j ↦ (huv j).1.trans (huv j).2.2
      have hv_le : ∀ j, v j ≤ b ^ N := fun j ↦ (huv j).2.2
      have hL_sub : cellUnion u N ⊆ B ∩ halfOpenUnitCube s := by
        intro y hy
        simp only [cellUnion, Set.mem_iUnion, exists_prop, Fintype.mem_piFinset, Finset.mem_range,
          mem_elemInterval, Set.mem_Ico] at hy
        rcases hy with ⟨k, hk, hy⟩
        refine ⟨?_, elemInterval_subset_halfOpenUnitCube hbpos
          (fun j ↦ lt_of_lt_of_le (hk j) (hu_le j)) (by simp [mem_elemInterval, hy])⟩
        rw [Set.mem_pi]; intro j _; have hkj := hk j; dsimp only [u] at hkj
        split_ifs at hkj with hr0
        · exact absurd hkj (Nat.not_lt_zero _)
        · have hbp : (0 : ℝ) < (b : ℝ) ^ N := by positivity
          have hle_fl : k j + 1 ≤ Nat.floor (r j * (b : ℝ) ^ N) :=
            Nat.succ_le_of_lt (lt_of_lt_of_le hkj (Nat.min_le_right _ _))
          have hle_fl' : (k j : ℝ) + 1 ≤ (Nat.floor (r j * (b : ℝ) ^ N) : ℝ) := by
            exact_mod_cast hle_fl
          have hle_r : ((k j : ℝ) + 1) / (b : ℝ) ^ N ≤ r j :=
            (div_le_iff₀ hbp).2 (le_trans hle_fl'
              (Nat.floor_le (mul_nonneg (not_le.1 hr0).le hbp.le)))
          exact lt_of_lt_of_le (hy j).2 hle_r
      have hU_sup : B ∩ halfOpenUnitCube s ⊆ cellUnion v N := by
        intro y ⟨hyB, hyho⟩
        rw [Set.mem_pi] at hyB; rw [halfOpenUnitCube_def, Set.mem_pi] at hyho
        simp only [cellUnion, Set.mem_iUnion, exists_prop, Fintype.mem_piFinset, Finset.mem_range,
          mem_elemInterval, Set.mem_Ico]
        refine ⟨fun j ↦ Nat.floor (y j * (b : ℝ) ^ N), fun j ↦ ?_, fun j ↦ ?_⟩
        · have hyj := hyho j (Set.mem_univ j); have hyr : y j < r j := hyB j (Set.mem_univ j)
          have hbp : (0 : ℝ) < (b : ℝ) ^ N := by positivity
          have hr_not : ¬ r j ≤ 0 := not_le.2 (hyj.1.trans_lt hyr)
          simp only [v, hr_not, ↓reduceIte, lt_min_iff]
          exact ⟨(Nat.floor_lt (mul_nonneg hyj.1 hbp.le)).2
              (by simpa using mul_lt_of_lt_one_left hbp hyj.2),
            Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_right hyr.le hbp.le))⟩
        · have hyj := hyho j (Set.mem_univ j); have hbp : (0 : ℝ) < (b : ℝ) ^ N := by positivity
          have hnn : 0 ≤ y j * (b : ℝ) ^ N := mul_nonneg hyj.1 hbp.le
          exact ⟨(div_le_iff₀ hbp).2 (Nat.floor_le hnn),
            (lt_div_iff₀ hbp).2 (Nat.lt_floor_add_one _)⟩
      have hν_eq_vol : ∀ (w : Fin s → ℕ) (hw : ∀ j, w j ≤ b ^ N),
          ν (cellUnion w N) = volume (cellUnion w N) := fun w hw ↦ by
        have hdisj : Set.PairwiseDisjoint
            (Fintype.piFinset (fun j : Fin s ↦ Finset.range (w j)) : Set (Fin s → ℕ))
            (fun k ↦ elemInterval b s k (fun _ ↦ N)) := fun _ _ _ _ hne ↦
          elemInterval_disjoint hbpos (fun _ ↦ N) hne
        rw [measure_biUnion_finset hdisj (fun k _ ↦ measurableSet_elemInterval b s k _),
          measure_biUnion_finset hdisj (fun k _ ↦ measurableSet_elemInterval b s k _)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [ν]; rw [Measure.map_apply (measurable_owenScramble b s x)
          (measurableSet_elemInterval b s k _)]
        exact owenMeasure_preimage_elemInterval hb x
          (fun j ↦ lt_of_lt_of_le (Finset.mem_range.1 ((Fintype.mem_piFinset.1 hk) j)) (hw j))
      have hsub_cube : ∀ (w : Fin s → ℕ) (hw : ∀ j, w j ≤ b ^ N), cellUnion w N ⊆ unitCube s := by
        intro w hw y hy
        simp only [cellUnion, Set.mem_iUnion, exists_prop, Fintype.mem_piFinset,
          Finset.mem_range] at hy
        rcases hy with ⟨k, hk, hy⟩
        have hho := elemInterval_subset_halfOpenUnitCube hbpos
          (fun j ↦ lt_of_lt_of_le (hk j) (hw j)) hy
        rw [halfOpenUnitCube_def, Set.mem_pi] at hho; rw [unitCube_def, Set.mem_pi]
        exact fun j _ ↦ Set.Ico_subset_Icc_self (hho j (Set.mem_univ j))
      refine ⟨cellUnion u N, cellUnion v N, u, v, huv, volume_cellUnion_eq hbpos N u,
        volume_cellUnion_eq hbpos N v, ?_, ?_, ?_, ?_⟩
      · rw [← hν_eq_vol u hu_le, hνB_eq]; exact measure_mono hL_sub
      · rw [← hν_eq_vol v hv_le, hνB_eq]; exact measure_mono hU_sup
      · calc volume (cellUnion u N)
            = (volume : Measure (Fin s → ℝ)).restrict (unitCube s) (cellUnion u N) := by
              rw [Measure.restrict_apply' hcube_meas, Set.inter_eq_left.2 (hsub_cube u hu_le)]
          _ = Measure.pi (fun _ : Fin s ↦ μ₀) (cellUnion u N) := by rw [hpi]
          _ ≤ Measure.pi (fun _ : Fin s ↦ μ₀) B := by rw [hpiB_eq]; exact measure_mono hL_sub
      · calc Measure.pi (fun _ : Fin s ↦ μ₀) B
            ≤ Measure.pi (fun _ : Fin s ↦ μ₀) (cellUnion v N) := by
              rw [hpiB_eq]; exact measure_mono hU_sup
          _ = (volume : Measure (Fin s → ℝ)).restrict (unitCube s) (cellUnion v N) := by rw [hpi]
          _ = volume (cellUnion v N) := by
              rw [Measure.restrict_apply' hcube_meas, Set.inter_eq_left.2 (hsub_cube v hv_le)]
  have hC_gen : ∀ _ : Fin s,
      MeasurableSpace.generateFrom (Set.range Set.Iio) = Real.measurableSpace :=
    fun _ ↦ (borel_eq_generateFrom_Iio ℝ).symm.trans BorelSpace.measurable_eq.symm
  have hC_pi : ∀ _ : Fin s, IsPiSystem (Set.range (Set.Iio : ℝ → Set ℝ)) := by
    rintro _ _ ⟨a, rfl⟩ _ ⟨b', rfl⟩ _; exact ⟨min a b', Set.Iio_inter_Iio.symm⟩
  have hC_span : ∀ _ : Fin s, μ₀.FiniteSpanningSetsIn (Set.range (Set.Iio : ℝ → Set ℝ)) := fun _ ↦
    { set := fun n ↦ Set.Iio (n : ℝ), set_mem := fun n ↦ ⟨(n : ℝ), rfl⟩
      finite := fun n ↦ lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by simp)
      spanning := Set.iUnion_eq_univ_iff.2 fun y ↦ exists_nat_gt y }
  exact (Measure.pi_eq_generateFrom hC_gen hC_pi hC_span hmeas_ν).symm.trans hpi.symm

/-- `ω ↦ owenScramble b ω x` is measure-preserving from `owenMeasure b s` to
`volume.restrict (unitCube s)` for `1 < b`. -/
theorem measurePreserving_owenScramble {b s : ℕ} (hb : 1 < b) (x : Fin s → ℝ) :
    MeasurePreserving (fun ω ↦ owenScramble b ω x) (owenMeasure b s)
      (volume.restrict (unitCube s)) :=
  ⟨measurable_owenScramble b s x, map_owenScramble_eq_volume_restrict hb x⟩

end QMC
