module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Exchangeability.Basic

import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Group-Invariant Randomization, Permutation $p$-Values, and Sign-Flip Symmetrization

Exact and Monte Carlo group-invariant randomization tests, exchangeable permutation $p$-values,
and coordinatewise sign-flip symmetrization:

- `IsGroupInvariantLaw` ($P \circ (g \cdot \cdot)^{-1} = P$), orbit counts `orbitGeCount`,
  `orbitGtCount`, `orbitEqCount`, discrete `randomizationPValue`, and tie-broken `randomizedPValue`.
- Finite-sample super-uniformity (`measureReal_randomizationPValue_le`) and exact randomized
  uniformity (`measureReal_prod_randomizedPValue_le`).
- Exchangeable `DomMulAct (Equiv.Perm (Fin n))` permutation tests, `Fin n → ℤˣ` sign-flip tests,
  and $+1$ Monte Carlo validity (`monteCarloPValue`) versus level-$0$ failure of the unadjusted
  ratio (`measureReal_prod_unadjusted_monteCarlo_pos_iff`).

## Main declarations

- `ProbabilityTheory.IsGroupInvariantLaw`, `ProbabilityTheory.orbitGeCount`,
  `ProbabilityTheory.orbitGtCount`, `ProbabilityTheory.orbitEqCount`,
  `ProbabilityTheory.randomizationPValue`, `ProbabilityTheory.randomizedPValue`,
  `ProbabilityTheory.monteCarloPValue`.
- `ProbabilityTheory.measureReal_randomizationPValue_le`,
  `ProbabilityTheory.measureReal_prod_randomizedPValue_le`,
  `ProbabilityTheory.measureReal_prod_monteCarloPValue_le`,
  `ProbabilityTheory.measureReal_prod_unadjusted_monteCarlo_pos_iff`.

## References

* Leonardo Cella, Ryan Martin, *Validity, consonant plausibility measures, and conformal
  prediction*, arXiv:2001.09225 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

private lemma intUnits_smul_eq_id_or_neg {E : Type*} [AddGroup E] (ε : ℤˣ) :
    (fun x : E ↦ ε • x) = id ∨ (fun x : E ↦ ε • x) = Neg.neg :=
  (Int.isUnit_eq_one_or ε.isUnit).imp (fun h ↦ by ext x; simp [Units.smul_def, h])
    (fun h ↦ by ext x; simp [Units.smul_def, h])

namespace DomMulAct

/-- Reindexing functions `α → β` on the domain by a fixed element of `DomMulAct M` is measurable. -/
instance instMeasurableConstSMul {M α β : Type*} [SMul M α] [MeasurableSpace β] :
    MeasurableConstSMul (DomMulAct M) (α → β) where
  measurable_const_smul g :=
    measurable_pi_iff.2 fun a ↦ measurable_pi_apply (DomMulAct.mk.symm g • a)

end DomMulAct

namespace Int

/-- Multiplication by $\pm 1 \in \mathbb{Z}^\times$ acts measurably under `MeasurableNeg`. -/
instance instMeasurableConstSMulUnits {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableNeg E] : MeasurableConstSMul ℤˣ E where
  measurable_const_smul ε := by
    rcases intUnits_smul_eq_id_or_neg (E := E) ε with h | h <;> rw [h]
    exacts [measurable_id, measurable_neg]

end Int

namespace Pi

/-- Coordinatewise scalar multiplication by `∀ i, M i` on `∀ i, α i` is measurable. -/
instance instMeasurableConstSMulPi {ι : Type*} {M α : ι → Type*} [∀ i, SMul (M i) (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableConstSMul (M i) (α i)] :
    MeasurableConstSMul (∀ i, M i) (∀ i, α i) where
  measurable_const_smul g := measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).const_smul (g i)

end Pi

namespace Units

/-- Singletons in `Mˣ` are measurable whenever singletons in `M` are measurable. -/
instance instMeasurableSingletonClass {M : Type*} [Monoid M] [MeasurableSpace M]
    [MeasurableSingletonClass M] : MeasurableSingletonClass Mˣ where
  measurableSet_singleton u :=
    ⟨{(u : M)}, measurableSet_singleton _, by ext v; simp [Units.ext_iff]⟩

end Units

namespace ProbabilityTheory

/-! ### Group-invariant null laws and orbit rank $p$-values -/

section InvariantLaw

/-- A measure $P$ on $\mathcal{X}$ is $G$-invariant (`IsGroupInvariantLaw G P`) if pushing $P$
forward along $x \mapsto g \cdot x$ leaves $P$ unchanged for every $g \in G$. -/
def IsGroupInvariantLaw (G : Type*) {𝒳 : Type*} [MeasurableSpace 𝒳] [SMul G 𝒳]
    (P : Measure 𝒳) : Prop := ∀ g : G, P.map (fun x ↦ g • x) = P

variable {G 𝒳 : Type*} [MeasurableSpace 𝒳] [SMul G 𝒳]

/-- Definitional equation for `IsGroupInvariantLaw`. -/
theorem isGroupInvariantLaw_def (P : Measure 𝒳) :
    IsGroupInvariantLaw G P = ∀ g : G, P.map (fun x ↦ g • x) = P := rfl

/-- Characterization of `IsGroupInvariantLaw G P` by pushforward invariance under every `g : G`. -/
@[simp, grind =] theorem isGroupInvariantLaw_iff {P : Measure 𝒳} :
    IsGroupInvariantLaw G P ↔ ∀ g : G, P.map (fun x ↦ g • x) = P := Iff.rfl

/-- Under measurable scalar multiplication, `IsGroupInvariantLaw G P` gives
`SMulInvariantMeasure G 𝒳 P`. -/
theorem IsGroupInvariantLaw.smulInvariantMeasure [MeasurableConstSMul G 𝒳] {P : Measure 𝒳}
    (hP : IsGroupInvariantLaw G P) : SMulInvariantMeasure G 𝒳 P where
  measure_preimage_smul g s hs := by rw [← Measure.map_apply (measurable_const_smul g) hs, hP g]

/-- Under measurable scalar multiplication, `IsGroupInvariantLaw G P` is equivalent to
`SMulInvariantMeasure G 𝒳 P`. -/
theorem isGroupInvariantLaw_iff_smulInvariantMeasure [MeasurableConstSMul G 𝒳] {P : Measure 𝒳} :
    IsGroupInvariantLaw G P ↔ SMulInvariantMeasure G 𝒳 P := by
  refine ⟨IsGroupInvariantLaw.smulInvariantMeasure, fun h g ↦ Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_smul g) hs]; exact h.measure_preimage_smul g hs

end InvariantLaw

section InvariantGroupLaw

variable {G 𝒳 : Type*} [Group G] [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableConstSMul G 𝒳]

/-- A group-invariant measure assigns the same real mass to `(g • ·) ⁻¹' s` and `s`. -/
theorem IsGroupInvariantLaw.measureReal_preimage_smul {P : Measure 𝒳}
    (hP : IsGroupInvariantLaw G P) (g : G) (s : Set 𝒳) :
    P.real ((fun x ↦ g • x) ⁻¹' s) = P.real s := by
  have : SMulInvariantMeasure G 𝒳 P := hP.smulInvariantMeasure
  simp [Measure.real, measure_preimage_smul]

end InvariantGroupLaw

/-- Any negation-invariant measure on a measurable additive group is `ℤˣ`-invariant. -/
theorem isGroupInvariantLaw_intUnits {E : Type*} [AddGroup E] [MeasurableSpace E]
    (P : Measure E) [P.IsNegInvariant] : IsGroupInvariantLaw ℤˣ P := fun ε ↦ by
  rcases intUnits_smul_eq_id_or_neg (E := E) ε with h | h <;> rw [h]
  exacts [Measure.map_id, Measure.map_neg_eq_self P]

/-- The Rademacher law on $\mathbb{R}$ is invariant under the sign action of $\mathbb{Z}^\times$. -/
theorem isGroupInvariantLaw_rademacherMeasure :
    IsGroupInvariantLaw ℤˣ TauCeti.Probability.rademacherMeasure := isGroupInvariantLaw_intUnits _

/-- Positive witness: a probability measure on $\mathbb{R}$ invariant under $\mathbb{Z}^\times$. -/
theorem exists_isGroupInvariantLaw_rademacher :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ IsGroupInvariantLaw ℤˣ P :=
  ⟨TauCeti.Probability.rademacherMeasure, inferInstance, isGroupInvariantLaw_rademacherMeasure⟩

/-- Negative witness: `Measure.dirac (1 : ℝ)` is not $\mathbb{Z}^\times$-invariant. -/
theorem not_isGroupInvariantLaw_dirac_one : ¬ IsGroupInvariantLaw ℤˣ (Measure.dirac (1 : ℝ)) :=
  fun h ↦ by
    have hmap := h (-1 : ℤˣ)
    rw [show (fun x : ℝ ↦ (-1 : ℤˣ) • x) = Neg.neg by ext x; simp [Units.smul_def],
      Measure.map_dirac' measurable_neg] at hmap
    have heval := congrArg (fun μ : Measure ℝ ↦ μ {(1 : ℝ)}) hmap
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton (1 : ℝ)),
      Measure.dirac_apply' _ (MeasurableSet.singleton (1 : ℝ)),
      Set.indicator_of_notMem (by norm_num : (-1 : ℝ) ∉ ({(1 : ℝ)} : Set ℝ))] at heval
    exact zero_ne_one heval

/-- Negative witness: a probability measure on $\mathbb{R}$ failing `IsGroupInvariantLaw ℤˣ`. -/
theorem exists_not_isGroupInvariantLaw_dirac :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ ¬ IsGroupInvariantLaw ℤˣ P :=
  ⟨Measure.dirac (1 : ℝ), inferInstance, not_isGroupInvariantLaw_dirac_one⟩

section OrbitDefs

variable (G : Type*) [Fintype G] {𝒳 : Type*} [SMul G 𝒳]

/-- Upper-tail orbit count $M_{\ge}(T; x) = |\{g \in G : T(x) \le T(g \cdot x)\}|$. -/
noncomputable def orbitGeCount (T : 𝒳 → ℝ) (x : 𝒳) : ℕ := by
  classical exact (Finset.univ.filter fun g : G ↦ T x ≤ T (g • x)).card

/-- Strict upper-tail orbit count $M_{>}(T; x) = |\{g \in G : T(x) < T(g \cdot x)\}|$. -/
noncomputable def orbitGtCount (T : 𝒳 → ℝ) (x : 𝒳) : ℕ := by
  classical exact (Finset.univ.filter fun g : G ↦ T x < T (g • x)).card

/-- Tie orbit count $M_{=}(T; x) = |\{g \in G : T(g \cdot x) = T(x)\}|$. -/
noncomputable def orbitEqCount (T : 𝒳 → ℝ) (x : 𝒳) : ℕ := by
  classical exact (Finset.univ.filter fun g : G ↦ T (g • x) = T x).card

/-- Discrete randomization $p$-value $p_G(T; x) = M_{\ge}(T; x) / |G|$. -/
noncomputable def randomizationPValue (T : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  (orbitGeCount G T x : ℝ) / (Fintype.card G : ℝ)

/-- Randomized $p$-value $p_{G, \mathrm{rand}}(T; x, u) = (M_{>}(T; x) + u M_{=}(T; x)) / |G|$. -/
noncomputable def randomizedPValue (T : 𝒳 → ℝ) (x : 𝒳) (u : ℝ) : ℝ :=
  ((orbitGtCount G T x : ℝ) + u * (orbitEqCount G T x : ℝ)) / (Fintype.card G : ℝ)

/-- Definitional equation for `orbitGeCount`. -/
theorem orbitGeCount_def (T : 𝒳 → ℝ) (x : 𝒳) : orbitGeCount G T x =
    (by classical exact (Finset.univ.filter fun g : G ↦ T x ≤ T (g • x)).card) := rfl

/-- Definitional equation for `orbitGtCount`. -/
theorem orbitGtCount_def (T : 𝒳 → ℝ) (x : 𝒳) : orbitGtCount G T x =
    (by classical exact (Finset.univ.filter fun g : G ↦ T x < T (g • x)).card) := rfl

/-- Definitional equation for `orbitEqCount`. -/
theorem orbitEqCount_def (T : 𝒳 → ℝ) (x : 𝒳) : orbitEqCount G T x =
    (by classical exact (Finset.univ.filter fun g : G ↦ T (g • x) = T x).card) := rfl

/-- Definitional equation for `randomizationPValue`. -/
theorem randomizationPValue_def (T : 𝒳 → ℝ) (x : 𝒳) :
    randomizationPValue G T x = (orbitGeCount G T x : ℝ) / (Fintype.card G : ℝ) := rfl

/-- Definitional equation for `randomizedPValue`. -/
theorem randomizedPValue_def (T : 𝒳 → ℝ) (x : 𝒳) (u : ℝ) : randomizedPValue G T x u =
    ((orbitGtCount G T x : ℝ) + u * (orbitEqCount G T x : ℝ)) / (Fintype.card G : ℝ) := rfl

/-- For a constant test statistic, the upper-tail orbit count equals `Fintype.card G`. -/
@[simp] theorem orbitGeCount_const (c : ℝ) (x : 𝒳) :
    orbitGeCount G (fun _ ↦ c) x = Fintype.card G := by classical simp [orbitGeCount_def]

/-- For a constant test statistic, the strict upper-tail orbit count equals `0`. -/
@[simp] theorem orbitGtCount_const (c : ℝ) (x : 𝒳) :
    orbitGtCount G (fun _ ↦ c) x = 0 := by classical simp [orbitGtCount_def]

/-- For a constant test statistic, the tie orbit count equals `Fintype.card G`. -/
@[simp] theorem orbitEqCount_const (c : ℝ) (x : 𝒳) :
    orbitEqCount G (fun _ ↦ c) x = Fintype.card G := by classical simp [orbitEqCount_def]

/-- For a constant test statistic on a nonempty finite group, the discrete randomization $p$-value
equals `1`. -/
@[simp] theorem randomizationPValue_const [Nonempty G] (c : ℝ) (x : 𝒳) :
    randomizationPValue G (fun _ ↦ c) x = 1 := by
  rw [randomizationPValue_def, orbitGeCount_const,
    div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- For a constant test statistic on a nonempty finite group, the randomized $p$-value equals the
tie-breaking variable `u`. -/
@[simp] theorem randomizedPValue_const [Nonempty G] (c : ℝ) (x : 𝒳) (u : ℝ) :
    randomizedPValue G (fun _ ↦ c) x u = u := by
  rw [randomizedPValue_def, orbitGtCount_const, orbitEqCount_const, Nat.cast_zero, zero_add,
    mul_div_assoc, div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero), mul_one]

/-- Decomposes $M_{\ge}(T; x) = M_{>}(T; x) + M_{=}(T; x)$. -/
theorem orbitGeCount_eq_add (T : 𝒳 → ℝ) (x : 𝒳) :
    orbitGeCount G T x = orbitGtCount G T x + orbitEqCount G T x := by
  classical
  rw [orbitGeCount_def, orbitGtCount_def, orbitEqCount_def, ← Finset.card_union_of_disjoint]
  · congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h ↦ h.lt_or_eq.imp_right Eq.symm, fun h ↦ h.elim le_of_lt (fun he ↦ he.symm.le)⟩
  · rw [Finset.disjoint_filter]; exact fun _ _ hlt heq ↦ hlt.ne heq.symm

/-- The upper-tail orbit count $M_{\ge}(T; x)$ is bounded above by `Fintype.card G`. -/
theorem orbitGeCount_le_card (T : 𝒳 → ℝ) (x : 𝒳) : orbitGeCount G T x ≤ Fintype.card G := by
  classical rw [orbitGeCount_def]; exact Finset.card_filter_le Finset.univ _

/-- The strict upper-tail orbit count $M_{>}(T; x)$ is at most $M_{\ge}(T; x)$. -/
theorem orbitGtCount_le_orbitGeCount (T : 𝒳 → ℝ) (x : 𝒳) :
    orbitGtCount G T x ≤ orbitGeCount G T x := orbitGeCount_eq_add G T x ▸ Nat.le_add_right _ _

/-- The tie orbit count $M_{=}(T; x)$ is at most $M_{\ge}(T; x)$. -/
theorem orbitEqCount_le_orbitGeCount (T : 𝒳 → ℝ) (x : 𝒳) :
    orbitEqCount G T x ≤ orbitGeCount G T x := orbitGeCount_eq_add G T x ▸ Nat.le_add_left _ _

/-- Setting the tie-breaking variable to `1` recovers the discrete randomization $p$-value. -/
@[simp, grind =] theorem randomizedPValue_one (T : 𝒳 → ℝ) (x : 𝒳) :
    randomizedPValue G T x 1 = randomizationPValue G T x := by
  rw [randomizedPValue_def, randomizationPValue_def, one_mul, ← Nat.cast_add, ← orbitGeCount_eq_add]

/-- Setting the tie-breaking variable to `0` yields the strict upper-tail orbit fraction. -/
@[simp, grind =] theorem randomizedPValue_zero (T : 𝒳 → ℝ) (x : 𝒳) :
    randomizedPValue G T x 0 = (orbitGtCount G T x : ℝ) / (Fintype.card G : ℝ) := by
  rw [randomizedPValue_def, zero_mul, add_zero]

end OrbitDefs

section GroupOrbitAPI

variable (G : Type*) [Group G] [Fintype G] {𝒳 : Type*} [MulAction G 𝒳]

/-- Because $1_G \cdot x = x$, the tie count $M_{=}(T; x)$ is always at least $1$. -/
theorem one_le_orbitEqCount (T : 𝒳 → ℝ) (x : 𝒳) : 1 ≤ orbitEqCount G T x := by
  classical rw [orbitEqCount_def]; exact Finset.one_le_card.2 ⟨(1 : G), by simp⟩

/-- Because $1_G \cdot x = x$, the upper-tail orbit count $M_{\ge}(T; x)$ is always at least $1$. -/
theorem one_le_orbitGeCount (T : 𝒳 → ℝ) (x : 𝒳) : 1 ≤ orbitGeCount G T x :=
  (one_le_orbitEqCount G T x).trans (orbitEqCount_le_orbitGeCount G T x)

/-- The discrete randomization $p$-value satisfies $|G|^{-1} \le p_G(T; x)$. -/
theorem inv_card_le_randomizationPValue (T : 𝒳 → ℝ) (x : 𝒳) :
    (Fintype.card G : ℝ)⁻¹ ≤ randomizationPValue G T x := by
  rw [randomizationPValue_def, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast one_le_orbitGeCount G T x) (Nat.cast_nonneg _)

/-- The discrete randomization $p$-value satisfies $p_G(T; x) \le 1$. -/
theorem randomizationPValue_le_one (T : 𝒳 → ℝ) (x : 𝒳) : randomizationPValue G T x ≤ 1 := by
  rw [randomizationPValue_def, div_le_one (Nat.cast_pos.2 Fintype.card_pos)]
  exact_mod_cast orbitGeCount_le_card G T x

/-- The discrete randomization $p$-value is always nonnegative. -/
theorem randomizationPValue_nonneg (T : 𝒳 → ℝ) (x : 𝒳) : 0 ≤ randomizationPValue G T x :=
  (inv_nonneg.2 (Nat.cast_nonneg _)).trans (inv_card_le_randomizationPValue G T x)

private lemma card_filter_smul_right (P : 𝒳 → Prop) (x : 𝒳) (h : G) :
    (by classical exact (Finset.univ.filter fun g : G ↦ P (g • (h • x))).card) =
      (by classical exact (Finset.univ.filter fun k : G ↦ P (k • x)).card) := by
  classical
  refine Finset.card_bij (fun g _ ↦ g * h)
    (fun g hg ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢; rwa [mul_smul])
    (fun _ _ _ _ heq ↦ mul_right_cancel heq) (fun k hk ↦ ⟨k * h⁻¹, ?_, inv_mul_cancel_right k h⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rwa [← mul_smul, inv_mul_cancel_right]

/-- Right-multiplication invariance for $M_{\ge}(T; h \cdot x)$. -/
theorem orbitGeCount_smul (T : 𝒳 → ℝ) (x : 𝒳) (h : G) : orbitGeCount G T (h • x) =
    (by classical exact (Finset.univ.filter fun k : G ↦ T (h • x) ≤ T (k • x)).card) := by
  rw [orbitGeCount_def]; exact card_filter_smul_right G (fun y ↦ T (h • x) ≤ T y) x h

/-- Right-multiplication invariance for $M_{>}(T; h \cdot x)$. -/
theorem orbitGtCount_smul (T : 𝒳 → ℝ) (x : 𝒳) (h : G) : orbitGtCount G T (h • x) =
    (by classical exact (Finset.univ.filter fun k : G ↦ T (h • x) < T (k • x)).card) := by
  rw [orbitGtCount_def]; exact card_filter_smul_right G (fun y ↦ T (h • x) < T y) x h

/-- Right-multiplication invariance for $M_{=}(T; h \cdot x)$. -/
theorem orbitEqCount_smul (T : 𝒳 → ℝ) (x : 𝒳) (h : G) : orbitEqCount G T (h • x) =
    (by classical exact (Finset.univ.filter fun k : G ↦ T (k • x) = T (h • x)).card) := by
  rw [orbitEqCount_def]; exact card_filter_smul_right G (fun y ↦ T y = T (h • x)) x h

end GroupOrbitAPI

section OrbitMeasurability

private lemma measurable_card_filter_univ {α : Type*} [MeasurableSpace α] {ι : Type*} [Fintype ι]
    {P : α → ι → Prop} (hP : ∀ i, MeasurableSet {a : α | P a i}) :
    Measurable fun a : α ↦ (by classical exact (Finset.univ.filter fun i : ι ↦ P a i).card) := by
  classical
  rw [show (fun a : α ↦ (Finset.univ.filter fun i : ι ↦ P a i).card) =
      fun a ↦ ∑ i : ι, if P a i then 1 else 0 by ext a; simp [Finset.sum_boole]]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (hP i) measurable_const measurable_const

variable (G : Type*) [Fintype G] {𝒳 : Type*} [MeasurableSpace 𝒳] [SMul G 𝒳]
  [MeasurableConstSMul G 𝒳]

/-- Measurability of `orbitGeCount G T` for a measurable test statistic `T`. -/
theorem measurable_orbitGeCount {T : 𝒳 → ℝ} (hT : Measurable T) : Measurable (orbitGeCount G T) :=
  measurable_card_filter_univ fun g ↦ measurableSet_le hT (hT.comp (measurable_const_smul g))

/-- Measurability of `orbitGtCount G T` for a measurable test statistic `T`. -/
theorem measurable_orbitGtCount {T : 𝒳 → ℝ} (hT : Measurable T) : Measurable (orbitGtCount G T) :=
  measurable_card_filter_univ fun g ↦ measurableSet_lt hT (hT.comp (measurable_const_smul g))

/-- Measurability of `orbitEqCount G T` for a measurable test statistic `T`. -/
theorem measurable_orbitEqCount {T : 𝒳 → ℝ} (hT : Measurable T) : Measurable (orbitEqCount G T) :=
  measurable_card_filter_univ fun g ↦ measurableSet_eq_fun (hT.comp (measurable_const_smul g)) hT

/-- Measurability of `randomizationPValue G T` for a measurable test statistic `T`. -/
theorem measurable_randomizationPValue {T : 𝒳 → ℝ} (hT : Measurable T) :
    Measurable (randomizationPValue G T) :=
  ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (measurable_orbitGeCount G hT)).div_const _

/-- Joint measurability of `(x, u) ↦ randomizedPValue G T x u` for measurable `T`. -/
theorem measurable_randomizedPValue_uncurry {T : 𝒳 → ℝ} (hT : Measurable T) :
    Measurable fun p : 𝒳 × ℝ ↦ randomizedPValue G T p.1 p.2 :=
  (((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      ((measurable_orbitGtCount G hT).comp measurable_fst)).add
    (measurable_snd.mul ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      ((measurable_orbitEqCount G hT).comp measurable_fst)))).div_const _

end OrbitMeasurability

/-! ### Finite-sample super-uniformity of discrete randomization $p$-values -/

section SuperUniformity

private lemma card_self_rank_le {ι : Type*} [Fintype ι] (f : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ((by classical exact (Finset.univ.filter fun i : ι ↦
        ((Finset.univ.filter fun j : ι ↦ f i ≤ f j).card : ℝ) ≤ c).card : ℕ) : ℝ) ≤ c := by
  classical
  let S := Finset.univ.filter fun i : ι ↦ ((Finset.univ.filter fun j : ι ↦ f i ≤ f j).card : ℝ) ≤ c
  change (S.card : ℝ) ≤ c
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hc
  · obtain ⟨i₀, hi₀S, hi₀_min⟩ := S.exists_min_image f hS
    have hsub : S ⊆ Finset.univ.filter fun j : ι ↦ f i₀ ≤ f j := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi₀_min j hj
    exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (Finset.mem_filter.1 hi₀S).2

private lemma measureReal_le_of_orbit_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {Φ : ι → Ω → Ω}
    (hΦ_meas : ∀ i, Measurable (Φ i)) (hΦ_map : ∀ i, μ.map (Φ i) = μ) {E : Set Ω}
    (hE : MeasurableSet E) {K : ℝ} (hpt : ∀ ω : Ω,
      ((by classical exact (Finset.univ.filter fun i : ι ↦ Φ i ω ∈ E).card : ℕ) : ℝ) ≤ K) :
    μ.real E ≤ K / (Fintype.card ι : ℝ) := by
  classical
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hΦ_real : ∀ i, μ.real (Φ i ⁻¹' E) = μ.real E := fun i ↦ by
    rw [Measure.real, ← Measure.map_apply (hΦ_meas i) hE, hΦ_map i, ← Measure.real]
  have hint : ∀ i : ι, Integrable ((Φ i ⁻¹' E).indicator (1 : Ω → ℝ)) μ :=
    fun i ↦ (integrable_const (1 : ℝ)).indicator (hE.preimage (hΦ_meas i))
  have hsum : (Fintype.card ι : ℝ) * μ.real E =
      ∫ ω, (∑ i : ι, (Φ i ⁻¹' E).indicator (1 : Ω → ℝ) ω) ∂μ := by
    rw [show (Fintype.card ι : ℝ) * μ.real E = ∑ i : ι, μ.real (Φ i ⁻¹' E) by simp [hΦ_real],
      Finset.sum_congr rfl fun i _ ↦ (integral_indicator_one (hE.preimage (hΦ_meas i))).symm,
      ← integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hle : ∫ ω, (∑ i : ι, (Φ i ⁻¹' E).indicator (1 : Ω → ℝ) ω) ∂μ ≤ K := by
    simpa using integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hint i)
      (integrable_const K) fun ω ↦ by simpa [Set.indicator_apply, Finset.sum_boole] using hpt ω
  rw [le_div_iff₀ hpos, mul_comm]; linarith

variable (G : Type*) [Group G] [Fintype G] {𝒳 : Type*} [MulAction G 𝒳]

/-- Deterministic orbit bound $|\{h \in G : p_G(T; h \cdot x) \le \alpha\}| \le \alpha |G|$. -/
theorem card_randomizationPValue_smul_le (T : 𝒳 → ℝ) (x : 𝒳) {α : ℝ} (hα : 0 ≤ α) :
    ((by classical exact (Finset.univ.filter fun h : G ↦
        randomizationPValue G T (h • x) ≤ α).card : ℕ) : ℝ) ≤ α * (Fintype.card G : ℝ) := by
  classical
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hiff : ∀ h : G, randomizationPValue G T (h • x) ≤ α ↔
      ((Finset.univ.filter fun k : G ↦ T (h • x) ≤ T (k • x)).card : ℝ) ≤
        α * (Fintype.card G : ℝ) := fun h ↦ by
    rw [randomizationPValue_def, div_le_iff₀ hGpos, orbitGeCount_smul]
  simp_rw [hiff]; exact card_self_rank_le (fun h : G ↦ T (h • x)) (mul_nonneg hα hGpos.le)

/-- Orbit bound $|\{h : p_G(T; h \cdot x) \le \alpha\}| \le \lfloor \alpha |G| \rfloor$. -/
theorem card_randomizationPValue_smul_le_natFloor (T : 𝒳 → ℝ) (x : 𝒳) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact (Finset.univ.filter fun h : G ↦
        randomizationPValue G T (h • x) ≤ α).card) ≤ ⌊α * (Fintype.card G : ℝ)⌋₊ :=
  Nat.le_floor (card_randomizationPValue_smul_le G T x hα)

variable [MeasurableSpace 𝒳] [MeasurableConstSMul G 𝒳]

/-- Grid super-uniformity $P(p_G(T; X) \le \alpha) \le \lfloor \alpha |G| \rfloor / |G|$
under any $G$-invariant probability measure $P$ ($\alpha \ge 0$). -/
theorem measureReal_randomizationPValue_le_div_natFloor {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    P.real {x : 𝒳 | randomizationPValue G T x ≤ α} ≤
      (⌊α * (Fintype.card G : ℝ)⌋₊ : ℝ) / (Fintype.card G : ℝ) := by
  have : Nonempty G := ⟨1⟩
  refine measureReal_le_of_orbit_bound (fun h : G ↦ measurable_const_smul h) hP
    (measurableSet_le (measurable_randomizationPValue G hT) measurable_const) fun x ↦ ?_
  exact_mod_cast card_randomizationPValue_smul_le_natFloor G T x hα

/-- Type-I error bound $P(p_G(T; X) \le \alpha) \le \alpha$ under $G$-invariant $P$. -/
theorem measureReal_randomizationPValue_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    P.real {x : 𝒳 | randomizationPValue G T x ≤ α} ≤ α := by
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  exact (measureReal_randomizationPValue_le_div_natFloor G hP hT hα).trans
    ((div_le_iff₀ hGpos).2 (Nat.floor_le (mul_nonneg hα hGpos.le)))

end SuperUniformity

/-! ### Exact finite-sample uniformity of randomized randomization $p$-values -/

section ExactUniformity

private lemma cdf_uniformMeasure_zero_one_eq (t : ℝ) :
    (TauCeti.Probability.uniformMeasure 0 1).real {u : ℝ | u ≤ t} = min 1 (max 0 t) := by
  have h := TauCeti.Probability.cdf_uniformMeasure zero_lt_one t
  rw [cdf_eq_real] at h; change (TauCeti.Probability.uniformMeasure 0 1).real (Set.Iic t) = _
  rw [h]; split_ifs with h1 h2
  · rw [max_eq_left h1, min_eq_right zero_le_one]
  · rw [max_eq_right (zero_le_one.trans h2), min_eq_left h2]
  · push Not at h1 h2; rw [max_eq_right h1.le, min_eq_right h2.le]; ring

private lemma mul_min_max_div_eq {a b c : ℝ} (hb : 0 < b) :
    b * min 1 (max 0 ((c - a) / b)) = min c (a + b) - min c a := by
  rcases le_or_gt c a with hca | hac
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hca) hb.le),
      min_eq_right zero_le_one, mul_zero,
      min_eq_left (hca.trans (le_add_of_nonneg_right hb.le)), min_eq_left hca, sub_self]
  · rcases le_or_gt (a + b) c with habc | hcab
    · have hdiv : 1 ≤ (c - a) / b := (le_div_iff₀ hb).2 (by linarith)
      rw [max_eq_right (zero_le_one.trans hdiv), min_eq_left hdiv, mul_one,
        min_eq_right habc, min_eq_right hac.le]; ring
    · rw [max_eq_right (div_nonneg (sub_nonneg.2 hac.le) hb.le),
        min_eq_right ((div_le_iff₀ hb).2 (by linarith)), mul_div_cancel₀ _ hb.ne',
        min_eq_left hcab.le, min_eq_right hac.le]

private lemma sum_level_set_diff_aux {ι : Type*} (f : ι → ℝ) (c : ℝ) :
    ∀ (n : ℕ) (U : Finset ι), U.card = n →
      (by classical exact ∑ v ∈ U.image f,
          (min c ((U.filter fun k ↦ v ≤ f k).card : ℝ) -
            min c ((U.filter fun k ↦ v < f k).card : ℝ))) = min c (U.card : ℝ) - min c 0 := by
  classical
  intro n; induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro U hU; rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  · let m := (U.image f).min' (hne.image f)
    have hm_mem : m ∈ U.image f := Finset.min'_mem _ (hne.image f)
    have hm_le : ∀ k ∈ U, m ≤ f k := fun k hk ↦
      Finset.min'_le _ (f k) (Finset.mem_image_of_mem f hk)
    let U' := U.filter fun k ↦ m < f k
    have hU'_lt : U'.card < n := by
      rcases Finset.mem_image.1 hm_mem with ⟨k₀, hk₀, hfk₀⟩
      refine hU ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨U.filter_subset _, ?_⟩)
      exact fun heq ↦ by have hk₀' : k₀ ∈ U' := heq ▸ hk₀; simp [U', hfk₀] at hk₀'
    have himg : U.image f = insert m (U'.image f) := by
      ext v; simp only [Finset.mem_image, Finset.mem_insert, U', Finset.mem_filter]
      exact ⟨fun ⟨k, hk, hfk⟩ ↦ hfk ▸ (hm_le k hk).eq_or_lt.imp Eq.symm fun h ↦ ⟨k, ⟨hk, h⟩, rfl⟩,
        by rintro (rfl | ⟨k, ⟨hk, _⟩, rfl⟩); exacts [Finset.mem_image.1 hm_mem, ⟨k, hk, rfl⟩]⟩
    have hm_not : m ∉ U'.image f := by
      simp only [Finset.mem_image, U', Finset.mem_filter, not_exists, not_and]
      exact fun _ hk heq ↦ hk.2.ne heq.symm
    rw [himg, Finset.sum_insert hm_not, Finset.filter_true_of_mem hm_le]
    have hcongr : ∀ v ∈ U'.image f,
        min c ((U.filter fun k ↦ v ≤ f k).card : ℝ) - min c ((U.filter fun k ↦ v < f k).card : ℝ) =
        min c ((U'.filter fun k ↦ v ≤ f k).card : ℝ) -
          min c ((U'.filter fun k ↦ v < f k).card : ℝ) := by
      intro v hv; rcases Finset.mem_image.1 hv with ⟨k₁, hk₁, rfl⟩
      have hmv : m < f k₁ := (Finset.mem_filter.1 hk₁).2
      rw [show U.filter (fun k ↦ f k₁ ≤ f k) = U'.filter (fun k ↦ f k₁ ≤ f k) by
            ext k; simp only [U', Finset.mem_filter]
            exact ⟨fun h ↦ ⟨⟨h.1, hmv.trans_le h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩,
          show U.filter (fun k ↦ f k₁ < f k) = U'.filter (fun k ↦ f k₁ < f k) by
            ext k; simp only [U', Finset.mem_filter]
            exact ⟨fun h ↦ ⟨⟨h.1, hmv.trans h.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩]
    rw [Finset.sum_congr rfl hcongr, ih U'.card hU'_lt U' rfl]; dsimp only [U']; ring

variable (G : Type*) [Group G] [Fintype G] {𝒳 : Type*} [MulAction G 𝒳]

/-- Orbit telescoping: averaging $\lambda_{(0, 1]}(p_{G, \mathrm{rand}} \le \alpha)$ along an orbit
over $h \in G$ equals $\alpha \in [0, 1]$. -/
theorem sum_uniformMeasure_randomizedPValue_smul_le (T : 𝒳 → ℝ) (x : 𝒳) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (Fintype.card G : ℝ)⁻¹ * ∑ h : G, (TauCeti.Probability.uniformMeasure 0 1).real
      {u : ℝ | randomizedPValue G T (h • x) u ≤ α} = α := by
  classical
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  set c : ℝ := α * (Fintype.card G : ℝ)
  have hc0 : 0 ≤ c := mul_nonneg hα0 hGpos.le
  have hcG : c ≤ (Fintype.card G : ℝ) := by simpa [c] using mul_le_mul_of_nonneg_right hα1 hGpos.le
  let f : G → ℝ := fun k ↦ T (k • x)
  have hgt_card : ∀ h, orbitGtCount G T (h • x) = (Finset.univ.filter fun k ↦ f h < f k).card :=
    orbitGtCount_smul G T x
  have heq_card : ∀ h, orbitEqCount G T (h • x) = (Finset.univ.filter fun k ↦ f k = f h).card :=
    orbitEqCount_smul G T x
  have hge_card : ∀ h, orbitGeCount G T (h • x) = (Finset.univ.filter fun k ↦ f h ≤ f k).card :=
    orbitGeCount_smul G T x
  have hterm : ∀ h : G,
      (TauCeti.Probability.uniformMeasure 0 1).real {u : ℝ | randomizedPValue G T (h • x) u ≤ α} =
      min 1 (max 0 ((c - ((Finset.univ.filter fun k : G ↦ f h < f k).card : ℝ)) /
        ((Finset.univ.filter fun k : G ↦ f k = f h).card : ℝ))) := fun h ↦ by
    have hb : (0 : ℝ) < (orbitEqCount G T (h • x) : ℝ) :=
      Nat.cast_pos.2 (one_le_orbitEqCount G T (h • x))
    have hset : {u : ℝ | randomizedPValue G T (h • x) u ≤ α} =
        {u : ℝ | u ≤ (c - (orbitGtCount G T (h • x) : ℝ)) / (orbitEqCount G T (h • x) : ℝ)} := by
      ext u; simp only [Set.mem_ofPred_eq, randomizedPValue_def]
      rw [div_le_iff₀ hGpos, le_div_iff₀ hb]; exact ⟨fun hu ↦ by linarith, fun hu ↦ by linarith⟩
    rw [hset, cdf_uniformMeasure_zero_one_eq, hgt_card, heq_card]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ.image f)
    (fun h _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ h))]
  have hfiber : ∀ v ∈ Finset.univ.image f,
      ∑ h ∈ Finset.univ.filter (fun h : G ↦ f h = v),
        min 1 (max 0 ((c - ((Finset.univ.filter fun k : G ↦ f h < f k).card : ℝ)) /
          ((Finset.univ.filter fun k : G ↦ f k = f h).card : ℝ))) =
      min c ((Finset.univ.filter fun k : G ↦ v ≤ f k).card : ℝ) -
        min c ((Finset.univ.filter fun k : G ↦ v < f k).card : ℝ) := by
    intro v hv; rcases Finset.mem_image.1 hv with ⟨h₀, _, rfl⟩
    have hLpos : (0 : ℝ) < (orbitEqCount G T (h₀ • x) : ℝ) :=
      Nat.cast_pos.2 (one_le_orbitEqCount G T (h₀ • x))
    have hconst : ∑ h ∈ Finset.univ.filter (fun k : G ↦ f k = f h₀),
        min 1 (max 0 ((c - ((Finset.univ.filter fun k : G ↦ f h < f k).card : ℝ)) /
          ((Finset.univ.filter fun k : G ↦ f k = f h).card : ℝ))) =
        (orbitEqCount G T (h₀ • x) : ℝ) * min 1 (max 0
          ((c - (orbitGtCount G T (h₀ • x) : ℝ)) / (orbitEqCount G T (h₀ • x) : ℝ))) := by
      rw [hgt_card, heq_card, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hfh : f h = f h₀ := (Finset.mem_filter.1 hh).2
      rw [show Finset.univ.filter (fun k : G ↦ f h < f k) =
            Finset.univ.filter (fun k : G ↦ f h₀ < f k) by ext k; simp [hfh],
          show Finset.univ.filter (fun k : G ↦ f k = f h) =
            Finset.univ.filter (fun k : G ↦ f k = f h₀) by ext k; simp [hfh]]
    rw [hconst, mul_min_max_div_eq hLpos, ← Nat.cast_add, ← orbitGeCount_eq_add, hge_card, hgt_card]
  rw [Finset.sum_congr rfl hfiber, sum_level_set_diff_aux f c (Fintype.card G) Finset.univ
    Finset.card_univ, Finset.card_univ, min_eq_left hcG, min_eq_right hc0, sub_zero]
  dsimp [c]; field_simp [hGpos.ne']

variable [MeasurableSpace 𝒳] [MeasurableConstSMul G 𝒳]

/-- Exact calibration $(P \otimes \lambda_{(0, 1]})(p_{G, \mathrm{rand}} \le \alpha) = \alpha$
for $\alpha \in [0, 1]$ under any $G$-invariant probability measure $P$. -/
theorem measureReal_prod_randomizedPValue_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (P.prod (TauCeti.Probability.uniformMeasure 0 1)).real
      {p : 𝒳 × ℝ | randomizedPValue G T p.1 p.2 ≤ α} = α := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  let R : Set (𝒳 × ℝ) := {p : 𝒳 × ℝ | randomizedPValue G T p.1 p.2 ≤ α}
  have hR : MeasurableSet R :=
    measurableSet_le (measurable_randomizedPValue_uncurry G hT) measurable_const
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hterm : ∀ h : G, (P.prod U).real R =
      ∫ x, U.real {u : ℝ | randomizedPValue G T (h • x) u ≤ α} ∂P := fun h ↦ by
    have hm : Measurable (Prod.map (fun x : 𝒳 ↦ h • x) (id : ℝ → ℝ)) :=
      (measurable_const_smul h).prodMap measurable_id
    have hswap : (P.prod U).map (Prod.map (fun x ↦ h • x) id) = P.prod U := by
      rw [← Measure.map_prod_map P U (measurable_const_smul h) measurable_id, hP h, Measure.map_id]
    rw [Measure.real, ← hswap, Measure.map_apply hm hR, Measure.prod_apply (hR.preimage hm),
      ← integral_toReal (measurable_measure_prodMk_left (hR.preimage hm)).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top U _)]
    rfl
  have hint : ∀ h : G, Integrable (fun x ↦ U.real {u : ℝ | randomizedPValue G T (h • x) u ≤ α}) P :=
    fun h ↦ by
      have hm : Measurable fun x ↦ U.real {u : ℝ | randomizedPValue G T (h • x) u ≤ α} :=
        (measurable_measure_prodMk_left
          (hR.preimage ((measurable_const_smul h).prodMap measurable_id))).ennreal_toReal
      refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hsum_lhs : (Fintype.card G : ℝ) * (P.prod U).real R =
      ∫ x, (∑ h : G, U.real {u : ℝ | randomizedPValue G T (h • x) u ≤ α}) ∂P := by
    rw [show (Fintype.card G : ℝ) * (P.prod U).real R =
          ∑ h : G, ∫ x, U.real {u : ℝ | randomizedPValue G T (h • x) u ≤ α} ∂P by simp [← hterm],
      ← integral_finsetSum Finset.univ fun h _ ↦ hint h]
  have hpt : ∀ x : 𝒳,
      ∑ h : G, U.real {u : ℝ | randomizedPValue G T (h • x) u ≤ α} = (Fintype.card G : ℝ) * α :=
    fun x ↦ by
      rw [← mul_inv_cancel_left₀ hGpos.ne' (∑ h : G, _),
        sum_uniformMeasure_randomizedPValue_smul_le G T x hα0 hα1]
  simp_rw [hpt, integral_const, probReal_univ, one_smul] at hsum_lhs
  exact mul_left_cancel₀ hGpos.ne' hsum_lhs

end ExactUniformity

/-! ### Exchangeable permutation tests, sign-flip symmetrization, and Monte Carlo $+1$ validity -/

section PermutationTests

/-- Finite typeclass transport onto `Mᵈᵐᵃ` along `DomMulAct.mk`. -/
scoped instance instFintypeDomMulAct {M : Type*} [Fintype M] : Fintype Mᵈᵐᵃ :=
  Fintype.ofEquiv M DomMulAct.mk

variable {n : ℕ} {α : Type*} [MeasurableSpace α]

private lemma isProbabilityMeasure_prefixLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → α} (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) :
    IsProbabilityMeasure (TauCeti.Probability.prefixLaw μ X n) := by
  rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def]
  exact ⟨by rw [Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hX) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Product law $\mu^{\otimes n}$ is invariant under `DomMulAct (Equiv.Perm (Fin n))`. -/
theorem isGroupInvariantLaw_domMulAct_pi (μ : Measure α) [SigmaFinite μ] :
    IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n)))
      (Measure.pi fun _ : Fin n ↦ μ) := fun g ↦ by
  let σ := DomMulAct.mk.symm g
  have hfg : (fun x : Fin n → α ↦ g • x) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) σ.symm) := by
    ext x i; change x (σ i) = MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ α) σ.symm x i
    rw [← σ.symm_apply_apply i]; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hfg]; exact (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ.symm).map_eq

/-- Under `TauCeti.Probability.ExchangeableAt μ X n` with a.e.-measurable coordinates,
`TauCeti.Probability.prefixLaw μ X n` is invariant under `DomMulAct (Equiv.Perm (Fin n))`. -/
theorem isGroupInvariantLaw_domMulAct_prefixLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → α} (hexch : TauCeti.Probability.ExchangeableAt μ X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) :
    IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n)))
      (TauCeti.Probability.prefixLaw μ X n) := fun g ↦ by
  let σ := DomMulAct.mk.symm g
  change (TauCeti.Probability.blockLaw μ X (fun i : Fin n ↦ i.val)).map
    (fun x : Fin n → α ↦ fun i ↦ x (σ i)) = TauCeti.Probability.prefixLaw μ X n
  rw [TauCeti.Probability.map_blockLaw_reindex μ (fun i : Fin n ↦ i.val) (fun i ↦ σ i) hX]
  exact hexch σ

/-- Super-uniformity of the Fisher--Pitman permutation $p$-value under $\mu^{\otimes n}$. -/
theorem measureReal_permutation_pi_le (μ : Measure α) [IsProbabilityMeasure μ]
    {T : (Fin n → α) → ℝ} (hT : Measurable T) {level : ℝ} (hlevel : 0 ≤ level) :
    (Measure.pi fun _ : Fin n ↦ μ).real
      {x | randomizationPValue (DomMulAct (Equiv.Perm (Fin n))) T x ≤ level} ≤ level :=
  measureReal_randomizationPValue_le _ (isGroupInvariantLaw_domMulAct_pi μ) hT hlevel

/-- Exact Type-I error of the randomized permutation $p$-value under $\mu^{\otimes n}$. -/
theorem measureReal_prod_randomized_permutation_pi_le (μ : Measure α) [IsProbabilityMeasure μ]
    {T : (Fin n → α) → ℝ} (hT : Measurable T) {level : ℝ}
    (hlevel0 : 0 ≤ level) (hlevel1 : level ≤ 1) :
    ((Measure.pi fun _ : Fin n ↦ μ).prod (TauCeti.Probability.uniformMeasure 0 1)).real
      {p | randomizedPValue (DomMulAct (Equiv.Perm (Fin n))) T p.1 p.2 ≤ level} = level :=
  measureReal_prod_randomizedPValue_le _ (isGroupInvariantLaw_domMulAct_pi μ) hT hlevel0 hlevel1

/-- Super-uniformity of the permutation $p$-value under an $n$-exchangeable prefix law. -/
theorem measureReal_permutation_prefixLaw_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → α} (hexch : TauCeti.Probability.ExchangeableAt μ X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) {T : (Fin n → α) → ℝ} (hT : Measurable T)
    {level : ℝ} (hlevel : 0 ≤ level) :
    (TauCeti.Probability.prefixLaw μ X n).real
      {x | randomizationPValue (DomMulAct (Equiv.Perm (Fin n))) T x ≤ level} ≤ level :=
  have := isProbabilityMeasure_prefixLaw μ hX
  measureReal_randomizationPValue_le _ (isGroupInvariantLaw_domMulAct_prefixLaw hexch hX) hT hlevel

/-- Exact Type-I error of the randomized permutation $p$-value under an $n$-exchangeable law. -/
theorem measureReal_prod_randomized_permutation_prefixLaw_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → α}
    (hexch : TauCeti.Probability.ExchangeableAt μ X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) μ) {T : (Fin n → α) → ℝ} (hT : Measurable T)
    {level : ℝ} (hlevel0 : 0 ≤ level) (hlevel1 : level ≤ 1) :
    ((TauCeti.Probability.prefixLaw μ X n).prod (TauCeti.Probability.uniformMeasure 0 1)).real
      {p | randomizedPValue (DomMulAct (Equiv.Perm (Fin n))) T p.1 p.2 ≤ level} = level :=
  have := isProbabilityMeasure_prefixLaw μ hX
  measureReal_prod_randomizedPValue_le _ (isGroupInvariantLaw_domMulAct_prefixLaw hexch hX) hT
    hlevel0 hlevel1

end PermutationTests

section SignFlipTests

variable {n : ℕ} {E : Fin n → Type*} [∀ i, AddGroup (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, MeasurableNeg (E i)]

/-- Coordinatewise sign-flip invariance of $\bigotimes_{i=0}^{n-1} P_i$ under `Fin n → ℤˣ` for
$\sigma$-finite negation-invariant factor measures $P_i$. -/
theorem isGroupInvariantLaw_signFlip_pi (P : ∀ i, Measure (E i)) [∀ i, SigmaFinite (P i)]
    [∀ i, (P i).IsNegInvariant] : IsGroupInvariantLaw (Fin n → ℤˣ) (Measure.pi P) := fun ε ↦ by
  have hmap : ∀ i, (P i).map (fun y : E i ↦ ε i • y) = P i :=
    fun i ↦ isGroupInvariantLaw_intUnits (P i) (ε i)
  have : ∀ i, SigmaFinite ((P i).map (fun y : E i ↦ ε i • y)) := fun i ↦ by
    rw [hmap i]; infer_instance
  change (Measure.pi P).map (fun x i ↦ ε i • x i) = Measure.pi P
  rw [Measure.pi_map_pi fun i ↦ (measurable_const_smul (ε i)).aemeasurable]; simp_rw [hmap]

/-- Super-uniformity of the coordinatewise sign-flip $p$-value under negation-invariant factors. -/
theorem measureReal_signFlip_pi_le (P : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, (P i).IsNegInvariant] {T : (∀ i, E i) → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi P).real {x | randomizationPValue (Fin n → ℤˣ) T x ≤ α} ≤ α :=
  measureReal_randomizationPValue_le _ (isGroupInvariantLaw_signFlip_pi P) hT hα

/-- Exact Type-I error of the randomized sign-flip $p$-value under negation-invariant factors. -/
theorem measureReal_prod_randomized_signFlip_pi_le (P : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, (P i).IsNegInvariant]
    {T : (∀ i, E i) → ℝ} (hT : Measurable T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((Measure.pi P).prod (TauCeti.Probability.uniformMeasure 0 1)).real
      {p | randomizedPValue (Fin n → ℤˣ) T p.1 p.2 ≤ α} = α :=
  measureReal_prod_randomizedPValue_le _ (isGroupInvariantLaw_signFlip_pi P) hT hα0 hα1

end SignFlipTests

/-- The $+1$-adjusted Monte Carlo randomization $p$-value
$\widehat{p}_{G, B}(T; x, g) = (1 + |\{b : T(x) \le T(g_b \cdot x)\}|) / (B + 1)$. -/
noncomputable def monteCarloPValue {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (g : Fin B → G) : ℝ := by
  classical exact ((1 + (Finset.univ.filter fun b : Fin B ↦ T x ≤ T (g b • x)).card : ℕ) : ℝ) /
    ((B + 1 : ℕ) : ℝ)

/-- Definitional equation for `monteCarloPValue`. -/
theorem monteCarloPValue_def {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (g : Fin B → G) : monteCarloPValue T x g =
    (by classical
        exact ((1 + (Finset.univ.filter fun b : Fin B ↦ T x ≤ T (g b • x)).card : ℕ) : ℝ) /
          ((B + 1 : ℕ) : ℝ)) := rfl

/-- The $+1$-adjusted Monte Carlo $p$-value is always at least $(B + 1)^{-1}$. -/
theorem inv_succ_le_monteCarloPValue {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (g : Fin B → G) : (((B + 1 : ℕ) : ℝ))⁻¹ ≤ monteCarloPValue T x g := by
  classical rw [monteCarloPValue_def, ← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right 1 _) (by positivity)

/-- The $+1$-adjusted Monte Carlo $p$-value is always at most $1$. -/
theorem monteCarloPValue_le_one {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (g : Fin B → G) : monteCarloPValue T x g ≤ 1 := by
  classical rw [monteCarloPValue_def, div_le_one (by positivity)]
  have hcard : (Finset.univ.filter fun b : Fin B ↦ T x ≤ T (g b • x)).card ≤ B := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin B)) _
  exact_mod_cast
    (by omega : 1 + (Finset.univ.filter fun b : Fin B ↦ T x ≤ T (g b • x)).card ≤ B + 1)

/-- With zero Monte Carlo draws (`B = 0`), the $+1$-adjusted Monte Carlo $p$-value equals `1`. -/
@[simp, grind =] theorem monteCarloPValue_zero_draws {G 𝒳 : Type*} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (g : Fin 0 → G) : monteCarloPValue T x g = 1 := by
  classical simp [monteCarloPValue_def]

/-- For a constant test statistic, the $+1$-adjusted Monte Carlo $p$-value equals `1`. -/
@[simp] theorem monteCarloPValue_const {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (c : ℝ) (x : 𝒳) (g : Fin B → G) : monteCarloPValue (fun _ ↦ c) x g = 1 := by
  classical rw [monteCarloPValue_def]; simp; field_simp; ring

private def mcTuple {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳] (x : 𝒳) (g : Fin B → G) : Fin (B + 1) → 𝒳 :=
  Fin.cons x (fun b ↦ g b • x)

private def mcSwapEquiv {G : Type*} [Group G] {B : ℕ} (b₀ : Fin B) : (Fin B → G) ≃ (Fin B → G) where
  toFun g b := if b = b₀ then (g b₀)⁻¹ else g b * (g b₀)⁻¹
  invFun g b := if b = b₀ then (g b₀)⁻¹ else g b * (g b₀)⁻¹
  left_inv g := by ext b; by_cases hb : b = b₀ <;> simp [hb, mul_assoc]
  right_inv g := by ext b; by_cases hb : b = b₀ <;> simp [hb, mul_assoc]

private lemma card_tuple_rank_le_natFloor {𝒳 : Type*} {B : ℕ} (T : 𝒳 → ℝ)
    (z : Fin (B + 1) → 𝒳) {α : ℝ} (hα : 0 ≤ α) :
    (by classical exact (Finset.univ.filter fun i : Fin (B + 1) ↦
        ((Finset.univ.filter fun j : Fin (B + 1) ↦ T (z i) ≤ T (z j)).card : ℝ) /
          ((B + 1 : ℕ) : ℝ) ≤ α).card) ≤ ⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ := by
  classical
  have hpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  simp_rw [div_le_iff₀ hpos]
  exact Nat.le_floor (card_self_rank_le (fun i : Fin (B + 1) ↦ T (z i)) (mul_nonneg hα hpos.le))

private lemma monteCarloPValue_zero_eq {G 𝒳 : Type*} {B : ℕ} [SMul G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (g : Fin B → G) : monteCarloPValue T x g =
      (by classical exact ((Finset.univ.filter fun j : Fin (B + 1) ↦
          T (mcTuple x g 0) ≤ T (mcTuple x g j)).card : ℝ) / ((B + 1 : ℕ) : ℝ)) := by
  classical rw [monteCarloPValue_def]; congr 2; symm
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; simp [mcTuple]

private lemma monteCarloPValue_swap_eq {G 𝒳 : Type*} {B : ℕ} [Group G] [MulAction G 𝒳]
    (T : 𝒳 → ℝ) (x : 𝒳) (g : Fin B → G) (b₀ : Fin B) :
    monteCarloPValue T (g b₀ • x) (mcSwapEquiv b₀ g) =
      (by classical exact ((Finset.univ.filter fun j : Fin (B + 1) ↦
          T (mcTuple x g b₀.succ) ≤ T (mcTuple x g j)).card : ℝ) / ((B + 1 : ℕ) : ℝ)) := by
  classical rw [monteCarloPValue_zero_eq]; congr 2
  let σ : Equiv.Perm (Fin (B + 1)) := Equiv.swap 0 b₀.succ
  have htuple : ∀ j : Fin (B + 1), mcTuple (g b₀ • x) (mcSwapEquiv b₀ g) j = mcTuple x g (σ j) :=
    Fin.cases (by simp [mcTuple, σ]) fun b ↦ by
      by_cases hb : b = b₀
      · subst hb; simp [mcTuple, mcSwapEquiv, σ, inv_smul_smul]
      · simp [mcTuple, mcSwapEquiv, hb, σ,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b) ((Fin.succ_injective B).ne hb),
          mul_smul, inv_smul_smul]
  simp only [Finset.card_filter, show mcTuple (g b₀ • x) (mcSwapEquiv b₀ g) 0 =
    mcTuple x g b₀.succ by simpa [σ] using htuple 0, htuple]
  exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

/-- Joint measurability of `(x, g) ↦ monteCarloPValue T x g` for countable `G` and measurable `T`.
-/
theorem measurable_monteCarloPValue_uncurry {G 𝒳 : Type*} {B : ℕ} [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G] [MeasurableSpace 𝒳] [SMul G 𝒳]
    [MeasurableConstSMul G 𝒳] {T : 𝒳 → ℝ} (hT : Measurable T) :
    Measurable fun p : 𝒳 × (Fin B → G) ↦ monteCarloPValue T p.1 p.2 :=
  ((measurable_from_top (f := fun k : ℕ ↦ ((1 + k : ℕ) : ℝ))).comp
    (measurable_card_filter_univ fun b ↦ measurableSet_le (hT.comp measurable_fst)
      (measurable_from_prod_countable_left fun g : Fin B → G ↦
        hT.comp (measurable_const_smul (g b))))).div_const _

section MonteCarloProbability

variable {G 𝒳 : Type*} {B : ℕ} [Group G] [Finite G] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableSpace 𝒳] [MulAction G 𝒳] [MeasurableConstSMul G 𝒳]

private lemma pi_uniformOn_univ_eq :
    Measure.pi (fun _ : Fin B ↦ uniformOn (Set.univ : Set G)) =
      uniformOn (Set.univ : Set (Fin B → G)) := by
  cases nonempty_fintype G; have : Nonempty G := ⟨1⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine Measure.ext_of_singleton fun g ↦ ?_
  have hsing : ({g} : Set (Fin B → G)) = Set.univ.pi fun b ↦ {g b} := by ext f; simp [funext_iff]
  rw [hsing, Measure.pi_pi, ← hsing]
  simp only [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton, Finset.mem_univ,
    ↓reduceIte, Finset.card_univ, Finset.prod_const, Fintype.card_pi, Fintype.card_fin,
    Nat.cast_pow, ENNReal.inv_pow]

private lemma measurable_mcSwap (b₀ : Fin B) :
    Measurable fun p : 𝒳 × (Fin B → G) ↦ (p.2 b₀ • p.1, mcSwapEquiv b₀ p.2) :=
  Measurable.prodMk (measurable_from_prod_countable_left fun g ↦ measurable_const_smul (g b₀))
    ((Measurable.of_discrete (f := mcSwapEquiv b₀)).comp measurable_snd)

private lemma mc_swap_preserving {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) (b₀ : Fin B) :
    (P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set G))).map
      (fun p : 𝒳 × (Fin B → G) ↦ (p.2 b₀ • p.1, mcSwapEquiv b₀ p.2)) =
      P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set G)) := by
  set Q := Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set G)
  have : Nonempty G := ⟨1⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : SMulInvariantMeasure G 𝒳 P := hP.smulInvariantMeasure
  have hψ := measurable_mcSwap (G := G) (𝒳 := 𝒳) b₀
  ext s hs
  rw [Measure.map_apply hψ hs, Measure.prod_apply_symm (hψ hs), Measure.prod_apply_symm hs]
  have hmapQ : Q.map (mcSwapEquiv b₀) = Q := by
    dsimp [Q]; rw [pi_uniformOn_univ_eq, (mcSwapEquiv b₀).map_uniformOn_univ]
  conv_rhs => rw [← hmapQ]
  rw [lintegral_map (measurable_measure_prodMk_right hs) .of_discrete]
  refine lintegral_congr fun g ↦ ?_
  change P ((fun x : 𝒳 ↦ g b₀ • x) ⁻¹' ((fun x : 𝒳 ↦ (x, mcSwapEquiv b₀ g)) ⁻¹' s)) = _
  rw [measure_preimage_smul]

/-- Grid bound $(P \otimes \mathrm{Unif}(G)^{\otimes B})(\widehat{p}_{G, B}(T; X, g) \le \alpha)
\le \lfloor \alpha (B + 1) \rfloor / (B + 1)$ ($\alpha \ge 0$). -/
theorem measureReal_prod_monteCarloPValue_le_div_natFloor {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set G))).real
      {p : 𝒳 × (Fin B → G) | monteCarloPValue T p.1 p.2 ≤ α} ≤
      (⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((B + 1 : ℕ) : ℝ) := by
  classical
  have : Nonempty G := ⟨1⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let E : Set (𝒳 × (Fin B → G)) := {p | monteCarloPValue T p.1 p.2 ≤ α}
  let Φ : Fin (B + 1) → 𝒳 × (Fin B → G) → 𝒳 × (Fin B → G) :=
    Fin.cases id (fun b p ↦ (p.2 b • p.1, mcSwapEquiv b p.2))
  have hpt : ∀ p : 𝒳 × (Fin B → G),
      ((Finset.univ.filter fun i : Fin (B + 1) ↦ Φ i p ∈ E).card : ℝ) ≤
        (⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ : ℝ) := fun p ↦ by
    have hmem : ∀ i : Fin (B + 1), Φ i p ∈ E ↔
        ((Finset.univ.filter fun j : Fin (B + 1) ↦
          T (mcTuple p.1 p.2 i) ≤ T (mcTuple p.1 p.2 j)).card : ℝ) / ((B + 1 : ℕ) : ℝ) ≤ α :=
      Fin.cases (by simp [Φ, E, monteCarloPValue_zero_eq])
        (fun b ↦ by simp [Φ, E, monteCarloPValue_swap_eq])
    simp_rw [hmem]; exact_mod_cast card_tuple_rank_le_natFloor T (mcTuple p.1 p.2) hα
  simpa [Fintype.card_fin] using measureReal_le_of_orbit_bound
    (Fin.cases measurable_id measurable_mcSwap) (Fin.cases Measure.map_id (mc_swap_preserving hP))
    (measurableSet_le (measurable_monteCarloPValue_uncurry hT) measurable_const) hpt

/-- Monte Carlo Type-I error validity at level $\alpha \ge 0$ for $\widehat{p}_{G, B}$. -/
theorem measureReal_prod_monteCarloPValue_le {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} (hα : 0 ≤ α) :
    (P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set G))).real
      {p : 𝒳 × (Fin B → G) | monteCarloPValue T p.1 p.2 ≤ α} ≤ α := by
  have hpos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  exact (measureReal_prod_monteCarloPValue_le_div_natFloor hP hT hα).trans
    ((div_le_iff₀ hpos).2 (Nat.floor_le (mul_nonneg hα hpos.le)))

private lemma prob_real_pos_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : 0 < μ.real s ↔ μ s ≠ 0 := by
  rw [measureReal_def, ENNReal.toReal_pos_iff, pos_iff_ne_zero]
  exact and_iff_left (measure_lt_top μ s)

/-- Under any $G$-invariant probability measure $P$ and $1 \le B$ uniform draws from a finite
group $G$, the unadjusted Monte Carlo tail proportion rejects at $\alpha = 0$ with strictly
positive probability iff $T$ is nonconstant along $G$-orbits on a set of positive $P$-mass. -/
theorem measureReal_prod_unadjusted_monteCarlo_pos_iff {P : Measure 𝒳} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw G P) {T : 𝒳 → ℝ} (hT : Measurable T) (hB : 1 ≤ B) :
    0 < (P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set G))).real
      {p : 𝒳 × (Fin B → G) | (B : ℝ)⁻¹ * ((by classical exact
        (Finset.univ.filter fun b : Fin B ↦ T p.1 ≤ T (p.2 b • p.1)).card : ℕ) : ℝ) ≤ 0} ↔
      0 < P.real {x : 𝒳 | ∃ h : G, T (h • x) ≠ T x} := by
  classical
  have : Nonempty G := ⟨1⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set G)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  set Q := Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set G)
  set Une : Set 𝒳 := {x | ∃ h : G, T (h • x) ≠ T x}
  rw [prob_real_pos_iff, prob_real_pos_iff]
  refine ⟨fun hS hUne ↦ hS (measure_mono_null (t := Une ×ˢ Set.univ) ?_ ?_), fun hUne ↦ ?_⟩
  · intro p hp
    have hz := nonpos_of_mul_nonpos_right hp (inv_pos.2 (Nat.cast_pos.2 hB : (0 : ℝ) < B))
    have h0 := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (by exact_mod_cast hz))
    have hb : (⟨0, hB⟩ : Fin B) ∉ Finset.univ.filter fun b ↦ T p.1 ≤ T (p.2 b • p.1) :=
      h0 ▸ Finset.notMem_empty _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hb
    exact ⟨⟨p.2 ⟨0, hB⟩, hb.ne⟩, trivial⟩
  · rw [Measure.prod_prod, hUne, zero_mul]
  · set Ult : Set 𝒳 := ⋃ h : G, {x | T (h • x) < T x}
    have hUlt : MeasurableSet Ult :=
      MeasurableSet.iUnion fun h ↦ measurableSet_lt (hT.comp (measurable_const_smul h)) hT
    have hsub : Une ⊆ ⋃ k : G, (fun x ↦ k • x) ⁻¹' Ult := fun x ⟨h, hne⟩ ↦
      hne.lt_or_gt.elim (fun hlt ↦ Set.mem_iUnion.2 ⟨1, Set.mem_iUnion.2 ⟨h, by simpa using hlt⟩⟩)
        fun hgt ↦ Set.mem_iUnion.2 ⟨h, Set.mem_iUnion.2 ⟨h⁻¹, by simpa [inv_smul_smul] using hgt⟩⟩
    obtain ⟨k, hk⟩ := not_forall.1
      (mt measure_iUnion_null_iff.2 fun h0 ↦ hUne (measure_mono_null hsub h0))
    rw [hP.smulInvariantMeasure.measure_preimage_smul k hUlt] at hk
    obtain ⟨h₀, hh₀⟩ := not_forall.1 (mt measure_iUnion_null_iff.2 hk)
    intro hS0
    have hrect0 : (P.prod Q) ({x | T (h₀ • x) < T x} ×ˢ {fun _ : Fin B ↦ h₀}) = 0 :=
      measure_mono_null (by
        rintro ⟨x, g⟩ ⟨hx : T (h₀ • x) < T x, hg : g = fun _ ↦ h₀⟩
        rw [Set.mem_ofPred_eq, show (Finset.univ.filter fun b : Fin B ↦ T x ≤ T (g b • x)) = ∅ by
          ext b; simp [hg, not_le_of_gt hx]]; simp) hS0
    rw [Measure.prod_prod] at hrect0; refine mul_ne_zero hh₀ ?_ hrect0; cases nonempty_fintype G
    rw [show Q = uniformOn (Set.univ : Set (Fin B → G)) from pi_uniformOn_univ_eq,
      ← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
    simp [ENNReal.natCast_ne_top]

/-- Whenever a measurable statistic $T$ takes two distinct values on an orbit $G \cdot x_0$ of
positive $P$-mass under a $G$-invariant probability measure $P$, the unadjusted Monte Carlo tail
proportion ($1 \le B$) rejects at $\alpha = 0$ with strictly positive probability. -/
theorem measureReal_prod_unadjusted_monteCarlo_pos_of_orbit {P : Measure 𝒳}
    [IsProbabilityMeasure P] (hP : IsGroupInvariantLaw G P) {T : 𝒳 → ℝ} (hT : Measurable T)
    (hB : 1 ≤ B) {x₀ y z : 𝒳} (horb : 0 < P.real (MulAction.orbit G x₀))
    (hy : y ∈ MulAction.orbit G x₀) (hz : z ∈ MulAction.orbit G x₀) (hne : T y ≠ T z) :
    0 < (P.prod (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set G))).real
      {p : 𝒳 × (Fin B → G) | (B : ℝ)⁻¹ * ((by classical exact
        (Finset.univ.filter fun b : Fin B ↦ T p.1 ≤ T (p.2 b • p.1)).card : ℕ) : ℝ) ≤ 0} := by
  rw [measureReal_prod_unadjusted_monteCarlo_pos_iff hP hT hB, prob_real_pos_iff]
  rw [prob_real_pos_iff] at horb
  refine fun h0 ↦ horb (measure_mono_null (fun x hx ↦ ?_) h0)
  rcases hy with ⟨gy, rfl⟩; rcases hz with ⟨gz, rfl⟩; rcases hx with ⟨gx, rfl⟩
  by_cases h : T (gy • x₀) = T (gx • x₀)
  · exact ⟨gz * gx⁻¹, by rw [mul_smul, inv_smul_smul]; exact fun heq ↦ hne (h.trans heq.symm)⟩
  · exact ⟨gy * gx⁻¹, by rwa [mul_smul, inv_smul_smul]⟩

end MonteCarloProbability

/-- Without the $+1$ correction ($1 \le B$), the unadjusted ratio under `rademacherMeasure` and
uniform `ℤˣ` draws is $\le 0$ with exact probability $(1 / 2)^{B + 1}$. -/
theorem measureReal_prod_unadjusted_monteCarlo_rademacher_eq {B : ℕ} (hB : 1 ≤ B) :
    ((TauCeti.Probability.rademacherMeasure).prod
      (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set ℤˣ))).real
      {p : ℝ × (Fin B → ℤˣ) | (B : ℝ)⁻¹ * ((by classical exact
        (Finset.univ.filter fun b : Fin B ↦ p.1 ≤ (p.2 b • p.1 : ℝ)).card : ℕ) : ℝ) ≤ 0} =
      (1 / 2 : ℝ) ^ (B + 1) := by
  classical
  let Q := Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set ℤˣ)
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set ℤˣ)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 hB
  let S : Set (ℝ × (Fin B → ℤˣ)) := {p | (B : ℝ)⁻¹ *
    (((Finset.univ.filter fun b : Fin B ↦ p.1 ≤ (p.2 b • p.1 : ℝ)).card : ℕ) : ℝ) ≤ 0}
  have hS : MeasurableSet S := measurableSet_le
    (measurable_const.mul ((measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
      (measurable_card_filter_univ fun b ↦ measurableSet_le measurable_fst
        (measurable_from_prod_countable_left fun g ↦ measurable_const_smul (g b)))))
    measurable_const
  have hPS : (TauCeti.Probability.rademacherMeasure.prod Q) S = (1 / 2 : ℝ≥0∞) ^ (B + 1) := by
    rw [Measure.prod_apply hS, TauCeti.Probability.rademacherMeasure_eq, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_measure_prodMk_left hS),
      lintegral_dirac' _ (measurable_measure_prodMk_left hS)]
    have hneg : Prod.mk (-1 : ℝ) ⁻¹' S = ∅ := by
      ext g; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le]
      have hb0 : (⟨0, hB⟩ : Fin B) ∈ Finset.univ.filter fun b ↦ (-1 : ℝ) ≤ g b • (-1 : ℝ) := by
        rcases Int.isUnit_eq_one_or (g ⟨0, hB⟩).isUnit with h | h <;> simp [Units.smul_def, h]
      exact mul_pos (inv_pos.2 hBpos) (Nat.cast_pos.2 (Finset.card_pos.2 ⟨⟨0, hB⟩, hb0⟩))
    have hpos : Prod.mk (1 : ℝ) ⁻¹' S = {fun _ : Fin B ↦ (-1 : ℤˣ)} := by
      ext g; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
      refine ⟨fun hg b ↦ ?_, fun hg ↦ ?_⟩
      · have h0 := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero
          (by exact_mod_cast nonpos_of_mul_nonpos_right hg (inv_pos.2 hBpos)))
        rcases Int.isUnit_eq_one_or (g b).isUnit with h | h
        · exact False.elim (Finset.notMem_empty b (h0 ▸ by simp [Units.smul_def, h]))
        · exact Units.ext h
      · rw [show (Finset.univ.filter fun b : Fin B ↦ (1 : ℝ) ≤ (g b • (1 : ℝ))) = ∅ by
          ext b; simp [Units.smul_def, hg b]]; simp
    have hu : uniformOn (Set.univ : Set ℤˣ) {-1} = (1 / 2 : ℝ≥0∞) := by
      rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]; simp
    have hQ1 : Q {fun _ : Fin B ↦ (-1 : ℤˣ)} = (1 / 2 : ℝ≥0∞) ^ B := by
      rw [show ({fun _ : Fin B ↦ (-1 : ℤˣ)} : Set (Fin B → ℤˣ)) = Set.univ.pi fun _ ↦ {-1} by
        ext f; simp [funext_iff], Measure.pi_pi]; simp [hu]
    rw [hneg, measure_empty, smul_zero, zero_add, hpos, hQ1, ENNReal.smul_def, smul_eq_mul,
      pow_succ']; congr 1; norm_num
  change ((TauCeti.Probability.rademacherMeasure).prod Q).real S = (1 / 2 : ℝ) ^ (B + 1)
  rw [Measure.real, hPS, ENNReal.toReal_pow]; norm_num

/-- At $\alpha = 0$ ($1 \le B$), the unadjusted Rademacher ratio rejects with positive mass. -/
theorem measureReal_prod_unadjusted_monteCarlo_rademacher_pos {B : ℕ} (hB : 1 ≤ B) :
    0 < ((TauCeti.Probability.rademacherMeasure).prod
      (Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set ℤˣ))).real
      {p : ℝ × (Fin B → ℤˣ) | (B : ℝ)⁻¹ * ((by classical exact
        (Finset.univ.filter fun b : Fin B ↦ p.1 ≤ (p.2 b • p.1 : ℝ)).card : ℕ) : ℝ) ≤ 0} := by
  rw [measureReal_prod_unadjusted_monteCarlo_rademacher_eq hB]; positivity

end ProbabilityTheory
