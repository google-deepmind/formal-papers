module

public import PaperLib.Computability.TuringDegree.LimitApproximation
public import PaperLib.Computability.TuringDegree.Basic
public import TauCeti.Computability.Enumeration.Converges
public import TauCeti.Computability.Simple.Low

import TauCeti.Computability.Approximation.CEDegree
import TauCeti.Computability.Approximation.CEOracle
import TauCeti.Computability.Partrec.FiniteSet
import TauCeti.Computability.Simple.Lowness

/-!
# Enumeration Settling Moduli and Soare's Modulus Criterion for Computably Enumerable Degrees

Building on `TauCeti.Computability.Approximation.CEOracle`,
`TauCeti.Computability.Approximation.CEDegree`, and
`PaperLib.Computability.TuringDegree.LimitApproximation`, this module develops Soare's
computation-function and self-modulus theory for computably enumerable sets and Turing degrees:

1. **Enumeration entry and prefix settling moduli** (`\label{def:approx-enumeration-moduli}`,
   `\label{thm:approx-computation-function}`): the pointwise entry stage
   `PaperLib.Enumeration.entryModulus` and monotone prefix settling modulus
   (`PaperLib.Enumeration.settlingModulus`, Soare's computation function $M_A$), their exact
   identification with `PaperLib.Approximation.Converges.leastModulus` and
   `partialSups (Converges.leastModulus h)` for monotone finite-stage enumerations, prefix
   stabilization, and Soare's Computation-Function Equivalence
   `(stageLimit A).oracle ≡ᵀ entryModulus A ≡ᵀ settlingModulus A` for effective monotone
   enumerations.
2. **Set-oracle and eventual-domination Modulus Lemma** (`\label{prop:approx-set-modulus-lemma}`):
   five-way equivalence characterizing `TuringReducible A.oracle Z.oracle` for any c.e. oracle `Z`
   via `Z`-computable moduli, Boolean approximations, canonical least moduli
   `Converges.leastModulus h`, and `Z`-computably eventually dominated moduli.
3. **Soare's self-modulus criterion and join-semilattice structure of c.e. degrees**
   (`\label{def:approx-has-ce-degree}`, `\label{thm:approx-soare-ce-degree}`):
   `PaperLib.Approximation.HasCEDegree` on partial oracles `ℕ →. ℕ` and
   `PaperLib.TuringDegree.IsCEDegree` on quotient degrees, Soare's five-way self-modulus
   equivalences for total functions `g : ℕ → ℕ` and subsets `A : Set ℕ`, closure under
   complementation and Turing joins
   (`SemilatticeSup {d : TuringDegree // PaperLib.TuringDegree.IsCEDegree d}` and `BoundedOrder`
   on `{d : TuringDegree // PaperLib.TuringDegree.IsCEDegree d}` between `0` and `0'`), and
   classical separation witnesses (`∅`, `(∅ : Set ℕ).jump`, `TauCeti.lowSimpleSet`,
   `(∅ : Set ℕ).jumpᶜ`, and `Set.jump^[2] ∅`).

## Main declarations

* `PaperLib.Enumeration.entryModulus`, `PaperLib.Enumeration.settlingModulus`,
  `PaperLib.Enumeration.leastModulus_converges_indicator_stageLimit`,
  `PaperLib.Enumeration.partialSups_leastModulus_converges_indicator_stageLimit`,
  `PaperLib.Enumeration.mem_iff_mem_stageLimit_of_settlingModulus_le`,
  `PaperLib.Enumeration.monotone_and_prefix_stabilizes_iff_settlingModulus_le`,
  `PaperLib.Approximation.computableIn_partialSups`,
  `PaperLib.Approximation.computable_partialSups`,
  `PaperLib.Enumeration.turingEquivalent_stageLimit_entryModulus`,
  `PaperLib.Enumeration.turingEquivalent_entryModulus_settlingModulus`,
  `PaperLib.Enumeration.turingEquivalent_stageLimit_settlingModulus`: enumeration entry and prefix
  settling moduli and Soare's Computation-Function Equivalence.
* `PaperLib.Approximation.turingReducible_iff_exists_isModulus_of_rePred`,
  `PaperLib.Approximation.turingReducible_iff_exists_bool_isModulus_of_rePred`,
  `PaperLib.Approximation.turingReducible_iff_exists_leastModulus_of_rePred`,
  `PaperLib.Approximation.turingReducible_iff_exists_eventuallyLE_isModulus_of_rePred`: set-oracle
  and eventual-domination forms of the c.e.-oracle Modulus Lemma.
* `PaperLib.Approximation.HasCEDegree`, `PaperLib.TuringDegree.IsCEDegree`,
  `PaperLib.Approximation.hasCEDegree_fun_iff_exists_isModulus`,
  `PaperLib.Approximation.hasCEDegree_fun_iff_exists_monotone_isModulus`,
  `PaperLib.Approximation.hasCEDegree_fun_iff_exists_leastModulus`,
  `PaperLib.Approximation.hasCEDegree_fun_iff_exists_eventuallyLE_isModulus`,
  `PaperLib.Approximation.hasCEDegree_oracle_iff_exists_isModulus`,
  `PaperLib.Approximation.hasCEDegree_oracle_iff_exists_monotone_isModulus`,
  `PaperLib.Approximation.hasCEDegree_oracle_iff_exists_bool_isModulus`,
  `PaperLib.Approximation.hasCEDegree_oracle_iff_exists_leastModulus`,
  `PaperLib.Approximation.hasCEDegree_oracle_iff_exists_eventuallyLE_isModulus`: Soare's
  self-modulus equivalences for functions and sets.
* `PaperLib.Approximation.hasCEDegree_of_partrec`,
  `PaperLib.Approximation.HasCEDegree.turingJoin`, `PaperLib.TuringDegree.IsCEDegree.sup`,
  `PaperLib.TuringDegree.instSemilatticeSupSubtypeIsCEDegree`,
  `PaperLib.TuringDegree.instBoundedOrderSubtypeIsCEDegree`,
  `PaperLib.Approximation.hasCEDegree_lowSimpleSet`,
  `PaperLib.Approximation.hasCEDegree_compl_jump_empty`,
  `PaperLib.Approximation.not_hasCEDegree_iterate_jump_two_empty`: bounded join-semilattice
  structure and separation witnesses for c.e. Turing degrees.
-/

public section

open Filter Encodable TauCeti.Approximation TauCeti.Enumeration PaperLib.Approximation
open scoped Computability

/-! ### Computability of monotone prefix envelopes `partialSups` -/

namespace PaperLib.Approximation

/-- For any oracle `O`, if `m : ℕ → ℕ` is computable in `O`, then `partialSups m` is computable in
`O` via primitive recursion on the prefix bound. -/
theorem computableIn_partialSups {O : Set (ℕ →. ℕ)} {m : ℕ → ℕ}
    (hm : ComputableIn O m) : ComputableIn O (partialSups m) := by
  have hstep : ComputableIn₂ O fun (_ : ℕ) (p : ℕ × ℕ) ↦ max p.2 (m (p.1 + 1)) :=
    Primrec.nat_max.computableIn.comp <|
      (ComputableIn.snd.comp ComputableIn.snd).pair
        (hm.comp (Primrec.succ.computableIn.comp (ComputableIn.fst.comp ComputableIn.snd)))
  have h0 : ComputableIn O fun _ : ℕ ↦ m 0 := hm.comp (ComputableIn.const 0)
  refine RecursiveIn.of_eq (ComputableIn.nat_rec ComputableIn.id h0 hstep) fun u ↦ ?_
  congr 1
  dsimp only [id_eq]
  induction u with
  | zero => exact (partialSups_zero m).symm
  | succ u ih =>
    dsimp only at ih ⊢
    rw [ih]
    exact (_root_.partialSups_succ m u).symm

/-- If `m : ℕ → ℕ` is computable, then `partialSups m` is computable. -/
theorem computable_partialSups {m : ℕ → ℕ} (hm : Computable m) :
    Computable (partialSups m) :=
  (recursiveIn_empty_iff.1 (computableIn_partialSups hm.computableIn)).of_eq_tot
    fun _ ↦ Part.mem_some_iff.2 rfl

end PaperLib.Approximation

/-! ### Pointwise entry modulus and prefix settling modulus of a stage enumeration -/

namespace PaperLib.Enumeration

section EnumerationModuli

variable {A : ℕ → Finset ℕ}

/-- Every input `x` admits some stage `s` satisfying `x ∈ stageLimit A → x ∈ A s`. -/
theorem exists_mem_stage_of_mem_stageLimit (A : ℕ → Finset ℕ) (x : ℕ) :
    ∃ s, x ∈ stageLimit A → x ∈ A s := by
  by_cases hx : x ∈ stageLimit A
  · obtain ⟨s, hs⟩ := mem_stageLimit.1 hx
    exact ⟨s, fun _ ↦ hs⟩
  · exact ⟨0, fun h ↦ absurd h hx⟩

/-- The **pointwise entry modulus** $m_A(x)$ of a finite-stage enumeration `A : ℕ → Finset ℕ`:
the least stage `s` such that `x ∈ stageLimit A → x ∈ A s` (`0` if `x ∉ stageLimit A` or
`x ∈ A 0`, and the first entry stage of `x` otherwise). -/
noncomputable def entryModulus (A : ℕ → Finset ℕ) (x : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_mem_stage_of_mem_stageLimit A x)

/-- Definitional unfolding of `entryModulus` via `Nat.find`. -/
theorem entryModulus_def (A : ℕ → Finset ℕ) (x : ℕ) :
    entryModulus A x =
      @Nat.find _ (Classical.decPred _) (exists_mem_stage_of_mem_stageLimit A x) := (rfl)

/-- If `x ∈ stageLimit A`, then `x` has already entered by stage `entryModulus A x`. -/
theorem mem_of_mem_stageLimit_entryModulus {x : ℕ} (hx : x ∈ stageLimit A) :
    x ∈ A (entryModulus A x) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_mem_stage_of_mem_stageLimit A x) hx

/-- If `x ∈ A s`, then `entryModulus A x ≤ s`. -/
theorem entryModulus_le_of_mem {x s : ℕ} (hs : x ∈ A s) : entryModulus A x ≤ s :=
  @Nat.find_min' _ (Classical.decPred _) (exists_mem_stage_of_mem_stageLimit A x) _ fun _ ↦ hs

/-- Outside `stageLimit A`, the pointwise entry modulus is `0`. -/
@[simp, grind =]
theorem entryModulus_eq_zero_of_notMem {x : ℕ} (hx : x ∉ stageLimit A) :
    entryModulus A x = 0 :=
  Nat.eq_zero_of_le_zero <|
    @Nat.find_min' _ (Classical.decPred _) (exists_mem_stage_of_mem_stageLimit A x) 0
      fun h ↦ absurd h hx

/-- Elements already present in `A 0` have entry modulus `0`. -/
@[simp, grind =]
theorem entryModulus_eq_zero_of_mem_zero {x : ℕ} (hx : x ∈ A 0) :
    entryModulus A x = 0 :=
  Nat.eq_zero_of_le_zero (entryModulus_le_of_mem hx)

/-- `entryModulus A x = 0` holds if and only if `x ∈ stageLimit A → x ∈ A 0`. -/
theorem entryModulus_eq_zero_iff {x : ℕ} :
    entryModulus A x = 0 ↔ (x ∈ stageLimit A → x ∈ A 0) :=
  ⟨fun h hx ↦ h ▸ mem_of_mem_stageLimit_entryModulus hx,
    fun h ↦ Nat.eq_zero_of_le_zero <|
      @Nat.find_min' _ (Classical.decPred _) (exists_mem_stage_of_mem_stageLimit A x) 0 h⟩

/-- The **monotone prefix settling modulus** (Soare's computation function $M_A$) of a
finite-stage enumeration `A : ℕ → Finset ℕ`, defined as `partialSups (entryModulus A)`. -/
noncomputable def settlingModulus (A : ℕ → Finset ℕ) : ℕ → ℕ :=
  partialSups (entryModulus A)

/-- Definitional unfolding of `settlingModulus` as `partialSups (entryModulus A)`. -/
theorem settlingModulus_def (A : ℕ → Finset ℕ) :
    settlingModulus A = partialSups (entryModulus A) := (rfl)

/-- At `0`, the prefix settling modulus agrees with the pointwise entry modulus at `0`. -/
@[simp, grind =]
theorem settlingModulus_zero (A : ℕ → Finset ℕ) :
    settlingModulus A 0 = entryModulus A 0 :=
  partialSups_zero (entryModulus A)

/-- Recurrence for `settlingModulus A (u + 1)` as the maximum with `entryModulus A (u + 1)`. -/
@[simp, grind =]
theorem settlingModulus_succ (A : ℕ → Finset ℕ) (u : ℕ) :
    settlingModulus A (u + 1) = max (settlingModulus A u) (entryModulus A (u + 1)) :=
  partialSups_succ (entryModulus A) u

/-- `settlingModulus A` is monotone on `ℕ`. -/
theorem monotone_settlingModulus (A : ℕ → Finset ℕ) : Monotone (settlingModulus A) :=
  partialSups_monotone (entryModulus A)

/-- `entryModulus A` is bounded pointwise by `settlingModulus A`. -/
theorem entryModulus_le_settlingModulus (A : ℕ → Finset ℕ) (x : ℕ) :
    entryModulus A x ≤ settlingModulus A x :=
  le_partialSups (entryModulus A) x

private lemma indicator_one_eq_iff_mem_iff {S T : Set ℕ} {x : ℕ} :
    S.indicator (1 : ℕ → ℕ) x = T.indicator (1 : ℕ → ℕ) x ↔ (x ∈ S ↔ x ∈ T) := by
  classical
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs, ht]

/-- Under monotone stages, `entryModulus A` is a modulus of convergence for
`s ↦ (A s : Set ℕ).indicator 1` converging to `(stageLimit A).indicator 1`. -/
theorem isModulus_entryModulus (hA : Monotone A) :
    IsModulus (fun s ↦ (A s : Set ℕ).indicator (1 : ℕ → ℕ))
      ((stageLimit A).indicator 1) (entryModulus A) := by
  refine isModulus_iff.2 fun x s hs ↦ indicator_one_eq_iff_mem_iff.2 ?_
  refine ⟨fun hxs ↦ subset_stageLimit A s hxs, fun hxl ↦ ?_⟩
  exact hA hs (mem_of_mem_stageLimit_entryModulus hxl)

/-- **Identification of `entryModulus` with `Converges.leastModulus`.** For any monotone
finite-stage enumeration `A`, the canonical least modulus of `converges_indicator_stageLimit hA 1`
is identically `entryModulus A`. -/
@[simp]
theorem leastModulus_converges_indicator_stageLimit (hA : Monotone A) :
    Converges.leastModulus (converges_indicator_stageLimit hA (1 : ℕ → ℕ)) = entryModulus A := by
  ext x
  refine le_antisymm
    (Converges.leastModulus_le_of_isModulus (converges_indicator_stageLimit hA (1 : ℕ → ℕ))
      (isModulus_entryModulus hA) x) ?_
  by_cases hx : x ∈ stageLimit A
  · have hmem : x ∈ A (Converges.leastModulus
        (converges_indicator_stageLimit hA (1 : ℕ → ℕ)) x) := by
      have heq := (Converges.isModulus_leastModulus
        (converges_indicator_stageLimit hA (1 : ℕ → ℕ))).apply_eq x
      exact (indicator_one_eq_iff_mem_iff.1 heq).2 hx
    exact entryModulus_le_of_mem hmem
  · simp [hx]

/-- **Identification of `settlingModulus` with the monotone envelope of `leastModulus`.** For any
monotone finite-stage enumeration `A`, `partialSups` of `(converges_indicator_stageLimit hA 1)`'s
least modulus equals `settlingModulus A`. -/
theorem partialSups_leastModulus_converges_indicator_stageLimit (hA : Monotone A) :
    partialSups (Converges.leastModulus (converges_indicator_stageLimit hA (1 : ℕ → ℕ))) =
      settlingModulus A := by
  rw [leastModulus_converges_indicator_stageLimit hA, settlingModulus_def]

/-- Under monotone stages, `settlingModulus A` is a monotone modulus of convergence for
`s ↦ (A s : Set ℕ).indicator 1` converging to `(stageLimit A).indicator 1`. -/
theorem isModulus_settlingModulus (hA : Monotone A) :
    IsModulus (fun s ↦ (A s : Set ℕ).indicator (1 : ℕ → ℕ))
      ((stageLimit A).indicator 1) (settlingModulus A) :=
  (isModulus_entryModulus hA).partialSups

/-- **Prefix stabilization at `settlingModulus`.** Under monotone stages, from stage
`settlingModulus A u` onward, `A s` agrees with `stageLimit A` on every `x ≤ u`. -/
theorem mem_iff_mem_stageLimit_of_settlingModulus_le (hA : Monotone A) {u s x : ℕ}
    (hs : settlingModulus A u ≤ s) (hx : x ≤ u) :
    x ∈ A s ↔ x ∈ stageLimit A := by
  have hm : entryModulus A x ≤ s :=
    (entryModulus_le_settlingModulus A x).trans ((monotone_settlingModulus A hx).trans hs)
  exact indicator_one_eq_iff_mem_iff.1 (isModulus_iff.1 (isModulus_entryModulus hA) x s hm)

/-- **Universal property of `settlingModulus`.** Under monotone stages, a monotone function
`M : ℕ → ℕ` satisfies prefix stabilization (`∀ u s, M u ≤ s → ∀ x ≤ u, x ∈ A s ↔ x ∈ stageLimit A`)
if and only if `settlingModulus A ≤ M` pointwise. -/
theorem monotone_and_prefix_stabilizes_iff_settlingModulus_le (hA : Monotone A) {M : ℕ → ℕ} :
    (Monotone M ∧ ∀ u s, M u ≤ s → ∀ x ≤ u, (x ∈ A s ↔ x ∈ stageLimit A)) ↔
      Monotone M ∧ settlingModulus A ≤ M := by
  have hconv := converges_indicator_stageLimit hA (1 : ℕ → ℕ)
  rw [← partialSups_leastModulus_converges_indicator_stageLimit hA,
    ← Converges.monotone_and_isModulus_iff_partialSups_leastModulus_le hconv]
  refine and_congr_right fun hM ↦ ⟨fun hstab ↦ isModulus_iff.2 fun x s hs ↦
    indicator_one_eq_iff_mem_iff.2 (hstab x s hs x le_rfl), fun hm u s hs x hx ↦ ?_⟩
  exact indicator_one_eq_iff_mem_iff.1 (isModulus_iff.1 hm x s ((hM hx).trans hs))

end EnumerationModuli

/-! ### Soare's Computation-Function Equivalence -/

section ComputationFunction

variable {A : ℕ → Finset ℕ}

private theorem computable₂_indicator_of_stages
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    Computable₂ fun s x ↦ (A s : Set ℕ).indicator (1 : ℕ → ℕ) x := by
  have hmem := TauCeti.computablePred_mem_of_computable_equivBitIndices hAc
  exact (Computable.cond hmem.decide (Computable.const 1) (Computable.const 0)).of_eq
    fun ⟨s, x⟩ ↦ by by_cases hx : x ∈ A s <;> simp [hx]

/-- For an effective monotone finite-stage enumeration `A`, the limit set `stageLimit A` is Turing
reducible to `entryModulus A`. -/
theorem stageLimit_turingReducible_entryModulus (hA : Monotone A)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    TuringReducible (stageLimit A).oracle (fun x ↦ Part.some (entryModulus A x)) := by
  apply (Set.turingReducible_iff_computableIn_indicator _ _).2
  exact (isModulus_entryModulus hA).computableIn
    (computable₂_indicator_of_stages hAc).computableIn (RecursiveIn.oracle _ rfl)

/-- For an effective monotone finite-stage enumeration `A`, `entryModulus A` is computable in
`(stageLimit A).oracle` by testing membership in `stageLimit A` and searching for the first entry
stage when present. -/
theorem computableIn_entryModulus_stageLimit
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    ComputableIn {(stageLimit A).oracle} (entryModulus A) := by
  classical
  have hmemA : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ A p.1 :=
    TauCeti.computablePred_mem_of_computable_equivBitIndices hAc
  have hmem_stage : ComputableIn {(stageLimit A).oracle} fun p : ℕ × ℕ ↦ decide (p.1 ∈ A p.2) :=
    (hmemA.decide.comp (Computable.snd.pair Computable.fst)).computableIn
  have hnot_lim : ComputableIn {(stageLimit A).oracle}
      fun p : ℕ × ℕ ↦ decide ((stageLimit A).indicator (1 : ℕ → ℕ) p.1 = 0) :=
    ((Primrec.eq.decide.comp Primrec.id (Primrec.const 0)).computableIn.comp
      (stageLimit A).computableIn_indicator).comp ComputableIn.fst
  have hcert : ComputableIn₂ {(stageLimit A).oracle}
      fun x s : ℕ ↦ bif (decide ((stageLimit A).indicator (1 : ℕ → ℕ) x = 0) ||
        decide (x ∈ A s)) then (0 : ℕ) else 1 :=
    (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn.comp
      (Primrec.or.computableIn.comp (hnot_lim.pair hmem_stage))
  refine RecursiveIn.iff_nat.2 ((ComputableIn₂.iff_nat.1 hcert).rfind.of_eq_tot fun x ↦ ?_)
  refine Nat.mem_rfind.2 ⟨?_, fun {s} hs ↦ ?_⟩
  · by_cases hx : x ∈ stageLimit A
    · simp [hx, mem_of_mem_stageLimit_entryModulus hx]
    · simp [hx]
  · have hmin : ¬ (x ∈ stageLimit A → x ∈ A s) :=
      @Nat.find_min _ (Classical.decPred _) (exists_mem_stage_of_mem_stageLimit A x) s hs
    push Not at hmin
    simp [hmin.1, hmin.2]

/-- **Soare's Computation-Function Equivalence (entry modulus form).** For any effective monotone
finite-stage enumeration `A`, `(stageLimit A).oracle` and `entryModulus A` are Turing equivalent. -/
theorem turingEquivalent_stageLimit_entryModulus (hA : Monotone A)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    TuringEquivalent (stageLimit A).oracle (fun x ↦ Part.some (entryModulus A x)) :=
  ⟨stageLimit_turingReducible_entryModulus hA hAc, computableIn_entryModulus_stageLimit hAc⟩

/-- **Soare's Computation-Function Equivalence (entry vs. prefix settling modulus).** For any
effective monotone finite-stage enumeration `A`, `entryModulus A` and `settlingModulus A` are
Turing equivalent. -/
theorem turingEquivalent_entryModulus_settlingModulus (hA : Monotone A)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    TuringEquivalent (fun x ↦ Part.some (entryModulus A x))
      (fun u ↦ Part.some (settlingModulus A u)) := by
  refine ⟨?_, ?_⟩
  · have hconv := converges_indicator_stageLimit hA (1 : ℕ → ℕ)
    have hmin := Converges.leastModulus_turingReducible_of_isModulus hconv
      (computable₂_indicator_of_stages hAc) (isModulus_settlingModulus hA)
    rwa [leastModulus_converges_indicator_stageLimit hA] at hmin
  · exact computableIn_partialSups (RecursiveIn.oracle _ rfl)

/-- **Soare's Computation-Function Equivalence.** For any effective monotone finite-stage
enumeration `A`, the enumerated c.e. set `stageLimit A` and its monotone prefix settling modulus
`settlingModulus A` have the exact same Turing degree. -/
theorem turingEquivalent_stageLimit_settlingModulus (hA : Monotone A)
    (hAc : Computable fun s ↦ Finset.equivBitIndices.symm (A s)) :
    TuringEquivalent (stageLimit A).oracle (fun u ↦ Part.some (settlingModulus A u)) :=
  TuringEquivalent.trans _ _ _
    (turingEquivalent_stageLimit_entryModulus hA hAc)
    (turingEquivalent_entryModulus_settlingModulus hA hAc)

end ComputationFunction

end PaperLib.Enumeration

/-! ### Set-oracle and eventual-domination Modulus Lemma for c.e. oracles -/

namespace PaperLib.Approximation

section SetModulusLemma

variable {Z A : Set ℕ}

/-- Helper congruence transferring `IsModulus` across stagewise-equal sequences. -/
theorem IsModulus.congr_left {α β : Type*} {f₁ f₂ : ℕ → α → β} {g : α → β} {m : α → ℕ}
    (hm : IsModulus f₁ g m) (h : ∀ s x, f₁ s x = f₂ s x) : IsModulus f₂ g m :=
  isModulus_iff.2 fun x s hs ↦ (h s x).symm.trans (isModulus_iff.1 hm x s hs)

/-- **Set-oracle Modulus Lemma (natural-valued form).** For a c.e. oracle `Z`, `A ≤ᵀ Z` holds if
and only if `A.indicator 1` is the pointwise limit of a uniformly computable sequence `f` admitting
a `Z`-computable modulus `m`. -/
theorem turingReducible_iff_exists_isModulus_of_rePred (hZ : REPred (· ∈ Z)) :
    A.oracle ≤ᵀ Z.oracle ↔
      ∃ (f : ℕ → ℕ → ℕ) (m : ℕ → ℕ),
        Computable₂ f ∧ ComputableIn {Z.oracle} m ∧ IsModulus f (A.indicator 1) m := by
  rw [A.turingReducible_iff_computableIn_indicator, computableIn_iff_exists_isModulus_of_rePred hZ]

/-- **Set-oracle Modulus Lemma (Boolean form).** For a c.e. oracle `Z`, `A ≤ᵀ Z` holds if and only
if `A` is approximated by a uniformly computable Boolean sequence `p : ℕ → ℕ → Bool` admitting a
`Z`-computable modulus `m`. -/
theorem turingReducible_iff_exists_bool_isModulus_of_rePred (hZ : REPred (· ∈ Z)) :
    A.oracle ≤ᵀ Z.oracle ↔
      ∃ (p : ℕ → ℕ → Bool) (m : ℕ → ℕ), Computable₂ p ∧ ComputableIn {Z.oracle} m ∧
        IsModulus (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) m := by
  rw [turingReducible_iff_exists_isModulus_of_rePred hZ]
  constructor
  · rintro ⟨f, m, hf, hm, hmod⟩
    refine ⟨fun s x ↦ clampBit (f s x) == 1, m,
      Computable₂.beq_one_comp (Computable₂.clampBit_comp hf), hm, ?_⟩
    refine IsModulus.congr_left (IsModulus.clampBit_indicator_one hmod) fun s x ↦ ?_
    rcases clampBit_eq_zero_or_one (f s x) with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨p, m, hp, hm, hmod⟩
    exact ⟨fun s x ↦ cond (p s x) 1 0, m,
      Computable.cond hp (Computable.const 1) (Computable.const 0), hm, hmod⟩

/-- **Set-oracle Modulus Lemma (canonical least-modulus form).** For a c.e. oracle `Z`, `A ≤ᵀ Z`
holds if and only if `A.indicator 1` is the pointwise limit of a uniformly computable convergent
sequence `f` whose canonical least modulus `Converges.leastModulus h` is `Z`-computable. -/
theorem turingReducible_iff_exists_leastModulus_of_rePred (hZ : REPred (· ∈ Z)) :
    A.oracle ≤ᵀ Z.oracle ↔
      ∃ (f : ℕ → ℕ → ℕ) (h : Converges f (A.indicator 1)),
        Computable₂ f ∧ ComputableIn {Z.oracle} (Converges.leastModulus h) := by
  rw [turingReducible_iff_exists_isModulus_of_rePred hZ]
  constructor
  · rintro ⟨f, m, hf, hm, hmod⟩
    exact ⟨f, hmod.converges, hf,
      Converges.computableIn_leastModulus_of_isModulus hmod.converges hf hmod hm⟩
  · rintro ⟨f, h, hf, hleast⟩
    exact ⟨f, Converges.leastModulus h, hf, hleast, Converges.isModulus_leastModulus h⟩

/-- **Set-oracle Modulus Lemma (eventual-domination form).** For a c.e. oracle `Z`, `A ≤ᵀ Z` holds
if and only if `A.indicator 1` has a uniformly computable approximation with a modulus `m`
eventually dominated by a `Z`-computable function `d`. -/
theorem turingReducible_iff_exists_eventuallyLE_isModulus_of_rePred (hZ : REPred (· ∈ Z)) :
    A.oracle ≤ᵀ Z.oracle ↔
      ∃ (f : ℕ → ℕ → ℕ) (m d : ℕ → ℕ),
        Computable₂ f ∧ ComputableIn {Z.oracle} d ∧ IsModulus f (A.indicator 1) m ∧
          m ≤ᶠ[atTop] d := by
  rw [turingReducible_iff_exists_isModulus_of_rePred hZ]
  constructor
  · rintro ⟨f, m, hf, hm, hmod⟩
    exact ⟨f, m, m, hf, hm, hmod, EventuallyLE.rfl⟩
  · rintro ⟨f, m, d, hf, hd, hmod, hdom⟩
    obtain ⟨m', hm'c, hm'⟩ := IsModulus.exists_computableIn_of_eventuallyLE hmod hd hdom
    exact ⟨f, m', hf, hm'c, hm'⟩

end SetModulusLemma

/-! ### Computably enumerable Turing degrees and Soare's self-modulus criterion -/

/-- A partial-function oracle `O : ℕ →. ℕ` **has computably enumerable Turing degree**
(`HasCEDegree O`) if it is Turing equivalent to `U.oracle` for some computably enumerable set
`U : Set ℕ`. -/
def HasCEDegree (O : ℕ →. ℕ) : Prop :=
  ∃ U : Set ℕ, REPred (· ∈ U) ∧ O ≡ᵀ U.oracle

/-- Definitional unfolding of `HasCEDegree`. -/
theorem hasCEDegree_def (O : ℕ →. ℕ) :
    HasCEDegree O = (∃ U : Set ℕ, REPred (· ∈ U) ∧ O ≡ᵀ U.oracle) := (rfl)

/-- Logical characterization of `HasCEDegree O` via Turing equivalence to a c.e. set oracle. -/
@[grind =]
theorem hasCEDegree_iff {O : ℕ →. ℕ} :
    HasCEDegree O ↔ ∃ U : Set ℕ, REPred (· ∈ U) ∧ O ≡ᵀ U.oracle := Iff.rfl

/-- `HasCEDegree` transfers across `TuringEquivalent`. -/
theorem HasCEDegree.congr {O₁ O₂ : ℕ →. ℕ} (h₁ : HasCEDegree O₁) (heq : O₁ ≡ᵀ O₂) :
    HasCEDegree O₂ :=
  let ⟨U, hU, hOU⟩ := h₁; ⟨U, hU, TuringEquivalent.trans _ _ _ heq.symm hOU⟩

/-- Turing-equivalent oracles have c.e. Turing degree simultaneously. -/
theorem hasCEDegree_congr {O₁ O₂ : ℕ →. ℕ} (heq : O₁ ≡ᵀ O₂) :
    HasCEDegree O₁ ↔ HasCEDegree O₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Every c.e. set `U : Set ℕ` has c.e. Turing degree. -/
theorem HasCEDegree.of_rePred {U : Set ℕ} (hU : REPred (· ∈ U)) : HasCEDegree U.oracle :=
  ⟨U, hU, TuringEquivalent.refl _⟩

end PaperLib.Approximation

namespace PaperLib.TuringDegree

/-- A quotient Turing degree `d : TuringDegree` is a **computably enumerable degree**
(`IsCEDegree d`) if its partial-function representatives satisfy
`PaperLib.Approximation.HasCEDegree`. -/
def IsCEDegree (d : _root_.TuringDegree) : Prop :=
  Quotient.lift PaperLib.Approximation.HasCEDegree
    (fun _ _ heq ↦ propext (PaperLib.Approximation.hasCEDegree_congr heq)) d

/-- Definitional unfolding of `PaperLib.TuringDegree.IsCEDegree`. -/
theorem isCEDegree_def (d : _root_.TuringDegree) :
    IsCEDegree d = Quotient.lift PaperLib.Approximation.HasCEDegree
      (fun _ _ heq ↦ propext (PaperLib.Approximation.hasCEDegree_congr heq)) d := (rfl)

/-- A quotient degree `toAntisymmetrization TuringReducible O` is c.e. iff `O` has c.e. degree. -/
@[simp, grind =]
theorem isCEDegree_toAntisymmetrization_iff {O : ℕ →. ℕ} :
    IsCEDegree (toAntisymmetrization TuringReducible O) ↔
      PaperLib.Approximation.HasCEDegree O := Iff.rfl

end PaperLib.TuringDegree

namespace PaperLib.Approximation

section SoareSelfModulus

variable {g : ℕ → ℕ} {A : Set ℕ}

/-- **Soare's Self-Modulus Criterion for functions.** A total function `g : ℕ → ℕ` has c.e. Turing
degree if and only if `g` is the pointwise limit of a uniformly computable sequence `f : ℕ → ℕ → ℕ`
admitting a `g`-computable modulus `m`. -/
theorem hasCEDegree_fun_iff_exists_isModulus :
    HasCEDegree (fun x ↦ Part.some (g x)) ↔
      ∃ (f : ℕ → ℕ → ℕ) (m : ℕ → ℕ),
        Computable₂ f ∧ ComputableIn {fun x ↦ Part.some (g x)} m ∧ IsModulus f g m := by
  constructor
  · rintro ⟨U, hU, hgU, hUg⟩
    obtain ⟨f, m, hf, hmU, hmod⟩ := (computableIn_iff_exists_isModulus_of_rePred hU).1 hgU
    exact ⟨f, m, hf, TuringReducible.trans hmU hUg, hmod⟩
  · rintro ⟨f, m, hf, hmg, hmod⟩
    exact hmod.exists_rePred_turingEquivalent hf hmg

/-- **Soare's Self-Modulus Criterion (monotone modulus form).** A total function `g : ℕ → ℕ` has
c.e. Turing degree if and only if `g` admits a uniformly computable approximation with a monotone
`g`-computable modulus `M`. -/
theorem hasCEDegree_fun_iff_exists_monotone_isModulus :
    HasCEDegree (fun x ↦ Part.some (g x)) ↔
      ∃ (f : ℕ → ℕ → ℕ) (M : ℕ → ℕ),
        Computable₂ f ∧ Monotone M ∧ ComputableIn {fun x ↦ Part.some (g x)} M ∧
          IsModulus f g M := by
  rw [hasCEDegree_fun_iff_exists_isModulus]
  constructor
  · rintro ⟨f, m, hf, hmg, hmod⟩
    exact ⟨f, partialSups m, hf, partialSups_monotone m,
      computableIn_partialSups hmg, hmod.partialSups⟩
  · rintro ⟨f, M, hf, -, hMg, hmod⟩
    exact ⟨f, M, hf, hMg, hmod⟩

/-- **Soare's Self-Modulus Criterion (canonical least-modulus form).** A total function `g : ℕ → ℕ`
has c.e. Turing degree if and only if `g` is the pointwise limit of a uniformly computable
convergent sequence `f : ℕ → ℕ → ℕ` whose canonical least modulus `Converges.leastModulus h` is
`g`-computable. -/
theorem hasCEDegree_fun_iff_exists_leastModulus :
    HasCEDegree (fun x ↦ Part.some (g x)) ↔
      ∃ (f : ℕ → ℕ → ℕ) (h : Converges f g),
        Computable₂ f ∧ ComputableIn {fun x ↦ Part.some (g x)} (Converges.leastModulus h) := by
  rw [hasCEDegree_fun_iff_exists_isModulus]
  constructor
  · rintro ⟨f, m, hf, hmg, hmod⟩
    exact ⟨f, hmod.converges, hf,
      Converges.computableIn_leastModulus_of_isModulus hmod.converges hf hmod hmg⟩
  · rintro ⟨f, h, hf, hleast⟩
    exact ⟨f, Converges.leastModulus h, hf, hleast, Converges.isModulus_leastModulus h⟩

/-- **Soare's Self-Modulus Criterion (eventual-domination form).** A total function `g : ℕ → ℕ` has
c.e. Turing degree if and only if `g` has a uniformly computable approximation with a modulus `m`
eventually dominated by a `g`-computable function `d`. -/
theorem hasCEDegree_fun_iff_exists_eventuallyLE_isModulus :
    HasCEDegree (fun x ↦ Part.some (g x)) ↔
      ∃ (f : ℕ → ℕ → ℕ) (m d : ℕ → ℕ),
        Computable₂ f ∧ ComputableIn {fun x ↦ Part.some (g x)} d ∧ IsModulus f g m ∧
          m ≤ᶠ[atTop] d := by
  rw [hasCEDegree_fun_iff_exists_isModulus]
  constructor
  · rintro ⟨f, m, hf, hmg, hmod⟩
    exact ⟨f, m, m, hf, hmg, hmod, EventuallyLE.rfl⟩
  · rintro ⟨f, m, d, hf, hdg, hmod, hdom⟩
    obtain ⟨m', hm'c, hm'⟩ := IsModulus.exists_computableIn_of_eventuallyLE hmod hdg hdom
    exact ⟨f, m', hf, hm'c, hm'⟩

/-- **Soare's Self-Modulus Criterion for sets.** A set `A : Set ℕ` has c.e. Turing degree if and
only if `A.indicator 1` is the pointwise limit of a uniformly computable sequence `f` admitting an
`A`-computable modulus `m`. -/
theorem hasCEDegree_oracle_iff_exists_isModulus :
    HasCEDegree A.oracle ↔
      ∃ (f : ℕ → ℕ → ℕ) (m : ℕ → ℕ),
        Computable₂ f ∧ ComputableIn {A.oracle} m ∧ IsModulus f (A.indicator 1) m := by
  have heq : A.oracle = fun x ↦ Part.some (A.indicator 1 x) := funext A.oracle_apply
  rw [heq, hasCEDegree_fun_iff_exists_isModulus]
  rfl

/-- **Soare's Self-Modulus Criterion for sets (monotone modulus form).** -/
theorem hasCEDegree_oracle_iff_exists_monotone_isModulus :
    HasCEDegree A.oracle ↔
      ∃ (f : ℕ → ℕ → ℕ) (M : ℕ → ℕ),
        Computable₂ f ∧ Monotone M ∧ ComputableIn {A.oracle} M ∧ IsModulus f (A.indicator 1) M := by
  have heq : A.oracle = fun x ↦ Part.some (A.indicator 1 x) := funext A.oracle_apply
  rw [heq, hasCEDegree_fun_iff_exists_monotone_isModulus]
  rfl

/-- **Soare's Self-Modulus Criterion for sets (Boolean approximation form).** -/
theorem hasCEDegree_oracle_iff_exists_bool_isModulus :
    HasCEDegree A.oracle ↔
      ∃ (p : ℕ → ℕ → Bool) (m : ℕ → ℕ),
        Computable₂ p ∧ ComputableIn {A.oracle} m ∧
          IsModulus (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) m := by
  rw [hasCEDegree_oracle_iff_exists_isModulus]
  constructor
  · rintro ⟨f, m, hf, hm, hmod⟩
    refine ⟨fun s x ↦ clampBit (f s x) == 1, m,
      Computable₂.beq_one_comp (Computable₂.clampBit_comp hf), hm, ?_⟩
    refine IsModulus.congr_left (IsModulus.clampBit_indicator_one hmod) fun s x ↦ ?_
    rcases clampBit_eq_zero_or_one (f s x) with h0 | h1
    · simp [h0]
    · simp [h1]
  · rintro ⟨p, m, hp, hm, hmod⟩
    exact ⟨fun s x ↦ cond (p s x) 1 0, m,
      Computable.cond hp (Computable.const 1) (Computable.const 0), hm, hmod⟩

/-- **Soare's Self-Modulus Criterion for sets (canonical least-modulus form).** -/
theorem hasCEDegree_oracle_iff_exists_leastModulus :
    HasCEDegree A.oracle ↔
      ∃ (f : ℕ → ℕ → ℕ) (h : Converges f (A.indicator 1)),
        Computable₂ f ∧ ComputableIn {A.oracle} (Converges.leastModulus h) := by
  have heq : A.oracle = fun x ↦ Part.some (A.indicator 1 x) := funext A.oracle_apply
  rw [heq, hasCEDegree_fun_iff_exists_leastModulus]
  rfl

/-- **Soare's Self-Modulus Criterion for sets (eventual-domination form).** -/
theorem hasCEDegree_oracle_iff_exists_eventuallyLE_isModulus :
    HasCEDegree A.oracle ↔
      ∃ (f : ℕ → ℕ → ℕ) (m d : ℕ → ℕ),
        Computable₂ f ∧ ComputableIn {A.oracle} d ∧ IsModulus f (A.indicator 1) m ∧
          m ≤ᶠ[atTop] d := by
  have heq : A.oracle = fun x ↦ Part.some (A.indicator 1 x) := funext A.oracle_apply
  rw [heq, hasCEDegree_fun_iff_exists_eventuallyLE_isModulus]
  rfl

end SoareSelfModulus

/-! ### Complementation, Turing join closure, bounded semilattice, and separation witnesses -/

section LatticeAndWitnesses

/-- Complementation preserves having c.e. Turing degree. -/
theorem hasCEDegree_compl_iff {A : Set ℕ} :
    HasCEDegree Aᶜ.oracle ↔ HasCEDegree A.oracle :=
  hasCEDegree_congr (Set.turingEquivalent_compl A)

/-- The empty set `∅` has c.e. Turing degree `0`. -/
theorem hasCEDegree_empty : HasCEDegree (∅ : Set ℕ).oracle := by
  have hfalse : ComputablePred fun n : ℕ ↦ n ∈ (∅ : Set ℕ) :=
    Computable.computablePred ((Computable.const false).of_eq fun _ ↦ by simp)
  exact HasCEDegree.of_rePred hfalse.to_re

/-- Every partial computable function has c.e. Turing degree `0`. -/
theorem hasCEDegree_of_partrec {O : ℕ →. ℕ} (hO : Partrec O) : HasCEDegree O :=
  hasCEDegree_empty.congr ⟨Set.empty_turingReducible O, hO.turingReducible⟩

/-- The halting set `(∅ : Set ℕ).jump` has c.e. Turing degree `0'`. -/
theorem hasCEDegree_jump_empty : HasCEDegree (∅ : Set ℕ).jump.oracle :=
  HasCEDegree.of_rePred Set.rePred_jump_empty

/-- Every oracle of c.e. Turing degree is Turing reducible to `(∅ : Set ℕ).jump.oracle`. -/
theorem HasCEDegree.turingReducible_jump_empty {O : ℕ →. ℕ} (hO : HasCEDegree O) :
    O ≤ᵀ (∅ : Set ℕ).jump.oracle := by
  obtain ⟨_U, hU, hOU⟩ := hO
  exact hOU.1.trans ((∅ : Set ℕ).turingReducible_jump_of_rePred hU)

/-- The partial-function Turing join `O₁.turingJoin O₂` of two oracles of c.e. Turing degree has
c.e. Turing degree. -/
theorem HasCEDegree.turingJoin {O₁ O₂ : ℕ →. ℕ}
    (h₁ : HasCEDegree O₁) (h₂ : HasCEDegree O₂) :
    HasCEDegree (O₁.turingJoin O₂) := by
  obtain ⟨U₁, hU₁, hOU₁⟩ := h₁
  obtain ⟨U₂, hU₂, hOU₂⟩ := h₂
  exact ⟨U₁.turingJoin U₂, Set.rePred_turingJoin hU₁ hU₂,
    TuringEquivalent.trans _ _ _ (hOU₁.turingJoin hOU₂)
      (Set.oracle_turingJoin_turingEquivalent U₁ U₂).symm⟩

/-- The parity join `A.join B` of two sets of c.e. Turing degree has c.e. Turing degree. -/
theorem HasCEDegree.join {A B : Set ℕ} (hA : HasCEDegree A.oracle) (hB : HasCEDegree B.oracle) :
    HasCEDegree (A.join B).oracle := by
  have heq : A.join B = A.turingJoin B := by
    ext n
    rw [Set.mem_join, Set.mem_turingJoin]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n <;>
      simp [Nat.div2_val, Nat.bodd_mul, Nat.mul_add_div]
  rw [heq]
  exact (hA.turingJoin hB).congr (Set.oracle_turingJoin_turingEquivalent A B).symm

/-- **Strict intermediate c.e. degree witness.** Soare's low simple set `TauCeti.lowSimpleSet` is
c.e., hence has c.e. Turing degree. -/
theorem hasCEDegree_lowSimpleSet : HasCEDegree TauCeti.lowSimpleSet.oracle :=
  HasCEDegree.of_rePred TauCeti.rePred_mem_lowSimpleSet

/-- There exists a c.e. Turing degree strictly between `0 = deg_T(∅)` and `0' = deg_T(∅')`. -/
theorem isCEDegree_lowSimpleSet_mem_Ioo :
    PaperLib.TuringDegree.IsCEDegree
        (toAntisymmetrization TuringReducible TauCeti.lowSimpleSet.oracle) ∧
      toAntisymmetrization TuringReducible TauCeti.lowSimpleSet.oracle ∈
        Set.Ioo (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
          (toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle) :=
  ⟨hasCEDegree_lowSimpleSet, TauCeti.degree_lowSimpleSet_mem_Ioo⟩

/-- **Non-c.e. set of c.e. degree.** The co-halting set `(∅ : Set ℕ).jumpᶜ` has c.e. Turing degree
`0'`. -/
theorem hasCEDegree_compl_jump_empty : HasCEDegree (∅ : Set ℕ).jumpᶜ.oracle :=
  hasCEDegree_compl_iff.2 hasCEDegree_jump_empty

/-- **Non-vacuity negative witness.** The second halting jump `Set.jump^[2] ∅` does not have c.e.
Turing degree. -/
theorem not_hasCEDegree_iterate_jump_two_empty :
    ¬ HasCEDegree (Set.jump^[2] (∅ : Set ℕ)).oracle := by
  intro h
  have hle : (Set.jump^[2] (∅ : Set ℕ)).oracle ≤ᵀ (Set.jump^[1] (∅ : Set ℕ)).oracle :=
    h.turingReducible_jump_empty
  exact absurd ((Set.turingReducible_iterate_jump_iff (∅ : Set ℕ)).1 hle) (by decide)

end LatticeAndWitnesses

end PaperLib.Approximation

namespace PaperLib.TuringDegree

/-- The computable degree `0` is a c.e. Turing degree. -/
theorem isCEDegree_empty :
    IsCEDegree (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle) :=
  PaperLib.Approximation.hasCEDegree_empty

/-- The halting degree `0'` is a c.e. Turing degree. -/
theorem isCEDegree_jump_empty :
    IsCEDegree (toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle) :=
  PaperLib.Approximation.hasCEDegree_jump_empty

/-- Every c.e. Turing degree lies in the closed interval `[0, 0']`. -/
theorem IsCEDegree.mem_Icc {d : _root_.TuringDegree} (hd : IsCEDegree d) :
    d ∈ Set.Icc (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
      (toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle) := by
  induction d using Antisymmetrization.ind with | _ O
  exact ⟨TauCeti.turingDegree_le_iff.2 (Set.empty_turingReducible O),
    TauCeti.turingDegree_le_iff.2 hd.turingReducible_jump_empty⟩

/-- Computably enumerable Turing degrees are closed under binary supremum `⊔`. -/
theorem IsCEDegree.sup {d₁ d₂ : _root_.TuringDegree} (h₁ : IsCEDegree d₁) (h₂ : IsCEDegree d₂) :
    IsCEDegree (d₁ ⊔ d₂) := by
  induction d₁ using Antisymmetrization.ind with | _ O₁
  induction d₂ using Antisymmetrization.ind with | _ O₂
  rw [_root_.TuringDegree.toAntisymmetrization_sup_toAntisymmetrization,
    isCEDegree_toAntisymmetrization_iff]
  exact h₁.turingJoin h₂

/-- The subtype `{d : TuringDegree // IsCEDegree d}` of computably enumerable Turing degrees forms
a join-semilattice under the inherited Turing join `⊔`. -/
instance instSemilatticeSupSubtypeIsCEDegree :
    SemilatticeSup {d : _root_.TuringDegree // IsCEDegree d} where
  sup a b := ⟨a.val ⊔ b.val, a.property.sup b.property⟩
  le_sup_left _ _ := Subtype.mk_le_mk.2 le_sup_left
  le_sup_right _ _ := Subtype.mk_le_mk.2 le_sup_right
  sup_le _ _ _ h₁ h₂ := Subtype.mk_le_mk.2 (sup_le (Subtype.mk_le_mk.1 h₁) (Subtype.mk_le_mk.1 h₂))

/-- The subtype `{d : TuringDegree // IsCEDegree d}` of computably enumerable Turing degrees is a
bounded order with bottom `0 = deg_T(∅)` and top `0' = deg_T(∅')`. -/
noncomputable instance instBoundedOrderSubtypeIsCEDegree :
    BoundedOrder {d : _root_.TuringDegree // IsCEDegree d} where
  bot := ⟨toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle, isCEDegree_empty⟩
  bot_le := by
    rintro ⟨_, hd⟩
    exact Subtype.mk_le_mk.2 hd.mem_Icc.1
  top := ⟨toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle, isCEDegree_jump_empty⟩
  le_top := by
    rintro ⟨_, hd⟩
    exact Subtype.mk_le_mk.2 hd.mem_Icc.2

end PaperLib.TuringDegree
