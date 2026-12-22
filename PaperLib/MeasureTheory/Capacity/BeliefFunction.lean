module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finitely Additive Probabilities and Dempster–Shafer Belief Functions

This module develops finitely additive real-valued valuations and probability measures on general
Boolean algebras, proves the exact Boolean inclusion–exclusion identity, and defines Dempster–Shafer
belief functions (totally monotone normalized capacities) on Boolean algebras together with their
supermodularity, superadditivity, monotonicity, filter-of-certainty, and additivity
characterizations, and the vacuous belief sharpness witness under standard Lean axioms.

## Main declarations

- `MeasureTheory.IsFinitelyAdditive`, `IsFinitelyAdditive.sup_eq_sum_of_pairwiseDisjoint`,
  `IsFinitelyAdditive.sup_add_inf`, `IsFinitelyAdditive.sup_eq_inclusionExclusion`: finitely
  additive valuations, modularity, and the Boolean inclusion–exclusion identity.
- `MeasureTheory.IsBooleanProbMeasure`,
  `MeasureTheory.isBooleanProbMeasure_iff_fin_pairwiseDisjoint`: finitely additive probability
  measures on Boolean algebras and equivalence with finite pairwise-disjoint additivity.
- `MeasureTheory.IsBeliefFunction`, `IsBeliefFunction.inclusionExclusion_le`,
  `IsBeliefFunction.sup_add_inf_ge`, `IsBeliefFunction.add_le_sup_of_disjoint`,
  `IsBeliefFunction.sum_le_sup_of_pairwiseDisjoint`, `IsBeliefFunction.mono`,
  `IsBeliefFunction.finsetInf_eq_one`: Dempster–Shafer belief functions and fundamental capacity
  properties.
- `MeasureTheory.isBooleanProbMeasure_iff_isBeliefFunction_and_isFinitelyAdditive`,
  `IsBeliefFunction.isFinitelyAdditive_iff_forall_add_compl_eq_one`: characterizations of
  finitely additive belief functions on Boolean algebras.
- `MeasureTheory.vacuousBelief`, `MeasureTheory.isBeliefFunction_vacuousBelief`,
  `MeasureTheory.not_isFinitelyAdditive_vacuousBelief`: non-vacuity and sharpness witness.

## References

* Nino Guallart, *Modal Semantics for Reasoning with Probability and Uncertainty*,
  arXiv:2404.15461 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function

namespace MeasureTheory

/-! ### Powerset and Lattice Helpers -/

private lemma inf_finset_sup {α ι : Type*} [DistribLattice α] [OrderBot α] (a : α) (s : Finset ι)
    (A : ι → α) : a ⊓ s.sup A = s.sup (fun j ↦ a ⊓ A j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j t hj ih => rw [Finset.sup_cons, Finset.sup_cons, inf_sup_left, ih]

private lemma finset_inf_inf_left {α ι : Type*} [SemilatticeInf α] [OrderTop α] (a : α)
    {J : Finset ι} (hJ : J.Nonempty) (A : ι → α) :
    J.inf (fun j ↦ a ⊓ A j) = a ⊓ J.inf A := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton j => simp
  | cons j K hj hK ih =>
    rw [Finset.inf_cons, Finset.inf_cons, ih]
    ac_rfl

private lemma powerset_singleton_erase_empty {ι : Type*} [DecidableEq ι] (i : ι) :
    ({i} : Finset ι).powerset.erase ∅ = {{i}} := by
  ext J
  simp only [Finset.mem_erase, ne_eq, Finset.mem_powerset, Finset.subset_singleton_iff,
    Finset.mem_singleton]
  exact ⟨fun ⟨h0, h⟩ ↦ h.resolve_left h0,
    fun h ↦ ⟨h.symm ▸ (Finset.singleton_nonempty i).ne_empty, Or.inr h⟩⟩

private lemma indicator_nonneg_of_nonneg {α : Type*} {s : Set α} {g : α → ℝ}
    (hg : ∀ x : α, 0 ≤ g x) (x : α) : 0 ≤ s.indicator g x := by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    exact hg x
  · rw [Set.indicator_of_notMem hx]

private lemma sum_powerset_erase_empty_insert {ι : Type*} [DecidableEq ι] {i : ι} {t : Finset ι}
    (hi : i ∉ t) (g : Finset ι → ℝ) :
    ∑ J ∈ (insert i t).powerset.erase ∅, g J =
      g {i} + (∑ J ∈ t.powerset.erase ∅, g J) + ∑ J ∈ t.powerset.erase ∅, g (insert i J) := by
  have hdisj : Disjoint t.powerset (t.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro J hJ hJi
    rcases Finset.mem_image.1 hJi with ⟨K, _, rfl⟩
    exact hi (Finset.mem_powerset.1 hJ (Finset.mem_insert_self i K))
  have herase : (insert i t).powerset.erase ∅ =
      (t.powerset.erase ∅) ∪ (t.powerset.image (insert i)) := by
    ext J
    simp only [Finset.mem_erase, ne_eq, Finset.powerset_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hJ0, hJ | ⟨K, hK, rfl⟩⟩
      · exact Or.inl ⟨hJ0, hJ⟩
      · exact Or.inr ⟨K, hK, rfl⟩
    · rintro (⟨hJ0, hJ⟩ | ⟨K, hK, rfl⟩)
      · exact ⟨hJ0, Or.inl hJ⟩
      · exact ⟨(Finset.insert_nonempty i K).ne_empty, Or.inr ⟨K, hK, rfl⟩⟩
  have hdisj' : Disjoint (t.powerset.erase ∅) (t.powerset.image (insert i)) :=
    hdisj.mono_left (Finset.erase_subset ∅ t.powerset)
  have hinj : Set.InjOn (insert i) (t.powerset : Set (Finset ι)) := by
    intro K hK L hL hKL
    have hiK : i ∉ K := fun h ↦ hi (Finset.mem_powerset.1 hK h)
    have hiL : i ∉ L := fun h ↦ hi (Finset.mem_powerset.1 hL h)
    ext x
    by_cases hx : x = i
    · subst hx; simp [hiK, hiL]
    · simpa [hx] using Finset.ext_iff.1 hKL x
  have himg : ∑ J ∈ t.powerset.image (insert i), g J =
      g {i} + ∑ J ∈ t.powerset.erase ∅, g (insert i J) := by
    rw [Finset.sum_image hinj, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset t)]
    rfl
  rw [herase, Finset.sum_union hdisj', himg]
  ring

private lemma sum_powerset_erase_empty_neg_one_pow_succ {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (hS : S.Nonempty) : ∑ J ∈ S.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) = 1 := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i =>
    rw [powerset_singleton_erase_empty, Finset.sum_singleton]
    norm_num
  | cons i t hi ht ih =>
    rw [Finset.cons_eq_insert, sum_powerset_erase_empty_insert hi, ih]
    have hneg : ∑ J ∈ t.powerset.erase ∅, (-1 : ℝ) ^ ((insert i J).card + 1) = -1 := by
      calc ∑ J ∈ t.powerset.erase ∅, (-1 : ℝ) ^ ((insert i J).card + 1)
          = ∑ J ∈ t.powerset.erase ∅, -((-1 : ℝ) ^ (J.card + 1)) := by
            refine Finset.sum_congr rfl fun J hJ ↦ ?_
            have hiJ : i ∉ J := fun h ↦ hi (Finset.mem_powerset.1 (Finset.mem_erase.1 hJ).2 h)
            rw [Finset.card_insert_of_notMem hiJ, pow_succ]
            ring
        _ = -(∑ J ∈ t.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1)) := by rw [Finset.sum_neg_distrib]
        _ = -1 := by rw [ih]
    rw [hneg]
    norm_num

private lemma fin_univ_two_eq : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by
  ext i
  rcases i with ⟨_ | _ | i, hi⟩
  · simp
  · simp
  · omega


/-! ### Finitely Additive Valuations and Exact Inclusion–Exclusion on Boolean Algebras -/

/-- A function `f : α → ℝ` on a Boolean algebra is *finitely additive* if `f ⊥ = 0` and
`f (a ⊔ b) = f a + f b` for all disjoint elements `a, b : α`. -/
def IsFinitelyAdditive {α : Type*} [BooleanAlgebra α] (f : α → ℝ) : Prop :=
  f ⊥ = 0 ∧ ∀ ⦃a b : α⦄, Disjoint a b → f (a ⊔ b) = f a + f b

/-- Definitional unfolding of `MeasureTheory.IsFinitelyAdditive`. -/
theorem isFinitelyAdditive_def {α : Type*} [BooleanAlgebra α] (f : α → ℝ) :
    IsFinitelyAdditive f ↔ f ⊥ = 0 ∧ ∀ ⦃a b : α⦄, Disjoint a b → f (a ⊔ b) = f a + f b :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsFinitelyAdditive`. -/
@[simp, grind =]
theorem isFinitelyAdditive_iff {α : Type*} [BooleanAlgebra α] {f : α → ℝ} :
    IsFinitelyAdditive f ↔ f ⊥ = 0 ∧ ∀ ⦃a b : α⦄, Disjoint a b → f (a ⊔ b) = f a + f b :=
  Iff.rfl

namespace IsFinitelyAdditive

section BooleanAlgebra

variable {α ι : Type*} [BooleanAlgebra α] {f : α → ℝ}

/-- A finitely additive valuation vanishes on `⊥`. -/
theorem map_bot (hf : IsFinitelyAdditive f) : f ⊥ = 0 := hf.1

/-- Disjoint binary additivity of a finitely additive valuation. -/
theorem map_sup_disjoint (hf : IsFinitelyAdditive f) {a b : α} (hab : Disjoint a b) :
    f (a ⊔ b) = f a + f b := hf.2 hab

/-- Finite pairwise-disjoint additivity on a Boolean algebra. -/
theorem sup_eq_sum_of_pairwiseDisjoint (hf : IsFinitelyAdditive f) {s : Finset ι} {A : ι → α}
    (hA : (s : Set ι).PairwiseDisjoint A) : f (s.sup A) = ∑ i ∈ s, f (A i) := by
  induction s using Finset.cons_induction with
  | empty => simp [hf.map_bot]
  | cons i t hi ih =>
    have ht : (t : Set ι).PairwiseDisjoint A := hA.subset (Finset.subset_cons hi)
    have hdisj : Disjoint (A i) (t.sup A) :=
      Finset.disjoint_sup_right.2 fun j hj ↦
        hA (Finset.mem_cons_self i t) (Finset.mem_cons_of_mem hj)
          (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.sup_cons, hf.map_sup_disjoint hdisj, ih ht, Finset.sum_cons]

/-- Decomposition of `f a` along an element `b` into `f (a ⊓ b) + f (a \ b)`. -/
theorem add_sdiff (hf : IsFinitelyAdditive f) (a b : α) : f (a ⊓ b) + f (a \ b) = f a :=
  (hf.map_sup_disjoint disjoint_inf_sdiff).symm.trans (congrArg f (sup_inf_sdiff a b))

/-- For any element `a`, `f a + f aᶜ = f ⊤`. -/
theorem add_compl_eq_top (hf : IsFinitelyAdditive f) (a : α) : f a + f aᶜ = f ⊤ :=
  (hf.map_sup_disjoint disjoint_compl_right).symm.trans (congrArg f sup_compl_eq_top)

/-- Modular law (`f (a ⊔ b) + f (a ⊓ b) = f a + f b`) for finitely additive valuations. -/
theorem sup_add_inf (hf : IsFinitelyAdditive f) (a b : α) :
    f (a ⊔ b) + f (a ⊓ b) = f a + f b := by
  have hsup : f (a ⊔ b) = f a + f (b \ a) := by
    conv_lhs => rw [← sup_sdiff_self_right a b]
    exact hf.map_sup_disjoint disjoint_sdiff_self_right
  have hb : f (a ⊓ b) + f (b \ a) = f b := by
    simpa only [inf_comm] using hf.add_sdiff b a
  linarith

/-- Every nonnegative finitely additive valuation on a Boolean algebra is monotone. -/
theorem mono_of_nonneg (hf : IsFinitelyAdditive f) (hnn : ∀ x : α, 0 ≤ f x) : Monotone f := by
  intro a b hab
  have hb : f b = f a + f (b \ a) := by
    conv_lhs => rw [← sup_sdiff_cancel_right hab]
    exact hf.map_sup_disjoint disjoint_sdiff_self_right
  linarith [hnn (b \ a)]

end BooleanAlgebra

/-- **Boolean inclusion–exclusion identity**: for any nonempty finite family `A : ι → α` in a
Boolean algebra and any finitely additive valuation `f : α → ℝ`, `f (s.sup A)` equals the
alternating sum over nonempty subsets `J ⊆ s` of `(-1) ^ (J.card + 1) * f (J.inf A)`. -/
theorem sup_eq_inclusionExclusion {α ι : Type*} [BooleanAlgebra α] [DecidableEq ι] {f : α → ℝ}
    (hf : IsFinitelyAdditive f) {s : Finset ι} (hs : s.Nonempty) (A : ι → α) :
    f (s.sup A) = ∑ J ∈ s.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) * f (J.inf A) := by
  induction hs using Finset.Nonempty.cons_induction generalizing A with
  | singleton i =>
    rw [powerset_singleton_erase_empty, Finset.sum_singleton]
    simp
  | cons i t hi ht ih =>
    have hmod := hf.sup_add_inf (A i) (t.sup A)
    have hinf_sup : A i ⊓ t.sup A = t.sup (fun j ↦ A i ⊓ A j) := inf_finset_sup (A i) t A
    rw [Finset.sup_cons]
    rw [Finset.cons_eq_insert, sum_powerset_erase_empty_insert hi]
    have h1 : (-1 : ℝ) ^ (({i} : Finset ι).card + 1) * f (({i} : Finset ι).inf A) = f (A i) := by
      simp
    have h2 : ∑ J ∈ t.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) * f (J.inf A) = f (t.sup A) :=
      (ih A).symm
    have h3 : ∑ J ∈ t.powerset.erase ∅,
        (-1 : ℝ) ^ ((insert i J).card + 1) * f ((insert i J).inf A) = -f (A i ⊓ t.sup A) := by
      rw [hinf_sup, ih (fun j ↦ A i ⊓ A j), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hJne : J.Nonempty := Finset.ne_empty_iff_nonempty.1 (Finset.mem_erase.1 hJ).1
      have hiJ : i ∉ J := fun h ↦ hi (Finset.mem_powerset.1 (Finset.mem_erase.1 hJ).2 h)
      rw [Finset.card_insert_of_notMem hiJ, Finset.inf_insert,
        ← finset_inf_inf_left (A i) hJne A, pow_succ]
      ring
    linarith

end IsFinitelyAdditive

/-! ### Finitely Additive Probability Measures on Boolean Algebras -/

/-- A function `f : α → ℝ` on a Boolean algebra is a *finitely additive probability measure* if
it is nonnegative, normalized by `f ⊤ = 1`, and finitely additive. -/
def IsBooleanProbMeasure {α : Type*} [BooleanAlgebra α] (f : α → ℝ) : Prop :=
  (∀ a : α, 0 ≤ f a) ∧ f ⊤ = 1 ∧ IsFinitelyAdditive f

/-- Definitional unfolding of `MeasureTheory.IsBooleanProbMeasure`. -/
theorem isBooleanProbMeasure_def {α : Type*} [BooleanAlgebra α] (f : α → ℝ) :
    IsBooleanProbMeasure f ↔ (∀ a : α, 0 ≤ f a) ∧ f ⊤ = 1 ∧ IsFinitelyAdditive f :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsBooleanProbMeasure`. -/
@[simp, grind =]
theorem isBooleanProbMeasure_iff {α : Type*} [BooleanAlgebra α] {f : α → ℝ} :
    IsBooleanProbMeasure f ↔ (∀ a : α, 0 ≤ f a) ∧ f ⊤ = 1 ∧ IsFinitelyAdditive f :=
  Iff.rfl

namespace IsBooleanProbMeasure

variable {α : Type*} [BooleanAlgebra α] {f : α → ℝ}

/-- Nonnegativity of a Boolean probability measure. -/
theorem nonneg (hf : IsBooleanProbMeasure f) (a : α) : 0 ≤ f a := hf.1 a

/-- Normalization `f ⊤ = 1` of a Boolean probability measure. -/
theorem map_top (hf : IsBooleanProbMeasure f) : f ⊤ = 1 := hf.2.1

/-- Finite additivity extracted from `MeasureTheory.IsBooleanProbMeasure`. -/
theorem isFinitelyAdditive (hf : IsBooleanProbMeasure f) : IsFinitelyAdditive f := hf.2.2

/-- A Boolean probability measure assigns `0` to `⊥`. -/
theorem map_bot (hf : IsBooleanProbMeasure f) : f ⊥ = 0 := hf.isFinitelyAdditive.map_bot

/-- Monotonicity of a Boolean probability measure. -/
theorem mono (hf : IsBooleanProbMeasure f) : Monotone f :=
  hf.isFinitelyAdditive.mono_of_nonneg hf.nonneg

/-- Every value of a Boolean probability measure is at most `1`. -/
theorem apply_le_one (hf : IsBooleanProbMeasure f) (a : α) : f a ≤ 1 :=
  (hf.mono le_top).trans_eq hf.map_top

/-- Every value of a Boolean probability measure lies in `Set.Icc 0 1`. -/
theorem mem_Icc (hf : IsBooleanProbMeasure f) (a : α) : f a ∈ Set.Icc 0 1 :=
  ⟨hf.nonneg a, hf.apply_le_one a⟩

/-- Complement law `f a + f aᶜ = 1` for a Boolean probability measure. -/
theorem add_compl_eq_one (hf : IsBooleanProbMeasure f) (a : α) : f a + f aᶜ = 1 :=
  (hf.isFinitelyAdditive.add_compl_eq_top a).trans hf.map_top

end IsBooleanProbMeasure

/-- Characterization of `MeasureTheory.IsBooleanProbMeasure` via finite `Fin n`-indexed
pairwise-disjoint additivity (where `f ⊥ = 0` follows automatically at `n = 0`). -/
theorem isBooleanProbMeasure_iff_fin_pairwiseDisjoint {α : Type*} [BooleanAlgebra α]
    {f : α → ℝ} :
    IsBooleanProbMeasure f ↔ (∀ a : α, 0 ≤ f a) ∧ f ⊤ = 1 ∧
      ∀ (n : ℕ) (A : Fin n → α), Pairwise (Disjoint on A) →
        f (Finset.univ.sup A) = ∑ i : Fin n, f (A i) := by
  refine ⟨fun hf ↦ ⟨hf.nonneg, hf.map_top, fun n A hA ↦
    hf.isFinitelyAdditive.sup_eq_sum_of_pairwiseDisjoint fun i _ j _ hij ↦ hA hij⟩, ?_⟩
  rintro ⟨hnn, htop, hfin⟩
  refine ⟨hnn, htop, ?_, fun a b hab ↦ ?_⟩
  · simpa using hfin 0 Fin.elim0 fun i ↦ i.elim0
  · have hpair : Pairwise (Disjoint on ![a, b]) := by
      intro i j hij
      rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
      · exact absurd rfl hij
      · exact hab
      · omega
      · exact hab.symm
      · exact absurd rfl hij
      · omega
      · omega
      · omega
      · omega
    have h2 := hfin 2 ![a, b] hpair
    rw [fin_univ_two_eq, Finset.sup_insert, Finset.sup_singleton,
      Finset.sum_insert (by simp), Finset.sum_singleton] at h2
    simpa using h2

/-! ### Dempster–Shafer Belief Functions on Boolean Algebras -/

/-- A function `f : α → ℝ` on a Boolean algebra is a *Dempster–Shafer belief function* (or totally
monotone normalized capacity) if `f ⊤ = 1`, `f ⊥ = 0`, `f` is nonnegative, and `f` satisfies the
inclusion–exclusion superadditivity inequality of every positive finite order `n`. -/
def IsBeliefFunction {α : Type*} [BooleanAlgebra α] (f : α → ℝ) : Prop :=
  f ⊤ = 1 ∧ f ⊥ = 0 ∧ (∀ a : α, 0 ≤ f a) ∧
    ∀ ⦃n : ℕ⦄, 0 < n → ∀ A : Fin n → α,
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        (-1 : ℝ) ^ (J.card + 1) * f (J.inf A) ≤ f (Finset.univ.sup A)

/-- Definitional unfolding of `MeasureTheory.IsBeliefFunction`. -/
theorem isBeliefFunction_def {α : Type*} [BooleanAlgebra α] (f : α → ℝ) :
    IsBeliefFunction f ↔ f ⊤ = 1 ∧ f ⊥ = 0 ∧ (∀ a : α, 0 ≤ f a) ∧
      ∀ ⦃n : ℕ⦄, 0 < n → ∀ A : Fin n → α,
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
          (-1 : ℝ) ^ (J.card + 1) * f (J.inf A) ≤ f (Finset.univ.sup A) :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsBeliefFunction`. -/
@[simp, grind =]
theorem isBeliefFunction_iff {α : Type*} [BooleanAlgebra α] {f : α → ℝ} :
    IsBeliefFunction f ↔ f ⊤ = 1 ∧ f ⊥ = 0 ∧ (∀ a : α, 0 ≤ f a) ∧
      ∀ ⦃n : ℕ⦄, 0 < n → ∀ A : Fin n → α,
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
          (-1 : ℝ) ^ (J.card + 1) * f (J.inf A) ≤ f (Finset.univ.sup A) :=
  Iff.rfl

namespace IsBeliefFunction

section BooleanAlgebra

variable {α ι : Type*} [BooleanAlgebra α] {f : α → ℝ}

/-- Normalization `f ⊤ = 1` of a belief function. -/
theorem map_top (hf : IsBeliefFunction f) : f ⊤ = 1 := hf.1

/-- Normalization `f ⊥ = 0` of a belief function. -/
theorem map_bot (hf : IsBeliefFunction f) : f ⊥ = 0 := hf.2.1

/-- Nonnegativity of a belief function. -/
theorem nonneg (hf : IsBeliefFunction f) (a : α) : 0 ≤ f a := hf.2.2.1 a

end BooleanAlgebra

/-- Inclusion–exclusion superadditivity on an arbitrary nonempty `Finset ι`, transported from
`Fin s.card` via `Finset.equivFin`. -/
theorem inclusionExclusion_le {α ι : Type*} [BooleanAlgebra α] [DecidableEq ι] {f : α → ℝ}
    (hf : IsBeliefFunction f) {s : Finset ι} (hs : s.Nonempty) (A : ι → α) :
    ∑ J ∈ s.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) * f (J.inf A) ≤ f (s.sup A) := by
  let e : ↥s ≃ Fin s.card := s.equivFin
  let φ : Fin s.card ↪ ι := ⟨fun k ↦ (e.symm k : ι), Subtype.val_injective.comp e.symm.injective⟩
  have hmain := hf.2.2.2 (Finset.card_pos.2 hs) (A ∘ φ)
  have hsup : (Finset.univ : Finset (Fin s.card)).sup (A ∘ φ) = s.sup A := by
    refine le_antisymm (Finset.sup_le fun k _ ↦ Finset.le_sup (f := A) (e.symm k).property)
      (Finset.sup_le fun x hx ↦ ?_)
    have hmem : e ⟨x, hx⟩ ∈ (Finset.univ : Finset (Fin s.card)) := Finset.mem_univ _
    simpa [φ] using Finset.le_sup (f := A ∘ φ) hmem
  have hsum : ∑ K ∈ (Finset.univ : Finset (Fin s.card)).powerset.erase ∅,
      (-1 : ℝ) ^ (K.card + 1) * f (K.inf (A ∘ φ)) =
      ∑ J ∈ s.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) * f (J.inf A) := by
    refine Finset.sum_bij (fun K _ ↦ K.map φ) ?_ ?_ ?_ ?_
    · intro K hK
      have hKne : K ≠ ∅ := (Finset.mem_erase.1 hK).1
      refine Finset.mem_erase.2 ⟨by simpa using hKne, Finset.mem_powerset.2 fun x hx ↦ ?_⟩
      rcases Finset.mem_map.1 hx with ⟨k, _, rfl⟩
      exact (e.symm k).property
    · intro K₁ _ K₂ _ h12
      exact Finset.map_inj.1 h12
    · intro J hJ
      have hJne : J ≠ ∅ := (Finset.mem_erase.1 hJ).1
      have hJs : J ⊆ s := Finset.mem_powerset.1 (Finset.mem_erase.1 hJ).2
      let K : Finset (Fin s.card) := Finset.univ.filter fun k ↦ φ k ∈ J
      have hKmap : K.map φ = J := by
        ext x
        simp only [K, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rintro ⟨k, hk, rfl⟩; exact hk, fun hxJ ↦ ⟨e ⟨x, hJs hxJ⟩, ?_, ?_⟩⟩
        · simpa [φ] using hxJ
        · simp [φ]
      refine ⟨K, Finset.mem_erase.2 ⟨?_, Finset.mem_powerset.2 (Finset.subset_univ K)⟩, hKmap⟩
      intro hK0
      rw [hK0, Finset.map_empty] at hKmap
      exact hJne hKmap.symm
    · intro K _
      simp
  rwa [hsum, hsup] at hmain

section BooleanAlgebra

variable {α ι : Type*} [BooleanAlgebra α] {f : α → ℝ}

/-- Supermodularity (2-monotonicity) of a belief function:
`f a + f b ≤ f (a ⊔ b) + f (a ⊓ b)`. -/
theorem sup_add_inf_ge (hf : IsBeliefFunction f) (a b : α) :
    f a + f b ≤ f (a ⊔ b) + f (a ⊓ b) := by
  have h2 := hf.2.2.2 (by omega : 0 < 2) ![a, b]
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by simp
  rw [fin_univ_two_eq, sum_powerset_erase_empty_insert h01] at h2
  have hsup : Finset.sup (insert (0 : Fin 2) {1}) ![a, b] = a ⊔ b := by
    rw [Finset.sup_insert, Finset.sup_singleton]
    rfl
  have hs0 : (-1 : ℝ) ^ (({0} : Finset (Fin 2)).card + 1) *
      f (({0} : Finset (Fin 2)).inf ![a, b]) = f a := by simp
  have hs1 : ∑ J ∈ ({1} : Finset (Fin 2)).powerset.erase ∅,
      (-1 : ℝ) ^ (J.card + 1) * f (J.inf ![a, b]) = f b := by
    rw [powerset_singleton_erase_empty, Finset.sum_singleton]
    simp
  have hs01 : ∑ J ∈ ({1} : Finset (Fin 2)).powerset.erase ∅,
      (-1 : ℝ) ^ ((insert (0 : Fin 2) J).card + 1) * f ((insert (0 : Fin 2) J).inf ![a, b]) =
      -f (a ⊓ b) := by
    rw [powerset_singleton_erase_empty, Finset.sum_singleton, Finset.card_insert_of_notMem h01,
      Finset.inf_insert, Finset.inf_singleton]
    change (-1 : ℝ) ^ (1 + 1 + 1) * f (a ⊓ b) = -f (a ⊓ b)
    ring
  rw [hsup, hs0, hs1, hs01] at h2
  linarith

/-- Binary disjoint superadditivity of a belief function: if `Disjoint a b`, then
`f a + f b ≤ f (a ⊔ b)`. -/
theorem add_le_sup_of_disjoint (hf : IsBeliefFunction f) {a b : α} (hab : Disjoint a b) :
    f a + f b ≤ f (a ⊔ b) := by
  have h := hf.sup_add_inf_ge a b
  rw [hab.eq_bot, hf.map_bot, add_zero] at h
  exact h

/-- Finite pairwise-disjoint superadditivity of a belief function. -/
theorem sum_le_sup_of_pairwiseDisjoint (hf : IsBeliefFunction f) {s : Finset ι} {A : ι → α}
    (hA : (s : Set ι).PairwiseDisjoint A) : ∑ i ∈ s, f (A i) ≤ f (s.sup A) := by
  induction s using Finset.cons_induction with
  | empty => simp [hf.map_bot]
  | cons i t hi ih =>
    have ht : (t : Set ι).PairwiseDisjoint A := hA.subset (Finset.subset_cons hi)
    have hdisj : Disjoint (A i) (t.sup A) :=
      Finset.disjoint_sup_right.2 fun j hj ↦
        hA (Finset.mem_cons_self i t) (Finset.mem_cons_of_mem hj)
          (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.sum_cons, Finset.sup_cons]
    linarith [ih ht, hf.add_le_sup_of_disjoint hdisj]

/-- Every belief function on a Boolean algebra is monotone. -/
theorem mono (hf : IsBeliefFunction f) : Monotone f := by
  intro a b hab
  have h := hf.add_le_sup_of_disjoint (a := a) (b := b \ a) disjoint_sdiff_self_right
  rw [sup_sdiff_cancel_right hab] at h
  linarith [hf.nonneg (b \ a)]

/-- Every value of a belief function is at most `1`. -/
theorem apply_le_one (hf : IsBeliefFunction f) (a : α) : f a ≤ 1 :=
  (hf.mono le_top).trans_eq hf.map_top

/-- Every value of a belief function lies in `Set.Icc 0 1`. -/
theorem mem_Icc (hf : IsBeliefFunction f) (a : α) : f a ∈ Set.Icc 0 1 :=
  ⟨hf.nonneg a, hf.apply_le_one a⟩

/-- Complement sub-normalization `f a + f aᶜ ≤ 1` for a belief function. -/
theorem add_compl_le_one (hf : IsBeliefFunction f) (a : α) : f a + f aᶜ ≤ 1 := by
  simpa [sup_compl_eq_top, hf.map_top] using hf.add_le_sup_of_disjoint (a := a) (b := aᶜ)
    disjoint_compl_right

/-- If `f a = 1` for a belief function `f`, then `f aᶜ = 0`. -/
theorem compl_eq_zero_of_eq_one (hf : IsBeliefFunction f) {a : α} (ha : f a = 1) : f aᶜ = 0 := by
  linarith [hf.add_compl_le_one a, hf.nonneg aᶜ]

/-- The level-`1` set `{a : α | f a = 1}` of a belief function is closed under binary meets. -/
theorem inf_eq_one (hf : IsBeliefFunction f) {a b : α} (ha : f a = 1) (hb : f b = 1) :
    f (a ⊓ b) = 1 := by
  linarith [hf.sup_add_inf_ge a b, hf.apply_le_one (a ⊔ b), hf.apply_le_one (a ⊓ b)]

/-- The level-`1` set `{a : α | f a = 1}` of a belief function is closed under finite meets. -/
theorem finsetInf_eq_one (hf : IsBeliefFunction f) {s : Finset ι} {A : ι → α}
    (hA : ∀ i ∈ s, f (A i) = 1) : f (s.inf A) = 1 := by
  induction s using Finset.cons_induction with
  | empty => exact hf.map_top
  | cons i t hi ih =>
    rw [Finset.inf_cons]
    exact hf.inf_eq_one (hA i (Finset.mem_cons_self i t))
      (ih fun j hj ↦ hA j (Finset.mem_cons_of_mem hj))

/-- A belief function on a Boolean algebra is finitely additive if and only if every element
satisfies `f a + f aᶜ = 1`. -/
theorem isFinitelyAdditive_iff_forall_add_compl_eq_one (hf : IsBeliefFunction f) :
    IsFinitelyAdditive f ↔ ∀ a : α, f a + f aᶜ = 1 := by
  refine ⟨fun hadd a ↦ (hadd.add_compl_eq_top a).trans hf.map_top, fun hcompl ↦ ?_⟩
  refine ⟨hf.map_bot, fun a b hab ↦ le_antisymm ?_ (hf.add_le_sup_of_disjoint hab)⟩
  have h2 := hf.sup_add_inf_ge aᶜ bᶜ
  have hsup_compl : aᶜ ⊔ bᶜ = ⊤ := by
    rw [← compl_inf, hab.eq_bot, compl_bot]
  rw [hsup_compl, hf.map_top, ← compl_sup] at h2
  linarith [hcompl a, hcompl b, hcompl (a ⊔ b)]

end BooleanAlgebra

end IsBeliefFunction

/-- A function on a Boolean algebra is a finitely additive probability measure if and only if it
is a finitely additive Dempster–Shafer belief function. -/
theorem isBooleanProbMeasure_iff_isBeliefFunction_and_isFinitelyAdditive {α : Type*}
    [BooleanAlgebra α] {f : α → ℝ} :
    IsBooleanProbMeasure f ↔ IsBeliefFunction f ∧ IsFinitelyAdditive f := by
  refine ⟨fun hf ↦ ⟨⟨hf.map_top, hf.map_bot, hf.nonneg, fun n hn A ↦ ?_⟩, hf.isFinitelyAdditive⟩,
    fun ⟨hbel, hadd⟩ ↦ ⟨hbel.nonneg, hbel.map_top, hadd⟩⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact (hf.isFinitelyAdditive.sup_eq_inclusionExclusion hne A).symm.le


/-! ### Non-Vacuity and Sharpness Witness: Vacuous Belief Function -/

/-- The vacuous Dempster–Shafer belief function on `W`, assigning belief `1` to `Set.univ` and `0`
to every proper subset of `W`. -/
noncomputable def vacuousBelief (W : Type*) (X : Set W) : ℝ :=
  Set.indicator {Set.univ} (fun _ ↦ 1) X

/-- Definitional unfolding of `MeasureTheory.vacuousBelief`. -/
theorem vacuousBelief_def (W : Type*) (X : Set W) :
    vacuousBelief W X = Set.indicator {Set.univ} (fun _ ↦ 1) X :=
  rfl

/-- Conditional `if`-expression form of `MeasureTheory.vacuousBelief`. -/
theorem vacuousBelief_eq_ite (W : Type*) [DecidablePred (· = (Set.univ : Set W))] (X : Set W) :
    vacuousBelief W X = if X = Set.univ then 1 else 0 := by
  simp [vacuousBelief_def, Set.indicator_apply]

@[simp, grind =]
theorem vacuousBelief_univ (W : Type*) : vacuousBelief W Set.univ = 1 := by
  simp [vacuousBelief_def]

/-- `MeasureTheory.vacuousBelief` vanishes on every proper subset `X ≠ Set.univ`. -/
theorem vacuousBelief_of_ne_univ {W : Type*} {X : Set W} (hX : X ≠ Set.univ) :
    vacuousBelief W X = 0 := by
  simp [vacuousBelief_def, hX]

@[simp, grind =]
theorem vacuousBelief_empty (W : Type*) [Nonempty W] : vacuousBelief W ∅ = 0 :=
  vacuousBelief_of_ne_univ Set.empty_ne_univ

/-- On any nonempty frame `W`, `MeasureTheory.vacuousBelief W` is a Dempster–Shafer belief
function. -/
theorem isBeliefFunction_vacuousBelief {W : Type*} [Nonempty W] :
    IsBeliefFunction (vacuousBelief W) := by
  classical
  refine ⟨vacuousBelief_univ W, vacuousBelief_empty W, fun X ↦ ?_, fun n _ A ↦ ?_⟩
  · rw [vacuousBelief_def]
    exact indicator_nonneg_of_nonneg (fun _ ↦ zero_le_one) X
  · let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ A i = Set.univ
    have hsub : ∀ J : Finset (Fin n), J.inf A = Set.univ ↔ J ⊆ S := by
      intro J
      rw [← Set.univ_subset_iff]
      change (⊤ : Set W) ≤ J.inf A ↔ J ⊆ S
      rw [Finset.le_inf_iff]
      simp [S, Finset.subset_iff, Set.univ_subset_iff]
    have hsum : ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        (-1 : ℝ) ^ (J.card + 1) * vacuousBelief W (J.inf A) =
        ∑ J ∈ S.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) := by
      have hsub_pow : S.powerset.erase ∅ ⊆ (Finset.univ : Finset (Fin n)).powerset.erase ∅ :=
        Finset.erase_subset_erase ∅ (Finset.powerset_mono.2 (Finset.subset_univ S))
      rw [← Finset.sum_subset hsub_pow]
      · refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hJu : J.inf A = Set.univ :=
          (hsub J).2 (Finset.mem_powerset.1 (Finset.mem_erase.1 hJ).2)
        rw [hJu, vacuousBelief_univ, mul_one]
      · intro J hJu hJS
        have hne : J ≠ ∅ := (Finset.mem_erase.1 hJu).1
        have hnot : J.inf A ≠ Set.univ := fun hEq ↦
          hJS (Finset.mem_erase.2 ⟨hne, Finset.mem_powerset.2 ((hsub J).1 hEq)⟩)
        rw [vacuousBelief_of_ne_univ hnot, mul_zero]
    rw [hsum]
    rcases S.eq_empty_or_nonempty with hS0 | hSne
    · rw [hS0]
      simp only [Finset.powerset_empty, Finset.erase_singleton, Finset.sum_empty]
      rw [vacuousBelief_def]
      exact indicator_nonneg_of_nonneg (fun _ ↦ zero_le_one) _
    · rw [sum_powerset_erase_empty_neg_one_pow_succ hSne]
      rcases hSne with ⟨i₀, hi₀⟩
      have hAi₀ : A i₀ = Set.univ := (Finset.mem_filter.1 hi₀).2
      have hsup : Finset.univ.sup A = Set.univ :=
        Set.univ_subset_iff.1 (hAi₀ ▸ Finset.le_sup (f := A) (Finset.mem_univ i₀))
      rw [hsup, vacuousBelief_univ]

/-- On any nontrivial frame `W` (with at least two distinct elements), `vacuousBelief W` is *not*
finitely additive, witnessing that `MeasureTheory.IsBooleanProbMeasure` is a strict subpredicate
of `MeasureTheory.IsBeliefFunction`. -/
theorem not_isFinitelyAdditive_vacuousBelief {W : Type*} [Nontrivial W] :
    ¬ IsFinitelyAdditive (vacuousBelief W) := by
  intro hf
  obtain ⟨x, y, hxy⟩ := exists_pair_ne W
  have hx_ne : ({x} : Set W) ≠ Set.univ := fun h ↦
    hxy.symm (Set.mem_singleton_iff.1 (h ▸ Set.mem_univ y))
  have hxc_ne : ({x} : Set W)ᶜ ≠ Set.univ := fun h ↦
    (h ▸ Set.mem_univ x : x ∈ ({x} : Set W)ᶜ) (Set.mem_singleton x)
  have hcompl := hf.add_compl_eq_top ({x} : Set W)
  change vacuousBelief W {x} + vacuousBelief W ({x} : Set W)ᶜ = vacuousBelief W Set.univ at hcompl
  rw [vacuousBelief_of_ne_univ hx_ne, vacuousBelief_of_ne_univ hxc_ne, vacuousBelief_univ] at hcompl
  norm_num at hcompl


end MeasureTheory
