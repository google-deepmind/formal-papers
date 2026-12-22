module

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Higher-Fold Ordered Representation Functions and Generating Power Series

This module develops reusable additive-combinatorial infrastructure on `Set ℕ` for ordered
`h`-fold representation functions `Set.orderedRep` and indicator generating power series
`Set.genSeries`:

1. **Ordered `h`-fold representation functions (`Set.orderedRep`)**:
   `A.orderedRep h n = #{f : Fin h → ℕ | (∀ i, f i ∈ A) ∧ ∑ i, f i = n}`, finset-filter formula,
   exact evaluations at `h = 0, 1`, identification at `h = 2` with `Set.sumRepCount A A n`,
   evaluations at `n = 0`, monotonicity under subset inclusion, and vanishing on `∅` for `h ≠ 0`.
2. **Convolution and first-difference identities**:
   multiplicative splitting `orderedRep A (p + q) n` as a convolution, bridge to
   `TauCeti.cauchyConv`, first-difference convolution formula `orderedRep_add_succ_sub`,
   lower bound `orderedRep_add_succ_sub_ge`, and preservation of strict monotonicity
   `orderedRep_strictMono_add` when `0 ∈ A`.
3. **Generating power series (`Set.genSeries`) and complement three-fold bounds**:
   indicator formal power series `A.genSeries R`, `h`-th power coefficient identity
   `coeff_genSeries_pow`, evaluation on `∅` and `Set.univ`, complement relation
   `genSeries_add_compl` and `genSeries_compl_eq`, the cubic `(1 - X) * (Eᶜ).genSeries ℤ ^ 3`
   identity, exact three-fold complement difference formula `orderedRep_compl_three_succ_sub`,
   counting upper bound `orderedRep_three_le_natCount_sq`, and quadratic lower bound
   `orderedRep_compl_three_succ_sub_ge`.
4. **Full-set counts, binomial bounds, and cofinite monotonicity**:
   exact stars-and-bars formula `orderedRep_univ`, Pascal difference `orderedRep_univ_succ_sub`,
   partial-sum identity `sum_orderedRep_univ`, universal binomial upper bounds
   `sum_orderedRep_le_choose` and `orderedRep_succ_le_choose`, counting lower bound
   `pow_natCount_le_sum_orderedRep`, and exact cofinite two-fold count
   `orderedRep_two_eq_of_cofinite` yielding eventual strict monotonicity.
5. **Non-vacuity and sharpness witnesses**:
   concrete computation and strict monotonicity on `Set.univ` (`orderedRep_univ_three_witness`),
   together with parity counterexamples on `{n : ℕ | Even n}`
   (`not_strictMono_orderedRep_even_two`, `not_strictMono_orderedRep_even_three`).

## Main declarations

- `Set.orderedRep`, `Set.orderedRep_def`, `Set.orderedRep_eq_card_filter`, `Set.orderedRep_zero`,
  `Set.orderedRep_one`, `Set.orderedRep_two_eq_sumRepCount`, `Set.orderedRep_zero_right`,
  `Set.orderedRep_zero_of_zero_mem`, `Set.orderedRep_mono`, `Set.orderedRep_empty`:
  ordered `h`-fold representation function and basic API.
- `Set.orderedRep_add`, `Set.orderedRep_add_eq_cauchyConv`, `Set.orderedRep_add_succ_sub`,
  `Set.orderedRep_strictMono_add`, `Set.orderedRep_add_succ_sub_ge`:
  convolution identities, difference formula, and strict-monotonicity preservation.
- `Set.genSeries`, `Set.genSeries_def`, `Set.genSeries_eq_mk_ite`, `Set.coeff_genSeries`,
  `Set.coeff_genSeries_pow`, `Set.genSeries_empty`, `Set.genSeries_univ`,
  `Set.one_sub_X_mul_genSeries_univ`, `Set.genSeries_add_compl`, `Set.genSeries_compl_eq`,
  `Set.one_sub_X_mul_genSeries_compl_cube`, `Set.orderedRep_compl_three_succ_sub`,
  `Set.orderedRep_succ_le_natCount_pow`, `Set.orderedRep_three_le_natCount_sq`,
  `Set.orderedRep_compl_three_succ_sub_ge`:
  generating power series and complement three-fold difference identities and bounds.
- `Set.orderedRep_univ`, `Set.orderedRep_univ_succ_sub`, `Set.sum_orderedRep_univ`,
  `Set.sum_orderedRep_le_choose`, `Set.orderedRep_succ_le_choose`,
  `Set.pow_natCount_le_sum_orderedRep`, `Set.orderedRep_two_eq_of_cofinite`,
  `Set.strictMono_eventually_orderedRep_two_of_cofinite`:
  full-`ℕ` counts, binomial upper/lower bounds, and cofinite two-fold monotonicity.
- `Set.orderedRep_univ_three_witness`, `Set.not_strictMono_orderedRep_even_two`,
  `Set.not_strictMono_orderedRep_even_three`:
  non-vacuity and sharpness witnesses.

## References

* Csaba Sándor, Quan-Hui Yang, *On the Monotonicity of Higher-Fold Representation Functions*,
  arXiv:2606.28849 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Set

/-! ### 1. Ordered `h`-fold representation function -/

section OrderedRepBasic

/-- Number of ordered `h`-tuples `(f 0, ..., f (h - 1))` with entries in `A ⊆ ℕ` whose sum
equals `n`. -/
noncomputable def orderedRep (A : Set ℕ) (h n : ℕ) : ℕ :=
  {f : Fin h → ℕ | (∀ i, f i ∈ A) ∧ (∑ i, f i = n)}.ncard

/-- Definitional unfolding of `Set.orderedRep`. -/
theorem orderedRep_def (A : Set ℕ) (h n : ℕ) :
    orderedRep A h n = {f : Fin h → ℕ | (∀ i, f i ∈ A) ∧ (∑ i, f i = n)}.ncard := rfl

private lemma finite_orderedRepSet (A : Set ℕ) (h n : ℕ) :
    {f : Fin h → ℕ | (∀ i, f i ∈ A) ∧ (∑ i, f i = n)}.Finite := by
  refine (Fintype.piFinset fun _ : Fin h ↦ Finset.Iic n).finite_toSet.subset ?_
  intro f ⟨_, hsum⟩
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Iic]
  intro i
  exact hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Finset-filter formula for `Set.orderedRep`. -/
theorem orderedRep_eq_card_filter (A : Set ℕ) (h n : ℕ) [DecidablePred (· ∈ A)] :
    orderedRep A h n =
      ((Fintype.piFinset fun _ : Fin h ↦ (Finset.Iic n).filter (· ∈ A)).filter
        fun f ↦ ∑ i, f i = n).card := by
  rw [orderedRep_def, ← Set.ncard_coe_finset]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Iic]
  refine ⟨fun ⟨hA, hsum⟩ ↦ ⟨fun i ↦ ⟨?_, hA i⟩, hsum⟩, fun ⟨hfi, hsum⟩ ↦ ⟨fun i ↦ (hfi i).2, hsum⟩⟩
  exact hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Evaluation of `orderedRep` at `h = 0`: the empty tuple represents only `0`. -/
@[simp, grind =]
theorem orderedRep_zero (A : Set ℕ) (n : ℕ) :
    orderedRep A 0 n = if n = 0 then 1 else 0 := by
  rw [orderedRep_def]
  by_cases hn : n = 0
  · subst hn
    have huniv : {f : Fin 0 → ℕ | (∀ i, f i ∈ A) ∧ (∑ i, f i = 0)} = {Fin.elim0} := by
      ext f
      simp [Subsingleton.elim f Fin.elim0]
    rw [huniv, Set.ncard_singleton]
    simp
  · have hempty : {f : Fin 0 → ℕ | (∀ i, f i ∈ A) ∧ (∑ i, f i = n)} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hsum
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      exact hn hsum.symm
    rw [hempty, Set.ncard_empty]
    simp [hn]

/-- Evaluation of `orderedRep` at `h = 1`: `orderedRep A 1 n` is the indicator of `n ∈ A`. -/
@[simp, grind =]
theorem orderedRep_one (A : Set ℕ) (n : ℕ) [Decidable (n ∈ A)] :
    orderedRep A 1 n = if n ∈ A then 1 else 0 := by
  rw [orderedRep_def]
  by_cases hn : n ∈ A
  · have hsing : {f : Fin 1 → ℕ | (∀ i, f i ∈ A) ∧ (∑ i, f i = n)} = {fun _ ↦ n} := by
      ext f
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Fin.sum_univ_one, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hf0⟩ ↦ funext fun i ↦ by fin_cases i; exact hf0, ?_⟩
      rintro rfl
      exact ⟨hn, rfl⟩
    rw [hsing, Set.ncard_singleton]
    simp [hn]
  · have hempty : {f : Fin 1 → ℕ | (∀ i, f i ∈ A) ∧ (∑ i, f i = n)} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_one, Fin.sum_univ_one,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hf0 hsum
      exact hn (hsum ▸ hf0)
    rw [hempty, Set.ncard_empty]
    simp [hn]

/-- Identification of `orderedRep A 2 n` with `A.sumRepCount A n`. -/
theorem orderedRep_two_eq_sumRepCount (A : Set ℕ) (n : ℕ) :
    orderedRep A 2 n = A.sumRepCount A n := by
  rw [orderedRep_def, sumRepCount_def]
  refine Set.ncard_congr (fun f _ ↦ (f 0, f 1)) ?_ ?_ ?_
  · rintro f ⟨hfA, hfsum⟩
    refine ⟨hfA 0, hfA 1, ?_⟩
    simpa [Fin.sum_univ_two] using hfsum
  · intro f₁ f₂ _ _ h
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    refine ⟨![a, b], ⟨fun i ↦ ?_, ?_⟩, rfl⟩
    · fin_cases i
      · exact ha
      · exact hb
    · simpa [Fin.sum_univ_two] using hab

/-- Evaluation of `orderedRep` at `n = 0`: `orderedRep A h 0 = 1` iff `h = 0` or `0 ∈ A`. -/
theorem orderedRep_zero_right (A : Set ℕ) (h : ℕ) [Decidable (0 ∈ A)] :
    orderedRep A h 0 = if h = 0 ∨ 0 ∈ A then 1 else 0 := by
  by_cases hh : h = 0
  · subst hh
    simp
  · by_cases h0 : 0 ∈ A
    · have hsing : {f : Fin h → ℕ | (∀ i, f i ∈ A) ∧ (∑ i, f i = 0)} = {fun _ ↦ 0} := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨_, hfsum⟩ ↦ funext fun i ↦ ?_, ?_⟩
        · have hle : f i ≤ ∑ j, f j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
        · rintro rfl
          exact ⟨fun _ ↦ h0, by simp⟩
      rw [orderedRep_def, hsing, Set.ncard_singleton]
      simp [hh, h0]
    · have hempty : {f : Fin h → ℕ | (∀ i, f i ∈ A) ∧ (∑ i, f i = 0)} = ∅ := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hfA hfsum
        let i₀ : Fin h := ⟨0, Nat.pos_of_ne_zero hh⟩
        have hle : f i₀ ≤ ∑ j, f j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
        have hfz : f i₀ = 0 := by omega
        exact h0 (hfz ▸ hfA i₀)
      rw [orderedRep_def, hempty, Set.ncard_empty]
      simp [hh, h0]

/-- If `0 ∈ A`, then `orderedRep A h 0 = 1` for every `h : ℕ`. -/
theorem orderedRep_zero_of_zero_mem {A : Set ℕ} (h0 : 0 ∈ A) (h : ℕ) :
    orderedRep A h 0 = 1 := by
  classical
  simp [orderedRep_zero_right, h0]

/-- Subset monotonicity of `Set.orderedRep`. -/
theorem orderedRep_mono {A B : Set ℕ} (hAB : A ⊆ B) (h n : ℕ) :
    orderedRep A h n ≤ orderedRep B h n := by
  rw [orderedRep_def, orderedRep_def]
  refine Set.ncard_le_ncard ?_ (finite_orderedRepSet B h n)
  exact fun f ⟨hfA, hsum⟩ ↦ ⟨fun i ↦ hAB (hfA i), hsum⟩

/-- For `h ≠ 0`, `orderedRep ∅ h n = 0`. -/
@[simp, grind =]
theorem orderedRep_empty {h : ℕ} (hh : h ≠ 0) (n : ℕ) :
    orderedRep (∅ : Set ℕ) h n = 0 := by
  rw [orderedRep_def]
  have hempty : {f : Fin h → ℕ | (∀ i, f i ∈ (∅ : Set ℕ)) ∧ (∑ i, f i = n)} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hf _
    exact hf ⟨0, Nat.pos_of_ne_zero hh⟩
  rw [hempty, Set.ncard_empty]

end OrderedRepBasic

/-! ### 2. Convolution and first-difference identities -/

section Convolution

/-- Convolution identity for `Set.orderedRep`:
`orderedRep A (p + q) n = ∑ u ∈ Finset.range (n + 1), orderedRep A p (n - u) * orderedRep A q u`.
-/
theorem orderedRep_add (A : Set ℕ) (p q n : ℕ) :
    orderedRep A (p + q) n =
      ∑ u ∈ Finset.range (n + 1), orderedRep A p (n - u) * orderedRep A q u := by
  classical
  let Sp : ℕ → Finset (Fin p → ℕ) := fun m ↦
    (Fintype.piFinset fun _ : Fin p ↦ (Finset.Iic m).filter (· ∈ A)).filter
      fun f ↦ ∑ i, f i = m
  let Sq : ℕ → Finset (Fin q → ℕ) := fun u ↦
    (Fintype.piFinset fun _ : Fin q ↦ (Finset.Iic u).filter (· ∈ A)).filter
      fun g ↦ ∑ j, g j = u
  let S : Finset (Fin (p + q) → ℕ) :=
    (Fintype.piFinset fun _ : Fin (p + q) ↦ (Finset.Iic n).filter (· ∈ A)).filter
      fun f ↦ ∑ k, f k = n
  rw [orderedRep_eq_card_filter]
  change S.card = _
  have hcard_rhs :
      ∑ u ∈ Finset.range (n + 1), orderedRep A p (n - u) * orderedRep A q u =
        ((Finset.range (n + 1)).sigma fun u ↦ Sp (n - u) ×ˢ Sq u).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_product, orderedRep_eq_card_filter, orderedRep_eq_card_filter]
  rw [hcard_rhs]
  refine Finset.card_bij
    (fun f _ ↦ ⟨∑ j : Fin q, f (Fin.natAdd p j),
      (fun i ↦ f (Fin.castAdd q i), fun j ↦ f (Fin.natAdd p j))⟩) ?_ ?_ ?_
  · intro f hf
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hf
    rcases hf with ⟨hfA, hfsum⟩
    have hsplit : ∑ k : Fin (p + q), f k =
        (∑ i : Fin p, f (Fin.castAdd q i)) + ∑ j : Fin q, f (Fin.natAdd p j) :=
      Fin.sum_univ_add f
    set u := ∑ j : Fin q, f (Fin.natAdd p j)
    have hle : u ≤ n := by omega
    have hm : ∑ i : Fin p, f (Fin.castAdd q i) = n - u := by omega
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Sp, Sq, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_Iic]
    refine ⟨Nat.lt_succ_of_le hle, ⟨fun i ↦ ⟨?_, (hfA _).2⟩, hm⟩, ⟨fun j ↦ ⟨?_, (hfA _).2⟩, rfl⟩⟩
    · exact (Finset.single_le_sum (f := fun x ↦ f (Fin.castAdd q x))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hm
    · exact Finset.single_le_sum (f := fun x ↦ f (Fin.natAdd p x))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  · intro f₁ _ f₂ _ h
    have hpair :
        (fun i ↦ f₁ (Fin.castAdd q i), fun j ↦ f₁ (Fin.natAdd p j)) =
          (fun i ↦ f₂ (Fin.castAdd q i), fun j ↦ f₂ (Fin.natAdd p j)) := by
      have hu : ∑ j : Fin q, f₁ (Fin.natAdd p j) = ∑ j : Fin q, f₂ (Fin.natAdd p j) :=
        congrArg Sigma.fst h
      simpa [hu] using h
    funext k
    refine Fin.addCases (fun i ↦ congr_fun (congrArg Prod.fst hpair) i)
      (fun j ↦ congr_fun (congrArg Prod.snd hpair) j) k
  · rintro ⟨u, ⟨f₁, f₂⟩⟩ hmem
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Sp, Sq, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_Iic] at hmem
    rcases hmem with ⟨hu, ⟨⟨hf₁A, hf₁sum⟩, ⟨hf₂A, hf₂sum⟩⟩⟩
    refine ⟨Fin.addCases f₁ f₂, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
      refine ⟨fun k ↦ ?_, ?_⟩
      · refine Fin.addCases (motive := fun k ↦ Fin.addCases f₁ f₂ k ≤ n ∧ Fin.addCases f₁ f₂ k ∈ A)
          (fun i ↦ ?_) (fun j ↦ ?_) k
        · simpa only [Fin.addCases_left] using ⟨(hf₁A i).1.trans (Nat.sub_le n u), (hf₁A i).2⟩
        · simpa only [Fin.addCases_right] using
            ⟨(hf₂A j).1.trans (Nat.lt_succ_iff.mp hu), (hf₂A j).2⟩
      · rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right]
        omega
    · simp only [Fin.addCases_left, Fin.addCases_right]
      exact Sigma.ext hf₂sum (by simp)

/-- Bridge between `Set.orderedRep` and `TauCeti.cauchyConv`. -/
theorem orderedRep_add_eq_cauchyConv (A : Set ℕ) (p q n : ℕ) :
    orderedRep A (p + q) n = TauCeti.cauchyConv (orderedRep A p) (orderedRep A q) n := by
  rw [orderedRep_add, TauCeti.cauchyConv_comm, TauCeti.cauchyConv_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [mul_comm]

/-- First-difference convolution identity for `Set.orderedRep`:
`((orderedRep A (p + q) (n + 1) : ℤ) - (orderedRep A (p + q) n : ℤ)) =
  ∑ u ∈ Finset.range (n + 1),
    ((orderedRep A p (n + 1 - u) : ℤ) - (orderedRep A p (n - u) : ℤ)) * (orderedRep A q u : ℤ) +
  (orderedRep A p 0 : ℤ) * (orderedRep A q (n + 1) : ℤ)`. -/
theorem orderedRep_add_succ_sub (A : Set ℕ) (p q n : ℕ) :
    ((orderedRep A (p + q) (n + 1) : ℤ) - (orderedRep A (p + q) n : ℤ)) =
      ∑ u ∈ Finset.range (n + 1),
        ((orderedRep A p (n + 1 - u) : ℤ) - (orderedRep A p (n - u) : ℤ)) *
          (orderedRep A q u : ℤ) +
        (orderedRep A p 0 : ℤ) * (orderedRep A q (n + 1) : ℤ) := by
  rw [orderedRep_add A p q (n + 1), orderedRep_add A p q n]
  push_cast
  rw [Finset.sum_range_succ, Nat.sub_self, add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine congrArg (· + (orderedRep A p 0 : ℤ) * (orderedRep A q (n + 1) : ℤ)) ?_
  refine Finset.sum_congr rfl fun u _ ↦ by ring

/-- First-difference lower bound obtained by dropping the nonnegative boundary term
`(orderedRep A p 0 : ℤ) * (orderedRep A q (n + 1) : ℤ)`. -/
theorem orderedRep_add_succ_sub_ge (A : Set ℕ) (p q n : ℕ) :
    (∑ u ∈ Finset.range (n + 1),
      ((orderedRep A p (n + 1 - u) : ℤ) - (orderedRep A p (n - u) : ℤ)) *
        (orderedRep A q u : ℤ)) ≤
      (orderedRep A (p + q) (n + 1) : ℤ) - (orderedRep A (p + q) n : ℤ) := by
  rw [orderedRep_add_succ_sub]
  linarith [mul_nonneg (Int.natCast_nonneg (orderedRep A p 0))
    (Int.natCast_nonneg (orderedRep A q (n + 1)))]

/-- Preservation of strict monotonicity of `orderedRep A ·` under adding `q` summands when
`0 ∈ A`. -/
theorem orderedRep_strictMono_add {A : Set ℕ} {p q : ℕ} (h0 : 0 ∈ A)
    (hp : ∀ n, orderedRep A p n < orderedRep A p (n + 1)) (n : ℕ) :
    orderedRep A (p + q) n < orderedRep A (p + q) (n + 1) := by
  have hge := orderedRep_add_succ_sub_ge A p q n
  have hterm_nonneg : ∀ u ∈ Finset.range (n + 1),
      (0 : ℤ) ≤ ((orderedRep A p (n + 1 - u) : ℤ) - (orderedRep A p (n - u) : ℤ)) *
        (orderedRep A q u : ℤ) := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hsucc : n + 1 - u = (n - u) + 1 := by omega
    have hlt : orderedRep A p (n - u) < orderedRep A p (n + 1 - u) := hsucc ▸ hp (n - u)
    exact mul_nonneg (by omega) (Int.natCast_nonneg _)
  have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
  have h0_pos : (1 : ℤ) ≤
      ((orderedRep A p (n + 1 - 0) : ℤ) - (orderedRep A p (n - 0) : ℤ)) *
        (orderedRep A q 0 : ℤ) := by
    rw [Nat.sub_zero, Nat.sub_zero, orderedRep_zero_of_zero_mem h0 q]
    have hlt := hp n
    omega
  have hsum_pos : (1 : ℤ) ≤ ∑ u ∈ Finset.range (n + 1),
      ((orderedRep A p (n + 1 - u) : ℤ) - (orderedRep A p (n - u) : ℤ)) *
        (orderedRep A q u : ℤ) := by
    exact h0_pos.trans (Finset.single_le_sum hterm_nonneg h0_mem)
  omega

end Convolution

/-! ### 3. Generating power series and complement three-fold bounds -/

section GenSeries

/-- Indicator formal power series `∑_{n ∈ A} X^n` of a subset `A ⊆ ℕ` over a semiring `R`. -/
noncomputable def genSeries (R : Type*) [Semiring R] (A : Set ℕ) : PowerSeries R :=
  let _ := Classical.propDecidable
  PowerSeries.mk fun n ↦ if n ∈ A then (1 : R) else 0

/-- Definitional unfolding of `Set.genSeries`. -/
theorem genSeries_def (R : Type*) [Semiring R] (A : Set ℕ) :
    A.genSeries R =
      (let _ := Classical.propDecidable
      PowerSeries.mk fun n ↦ if n ∈ A then (1 : R) else 0) := rfl

/-- Presentation of `Set.genSeries` using an arbitrary `[DecidablePred (· ∈ A)]` instance. -/
theorem genSeries_eq_mk_ite {R : Type*} [Semiring R] (A : Set ℕ) [DecidablePred (· ∈ A)] :
    A.genSeries R = PowerSeries.mk fun n ↦ if n ∈ A then (1 : R) else 0 := by
  ext n
  by_cases hn : n ∈ A <;> simp [genSeries_def, hn]

/-- Coefficient formula for `Set.genSeries`. -/
@[simp, grind =]
theorem coeff_genSeries {R : Type*} [Semiring R] (A : Set ℕ) (n : ℕ) [Decidable (n ∈ A)] :
    PowerSeries.coeff n (A.genSeries R) = if n ∈ A then (1 : R) else 0 := by
  by_cases hn : n ∈ A <;> simp [genSeries_def, hn]

/-- Coefficient of `(A.genSeries R) ^ h` at `X^n` is `(orderedRep A h n : R)`. -/
theorem coeff_genSeries_pow {R : Type*} [Semiring R] (A : Set ℕ) (h n : ℕ) :
    PowerSeries.coeff n (A.genSeries R ^ h) = (orderedRep A h n : R) := by
  classical
  induction h generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one, orderedRep_zero]
    split_ifs <;> simp
  | succ h ih =>
    rw [pow_succ, PowerSeries.coeff_mul_eq_cauchyConv, TauCeti.cauchyConv_def]
    simp_rw [ih, coeff_genSeries]
    rw [orderedRep_add_eq_cauchyConv, TauCeti.cauchyConv_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_mul, orderedRep_one]
    split_ifs <;> simp

/-- The generating power series of `∅` is `0`. -/
@[simp, grind =]
theorem genSeries_empty (R : Type*) [Semiring R] :
    (∅ : Set ℕ).genSeries R = 0 := by
  ext n
  simp

/-- The generating power series of `Set.univ` is `PowerSeries.mk 1`. -/
@[simp, grind =]
theorem genSeries_univ (R : Type*) [Semiring R] :
    (Set.univ : Set ℕ).genSeries R = PowerSeries.mk 1 := by
  ext n
  simp

/-- `(1 - X) * (Set.univ : Set ℕ).genSeries R = 1` over any commutative ring `R`. -/
theorem one_sub_X_mul_genSeries_univ (R : Type*) [CommRing R] :
    (1 - PowerSeries.X) * (Set.univ : Set ℕ).genSeries R = 1 := by
  rw [genSeries_univ, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]

/-- Indicator series of a subset and its complement sum to the full-`ℕ` generating series. -/
theorem genSeries_add_compl {R : Type*} [Semiring R] (A : Set ℕ) :
    A.genSeries R + Aᶜ.genSeries R = (Set.univ : Set ℕ).genSeries R := by
  classical
  ext n
  by_cases hn : n ∈ A <;> simp [hn]

/-- Complement generating series over a ring `R`:
`(Eᶜ : Set ℕ).genSeries R = (Set.univ : Set ℕ).genSeries R - E.genSeries R`. -/
theorem genSeries_compl_eq {R : Type*} [Ring R] (E : Set ℕ) :
    (Eᶜ : Set ℕ).genSeries R = (Set.univ : Set ℕ).genSeries R - E.genSeries R :=
  eq_sub_of_add_eq' (genSeries_add_compl E)

/-- Cubic complement generating-series identity over `ℤ`. -/
theorem one_sub_X_mul_genSeries_compl_cube (E : Set ℕ) :
    (1 - PowerSeries.X) * (Eᶜ : Set ℕ).genSeries ℤ ^ 3 =
      (PowerSeries.mk 1) ^ 2 - 3 * (PowerSeries.mk 1 * E.genSeries ℤ) + 3 * E.genSeries ℤ ^ 2 -
        (1 - PowerSeries.X) * E.genSeries ℤ ^ 3 := by
  rw [genSeries_compl_eq, genSeries_univ]
  have hU : (1 - PowerSeries.X) * (PowerSeries.mk 1 : PowerSeries ℤ) = 1 := by
    rw [mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]
  linear_combination ((PowerSeries.mk 1 : PowerSeries ℤ) ^ 2 -
    3 * (PowerSeries.mk 1 : PowerSeries ℤ) * E.genSeries ℤ + 3 * E.genSeries ℤ ^ 2) * hU

private lemma coeff_succ_one_sub_X_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.X) * f) =
      PowerSeries.coeff (n + 1) f - PowerSeries.coeff n f := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]

/-- Exact three-fold representation difference formula for the complement `Eᶜ`:
`(orderedRep Eᶜ 3 (n + 1) : ℤ) - orderedRep Eᶜ 3 n =
  (n + 2 : ℤ) - 3 * E.natCount (n + 1) + 3 * orderedRep E 2 (n + 1) -
    orderedRep E 3 (n + 1) + orderedRep E 3 n`. -/
theorem orderedRep_compl_three_succ_sub (E : Set ℕ) (n : ℕ) :
    (orderedRep Eᶜ 3 (n + 1) : ℤ) - orderedRep Eᶜ 3 n =
      (n + 2 : ℤ) - 3 * E.natCount (n + 1) + 3 * orderedRep E 2 (n + 1) -
        orderedRep E 3 (n + 1) + orderedRep E 3 n := by
  classical
  have hc := congrArg (PowerSeries.coeff (n + 1)) (one_sub_X_mul_genSeries_compl_cube E)
  rw [coeff_succ_one_sub_X_mul, coeff_genSeries_pow, coeff_genSeries_pow] at hc
  have hsq : PowerSeries.coeff (n + 1) ((PowerSeries.mk 1 : PowerSeries ℤ) ^ 2) = (n + 2 : ℤ) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.mk_one_pow_eq_mk_choose_add]
    simp [Nat.choose_one_right]
    ring
  have hlin : PowerSeries.coeff (n + 1) (PowerSeries.mk 1 * E.genSeries ℤ) =
      (E.natCount (n + 1) : ℤ) := by
    rw [PowerSeries.coeff_mul_eq_cauchyConv]
    have h1 : (fun i ↦ PowerSeries.coeff i (PowerSeries.mk 1 : PowerSeries ℤ)) = fun _ ↦ (1 : ℤ) :=
      funext fun i ↦ PowerSeries.coeff_mk i 1
    rw [h1, TauCeti.cauchyConv_const_one_left, natCount_eq_sum_indicator, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_genSeries]
    split_ifs <;> simp
  have h3 : ∀ g : PowerSeries ℤ,
      PowerSeries.coeff (n + 1) (3 * g) = 3 * PowerSeries.coeff (n + 1) g := fun g ↦ by
    rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C_mul]
  rw [map_sub, map_add, map_sub, h3, h3, coeff_succ_one_sub_X_mul,
    coeff_genSeries_pow, coeff_genSeries_pow, coeff_genSeries_pow, hsq, hlin] at hc
  linarith

/-- Universal `(h + 1)`-fold representation upper bound `orderedRep E (h + 1) N ≤ E.natCount N ^ h`
obtained by projecting an `(h + 1)`-tuple onto its first `h` coordinates. -/
theorem orderedRep_succ_le_natCount_pow (E : Set ℕ) (h N : ℕ) :
    orderedRep E (h + 1) N ≤ E.natCount N ^ h := by
  classical
  rw [orderedRep_eq_card_filter, natCount_eq_card_filter]
  let F : Finset ℕ := (Finset.Iic N).filter (· ∈ E)
  let P : Finset (Fin h → ℕ) := Fintype.piFinset fun _ : Fin h ↦ F
  have hP : P.card = F.card ^ h := Fintype.card_piFinset_const F h
  rw [← hP]
  refine Finset.card_le_card_of_injOn (fun f i ↦ f i.castSucc) ?_ ?_
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic] at hf
    simp only [Finset.mem_coe, P, Fintype.mem_piFinset, F, Finset.mem_filter, Finset.mem_Iic]
    exact fun i ↦ hf.1 i.castSucc
  · intro f₁ hf₁ f₂ hf₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hf₁ hf₂
    funext k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · exact congr_fun heq i
    · have hsum₁ := hf₁.2
      have hsum₂ := hf₂.2
      rw [Fin.sum_univ_castSucc] at hsum₁ hsum₂
      have hpref : ∑ i : Fin h, f₁ i.castSucc = ∑ i : Fin h, f₂ i.castSucc :=
        Finset.sum_congr rfl fun i _ ↦ congr_fun heq i
      omega

/-- Three-fold representation upper bound `orderedRep E 3 N ≤ E.natCount N ^ 2`. -/
theorem orderedRep_three_le_natCount_sq (E : Set ℕ) (N : ℕ) :
    orderedRep E 3 N ≤ E.natCount N ^ 2 :=
  orderedRep_succ_le_natCount_pow E 2 N

/-- Quadratic lower bound on the three-fold representation first difference of `Eᶜ`:
`(n + 2 : ℤ) - 3 * E.natCount (n + 1) - (E.natCount (n + 1) : ℤ) ^ 2 ≤
  (orderedRep Eᶜ 3 (n + 1) : ℤ) - orderedRep Eᶜ 3 n`. -/
theorem orderedRep_compl_three_succ_sub_ge (E : Set ℕ) (n : ℕ) :
    (n + 2 : ℤ) - 3 * E.natCount (n + 1) - (E.natCount (n + 1) : ℤ) ^ 2 ≤
      (orderedRep Eᶜ 3 (n + 1) : ℤ) - orderedRep Eᶜ 3 n := by
  have hle : (orderedRep E 3 (n + 1) : ℤ) ≤ (E.natCount (n + 1) : ℤ) ^ 2 := by
    exact_mod_cast orderedRep_three_le_natCount_sq E (n + 1)
  have h2_nonneg : (0 : ℤ) ≤ orderedRep E 2 (n + 1) := Int.natCast_nonneg _
  have h3_nonneg : (0 : ℤ) ≤ orderedRep E 3 n := Int.natCast_nonneg _
  rw [orderedRep_compl_three_succ_sub]
  linarith

end GenSeries

/-! ### 4. Full-`ℕ` counts, binomial bounds, and cofinite two-fold monotonicity -/

section FullAndBounds

/-- Exact stars-and-bars formula for `orderedRep Set.univ h n` when `1 ≤ h`:
`orderedRep Set.univ h n = (n + h - 1).choose (h - 1)`. -/
theorem orderedRep_univ (h : ℕ) (hh : 1 ≤ h) (n : ℕ) :
    orderedRep Set.univ h n = (n + h - 1).choose (h - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have hc := coeff_genSeries_pow (R := ℤ) Set.univ (d + 1) n
  rw [genSeries_univ, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk] at hc
  have hnat : orderedRep Set.univ (d + 1) n = (d + n).choose d := Int.ofNat.inj hc.symm
  rw [hnat, add_comm n (d + 1), show d + 1 + n - 1 = d + n by omega,
    show d + 1 - 1 = d by omega]

/-- Pascal first-difference formula for `orderedRep Set.univ h` when `2 ≤ h`. -/
theorem orderedRep_univ_succ_sub {h : ℕ} (hh : 2 ≤ h) (n : ℕ) :
    (orderedRep Set.univ h (n + 1) : ℤ) - orderedRep Set.univ h n =
      ((n + h - 1).choose (h - 2) : ℤ) := by
  rw [orderedRep_univ h (by omega) (n + 1), orderedRep_univ h (by omega) n]
  have hpascal : (n + 1 + h - 1).choose (h - 1) =
      (n + h - 1).choose (h - 2) + (n + h - 1).choose (h - 1) := by
    rw [show n + 1 + h - 1 = (n + h - 1) + 1 by omega, show h - 1 = (h - 2) + 1 by omega]
    exact Nat.choose_succ_succ (n + h - 1) (h - 2)
  rw [hpascal]
  push_cast
  omega

/-- Partial-sum hockey-stick identity for `orderedRep Set.univ h`:
`∑ u ∈ Finset.range (N + 1), orderedRep Set.univ h u = (N + h).choose h`. -/
theorem sum_orderedRep_univ (h N : ℕ) (hh : 1 ≤ h) :
    ∑ u ∈ Finset.range (N + 1), orderedRep Set.univ h u = (N + h).choose h := by
  induction N with
  | zero =>
    simp [orderedRep_univ h hh 0, Nat.choose_self]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, orderedRep_univ h hh (N + 1)]
    rw [show N + 1 + h - 1 = N + h by omega, show N + 1 + h = N + h + 1 by omega, add_comm]
    simpa [Nat.sub_add_cancel hh] using (Nat.choose_succ_succ (N + h) (h - 1)).symm

/-- Universal binomial upper bound on partial sums of `orderedRep A h` for `1 ≤ h`. -/
theorem sum_orderedRep_le_choose (A : Set ℕ) {h : ℕ} (hh : 1 ≤ h) (N : ℕ) :
    ∑ u ∈ Finset.range (N + 1), orderedRep A h u ≤ (N + h).choose h := by
  calc ∑ u ∈ Finset.range (N + 1), orderedRep A h u
      ≤ ∑ u ∈ Finset.range (N + 1), orderedRep Set.univ h u :=
        Finset.sum_le_sum fun u _ ↦ orderedRep_mono (Set.subset_univ A) h u
    _ = (N + h).choose h := sum_orderedRep_univ h N hh

/-- Universal binomial upper bound `orderedRep A h (N + 1) ≤ (N + h).choose (h - 1)` for
`1 ≤ h`. -/
theorem orderedRep_succ_le_choose (A : Set ℕ) {h : ℕ} (hh : 1 ≤ h) (N : ℕ) :
    orderedRep A h (N + 1) ≤ (N + h).choose (h - 1) := by
  calc orderedRep A h (N + 1)
      ≤ orderedRep Set.univ h (N + 1) := orderedRep_mono (Set.subset_univ A) h (N + 1)
    _ = (N + h).choose (h - 1) := by
        rw [orderedRep_univ h hh (N + 1), show N + 1 + h - 1 = N + h by omega]

/-- Elementary counting lower bound `(A.natCount M) ^ k ≤ ∑ u ≤ N, orderedRep A k u` whenever
`1 ≤ k` and `k * M ≤ N`. -/
theorem pow_natCount_le_sum_orderedRep (A : Set ℕ) {k M N : ℕ} (hk : 1 ≤ k) (hMN : k * M ≤ N) :
    (A.natCount M) ^ k ≤ ∑ u ∈ Finset.range (N + 1), orderedRep A k u := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let F : Finset ℕ := (Finset.Iic M).filter (· ∈ A)
  let P : Finset (Fin (d + 1) → ℕ) := Fintype.piFinset fun _ : Fin (d + 1) ↦ F
  have hP : P.card = (A.natCount M) ^ (d + 1) := by
    rw [Fintype.card_piFinset_const, natCount_eq_card_filter]
  rw [← hP]
  have hmaps : ∀ f ∈ P, (∑ i, f i) ∈ Finset.range (N + 1) := by
    intro f hf
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simp only [P, Fintype.mem_piFinset, F, Finset.mem_filter, Finset.mem_Iic] at hf
    have hsum_le : ∑ i : Fin (d + 1), f i ≤ ∑ _ : Fin (d + 1), M :=
      Finset.sum_le_sum fun i _ ↦ (hf i).1
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_le
    exact hsum_le.trans hMN
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  rw [orderedRep_eq_card_filter]
  refine Finset.card_le_card fun f hf ↦ ?_
  simp only [Finset.mem_filter, P, Fintype.mem_piFinset, F, Finset.mem_Iic] at hf ⊢
  refine ⟨fun i ↦ ⟨?_, (hf.1 i).2⟩, hf.2⟩
  exact hf.2 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Exact two-fold representation formula for cofinite sets: if `Set.Ici n₀ ⊆ A`, then `Aᶜ` is
finite and `orderedRep A 2 n = n + 1 - 2 * Aᶜ.ncard` for all `n ≥ 2 * n₀`. -/
theorem orderedRep_two_eq_of_cofinite {A : Set ℕ} {n₀ : ℕ} (hA : Set.Ici n₀ ⊆ A) :
    Aᶜ.Finite ∧ ∀ n ≥ 2 * n₀, orderedRep A 2 n = n + 1 - 2 * Aᶜ.ncard := by
  classical
  have hsub : Aᶜ ⊆ Set.Iio n₀ := fun x hx ↦ Nat.lt_of_not_le fun hge ↦ hx (hA hge)
  have hfin : Aᶜ.Finite := (Set.finite_Iio n₀).subset hsub
  refine ⟨hfin, fun n hn ↦ ?_⟩
  rw [orderedRep_two_eq_sumRepCount, sumRepCount_eq_card_filter]
  let R : Finset ℕ := Finset.range (n + 1)
  have hpart : (R.filter fun j ↦ j ∈ A ∧ n - j ∈ A).card +
      (R.filter fun j ↦ j ∉ A ∨ n - j ∉ A).card = n + 1 := by
    have h := Finset.card_filter_add_card_filter_not (fun j ↦ j ∈ A ∧ n - j ∈ A) (s := R)
    have hnot : (R.filter fun j ↦ ¬(j ∈ A ∧ n - j ∈ A)) = R.filter fun j ↦ j ∉ A ∨ n - j ∉ A := by
      congr 1; ext j; rw [not_and_or]
    rw [← hnot]
    simpa [R] using h
  let B₁ : Finset ℕ := R.filter fun j ↦ j ∉ A
  let B₂ : Finset ℕ := R.filter fun j ↦ n - j ∉ A
  have hunion : (R.filter fun j ↦ j ∉ A ∨ n - j ∉ A) = B₁ ∪ B₂ := by
    ext j; simp only [B₁, B₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [B₁, B₂, Finset.mem_filter, R, Finset.mem_range] at hj1 hj2
    have h1 : j < n₀ := hsub hj1.2
    have h2 : n - j < n₀ := hsub hj2.2
    omega
  have hB₁_coe : (B₁ : Set ℕ) = Aᶜ := by
    ext j
    simp only [B₁, Finset.mem_coe, Finset.mem_filter, R, Finset.mem_range, Set.mem_compl_iff]
    refine ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨?_, hj⟩⟩
    have hjlt : j < n₀ := hsub hj
    omega
  have hB₁_card : B₁.card = Aᶜ.ncard := by
    rw [← Set.ncard_coe_finset, hB₁_coe]
  have hB₂_card : B₂.card = B₁.card := by
    refine Finset.card_bij (fun j _ ↦ n - j) ?_ ?_ ?_
    · intro j hj
      simp only [B₁, B₂, Finset.mem_filter, R, Finset.mem_range] at hj ⊢
      exact ⟨by omega, hj.2⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [B₂, Finset.mem_filter, R, Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      simp only [B₁, B₂, Finset.mem_filter, R, Finset.mem_range] at hk ⊢
      exact ⟨n - k, ⟨by omega, by simpa [Nat.sub_sub_self (by omega : k ≤ n)] using hk.2⟩,
        Nat.sub_sub_self (by omega)⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hB₂_card, hB₁_card] at hpart
  dsimp only [R] at hpart
  exact Nat.eq_sub_of_add_eq (by rwa [two_mul])

/-- Every cofinite subset `A ⊆ ℕ` has eventually strictly increasing two-fold ordered
representation count `orderedRep A 2`. -/
theorem strictMono_eventually_orderedRep_two_of_cofinite {A : Set ℕ} (hA : Aᶜ.Finite) :
    ∃ N : ℕ, StrictMonoOn (orderedRep A 2) (Set.Ici N) := by
  classical
  let n₀ : ℕ := if hne : Aᶜ.Nonempty then hA.toFinset.sup id + 1 else 0
  have hIci : Set.Ici n₀ ⊆ A := by
    intro x hx
    by_contra hxA
    have hx_mem : x ∈ hA.toFinset := hA.mem_toFinset.mpr hxA
    have hne : Aᶜ.Nonempty := ⟨x, hxA⟩
    have hsup : x ≤ hA.toFinset.sup id := Finset.le_sup (f := id) hx_mem
    have hge : n₀ ≤ x := hx
    simp only [n₀, hne, ↓reduceDIte] at hge
    omega
  obtain ⟨_, hformula⟩ := orderedRep_two_eq_of_cofinite hIci
  have hsub : Aᶜ ⊆ Set.Iio n₀ := fun x hx ↦ Nat.lt_of_not_le fun hge ↦ hx (hIci hge)
  have hncard_le : Aᶜ.ncard ≤ n₀ := by
    have hIio : (Set.Iio n₀).ncard = n₀ := by
      have hcoe : ((Finset.range n₀ : Finset ℕ) : Set ℕ) = Set.Iio n₀ := by
        ext k; simp
      rw [← hcoe, Set.ncard_coe_finset, Finset.card_range]
    exact hIio ▸ Set.ncard_le_ncard hsub (Set.finite_Iio n₀)
  refine ⟨2 * n₀, fun m hm n hn hmn ↦ ?_⟩
  rw [Set.mem_Ici] at hm hn
  rw [hformula m hm, hformula n hn]
  omega

end FullAndBounds

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: `orderedRep Set.univ 3 4 = 15` and `orderedRep Set.univ 3` is strictly
increasing on `ℕ`. -/
theorem orderedRep_univ_three_witness :
    orderedRep Set.univ 3 4 = 15 ∧ StrictMono (orderedRep Set.univ 3) := by
  refine ⟨?_, strictMono_nat_of_lt_succ fun n ↦ ?_⟩
  · rw [orderedRep_univ 3 (by omega) 4]
    decide
  · have hdiff := orderedRep_univ_succ_sub (h := 3) (by omega) n
    have hpos : (0 : ℤ) < ((n + 3 - 1).choose (3 - 2) : ℤ) := by
      simp only [show 3 - 2 = 1 from rfl, Nat.choose_one_right]
      omega
    omega

private lemma orderedRep_even_of_odd {h n : ℕ} (hn : Odd n) :
    orderedRep {k : ℕ | Even k} h n = 0 := by
  rw [orderedRep_def]
  have hempty : {f : Fin h → ℕ | (∀ i, f i ∈ {k : ℕ | Even k}) ∧ (∑ i, f i = n)} = ∅ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hf hsum
    have hev : Even (∑ i, f i) := Finset.even_sum _ fun i _ ↦ hf i
    rw [hsum] at hev
    exact (Nat.not_even_iff_odd.mpr hn) hev
  rw [hempty, Set.ncard_empty]

/-- Sharpness witness: for `E = {n : ℕ | Even n}` (which contains `0` and is infinite),
`orderedRep E 2` is not strictly increasing (`orderedRep E 2 0 = 1 > 0 = orderedRep E 2 1`). -/
theorem not_strictMono_orderedRep_even_two :
    ¬ StrictMono (orderedRep {n : ℕ | Even n} 2) := by
  intro hmono
  have hlt := hmono (by omega : (0 : ℕ) < 1)
  have h0 : orderedRep {n : ℕ | Even n} 2 0 = 1 :=
    orderedRep_zero_of_zero_mem (by simp : 0 ∈ {n : ℕ | Even n}) 2
  have h1 : orderedRep {n : ℕ | Even n} 2 1 = 0 :=
    orderedRep_even_of_odd odd_one
  omega

/-- Sharpness witness: for `E = {n : ℕ | Even n}`, `orderedRep E 3` is not strictly increasing
(`orderedRep E 3 0 = 1 > 0 = orderedRep E 3 1`). -/
theorem not_strictMono_orderedRep_even_three :
    ¬ StrictMono (orderedRep {n : ℕ | Even n} 3) := by
  intro hmono
  have hlt := hmono (by omega : (0 : ℕ) < 1)
  have h0 : orderedRep {n : ℕ | Even n} 3 0 = 1 :=
    orderedRep_zero_of_zero_mem (by simp : 0 ∈ {n : ℕ | Even n}) 3
  have h1 : orderedRep {n : ℕ | Even n} 3 1 = 0 :=
    orderedRep_even_of_odd odd_one
  omega

end Witnesses

end Set
