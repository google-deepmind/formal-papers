module

public import PaperLib.RingTheory.SortableIdeal.TSpread

/-!
# Principal `t`-Spread Borel Ideals and Minimal Generator Basis

Building on `PaperLib.RingTheory.SortableIdeal.TSpread`, this module defines principal
`t`-spread Borel ideals `MvPolynomial.tSpreadBorel`, the explicit `t`-spread coordinatewise
order-ideal generator finset `Fin.tSpreadBorelFinset`, and the predicate
`MvPolynomial.IsTSpreadPrincipalBorel`. It proves Ene, Herzog, and Qureshi's explicit minimal
monomial basis theorem `MvPolynomial.tSpreadBorel_tupleMonomial_eq_span` and
`MvPolynomial.minimalMonomialFinset_tSpreadBorel_tupleMonomial`, the degree-`1` specialization
`MvPolynomial.tSpreadBorel_X`, and concrete `Fin 4` benchmarks witnessing minimal generator counts
for `t = 1` and `t = 2` as well as failure of `2`-spread strong stability.

## Main declarations

- `Fin.tSpreadBorelFinset`, `Fin.coe_tSpreadBorelFinset`, `Fin.mem_tSpreadBorelFinset_iff`,
  `Fin.isTSpreadExp_of_mem_tSpreadBorelFinset`, `Fin.degree_eq_of_mem_tSpreadBorelFinset`,
  `Fin.isAntichain_tSpreadBorelFinset`: explicit candidate generator finset for `B_t(u)`.
- `MvPolynomial.tSpreadBorel`, `MvPolynomial.mem_tSpreadBorel_self`,
  `MvPolynomial.tSpreadBorel_le`, `MvPolynomial.isTSpreadStronglyStable_span_tSpreadBorelFinset`,
  `MvPolynomial.monomial_tupleToExp_mem_of_isTSpreadStronglyStable`,
  `MvPolynomial.tSpreadBorel_tupleMonomial_eq_span`,
  `MvPolynomial.isLeast_tSpreadBorel_tupleMonomial`,
  `MvPolynomial.minimalMonomialFinset_tSpreadBorel_tupleMonomial`, `MvPolynomial.tSpreadBorel_X`,
  `MvPolynomial.IsTSpreadPrincipalBorel`: principal `t`-spread Borel ideals and basis theorems.
- `MvPolynomial.card_minimalMonomialFinset_tSpreadBorel_fin_four`,
  `MvPolynomial.card_minimalMonomialFinset_tSpreadBorel_two_fin_four`,
  `MvPolynomial.not_isTSpreadStronglyStable_span_X_one_mul_X_three`: concrete `Fin 4` witnesses.

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Explicit `t`-spread Borel generator finset -/

namespace Fin

/-- Finset of `Finsupp.tupleToExp w` over `t`-spread tuples `w : Fin d → Fin n` with `w ≤ idx`. -/
noncomputable def tSpreadBorelFinset {d n : ℕ} (t : ℕ) (idx : Fin d → Fin n) :
    Finset (Fin n →₀ ℕ) :=
  ((Set.toFinite {w : Fin d → Fin n | IsTSpreadTuple t w ∧ ∀ k, w k ≤ idx k}).image
    Finsupp.tupleToExp).toFinset

lemma tSpreadBorelFinset_def {d n : ℕ} (t : ℕ) (idx : Fin d → Fin n) : tSpreadBorelFinset t idx =
    ((Set.toFinite {w : Fin d → Fin n | IsTSpreadTuple t w ∧ ∀ k, w k ≤ idx k}).image
      Finsupp.tupleToExp).toFinset := rfl

@[simp] theorem coe_tSpreadBorelFinset {d n : ℕ} (t : ℕ) (idx : Fin d → Fin n) :
    (tSpreadBorelFinset t idx : Set (Fin n →₀ ℕ)) =
      Finsupp.tupleToExp '' {w : Fin d → Fin n | IsTSpreadTuple t w ∧ ∀ k, w k ≤ idx k} :=
  Set.Finite.coe_toFinset _

@[simp, grind =] theorem mem_tSpreadBorelFinset_iff {d n t : ℕ} {idx : Fin d → Fin n}
    {α : Fin n →₀ ℕ} : α ∈ tSpreadBorelFinset t idx ↔
      ∃ w : Fin d → Fin n, IsTSpreadTuple t w ∧ (∀ k, w k ≤ idx k) ∧ Finsupp.tupleToExp w = α := by
  rw [← Finset.mem_coe, coe_tSpreadBorelFinset, Set.mem_image]
  simp only [Set.mem_ofPred_eq, and_assoc]

/-- Every exponent in `Fin.tSpreadBorelFinset t idx` is `t`-spread. -/
theorem isTSpreadExp_of_mem_tSpreadBorelFinset {d n t : ℕ} {idx : Fin d → Fin n} {α : Fin n →₀ ℕ}
    (hα : α ∈ tSpreadBorelFinset t idx) : α.IsTSpreadExp t := by
  obtain ⟨w, hw, _, rfl⟩ := mem_tSpreadBorelFinset_iff.mp hα; exact hw.isTSpreadExp_tupleToExp

/-- Every exponent in `Fin.tSpreadBorelFinset t idx` has total degree `d`. -/
theorem degree_eq_of_mem_tSpreadBorelFinset {d n t : ℕ} {idx : Fin d → Fin n} {α : Fin n →₀ ℕ}
    (hα : α ∈ tSpreadBorelFinset t idx) : α.degree = d := by
  obtain ⟨w, _, _, rfl⟩ := mem_tSpreadBorelFinset_iff.mp hα; exact Finsupp.degree_tupleToExp w

/-- `Fin.tSpreadBorelFinset t idx` is an antichain under coordinatewise `≤`. -/
theorem isAntichain_tSpreadBorelFinset {d n t : ℕ} (idx : Fin d → Fin n) :
    IsAntichain (· ≤ ·) (tSpreadBorelFinset t idx : Set (Fin n →₀ ℕ)) := fun _ hα _ hβ hne hle ↦ by
  have hdeg_lt := Finsupp.degree_strictMono (lt_of_le_of_ne hle hne)
  rw [degree_eq_of_mem_tSpreadBorelFinset hα, degree_eq_of_mem_tSpreadBorelFinset hβ] at hdeg_lt
  exact lt_irrefl d hdeg_lt

/-- When `Fin.IsTSpreadTuple t idx`, `Finsupp.tupleToExp idx ∈ tSpreadBorelFinset t idx`. -/
theorem tupleToExp_mem_tSpreadBorelFinset {d n t : ℕ} {idx : Fin d → Fin n}
    (hidx : IsTSpreadTuple t idx) : Finsupp.tupleToExp idx ∈ tSpreadBorelFinset t idx :=
  mem_tSpreadBorelFinset_iff.mpr ⟨idx, hidx, fun _ ↦ le_rfl, rfl⟩

end Fin

/-! ### 2. `t`-spread principal Borel ideals `B_t(u)` and generator characterization -/

namespace MvPolynomial

section TSpreadBorel
variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- The `t`-spread principal Borel ideal `B_t(u)`, defined as the infimum of all `t`-spread
strongly stable ideals containing `u`. -/
noncomputable def tSpreadBorel (t : ℕ) (u : MvPolynomial (Fin n) R) :
    Ideal (MvPolynomial (Fin n) R) :=
  sInf {I : Ideal (MvPolynomial (Fin n) R) | IsTSpreadStronglyStable t I ∧ u ∈ I}

lemma tSpreadBorel_def (t : ℕ) (u : MvPolynomial (Fin n) R) : tSpreadBorel t u =
    sInf {I : Ideal (MvPolynomial (Fin n) R) | IsTSpreadStronglyStable t I ∧ u ∈ I} := rfl

/-- `u` belongs to `tSpreadBorel t u`. -/
theorem mem_tSpreadBorel_self (t : ℕ) (u : MvPolynomial (Fin n) R) : u ∈ tSpreadBorel t u :=
  Ideal.mem_sInf.mpr fun _ hI ↦ hI.2

/-- `tSpreadBorel t u` is contained in every `t`-spread strongly stable ideal containing `u`. -/
theorem tSpreadBorel_le {t : ℕ} {u : MvPolynomial (Fin n) R} {I : Ideal (MvPolynomial (Fin n) R)}
    (hI : IsTSpreadStronglyStable t I) (hu : u ∈ I) : tSpreadBorel t u ≤ I := sInf_le ⟨hI, hu⟩

@[simp, grind =] theorem tSpreadBorel_zero (t : ℕ) :
    tSpreadBorel t (0 : MvPolynomial (Fin n) R) = ⊥ :=
  le_antisymm (tSpreadBorel_le (isTSpreadStronglyStable_bot t) (Submodule.zero_mem ⊥)) bot_le

@[simp, grind =] theorem tSpreadBorel_one (t : ℕ) :
    tSpreadBorel t (1 : MvPolynomial (Fin n) R) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (mem_tSpreadBorel_self t 1) isUnit_one

section TupleCharacterization
variable {d t : ℕ}

/-- **Closure of `Fin.tSpreadBorelFinset` under Borel exchanges.** The monomial ideal spanned by
`Fin.tSpreadBorelFinset t idx` is `t`-spread strongly stable for every `idx : Fin d → Fin n`. -/
theorem isTSpreadStronglyStable_span_tSpreadBorelFinset (idx : Fin d → Fin n) :
    IsTSpreadStronglyStable t (Ideal.span ((fun α ↦ monomial α (1 : R)) ''
      (Fin.tSpreadBorelFinset t idx : Set (Fin n →₀ ℕ)))) := by
  set K : Ideal (MvPolynomial (Fin n) R) := Ideal.span ((fun α ↦ monomial α (1 : R)) ''
    (Fin.tSpreadBorelFinset t idx : Set (Fin n →₀ ℕ)))
  refine ⟨isTSpreadIdeal_span_monomial_image fun _ hα ↦
      Fin.isTSpreadExp_of_mem_tSpreadBorelFinset hα, fun α hα i j hij hj hβ_sp ↦ ?_⟩
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim (monomial _ (1 : R)) 0 ▸ K.zero_mem
  obtain ⟨w, hw_sp, hw_le, rfl⟩ := Fin.mem_tSpreadBorelFinset_iff.mp
    (IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span rfl hα)
  set β := Finsupp.tupleToExp w - Finsupp.single j 1 + Finsupp.single i 1
  have hcancel := Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hj)
  have hdeg_β : β.degree = d := by
    have h1 := congrArg Finsupp.degree hcancel
    rw [map_add, Finsupp.degree_single, Finsupp.degree_tupleToExp] at h1
    have h2 : β.degree = (Finsupp.tupleToExp w - Finsupp.single j 1).degree + 1 := by simp [β]
    omega
  obtain ⟨w₀, hw₀_sp, hw₀_eq⟩ := hβ_sp
  let w' : Fin d → Fin n := w₀ ∘ Fin.cast hdeg_β.symm
  have hw'_sp : Fin.IsTSpreadTuple t w' := ⟨fun _ _ hle ↦ hw₀_sp.1 (Fin.le_def.mpr hle),
    fun j₁ j₂ hsucc ↦ hw₀_sp.2 (Fin.cast hdeg_β.symm j₁) (Fin.cast hdeg_β.symm j₂) hsucc⟩
  have hw'_eq : Finsupp.tupleToExp w' = β := by
    simpa [w', Finsupp.tupleToExp_comp_cast] using hw₀_eq
  have hw'_le_w :=
    Finsupp.le_of_tupleToExp_sub_single_add hw_sp.monotone hw'_sp.monotone hij hj hw'_eq
  exact Ideal.subset_span ⟨β, Fin.mem_tSpreadBorelFinset_iff.mpr
    ⟨w', hw'_sp, fun k ↦ le_trans (hw'_le_w k) (hw_le k), hw'_eq⟩, rfl⟩

/-- When `Fin.IsTSpreadTuple t idx`, `tupleMonomial R idx` lies in the span of
`Fin.tSpreadBorelFinset t idx`. -/
theorem tupleMonomial_mem_span_tSpreadBorelFinset {idx : Fin d → Fin n}
    (hidx : Fin.IsTSpreadTuple t idx) : tupleMonomial R idx ∈
      Ideal.span ((fun α ↦ monomial α (1 : R)) ''
        (Fin.tSpreadBorelFinset t idx : Set (Fin n →₀ ℕ))) :=
  tupleMonomial_eq_monomial R idx ▸
    Ideal.subset_span ⟨Finsupp.tupleToExp idx, Fin.tupleToExp_mem_tSpreadBorelFinset hidx, rfl⟩

private lemma monomial_tupleToExp_mem_aux {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx)
    {I : Ideal (MvPolynomial (Fin n) R)} (hI : IsTSpreadStronglyStable t I)
    (hu : tupleMonomial R idx ∈ I) :
    ∀ (M : ℕ) (w : Fin d → Fin n), Fin.IsTSpreadTuple t w → (∀ k : Fin d, w k ≤ idx k) →
      (∑ k : Fin d, ((idx k).val - (w k).val)) = M → monomial (Finsupp.tupleToExp w) (1 : R) ∈ I
  | M, w, hw, hle, hsum => by
    by_cases heq : w = idx
    · subst heq; rwa [← tupleMonomial_eq_monomial]
    · classical
      let S : Finset (Fin d) := Finset.univ.filter (fun k : Fin d ↦ w k < idx k)
      have hne : S.Nonempty := by
        obtain ⟨k, hk⟩ := Function.ne_iff.mp heq
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_le_of_ne (hle k) hk⟩⟩
      let p : Fin d := S.max' hne
      have hp_lt : w p < idx p := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
      have hp_max : ∀ k : Fin d, p < k → w k = idx k := fun k hpk ↦ by
        by_contra hwk
        exact not_le_of_gt hpk (Finset.le_max' S k
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_le_of_ne (hle k) hwk⟩))
      let j : Fin n := ⟨(w p).val + 1, lt_of_le_of_lt (Fin.lt_def.mp hp_lt) (idx p).isLt⟩
      let w' : Fin d → Fin n := Function.update w p j
      have hw'_le : ∀ k : Fin d, w' k ≤ idx k := fun k ↦ by
        by_cases hkp : k = p
        · subst hkp; simp only [w', Function.update_self, Fin.le_def, j]; exact Fin.lt_def.mp hp_lt
        · simp only [w', Function.update_of_ne hkp]; exact hle k
      have hw'_sp : Fin.IsTSpreadTuple t w' := Fin.isTSpreadTuple_iff_forall_succ.mpr
          fun j₁ j₂ hj_succ ↦ by
        have hj_ne : j₁ ≠ j₂ := fun h ↦ by subst h; omega
        by_cases hj₁ : j₁ = p
        · subst hj₁; have hp_lt_j₂ : p < j₂ := Fin.lt_def.mpr (by omega)
          simp only [w', Function.update_self, Function.update_of_ne hj_ne.symm,
            hp_max j₂ hp_lt_j₂, j]
          exact le_trans (Nat.add_le_add_right (Fin.lt_def.mp hp_lt) t) (hidx.2 p j₂ hj_succ)
        · simp only [w', Function.update_of_ne hj₁]
          by_cases hj₂ : j₂ = p
          · subst hj₂; simp only [Function.update_self, j]
            exact le_trans (hw.2 j₁ p hj_succ) (Nat.le_succ _)
          · simp only [Function.update_of_ne hj₂]; exact hw.2 j₁ j₂ hj_succ
      have hM_lt : (∑ k : Fin d, ((idx k).val - (w' k).val)) < M := by
        rw [← hsum]; refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨p, Finset.mem_univ p, ?_⟩
        · by_cases hkp : k = p
          · subst hkp; simp only [w', Function.update_self, j]; omega
          · simp only [w', Function.update_of_ne hkp]; exact le_rfl
        · simp only [w', Function.update_self, j]
          have hplt : (w p).val < (idx p).val := Fin.lt_def.mp hp_lt; omega
      have hw'_mem := monomial_tupleToExp_mem_aux hidx hI hu _ w' hw'_sp hw'_le rfl
      have hexch : Finsupp.tupleToExp w' - Finsupp.single j 1 + Finsupp.single (w p) 1 =
          Finsupp.tupleToExp w := by
        have hsplit' : Finsupp.tupleToExp w' =
            (∑ k ∈ Finset.univ.erase p, Finsupp.single (w k) 1) + Finsupp.single j 1 := by
          rw [Finsupp.tupleToExp_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), add_comm]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ by
            rw [show w' k = w k from Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _])
            (by simp [w'])
        rw [hsplit', add_tsub_cancel_right, Finsupp.tupleToExp_def,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ p), add_comm]
      exact hexch ▸ hI.monomial_sub_single_add_mem hw'_mem (Fin.lt_def.mpr (Nat.lt_succ_self _))
        (hexch.symm ▸ hw.isTSpreadExp_tupleToExp)
termination_by M => M

/-- **Minimality of `Fin.tSpreadBorelFinset`.** Every `t`-spread strongly stable ideal `I`
containing `tupleMonomial R idx` (`Fin.IsTSpreadTuple t idx`) contains
`monomial (Finsupp.tupleToExp w) 1` for every `t`-spread `w ≤ idx`. -/
theorem monomial_tupleToExp_mem_of_isTSpreadStronglyStable {idx w : Fin d → Fin n}
    (hidx : Fin.IsTSpreadTuple t idx) (hw : Fin.IsTSpreadTuple t w)
    (hle : ∀ k : Fin d, w k ≤ idx k) {I : Ideal (MvPolynomial (Fin n) R)}
    (hI : IsTSpreadStronglyStable t I) (hu : tupleMonomial R idx ∈ I) :
    monomial (Finsupp.tupleToExp w) (1 : R) ∈ I :=
  monomial_tupleToExp_mem_aux hidx hI hu _ w hw hle rfl

/-- Every `t`-spread strongly stable ideal containing `tupleMonomial R idx` (`t`-spread `idx`)
contains the ideal spanned by `Fin.tSpreadBorelFinset t idx`. -/
theorem span_tSpreadBorelFinset_le_of_isTSpreadStronglyStable {idx : Fin d → Fin n}
    (hidx : Fin.IsTSpreadTuple t idx) {I : Ideal (MvPolynomial (Fin n) R)}
    (hI : IsTSpreadStronglyStable t I) (hu : tupleMonomial R idx ∈ I) :
    Ideal.span ((fun α ↦ monomial α (1 : R)) ''
      (Fin.tSpreadBorelFinset t idx : Set (Fin n →₀ ℕ))) ≤ I := by
  rw [Ideal.span_le]; rintro _ ⟨α, hα, rfl⟩
  obtain ⟨w, hw, hle, rfl⟩ := Fin.mem_tSpreadBorelFinset_iff.mp hα
  exact monomial_tupleToExp_mem_of_isTSpreadStronglyStable hidx hw hle hI hu

/-- **Explicit span formula for `B_t(u)`.** For `t`-spread `idx : Fin d → Fin n`,
`tSpreadBorel t (tupleMonomial R idx)` equals the span of `Fin.tSpreadBorelFinset t idx`. -/
theorem tSpreadBorel_tupleMonomial_eq_span {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    tSpreadBorel t (tupleMonomial R idx) = Ideal.span ((fun α ↦ monomial α (1 : R)) ''
      (Fin.tSpreadBorelFinset t idx : Set (Fin n →₀ ℕ))) :=
  le_antisymm (tSpreadBorel_le (isTSpreadStronglyStable_span_tSpreadBorelFinset idx)
    (tupleMonomial_mem_span_tSpreadBorelFinset hidx))
    (le_sInf fun _ ⟨hI, hu⟩ ↦ span_tSpreadBorelFinset_le_of_isTSpreadStronglyStable hidx hI hu)

/-- For `t`-spread `idx`, `tSpreadBorel t (tupleMonomial R idx)` is `t`-spread strongly stable. -/
theorem isTSpreadStronglyStable_tSpreadBorel_tupleMonomial {idx : Fin d → Fin n}
    (hidx : Fin.IsTSpreadTuple t idx) :
    IsTSpreadStronglyStable t (tSpreadBorel t (tupleMonomial R idx)) := by
  rw [tSpreadBorel_tupleMonomial_eq_span hidx]
  exact isTSpreadStronglyStable_span_tSpreadBorelFinset idx

/-- For `t`-spread `idx`, `tSpreadBorel t (tupleMonomial R idx)` is the least `t`-spread strongly
stable ideal containing `tupleMonomial R idx`. -/
theorem isLeast_tSpreadBorel_tupleMonomial {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    IsLeast {I | IsTSpreadStronglyStable t I ∧ tupleMonomial R idx ∈ I}
      (tSpreadBorel t (tupleMonomial R idx)) :=
  ⟨⟨isTSpreadStronglyStable_tSpreadBorel_tupleMonomial hidx,
    mem_tSpreadBorel_self t (tupleMonomial R idx)⟩, fun _ hI ↦ sInf_le hI⟩

/-- For `t`-spread `α`, `tSpreadBorel t (monomial α 1)` is `t`-spread strongly stable. -/
theorem isTSpreadStronglyStable_tSpreadBorel_monomial {α : Fin n →₀ ℕ} (hα : α.IsTSpreadExp t) :
    IsTSpreadStronglyStable t (tSpreadBorel t (monomial α (1 : R))) := by
  obtain ⟨idx, hidx, heq⟩ := hα; rw [← heq, ← tupleMonomial_eq_monomial]
  exact isTSpreadStronglyStable_tSpreadBorel_tupleMonomial hidx

/-- For `t`-spread `α`, `tSpreadBorel t (monomial α 1)` is the least `t`-spread strongly stable
ideal containing `monomial α 1`. -/
theorem isLeast_tSpreadBorel_monomial {α : Fin n →₀ ℕ} (hα : α.IsTSpreadExp t) :
    IsLeast {I | IsTSpreadStronglyStable t I ∧ monomial α (1 : R) ∈ I}
      (tSpreadBorel t (monomial α (1 : R))) :=
  ⟨⟨isTSpreadStronglyStable_tSpreadBorel_monomial hα,
    mem_tSpreadBorel_self t (monomial α 1)⟩, fun _ hI ↦ sInf_le hI⟩

/-- **Minimal monomial generators of `B_t(u)`.** Over `[Nontrivial R]`, for `t`-spread `idx`,
`minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)) = Fin.tSpreadBorelFinset t idx`. -/
@[grind =] theorem minimalMonomialFinset_tSpreadBorel_tupleMonomial [Nontrivial R]
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    minimalMonomialFinset (tSpreadBorel t (tupleMonomial R idx)) =
      Fin.tSpreadBorelFinset t idx := by
  apply Finset.coe_inj.mp; rw [coe_minimalMonomialFinset]
  exact Eq.symm <| ((isTSpreadStronglyStable_tSpreadBorel_tupleMonomial hidx).isMonomialIdeal
    |>.eq_minimalMonomialExponents_iff).mpr
    ⟨Fin.isAntichain_tSpreadBorelFinset idx, tSpreadBorel_tupleMonomial_eq_span hidx⟩

/-- Over `[Nontrivial R]`, for `t`-spread `idx`, `minimalMonomialExponents` of
`tSpreadBorel t (tupleMonomial R idx)` is `Fin.tSpreadBorelFinset t idx`. -/
theorem minimalMonomialExponents_tSpreadBorel_tupleMonomial [Nontrivial R] {idx : Fin d → Fin n}
    (hidx : Fin.IsTSpreadTuple t idx) :
    minimalMonomialExponents (tSpreadBorel t (tupleMonomial R idx)) =
      (Fin.tSpreadBorelFinset t idx : Set (Fin n →₀ ℕ)) := by
  rw [← coe_minimalMonomialFinset, minimalMonomialFinset_tSpreadBorel_tupleMonomial hidx]

end TupleCharacterization

/-- **Degree-`1` specialization of `B_t(x_i)`.** For every `t : ℕ` and `i : Fin n`,
`tSpreadBorel t (X i)` is the variable ideal generated by `{X k | k ≤ i}`. -/
@[simp, grind =] theorem tSpreadBorel_X (t : ℕ) (i : Fin n) :
    tSpreadBorel t (X i : MvPolynomial (Fin n) R) =
      Ideal.span ((fun k : Fin n ↦ (X k : MvPolynomial (Fin n) R)) '' {k : Fin n | k ≤ i}) := by
  let idx : Fin 1 → Fin n := fun _ ↦ i
  have hu : tupleMonomial R idx = (X i : MvPolynomial (Fin n) R) := by
    rw [tupleMonomial_def, Fin.prod_univ_one]
  rw [← hu, tSpreadBorel_tupleMonomial_eq_span (Fin.isTSpreadTuple_fin_one t idx)]; congr 1; ext p
  simp only [Set.mem_image, Finset.mem_coe, Fin.mem_tSpreadBorelFinset_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨w, _, hw_le, hrfl⟩, hp⟩ ↦ ⟨w 0, hw_le 0, by rw [← hp, ← hrfl]; simp [X]⟩,
    fun ⟨k, hk, hp⟩ ↦ ⟨Finsupp.single k 1,
      ⟨fun _ ↦ k, Fin.isTSpreadTuple_fin_one t _, fun _ ↦ hk, by simp⟩, by rw [← hp]; rfl⟩⟩

/-- `I` is `t`-spread principal Borel if `I = tSpreadBorel t (monomial α 1)` for some
`α ∈ minimalMonomialExponents I`. -/
def IsTSpreadPrincipalBorel (t : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) : Prop :=
  ∃ α ∈ minimalMonomialExponents I, I = tSpreadBorel t (monomial α 1)

lemma isTSpreadPrincipalBorel_def (t : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) :
    IsTSpreadPrincipalBorel t I =
      (∃ α ∈ minimalMonomialExponents I, I = tSpreadBorel t (monomial α 1)) := rfl

@[grind =] lemma isTSpreadPrincipalBorel_iff {t : ℕ} {I : Ideal (MvPolynomial (Fin n) R)} :
    IsTSpreadPrincipalBorel t I ↔
      ∃ α ∈ minimalMonomialExponents I, I = tSpreadBorel t (monomial α 1) := Iff.rfl

/-- Over `[Nontrivial R]`, `tSpreadBorel t (tupleMonomial R idx)` is `t`-spread principal Borel for
every `t`-spread tuple `idx`. -/
theorem isTSpreadPrincipalBorel_tSpreadBorel_tupleMonomial [Nontrivial R] {d t : ℕ}
    {idx : Fin d → Fin n} (hidx : Fin.IsTSpreadTuple t idx) :
    IsTSpreadPrincipalBorel t (tSpreadBorel t (tupleMonomial R idx)) :=
  ⟨Finsupp.tupleToExp idx,
    (minimalMonomialExponents_tSpreadBorel_tupleMonomial (R := R) hidx).symm ▸
      Fin.tupleToExp_mem_tSpreadBorelFinset hidx,
    by rw [tupleMonomial_eq_monomial]⟩

end TSpreadBorel

/-! ### 3. Concrete `Fin 4` benchmark witnesses -/

section Witnesses
variable {R : Type*} [CommSemiring R] [Nontrivial R]

private lemma isTSpreadTuple_two_iff {n t : ℕ} {w : Fin 2 → Fin n} :
    Fin.IsTSpreadTuple t w ↔ (w 0).val + t ≤ (w 1).val := by
  rw [Fin.isTSpreadTuple_iff_forall_succ]; refine ⟨fun h ↦ h 0 1 rfl, fun h j₁ j₂ hj ↦ ?_⟩
  obtain rfl : j₁ = 0 := Fin.ext (by omega); obtain rfl : j₂ = 1 := Fin.ext (by omega); exact h

private lemma card_minimalMonomialFinset_tSpreadBorel_pair {t : ℕ} {a b : Fin 4}
    (hab : a.val + t ≤ b.val) {G : Finset (Fin 2 → Fin 4)}
    (hG : ∀ w : Fin 2 → Fin 4, ((w 0).val + t ≤ (w 1).val ∧ w 0 ≤ a ∧ w 1 ≤ b) ↔
      ![w 0, w 1] ∈ G) (hmono : ∀ w ∈ G, Monotone w) :
    (minimalMonomialFinset (tSpreadBorel t (X a * X b : MvPolynomial (Fin 4) R))).card =
      G.card := by
  have hidx : Fin.IsTSpreadTuple t (![a, b] : Fin 2 → Fin 4) := isTSpreadTuple_two_iff.mpr hab
  have hu : tupleMonomial R (![a, b] : Fin 2 → Fin 4) = X a * X b := by
    rw [tupleMonomial_def, Fin.prod_univ_two]; rfl
  have hG_eq : Fin.tSpreadBorelFinset t (![a, b] : Fin 2 → Fin 4) = G.image Finsupp.tupleToExp := by
    ext α; simp only [Fin.mem_tSpreadBorelFinset_iff, Finset.mem_image, isTSpreadTuple_two_iff,
      Fin.forall_fin_two]
    exact exists_congr fun w ↦ by
      have hw : w = ![w 0, w 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      rw [← and_assoc]; exact and_congr_left fun _ ↦ (hG w).trans (by conv_lhs => rw [← hw])
  have hinj : Set.InjOn (Finsupp.tupleToExp : (Fin 2 → Fin 4) → Fin 4 →₀ ℕ) (G : Set _) :=
    fun _ hw₁ _ hw₂ heq ↦ (Finsupp.tupleToExp_eq_iff_of_monotone (hmono _ hw₁) (hmono _ hw₂)).mp heq
  rw [← hu, minimalMonomialFinset_tSpreadBorel_tupleMonomial hidx, hG_eq,
    Finset.card_image_of_injOn hinj]

/-- **Concrete `Fin 4` benchmark (`t = 1`).** Over `[Nontrivial R]`, `B_1(X 2 * X 3)` in
`MvPolynomial (Fin 4) R` has `6` minimal monomial generators. -/
theorem card_minimalMonomialFinset_tSpreadBorel_fin_four :
    (minimalMonomialFinset
      (tSpreadBorel 1 (X (2 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) R))).card = 6 :=
  card_minimalMonomialFinset_tSpreadBorel_pair (by decide)
    (G := {![0, 1], ![0, 2], ![0, 3], ![1, 2], ![1, 3], ![2, 3]}) (by decide) (by decide)

/-- **Concrete `Fin 4` benchmark (`t = 2`).** Over `[Nontrivial R]`, `B_2(X 1 * X 3)` in
`MvPolynomial (Fin 4) R` has `3` minimal monomial generators (`X 0 * X 2`, `X 0 * X 3`, `X 1 * X 3`)
and excludes `X 0 * X 1`. -/
theorem card_minimalMonomialFinset_tSpreadBorel_two_fin_four :
    (minimalMonomialFinset
      (tSpreadBorel 2 (X (1 : Fin 4) * X (3 : Fin 4) : MvPolynomial (Fin 4) R))).card = 3 :=
  card_minimalMonomialFinset_tSpreadBorel_pair (by decide)
    (G := {![0, 2], ![0, 3], ![1, 3]}) (by decide) (by decide)

/-- **Negative stability witness.** Over `[Nontrivial R]`, `Ideal.span {X 1 * X 3}` in
`MvPolynomial (Fin 4) R` is a `2`-spread monomial ideal that is *not* `2`-spread strongly stable. -/
theorem not_isTSpreadStronglyStable_span_X_one_mul_X_three :
    ¬ IsTSpreadStronglyStable 2
      (Ideal.span ({X (1 : Fin 4) * X (3 : Fin 4)} : Set (MvPolynomial (Fin 4) R))) := by
  intro hstab; let idx : Fin 2 → Fin 4 := ![1, 3]; let w : Fin 2 → Fin 4 := ![0, 3]
  have hu : tupleMonomial R idx = X (1 : Fin 4) * X (3 : Fin 4) := by
    rw [tupleMonomial_def, Fin.prod_univ_two]; rfl
  have hw_mem := monomial_tupleToExp_mem_of_isTSpreadStronglyStable
    (isTSpreadTuple_two_iff.mpr (by decide) : Fin.IsTSpreadTuple 2 idx)
    (isTSpreadTuple_two_iff.mpr (by decide) : Fin.IsTSpreadTuple 2 w) (by decide) hstab
    (hu ▸ Ideal.subset_span (Set.mem_singleton _))
  rw [← hu, tupleMonomial_eq_monomial, ← Set.image_singleton (f := fun α ↦ monomial α (1 : R)),
    mem_ideal_span_monomial_image] at hw_mem
  have hsupp : Finsupp.tupleToExp w ∈ (monomial (Finsupp.tupleToExp w) (1 : R)).support := by
    classical rw [support_monomial, ite_eq_right one_ne_zero]; simp
  obtain ⟨_, hα, hle_exp⟩ := hw_mem _ hsupp; rw [Set.mem_singleton_iff] at hα; subst hα
  have h1 : Finsupp.tupleToExp (![1, 3] : Fin 2 → Fin 4) 1 ≤
      Finsupp.tupleToExp (![0, 3] : Fin 2 → Fin 4) 1 := hle_exp 1
  simp only [Finsupp.tupleToExp_apply] at h1
  have hlhs : (Finset.univ.filter fun j : Fin 2 ↦ (![1, 3] : Fin 2 → Fin 4) j = 1).card = 1 := by
    decide
  have hrhs : (Finset.univ.filter fun j : Fin 2 ↦ (![0, 3] : Fin 2 → Fin 4) j = 1).card = 0 := by
    decide
  rw [hlhs, hrhs] at h1; omega

end Witnesses

end MvPolynomial
