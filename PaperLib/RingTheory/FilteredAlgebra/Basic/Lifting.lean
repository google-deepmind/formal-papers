module

public import PaperLib.RingTheory.FilteredAlgebra.Basic.Degree
public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import Mathlib.Algebra.DualNumber

/-!
# Domain, Unit, Noetherian, and Left Ore Lifting Theorems and Separation Witnesses

Building on `PaperLib.RingTheory.FilteredAlgebra.Basic.Degree`, this module proves the classical
lifting theorems from the associated graded algebra `AssociatedGraded F` to a filtered algebra `A`,
Tamari's subexponential dimension-growth criterion for left Ore domains, and concrete separation
witnesses on polynomials and dual numbers:

1. **Domain and unit lifting**: three-way equivalence (`noZeroDivisors_associatedGraded_tfae`)
   between `NoZeroDivisors (AssociatedGraded F)`, exact degree additivity
   `degree F (a * b) = degree F a + degree F b`, and `NoZeroDivisors A` plus leading-symbol
   multiplicativity; domain lifting (`isDomain_associatedGraded_iff`,
   `isDomain_of_associatedGraded`); and unit degree rigidity (`degree_unit_eq_zero`,
   `unit_mem_zero`).
2. **Initial-ideal reflection, left Noetherian, and left Ore lifting**:
   `eq_of_le_of_initialIdeal_eq`, `isNoetherianRing_of_associatedGraded`, and
   `isLeftOreDomain_of_associatedGraded`.
3. **Tamari's subexponential growth criterion**:
   `isLeftOreDomain_of_finrank_growth` over a field `k`.
4. **Separation witnesses**:
   polynomial degree filtration `polyDegreeFiltration`, failure of ungraded injectivity without
   exhaustivity (`bijective_mapAssociatedGraded_aeval_zero_and_not_injective`), failure of graded
   injectivity without strictness (`not_injective_mapAssociatedGraded_id_to_trivial`), and
   nilpotent symbols and positive-degree units on dual numbers (`dualNumberFiltration`,
   `dualNumberFiltration_nilpotent_symbol_and_pos_unit_degree`).

## Main declarations

- `Algebra.Filtration.noZeroDivisors_associatedGraded_tfae`,
  `Algebra.Filtration.noZeroDivisors_associatedGraded_iff`,
  `Algebra.Filtration.noZeroDivisors_of_associatedGraded`,
  `Algebra.Filtration.isDomain_associatedGraded_iff`,
  `Algebra.Filtration.isDomain_of_associatedGraded`,
  `Algebra.Filtration.degree_unit_eq_zero`, `Algebra.Filtration.unit_mem_zero`.
- `Algebra.Filtration.eq_of_le_of_initialIdeal_eq`,
  `Algebra.Filtration.isNoetherianRing_of_associatedGraded`,
  `Algebra.Filtration.isLeftOreDomain_of_associatedGraded`,
  `Algebra.Filtration.isLeftOreDomain_of_finrank_growth`.
- `Algebra.Filtration.polyDegreeFiltration`,
  `Algebra.Filtration.degree_polyDegreeFiltration_X_pow`,
  `Algebra.Filtration.isDomain_associatedGraded_polyDegreeFiltration`,
  `Algebra.Filtration.bijective_mapAssociatedGraded_aeval_zero_and_not_injective`,
  `Algebra.Filtration.not_injective_mapAssociatedGraded_id_to_trivial`,
  `Algebra.Filtration.dualNumberFiltration`,
  `Algebra.Filtration.dualNumberFiltration_nilpotent_symbol_and_pos_unit_degree`.

## References

* Vitor O. Ferreira, Érica Z. Fornaroli, Javier Sánchez, *Algebraic aspects of general free skew
  extensions of rings*, arXiv:2502.21058 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum Polynomial

namespace Algebra.Filtration

/-! ### Domain, unit, left Noetherian, and left Ore lifting theorems -/

section Lifting

variable {R A : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]

private lemma exists_max_deg_of_ne_zero (F : ℕ → Submodule R A) {u : AssociatedGraded F}
    (hu : u ≠ 0) :
    ∃ i : ℕ, u i ≠ 0 ∧ ∀ p > i, u p = 0 := by
  classical
  have hne : (DFinsupp.support u).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hu
    ext n
    by_contra hun
    have hmem : n ∈ DFinsupp.support u := (DFinsupp.mem_support_toFun u n).mpr hun
    rw [hemp] at hmem
    exact Finset.notMem_empty n hmem
  refine ⟨(DFinsupp.support u).max' hne,
    (DFinsupp.mem_support_toFun u _).mp (Finset.max'_mem _ hne), fun p hp ↦ ?_⟩
  by_contra hup
  exact not_le_of_gt hp (Finset.le_max' _ p ((DFinsupp.mem_support_toFun u p).mpr hup))

private lemma sum_of_eq_of_vanishing_above (F : ℕ → Submodule R A) (w : AssociatedGraded F)
    (m : ℕ) (hw : ∀ p > m, w p = 0) :
    w = ∑ p ∈ Finset.range (m + 1), DirectSum.of (GradedPiece F) p (w p) := by
  have heval : ∀ (s : Finset ℕ) (f : ℕ → AssociatedGraded F) (p : ℕ),
      (∑ x ∈ s, f x) p = ∑ x ∈ s, (f x) p := fun s f p ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
  ext p
  rw [heval]
  by_cases hp : p ≤ m
  · symm
    rw [Finset.sum_eq_single p]
    · exact DirectSum.of_eq_same p (w p)
    · intro p' _ hp'p
      exact DirectSum.of_eq_of_ne (β := GradedPiece F) p' p _ hp'p.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)) hnot
  · symm
    rw [Finset.sum_eq_zero]
    · exact (hw p (by omega)).symm
    · intro p' hp'
      have hp'p : p ≠ p' := by have := Finset.mem_range.mp hp'; omega
      exact DirectSum.of_eq_of_ne (β := GradedPiece F) p' p _ hp'p

private lemma mul_apply_of_vanishing_above (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    {u v : AssociatedGraded F} {i j : ℕ}
    (hu : ∀ p > i, u p = 0) (hv : ∀ q > j, v q = 0) :
    (u * v) (i + j) = gradedMul F i j (u i) (v j) := by
  have heval : ∀ (s : Finset ℕ) (f : ℕ → AssociatedGraded F) (p : ℕ),
      (∑ x ∈ s, f x) p = ∑ x ∈ s, (f x) p := fun s f p ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
  conv_lhs =>
    rw [sum_of_eq_of_vanishing_above F u i hu, sum_of_eq_of_vanishing_above F v j hv,
      Finset.sum_mul]
  rw [heval, Finset.sum_eq_single i]
  · rw [Finset.mul_sum, heval, Finset.sum_eq_single j]
    · rw [DirectSum.of_mul_of, DirectSum.of_eq_same]
      rfl
    · intro q hq hqj
      have hq_le : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_ne _ _ _ (by omega)
    · intro hnot; exact absurd (Finset.mem_range_succ_iff.mpr le_rfl) hnot
  · intro p hp hpi
    rw [Finset.mul_sum, heval]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    have hp_le : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hq_le : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_ne _ _ _ (by omega)
  · intro hnot; exact absurd (Finset.mem_range_succ_iff.mpr le_rfl) hnot

section ExhaustiveLifting

variable (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsExhaustive F]

/-- Three-way equivalence for absence of zero divisors on `AssociatedGraded F` under exhaustivity:
(1) `NoZeroDivisors (AssociatedGraded F)`,
(2) `∀ a b : A, degree F (a * b) = degree F a + degree F b`,
(3) `NoZeroDivisors A` and `leadingSymbol F (a * b) = leadingSymbol F a * leadingSymbol F b`. -/
theorem noZeroDivisors_associatedGraded_tfae :
    List.TFAE
      [NoZeroDivisors (AssociatedGraded F),
        ∀ a b : A, degree F (a * b) = degree F a + degree F b,
        NoZeroDivisors A ∧
          ∀ a b : A, leadingSymbol F (a * b) = leadingSymbol F a * leadingSymbol F b] := by
  tfae_have 1 → 3 := fun hNZD ↦ by
    refine ⟨⟨fun {a b} hab ↦ ?_⟩, fun a b ↦ ?_⟩
    · by_contra hne
      push Not at hne
      rcases hne with ⟨ha, hb⟩
      obtain ⟨i, hi⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp ha)
      obtain ⟨j, hj⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp hb)
      have hli := leadingSymbol_of_degree_eq_coe F hi.symm
      have hlj := leadingSymbol_of_degree_eq_coe F hj.symm
      have hmul : leadingSymbol F a * leadingSymbol F b = 0 := by
        rw [hli, hlj, symbol_mul_symbol, symbol_eq_zero_iff]
        change a * b ∈ prev F (i + j)
        rw [hab]
        exact (prev F (i + j)).zero_mem
      rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h0 | h0
      · exact ha ((leadingSymbol_eq_zero_iff F).mp h0)
      · exact hb ((leadingSymbol_eq_zero_iff F).mp h0)
    · rcases eq_or_ne a 0 with rfl | ha
      · simp
      rcases eq_or_ne b 0 with rfl | hb
      · simp
      obtain ⟨i, hi⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp ha)
      obtain ⟨j, hj⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp hb)
      have hli := leadingSymbol_of_degree_eq_coe F hi.symm
      have hlj := leadingSymbol_of_degree_eq_coe F hj.symm
      have hprod_ne : leadingSymbol F a * leadingSymbol F b ≠ 0 :=
        mul_ne_zero (mt (leadingSymbol_eq_zero_iff F).mp ha)
          (mt (leadingSymbol_eq_zero_iff F).mp hb)
      rw [hli, hlj, symbol_mul_symbol] at hprod_ne ⊢
      have hai : a ∈ F i := ((degree_eq_coe_iff F).mp hi.symm).1
      have hbj : b ∈ F j := ((degree_eq_coe_iff F).mp hj.symm).1
      have hnotprev : a * b ∉ prev F (i + j) := fun hp ↦
        hprod_ne ((symbol_eq_zero_iff F ⟨a * b, SetLike.mul_mem_graded hai hbj⟩).mpr hp)
      have hdeg_ab : degree F (a * b) = ↑(i + j) :=
        (degree_eq_coe_iff F).mpr ⟨SetLike.mul_mem_graded hai hbj, hnotprev⟩
      exact leadingSymbol_of_degree_eq_coe F hdeg_ab
  tfae_have 3 → 2 := fun ⟨hNZD, hlt⟩ a b ↦ by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    obtain ⟨i, hi⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp ha)
    obtain ⟨j, hj⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp hb)
    obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp hab)
    rw [← hi, ← hj, ← hk]
    change WithBot.some k = WithBot.some (i + j)
    rw [WithBot.coe_inj]
    have hsym := hlt a b
    rw [leadingSymbol_of_degree_eq_coe F hk.symm, leadingSymbol_of_degree_eq_coe F hi.symm,
      leadingSymbol_of_degree_eq_coe F hj.symm, symbol_mul_symbol] at hsym
    have hk_ne : leadingSymbol F (a * b) ≠ 0 := mt (leadingSymbol_eq_zero_iff F).mp hab
    rw [leadingSymbol_of_degree_eq_coe F hk.symm] at hk_ne
    by_contra hne
    have hcomp := congrArg (fun z : AssociatedGraded F ↦ z k) hsym
    rw [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same,
      symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ hne] at hcomp
    exact hk_ne (by rw [symbol_def, LinearMap.comp_apply, hcomp, map_zero])
  tfae_have 2 → 1 := fun hadd ↦ ⟨fun {u v} huv ↦ by
    by_contra hne
    push Not at hne
    rcases hne with ⟨hu, hv⟩
    obtain ⟨i, hui, hu_above⟩ := exists_max_deg_of_ne_zero F hu
    obtain ⟨j, hvj, hv_above⟩ := exists_max_deg_of_ne_zero F hv
    obtain ⟨a, ha⟩ := principalSymbol_surjective F i (u i)
    obtain ⟨b, hb⟩ := principalSymbol_surjective F j (v j)
    have ha_prev : a.val ∉ prev F i := fun hp ↦ hui (ha ▸ (principalSymbol_eq_zero_iff F a).mpr hp)
    have hb_prev : b.val ∉ prev F j := fun hp ↦ hvj (hb ▸ (principalSymbol_eq_zero_iff F b).mpr hp)
    have hdeg_a : degree F a.val = ↑i := (degree_eq_coe_iff F).mpr ⟨a.property, ha_prev⟩
    have hdeg_b : degree F b.val = ↑j := (degree_eq_coe_iff F).mpr ⟨b.property, hb_prev⟩
    have hdeg_ab : degree F (a.val * b.val) = ((i + j : ℕ) : WithBot ℕ) := by
      rw [hadd, hdeg_a, hdeg_b]; rfl
    have hab_prev : a.val * b.val ∉ prev F (i + j) := ((degree_eq_coe_iff F).mp hdeg_ab).2
    have htop : gradedMul F i j (u i) (v j) ≠ 0 := by
      rw [← ha, ← hb, gradedMul_principalSymbol]
      exact mt (principalSymbol_eq_zero_iff F _).mp hab_prev
    exact htop (by
      rw [← mul_apply_of_vanishing_above F hu_above hv_above, huv, DirectSum.zero_apply])⟩
  tfae_finish

/-- Equivalence of `NoZeroDivisors (AssociatedGraded F)` with exact degree additivity. -/
theorem noZeroDivisors_associatedGraded_iff :
    NoZeroDivisors (AssociatedGraded F) ↔
      ∀ a b : A, degree F (a * b) = degree F a + degree F b := by
  exact (noZeroDivisors_associatedGraded_tfae F).out 1 2

/-- If `AssociatedGraded F` has no zero divisors and `F` is exhaustive, then `A` has no zero
divisors. -/
theorem noZeroDivisors_of_associatedGraded [h : NoZeroDivisors (AssociatedGraded F)] :
    NoZeroDivisors A := by
  have h3 : NoZeroDivisors A ∧
      ∀ a b : A, leadingSymbol F (a * b) = leadingSymbol F a * leadingSymbol F b :=
    ((noZeroDivisors_associatedGraded_tfae F).out 1 3).mp h
  exact h3.1

/-- For an exhaustive filtration `F`, `AssociatedGraded F` is a domain iff `A` is nontrivial and
`degree F (a * b) = degree F a + degree F b` for all `a b : A`. -/
theorem isDomain_associatedGraded_iff :
    IsDomain (AssociatedGraded F) ↔
      Nontrivial A ∧ ∀ a b : A, degree F (a * b) = degree F a + degree F b := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial, nontrivial_associatedGraded_iff F, and_comm,
    noZeroDivisors_associatedGraded_iff F]

/-- If `AssociatedGraded F` is a domain and `F` is exhaustive, then `A` is a domain. -/
theorem isDomain_of_associatedGraded [IsDomain (AssociatedGraded F)] : IsDomain A := by
  have hN : Nontrivial A := (nontrivial_associatedGraded_iff F).mp inferInstance
  have hNZD : NoZeroDivisors A := noZeroDivisors_of_associatedGraded F
  exact NoZeroDivisors.to_isDomain A

/-- **Unit degree rigidity**: when `F` is exhaustive and `AssociatedGraded F` is a domain, every
two-sided unit `u : Aˣ` has filtration degree `0` (hence `u.val ∈ F 0` and `u⁻¹.val ∈ F 0`). -/
theorem degree_unit_eq_zero [IsDomain (AssociatedGraded F)] (u : Aˣ) :
    degree F (u : A) = 0 := by
  have : IsDomain A := isDomain_of_associatedGraded F
  have hadd := (noZeroDivisors_associatedGraded_iff F).mp inferInstance (u : A) ↑u⁻¹
  rw [Units.mul_inv, degree_one F] at hadd
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp u.ne_zero)
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (mt (degree_eq_bot_iff F).mp u⁻¹.ne_zero)
  rw [← hm, ← hn] at hadd
  have hmn : m + n = 0 := Option.some.inj hadd.symm
  have hm0 : m = 0 := by omega
  exact hm.symm.trans (by simp [hm0])

/-- When `F` is exhaustive and `AssociatedGraded F` is a domain, every two-sided unit `u : Aˣ`
lies in the degree-`0` filtration step `F 0`. -/
theorem unit_mem_zero [IsDomain (AssociatedGraded F)] (u : Aˣ) : (u : A) ∈ F 0 :=
  (degree_le_coe_iff F (n := 0)).mp (le_of_eq (degree_unit_eq_zero F u))

/-- **Initial-ideal reflection**: for an exhaustive filtration `F`, if `I ≤ J` are left ideals of
`A` with `initialIdeal F I = initialIdeal F J`, then `I = J`. -/
theorem eq_of_le_of_initialIdeal_eq {I J : Ideal A} (hIJ : I ≤ J)
    (hin : initialIdeal F I = initialIdeal F J) : I = J := by
  refine le_antisymm hIJ ?_
  have hstep : ∀ (n : ℕ) ⦃a : A⦄, a ∈ F n → a ∈ J → a ∈ I := by
    intro n
    induction n with
    | zero =>
      intro a haF haJ
      have hmem : symbol F 0 ⟨a, haF⟩ ∈ initialIdeal F I :=
        hin ▸ symbol_mem_initialIdeal F haF haJ
      obtain ⟨b, hbI, hbu⟩ := (mem_initialIdeal_iff F I _).mp hmem 0
      simp only [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same] at hbu
      rw [← sub_eq_zero, ← map_sub, principalSymbol_eq_zero_iff, prev_zero,
        Submodule.mem_bot] at hbu
      have hab : a = b.val := sub_eq_zero.mp hbu
      exact hab ▸ hbI
    | succ n ih =>
      intro a haF haJ
      have hmem : symbol F (n + 1) ⟨a, haF⟩ ∈ initialIdeal F I :=
        hin ▸ symbol_mem_initialIdeal F haF haJ
      obtain ⟨b, hbI, hbu⟩ := (mem_initialIdeal_iff F I _).mp hmem (n + 1)
      simp only [symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_eq_same] at hbu
      rw [← sub_eq_zero, ← map_sub, principalSymbol_eq_zero_iff, prev_succ] at hbu
      have hdiff : a - b.val ∈ I := ih hbu (J.sub_mem haJ (hIJ hbI))
      simpa only [sub_add_cancel] using I.add_mem hdiff hbI
  intro a haJ
  obtain ⟨n, haF⟩ := exists_mem F a
  exact hstep n haF haJ

/-- **Left Noetherian lifting**: if `F` is exhaustive and `AssociatedGraded F` is left Noetherian,
then `A` is left Noetherian. -/
theorem isNoetherianRing_of_associatedGraded [IsNoetherianRing (AssociatedGraded F)] :
    IsNoetherianRing A := by
  rw [isNoetherianRing_iff, ← monotone_stabilizes_iff_noetherian]
  intro c
  let c' : ℕ →o Ideal (AssociatedGraded F) :=
    ⟨fun m ↦ initialIdeal F (c m), fun _ _ hij ↦ initialIdeal_mono F (c.monotone hij)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (isNoetherianRing_iff.mp (inferInstance : IsNoetherianRing (AssociatedGraded F))) c'
  refine ⟨N, fun m hm ↦ ?_⟩
  have heq : initialIdeal F (c N) = initialIdeal F (c m) := hN m hm
  exact eq_of_le_of_initialIdeal_eq F (c.monotone hm) heq

/-- **Left Ore domain lifting**: if `F` is exhaustive and `AssociatedGraded F` is a left Noetherian
domain, then `A` is a left Ore domain. -/
theorem isLeftOreDomain_of_associatedGraded [IsDomain (AssociatedGraded F)]
    [IsNoetherianRing (AssociatedGraded F)] : IsLeftOreDomain A := by
  have : IsDomain A := isDomain_of_associatedGraded F
  have : IsNoetherianRing A := isNoetherianRing_of_associatedGraded F
  exact IsNoetherianRing.isLeftOreDomain

end ExhaustiveLifting

end Lifting

/-! ### Tamari's subexponential dimension-growth criterion for left Ore domains -/

section TamariOre

/-- **Tamari's subexponential growth theorem**: if a domain `A` over a field `k` carries an
exhaustive filtration `F : ℕ → Submodule k A` such that for every `d ≥ 1` there exists `m : ℕ`
with `F (m + d)` finite-dimensional over `k` and `finrank k (F (m + d)) < 2 * finrank k (F m)`,
then `A` is a left Ore domain. -/
theorem isLeftOreDomain_of_finrank_growth {k A : Type*} [Field k] [Ring A] [IsDomain A]
    [_root_.Algebra k A] (F : ℕ → Submodule k A) [IsRingFiltration F (prev F)] [IsExhaustive F]
    (hgrowth : ∀ d : ℕ, 1 ≤ d → ∃ m : ℕ,
      Module.Finite k (F (m + d)) ∧ Module.finrank k (F (m + d)) < 2 * Module.finrank k (F m)) :
    IsLeftOreDomain A := by
  refine isLeftOreDomain_iff_exists_mul_eq.mpr fun a s ha hs ↦ ?_
  obtain ⟨da, hda⟩ := exists_mem F a
  obtain ⟨ds, hds⟩ := exists_mem F s
  let d := max 1 (max da ds)
  have hd1 : 1 ≤ d := le_max_left _ _
  have haF : a ∈ F d := mono F (le_trans (le_max_left da ds) (le_max_right 1 _)) hda
  have hsF : s ∈ F d := mono F (le_trans (le_max_right da ds) (le_max_right 1 _)) hds
  obtain ⟨m, hfin_md, hlt⟩ := hgrowth d hd1
  have hle_m : F m ≤ F (m + d) := mono F (Nat.le_add_right m d)
  have hfin_m : Module.Finite k (F m) :=
    Module.Finite.of_injective (Submodule.inclusion hle_m) (Submodule.inclusion_injective hle_m)
  let L : (F m × F m) →ₗ[k] F (m + d) :=
    { toFun := fun p ↦ ⟨p.1.val * a - p.2.val * s,
        (F (m + d)).sub_mem (SetLike.mul_mem_graded p.1.property haF)
            (SetLike.mul_mem_graded p.2.property hsF)⟩
      map_add' := fun p q ↦ Subtype.ext <| by
        change (p.1.val + q.1.val) * a - (p.2.val + q.2.val) * s =
          (p.1.val * a - p.2.val * s) + (q.1.val * a - q.2.val * s)
        rw [add_mul, add_mul, sub_add_sub_comm]
      map_smul' := fun r p ↦ Subtype.ext <| by
        change (r • p.1.val) * a - (r • p.2.val) * s = r • (p.1.val * a - p.2.val * s)
        rw [smul_mul_assoc, smul_mul_assoc, smul_sub] }
  have hdim_dom : Module.finrank k (F m × F m) = 2 * Module.finrank k (F m) := by
    rw [Module.finrank_prod, two_mul]
  have hker_pos : 0 < Module.finrank k (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hrange_le : Module.finrank k (LinearMap.range L) ≤ Module.finrank k (F (m + d)) :=
      Submodule.finrank_le (LinearMap.range L)
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨⟨⟨x, hxF⟩, ⟨y, hyF⟩⟩, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hxy : x * a = y * s := sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hmem))
  have hx_ne : x ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, mul_eq_zero] at hxy
    have hy0 : y = 0 := hxy.resolve_right hs
    exact hne (Prod.ext (Subtype.ext rfl) (Subtype.ext hy0))
  have hy_ne : y ≠ 0 := by
    rintro rfl
    rw [zero_mul, mul_eq_zero] at hxy
    exact hx_ne (hxy.resolve_right ha)
  exact ⟨x, y, hx_ne, hy_ne, hxy⟩

end TamariOre

/-! ### Concrete separation witnesses -/

section Witnesses

variable (R : Type*) [CommRing R]

/-- Polynomial degree filtration `D_n = Polynomial.degreeLE R n` on `R[X]`. -/
noncomputable def polyDegreeFiltration : ℕ → Submodule R R[X] := fun n ↦ Polynomial.degreeLE R n

/-- Definitional characterization of `polyDegreeFiltration R n` as `Polynomial.degreeLE R n`. -/
theorem polyDegreeFiltration_def (n : ℕ) :
    polyDegreeFiltration R n = Polynomial.degreeLE R n := by rfl

/-- Membership characterization of `polyDegreeFiltration R n`: `p ∈ polyDegreeFiltration R n` iff
`p.degree ≤ n`. -/
@[simp, grind =]
theorem mem_polyDegreeFiltration_iff {n : ℕ} {p : R[X]} :
    p ∈ polyDegreeFiltration R n ↔ p.degree ≤ n :=
  Polynomial.mem_degreeLE

/-- `SetLike.GradedOne` instance for `polyDegreeFiltration R`. -/
instance instGradedOnePolyDegreeFiltration : SetLike.GradedOne (polyDegreeFiltration R) where
  one_mem := Polynomial.mem_degreeLE.mpr (Polynomial.degree_one_le.trans (by simp))

/-- `SetLike.GradedMul` instance for `polyDegreeFiltration R`. -/
instance instGradedMulPolyDegreeFiltration : SetLike.GradedMul (polyDegreeFiltration R) where
  mul_mem {i j p q} hp hq := Polynomial.mem_degreeLE.mpr <|
    (Polynomial.degree_mul_le p q).trans <| by
      rw [Nat.cast_add]
      exact add_le_add (Polynomial.mem_degreeLE.mp hp) (Polynomial.mem_degreeLE.mp hq)

/-- `SetLike.GradedMonoid` instance for `polyDegreeFiltration R`. -/
instance instGradedMonoidPolyDegreeFiltration : SetLike.GradedMonoid (polyDegreeFiltration R) where

/-- `polyDegreeFiltration R` is an increasing ring filtration on `R[X]`. -/
instance instIsRingFiltrationPolyDegreeFiltration :
    IsRingFiltration (polyDegreeFiltration R) (prev (polyDegreeFiltration R)) :=
  isRingFiltration fun _ _ hmn _ hp ↦ Polynomial.mem_degreeLE.mpr <|
    (Polynomial.mem_degreeLE.mp hp).trans (Nat.cast_le.mpr hmn)

/-- `polyDegreeFiltration R` is exhaustive. -/
instance instIsExhaustivePolyDegreeFiltration : IsExhaustive (polyDegreeFiltration R) :=
  (isExhaustive_iff_forall_exists_mem (mono (polyDegreeFiltration R))).mpr fun p ↦
    ⟨p.natDegree, Polynomial.mem_degreeLE.mpr Polynomial.degree_le_natDegree⟩

/-- Over any nontrivial commutative ring `R`, `X ^ n : R[X]` has filtration degree `n`. -/
theorem degree_polyDegreeFiltration_X_pow [Nontrivial R] (n : ℕ) :
    degree (polyDegreeFiltration R) (Polynomial.X ^ n : R[X]) = n := by
  rw [degree_eq_coe_iff]
  refine ⟨(mem_polyDegreeFiltration_iff R).mpr (by simp), ?_⟩
  cases n with
  | zero => simp [prev_zero]
  | succ n =>
    rw [prev_succ, mem_polyDegreeFiltration_iff, Polynomial.degree_X_pow, Nat.cast_le]
    omega

/-- Over an integral domain `R`, `AssociatedGraded (polyDegreeFiltration R)` is a domain. -/
theorem isDomain_associatedGraded_polyDegreeFiltration [IsDomain R] :
    IsDomain (AssociatedGraded (polyDegreeFiltration R)) := by
  refine (isDomain_associatedGraded_iff (polyDegreeFiltration R)).mpr ⟨inferInstance, fun p q ↦ ?_⟩
  have hdeg : ∀ f : R[X], degree (polyDegreeFiltration R) f = f.degree := fun f ↦ by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    · obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (mt Polynomial.degree_eq_bot.mp hf)
      rw [← hn]
      refine (degree_eq_coe_iff (polyDegreeFiltration R)).mpr ⟨?_, ?_⟩
      · rw [mem_polyDegreeFiltration_iff, ← hn]
        exact le_rfl
      · cases n with
        | zero => simp [prev_zero, hf]
        | succ n =>
          rw [prev_succ, mem_polyDegreeFiltration_iff, ← hn]
          change ¬ WithBot.some (n + 1) ≤ WithBot.some n
          rw [WithBot.coe_le_coe]
          omega
  rw [hdeg, hdeg, hdeg, Polynomial.degree_mul]

/-- Scalar-filtration evaluation `R[X] →ₐ[R] R` at `0` is filtered with bijective associated graded
map, yet is not injective (showing exhaustivity cannot be dropped in isomorphism lifting). -/
theorem bijective_mapAssociatedGraded_aeval_zero_and_not_injective [Nontrivial R] :
    ∃ hφ : IsFilteredAlgHom (scalarFiltration R R[X]) (scalarFiltration R R)
        (Polynomial.aeval (0 : R)),
      Function.Bijective (mapAssociatedGraded hφ) ∧
        ¬ Function.Injective (Polynomial.aeval (0 : R) : R[X] →ₐ[R] R) ∧
        ¬ IsExhaustive (scalarFiltration R R[X]) := by
  have hφ : IsFilteredAlgHom (scalarFiltration R R[X]) (scalarFiltration R R)
      (Polynomial.aeval (0 : R)) := by
    rw [isFilteredAlgHom_iff]
    intro n p hp
    rw [scalarFiltration_apply, Submodule.one_eq_range] at hp ⊢
    rcases hp with ⟨r, rfl⟩
    exact ⟨r, by simp⟩
  refine ⟨hφ, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine (injective_mapAssociatedGraded_iff hφ).mpr fun n p hp hprev ↦ ?_
    cases n with
    | zero =>
      rw [scalarFiltration_apply, Submodule.one_eq_range] at hp
      rcases hp with ⟨r, rfl⟩
      rw [prev_zero, Submodule.mem_bot] at hprev ⊢
      have hr : r = 0 := by simpa using hprev
      simp [hr]
    | succ n =>
      simpa [prev_succ, scalarFiltration_apply] using hp
  · refine (surjective_mapAssociatedGraded_iff hφ).mpr fun n ↦ ?_
    refine le_antisymm
      (Submodule.map_le_iff_le_comap.mpr fun p hp ↦ (isFilteredAlgHom_iff _ _ _).mp hφ n hp)
      fun r _ ↦ ?_
    refine ⟨algebraMap R R[X] r, ?_, by simp⟩
    rw [scalarFiltration_apply, Submodule.one_eq_range]
    exact ⟨r, rfl⟩
  · intro hinj
    have hX : (Polynomial.aeval (0 : R)) (Polynomial.X : R[X]) =
        (Polynomial.aeval (0 : R)) (0 : R[X]) := by simp
    exact Polynomial.X_ne_zero (hinj hX)
  · intro hex
    obtain ⟨n, hn⟩ := @exists_mem R R[X] _ _ _ (scalarFiltration R R[X]) _ hex Polynomial.X
    rw [scalarFiltration_apply, Submodule.one_eq_range] at hn
    rcases hn with ⟨r, hr⟩
    have hc := congrArg (fun p : R[X] ↦ p.coeff 1) hr
    simp [Algebra.linearMap_apply] at hc

/-- Identity map `(R[X], polyDegreeFiltration R) →ₐ[R] (R[X], trivialFiltration R R[X])` is
filtered and bijective between exhaustive filtrations, yet its associated graded map is not
injective because it is not degree-reflecting. -/
theorem not_injective_mapAssociatedGraded_id_to_trivial [Nontrivial R] :
    ∃ hφ : IsFilteredAlgHom (polyDegreeFiltration R) (trivialFiltration R R[X])
        (AlgHom.id R R[X]),
      Function.Bijective (AlgHom.id R R[X]) ∧
        ¬ Function.Injective (mapAssociatedGraded hφ) := by
  have hφ : IsFilteredAlgHom (polyDegreeFiltration R) (trivialFiltration R R[X])
      (AlgHom.id R R[X]) :=
    (isFilteredAlgHom_iff _ _ _).mpr fun _ _ _ ↦ by simp [trivialFiltration_apply]
  refine ⟨hφ, Function.bijective_id, fun hinj ↦ ?_⟩
  have hrefl := (injective_mapAssociatedGraded_iff hφ).mp hinj 1
    ((mem_polyDegreeFiltration_iff R).mpr Polynomial.degree_X_le)
    (by simp [prev_succ, trivialFiltration_apply])
  rw [prev_succ, mem_polyDegreeFiltration_iff, Polynomial.degree_X] at hrefl
  exact absurd hrefl (by simp)

/-- Two-step filtration on `DualNumber R`: `F_0 = LinearMap.range (Algebra.linearMap R _)`
and `F_{n+1} = ⊤`. -/
def dualNumberFiltration : ℕ → Submodule R (DualNumber R)
  | 0 => LinearMap.range (Algebra.linearMap R (DualNumber R))
  | _ + 1 => ⊤

/-- Definitional characterization of `dualNumberFiltration R n`. -/
theorem dualNumberFiltration_def (n : ℕ) :
    dualNumberFiltration R n =
      match n with | 0 => LinearMap.range (Algebra.linearMap R (DualNumber R)) | _ + 1 => ⊤ := by
  rfl

/-- The degree-`0` step of `dualNumberFiltration R` is the image of `R` in `DualNumber R`. -/
@[simp, grind =]
theorem dualNumberFiltration_zero :
    dualNumberFiltration R 0 = LinearMap.range (Algebra.linearMap R (DualNumber R)) := by rfl

/-- Every positive-degree step of `dualNumberFiltration R` equals `⊤`. -/
@[simp, grind =]
theorem dualNumberFiltration_succ (n : ℕ) : dualNumberFiltration R (n + 1) = ⊤ := by rfl

/-- `SetLike.GradedMonoid` instance for `dualNumberFiltration R`. -/
instance instGradedMonoidDualNumberFiltration :
    SetLike.GradedMonoid (dualNumberFiltration R) where
  one_mem := ⟨1, map_one (algebraMap R (DualNumber R))⟩
  mul_mem {i j _ _} hx hy := by
    cases i with
    | zero =>
      cases j with
      | zero =>
        rcases hx with ⟨r, rfl⟩
        rcases hy with ⟨s, rfl⟩
        exact ⟨r * s, map_mul (algebraMap R (DualNumber R)) r s⟩
      | succ j => rw [Nat.zero_add, dualNumberFiltration_succ]; exact Submodule.mem_top
    | succ i => rw [Nat.succ_add, dualNumberFiltration_succ]; exact Submodule.mem_top

/-- `dualNumberFiltration R` is an increasing ring filtration on `DualNumber R`. -/
instance instIsRingFiltrationDualNumberFiltration :
    IsRingFiltration (dualNumberFiltration R) (prev (dualNumberFiltration R)) :=
  isRingFiltration fun i j hij ↦ by
    cases j with
    | zero => cases Nat.eq_zero_of_le_zero hij; exact le_rfl
    | succ j => rw [dualNumberFiltration_succ]; exact le_top

/-- `dualNumberFiltration R` is exhaustive. -/
instance instIsExhaustiveDualNumberFiltration : IsExhaustive (dualNumberFiltration R) :=
  (isExhaustive_iff_forall_exists_mem (mono (dualNumberFiltration R))).mpr fun _ ↦
    ⟨1, by rw [dualNumberFiltration_succ]; exact Submodule.mem_top⟩

/-- On `DualNumber R` (`[Nontrivial R]`), `symbol _ 1 ⟨eps, _⟩` is nonzero with square zero in
`AssociatedGraded (dualNumberFiltration R)`, and `1 + eps` is a unit of filtration degree `1`. -/
theorem dualNumberFiltration_nilpotent_symbol_and_pos_unit_degree [Nontrivial R] :
    ∃ heps : (DualNumber.eps : DualNumber R) ∈ dualNumberFiltration R 1,
      symbol (dualNumberFiltration R) 1 ⟨DualNumber.eps, heps⟩ ≠ 0 ∧
        symbol (dualNumberFiltration R) 1 ⟨DualNumber.eps, heps⟩ ^ 2 = 0 ∧
        ∃ u : (DualNumber R)ˣ, degree (dualNumberFiltration R) (u : DualNumber R) = 1 := by
  have heps : (DualNumber.eps : DualNumber R) ∈ dualNumberFiltration R 1 := by
    rw [dualNumberFiltration_succ]; exact Submodule.mem_top
  have heps_not_zero : (DualNumber.eps : DualNumber R) ∉ dualNumberFiltration R 0 := by
    rw [dualNumberFiltration_zero]
    rintro ⟨r, hr⟩
    have hsnd := congrArg TrivSqZeroExt.snd hr
    rw [Algebra.linearMap_apply, DualNumber.eps, TrivSqZeroExt.snd_inr] at hsnd
    have hsnd0 : (algebraMap R (DualNumber R) r).snd = 0 := rfl
    exact zero_ne_one (hsnd0.symm.trans hsnd)
  refine ⟨heps, ?_, ?_, ?_⟩
  · rw [ne_eq, symbol_eq_zero_iff, prev_succ]
    exact heps_not_zero
  · rw [sq, symbol_mul_symbol]
    refine (symbol_eq_zero_iff (dualNumberFiltration R) _).mpr ?_
    rw [prev_succ]
    change (DualNumber.eps * DualNumber.eps : DualNumber R) ∈ dualNumberFiltration R 1
    rw [DualNumber.eps_mul_eps]
    exact (dualNumberFiltration R 1).zero_mem
  · refine ⟨⟨1 + DualNumber.eps, 1 - DualNumber.eps, ?_, ?_⟩, ?_⟩
    · rw [add_mul, one_mul, mul_sub, mul_one, DualNumber.eps_mul_eps, sub_zero, sub_add_cancel]
    · rw [sub_mul, one_mul, mul_add, mul_one, DualNumber.eps_mul_eps, add_zero,
        add_sub_cancel_right]
    · change degree (dualNumberFiltration R) (1 + DualNumber.eps : DualNumber R) =
        ((1 : ℕ) : WithBot ℕ)
      rw [degree_eq_coe_iff]
      refine ⟨by rw [dualNumberFiltration_succ]; exact Submodule.mem_top,
        fun hmem ↦ heps_not_zero ?_⟩
      rw [prev_succ] at hmem
      simpa using (dualNumberFiltration R 0).sub_mem hmem (SetLike.one_mem_graded _)

end Witnesses

end Algebra.Filtration
