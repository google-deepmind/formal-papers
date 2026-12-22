module

public import PaperLib.Optimization.MonotoneOperator.SumRule

/-!
# Rockafellar's Sum Theorem for Full-Domain Maximally Monotone Operators

Compatibility module preserving the public API for Rockafellar's full-domain sum theorem on real
Hilbert spaces under standard Lean axioms. The canonical proofs of
`MonotoneOperator.IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ` and
`MonotoneOperator.IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_right` live in
`PaperLib.Optimization.MonotoneOperator.SumRule` and are publicly re-exported here, alongside the
non-vacuity and intersecting-domain sharpness witnesses below.

## Main declarations

- `MonotoneOperator.IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ` (re-exported from
  `PaperLib.Optimization.MonotoneOperator.SumRule`)
- `MonotoneOperator.IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_right` (re-exported from
  `PaperLib.Optimization.MonotoneOperator.SumRule`)
- `MonotoneOperator.exists_nontrivial_opAdd_effectiveDomain_eq_univ`
- `MonotoneOperator.exists_isMaximalMonotone_opAdd_not_isMaximalMonotone_of_inter_nonempty`

## References

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017 (Cor. 25.5(i)), DOI `10.1007/978-3-319-48311-5`.
- H. Brézis, *Opérateurs maximaux monotones et semi-groupes de contractions dans les espaces de
  Hilbert*, North-Holland, 1973, DOI `10.1016/s0304-0208(08)x7125-7`.
- F. E. Browder, *Nonlinear maximal monotone operators in Banach space*, Math. Ann. 175 (1968),
  89–113, DOI `10.1007/bf01418765`.
* Stephen Simons, *Touching multifunctions on a Hilbert space*, arXiv:2203.00106 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace MonotoneOperator

section Witnesses

/-- Nontrivial witness for `IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ`: on any nontrivial
real Hilbert space $H$, `opAdd (ofFun id) (convexNormalCone {0})` is maximally monotone while the
second summand does not have full domain. -/
theorem exists_nontrivial_opAdd_effectiveDomain_eq_univ (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ A B : H → Set H,
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
        effectiveDomain A = Set.univ ∧ effectiveDomain B ≠ Set.univ ∧
        IsMaximalMonotone (opAdd A B) := by
  obtain ⟨A, B, hA, hB, hdomA, hdomB, hAB, -, -⟩ :=
    exists_nontrivial_opAdd_isMaximalMonotone_strict_domain H
  exact ⟨B, A, hB, hA, hdomB, hdomA, opAdd_comm A B ▸ hAB⟩

/-- Sharpness witness for Rockafellar's sum theorem: on $\mathbb{R}^2$, two maximally monotone
normal cones $N_{C_1}$ and $N_{C_2}$ with intersecting domains $C_1 \cap C_2 = \{0\}$ (and neither
having full domain) can have a sum $N_{C_1} + N_{C_2}$ that is not maximally monotone. -/
theorem exists_isMaximalMonotone_opAdd_not_isMaximalMonotone_of_inter_nonempty :
    ∃ A B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧
        (effectiveDomain A ∩ effectiveDomain B).Nonempty ∧
        ¬ IsMaximalMonotone (opAdd A B) := by
  obtain ⟨A, B, hA, hB, -, -, hne, -, hnot⟩ :=
    exists_isMaximalMonotone_opAdd_not_isMaximalMonotone
  exact ⟨A, B, hA, hB, effectiveDomain_opAdd A B ▸ hne, hnot⟩

end Witnesses

end MonotoneOperator
