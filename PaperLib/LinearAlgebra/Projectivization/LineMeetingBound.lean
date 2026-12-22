module

public import PaperLib.LinearAlgebra.Projectivization.FlagKneser
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Line-Meeting Bounds in Three-Dimensional Finite Projective Space

This module develops exact subspace incidence counts, double-counting identities, and universal
upper bounds on the number of projective lines (2-dimensional subspaces) meeting a set of
projective points (1-dimensional subspaces) — and dually, lines contained in a set of projective
planes (3-dimensional subspaces) — in a 4-dimensional vector space $V$ over a finite field $F$ of
cardinality $q = \mathrm{Nat.card}\, F$, i.e., in $\mathrm{PG}(3, q)$.

Let $\theta_2 = q^2 + q + 1$. For any set $A$ of 1-dimensional subspaces of $V$, the exact
zero-error bound
$$N(A) \le \theta_2 + |A| q^2$$
on the number $N(A)$ of 2-dimensional subspaces meeting $A$ holds in four complementary regimes:
1. $|A| \ge \theta_2$ (trivial total-lines bound),
2. some 3-dimensional subspace $H$ contains at least $q + 1$ points of $A$ (hyperplane-pencil
   avoidance),
3. $|A| \le q + 1$ (Cauchy–Schwarz / second-moment variance bound),
4. every 3-dimensional subspace contains at most $q$ points of $A$ and $2|A| > q^2 + q$
   (plane-pencil degree cap plus second-moment bound).

In the remaining regime $2|A| \le q^2 + q$, averaging the planar avoiding-line bound across all
$(q + 1)(q^2 + 1)$ planes yields
$$2 N(A) \le 2\theta_2 + 2|A| q^2 + (q^2 - 2q),$$
which therefore holds unconditionally for every set $A$ of 1-dimensional subspaces. Applying
projective duality (`Submodule.dualAnnihilator`) gives the identical bound for the number of
2-dimensional subspaces contained in at least one plane from an arbitrary set $B$ of 3-dimensional
subspaces. The leading bound $\theta_2 + |A| q^2$ is sharp when $A$ is the set of $q + 1$ points
of a projective line.

## Main declarations

- **Exact incidence counts in $\dim_F V = 4$**: `Submodule.natCard_finrank_one_of_finrank_four`,
  `Submodule.natCard_finrank_two_of_finrank_four`,
  `Submodule.natCard_finrank_three_of_finrank_four`,
  `Submodule.natCard_finrank_two_ge_of_finrank_four`,
  `Submodule.natCard_finrank_three_ge_of_finrank_four`,
  `Submodule.natCard_finrank_three_ge_line_of_finrank_four`,
  `Submodule.natCard_finrank_two_le_plane`,
  `Submodule.natCard_finrank_two_between_point_plane`,
  `Submodule.natCard_finrank_two_ge_point_not_le_plane`.
- **Double-counting identities**: `Submodule.finsum_natCard_points_le_line`,
  `Submodule.finsum_natCard_points_le_line_mul_sub_one`,
  `Submodule.finsum_natCard_points_le_plane`,
  `Submodule.finsum_natCard_lines_le_plane_avoiding`.
- **Zero-error line-meeting bounds**: `Submodule.natCard_lines_meeting_le_of_theta_le`,
  `Submodule.natCard_lines_meeting_le_of_exists_plane_ge`,
  `Submodule.natCard_lines_meeting_le_of_natCard_le`,
  `Submodule.natCard_lines_meeting_le_of_forall_plane_le_of_gt`.
- **Planar avoidance, universal primal/dual bounds, and sharpness**:
  `Submodule.natCard_lines_le_plane_avoiding_ge`,
  `Submodule.two_mul_natCard_lines_meeting_le_of_two_mul_le`,
  `Submodule.two_mul_natCard_lines_meeting_le`,
  `Submodule.two_mul_natCard_lines_le_planes_le`,
  `Submodule.natCard_lines_meeting_line_eq`.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Klaus Metsch, *The chromatic number of a two families of generalized Kneser graphs related to
  finite generalized quadrangles and finite projective 3-spaces*, arXiv:2102.06688 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Submodule

/-! ### Private Combinatorial and Gaussian Binomial Helpers -/

private lemma qBinom_two_one_nat (q : ℕ) : qBinom q 2 1 = q + 1 := by
  simp [qBinom_succ_succ]

private lemma qBinom_three_one_nat (q : ℕ) : qBinom q 3 1 = q ^ 2 + q + 1 := by
  simp [qBinom_succ_succ]
  ring

private lemma qBinom_three_two_nat (q : ℕ) : qBinom q 3 2 = q ^ 2 + q + 1 := by
  simp [qBinom_succ_succ]
  ring

private lemma qBinom_four_one_nat (q : ℕ) : qBinom q 4 1 = (q + 1) * (q ^ 2 + 1) := by
  simp [qBinom_succ_succ]
  ring

private lemma qBinom_four_two_nat (q : ℕ) :
    qBinom q 4 2 = (q ^ 2 + 1) * (q ^ 2 + q + 1) := by
  rw [qBinom_succ_succ, qBinom_three_two_nat, qBinom_three_one_nat]
  ring

private lemma qBinom_four_three_nat (q : ℕ) : qBinom q 4 3 = (q + 1) * (q ^ 2 + 1) := by
  simp [qBinom_succ_succ]
  ring

private lemma finiteDimensional_of_finrank_four {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (hV : Module.finrank F V = 4) : FiniteDimensional F V :=
  Module.finite_of_finrank_pos (by omega)

private lemma two_le_natCard_field {F : Type*} [Field F] [Finite F] : 2 ≤ Nat.card F :=
  Finite.one_lt_card

private lemma natCard_subtype_and {α : Type*} (p q : α → Prop) :
    Nat.card {x : {a : α // p a} // q x.val} = Nat.card {a : α // p a ∧ q a} :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma natCard_subtype_and_comm {α : Type*} (p q : α → Prop) :
    Nat.card {a : α // p a ∧ q a} = Nat.card {a : α // q a ∧ p a} :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨x.val, x.property.2, x.property.1⟩
      invFun := fun y ↦ ⟨y.val, y.property.2, y.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma natCard_le_one_of_subsingleton {α : Type*} [Subsingleton α] : Nat.card α ≤ 1 := by
  have h := Nat.card_le_card_of_injective (fun _ : α ↦ ()) (fun _ _ _ ↦ Subsingleton.elim _ _)
  simpa using h

private lemma exists_ne_of_one_lt_natCard {α : Type*} (h : 1 < Nat.card α) :
    ∃ a b : α, a ≠ b := by
  by_contra hno
  push Not at hno
  have : Subsingleton α := ⟨hno⟩
  have hle := natCard_le_one_of_subsingleton (α := α)
  omega

private lemma finsum_const_of_finite {α : Type*} [Finite α] (c : ℕ) :
    (∑ᶠ _ : α, c) = Nat.card α * c := by
  cases nonempty_fintype α
  simp [finsum_eq_sum_of_fintype]

private lemma finsum_ite_const_of_finite {α : Type*} [Finite α] (p : α → Prop)
    [DecidablePred p] (c : ℕ) :
    (∑ᶠ a : α, if p a then c else 0) = Nat.card {a : α // p a} * c := by
  cases nonempty_fintype α
  simp [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_ite]

private lemma finsum_natCard_rel {α β : Type*} [Finite α] [Finite β] (r : α → β → Prop) :
    ∑ᶠ b : β, Nat.card {a : α // r a b} = ∑ᶠ a : α, Nat.card {b : β // r a b} := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  simp only [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  exact Finset.sum_comm

private lemma finsum_le_finsum_of_finite {α : Type*} [Finite α] {f g : α → ℕ}
    (h : ∀ a, f a ≤ g a) : ∑ᶠ a : α, f a ≤ ∑ᶠ a : α, g a := by
  cases nonempty_fintype α
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun a _ ↦ h a

private lemma finsum_add_of_finite {α : Type*} [Finite α] (f g : α → ℕ) :
    ∑ᶠ a : α, (f a + g a) = (∑ᶠ a : α, f a) + ∑ᶠ a : α, g a := by
  cases nonempty_fintype α
  simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]

private lemma finsum_mul_left_of_finite {α : Type*} [Finite α] (c : ℕ) (f : α → ℕ) :
    ∑ᶠ a : α, c * f a = c * ∑ᶠ a : α, f a := by
  cases nonempty_fintype α
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum]

private lemma natCard_prod_ne (α : Type*) [Finite α] :
    Nat.card {p : α × α // p.1 ≠ p.2} = Nat.card α * (Nat.card α - 1) := by
  classical
  have hsum : Nat.card {p : α × α // p.1 = p.2} + Nat.card {p : α × α // p.1 ≠ p.2} =
      Nat.card (α × α) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun p : α × α ↦ p.1 = p.2))
  have hdiag : Nat.card {p : α × α // p.1 = p.2} = Nat.card α :=
    Nat.card_congr
      { toFun := fun p ↦ p.val.1
        invFun := fun a ↦ ⟨(a, a), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hab⟩ ↦ Subtype.ext (Prod.ext rfl hab)
        right_inv := fun _ ↦ rfl }
  rw [hdiag, Nat.card_prod] at hsum
  cases hn : Nat.card α with
  | zero => simp [hn] at hsum; omega
  | succ k => rw [hn] at hsum; simp only [Nat.add_sub_cancel]; nlinarith

private lemma natCard_subtype_split {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {a : α // p a} + Nat.card {a : α // ¬ p a} = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p)

private lemma natCard_finrank_eq_one_le_line {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {L : Submodule F V}
    (hL : Module.finrank F L = 2) :
    Nat.card {P : Submodule F V // Module.finrank F P = 1 ∧ P ≤ L} = Nat.card F + 1 := by
  rw [natCard_subtype_and_comm, natCard_le_and_finrank_eq L 1, hL, qBinom_two_one_nat]

private lemma natCard_finrank_eq_one_le_plane {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {H : Submodule F V}
    (hH : Module.finrank F H = 3) :
    Nat.card {P : Submodule F V // Module.finrank F P = 1 ∧ P ≤ H} =
      Nat.card F ^ 2 + Nat.card F + 1 := by
  rw [natCard_subtype_and_comm, natCard_le_and_finrank_eq H 1, hH, qBinom_three_one_nat]

private lemma not_le_of_finrank_one_ne {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {P Q : Submodule F V} (hP : Module.finrank F P = 1) (hQ : Module.finrank F Q = 1)
    (hne : P ≠ Q) : ¬ Q ≤ P := by
  intro hle
  have : FiniteDimensional F P := Module.finite_of_finrank_pos (by omega)
  exact hne (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma finrank_sup_of_finrank_one_ne {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {P Q : Submodule F V} (hP : Module.finrank F P = 1)
    (hQ : Module.finrank F Q = 1) (hne : P ≠ Q) :
    Module.finrank F ↥(P ⊔ Q) = 2 := by
  have : Module.Finite F P := Module.finite_of_finrank_pos (by omega)
  have hnot := not_le_of_finrank_one_ne hP hQ hne
  have h := finrank_sup_of_finrank_eq_one (U := P) (P := Q) hQ hnot
  omega

private lemma eq_sup_of_finrank_two_of_points {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {P Q L : Submodule F V} (hP : Module.finrank F P = 1)
    (hQ : Module.finrank F Q = 1) (hne : P ≠ Q) (hL : Module.finrank F L = 2)
    (hPL : P ≤ L) (hQL : Q ≤ L) : P ⊔ Q = L := by
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  have hsup : Module.finrank F ↥(P ⊔ Q) = 2 := finrank_sup_of_finrank_one_ne hP hQ hne
  exact Submodule.eq_of_le_of_finrank_eq (sup_le hPL hQL) (by omega)

/-! ### 1. Exact Subspace Incidence Counts in 4-Dimensional Space -/

section IncidenceCounts

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- In a 4-dimensional vector space $V$ over a finite field $F$ of cardinality $q$, the number of
1-dimensional subspaces (projective points in $\mathrm{PG}(3, q)$) is $(q + 1)(q^2 + 1)$. -/
theorem natCard_finrank_one_of_finrank_four (hV : Module.finrank F V = 4) :
    Nat.card {P : Submodule F V // Module.finrank F P = 1} =
      (Nat.card F + 1) * (Nat.card F ^ 2 + 1) := by
  have := finiteDimensional_of_finrank_four hV
  rw [natCard_finrank_eq 1, hV, qBinom_four_one_nat]

/-- In a 4-dimensional vector space $V$ over a finite field $F$ of cardinality $q$, the number of
2-dimensional subspaces (projective lines in $\mathrm{PG}(3, q)$) is $(q^2 + 1)(q^2 + q + 1)$. -/
theorem natCard_finrank_two_of_finrank_four (hV : Module.finrank F V = 4) :
    Nat.card {L : Submodule F V // Module.finrank F L = 2} =
      (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have := finiteDimensional_of_finrank_four hV
  rw [natCard_finrank_eq 2, hV, qBinom_four_two_nat]

/-- In a 4-dimensional vector space $V$ over a finite field $F$ of cardinality $q$, the number of
3-dimensional subspaces (projective planes in $\mathrm{PG}(3, q)$) is $(q + 1)(q^2 + 1)$. -/
theorem natCard_finrank_three_of_finrank_four (hV : Module.finrank F V = 4) :
    Nat.card {H : Submodule F V // Module.finrank F H = 3} =
      (Nat.card F + 1) * (Nat.card F ^ 2 + 1) := by
  have := finiteDimensional_of_finrank_four hV
  rw [natCard_finrank_eq 3, hV, qBinom_four_three_nat]

private lemma natCard_finrank_eq_and_ge [FiniteDimensional F V] {U : Submodule F V} {d : ℕ} :
    Nat.card {W : Submodule F V // Module.finrank F W = Module.finrank F U + d ∧ U ≤ W} =
      qBinom (Nat.card F) (Module.finrank F V - Module.finrank F U) d := by
  have h := natCard_le_and_le_and_finrank_eq (le_top : U ≤ ⊤) d
  rw [finrank_top] at h
  rw [← h]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.val, x.property.2, le_top, x.property.1⟩
      invFun := fun y ↦ ⟨y.val, y.property.2.2, y.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- In a 4-dimensional vector space $V$ over a finite field $F$ of cardinality $q$, the number of
2-dimensional subspaces containing a given 1-dimensional subspace $P$ is $q^2 + q + 1$. -/
theorem natCard_finrank_two_ge_of_finrank_four (hV : Module.finrank F V = 4)
    {P : Submodule F V} (hP : Module.finrank F P = 1) :
    Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ P ≤ L} =
      Nat.card F ^ 2 + Nat.card F + 1 := by
  have := finiteDimensional_of_finrank_four hV
  have h := natCard_finrank_eq_and_ge (U := P) (d := 1)
  rwa [hV, hP, (by omega : 4 - 1 = 3), qBinom_three_one_nat] at h

/-- In a 4-dimensional vector space $V$ over a finite field $F$ of cardinality $q$, the number of
3-dimensional subspaces containing a given 1-dimensional subspace $P$ is $q^2 + q + 1$. -/
theorem natCard_finrank_three_ge_of_finrank_four (hV : Module.finrank F V = 4)
    {P : Submodule F V} (hP : Module.finrank F P = 1) :
    Nat.card {H : Submodule F V // Module.finrank F H = 3 ∧ P ≤ H} =
      Nat.card F ^ 2 + Nat.card F + 1 := by
  have := finiteDimensional_of_finrank_four hV
  have h := natCard_finrank_eq_and_ge (U := P) (d := 2)
  rwa [hV, hP, (by omega : 4 - 1 = 3), qBinom_three_two_nat] at h

/-- In a 4-dimensional vector space $V$ over a finite field $F$ of cardinality $q$, the number of
3-dimensional subspaces containing a given 2-dimensional subspace $L$ is $q + 1$. -/
theorem natCard_finrank_three_ge_line_of_finrank_four (hV : Module.finrank F V = 4)
    {L : Submodule F V} (hL : Module.finrank F L = 2) :
    Nat.card {H : Submodule F V // Module.finrank F H = 3 ∧ L ≤ H} = Nat.card F + 1 := by
  have := finiteDimensional_of_finrank_four hV
  have h := natCard_finrank_eq_and_ge (U := L) (d := 1)
  rwa [hV, hL, (by omega : 4 - 2 = 2), qBinom_two_one_nat] at h

/-- In a 4-dimensional vector space $V$ over a finite field $F$ of cardinality $q$, the number of
2-dimensional subspaces contained in a given 3-dimensional subspace $H$ is $q^2 + q + 1$. -/
theorem natCard_finrank_two_le_plane (hV : Module.finrank F V = 4)
    {H : Submodule F V} (hH : Module.finrank F H = 3) :
    Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ L ≤ H} =
      Nat.card F ^ 2 + Nat.card F + 1 := by
  have := finiteDimensional_of_finrank_four hV
  rw [natCard_subtype_and_comm, natCard_le_and_finrank_eq H 2, hH, qBinom_three_two_nat]

/-- In a 4-dimensional vector space $V$ over a finite field $F$ of cardinality $q$, given a
1-dimensional subspace $P$ contained in a 3-dimensional subspace $H$, the number of 2-dimensional
subspaces $L$ with $P \le L \le H$ is $q + 1$. -/
theorem natCard_finrank_two_between_point_plane (hV : Module.finrank F V = 4)
    {P H : Submodule F V} (hP : Module.finrank F P = 1) (hH : Module.finrank F H = 3)
    (hPH : P ≤ H) :
    Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ P ≤ L ∧ L ≤ H} =
      Nat.card F + 1 := by
  have := finiteDimensional_of_finrank_four hV
  have h := natCard_le_and_le_and_finrank_eq hPH 1
  rw [hH, hP, (by omega : 3 - 1 = 2), qBinom_two_one_nat] at h
  rw [← h]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.val, x.property.2.1, x.property.2.2, by omega⟩
      invFun := fun y ↦ ⟨y.val, by omega, y.property.1, y.property.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- In a 4-dimensional vector space $V$ over a finite field $F$ of cardinality $q$, given a
1-dimensional subspace $P$ contained in a 3-dimensional subspace $H$, the number of 2-dimensional
subspaces $L$ containing $P$ and not contained in $H$ is $q^2$. -/
theorem natCard_finrank_two_ge_point_not_le_plane (hV : Module.finrank F V = 4)
    {P H : Submodule F V} (hP : Module.finrank F P = 1) (hH : Module.finrank F H = 3)
    (hPH : P ≤ H) :
    Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ P ≤ L ∧ ¬ L ≤ H} =
      Nat.card F ^ 2 := by
  have := finiteDimensional_of_finrank_four hV
  have h := natCard_finrank_eq_succ_and_le_and_not_le (H := H) (A := P) (by omega) hPH
  rwa [hP, hH] at h

end IncidenceCounts

/-! ### 2. Double-Counting Identities -/

section DoubleCounting

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- First-moment point–line double counting in $\mathrm{PG}(3, q)$: summing $|A \cap L|$ over all
2-dimensional subspaces $L$ yields $|A|(q^2 + q + 1)$. -/
theorem finsum_natCard_points_le_line (hV : Module.finrank F V = 4)
    {A : Set (Submodule F V)} (hA : ∀ P ∈ A, Module.finrank F P = 1) :
    ∑ᶠ L : {L : Submodule F V // Module.finrank F L = 2},
      Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ L.val} =
      Nat.card A * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  have hrel := finsum_natCard_rel (α := A) (β := {L : Submodule F V // Module.finrank F L = 2})
    (fun P L ↦ P.val ≤ L.val)
  have hlhs :
      (∑ᶠ L : {L : Submodule F V // Module.finrank F L = 2},
        Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ L.val}) =
      ∑ᶠ L : {L : Submodule F V // Module.finrank F L = 2},
        Nat.card {P : A // P.val ≤ L.val} := by
    congr 1; ext L; exact (natCard_subtype_and (· ∈ A) (· ≤ L.val)).symm
  rw [hlhs, hrel]
  have hrhs :
      (∑ᶠ P : A, Nat.card {L : {L : Submodule F V // Module.finrank F L = 2} // P.val ≤ L.val}) =
      ∑ᶠ _ : A, (Nat.card F ^ 2 + Nat.card F + 1) := by
    congr 1; ext P
    rw [natCard_subtype_and (fun L : Submodule F V ↦ Module.finrank F L = 2) (P.val ≤ ·)]
    exact natCard_finrank_two_ge_of_finrank_four hV (hA P.val P.property)
  rw [hrhs, finsum_const_of_finite]

/-- Second-moment point–line double counting in $\mathrm{PG}(3, q)$: summing
$|A \cap L|(|A \cap L| - 1)$ over all 2-dimensional subspaces $L$ yields $|A|(|A| - 1)$. -/
theorem finsum_natCard_points_le_line_mul_sub_one (hV : Module.finrank F V = 4)
    {A : Set (Submodule F V)} (hA : ∀ P ∈ A, Module.finrank F P = 1) :
    ∑ᶠ L : {L : Submodule F V // Module.finrank F L = 2},
      Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ L.val} *
        (Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ L.val} - 1) =
      Nat.card A * (Nat.card A - 1) := by
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  let Pair := {p : A × A // p.1 ≠ p.2}
  let Line := {L : Submodule F V // Module.finrank F L = 2}
  have hrel := finsum_natCard_rel (α := Pair) (β := Line)
    (fun p L ↦ p.val.1.val ≤ L.val ∧ p.val.2.val ≤ L.val)
  have hlhs :
      (∑ᶠ L : Line,
        Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ L.val} *
          (Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ L.val} - 1)) =
      ∑ᶠ L : Line, Nat.card {p : Pair // p.val.1.val ≤ L.val ∧ p.val.2.val ≤ L.val} := by
    congr 1
    ext L
    rw [← natCard_prod_ne {P : Submodule F V // P ∈ A ∧ P ≤ L.val}]
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨⟨(⟨x.val.1.val, x.val.1.property.1⟩, ⟨x.val.2.val, x.val.2.property.1⟩),
          fun h ↦ x.property (Subtype.ext
              (Subtype.mk.inj h))⟩, ⟨x.val.1.property.2, x.val.2.property.2⟩⟩
        invFun := fun y ↦ ⟨(⟨y.val.val.1.val, y.val.val.1.property, y.property.1⟩,
            ⟨y.val.val.2.val, y.val.val.2.property, y.property.2⟩),
          fun h ↦ y.val.property (Subtype.ext (Subtype.mk.inj h))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hlhs, hrel]
  have hrhs :
      (∑ᶠ p : Pair, Nat.card {L : Line // p.val.1.val ≤ L.val ∧ p.val.2.val ≤ L.val}) =
      ∑ᶠ _ : Pair, (1 : ℕ) := by
    congr 1
    ext p
    have hne : p.val.1.val ≠ p.val.2.val := fun h ↦ p.property (Subtype.ext h)
    have hP1 := hA p.val.1.val p.val.1.property
    have hP2 := hA p.val.2.val p.val.2.property
    have : Unique {L : Line // p.val.1.val ≤ L.val ∧ p.val.2.val ≤ L.val} :=
      { default := ⟨⟨p.val.1.val ⊔ p.val.2.val, finrank_sup_of_finrank_one_ne hP1 hP2 hne⟩,
          ⟨le_sup_left, le_sup_right⟩⟩
        uniq := fun L ↦ by
          ext1; ext1
          exact (eq_sup_of_finrank_two_of_points hP1 hP2 hne L.val.property L.property.1
              L.property.2).symm }
    exact Nat.card_unique
  rw [hrhs, finsum_const_of_finite, mul_one, natCard_prod_ne]

/-- Point–plane double counting in $\mathrm{PG}(3, q)$: summing $|A \cap H|$ over all
3-dimensional subspaces $H$ yields $|A|(q^2 + q + 1)$. -/
theorem finsum_natCard_points_le_plane (hV : Module.finrank F V = 4)
    {A : Set (Submodule F V)} (hA : ∀ P ∈ A, Module.finrank F P = 1) :
    ∑ᶠ H : {H : Submodule F V // Module.finrank F H = 3},
      Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ H.val} =
      Nat.card A * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  have hrel := finsum_natCard_rel (α := A) (β := {H : Submodule F V // Module.finrank F H = 3})
    (fun P H ↦ P.val ≤ H.val)
  have hlhs :
      (∑ᶠ H : {H : Submodule F V // Module.finrank F H = 3},
        Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ H.val}) =
      ∑ᶠ H : {H : Submodule F V // Module.finrank F H = 3},
        Nat.card {P : A // P.val ≤ H.val} := by
    congr 1; ext H; exact (natCard_subtype_and (· ∈ A) (· ≤ H.val)).symm
  rw [hlhs, hrel]
  have hrhs :
      (∑ᶠ P : A, Nat.card {H : {H : Submodule F V // Module.finrank F H = 3} // P.val ≤ H.val}) =
      ∑ᶠ _ : A, (Nat.card F ^ 2 + Nat.card F + 1) := by
    congr 1; ext P
    rw [natCard_subtype_and (fun H : Submodule F V ↦ Module.finrank F H = 3) (P.val ≤ ·)]
    exact natCard_finrank_three_ge_of_finrank_four hV (hA P.val P.property)
  rw [hrhs, finsum_const_of_finite]

/-- Avoiding-line–plane double counting in $\mathrm{PG}(3, q)$: summing the number of lines in $H$
missing $A$ over all 3-dimensional subspaces $H$ yields $(q + 1)$ times the total number of lines
missing $A$. -/
theorem finsum_natCard_lines_le_plane_avoiding (hV : Module.finrank F V = 4)
    (A : Set (Submodule F V)) :
    ∑ᶠ H : {H : Submodule F V // Module.finrank F H = 3},
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ L ≤ H.val ∧ ∀ P ∈ A, ¬ P ≤ L} =
      (Nat.card F + 1) *
        Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∀ P ∈ A, ¬ P ≤ L} := by
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  let Avoid := {L : Submodule F V // Module.finrank F L = 2 ∧ ∀ P ∈ A, ¬ P ≤ L}
  let Plane := {H : Submodule F V // Module.finrank F H = 3}
  have hrel := finsum_natCard_rel (α := Avoid) (β := Plane) (fun L H ↦ L.val ≤ H.val)
  have hlhs :
      (∑ᶠ H : Plane,
        Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ L ≤ H.val ∧ ∀ P ∈ A, ¬ P ≤ L}) =
      ∑ᶠ H : Plane, Nat.card {L : Avoid // L.val ≤ H.val} := by
    congr 1
    ext H
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨⟨x.val, x.property.1, x.property.2.2⟩, x.property.2.1⟩
        invFun := fun y ↦ ⟨y.val.val, y.val.property.1, y.property, y.val.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hlhs, hrel]
  have hrhs :
      (∑ᶠ L : Avoid, Nat.card {H : Plane // L.val ≤ H.val}) = ∑ᶠ _ : Avoid, (Nat.card F + 1) := by
    congr 1; ext L
    rw [natCard_subtype_and (fun H : Submodule F V ↦ Module.finrank F H = 3) (L.val ≤ ·)]
    exact natCard_finrank_three_ge_line_of_finrank_four hV L.property.1
  rw [hrhs, finsum_const_of_finite, mul_comm]

end DoubleCounting

/-! ### 3. Exact Zero-Error Line-Meeting Bounds -/

section ExactCases

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private lemma natCard_lines_meeting_add_avoiding (hV : Module.finrank F V = 4)
    (A : Set (Submodule F V)) :
    Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L} +
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∀ P ∈ A, ¬ P ≤ L} =
      (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) := by
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  let Line := {L : Submodule F V // Module.finrank F L = 2}
  have hsplit := natCard_subtype_split (α := Line) (fun L ↦ ∃ P ∈ A, P ≤ L.val)
  have h1 : Nat.card {L : Line // ∃ P ∈ A, P ≤ L.val} =
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L} :=
    natCard_subtype_and (fun L : Submodule F V ↦ Module.finrank F L = 2)
      (fun L ↦ ∃ P ∈ A, P ≤ L)
  have h2 : Nat.card {L : Line // ¬ ∃ P ∈ A, P ≤ L.val} =
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∀ P ∈ A, ¬ P ≤ L} :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val, x.val.property, fun P hP hPL ↦ x.property ⟨P, hP, hPL⟩⟩
        invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, fun ⟨P, hP, hPL⟩ ↦ y.property.2 P hP hPL⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h1, h2, natCard_finrank_two_of_finrank_four hV] at hsplit
  exact hsplit

/-- **Case 1 (Large point set)**: if $q^2 + q + 1 \le |A|$, then the number of lines meeting $A$
satisfies the exact bound $N(A) \le (q^2 + q + 1) + |A| q^2$. -/
theorem natCard_lines_meeting_le_of_theta_le (hV : Module.finrank F V = 4)
    {A : Set (Submodule F V)} (hcard : Nat.card F ^ 2 + Nat.card F + 1 ≤ Nat.card A) :
    Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L} ≤
      (Nat.card F ^ 2 + Nat.card F + 1) + Nat.card A * Nat.card F ^ 2 := by
  have htot := natCard_lines_meeting_add_avoiding hV A
  have hle : (Nat.card F ^ 2 + 1) * (Nat.card F ^ 2 + Nat.card F + 1) ≤
      (Nat.card F ^ 2 + Nat.card F + 1) + Nat.card A * Nat.card F ^ 2 := by
    have hmul : (Nat.card F ^ 2 + Nat.card F + 1) * Nat.card F ^ 2 ≤
        Nat.card A * Nat.card F ^ 2 := Nat.mul_le_mul_right _ hcard
    linarith
  omega

/-- **Case 2 (Dense plane)**: if some 3-dimensional subspace $H$ contains at least $q + 1$ points
of $A$, then the number of lines meeting $A$ satisfies the exact bound
$N(A) \le (q^2 + q + 1) + |A| q^2$. -/
theorem natCard_lines_meeting_le_of_exists_plane_ge (hV : Module.finrank F V = 4)
    {A : Set (Submodule F V)} (hA : ∀ P ∈ A, Module.finrank F P = 1)
    (hplane : ∃ H : Submodule F V, Module.finrank F H = 3 ∧
      Nat.card F + 1 ≤ Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ H}) :
    Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L} ≤
      (Nat.card F ^ 2 + Nat.card F + 1) + Nat.card A * Nat.card F ^ 2 := by
  by_cases hbig : Nat.card F ^ 2 + Nat.card F + 1 ≤ Nat.card A
  · exact natCard_lines_meeting_le_of_theta_le hV hbig
  push Not at hbig
  obtain ⟨H, hH, hc_ge⟩ := hplane
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  set q := Nat.card F
  set θ₂ := q ^ 2 + q + 1
  set c := Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ H}
  set b := Nat.card {P : Submodule F V // P ∈ A ∧ ¬ P ≤ H}
  have hcb : c + b = Nat.card A := by
    have hsplit := natCard_subtype_split (α := A) (fun P ↦ P.val ≤ H)
    rw [natCard_subtype_and (· ∈ A) (· ≤ H), natCard_subtype_and (· ∈ A) (¬ · ≤ H)] at hsplit
    exact hsplit
  have hb_le : b ≤ q ^ 2 := by omega
  let OutPt := {P : Submodule F V // Module.finrank F P = 1 ∧ P ≤ H ∧ P ∉ A}
  have hOutPt : Nat.card OutPt + c = θ₂ := by
    let HPt := {P : Submodule F V // Module.finrank F P = 1 ∧ P ≤ H}
    have hsplit := natCard_subtype_split (α := HPt) (fun P ↦ P.val ∈ A)
    have h1 : Nat.card {P : HPt // P.val ∈ A} = c :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.val.val, x.property, x.val.property.2⟩
          invFun := fun y ↦ ⟨⟨y.val, hA y.val y.property.1, y.property.2⟩, y.property.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have h2 : Nat.card {P : HPt // ¬ P.val ∈ A} = Nat.card OutPt :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.val.val, x.val.property.1, x.val.property.2, x.property⟩
          invFun := fun y ↦ ⟨⟨y.val, y.property.1, y.property.2.1⟩, y.property.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hHPt : Nat.card HPt = θ₂ := natCard_finrank_eq_one_le_plane hH
    rw [h1, h2, hHPt] at hsplit
    omega
  let Avoid := {L : Submodule F V // Module.finrank F L = 2 ∧ ∀ P ∈ A, ¬ P ≤ L}
  have hfiber : ∀ P : OutPt, q ^ 2 - b ≤ Nat.card {L : Avoid // P.val ≤ L.val ∧ ¬ L.val ≤ H} := by
    intro P
    let S := {L : Submodule F V // Module.finrank F L = 2 ∧ P.val ≤ L ∧ ¬ L ≤ H}
    have hS : Nat.card S = q ^ 2 :=
      natCard_finrank_two_ge_point_not_le_plane hV P.property.1 hH P.property.2.1
    have hsplit := natCard_subtype_split (α := S) (fun L ↦ ∃ Q ∈ A, Q ≤ L.val)
    have hhit_le : Nat.card {L : S // ∃ Q ∈ A, Q ≤ L.val} ≤ b := by
      let g : {L : S // ∃ Q ∈ A, Q ≤ L.val} → {Q : Submodule F V // Q ∈ A ∧ ¬ Q ≤ H} :=
        fun L ↦
          let Q := Classical.choose L.property
          have hQ : Q ∈ A ∧ Q ≤ L.val.val := Classical.choose_spec L.property
          have hQnotH : ¬ Q ≤ H := by
            intro hQH
            have hne : P.val ≠ Q := fun h ↦ P.property.2.2 (h ▸ hQ.1)
            have hEq : P.val ⊔ Q = L.val.val :=
              eq_sup_of_finrank_two_of_points P.property.1
                  (hA Q hQ.1) hne L.val.property.1 L.val.property.2.1 hQ.2
            exact L.val.property.2.2 (hEq ▸ sup_le P.property.2.1 hQH)
          ⟨Q, hQ.1, hQnotH⟩
      have hginj : Function.Injective g := by
        intro L₁ L₂ hEq
        have hQ₁ := Classical.choose_spec L₁.property
        have hQ₂ := Classical.choose_spec L₂.property
        have hQeq : Classical.choose L₁.property = Classical.choose L₂.property :=
            congrArg Subtype.val hEq
        have hne₁ : P.val ≠ Classical.choose L₁.property := fun h ↦ P.property.2.2 (h ▸ hQ₁.1)
        have hne₂ : P.val ≠ Classical.choose L₂.property := fun h ↦ P.property.2.2 (h ▸ hQ₂.1)
        have h1 : P.val ⊔ Classical.choose L₁.property = L₁.val.val :=
          eq_sup_of_finrank_two_of_points P.property.1
              (hA _ hQ₁.1) hne₁ L₁.val.property.1 L₁.val.property.2.1 hQ₁.2
        have h2 : P.val ⊔ Classical.choose L₂.property = L₂.val.val :=
          eq_sup_of_finrank_two_of_points P.property.1
              (hA _ hQ₂.1) hne₂ L₂.val.property.1 L₂.val.property.2.1 hQ₂.2
        ext1; ext1
        rw [← h1, ← h2, hQeq]
      exact Nat.card_le_card_of_injective g hginj
    have havoid_eq : Nat.card {L : S // ¬ ∃ Q ∈ A, Q ≤ L.val} =
        Nat.card {L : Avoid // P.val ≤ L.val ∧ ¬ L.val ≤ H} :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨⟨x.val.val, x.val.property.1, fun Q hQ hQL ↦ x.property ⟨Q, hQ, hQL⟩⟩,
            x.val.property.2.1, x.val.property.2.2⟩
          invFun := fun y ↦ ⟨⟨y.val.val, y.val.property.1, y.property.1, y.property.2⟩,
            fun ⟨Q, hQ, hQL⟩ ↦ y.val.property.2 Q hQ hQL⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hS, havoid_eq] at hsplit
    omega
  have hsum_le :
      ∑ᶠ P : OutPt, Nat.card {L : Avoid // P.val ≤ L.val ∧ ¬ L.val ≤ H} ≤ Nat.card Avoid := by
    rw [← finsum_natCard_rel (α := OutPt) (β := Avoid) (fun P L ↦ P.val ≤ L.val ∧ ¬ L.val ≤ H)]
    have hle1 : ∀ L : Avoid, Nat.card {P : OutPt // P.val ≤ L.val ∧ ¬ L.val ≤ H} ≤ 1 := by
      intro L
      have : Subsingleton {P : OutPt // P.val ≤ L.val ∧ ¬ L.val ≤ H} :=
        ⟨fun P₁ P₂ ↦ by
          by_contra hne
          have hne' : P₁.val.val ≠ P₂.val.val := fun h ↦ hne (Subtype.ext (Subtype.ext h))
          have hEq : P₁.val.val ⊔ P₂.val.val = L.val :=
            eq_sup_of_finrank_two_of_points P₁.val.property.1 P₂.val.property.1 hne' L.property.1
                P₁.property.1 P₂.property.1
          exact P₁.property.2 (hEq ▸ sup_le P₁.val.property.2.1 P₂.val.property.2.1)⟩
      exact natCard_le_one_of_subsingleton
    calc ∑ᶠ L : Avoid, Nat.card {P : OutPt // P.val ≤ L.val ∧ ¬ L.val ≤ H}
        ≤ ∑ᶠ _ : Avoid, (1 : ℕ) := finsum_le_finsum_of_finite hle1
      _ = Nat.card Avoid := by rw [finsum_const_of_finite, mul_one]
  have hM_ge : Nat.card OutPt * (q ^ 2 - b) ≤ Nat.card Avoid := by
    calc Nat.card OutPt * (q ^ 2 - b)
        = ∑ᶠ _ : OutPt, (q ^ 2 - b) := (finsum_const_of_finite _).symm
      _ ≤ ∑ᶠ P : OutPt, Nat.card {L : Avoid // P.val ≤ L.val ∧ ¬ L.val ≤ H} :=
          finsum_le_finsum_of_finite hfiber
      _ ≤ Nat.card Avoid := hsum_le
  have htot : Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L} +
      Nat.card Avoid = θ₂ + θ₂ * q ^ 2 := by
    have h := natCard_lines_meeting_add_avoiding hV A
    change Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L} +
      Nat.card Avoid = (q ^ 2 + 1) * θ₂ at h
    linarith
  have halg : θ₂ * q ^ 2 ≤ Nat.card OutPt * (q ^ 2 - b) + Nat.card A * q ^ 2 := by
    zify [hb_le]
    have hOutZ : (Nat.card OutPt : ℤ) = (θ₂ : ℤ) - (c : ℤ) := by omega
    have hAZ : (Nat.card A : ℤ) = (c : ℤ) + (b : ℤ) := by omega
    have hθZ : (θ₂ : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 1 := by simp [θ₂]
    have hcZ : (q : ℤ) + 1 ≤ (c : ℤ) := by omega
    have hbZ : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b
    nlinarith
  omega

/-- **Case 3 (Small point set)**: if $|A| \le q + 1$, then the number of lines meeting $A$
satisfies the exact bound $N(A) \le (q^2 + q + 1) + |A| q^2$. -/
theorem natCard_lines_meeting_le_of_natCard_le (hV : Module.finrank F V = 4)
    {A : Set (Submodule F V)} (hA : ∀ P ∈ A, Module.finrank F P = 1)
    (hcard : Nat.card A ≤ Nat.card F + 1) :
    Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L} ≤
      (Nat.card F ^ 2 + Nat.card F + 1) + Nat.card A * Nat.card F ^ 2 := by
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  set q := Nat.card F
  set θ₂ := q ^ 2 + q + 1
  set a := Nat.card A
  let Line := {L : Submodule F V // Module.finrank F L = 2}
  let Meet := {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L}
  let k : Line → ℕ := fun L ↦ Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ L.val}
  classical
  have hpt : ∀ L : Line,
      (if ∃ P ∈ A, P ≤ L.val then q + 1 else 0) + k L * (k L - 1) ≤ (q + 1) * k L := by
    intro L
    split_ifs with h
    · obtain ⟨P, hPA, hPL⟩ := h
      have hk_pos : 1 ≤ k L := by
        have : Nonempty {P : Submodule F V // P ∈ A ∧ P ≤ L.val} := ⟨⟨P, hPA, hPL⟩⟩
        exact Nat.card_pos
      have hk_le : k L ≤ q + 1 := by
        rw [← natCard_finrank_eq_one_le_line L.property]
        exact Nat.card_le_card_of_injective
          (fun x : {P : Submodule F V // P ∈ A ∧
              P ≤ L.val} ↦ ⟨x.val, hA x.val x.property.1, x.property.2⟩)
          (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      cases hm : k L with
      | zero => omega
      | succ m =>
        rw [Nat.add_sub_cancel]
        have hm_le : m ≤ q := by omega
        nlinarith
    · have hk0 : k L = 0 :=
        Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ h ⟨x.val, x.property.1, x.property.2⟩⟩)
      simp [hk0]
  have hsum := finsum_le_finsum_of_finite hpt
  rw [finsum_add_of_finite, finsum_mul_left_of_finite, finsum_ite_const_of_finite,
    natCard_subtype_and (fun L : Submodule F V ↦ Module.finrank F L = 2)
      (fun L ↦ ∃ P ∈ A, P ≤ L),
    finsum_natCard_points_le_line hV hA,
    finsum_natCard_points_le_line_mul_sub_one hV hA] at hsum
  change Nat.card Meet * (q + 1) + a * (a - 1) ≤ (q + 1) * (a * θ₂) at hsum
  have halg : (q + 1) * (a * θ₂) ≤ (q + 1) * (θ₂ + a * q ^ 2) + a * (a - 1) := by
    cases ha : a with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      zify
      have hmZ : (m : ℤ) ≤ (q : ℤ) := by omega
      have hθZ : (θ₂ : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 1 := by simp [θ₂]
      have hid :
          ((q : ℤ) + 1) * ((θ₂ : ℤ) + ((m : ℤ) + 1) * (q : ℤ) ^ 2) + ((m : ℤ) + 1) * (m : ℤ) -
            ((q : ℤ) + 1) * (((m : ℤ) + 1) * (θ₂ : ℤ)) =
            ((q : ℤ) - (m : ℤ)) * ((q : ℤ) ^ 2 + (q : ℤ) - (m : ℤ)) := by
        rw [hθZ]; ring
      have hnonneg : (0 : ℤ) ≤ ((q : ℤ) - (m : ℤ)) * ((q : ℤ) ^ 2 + (q : ℤ) - (m : ℤ)) :=
        mul_nonneg (by omega) (by nlinarith)
      linarith
  have hmul : Nat.card Meet * (q + 1) ≤ (θ₂ + a * q ^ 2) * (q + 1) := by linarith
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos q)

private lemma natCard_add_mul_points_le_line (hV : Module.finrank F V = 4)
    {A : Set (Submodule F V)} (hA : ∀ P ∈ A, Module.finrank F P = 1)
    (hplanes : ∀ H : Submodule F V, Module.finrank F H = 3 →
      Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ H} ≤ Nat.card F)
    {L : Submodule F V} (hL : Module.finrank F L = 2) :
    Nat.card A + Nat.card F * Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ L} ≤
      Nat.card F ^ 2 + Nat.card F := by
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  set q := Nat.card F
  set k := Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ L}
  let Off := {P : Submodule F V // P ∈ A ∧ ¬ P ≤ L}
  let PlaneL := {H : Submodule F V // Module.finrank F H = 3 ∧ L ≤ H}
  have hsplitA : k + Nat.card Off = Nat.card A := by
    have hsplit := natCard_subtype_split (α := A) (fun P ↦ P.val ≤ L)
    rw [natCard_subtype_and (· ∈ A) (· ≤ L), natCard_subtype_and (· ∈ A) (¬ · ≤ L)] at hsplit
    exact hsplit
  have hrel := finsum_natCard_rel (α := Off) (β := PlaneL) (fun P H ↦ P.val ≤ H.val)
  have hOff_sum :
      (∑ᶠ H : PlaneL, Nat.card {P : Off // P.val ≤ H.val}) = Nat.card Off := by
    rw [hrel]
    have hrhs : (∑ᶠ P : Off, Nat.card {H : PlaneL // P.val ≤ H.val}) = ∑ᶠ _ : Off, (1 : ℕ) := by
      congr 1
      ext P
      have hP1 := hA P.val P.property.1
      have hdim : Module.finrank F ↥(L ⊔ P.val) = 3 := by
        have := finrank_sup_of_finrank_eq_one (U := L) (P := P.val) hP1 P.property.2
        omega
      have : Unique {H : PlaneL // P.val ≤ H.val} :=
        { default := ⟨⟨L ⊔ P.val, hdim, le_sup_left⟩, le_sup_right⟩
          uniq := fun H ↦ by
            ext1; ext1
            have hH3 : Module.finrank F H.val.val = 3 := H.val.property.1
            have : FiniteDimensional F H.val.val := Module.finite_of_finrank_pos (by omega)
            exact (Submodule.eq_of_le_of_finrank_eq (sup_le H.val.property.2 H.property)
                (by omega)).symm }
      exact Nat.card_unique
    rw [hrhs, finsum_const_of_finite, mul_one]
  have hbound : ∀ H : PlaneL, Nat.card {P : Off // P.val ≤ H.val} + k ≤ q := by
    intro H
    let AH := {P : Submodule F V // P ∈ A ∧ P ≤ H.val}
    have hsplitH := natCard_subtype_split (α := AH) (fun P ↦ P.val ≤ L)
    have h1 : Nat.card {P : AH // P.val ≤ L} = k :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.val.val, x.val.property.1, x.property⟩
          invFun := fun y ↦ ⟨⟨y.val, y.property.1, y.property.2.trans H.property.2⟩, y.property.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have h2 : Nat.card {P : AH // ¬ P.val ≤ L} = Nat.card {P : Off // P.val ≤ H.val} :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨⟨x.val.val, x.val.property.1, x.property⟩, x.val.property.2⟩
          invFun := fun y ↦ ⟨⟨y.val.val, y.val.property.1, y.property⟩, y.val.property.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, h2] at hsplitH
    have hHle : Nat.card AH ≤ q := hplanes H.val H.property.1
    omega
  have hsum := finsum_le_finsum_of_finite hbound
  rw [finsum_add_of_finite, hOff_sum, finsum_const_of_finite, finsum_const_of_finite,
    natCard_finrank_three_ge_line_of_finrank_four hV hL] at hsum
  nlinarith

/-- **Case 4 (Sparse planes and large $|A|$)**: if every 3-dimensional subspace contains at most
$q$ points of $A$ and $q^2 + q < 2|A|$, then the number of lines meeting $A$ satisfies the exact
bound $N(A) \le (q^2 + q + 1) + |A| q^2$. -/
theorem natCard_lines_meeting_le_of_forall_plane_le_of_gt (hV : Module.finrank F V = 4)
    {A : Set (Submodule F V)} (hA : ∀ P ∈ A, Module.finrank F P = 1)
    (hplanes : ∀ H : Submodule F V, Module.finrank F H = 3 →
      Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ H} ≤ Nat.card F)
    (hgt : Nat.card F ^ 2 + Nat.card F < 2 * Nat.card A) :
    Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L} ≤
      (Nat.card F ^ 2 + Nat.card F + 1) + Nat.card A * Nat.card F ^ 2 := by
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  have hq : 2 ≤ Nat.card F := two_le_natCard_field
  set q := Nat.card F
  set θ₂ := q ^ 2 + q + 1
  set a := Nat.card A
  have ha_ge2 : 2 ≤ a := by nlinarith
  have hD_pos : 0 < q ^ 2 + q - a := by
    obtain ⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩, hne⟩ := exists_ne_of_one_lt_natCard (α := A) (by omega)
    have hne' : P₁ ≠ P₂ := fun h ↦ hne (Subtype.ext h)
    have hLdim : Module.finrank F ↥(P₁ ⊔ P₂) = 2 :=
      finrank_sup_of_finrank_one_ne (hA P₁ hP₁) (hA P₂ hP₂) hne'
    have hcap : a + q * Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ P₁ ⊔ P₂} ≤ q ^ 2 + q :=
      natCard_add_mul_points_le_line hV hA hplanes hLdim
    have hk2 : 2 ≤ Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ P₁ ⊔ P₂} := by
      have hinj : Function.Injective
          (fun b : Bool ↦ if b then (⟨P₁, hP₁, le_sup_left⟩ :
            {P : Submodule F V // P ∈ A ∧ P ≤ P₁ ⊔ P₂}) else ⟨P₂, hP₂, le_sup_right⟩) := by
        intro b₁ b₂ h
        cases b₁ <;> cases b₂ <;> simp_all [hne'.symm]
      have hle := Nat.card_le_card_of_injective _ hinj
      simpa using hle
    have hmul : q * 2 ≤ q * Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ P₁ ⊔ P₂} :=
      Nat.mul_le_mul_left q hk2
    omega
  set D := q ^ 2 + q - a
  have ha_le : a ≤ q ^ 2 + q := by omega
  let Line := {L : Submodule F V // Module.finrank F L = 2}
  let Meet := {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L}
  let k : Line → ℕ := fun L ↦ Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ L.val}
  classical
  have hpt : ∀ L : Line,
      (if ∃ P ∈ A, P ≤ L.val then D else 0) + q * (k L * (k L - 1)) ≤ D * k L := by
    intro L
    split_ifs with h
    · obtain ⟨P, hPA, hPL⟩ := h
      have hcap : a + q * k L ≤ q ^ 2 + q := natCard_add_mul_points_le_line hV hA hplanes L.property
      have hqk : q * k L ≤ D := by omega
      cases hm : k L with
      | zero =>
        have : Nonempty {P : Submodule F V // P ∈ A ∧ P ≤ L.val} := ⟨⟨P, hPA, hPL⟩⟩
        have hpos : 0 < k L := Nat.card_pos
        omega
      | succ m =>
        rw [Nat.add_sub_cancel]
        have hqk' : q * (m + 1) ≤ D := by rw [← hm]; exact hqk
        have hmul : q * (m + 1) * m ≤ D * m := Nat.mul_le_mul_right m hqk'
        nlinarith
    · have hk0 : k L = 0 :=
        Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ h ⟨x.val, x.property.1, x.property.2⟩⟩)
      simp [hk0]
  have hsum := finsum_le_finsum_of_finite hpt
  rw [finsum_add_of_finite, finsum_mul_left_of_finite, finsum_mul_left_of_finite,
    finsum_ite_const_of_finite,
    natCard_subtype_and (fun L : Submodule F V ↦ Module.finrank F L = 2)
      (fun L ↦ ∃ P ∈ A, P ≤ L),
    finsum_natCard_points_le_line hV hA,
    finsum_natCard_points_le_line_mul_sub_one hV hA] at hsum
  change Nat.card Meet * D + q * (a * (a - 1)) ≤ D * (a * θ₂) at hsum
  have halg : D * (a * θ₂) ≤ D * (θ₂ + a * q ^ 2) + q * (a * (a - 1)) := by
    have ha1 : 1 ≤ a := by omega
    zify [ha_le, ha1]
    set t : ℤ := 2 * (a : ℤ) - ((q : ℤ) ^ 2 + (q : ℤ))
    have ht : 1 ≤ t := by
      have hgtZ : (q : ℤ) ^ 2 + (q : ℤ) < 2 * (a : ℤ) := by exact_mod_cast hgt
      omega
    have hqZ : (2 : ℤ) ≤ (q : ℤ) := by omega
    have hθZ : (θ₂ : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 1 := by simp [θ₂]
    have hDZ : (D : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) - (a : ℤ) := by
      have : (a : ℤ) + (D : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) := by exact_mod_cast Nat.add_sub_of_le ha_le
      omega
    have hid :
        4 * ((D : ℤ) * ((θ₂ : ℤ) + (a : ℤ) * (q : ℤ) ^ 2) +
          (q : ℤ) * ((a : ℤ) * ((a : ℤ) - 1)) - (D : ℤ) * ((a : ℤ) * (θ₂ : ℤ))) =
          ((q : ℤ) ^ 4 + (q : ℤ) ^ 2 + 2 * (q : ℤ)) +
            2 * ((q : ℤ) ^ 3 - 2 * (q : ℤ) - 1) * t + (2 * (q : ℤ) + 1) * t ^ 2 := by
      rw [hDZ, hθZ]
      dsimp only [t]
      ring
    have hcube : (0 : ℤ) ≤ (q : ℤ) ^ 3 - 2 * (q : ℤ) - 1 := by nlinarith
    have hpos : (0 : ℤ) ≤
        ((q : ℤ) ^ 4 + (q : ℤ) ^ 2 + 2 * (q : ℤ)) +
          2 * ((q : ℤ) ^ 3 - 2 * (q : ℤ) - 1) * t + (2 * (q : ℤ) + 1) * t ^ 2 := by
      nlinarith
    linarith
  have hmul : Nat.card Meet * D ≤ (θ₂ + a * q ^ 2) * D := by linarith
  exact Nat.le_of_mul_le_mul_right hmul hD_pos

end ExactCases

/-! ### 4. Planar Avoidance, Universal Primal & Dual Bounds, and Sharpness -/

section UniversalBounds

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- **Planar avoiding-line lower bound**: in any 3-dimensional subspace $H$ of a 4-dimensional
vector space $V$ over a finite field $F$ of cardinality $q$, if $A$ is a set of 1-dimensional
subspaces, then the number $M_H$ of 2-dimensional subspaces $L \le H$ avoiding $A$ satisfies
$q(q + 1) \le M_H + q |A \cap H|$ (equivalently $q(q + 1 - |A \cap H|) \le M_H$). -/
theorem natCard_lines_le_plane_avoiding_ge (hV : Module.finrank F V = 4)
    {A : Set (Submodule F V)} (hA : ∀ P ∈ A, Module.finrank F P = 1)
    {H : Submodule F V} (hH : Module.finrank F H = 3) :
    Nat.card F * (Nat.card F + 1) ≤
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ L ≤ H ∧ ∀ P ∈ A, ¬ P ≤ L} +
        Nat.card F * Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ H} := by
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  set q := Nat.card F
  set x := Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ H}
  let LineH := {L : Submodule F V // Module.finrank F L = 2 ∧ L ≤ H}
  have hsplit := natCard_subtype_split (α := LineH) (fun L ↦ ∃ P ∈ A, P ≤ L.val)
  have htot : Nat.card LineH = q ^ 2 + q + 1 := natCard_finrank_two_le_plane hV hH
  have havoid : Nat.card {L : LineH // ¬ ∃ P ∈ A, P ≤ L.val} =
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ L ≤ H ∧ ∀ P ∈ A, ¬ P ≤ L} :=
    Nat.card_congr
      { toFun := fun y ↦ ⟨y.val.val, y.val.property.1, y.val.property.2, fun P hP hPL ↦ y.property
          ⟨P, hP, hPL⟩⟩
        invFun := fun z ↦ ⟨⟨z.val, z.property.1, z.property.2.1⟩, fun ⟨P, hP, hPL⟩ ↦
            z.property.2.2 P hP hPL⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  suffices hhit : Nat.card {L : LineH // ∃ P ∈ A, P ≤ L.val} ≤ q * x + 1 by
    rw [htot, havoid] at hsplit
    nlinarith
  by_cases hx : x = 0
  · have hemp : IsEmpty {L : LineH // ∃ P ∈ A, P ≤ L.val} :=
      ⟨fun ⟨L, P, hPA, hPL⟩ ↦ by
        have hpos : 0 < x := by
          have : Nonempty {P : Submodule F V // P ∈ A ∧ P ≤ H} := ⟨⟨P, hPA, hPL.trans L.property.2⟩⟩
          exact Nat.card_pos
        omega⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
    omega
  · have hne : Nonempty {P : Submodule F V // P ∈ A ∧ P ≤ H} :=
      (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hx)).1
    obtain ⟨⟨P₀, hP₀A, hP₀H⟩⟩ := hne
    have hP₀dim : Module.finrank F P₀ = 1 := hA P₀ hP₀A
    let HitH := {L : LineH // ∃ P ∈ A, P ≤ L.val}
    have hsplit0 := natCard_subtype_split (α := HitH) (fun L ↦ P₀ ≤ L.val.val)
    have hthrough0 : Nat.card {L : HitH // P₀ ≤ L.val.val} ≤ q + 1 := by
      rw [← natCard_finrank_two_between_point_plane hV hP₀dim hH hP₀H]
      exact Nat.card_le_card_of_injective
        (fun L : {L : HitH // P₀ ≤
            L.val.val} ↦ ⟨L.val.val.val, L.val.val.property.1, L.property, L.val.val.property.2⟩)
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.ext (Subtype.mk.inj h))))
    let RestPt := {Q : Submodule F V // Q ∈ A ∧ Q ≤ H ∧ Q ≠ P₀}
    have hRestPt : Nat.card RestPt + 1 = x := by
      let AH := {P : Submodule F V // P ∈ A ∧ P ≤ H}
      have hsp := natCard_subtype_split (α := AH) (fun P ↦ P.val = P₀)
      have h1 : Nat.card {P : AH // P.val = P₀} = 1 := by
        have : Unique {P : AH // P.val = P₀} :=
          { default := ⟨⟨P₀, hP₀A, hP₀H⟩, rfl⟩
            uniq := fun y ↦ Subtype.ext (Subtype.ext y.property) }
        exact Nat.card_unique
      have h2 : Nat.card {P : AH // P.val ≠ P₀} = Nat.card RestPt :=
        Nat.card_congr
          { toFun := fun y ↦ ⟨y.val.val, y.val.property.1, y.val.property.2, y.property⟩
            invFun := fun z ↦ ⟨⟨z.val, z.property.1, z.property.2.1⟩, z.property.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [h1, h2] at hsp
      change 1 + Nat.card RestPt = x at hsp
      omega
    let NotP0 := {L : HitH // ¬ P₀ ≤ L.val.val}
    have hnot0 : Nat.card NotP0 ≤ Nat.card RestPt * q := by
      have hle_sum : Nat.card NotP0 ≤ ∑ᶠ L : NotP0, Nat.card {Q : RestPt // Q.val ≤
          L.val.val.val} := by
        have hpos : ∀ L : NotP0, 1 ≤ Nat.card {Q : RestPt // Q.val ≤ L.val.val.val} := by
          intro L
          obtain ⟨Q, hQA, hQL⟩ := L.val.property
          have hQH : Q ≤ H := hQL.trans L.val.val.property.2
          have hQne : Q ≠ P₀ := fun h ↦ L.property (h ▸ hQL)
          have : Nonempty {Q : RestPt // Q.val ≤ L.val.val.val} := ⟨⟨⟨Q, hQA, hQH, hQne⟩, hQL⟩⟩
          exact Nat.card_pos
        calc Nat.card NotP0 = ∑ᶠ _ : NotP0, (1 : ℕ) := by rw [finsum_const_of_finite, mul_one]
          _ ≤ ∑ᶠ L : NotP0, Nat.card {Q : RestPt // Q.val ≤ L.val.val.val} :=
              finsum_le_finsum_of_finite hpos
      rw [finsum_natCard_rel (α := RestPt) (β :=
          NotP0) (fun Q L ↦ Q.val ≤ L.val.val.val)] at hle_sum
      have hQdeg : ∀ Q : RestPt, Nat.card {L : NotP0 // Q.val ≤ L.val.val.val} ≤ q := by
        intro Q
        let LineQ := {L : Submodule F V // Module.finrank F L = 2 ∧ Q.val ≤ L ∧ L ≤ H}
        have hQdim : Module.finrank F Q.val = 1 := hA Q.val Q.property.1
        have hLQ : Nat.card LineQ = q + 1 :=
          natCard_finrank_two_between_point_plane hV hQdim hH Q.property.2.1
        have hsp := natCard_subtype_split (α := LineQ) (fun L ↦ P₀ ≤ L.val)
        have hjoin_pos : 1 ≤ Nat.card {L : LineQ // P₀ ≤ L.val} := by
          have hdim : Module.finrank F ↥(P₀ ⊔ Q.val) = 2 :=
            finrank_sup_of_finrank_one_ne hP₀dim hQdim Q.property.2.2.symm
          have : Nonempty {L : LineQ // P₀ ≤ L.val} :=
            ⟨⟨⟨P₀ ⊔ Q.val, hdim, le_sup_right, sup_le hP₀H Q.property.2.1⟩, le_sup_left⟩⟩
          exact Nat.card_pos
        have hinj : Nat.card {L : NotP0 // Q.val ≤ L.val.val.val} ≤
            Nat.card {L : LineQ // ¬ P₀ ≤ L.val} :=
          Nat.card_le_card_of_injective
            (fun L : {L : NotP0 // Q.val ≤ L.val.val.val} ↦
              ⟨⟨L.val.val.val.val, L.val.val.val.property.1, L.property,
                  L.val.val.val.property.2⟩, L.val.property⟩)
            (fun _ _ h ↦
              Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext
                (congrArg (fun x : {L : LineQ // ¬ P₀ ≤ L.val} ↦ x.val.val) h)))))
        omega
      calc Nat.card NotP0
          ≤ ∑ᶠ Q : RestPt, Nat.card {L : NotP0 // Q.val ≤ L.val.val.val} := hle_sum
        _ ≤ ∑ᶠ _ : RestPt, q := finsum_le_finsum_of_finite hQdeg
        _ = Nat.card RestPt * q := finsum_const_of_finite q
    have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero hx
    nlinarith

/-- **Case 5 (Plane-averaging regime)**: if $2|A| \le q^2 + q$, then averaging the planar
avoiding-line bound over all planes yields
$2 N(A) \le 2(q^2 + q + 1) + 2|A| q^2 + (q^2 - 2q)$. -/
theorem two_mul_natCard_lines_meeting_le_of_two_mul_le (hV : Module.finrank F V = 4)
    {A : Set (Submodule F V)} (hA : ∀ P ∈ A, Module.finrank F P = 1)
    (hle : 2 * Nat.card A ≤ Nat.card F ^ 2 + Nat.card F) :
    2 * Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L} ≤
      2 * (Nat.card F ^ 2 + Nat.card F + 1) + 2 * Nat.card A * Nat.card F ^ 2 +
        (Nat.card F ^ 2 - 2 * Nat.card F) := by
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  have hq : 2 ≤ Nat.card F := two_le_natCard_field
  set q := Nat.card F
  set θ₂ := q ^ 2 + q + 1
  set a := Nat.card A
  set N := Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L}
  set M := Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∀ P ∈ A, ¬ P ≤ L}
  let Plane := {H : Submodule F V // Module.finrank F H = 3}
  have hpt : ∀ H : Plane,
      q * (q + 1) ≤
        Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ L ≤ H.val ∧ ∀ P ∈ A, ¬ P ≤ L} +
          q * Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ H.val} :=
    fun H ↦ natCard_lines_le_plane_avoiding_ge hV hA H.property
  have hsum := finsum_le_finsum_of_finite hpt
  rw [finsum_const_of_finite, natCard_finrank_three_of_finrank_four hV,
    finsum_add_of_finite, finsum_mul_left_of_finite,
    finsum_natCard_lines_le_plane_avoiding hV A,
    finsum_natCard_points_le_plane hV hA] at hsum
  have htot := natCard_lines_meeting_add_avoiding hV A
  have hq2 : 2 * q ≤ q ^ 2 := by nlinarith
  have hmul : (q + 1) * (2 * N) ≤
      (q + 1) * (2 * θ₂ + 2 * a * q ^ 2 + (q ^ 2 - 2 * q)) := by
    zify [hq2]
    have hθZ : (θ₂ : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 1 := by simp [θ₂]
    have htotZ : (N : ℤ) + (M : ℤ) = ((q : ℤ) ^ 2 + 1) * (θ₂ : ℤ) := by exact_mod_cast htot
    have hsumZ : ((q : ℤ) + 1) * ((q : ℤ) ^ 2 + 1) * ((q : ℤ) * ((q : ℤ) + 1)) ≤
        ((q : ℤ) + 1) * (M : ℤ) + (q : ℤ) * ((a : ℤ) * (θ₂ : ℤ)) := by
      exact_mod_cast hsum
    have hleZ : 2 * (a : ℤ) ≤ (q : ℤ) ^ 2 + (q : ℤ) := by exact_mod_cast hle
    have hqZ : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    have hNZ : (N : ℤ) = ((q : ℤ) ^ 2 + 1) * (θ₂ : ℤ) - (M : ℤ) := by linarith
    have hid :
        ((q : ℤ) + 1) * (2 * (θ₂ : ℤ) + 2 * (a : ℤ) * (q : ℤ) ^ 2 + ((q : ℤ) ^ 2 - 2 * (q : ℤ))) -
          ((q : ℤ) + 1) * (2 * (N : ℤ)) =
        2 * (((q : ℤ) + 1) * (M : ℤ) + (q : ℤ) * ((a : ℤ) * (θ₂ : ℤ)) -
          ((q : ℤ) + 1) * ((q : ℤ) ^ 2 + 1) * ((q : ℤ) * ((q : ℤ) + 1))) +
        (q : ℤ) * ((q : ℤ) ^ 2 + (q : ℤ) - 2 * (a : ℤ)) := by
      rw [hNZ, hθZ]; ring
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos q)

/-- **Universal primal line-meeting bound in $\mathrm{PG}(3, q)$**: for any 4-dimensional vector
space $V$ over a finite field $F$ of cardinality $q$ and any set $A$ of 1-dimensional subspaces of
$V$, the number $N(A)$ of 2-dimensional subspaces meeting $A$ satisfies
$$2 N(A) \le 2(q^2 + q + 1) + 2|A| q^2 + (q^2 - 2q).$$ -/
theorem two_mul_natCard_lines_meeting_le (hV : Module.finrank F V = 4)
    {A : Set (Submodule F V)} (hA : ∀ P ∈ A, Module.finrank F P = 1) :
    2 * Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ P ∈ A, P ≤ L} ≤
      2 * (Nat.card F ^ 2 + Nat.card F + 1) + 2 * Nat.card A * Nat.card F ^ 2 +
        (Nat.card F ^ 2 - 2 * Nat.card F) := by
  by_cases hle : 2 * Nat.card A ≤ Nat.card F ^ 2 + Nat.card F
  · exact two_mul_natCard_lines_meeting_le_of_two_mul_le hV hA hle
  · push Not at hle
    by_cases hplane : ∃ H : Submodule F V, Module.finrank F H = 3 ∧
        Nat.card F + 1 ≤ Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ H}
    · have h := natCard_lines_meeting_le_of_exists_plane_ge hV hA hplane
      linarith
    · push Not at hplane
      have hplanes : ∀ H : Submodule F V, Module.finrank F H = 3 →
          Nat.card {P : Submodule F V // P ∈ A ∧ P ≤ H} ≤ Nat.card F := fun H hH ↦
        Nat.lt_succ_iff.mp (hplane H hH)
      have h := natCard_lines_meeting_le_of_forall_plane_le_of_gt hV hA hplanes hle
      linarith

/-- **Universal dual line–plane containment bound in $\mathrm{PG}(3, q)$**: for any 4-dimensional
vector space $V$ over a finite field $F$ of cardinality $q$ and any set $B$ of 3-dimensional
subspaces of $V$, the number of 2-dimensional subspaces contained in at least one member of $B$
satisfies
$$2 N^*(B) \le 2(q^2 + q + 1) + 2|B| q^2 + (q^2 - 2q).$$ -/
theorem two_mul_natCard_lines_le_planes_le (hV : Module.finrank F V = 4)
    {B : Set (Submodule F V)} (hB : ∀ H ∈ B, Module.finrank F H = 3) :
    2 * Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ H ∈ B, L ≤ H} ≤
      2 * (Nat.card F ^ 2 + Nat.card F + 1) + 2 * Nat.card B * Nat.card F ^ 2 +
        (Nat.card F ^ 2 - 2 * Nat.card F) := by
  have := finiteDimensional_of_finrank_four hV
  have hVdual : Module.finrank F (Module.Dual F V) = 4 := by
    rw [_root_.Subspace.dual_finrank_eq, hV]
  let A : Set (Submodule F (Module.Dual F V)) := Submodule.dualAnnihilator '' B
  have hA : ∀ P ∈ A, Module.finrank F P = 1 := by
    rintro P ⟨H, hHB, rfl⟩
    have hdim := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq H
    have hH := hB H hHB
    omega
  have hinj : Function.Injective (Submodule.dualAnnihilator :
      Submodule F V → Submodule F (Module.Dual F V)) :=
    Function.LeftInverse.injective (fun _ ↦ _root_.Subspace.dualAnnihilator_dualCoannihilator_eq)
  have hcardA : Nat.card A = Nat.card B := by
    simpa [A] using Nat.card_image_of_injective hinj B
  have heq :
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ ∃ H ∈ B, L ≤ H} =
        Nat.card {L' : Submodule F (Module.Dual F V) //
          Module.finrank F L' = 2 ∧ ∃ P ∈ A, P ≤ L'} :=
    Nat.card_congr
      { toFun := fun L ↦
          ⟨L.val.dualAnnihilator,
            by have h := _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq L.val
               have hL := L.property.1; omega,
            by obtain ⟨H, hHB, hLH⟩ := L.property.2
               exact ⟨H.dualAnnihilator, ⟨H, hHB, rfl⟩,
                 _root_.Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr hLH⟩⟩
        invFun := fun L' ↦
          ⟨L'.val.dualCoannihilator,
            by have h := _root_.Subspace.finrank_add_finrank_dualCoannihilator_eq L'.val
               have hL' := L'.property.1; omega,
            by obtain ⟨P, ⟨H, hHB, rfl⟩, hPL'⟩ := L'.property.2
               refine ⟨H, hHB, ?_⟩
               rw [← _root_.Subspace.dualAnnihilator_le_dualAnnihilator_iff,
                 _root_.Subspace.dualCoannihilator_dualAnnihilator_eq]
               exact hPL'⟩
        left_inv := fun L ↦ Subtype.ext _root_.Subspace.dualAnnihilator_dualCoannihilator_eq
        right_inv := fun L' ↦ Subtype.ext _root_.Subspace.dualCoannihilator_dualAnnihilator_eq }
  rw [heq, ← hcardA]
  exact two_mul_natCard_lines_meeting_le hVdual hA

/-- **Sharpness on a projective line**: for any 2-dimensional subspace $L_0$ of a 4-dimensional
vector space $V$ over a finite field $F$ of cardinality $q$, the number of 2-dimensional subspaces
meeting the $q + 1$ 1-dimensional subspaces of $L_0$ equals $(q^2 + q + 1) + (q + 1) q^2$. -/
theorem natCard_lines_meeting_line_eq (hV : Module.finrank F V = 4)
    {L₀ : Submodule F V} (hL₀ : Module.finrank F L₀ = 2) :
    Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧
        ∃ P : Submodule F V, Module.finrank F P = 1 ∧ P ≤ L₀ ∧ P ≤ L} =
      (Nat.card F ^ 2 + Nat.card F + 1) + (Nat.card F + 1) * Nat.card F ^ 2 := by
  have := finiteDimensional_of_finrank_four hV
  have : Finite V := Module.finite_of_finite F
  let MeetL₀ := {L : Submodule F V // Module.finrank F L = 2 ∧
      ∃ P : Submodule F V, Module.finrank F P = 1 ∧ P ≤ L₀ ∧ P ≤ L}
  have hsplit := natCard_subtype_split (α := MeetL₀) (fun L ↦ Module.finrank F ↥(L.val ⊓ L₀) = 2)
  have h2 : Nat.card {L : MeetL₀ // Module.finrank F ↥(L.val ⊓ L₀) = 2} =
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ Module.finrank F ↥(L ⊓ L₀) = 2} :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val, x.val.property.1, x.property⟩
        invFun := fun y ↦
          ⟨⟨y.val, y.property.1, by
            have hy := y.property.2
            obtain ⟨P, hPL, hP1⟩ := exists_le_and_finrank_eq (y.val ⊓ L₀) (h := 1) (by omega)
            exact ⟨P, hP1, hPL.trans inf_le_right, hPL.trans inf_le_left⟩⟩, y.property.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have h1 : Nat.card {L : MeetL₀ // Module.finrank F ↥(L.val ⊓ L₀) ≠ 2} =
      Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧ Module.finrank F ↥(L ⊓ L₀) = 1} :=
    Nat.card_congr
      { toFun := fun x ↦
          ⟨x.val.val, x.val.property.1, by
            obtain ⟨P, hP1, hPL₀, hPL⟩ := x.val.property.2
            have hge : 1 ≤ Module.finrank F ↥(x.val.val ⊓ L₀) := by
              have := finrank_mono (le_inf hPL hPL₀)
              omega
            have hle : Module.finrank F ↥(x.val.val ⊓ L₀) ≤ 2 := by
              have := finrank_mono (inf_le_right : x.val.val ⊓ L₀ ≤ L₀)
              omega
            have hne := x.property
            omega⟩
        invFun := fun y ↦
          ⟨⟨y.val, y.property.1, by
            have hy := y.property.2
            obtain ⟨P, hPL, hP1⟩ := exists_le_and_finrank_eq (y.val ⊓ L₀) (h := 1) (by omega)
            exact ⟨P, hP1, hPL.trans inf_le_right, hPL.trans inf_le_left⟩⟩,
            by dsimp only; have := y.property.2; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h2, h1, natCard_finrank_eq_and_finrank_inf_eq L₀ (by omega : 2 ≤ 2),
    natCard_finrank_eq_and_finrank_inf_eq L₀ (by omega : 1 ≤ 2)] at hsplit
  rw [hL₀, hV] at hsplit
  simp only [Nat.sub_self, qBinom_self, qBinom_zero_right, zero_mul, pow_zero, mul_one,
    (by omega : 4 - 2 = 2), (by omega : 2 - 1 = 1), pow_one, qBinom_two_one_nat] at hsplit
  change 1 + (Nat.card F + 1) * (Nat.card F + 1) * Nat.card F =
    Nat.card {L : Submodule F V // Module.finrank F L = 2 ∧
      ∃ P : Submodule F V, Module.finrank F P = 1 ∧ P ≤ L₀ ∧ P ≤ L} at hsplit
  rw [← hsplit]
  ring

end UniversalBounds

end Submodule
