module

public import TauCeti.LinearAlgebra.RootSystem.DynkinType

/-!
# Popov's Maximal-Parabolic Table, Littelmann--Stembridge List, and Dynkin Opposition

This module formalizes the pure root-combinatorial layer underlying Popov's classification of
generically $n$-transitive actions on maximal flag varieties $(G / P_i)^n$, the
Littelmann--Stembridge / Magyar--Weyman--Zelevinsky classification of spherical symmetric double
flag varieties $(G / P_i)^2$, maximal parabolic simple-root subsets, and the Bourbaki Dynkin
diagram opposition involution $-w_0$ on `TauCeti.DynkinType`.

All declarations live in `namespace TauCeti.DynkinType` on the canonical `TauCeti.DynkinType`
carrier and are completely unconditional under standard Lean axioms.

## Main declarations

- Popov's table: `TauCeti.DynkinType.InPopovMaximalParabolicTable` (`_def`, `_iff`, `Decidable`
  instance, constructor `@[simp]` lemmas), `inPopovMaximalParabolicTable_imp_three_le`,
  `inPopovMaximalParabolicTable_imp_one_le`, `inPopovMaximalParabolicTable_imp_le_rank`,
  `inPopovMaximalParabolicTable_mono_left`, `inPopovMaximalParabolicTable_A_one_iff`,
  `inPopovMaximalParabolicTable_A_first_iff`.
- Littelmann--Stembridge list: `TauCeti.DynkinType.InSphericalMaximalList` (`_def`, `_iff`,
  `Decidable` instance, constructor `@[simp]` lemmas),
  `inPopovMaximalParabolicTable_three_iff_inSphericalMaximalList`,
  `inPopovMaximalParabolicTable_imp_inSphericalMaximalList`,
  `inSphericalMaximalList_imp_one_le`, `inSphericalMaximalList_imp_le_rank`.
- Maximal parabolic subsets: `TauCeti.DynkinType.IsMaximalParabolicSubset` (`_def`, `_iff`),
  `isMaximalParabolicSubset_compl_singleton`, `ne_univ_of_isMaximalParabolicSubset`,
  `isMaximalParabolicSubset_iff_existsUnique_notMem`, `isMaximalParabolicSubset_iff_isCoatom`,
  `exists_notMem_and_subset_compl_singleton_of_ne_univ`, `compl_singleton_eq_iff`.
- Bourbaki diagram opposition: `TauCeti.DynkinType.diagramOpposition` (`_def`, constructor
  `@[simp]` lemmas, `_involutive`, `_bijective`, `_apply_apply`), `diagramOppositionPerm` (`_def`,
  `_apply`, `_symm`, `_symm_apply`, `_trans_self`),
  `inPopovMaximalParabolicTable_diagramOpposition_iff`,
  `inSphericalMaximalList_diagramOpposition_iff`, `diagramOpposition_image_compl_eq_iff`,
  `diagramOpposition_image_B`, `diagramOpposition_image_C`, `diagramOpposition_image_B_endpoints`,
  `diagramOpposition_image_C_endpoints`, `diagramOpposition_image_D_of_even`,
  `diagramOpposition_image_D_spin_pair`, `diagramOpposition_image_D_spherical`,
  `diagramOpposition_image_D_first_last_iff_even`, `diagramOpposition_image_D_five_first_last`,
  `diagramOpposition_image_D_five_first_last_ne`, `diagramOpposition_image_E6_endpoints`.
- Concrete witnesses across all Dynkin families (`A 1`, `A 2`, `A 3`, `B 2`, `C 3`, `D 4`, `D 5`,
  `E6`, `E7`, `E8`, `F4`, `G2`) and existential non-vacuity witnesses for
  `InPopovMaximalParabolicTable`, `InSphericalMaximalList`, `IsMaximalParabolicSubset`, and
  `diagramOpposition`.
-/

@[expose] public section

namespace TauCeti.DynkinType

/-! ### Popov's Maximal-Parabolic Table -/

/-- Popov's classification predicate for triples `(t, n, i)` (`t : DynkinType`, `n i : ℕ`), which
holds when $n \ge 3$ and $i$ is a Bourbaki $1$-indexed simple-root node for which a connected
simple algebraic group $G$ of type $t$ acts generically $n$-transitively on $(G / P_i)^n$, and is
`False` outside the rank, degree, and node bounds below:
- $A_l$ ($l \ge 1$): $n \ge 3$, $1 \le i \le l$, and $n \cdot i \cdot (l + 1 - i) < (l + 1)^2$;
- $B_l$ ($l \ge 2$) and $C_l$ ($l \ge 2$): $n = 3$ and $i \in \{1, l\}$;
- $D_l$ ($l \ge 4$): $n = 3$ and $i \in \{1, l - 1, l\}$;
- $E_6$: $n \in \{3, 4\}$ and $i \in \{1, 6\}$;
- $E_7$: $n = 3$ and $i = 7$;
- $E_8$, $F_4$, $G_2$: false. -/
def InPopovMaximalParabolicTable (t : DynkinType) (n i : ℕ) : Prop :=
  match t with
  | .A l => 1 ≤ l ∧ 3 ≤ n ∧ 1 ≤ i ∧ i ≤ l ∧ n * i * (l + 1 - i) < (l + 1) ^ 2
  | .B l => 2 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l)
  | .C l => 2 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l)
  | .D l => 4 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l - 1 ∨ i = l)
  | .E6 => (n = 3 ∨ n = 4) ∧ (i = 1 ∨ i = 6)
  | .E7 => n = 3 ∧ i = 7
  | .E8 | .F4 | .G2 => False

/-- Definitional unfolding of `InPopovMaximalParabolicTable`. -/
theorem inPopovMaximalParabolicTable_def (t : DynkinType) (n i : ℕ) :
    t.InPopovMaximalParabolicTable n i =
      match t with
      | .A l => 1 ≤ l ∧ 3 ≤ n ∧ 1 ≤ i ∧ i ≤ l ∧ n * i * (l + 1 - i) < (l + 1) ^ 2
      | .B l => 2 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l)
      | .C l => 2 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l)
      | .D l => 4 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l - 1 ∨ i = l)
      | .E6 => (n = 3 ∨ n = 4) ∧ (i = 1 ∨ i = 6)
      | .E7 => n = 3 ∧ i = 7
      | .E8 | .F4 | .G2 => False :=
  rfl

/-- Decidability of membership in Popov's maximal-parabolic table. -/
instance instDecidableInPopovMaximalParabolicTable (t : DynkinType) (n i : ℕ) :
    Decidable (t.InPopovMaximalParabolicTable n i) :=
  match t with
  | .A l => inferInstanceAs (Decidable
      (1 ≤ l ∧ 3 ≤ n ∧ 1 ≤ i ∧ i ≤ l ∧ n * i * (l + 1 - i) < (l + 1) ^ 2))
  | .B l => inferInstanceAs (Decidable (2 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l)))
  | .C l => inferInstanceAs (Decidable (2 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l)))
  | .D l => inferInstanceAs (Decidable (4 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l - 1 ∨ i = l)))
  | .E6 => inferInstanceAs (Decidable ((n = 3 ∨ n = 4) ∧ (i = 1 ∨ i = 6)))
  | .E7 => inferInstanceAs (Decidable (n = 3 ∧ i = 7))
  | .E8 | .F4 | .G2 => inferInstanceAs (Decidable False)

/-- Type $A_l$ clause of `InPopovMaximalParabolicTable`. -/
@[simp, grind =] lemma inPopovMaximalParabolicTable_A (l n i : ℕ) :
    (A l).InPopovMaximalParabolicTable n i ↔
      1 ≤ l ∧ 3 ≤ n ∧ 1 ≤ i ∧ i ≤ l ∧ n * i * (l + 1 - i) < (l + 1) ^ 2 := Iff.rfl

/-- Type $B_l$ clause of `InPopovMaximalParabolicTable`. -/
@[simp, grind =] lemma inPopovMaximalParabolicTable_B (l n i : ℕ) :
    (B l).InPopovMaximalParabolicTable n i ↔ 2 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l) := Iff.rfl

/-- Type $C_l$ clause of `InPopovMaximalParabolicTable`. -/
@[simp, grind =] lemma inPopovMaximalParabolicTable_C (l n i : ℕ) :
    (C l).InPopovMaximalParabolicTable n i ↔ 2 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l) := Iff.rfl

/-- Type $D_l$ clause of `InPopovMaximalParabolicTable`. -/
@[simp, grind =] lemma inPopovMaximalParabolicTable_D (l n i : ℕ) :
    (D l).InPopovMaximalParabolicTable n i ↔
      4 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l - 1 ∨ i = l) := Iff.rfl

/-- Type $E_6$ clause of `InPopovMaximalParabolicTable`. -/
@[simp, grind =] lemma inPopovMaximalParabolicTable_E6 (n i : ℕ) :
    E6.InPopovMaximalParabolicTable n i ↔ (n = 3 ∨ n = 4) ∧ (i = 1 ∨ i = 6) := Iff.rfl

/-- Type $E_7$ clause of `InPopovMaximalParabolicTable`. -/
@[simp, grind =] lemma inPopovMaximalParabolicTable_E7 (n i : ℕ) :
    E7.InPopovMaximalParabolicTable n i ↔ n = 3 ∧ i = 7 := Iff.rfl

/-- Type $E_8$ has no entries in `InPopovMaximalParabolicTable`. -/
@[simp, grind .] lemma not_inPopovMaximalParabolicTable_E8 (n i : ℕ) :
    ¬ E8.InPopovMaximalParabolicTable n i := not_false

/-- Type $F_4$ has no entries in `InPopovMaximalParabolicTable`. -/
@[simp, grind .] lemma not_inPopovMaximalParabolicTable_F4 (n i : ℕ) :
    ¬ F4.InPopovMaximalParabolicTable n i := not_false

/-- Type $G_2$ has no entries in `InPopovMaximalParabolicTable`. -/
@[simp, grind .] lemma not_inPopovMaximalParabolicTable_G2 (n i : ℕ) :
    ¬ G2.InPopovMaximalParabolicTable n i := not_false

/-- Explicit disjunction characterization of `InPopovMaximalParabolicTable` across all Dynkin
families. -/
theorem inPopovMaximalParabolicTable_iff (t : DynkinType) (n i : ℕ) :
    t.InPopovMaximalParabolicTable n i ↔
      (∃ l, t = .A l ∧ 1 ≤ l ∧ 3 ≤ n ∧ 1 ≤ i ∧ i ≤ l ∧
        n * i * (l + 1 - i) < (l + 1) ^ 2) ∨
      (∃ l, t = .B l ∧ 2 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l)) ∨
      (∃ l, t = .C l ∧ 2 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l)) ∨
      (∃ l, t = .D l ∧ 4 ≤ l ∧ n = 3 ∧ (i = 1 ∨ i = l - 1 ∨ i = l)) ∨
      (t = .E6 ∧ (n = 3 ∨ n = 4) ∧ (i = 1 ∨ i = 6)) ∨
      (t = .E7 ∧ n = 3 ∧ i = 7) := by
  cases t <;> simp

/-- Every entry in Popov's maximal-parabolic table has transitivity degree $n \ge 3$. -/
theorem inPopovMaximalParabolicTable_imp_three_le {t : DynkinType} {n i : ℕ}
    (h : t.InPopovMaximalParabolicTable n i) : 3 ≤ n := by
  cases t <;> dsimp only [InPopovMaximalParabolicTable] at h <;> omega

/-- Every entry in Popov's maximal-parabolic table has Bourbaki node index $i \ge 1$. -/
theorem inPopovMaximalParabolicTable_imp_one_le {t : DynkinType} {n i : ℕ}
    (h : t.InPopovMaximalParabolicTable n i) : 1 ≤ i := by
  cases t <;> dsimp only [InPopovMaximalParabolicTable] at h <;> omega

/-- Every entry in Popov's maximal-parabolic table has Bourbaki node index $i \le \mathrm{rank}(t)$.
-/
theorem inPopovMaximalParabolicTable_imp_le_rank {t : DynkinType} {n i : ℕ}
    (h : t.InPopovMaximalParabolicTable n i) : i ≤ t.rank := by
  cases t <;> dsimp only [InPopovMaximalParabolicTable, rank] at h ⊢ <;> omega

/-- Popov's maximal-parabolic table is downward-closed in the transitivity degree for
$3 \le m \le n$. -/
theorem inPopovMaximalParabolicTable_mono_left {t : DynkinType} {m n i : ℕ}
    (hm : 3 ≤ m) (hmn : m ≤ n) (h : t.InPopovMaximalParabolicTable n i) :
    t.InPopovMaximalParabolicTable m i := by
  cases t with
  | A l =>
    rcases (inPopovMaximalParabolicTable_A l n i).mp h with ⟨hl, _, hi1, hil, hlt⟩
    exact (inPopovMaximalParabolicTable_A l m i).mpr ⟨hl, hm, hi1, hil,
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmn)) hlt⟩
  | B l | C l | D l | E6 | E7 =>
    dsimp only [InPopovMaximalParabolicTable] at h ⊢; omega
  | E8 | F4 | G2 => exact h

/-- In type $A_1$, Popov's table consists solely of the triple $(A_1, 3, 1)$. -/
theorem inPopovMaximalParabolicTable_A_one_iff (n i : ℕ) :
    (A 1).InPopovMaximalParabolicTable n i ↔ n = 3 ∧ i = 1 := by
  rw [inPopovMaximalParabolicTable_A]
  refine ⟨fun ⟨_, hn, hi1, hil, hlt⟩ ↦ ?_, fun ⟨hn, hi⟩ ↦ by subst hn hi; omega⟩
  have hi : i = 1 := by omega
  subst hi; exact ⟨by omega, rfl⟩

/-- In type $A_l$ ($l \ge 1$) at the first node $i = 1$ (projective space $\mathbb{P}^l$), Popov's
table holds precisely for $3 \le n \le l + 2$. -/
theorem inPopovMaximalParabolicTable_A_first_iff {l : ℕ} (hl : 1 ≤ l) (n : ℕ) :
    (A l).InPopovMaximalParabolicTable n 1 ↔ 3 ≤ n ∧ n ≤ l + 2 := by
  rw [inPopovMaximalParabolicTable_A, Nat.add_sub_cancel, mul_one]
  refine ⟨fun ⟨_, hn, _, _, hlt⟩ ↦ ⟨hn, ?_⟩,
    fun ⟨hn3, hnle⟩ ↦ ⟨hl, hn3, le_rfl, hl, ?_⟩⟩
  · by_contra hgt
    have : (l + 3) * l ≤ n * l := Nat.mul_le_mul_right l (by omega)
    nlinarith
  · have : n * l ≤ (l + 2) * l := Nat.mul_le_mul_right l hnle
    nlinarith

/-! ### Littelmann--Stembridge Spherical Maximal Parabolic List -/

/-- The Littelmann--Stembridge / Magyar--Weyman--Zelevinsky list of pairs `(t, i)`
(`t : DynkinType`, `i : ℕ`), holding when $i$ is a Bourbaki $1$-indexed simple-root node for which
the symmetric maximal double flag variety $(G / P_i) \times (G / P_i)$ is spherical, and `False`
outside the rank and node bounds below:
- $A_l$ ($l \ge 1$): $1 \le i \le l$;
- $B_l$ ($l \ge 2$) and $C_l$ ($l \ge 2$): $i \in \{1, l\}$;
- $D_l$ ($l \ge 4$): $i \in \{1, l - 1, l\}$;
- $E_6$: $i \in \{1, 6\}$;
- $E_7$: $i = 7$;
- $E_8$, $F_4$, $G_2$: false. -/
def InSphericalMaximalList (t : DynkinType) (i : ℕ) : Prop :=
  match t with
  | .A l => 1 ≤ l ∧ 1 ≤ i ∧ i ≤ l
  | .B l => 2 ≤ l ∧ (i = 1 ∨ i = l)
  | .C l => 2 ≤ l ∧ (i = 1 ∨ i = l)
  | .D l => 4 ≤ l ∧ (i = 1 ∨ i = l - 1 ∨ i = l)
  | .E6 => i = 1 ∨ i = 6
  | .E7 => i = 7
  | .E8 | .F4 | .G2 => False

/-- Definitional unfolding of `InSphericalMaximalList`. -/
theorem inSphericalMaximalList_def (t : DynkinType) (i : ℕ) :
    t.InSphericalMaximalList i =
      match t with
      | .A l => 1 ≤ l ∧ 1 ≤ i ∧ i ≤ l
      | .B l => 2 ≤ l ∧ (i = 1 ∨ i = l)
      | .C l => 2 ≤ l ∧ (i = 1 ∨ i = l)
      | .D l => 4 ≤ l ∧ (i = 1 ∨ i = l - 1 ∨ i = l)
      | .E6 => i = 1 ∨ i = 6
      | .E7 => i = 7
      | .E8 | .F4 | .G2 => False :=
  rfl

/-- Decidability of membership in the Littelmann--Stembridge spherical maximal parabolic list. -/
instance instDecidableInSphericalMaximalList (t : DynkinType) (i : ℕ) :
    Decidable (t.InSphericalMaximalList i) :=
  match t with
  | .A l => inferInstanceAs (Decidable (1 ≤ l ∧ 1 ≤ i ∧ i ≤ l))
  | .B l => inferInstanceAs (Decidable (2 ≤ l ∧ (i = 1 ∨ i = l)))
  | .C l => inferInstanceAs (Decidable (2 ≤ l ∧ (i = 1 ∨ i = l)))
  | .D l => inferInstanceAs (Decidable (4 ≤ l ∧ (i = 1 ∨ i = l - 1 ∨ i = l)))
  | .E6 => inferInstanceAs (Decidable (i = 1 ∨ i = 6))
  | .E7 => inferInstanceAs (Decidable (i = 7))
  | .E8 | .F4 | .G2 => inferInstanceAs (Decidable False)

/-- Type $A_l$ clause of `InSphericalMaximalList`. -/
@[simp, grind =] lemma inSphericalMaximalList_A (l i : ℕ) :
    (A l).InSphericalMaximalList i ↔ 1 ≤ l ∧ 1 ≤ i ∧ i ≤ l := Iff.rfl

/-- Type $B_l$ clause of `InSphericalMaximalList`. -/
@[simp, grind =] lemma inSphericalMaximalList_B (l i : ℕ) :
    (B l).InSphericalMaximalList i ↔ 2 ≤ l ∧ (i = 1 ∨ i = l) := Iff.rfl

/-- Type $C_l$ clause of `InSphericalMaximalList`. -/
@[simp, grind =] lemma inSphericalMaximalList_C (l i : ℕ) :
    (C l).InSphericalMaximalList i ↔ 2 ≤ l ∧ (i = 1 ∨ i = l) := Iff.rfl

/-- Type $D_l$ clause of `InSphericalMaximalList`. -/
@[simp, grind =] lemma inSphericalMaximalList_D (l i : ℕ) :
    (D l).InSphericalMaximalList i ↔ 4 ≤ l ∧ (i = 1 ∨ i = l - 1 ∨ i = l) := Iff.rfl

/-- Type $E_6$ clause of `InSphericalMaximalList`. -/
@[simp, grind =] lemma inSphericalMaximalList_E6 (i : ℕ) :
    E6.InSphericalMaximalList i ↔ i = 1 ∨ i = 6 := Iff.rfl

/-- Type $E_7$ clause of `InSphericalMaximalList`. -/
@[simp, grind =] lemma inSphericalMaximalList_E7 (i : ℕ) :
    E7.InSphericalMaximalList i ↔ i = 7 := Iff.rfl

/-- Type $E_8$ has no entries in `InSphericalMaximalList`. -/
@[simp, grind .] lemma not_inSphericalMaximalList_E8 (i : ℕ) :
    ¬ E8.InSphericalMaximalList i := not_false

/-- Type $F_4$ has no entries in `InSphericalMaximalList`. -/
@[simp, grind .] lemma not_inSphericalMaximalList_F4 (i : ℕ) :
    ¬ F4.InSphericalMaximalList i := not_false

/-- Type $G_2$ has no entries in `InSphericalMaximalList`. -/
@[simp, grind .] lemma not_inSphericalMaximalList_G2 (i : ℕ) :
    ¬ G2.InSphericalMaximalList i := not_false

/-- Explicit disjunction characterization of `InSphericalMaximalList` across all Dynkin families. -/
theorem inSphericalMaximalList_iff (t : DynkinType) (i : ℕ) :
    t.InSphericalMaximalList i ↔
      (∃ l, t = .A l ∧ 1 ≤ l ∧ 1 ≤ i ∧ i ≤ l) ∨
      (∃ l, t = .B l ∧ 2 ≤ l ∧ (i = 1 ∨ i = l)) ∨
      (∃ l, t = .C l ∧ 2 ≤ l ∧ (i = 1 ∨ i = l)) ∨
      (∃ l, t = .D l ∧ 4 ≤ l ∧ (i = 1 ∨ i = l - 1 ∨ i = l)) ∨
      (t = .E6 ∧ (i = 1 ∨ i = 6)) ∨
      (t = .E7 ∧ i = 7) := by
  cases t <;> simp

/-- Exact coincidence between the $n = 3$ slice of Popov's maximal-parabolic table and the
Littelmann--Stembridge spherical maximal parabolic list across all Dynkin types and indices. -/
theorem inPopovMaximalParabolicTable_three_iff_inSphericalMaximalList {t : DynkinType} {i : ℕ} :
    t.InPopovMaximalParabolicTable 3 i ↔ t.InSphericalMaximalList i := by
  cases t with
  | A l =>
    rw [inPopovMaximalParabolicTable_A, inSphericalMaximalList_A]
    refine ⟨fun ⟨hl, _, hi1, hil, _⟩ ↦ ⟨hl, hi1, hil⟩,
      fun ⟨hl, hi1, hil⟩ ↦ ⟨hl, le_rfl, hi1, hil, ?_⟩⟩
    have hineq : (3 : ℤ) * i * (l + 1 - i) < ((l + 1 : ℤ)) ^ 2 := by
      have hsq :
          4 * (i : ℤ) * (l + 1 - i) + (l + 1 - 2 * (i : ℤ)) ^ 2 = ((l + 1 : ℤ)) ^ 2 := by
        ring
      have hpos : 0 < (i : ℤ) * (l + 1 - i) := mul_pos (by omega) (by omega)
      nlinarith [sq_nonneg (l + 1 - 2 * (i : ℤ))]
    have hnat : ((3 * i * (l + 1 - i) : ℕ) : ℤ) = 3 * (i : ℤ) * (l + 1 - i) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat]
    exact Nat.cast_lt (α := ℤ).mp (by rw [hnat]; simpa [Nat.cast_pow] using hineq)
  | B l | C l | D l | E6 | E7 | E8 | F4 | G2 =>
    simp

/-- Every entry in Popov's maximal-parabolic table belongs to the Littelmann--Stembridge spherical
maximal parabolic list. -/
theorem inPopovMaximalParabolicTable_imp_inSphericalMaximalList {t : DynkinType} {n i : ℕ}
    (h : t.InPopovMaximalParabolicTable n i) : t.InSphericalMaximalList i :=
  inPopovMaximalParabolicTable_three_iff_inSphericalMaximalList.mp
    (inPopovMaximalParabolicTable_mono_left le_rfl (inPopovMaximalParabolicTable_imp_three_le h) h)

/-- Every entry in the spherical maximal parabolic list has Bourbaki node index $i \ge 1$. -/
theorem inSphericalMaximalList_imp_one_le {t : DynkinType} {i : ℕ}
    (h : t.InSphericalMaximalList i) : 1 ≤ i :=
  inPopovMaximalParabolicTable_imp_one_le
    (inPopovMaximalParabolicTable_three_iff_inSphericalMaximalList.mpr h)

/-- Every entry in the spherical maximal parabolic list has Bourbaki node index
$i \le \mathrm{rank}(t)$. -/
theorem inSphericalMaximalList_imp_le_rank {t : DynkinType} {i : ℕ}
    (h : t.InSphericalMaximalList i) : i ≤ t.rank :=
  inPopovMaximalParabolicTable_imp_le_rank
    (inPopovMaximalParabolicTable_three_iff_inSphericalMaximalList.mpr h)

/-! ### Maximal Parabolic Subsets of Simple Roots -/

/-- A subset $J \subseteq \mathrm{Fin}(\mathrm{rank}(t))$ of simple roots is a **maximal parabolic
subset** if it omits exactly one simple root, i.e., $J = \{i\}^c$ for some
$i \in \mathrm{Fin}(\mathrm{rank}(t))$. -/
def IsMaximalParabolicSubset {t : DynkinType} (J : Set (Fin t.rank)) : Prop :=
  ∃ i : Fin t.rank, J = {i}ᶜ

/-- Definitional unfolding of `IsMaximalParabolicSubset`. -/
theorem isMaximalParabolicSubset_def {t : DynkinType} (J : Set (Fin t.rank)) :
    IsMaximalParabolicSubset J = (∃ i : Fin t.rank, J = {i}ᶜ) := rfl

/-- Characterization of `IsMaximalParabolicSubset` by existence of a single omitted root index. -/
@[grind =]
theorem isMaximalParabolicSubset_iff {t : DynkinType} (J : Set (Fin t.rank)) :
    IsMaximalParabolicSubset J ↔ ∃ i : Fin t.rank, J = {i}ᶜ := Iff.rfl

/-- The complement of any singleton simple-root index is a maximal parabolic subset. -/
@[simp]
theorem isMaximalParabolicSubset_compl_singleton {t : DynkinType} (i : Fin t.rank) :
    IsMaximalParabolicSubset ({i}ᶜ : Set (Fin t.rank)) :=
  ⟨i, rfl⟩

/-- Every maximal parabolic subset is a proper subset of `Set.univ`. -/
theorem ne_univ_of_isMaximalParabolicSubset {t : DynkinType} {J : Set (Fin t.rank)}
    (hJ : IsMaximalParabolicSubset J) : J ≠ Set.univ := by
  rcases hJ with ⟨i, rfl⟩
  intro h
  have hi : i ∈ ({i}ᶜ : Set (Fin t.rank)) := h ▸ Set.mem_univ i
  exact hi rfl

/-- A subset of `Fin t.rank` is a maximal parabolic subset if and only if it omits a unique simple
root index. -/
theorem isMaximalParabolicSubset_iff_existsUnique_notMem {t : DynkinType}
    {J : Set (Fin t.rank)} :
    IsMaximalParabolicSubset J ↔ ∃! i : Fin t.rank, i ∉ J := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, by simp, fun j hj ↦ by simpa using hj⟩
  · rintro ⟨i, hi, huniq⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun hj hji ↦ hi (hji ▸ hj), fun hji ↦ by_contra fun hj ↦ hji (huniq j hj)⟩

/-- A subset of `Fin t.rank` is a maximal parabolic subset if and only if it is a coatom in the
lattice `Set (Fin t.rank)`. -/
theorem isMaximalParabolicSubset_iff_isCoatom {t : DynkinType} {J : Set (Fin t.rank)} :
    IsMaximalParabolicSubset J ↔ IsCoatom J := by
  rw [isMaximalParabolicSubset_iff, Set.isCoatom_iff]

/-- Every proper subset of `Fin t.rank` omits some simple root $i$ and is therefore contained in the
maximal parabolic subset $\{i\}^c$. -/
theorem exists_notMem_and_subset_compl_singleton_of_ne_univ {t : DynkinType}
    {J : Set (Fin t.rank)} (hJ : J ≠ Set.univ) :
    ∃ i : Fin t.rank, i ∉ J ∧ J ⊆ {i}ᶜ := by
  obtain ⟨i, hi⟩ : ∃ i : Fin t.rank, i ∉ J := by
    by_contra! hall
    exact hJ (Set.eq_univ_of_forall hall)
  exact ⟨i, hi, fun j hj hji ↦ hi (hji ▸ hj)⟩

/-- Two maximal parabolic subsets $\{i\}^c$ and $\{j\}^c$ on `Fin t.rank` coincide if and only if
their omitted simple-root indices $i$ and $j$ are equal. -/
theorem compl_singleton_eq_iff {t : DynkinType} {i j : Fin t.rank} :
    ({i}ᶜ : Set (Fin t.rank)) = {j}ᶜ ↔ i = j := by
  simp

/-! ### Bourbaki Dynkin Diagram Opposition Involution -/

/-- The Bourbaki Dynkin diagram opposition involution $-w_0$ on `Fin t.rank`:
- on $A_l$, reverses the chain via `Fin.rev`;
- on $D_l$ with $l$ odd and $l \ge 4$, swaps the two spin nodes $l - 2 \leftrightarrow l - 1$;
- on $E_6$, swaps $0 \leftrightarrow 5$ and $2 \leftrightarrow 4$ while fixing $1$ and $3$;
- on $B_l$, $C_l$, $D_l$ ($l$ even or $l < 4$), $E_7$, $E_8$, $F_4$, and $G_2$, acts as the
  identity. -/
def diagramOpposition : (t : DynkinType) → Fin t.rank → Fin t.rank
  | .A _ => Fin.rev
  | .D l =>
    if h : l % 2 = 1 ∧ 4 ≤ l then
      Equiv.swap (⟨l - 2, by omega⟩ : Fin l) ⟨l - 1, by omega⟩
    else
      id
  | .E6 => fun i ↦ Equiv.swap (0 : Fin 6) 5 (Equiv.swap (2 : Fin 6) 4 i)
  | .B _ | .C _ | .E7 | .E8 | .F4 | .G2 => id

/-- Definitional unfolding of `diagramOpposition` on a Dynkin type. -/
theorem diagramOpposition_def (t : DynkinType) :
    t.diagramOpposition =
      match t with
      | .A _ => Fin.rev
      | .D l =>
        if h : l % 2 = 1 ∧ 4 ≤ l then
          Equiv.swap (⟨l - 2, by omega⟩ : Fin l) ⟨l - 1, by omega⟩
        else
          id
      | .E6 => fun i ↦ Equiv.swap (0 : Fin 6) 5 (Equiv.swap (2 : Fin 6) 4 i)
      | .B _ | .C _ | .E7 | .E8 | .F4 | .G2 => id :=
  rfl

/-- In type $A_l$, `diagramOpposition` reverses the Dynkin chain via `Fin.rev`. -/
@[simp, grind =] lemma diagramOpposition_A (l : ℕ) (i : Fin l) :
    (A l).diagramOpposition i = i.rev := rfl

/-- In type $B_l$, `diagramOpposition` is the identity. -/
@[simp, grind =] lemma diagramOpposition_B (l : ℕ) (i : Fin l) :
    (B l).diagramOpposition i = i := rfl

/-- In type $C_l$, `diagramOpposition` is the identity. -/
@[simp, grind =] lemma diagramOpposition_C (l : ℕ) (i : Fin l) :
    (C l).diagramOpposition i = i := rfl

/-- In type $D_l$ with $l$ even, `diagramOpposition` is the identity. -/
@[simp, grind =] lemma diagramOpposition_D_of_even {l : ℕ} (hl : Even l) (i : Fin l) :
    (D l).diagramOpposition i = i := by
  have hnot : ¬ (l % 2 = 1 ∧ 4 ≤ l) := by rcases hl with ⟨k, rfl⟩; omega
  simp [diagramOpposition, hnot]

/-- In type $D_l$ with $l$ odd and $l \ge 4$, `diagramOpposition` swaps the two spin nodes
$l - 2 \leftrightarrow l - 1$. -/
@[simp, grind =] lemma diagramOpposition_D_of_odd {l : ℕ} (hodd : Odd l) (hl : 4 ≤ l) (i : Fin l) :
    (D l).diagramOpposition i =
      Equiv.swap (⟨l - 2, by omega⟩ : Fin l) ⟨l - 1, by omega⟩ i := by
  have hcond : l % 2 = 1 ∧ 4 ≤ l := by rcases hodd with ⟨k, rfl⟩; omega
  simp [diagramOpposition, hcond]

/-- In degenerate type $D_l$ with $l < 4$, `diagramOpposition` is the identity. -/
@[simp, grind =] lemma diagramOpposition_D_of_lt_four {l : ℕ} (hl : l < 4) (i : Fin l) :
    (D l).diagramOpposition i = i := by
  have hnot : ¬ (l % 2 = 1 ∧ 4 ≤ l) := by omega
  simp [diagramOpposition, hnot]

/-- In type $E_6$, `diagramOpposition` swaps $0 \leftrightarrow 5$ and $2 \leftrightarrow 4$ while
fixing $1$ and $3$. -/
@[simp, grind =] lemma diagramOpposition_E6 (i : Fin 6) :
    E6.diagramOpposition i = Equiv.swap (0 : Fin 6) 5 (Equiv.swap (2 : Fin 6) 4 i) := rfl

/-- In type $E_7$, `diagramOpposition` is the identity. -/
@[simp, grind =] lemma diagramOpposition_E7 (i : Fin 7) : E7.diagramOpposition i = i := rfl

/-- In type $E_8$, `diagramOpposition` is the identity. -/
@[simp, grind =] lemma diagramOpposition_E8 (i : Fin 8) : E8.diagramOpposition i = i := rfl

/-- In type $F_4$, `diagramOpposition` is the identity. -/
@[simp, grind =] lemma diagramOpposition_F4 (i : Fin 4) : F4.diagramOpposition i = i := rfl

/-- In type $G_2$, `diagramOpposition` is the identity. -/
@[simp, grind =] lemma diagramOpposition_G2 (i : Fin 2) : G2.diagramOpposition i = i := rfl

/-- The Dynkin diagram opposition map is an involution on `Fin t.rank`. -/
theorem diagramOpposition_involutive (t : DynkinType) :
    Function.Involutive t.diagramOpposition := by
  intro i
  cases t with
  | A l => exact Fin.rev_rev i
  | B l | C l | E7 | E8 | F4 | G2 => rfl
  | D l =>
    change Fin l at i
    rcases Nat.even_or_odd l with heven | hodd
    · simp [heven]
    · by_cases hl : 4 ≤ l
      · simp [diagramOpposition_D_of_odd hodd hl]
      · simp [Nat.lt_of_not_ge hl]
  | E6 =>
    change Fin 6 at i
    fin_cases i <;> simp [Equiv.swap_apply_def]

/-- The Dynkin diagram opposition map is a bijection on `Fin t.rank`. -/
theorem diagramOpposition_bijective (t : DynkinType) :
    Function.Bijective t.diagramOpposition :=
  t.diagramOpposition_involutive.bijective

/-- Applying `diagramOpposition` twice returns the original simple-root index. -/
@[simp, grind =]
theorem diagramOpposition_apply_apply (t : DynkinType) (i : Fin t.rank) :
    t.diagramOpposition (t.diagramOpposition i) = i :=
  t.diagramOpposition_involutive i

/-- The Bourbaki Dynkin diagram opposition involution bundled as a permutation of `Fin t.rank`. -/
def diagramOppositionPerm (t : DynkinType) : Equiv.Perm (Fin t.rank) where
  toFun := t.diagramOpposition
  invFun := t.diagramOpposition
  left_inv := t.diagramOpposition_involutive
  right_inv := t.diagramOpposition_involutive

/-- Definitional characterization of the forward map of `diagramOppositionPerm`. -/
theorem diagramOppositionPerm_def (t : DynkinType) :
    (t.diagramOppositionPerm : Fin t.rank → Fin t.rank) = t.diagramOpposition := rfl

/-- Evaluating `diagramOppositionPerm` equals `diagramOpposition`. -/
@[simp, grind =] lemma diagramOppositionPerm_apply (t : DynkinType) (i : Fin t.rank) :
    t.diagramOppositionPerm i = t.diagramOpposition i := rfl

/-- `diagramOppositionPerm` is its own inverse. -/
@[simp, grind =] lemma diagramOppositionPerm_symm (t : DynkinType) :
    t.diagramOppositionPerm.symm = t.diagramOppositionPerm := rfl

/-- Evaluating the inverse of `diagramOppositionPerm` equals `diagramOpposition`. -/
lemma diagramOppositionPerm_symm_apply (t : DynkinType) (i : Fin t.rank) :
    t.diagramOppositionPerm.symm i = t.diagramOpposition i := rfl

/-- Composing `diagramOppositionPerm` with itself yields the identity permutation. -/
@[simp, grind =]
theorem diagramOppositionPerm_trans_self (t : DynkinType) :
    t.diagramOppositionPerm.trans t.diagramOppositionPerm = Equiv.refl (Fin t.rank) :=
  Equiv.ext fun i ↦ t.diagramOpposition_apply_apply i

/-- Popov's maximal-parabolic table is invariant under the Bourbaki Dynkin diagram opposition
involution. -/
theorem inPopovMaximalParabolicTable_diagramOpposition_iff (t : DynkinType) (n : ℕ)
    (i : Fin t.rank) :
    t.InPopovMaximalParabolicTable n ((t.diagramOpposition i).val + 1) ↔
      t.InPopovMaximalParabolicTable n (i.val + 1) := by
  cases t with
  | A l =>
    change Fin l at i
    simp only [diagramOpposition_A, inPopovMaximalParabolicTable_A, Fin.val_rev]
    have hhi : i.val < l := i.isLt
    have h1 : l - (i.val + 1) + 1 = l - i.val := by omega
    have h2 : l + 1 - (l - i.val) = i.val + 1 := by omega
    have h3 : l + 1 - (i.val + 1) = l - i.val := by omega
    rw [h1, h2, h3, show n * (l - i.val) * (i.val + 1) = n * (i.val + 1) * (l - i.val) by ring]
    exact ⟨fun ⟨hl, hn, _, _, hlt⟩ ↦ ⟨hl, hn, by omega, by omega, hlt⟩,
      fun ⟨hl, hn, _, _, hlt⟩ ↦ ⟨hl, hn, by omega, by omega, hlt⟩⟩
  | B l | C l | E7 | E8 | F4 | G2 => rfl
  | D l =>
    change Fin l at i
    rcases Nat.even_or_odd l with heven | hodd
    · simp [heven]
    · by_cases hl : 4 ≤ l
      · simp only [diagramOpposition_D_of_odd hodd hl, inPopovMaximalParabolicTable_D]
        by_cases h1 : i = ⟨l - 2, by omega⟩
        · rw [h1, Equiv.swap_apply_left]
          constructor <;> rintro ⟨hl4, hn, _⟩ <;> exact ⟨hl4, hn, by dsimp only; omega⟩
        · by_cases h2 : i = ⟨l - 1, by omega⟩
          · rw [h2, Equiv.swap_apply_right]
            constructor <;> rintro ⟨hl4, hn, _⟩ <;> exact ⟨hl4, hn, by dsimp only; omega⟩
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · simp [Nat.lt_of_not_ge hl]
  | E6 => change Fin 6 at i; fin_cases i <;> simp [Equiv.swap_apply_def]

/-- The Littelmann--Stembridge spherical maximal parabolic list is invariant under the Bourbaki
Dynkin diagram opposition involution. -/
theorem inSphericalMaximalList_diagramOpposition_iff (t : DynkinType) (i : Fin t.rank) :
    t.InSphericalMaximalList ((t.diagramOpposition i).val + 1) ↔
      t.InSphericalMaximalList (i.val + 1) := by
  rw [← inPopovMaximalParabolicTable_three_iff_inSphericalMaximalList,
    ← inPopovMaximalParabolicTable_three_iff_inSphericalMaximalList]
  exact inPopovMaximalParabolicTable_diagramOpposition_iff t 3 i

/-- Any involution mapping a set into itself stabilizes that set under forward image. -/
private lemma image_involutive_eq_self_of_mapsTo {α : Type*} {f : α → α} {S : Set α}
    (hinv : Function.Involutive f) (hmap : ∀ x ∈ S, f x ∈ S) : f '' S = S := by
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hmap y hy, fun hx ↦ ⟨f x, hmap x hx, hinv x⟩⟩

/-- A subset of `Fin t.rank` is fixed by `diagramOpposition` if and only if its complement is fixed
by `diagramOpposition`. -/
theorem diagramOpposition_image_compl_eq_iff (t : DynkinType) (S : Set (Fin t.rank)) :
    t.diagramOpposition '' Sᶜ = Sᶜ ↔ t.diagramOpposition '' S = S := by
  rw [Set.image_compl_eq t.diagramOpposition_bijective, compl_inj_iff]

/-- In type $B_l$, every subset of simple roots is fixed by `diagramOpposition`. -/
theorem diagramOpposition_image_B (l : ℕ) (S : Set (Fin l)) :
    (B l).diagramOpposition '' S = S := Set.image_id S

/-- In type $C_l$, every subset of simple roots is fixed by `diagramOpposition`. -/
theorem diagramOpposition_image_C (l : ℕ) (S : Set (Fin l)) :
    (C l).diagramOpposition '' S = S := Set.image_id S

/-- In type $B_l$ ($l \ge 2$), the omitted endpoint set $\{0, l - 1\}$ is fixed by
`diagramOpposition`. -/
theorem diagramOpposition_image_B_endpoints {l : ℕ} (hl : 2 ≤ l) :
    (B l).diagramOpposition '' ({⟨0, by omega⟩, ⟨l - 1, by omega⟩} : Set (Fin l)) =
      ({⟨0, by omega⟩, ⟨l - 1, by omega⟩} : Set (Fin l)) :=
  diagramOpposition_image_B l _

/-- In type $C_l$ ($l \ge 2$), the omitted endpoint set $\{0, l - 1\}$ is fixed by
`diagramOpposition`. -/
theorem diagramOpposition_image_C_endpoints {l : ℕ} (hl : 2 ≤ l) :
    (C l).diagramOpposition '' ({⟨0, by omega⟩, ⟨l - 1, by omega⟩} : Set (Fin l)) =
      ({⟨0, by omega⟩, ⟨l - 1, by omega⟩} : Set (Fin l)) :=
  diagramOpposition_image_C l _

/-- In type $D_l$ with $l$ even, every subset of simple roots is fixed by `diagramOpposition`. -/
theorem diagramOpposition_image_D_of_even {l : ℕ} (hl : Even l) (S : Set (Fin l)) :
    (D l).diagramOpposition '' S = S := by
  refine image_involutive_eq_self_of_mapsTo (α := Fin l) (D l).diagramOpposition_involutive
    fun i hi ↦ ?_
  simpa [hl] using hi

/-- In type $D_l$ ($l \ge 4$), the omitted spin-node pair $\{l - 2, l - 1\}$ is fixed by
`diagramOpposition` for both parities of $l$. -/
theorem diagramOpposition_image_D_spin_pair {l : ℕ} (hl : 4 ≤ l) :
    (D l).diagramOpposition '' ({⟨l - 2, by omega⟩, ⟨l - 1, by omega⟩} : Set (Fin l)) =
      ({⟨l - 2, by omega⟩, ⟨l - 1, by omega⟩} : Set (Fin l)) := by
  rcases Nat.even_or_odd l with heven | hodd
  · exact diagramOpposition_image_D_of_even heven _
  · refine image_involutive_eq_self_of_mapsTo (α := Fin l) (D l).diagramOpposition_involutive
      fun i hi ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    rcases hi with rfl | rfl
    · right; simp [diagramOpposition_D_of_odd hodd hl]
    · left; simp [diagramOpposition_D_of_odd hodd hl]

/-- In type $D_l$ ($l \ge 4$), the spherical omitted set $\{0, l - 2, l - 1\}$ is fixed by
`diagramOpposition` for both parities of $l$. -/
theorem diagramOpposition_image_D_spherical {l : ℕ} (hl : 4 ≤ l) :
    (D l).diagramOpposition ''
        ({⟨0, by omega⟩, ⟨l - 2, by omega⟩, ⟨l - 1, by omega⟩} : Set (Fin l)) =
      ({⟨0, by omega⟩, ⟨l - 2, by omega⟩, ⟨l - 1, by omega⟩} : Set (Fin l)) := by
  rcases Nat.even_or_odd l with heven | hodd
  · exact diagramOpposition_image_D_of_even heven _
  · refine image_involutive_eq_self_of_mapsTo (α := Fin l) (D l).diagramOpposition_involutive
      fun i hi ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    rcases hi with rfl | rfl | rfl
    · left
      rw [diagramOpposition_D_of_odd hodd hl, Equiv.swap_apply_of_ne_of_ne] <;>
        exact fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    · right; right; simp [diagramOpposition_D_of_odd hodd hl]
    · right; left; simp [diagramOpposition_D_of_odd hodd hl]

/-- In type $D_l$ ($l \ge 4$), the omitted set $\{0, l - 1\}$ is fixed by `diagramOpposition` if and
only if $l$ is even. -/
theorem diagramOpposition_image_D_first_last_iff_even {l : ℕ} (hl : 4 ≤ l) :
    (D l).diagramOpposition '' ({⟨0, by omega⟩, ⟨l - 1, by omega⟩} : Set (Fin l)) =
        ({⟨0, by omega⟩, ⟨l - 1, by omega⟩} : Set (Fin l)) ↔
      Even l := by
  constructor
  · intro heq
    by_contra hne
    have hodd : Odd l := Nat.not_even_iff_odd.mp hne
    have hmem : (D l).diagramOpposition (⟨l - 1, by omega⟩ : Fin l) ∈
        (D l).diagramOpposition '' ({⟨0, by omega⟩, ⟨l - 1, by omega⟩} : Set (Fin l)) :=
      Set.mem_image_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [heq, diagramOpposition_D_of_odd hodd hl, Equiv.swap_apply_right] at hmem
    rcases Set.mem_insert_iff.mp hmem with h0 | h1
    · have := congrArg Fin.val h0; dsimp at this; omega
    · have := congrArg Fin.val (Set.mem_singleton_iff.mp h1); dsimp at this; omega
  · intro heven
    exact diagramOpposition_image_D_of_even heven _

/-- In type $D_5$, `diagramOpposition` sends the omitted set $\{0, 4\}$ to $\{0, 3\}$. -/
theorem diagramOpposition_image_D_five_first_last :
    (D 5).diagramOpposition '' ({0, 4} : Set (Fin 5)) = ({0, 3} : Set (Fin 5)) := by
  have hodd : Odd 5 := by decide
  have hl : 4 ≤ 5 := by decide
  have h0 : (D 5).diagramOpposition (0 : Fin 5) = (0 : Fin 5) := by
    rw [diagramOpposition_D_of_odd hodd hl, Equiv.swap_apply_of_ne_of_ne] <;>
      exact fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have h4 : (D 5).diagramOpposition (4 : Fin 5) = (3 : Fin 5) := by
    rw [diagramOpposition_D_of_odd hodd hl]
    exact Equiv.swap_apply_right (⟨3, by decide⟩ : Fin 5) ⟨4, by decide⟩
  exact (Set.image_pair (f := ((D 5).diagramOpposition : Fin 5 → Fin 5))
    (0 : Fin 5) (4 : Fin 5)).trans (by simp only [h0, h4]; rfl)

/-- Explicit odd-rank counterexample at $D_5$: `diagramOpposition` does not fix $\{0, 4\}$ (mapping
it to $\{0, 3\}$ by `diagramOpposition_image_D_five_first_last`). -/
theorem diagramOpposition_image_D_five_first_last_ne :
    (D 5).diagramOpposition '' ({0, 4} : Set (Fin 5)) ≠ ({0, 4} : Set (Fin 5)) :=
  (diagramOpposition_image_D_first_last_iff_even (l := 5) (by decide)).not.mpr
    (by decide : ¬ Even 5)

/-- In type $E_6$, the omitted endpoint set $\{0, 5\}$ is fixed by `diagramOpposition`. -/
theorem diagramOpposition_image_E6_endpoints :
    E6.diagramOpposition '' ({0, 5} : Set (Fin 6)) = ({0, 5} : Set (Fin 6)) := by
  refine image_involutive_eq_self_of_mapsTo (α := Fin 6) E6.diagramOpposition_involutive
    fun i hi ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
  rcases hi with rfl | rfl <;> simp [Equiv.swap_apply_def]

/-! ### Concrete Witnesses Across All Dynkin Families -/

/-- Type $A$ witnesses at $A_1$, $A_2$, and $A_3$ showing sharp transitivity thresholds. -/
theorem inPopovMaximalParabolicTable_A_witnesses :
    (A 1).InPopovMaximalParabolicTable 3 1 ∧ ¬ (A 1).InPopovMaximalParabolicTable 4 1 ∧
      (A 2).InPopovMaximalParabolicTable 4 1 ∧ ¬ (A 2).InPopovMaximalParabolicTable 5 1 ∧
      (A 3).InPopovMaximalParabolicTable 5 1 ∧ (A 3).InPopovMaximalParabolicTable 3 2 ∧
      ¬ (A 3).InPopovMaximalParabolicTable 4 2 := by decide

/-- Types $B_2$ and $C_3$ witnesses at endpoints versus interior nodes and $n = 4$. -/
theorem inPopovMaximalParabolicTable_B_C_witnesses :
    (B 2).InPopovMaximalParabolicTable 3 1 ∧ (B 2).InPopovMaximalParabolicTable 3 2 ∧
      ¬ (B 2).InPopovMaximalParabolicTable 4 1 ∧ (C 3).InPopovMaximalParabolicTable 3 1 ∧
      (C 3).InPopovMaximalParabolicTable 3 3 ∧ ¬ (C 3).InPopovMaximalParabolicTable 3 2 := by
  decide

/-- Types $D_4$ and $D_5$ witnesses at nodes $\{1, l - 1, l\}$ versus interior node $2$. -/
theorem inPopovMaximalParabolicTable_D_witnesses :
    (D 4).InPopovMaximalParabolicTable 3 1 ∧ (D 4).InPopovMaximalParabolicTable 3 3 ∧
      (D 4).InPopovMaximalParabolicTable 3 4 ∧ ¬ (D 4).InPopovMaximalParabolicTable 3 2 ∧
      (D 5).InPopovMaximalParabolicTable 3 4 ∧ (D 5).InPopovMaximalParabolicTable 3 5 ∧
      ¬ (D 5).InPopovMaximalParabolicTable 3 2 := by decide

/-- Types $E_6$ and $E_7$ witnesses showing sharp node and degree bounds. -/
theorem inPopovMaximalParabolicTable_E6_E7_witnesses :
    E6.InPopovMaximalParabolicTable 4 1 ∧ E6.InPopovMaximalParabolicTable 4 6 ∧
      ¬ E6.InPopovMaximalParabolicTable 5 1 ∧ ¬ E6.InPopovMaximalParabolicTable 3 2 ∧
      E7.InPopovMaximalParabolicTable 3 7 ∧ ¬ E7.InPopovMaximalParabolicTable 4 7 ∧
      ¬ E7.InPopovMaximalParabolicTable 3 1 := by decide

/-- Types $E_8$, $F_4$, and $G_2$ have no entries in Popov's table or the spherical maximal list. -/
theorem not_inPopovMaximalParabolicTable_E8_F4_G2_witness :
    ¬ E8.InPopovMaximalParabolicTable 3 1 ∧ ¬ F4.InPopovMaximalParabolicTable 3 1 ∧
      ¬ G2.InPopovMaximalParabolicTable 3 1 ∧ ¬ E8.InSphericalMaximalList 1 ∧
      ¬ F4.InSphericalMaximalList 1 ∧ ¬ G2.InSphericalMaximalList 1 := by decide

/-- Concrete positive and negative witnesses for `InSphericalMaximalList` across classical,
exceptional, and degenerate low-rank Dynkin types. -/
theorem inSphericalMaximalList_witnesses :
    (A 1).InSphericalMaximalList 1 ∧ (A 2).InSphericalMaximalList 2 ∧
      ¬ (A 0).InSphericalMaximalList 1 ∧ ¬ (A 2).InSphericalMaximalList 0 ∧
      (B 2).InSphericalMaximalList 1 ∧ (B 2).InSphericalMaximalList 2 ∧
      ¬ (B 1).InSphericalMaximalList 1 ∧ (C 3).InSphericalMaximalList 3 ∧
      ¬ (C 3).InSphericalMaximalList 2 ∧ (D 5).InSphericalMaximalList 1 ∧
      (D 5).InSphericalMaximalList 4 ∧ (D 5).InSphericalMaximalList 5 ∧
      ¬ (D 5).InSphericalMaximalList 2 ∧ ¬ (D 3).InSphericalMaximalList 1 ∧
      E6.InSphericalMaximalList 1 ∧ E6.InSphericalMaximalList 6 ∧
      ¬ E6.InSphericalMaximalList 2 ∧ E7.InSphericalMaximalList 7 ∧
      ¬ E7.InSphericalMaximalList 1 := by decide

/-- Concrete witnesses for `IsMaximalParabolicSubset` on type $A_2$: singleton complements are
maximal parabolic, whereas neither `Set.univ` nor the proper subset `∅` is maximal parabolic. -/
theorem isMaximalParabolicSubset_witnesses :
    IsMaximalParabolicSubset ({(0 : Fin 2)}ᶜ : Set (Fin (A 2).rank)) ∧
      IsMaximalParabolicSubset ({(1 : Fin 2)}ᶜ : Set (Fin (A 2).rank)) ∧
      ¬ IsMaximalParabolicSubset (Set.univ : Set (Fin (A 2).rank)) ∧
      ¬ IsMaximalParabolicSubset (∅ : Set (Fin (A 2).rank)) := by
  refine ⟨isMaximalParabolicSubset_compl_singleton (t := A 2) (0 : Fin 2),
    isMaximalParabolicSubset_compl_singleton (t := A 2) (1 : Fin 2),
    fun h ↦ ne_univ_of_isMaximalParabolicSubset h rfl, ?_⟩
  rintro ⟨i, hi⟩
  have hmem : (i.rev : Fin 2) ∈ ({i}ᶜ : Set (Fin (A 2).rank)) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    change Fin 2 at i
    fin_cases i <;> simp
  exact Set.notMem_empty _ (hi ▸ hmem)

/-- Concrete point-evaluation witnesses for `diagramOpposition` across all Dynkin families,
exhibiting both moved and fixed nodes. -/
theorem diagramOpposition_witnesses :
    (A 1).diagramOpposition (0 : Fin 1) = (0 : Fin 1) ∧
      (A 2).diagramOpposition (0 : Fin 2) = (1 : Fin 2) ∧
      (A 2).diagramOpposition (0 : Fin 2) ≠ (0 : Fin 2) ∧
      (B 2).diagramOpposition (0 : Fin 2) = (0 : Fin 2) ∧
      (C 3).diagramOpposition (2 : Fin 3) = (2 : Fin 3) ∧
      (D 4).diagramOpposition (3 : Fin 4) = (3 : Fin 4) ∧
      (D 5).diagramOpposition (0 : Fin 5) = (0 : Fin 5) ∧
      (D 5).diagramOpposition (3 : Fin 5) = (4 : Fin 5) ∧
      (D 5).diagramOpposition (4 : Fin 5) = (3 : Fin 5) ∧
      E6.diagramOpposition (0 : Fin 6) = (5 : Fin 6) ∧
      E6.diagramOpposition (2 : Fin 6) = (4 : Fin 6) ∧
      E6.diagramOpposition (1 : Fin 6) = (1 : Fin 6) ∧
      E6.diagramOpposition (3 : Fin 6) = (3 : Fin 6) ∧
      E7.diagramOpposition (6 : Fin 7) = (6 : Fin 7) ∧
      E8.diagramOpposition (0 : Fin 8) = (0 : Fin 8) ∧
      F4.diagramOpposition (0 : Fin 4) = (0 : Fin 4) ∧
      G2.diagramOpposition (0 : Fin 2) = (0 : Fin 2) := by
  have hD5odd : Odd 5 := by decide
  have hD5ge : 4 ≤ 5 := by decide
  refine ⟨rfl, rfl, ?_, rfl, rfl,
    diagramOpposition_D_of_even (l := 4) (by decide) (3 : Fin 4), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro h
    have hv := congrArg Fin.val h
    simp [diagramOpposition_A] at hv
  · rw [diagramOpposition_D_of_odd hD5odd hD5ge, Equiv.swap_apply_of_ne_of_ne] <;>
      exact fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  · rw [diagramOpposition_D_of_odd hD5odd hD5ge]
    exact Equiv.swap_apply_left (⟨3, by decide⟩ : Fin 5) ⟨4, by decide⟩
  · rw [diagramOpposition_D_of_odd hD5odd hD5ge]
    exact Equiv.swap_apply_right (⟨3, by decide⟩ : Fin 5) ⟨4, by decide⟩
  · simp [Equiv.swap_apply_def]
  · simp [Equiv.swap_apply_def]
  · simp [Equiv.swap_apply_def]
  · simp [Equiv.swap_apply_def]

/-- Positive non-vacuity witness for `InPopovMaximalParabolicTable`. -/
theorem exists_inPopovMaximalParabolicTable :
    ∃ (t : DynkinType) (n i : ℕ), t.InPopovMaximalParabolicTable n i :=
  ⟨A 1, 3, 1, by decide⟩

/-- Negative non-vacuity witness for `InPopovMaximalParabolicTable`. -/
theorem exists_not_inPopovMaximalParabolicTable :
    ∃ (t : DynkinType) (n i : ℕ), ¬ t.InPopovMaximalParabolicTable n i :=
  ⟨E8, 3, 1, by decide⟩

/-- Positive non-vacuity witness for `InSphericalMaximalList`. -/
theorem exists_inSphericalMaximalList :
    ∃ (t : DynkinType) (i : ℕ), t.InSphericalMaximalList i := ⟨A 1, 1, by decide⟩

/-- Negative non-vacuity witness for `InSphericalMaximalList`. -/
theorem exists_not_inSphericalMaximalList :
    ∃ (t : DynkinType) (i : ℕ), ¬ t.InSphericalMaximalList i := ⟨E8, 1, by decide⟩

/-- Positive non-vacuity witness for `IsMaximalParabolicSubset` on the rank-$2$ type $A_2$. -/
theorem exists_isMaximalParabolicSubset :
    ∃ J : Set (Fin (A 2).rank), IsMaximalParabolicSubset J :=
  ⟨{(0 : Fin 2)}ᶜ, isMaximalParabolicSubset_compl_singleton (t := A 2) (0 : Fin 2)⟩

/-- Negative non-vacuity witness for `IsMaximalParabolicSubset` on the rank-$2$ type $A_2$. -/
theorem exists_not_isMaximalParabolicSubset :
    ∃ J : Set (Fin (A 2).rank), ¬ IsMaximalParabolicSubset J :=
  ⟨Set.univ, fun h ↦ ne_univ_of_isMaximalParabolicSubset h rfl⟩

/-- Non-triviality witness for `diagramOpposition`: on $A_2$, node $0$ is not fixed. -/
theorem exists_diagramOpposition_ne :
    ∃ (t : DynkinType) (i : Fin t.rank), t.diagramOpposition i ≠ i :=
  ⟨A 2, (0 : Fin 2), diagramOpposition_witnesses.2.2.1⟩

/-- Fixed-point witness for `diagramOpposition`: on $B_2$, node $0$ is fixed. -/
theorem exists_diagramOpposition_eq :
    ∃ (t : DynkinType) (i : Fin t.rank), t.diagramOpposition i = i :=
  ⟨B 2, (0 : Fin 2), rfl⟩

end TauCeti.DynkinType
