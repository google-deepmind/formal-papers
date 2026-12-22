/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Complement Bijections in Finite Grassmannians

This module proves the Frankl–Tokushige complement-bijection theorem in the subspace lattice of a
finite-dimensional left vector space $V$ over a finite division ring $F$:

1. **Dimension-sum characterizations of complements**: over any division ring $F$ and
   finite-dimensional left vector space $V$, subspaces $A, B \le V$ with
   $\dim_F A + \dim_F B = \dim_F V$ satisfy `IsCompl A B` if and only if $A \sqcap B = \bot$,
   and equivalently if and only if $A \sqcup B = \top$.
2. **Frankl–Tokushige complement bijection**: over any finite division ring $F$ and for every
   $a \le \dim_F V$, the bipartite complement incidence graph between the $a$-dimensional and
   $(\dim_F V - a)$-dimensional Grassmannians of $V$ is regular of positive degree
   $|F|^{a(\dim_F V - a)}$, so Hall's marriage theorem yields a bijection $\psi$ pairing every
   $a$-dimensional subspace $A \le V$ with a complementary $(\dim_F V - a)$-dimensional subspace
   $\psi(A) \le V$ (`Submodule.exists_equiv_finrank_compl`), and transporting along
   `Submodule.MapSubtype.orderIso U` yields the relative bijection inside any $U \le V$
   (`Submodule.exists_equiv_le_finrank_compl`).

## Main results

- `Submodule.isCompl_iff_inf_eq_bot_of_add_finrank_eq`,
  `Submodule.isCompl_iff_sup_eq_top_of_add_finrank_eq`: dimension-sum criteria reducing
  `IsCompl A B` to $A \sqcap B = \bot$ or $A \sqcup B = \top$.
- `Submodule.exists_equiv_finrank_compl`: Frankl–Tokushige complement-preserving bijection between
  $a$-dimensional and $(\dim_F V - a)$-dimensional subspaces of $V$.
- `Submodule.exists_equiv_le_finrank_compl`: relative complement-preserving bijection inside the
  subspace interval $[\bot, U]$ for any $U \le V$ and $a \le \dim_F U$.

## References

- [P. Frankl and N. Tokushige, *The Katona theorem for vector spaces*][frankl_tokushige_2013],
  J. Combin. Theory Ser. A **120** (2013), 1578–1589, Lemma 4.
- [P. Hall, *On representatives of subsets*][Hall1935], J. London Math. Soc. **s1-10** (1935),
  no. 1, 26–30, doi:10.1112/jlms/s1-10.37.26.
- [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  Chapter II, §§1, 7, ISBN 3-540-64243-9, Zbl 0904.00001.
* Yunjing Shan, Junling Zhou, *On cover-free families of finite vector spaces*, arXiv:2407.20614
  (2024) (source licensed under CC BY 4.0).

## Tags

Grassmannian, subspace lattice, complement bijection, Hall marriage theorem, finite vector space
-/

public section

namespace Submodule

section IsComplFinrank

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- In a finite-dimensional left vector space $V$ over a division ring $F$, two subspaces
$A, B \le V$ satisfying $\dim_F A + \dim_F B = \dim_F V$ are lattice complements if and only if
$A \sqcap B = \bot$. -/
theorem isCompl_iff_inf_eq_bot_of_add_finrank_eq {A B : Submodule F V}
    (h : Module.finrank F A + Module.finrank F B = Module.finrank F V) :
    IsCompl A B ↔ A ⊓ B = ⊥ :=
  (isCompl_iff_disjoint A B h.symm.le).trans disjoint_iff

/-- In a finite-dimensional left vector space $V$ over a division ring $F$, two subspaces
$A, B \le V$ satisfying $\dim_F A + \dim_F B = \dim_F V$ are lattice complements if and only if
$A \sqcup B = \top$. -/
theorem isCompl_iff_sup_eq_top_of_add_finrank_eq {A B : Submodule F V}
    (h : Module.finrank F A + Module.finrank F B = Module.finrank F V) :
    IsCompl A B ↔ A ⊔ B = ⊤ := by
  refine ⟨IsCompl.sup_eq_top, fun hsup ↦ ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr hsup⟩⟩
  have hdim := finrank_sup_add_finrank_inf_eq A B
  rw [hsup, finrank_top, h] at hdim
  exact finrank_eq_zero.mp (by omega)

end IsComplFinrank

section ComplementBijectionHelpers

private lemma card_filter_finrank_eq_and_inf_bot {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] (W : Submodule F V) {d : ℕ}
    (hd : Module.finrank F V - Module.finrank F W = d)
    [DecidablePred fun b : Submodule F V ↦ Module.finrank F b = d ∧ b ⊓ W = ⊥] :
    (Finset.univ.filter (fun b : Submodule F V ↦ Module.finrank F b = d ∧ b ⊓ W = ⊥)).card =
      Fintype.card F ^ (Module.finrank F W * d) := by
  classical
  rw [Finset.filter_congr_decidable]
  have hcard := card_finrank_eq_add_and_inf_eq W (⊥ : Submodule F V) bot_le d
  simp only [finrank_bot, zero_add, Nat.sub_zero] at hcard
  rw [hcard, hd, qBinom_self, one_mul]

private lemma exists_equiv_mem_of_regular {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (t : α → Finset β) {d : ℕ} (hd : 0 < d) (hleft : ∀ a, (t a).card = d)
    (hright : ∀ b, (Finset.univ.filter (fun a ↦ b ∈ t a)).card = d)
    (hcard : Fintype.card α = Fintype.card β) :
    ∃ ψ : α ≃ β, ∀ a, ψ a ∈ t a := by
  classical
  -- Step 1: Verify Hall's condition by double counting in the regular bipartite graph.
  have hhall : ∀ s : Finset α, s.card ≤ (s.biUnion t).card := fun s ↦ by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc s.card * d
        = ∑ a ∈ s, (t a).card := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun a _ ↦ (hleft a).symm
      _ = ∑ a ∈ s, ∑ b ∈ s.biUnion t, if b ∈ t a then 1 else 0 := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1
          ext b
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun hb ↦ ⟨⟨a, ha, hb⟩, hb⟩, And.right⟩
      _ = ∑ b ∈ s.biUnion t, (s.filter (fun a ↦ b ∈ t a)).card := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ b ∈ s.biUnion t, (Finset.univ.filter (fun a : α ↦ b ∈ t a)).card :=
          Finset.sum_le_sum fun b _ ↦
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
      _ = (s.biUnion t).card * d := by
          rw [← smul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun b _ ↦ hright b
  -- Step 2: Convert the Hall injection into a bijection using equal finite cardinalities.
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun a ↦ by simpa using hf_mem a⟩

end ComplementBijectionHelpers

section ComplementBijection

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- **Frankl–Tokushige Complement-Bijection Theorem**: in a finite-dimensional left vector space $V$
over a finite division ring $F$, for every $a \le \dim_F V$, there exists a bijection $\psi$ from
the $a$-dimensional subspaces of $V$ onto the $(\dim_F V - a)$-dimensional subspaces of $V$ such
that every $a$-dimensional subspace $A$ is complementary to $\psi(A)$ (`IsCompl A (ψ A)`). -/
theorem exists_equiv_finrank_compl {a : ℕ} (ha : a ≤ Module.finrank F V) :
    ∃ ψ : {A : Submodule F V // Module.finrank F A = a} ≃
        {B : Submodule F V // Module.finrank F B = Module.finrank F V - a},
      ∀ A, IsCompl A.val (ψ A).val := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  classical
  let n := Module.finrank F V
  let q := Fintype.card F
  let X := {A : Submodule F V // Module.finrank F A = a}
  let Y := {B : Submodule F V // Module.finrank F B = n - a}
  let t : X → Finset Y := fun A ↦ Finset.univ.filter (fun B : Y ↦ IsCompl A.val B.val)
  have ht_iff (A : X) (B : Y) : B ∈ t A ↔ B.val ⊓ A.val = ⊥ := by
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isCompl_iff_inf_eq_bot_of_add_finrank_eq (by rw [A.property, B.property]; omega), inf_comm]
  -- Step 1: Show both Grassmannian sides have regular complement degree `q ^ (a * (n - a))`.
  have hdeg_left (A : X) : (t A).card = q ^ (a * (n - a)) := by
    rw [← Finset.card_image_of_injective (t A) Subtype.val_injective]
    have himg : (t A).image Subtype.val =
        Finset.univ.filter (fun b : Submodule F V ↦ Module.finrank F b = n - a ∧
            b ⊓ A.val = ⊥) := by
      ext b
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨B, hB, hBb⟩ ↦ ⟨hBb ▸ B.property, hBb ▸ (ht_iff A B).mp hB⟩,
        fun ⟨hb1, hb2⟩ ↦ ⟨⟨b, hb1⟩, (ht_iff A ⟨b, hb1⟩).mpr hb2, rfl⟩⟩
    rw [himg, card_filter_finrank_eq_and_inf_bot A.val (by rw [A.property]), A.property]
  have hdeg_right (B : Y) :
      (Finset.univ.filter (fun A : X ↦ B ∈ t A)).card = q ^ (a * (n - a)) := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    have himg : (Finset.univ.filter (fun A : X ↦ B ∈ t A)).image Subtype.val =
        Finset.univ.filter (fun c : Submodule F V ↦ Module.finrank F c = a ∧ c ⊓ B.val = ⊥) := by
      ext c
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨A, hA, hAc⟩ ↦ ⟨hAc ▸ A.property, ?_⟩, fun ⟨hc1, hc2⟩ ↦ ⟨⟨c, hc1⟩, ?_, rfl⟩⟩
      · rw [← hAc, inf_comm]
        exact (ht_iff A B).mp hA
      · rw [ht_iff, inf_comm]
        exact hc2
    rw [himg, card_filter_finrank_eq_and_inf_bot B.val
        (by rw [B.property]; omega), B.property, mul_comm]
  -- Step 2: Apply regular Hall matching using `qBinom` symmetry for equal cardinalities.
  have hcard_XY : Fintype.card X = Fintype.card Y := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_finrank_eq a, card_finrank_eq (n - a),
      qBinom_symm q ha]
  obtain ⟨ψ, hψ⟩ := exists_equiv_mem_of_regular t (Nat.pow_pos Fintype.card_pos)
    hdeg_left hdeg_right hcard_XY
  exact ⟨ψ, fun A ↦ by simpa [t] using hψ A⟩

private def subspaceLeFinrankEquiv (U : Submodule F V) (k : ℕ) :
    {P : Submodule F U // Module.finrank F P = k} ≃
      {A : Submodule F V // A ≤ U ∧ Module.finrank F A = k} where
  toFun P :=
    ⟨(MapSubtype.orderIso U P.val).val, (MapSubtype.orderIso U P.val).property,
      ((equivMapOfInjective U.subtype U.injective_subtype P.val).symm.finrank_eq).trans P.property⟩
  invFun A :=
    ⟨(MapSubtype.orderIso U).symm ⟨A.val, A.property.1⟩,
      ((comapSubtypeEquivOfLe A.property.1).finrank_eq).trans A.property.2⟩
  left_inv P := Subtype.ext ((MapSubtype.orderIso U).symm_apply_apply P.val)
  right_inv A := by
    apply Subtype.ext
    dsimp only
    exact congrArg (Subtype.val : {W : Submodule F V // W ≤ U} → Submodule F V)
      ((MapSubtype.orderIso U).apply_symm_apply ⟨A.val, A.property.1⟩)

/-- **Relative Complement-Bijection Theorem**: in a finite-dimensional left vector space $V$ over a
finite division ring $F$, for any subspace $U \le V$ and any $a \le \dim_F U$, there exists a
bijection $\psi$ from the $a$-dimensional subspaces $A \le U$ onto the
$(\dim_F U - a)$-dimensional subspaces $B \le U$ such that $A \sqcap \psi(A) = \bot$ and
$A \sqcup \psi(A) = U$ for every $A$. -/
theorem exists_equiv_le_finrank_compl (U : Submodule F V) {a : ℕ}
    (ha : a ≤ Module.finrank F U) :
    ∃ ψ : {A : Submodule F V // A ≤ U ∧ Module.finrank F A = a} ≃
        {B : Submodule F V // B ≤ U ∧ Module.finrank F B = Module.finrank F U - a},
      ∀ A, A.val ⊓ (ψ A).val = ⊥ ∧ A.val ⊔ (ψ A).val = U := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_equiv_finrank_compl (F := F) (V := U) ha
  let eL := subspaceLeFinrankEquiv U a
  let eR := subspaceLeFinrankEquiv U (Module.finrank F U - a)
  refine ⟨eL.symm.trans (ψ₀.trans eR), fun A ↦ ?_⟩
  let P := eL.symm A
  have hA_eq : A.val = P.val.map U.subtype :=
    (congrArg Subtype.val (eL.apply_symm_apply A)).symm
  have hψ_eq : (eR (ψ₀ P)).val = (ψ₀ P).val.map U.subtype := rfl
  have hcompl : IsCompl P.val (ψ₀ P).val := hψ₀ P
  refine ⟨?_, ?_⟩
  · change A.val ⊓ (eR (ψ₀ P)).val = ⊥
    rw [hA_eq, hψ_eq, ← map_inf U.subtype U.injective_subtype, hcompl.inf_eq_bot, map_bot]
  · change A.val ⊔ (eR (ψ₀ P)).val = U
    rw [hA_eq, hψ_eq, ← map_sup, hcompl.sup_eq_top, map_subtype_top]

end ComplementBijection

end Submodule
