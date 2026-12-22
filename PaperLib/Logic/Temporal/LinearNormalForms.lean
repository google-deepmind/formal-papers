module

public import PaperLib.Logic.Temporal.NormalForms
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear Normal Forms (`mx`, `ll`) and Polymorphism Profile of `J`

This module completes the syntactic normal form (`SNF`) theory for temporal relations preserved by
`opMx` and `opLl`, and proves the polymorphism preservation and non-preservation properties of the
benchmark ternary relation $J$:

1. **Minimum-indicator $\mathbb{F}_2$-linear algebra for `opMx`**: `minVal`, `minIndicator`
   ($\chi$), and `chiZero` ($\chi_0$), proving that $\chi_0(\pi_I(R))$ is a `ZMod 2`-submodule for
   every nonempty coordinate subset $I$ and that $R$ is temporal and preserved by `opMx` if and
   only if it is cut out by homogeneous `ZMod 2`-linear subspaces on nonempty coordinate subsets.
2. **Syntactic normal form for `opLl`**: `LlClause.isPolymorphism_opLl` and
   `isPolymorphism_opLl_iff_llClauses`.
3. **Polymorphism profile of `relJ`**: `relJ` is preserved by `opMin`, `opMi`, `opMx`, and `opPp`,
   and is not preserved by `opLex`, `opLl`, or `dualOp opLl`.

## Main definitions

* `PaperLib.Temporal.minVal`, `PaperLib.Temporal.minIndicator`, `PaperLib.Temporal.chiZero`,
  `PaperLib.Temporal.coordProj`: minimum value, $\mathbb{F}_2$-valued minimum-coordinate indicator
  $\chi(t)$, $\chi_0(R) = \{0\} \cup \chi(R)$, and coordinate projection $\pi_I(R)$.

## Main results

* `PaperLib.Temporal.isPolymorphism_opMx_iff_chiZero_subspace`: `SNF` characterization for `opMx`.
* `PaperLib.Temporal.isPolymorphism_opLl_iff_llClauses`: `SNF` characterization for `opLl`.
* `PaperLib.Temporal.isPolymorphism_opMin_relJ`, `PaperLib.Temporal.isPolymorphism_opMi_relJ`,
  `PaperLib.Temporal.isPolymorphism_opMx_relJ`, `PaperLib.Temporal.isPolymorphism_opPp_relJ`,
  `PaperLib.Temporal.not_isPolymorphism_opLex_relJ`,
  `PaperLib.Temporal.not_isPolymorphism_opLl_relJ`: polymorphism profile of `relJ`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2):1–41, 2009.
* J. Rydval, "Using model theory to find decidable and tractable description logics with concrete
  domains", *International Journal of Algebra and Computation* 31(3):475–520, 2021.
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021, Theorem 12.7.4.
-/

public section

namespace PaperLib.Temporal

open FirstOrder FirstOrder.Language PaperLib.ModelTheory PaperLib.UniversalAlgebra

section Helpers

private theorem strictMono_sort_get (s : Finset ℚ) : StrictMono (s.sort (· ≤ ·)).get :=
  fun _ _ hij => lt_of_le_of_ne
    (List.Pairwise.rel_get_of_lt (s.pairwise_sort (· ≤ ·)) hij)
    ((List.nodup_iff_injective_get.mp (s.sort_nodup (· ≤ ·))).ne hij.ne)

private theorem exists_of_not_forall_mem {α : Type*} {s : Set α} {P : α → Prop}
    (h : ¬∀ x ∈ s, P x) : ∃ x ∈ s, ¬P x := by
  obtain ⟨x, hx⟩ := not_forall.mp h
  obtain ⟨hxs, hnp⟩ := Classical.not_imp.mp hx
  exact ⟨x, hxs, hnp⟩

private theorem fin2_fun_eq_vec {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  ext j; fin_cases j <;> rfl

end Helpers

section SNFMx

/-- Coordinate minimum $\min_{i \in I} t_i$ of a tuple on a finite nonempty index type `I`. -/
@[expose] def minVal {I : Type*} [Fintype I] [Nonempty I] (t : I → ℚ) : ℚ :=
  Finset.univ.inf' Finset.univ_nonempty t

theorem minVal_le {I : Type*} [Fintype I] [Nonempty I] (t : I → ℚ) (i : I) :
    minVal t ≤ t i :=
  Finset.inf'_le t (Finset.mem_univ i)

theorem exists_eq_minVal {I : Type*} [Fintype I] [Nonempty I] (t : I → ℚ) :
    ∃ i : I, t i = minVal t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty t
  exact ⟨i, hi.symm⟩

/-- The $\mathbb{F}_2$-valued minimum-coordinate indicator $\chi(t) \in (I \to \mathrm{ZMod}\,2)$,
mapping $i \mapsto 1$ if $t_i = \min_I t$ and $0$ otherwise. -/
@[expose] def minIndicator {I : Type*} [Fintype I] [Nonempty I] (t : I → ℚ) : I → ZMod 2 :=
  fun i => if t i = minVal t then 1 else 0

theorem minIndicator_eq_ite {I : Type*} [Fintype I] [Nonempty I] (t : I → ℚ) (i : I) :
    minIndicator t i = if t i = minVal t then 1 else 0 := rfl

@[simp] theorem minIndicator_const {I : Type*} [Fintype I] [Nonempty I] (c : ℚ) (i : I) :
    minIndicator (fun _ : I => c) i = 1 := by
  have hm : minVal (fun _ : I => c) = c := by
    apply le_antisymm (minVal_le _ i)
    exact (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun _ _ => le_rfl
  simp [minIndicator, hm]

theorem minIndicator_ne_zero {I : Type*} [Fintype I] [Nonempty I] (t : I → ℚ) :
    minIndicator t ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_eq_minVal t
  intro h0
  have hi0 : minIndicator t i = 0 := congrFun h0 i
  simp [minIndicator, hi] at hi0

theorem minIndicator_eq_one_iff {I : Type*} [Fintype I] [Nonempty I] (t : I → ℚ) (i : I) :
    minIndicator t i = 1 ↔ t i = minVal t := by
  dsimp [minIndicator]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

theorem minIndicator_eq_zero_iff {I : Type*} [Fintype I] [Nonempty I] (t : I → ℚ) (i : I) :
    minIndicator t i = 0 ↔ minVal t < t i := by
  dsimp [minIndicator]
  split_ifs with h
  · exact iff_of_false one_ne_zero (by linarith)
  · exact iff_of_true rfl (lt_of_le_of_ne (minVal_le t i) (Ne.symm h))

/-- The augmented minimum-indicator set $\chi_0(R) = \{0\} \cup \chi(R) \subseteq (I \to
\mathrm{ZMod}\,2)$. -/
@[expose] def chiZero {I : Type*} [Fintype I] [Nonempty I] (R : Set (I → ℚ)) :
    Set (I → ZMod 2) :=
  insert 0 (minIndicator '' R)

theorem mem_chiZero_iff {I : Type*} [Fintype I] [Nonempty I] {R : Set (I → ℚ)}
    {v : I → ZMod 2} : v ∈ chiZero R ↔ v = 0 ∨ v ∈ minIndicator '' R := Iff.rfl

/-- Key algebraic law of `opMx` on minimum indicators: for any two tuples `a, b : I → ℚ`, the
minimum indicator of `fun i => opMx ![a i, b i]` is `minIndicator a` when `minVal a < minVal b` or
`minIndicator a = minIndicator b`, `minIndicator b` when `minVal b < minVal a`, and
`minIndicator a + minIndicator b` when `minVal a = minVal b` and `minIndicator a ≠ minIndicator b`.
-/
theorem minIndicator_opMx {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℚ) :
    let c : I → ℚ := fun i => opMx ![a i, b i]
    (minVal a < minVal b → minIndicator c = minIndicator a) ∧
    (minVal b < minVal a → minIndicator c = minIndicator b) ∧
    (minVal a = minVal b → minIndicator a = minIndicator b → minIndicator c = minIndicator a) ∧
    (minVal a = minVal b → minIndicator a ≠ minIndicator b →
      minIndicator c = minIndicator a + minIndicator b) := by
  intro c
  have hchar : ∀ (S : Set I), S.Nonempty →
      (∀ i ∈ S, ∀ j ∉ S, c i < c j) → (∀ i ∈ S, ∀ j ∈ S, c i = c j) →
      ∀ k : I, (c k = minVal c ↔ k ∈ S) := by
    intro S ⟨i₀, hi₀⟩ hlt heq k
    have hc_min : minVal c = c i₀ := by
      apply le_antisymm (minVal_le c i₀)
      refine (Finset.le_inf'_iff Finset.univ_nonempty c).mpr fun j _ => ?_
      by_cases hj : j ∈ S
      · exact (heq i₀ hi₀ j hj).le
      · exact (hlt i₀ hi₀ j hj).le
    rw [hc_min]
    constructor
    · intro hck
      by_contra hkS
      exact (hlt i₀ hi₀ k hkS).ne' hck
    · intro hkS
      exact heq k hkS i₀ hi₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hlt_ab
    let S : Set I := {i | a i = minVal a}
    obtain ⟨i₀, hi₀⟩ := exists_eq_minVal a
    have hSne : S.Nonempty := ⟨i₀, hi₀⟩
    have hcS_lt : ∀ i ∈ S, ∀ j ∉ S, c i < c j := by
      intro i hi j hj
      dsimp [c]
      rw [opMx_lt_iff]
      have hai_lt_bi : a i < b i := by rw [hi]; exact hlt_ab.trans_le (minVal_le b i)
      have haj_gt : minVal a < a j := lt_of_le_of_ne (minVal_le a j) (Ne.symm hj)
      have hmin_lt : min (a i) (b i) < min (a j) (b j) := by
        rw [min_eq_left hai_lt_bi.le, hi]
        exact lt_min haj_gt (hlt_ab.trans_le (minVal_le b j))
      simp only [mxPreorder_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨Or.inl hmin_lt, fun h => by rcases h with hgt | ⟨heq, _⟩ <;> linarith⟩
    have hcS_eq : ∀ i ∈ S, ∀ j ∈ S, c i = c j := by
      intro i hi j hj
      have hai_eq : a i = minVal a := hi
      have haj_eq : a j = minVal a := hj
      have hai_lt : a i < b i := by rw [hai_eq]; exact hlt_ab.trans_le (minVal_le b i)
      have haj_lt : a j < b j := by rw [haj_eq]; exact hlt_ab.trans_le (minVal_le b j)
      apply le_antisymm <;> {
        dsimp [c]; rw [opMx_le_iff]; rw [mxPreorder_iff, mxRank_eq, mxRank_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [min_eq_left hai_lt.le, min_eq_left haj_lt.le]
        simp only [hai_lt.ne, haj_lt.ne, ↓reduceIte]
        simp [hai_eq, haj_eq] }
    ext k
    by_cases hk : k ∈ S
    · simp [minIndicator, (hchar S hSne hcS_lt hcS_eq k).mpr hk, show a k = minVal a from hk]
    · simp [minIndicator, mt (hchar S hSne hcS_lt hcS_eq k).mp hk, show a k ≠ minVal a from hk]
  · intro hlt_ba
    let S : Set I := {i | b i = minVal b}
    obtain ⟨i₀, hi₀⟩ := exists_eq_minVal b
    have hSne : S.Nonempty := ⟨i₀, hi₀⟩
    have hcS_lt : ∀ i ∈ S, ∀ j ∉ S, c i < c j := by
      intro i hi j hj
      dsimp [c]
      rw [opMx_lt_iff]
      have hbi_lt_ai : b i < a i := by rw [hi]; exact hlt_ba.trans_le (minVal_le a i)
      have hbj_gt : minVal b < b j := lt_of_le_of_ne (minVal_le b j) (Ne.symm hj)
      have hmin_lt : min (a i) (b i) < min (a j) (b j) := by
        rw [min_eq_right hbi_lt_ai.le, hi]
        exact lt_min (hlt_ba.trans_le (minVal_le a j)) hbj_gt
      simp only [mxPreorder_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨Or.inl hmin_lt, fun h => by rcases h with hgt | ⟨heq, _⟩ <;> linarith⟩
    have hcS_eq : ∀ i ∈ S, ∀ j ∈ S, c i = c j := by
      intro i hi j hj
      have hbi_eq : b i = minVal b := hi
      have hbj_eq : b j = minVal b := hj
      have hbi_lt : b i < a i := by rw [hbi_eq]; exact hlt_ba.trans_le (minVal_le a i)
      have hbj_lt : b j < a j := by rw [hbj_eq]; exact hlt_ba.trans_le (minVal_le a j)
      apply le_antisymm <;> {
        dsimp [c]; rw [opMx_le_iff]; rw [mxPreorder_iff, mxRank_eq, mxRank_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [min_eq_right hbi_lt.le, min_eq_right hbj_lt.le]
        simp only [hbi_lt.ne', hbj_lt.ne', ↓reduceIte]
        simp [hbi_eq, hbj_eq] }
    ext k
    by_cases hk : k ∈ S
    · simp [minIndicator, (hchar S hSne hcS_lt hcS_eq k).mpr hk, show b k = minVal b from hk]
    · simp [minIndicator, mt (hchar S hSne hcS_lt hcS_eq k).mp hk, show b k ≠ minVal b from hk]
  · intro hm_eq hchi_eq
    let S : Set I := {i | a i = minVal a}
    obtain ⟨i₀, hi₀⟩ := exists_eq_minVal a
    have hSne : S.Nonempty := ⟨i₀, hi₀⟩
    have hS_b : ∀ k : I, k ∈ S ↔ b k = minVal b := by
      intro k
      rw [← minIndicator_eq_one_iff b k, ← hchi_eq, minIndicator_eq_one_iff a k]
      rfl
    have hcS_lt : ∀ i ∈ S, ∀ j ∉ S, c i < c j := by
      intro i hi j hj
      dsimp [c]
      rw [opMx_lt_iff]
      have hbi : b i = minVal a := hm_eq ▸ (hS_b i).mp hi
      have hbj_ne : b j ≠ minVal b := mt (hS_b j).mpr hj
      have haj_gt : minVal a < a j := lt_of_le_of_ne (minVal_le a j) (Ne.symm hj)
      have hbj_gt : minVal a < b j := hm_eq ▸ lt_of_le_of_ne (minVal_le b j) (Ne.symm hbj_ne)
      have hmin_lt : min (a i) (b i) < min (a j) (b j) := by
        rw [show a i = minVal a from hi, hbi, min_self]
        exact lt_min haj_gt hbj_gt
      simp only [mxPreorder_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨Or.inl hmin_lt, fun h => by rcases h with hgt | ⟨heq, _⟩ <;> linarith⟩
    have hcS_eq : ∀ i ∈ S, ∀ j ∈ S, c i = c j := by
      intro i hi j hj
      have hbi : b i = minVal a := hm_eq ▸ (hS_b i).mp hi
      have hbj : b j = minVal a := hm_eq ▸ (hS_b j).mp hj
      apply le_antisymm <;> {
        dsimp [c]; rw [opMx_le_iff]; rw [mxPreorder_iff, mxRank_eq, mxRank_eq]
        simp [show a i = minVal a from hi, show a j = minVal a from hj, hbi, hbj] }
    ext k
    by_cases hk : k ∈ S
    · simp [minIndicator, (hchar S hSne hcS_lt hcS_eq k).mpr hk, show a k = minVal a from hk]
    · simp [minIndicator, mt (hchar S hSne hcS_lt hcS_eq k).mp hk, show a k ≠ minVal a from hk]
  · intro hm_eq hchi_ne
    let S : Set I := {i | (minIndicator a + minIndicator b) i = 1}
    have hSne : S.Nonempty := by
      by_contra! hemp
      apply hchi_ne
      ext k
      have hk0 : minIndicator a k + minIndicator b k ≠ 1 := fun h1 =>
        Set.notMem_empty k (hemp ▸ h1)
      by_cases ha1 : a k = minVal a <;> by_cases hb1 : b k = minVal b
      · simp [minIndicator, ha1, hb1]
      · exfalso; apply hk0; simp [minIndicator, ha1, hb1]
      · exfalso; apply hk0; simp [minIndicator, ha1, hb1]
      · simp [minIndicator, ha1, hb1]
    have hS_iff : ∀ k : I, k ∈ S ↔
        min (a k) (b k) = minVal a ∧ a k ≠ b k := by
      intro k
      change minIndicator a k + minIndicator b k = 1 ↔ _
      by_cases ha1 : a k = minVal a <;> by_cases hb1 : b k = minVal b
      · have hsum : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [minIndicator, ha1, hb1, ↓reduceIte, hsum, zero_ne_one, false_iff, not_and]
        intro _
        exact not_not.mpr hm_eq
      · have hlt_b : minVal a < b k := hm_eq ▸ lt_of_le_of_ne (minVal_le b k) (Ne.symm hb1)
        simp only [minIndicator, ha1, hb1, ↓reduceIte, add_zero, true_iff]
        exact ⟨min_eq_left hlt_b.le, hlt_b.ne⟩
      · have hlt_a : minVal a < a k := lt_of_le_of_ne (minVal_le a k) (Ne.symm ha1)
        simp only [minIndicator, ha1, hb1, ↓reduceIte, zero_add, true_iff]
        rw [← hm_eq]
        exact ⟨min_eq_right hlt_a.le, hlt_a.ne'⟩
      · have hlt_a : minVal a < a k := lt_of_le_of_ne (minVal_le a k) (Ne.symm ha1)
        have hlt_b : minVal a < b k := hm_eq ▸ lt_of_le_of_ne (minVal_le b k) (Ne.symm hb1)
        simp only [minIndicator, ha1, hb1, ↓reduceIte, add_zero, zero_ne_one, false_iff, not_and]
        intro hmin_eq
        linarith [lt_min hlt_a hlt_b]
    have hcS_lt : ∀ i ∈ S, ∀ j ∉ S, c i < c j := by
      intro i hi j hj
      obtain ⟨hmini, hnei⟩ := (hS_iff i).mp hi
      dsimp [c]
      rw [opMx_lt_iff]
      simp only [mxPreorder_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hminj_ge : minVal a ≤ min (a j) (b j) :=
        le_min (minVal_le a j) (hm_eq ▸ minVal_le b j)
      rcases eq_or_lt_of_le hminj_ge with hminj_eq | hminj_gt
      · have hnej : a j = b j :=
          not_ne_iff.mp fun hne => hj ((hS_iff j).mpr ⟨hminj_eq.symm, hne⟩)
        refine ⟨Or.inr ⟨hmini.trans hminj_eq, by simp [mxRank_eq, hnei, hnej]⟩, ?_⟩
        rintro (hgt | ⟨_, hr_le⟩)
        · linarith
        · simp [mxRank_eq, hnei, hnej] at hr_le
      · refine ⟨Or.inl (hmini.trans_lt hminj_gt), ?_⟩
        rintro (hgt | ⟨heq, _⟩) <;> linarith
    have hcS_eq : ∀ i ∈ S, ∀ j ∈ S, c i = c j := by
      intro i hi j hj
      obtain ⟨hmini, hnei⟩ := (hS_iff i).mp hi
      obtain ⟨hminj, hnej⟩ := (hS_iff j).mp hj
      apply le_antisymm <;> {
        dsimp [c]; rw [opMx_le_iff]; rw [mxPreorder_iff, mxRank_eq, mxRank_eq]
        simp [hmini, hminj, hnei, hnej] }
    ext k
    by_cases hk : k ∈ S
    · have hk1 : (minIndicator a + minIndicator b) k = 1 := hk
      have hck : c k = minVal c := (hchar S hSne hcS_lt hcS_eq k).mpr hk
      simp [hk1, minIndicator, hck]
    · have hk_ne1 : (minIndicator a + minIndicator b) k ≠ 1 := hk
      have hk0 : (minIndicator a + minIndicator b) k = 0 := by
        generalize hv : (minIndicator a + minIndicator b) k = v at hk_ne1 ⊢
        fin_cases v
        · rfl
        · exact absurd rfl hk_ne1
      have hnck : c k ≠ minVal c := mt (hchar S hSne hcS_lt hcS_eq k).mp hk
      simp [hk0, minIndicator, hnck]

/-- Coordinate projection $\pi_I(R) = \{t \circ ((\uparrow) : I \to \mathrm{Fin}\,n) \mid t \in R\}$
for a subset `I : Finset (Fin n)`. -/
@[expose] def coordProj {n : ℕ} (I : Finset (Fin n)) (R : Set (Fin n → ℚ)) : Set (I → ℚ) :=
  (fun (t : Fin n → ℚ) (i : I) => t i.val) '' R

theorem mem_coordProj_iff {n : ℕ} {I : Finset (Fin n)} {R : Set (Fin n → ℚ)} {s : I → ℚ} :
    s ∈ coordProj I R ↔ ∃ t ∈ R, (fun i : I => t i.val) = s := Iff.rfl

/-- If `R` is temporal and preserved by `opMx`, then for every nonempty `I : Finset (Fin n)`,
`chiZero (coordProj I R)` is a `ZMod 2`-linear subspace (`Submodule (ZMod 2) (I → ZMod 2)`). -/
theorem exists_submodule_chiZero_of_opMx {n : ℕ} {R : Set (Fin n → ℚ)}
    (hR_temp : IsTemporalRelation R) (hR_mx : IsPolymorphism opMx R)
    (I : Finset (Fin n)) (hI : I.Nonempty) :
    ∃ W : Submodule (ZMod 2) (I → ZMod 2),
      (W : Set (I → ZMod 2)) = @chiZero I _ hI.to_subtype (coordProj I R) := by
  let _ : Nonempty I := hI.to_subtype
  refine ⟨{
    carrier := chiZero (coordProj I R)
    zero_mem' := Set.mem_insert 0 _
    add_mem' := ?_
    smul_mem' := ?_
  }, rfl⟩
  · intro u v hu hv
    by_cases hu0 : u = 0
    · subst hu0; rwa [zero_add]
    · by_cases hv0 : v = 0
      · subst hv0; rwa [add_zero]
      · by_cases huv : u = v
        · subst huv
          have h2 : u + u = 0 := by
            ext i; change u i + u i = 0; generalize hv : u i = v; fin_cases v <;> decide
          rw [h2]
          exact Set.mem_insert 0 _
        · rcases Set.mem_insert_iff.mp hu with rfl | ⟨_, ⟨a, haR, rfl⟩, rfl⟩
          · exact absurd rfl hu0
          · rcases Set.mem_insert_iff.mp hv with rfl | ⟨_, ⟨b, hbR, rfl⟩, rfl⟩
            · exact absurd rfl hv0
            · let aI : I → ℚ := fun i => a i.val
              let bI : I → ℚ := fun i => b i.val
              let αa : ℚ ≃o ℚ := OrderIso.addRight (-minVal aI)
              let αb : ℚ ≃o ℚ := OrderIso.addRight (-minVal bI)
              have ha'R : αa ∘ a ∈ R := hR_temp.map_orderIso αa haR
              have hb'R : αb ∘ b ∈ R := hR_temp.map_orderIso αb hbR
              let c : Fin n → ℚ := fun j => opMx ![(αa ∘ a) j, (αb ∘ b) j]
              have hcR : c ∈ R := by
                convert hR_mx ![αa ∘ a, αb ∘ b] (fun j => by fin_cases j <;> assumption) using 1
                ext j; exact congrArg opMx (fin2_fun_eq_vec (fun k => ![αa ∘ a, αb ∘ b] k j)).symm
              have hmin_a' : minVal (fun i : I => (αa ∘ a) i.val) = 0 := by
                apply le_antisymm
                · obtain ⟨i₀, hi₀⟩ := exists_eq_minVal aI
                  have hle := minVal_le (fun i : I => (αa ∘ a) i.val) i₀
                  have hval : (αa ∘ a) i₀.val = 0 := by
                    change aI i₀ + (-minVal aI) = 0; linarith
                  linarith
                · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ => ?_
                  change 0 ≤ aI i + (-minVal aI)
                  linarith [minVal_le aI i]
              have hmin_b' : minVal (fun i : I => (αb ∘ b) i.val) = 0 := by
                apply le_antisymm
                · obtain ⟨i₀, hi₀⟩ := exists_eq_minVal bI
                  have hle := minVal_le (fun i : I => (αb ∘ b) i.val) i₀
                  have hval : (αb ∘ b) i₀.val = 0 := by
                    change bI i₀ + (-minVal bI) = 0; linarith
                  linarith
                · refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ => ?_
                  change 0 ≤ bI i + (-minVal bI)
                  linarith [minVal_le bI i]
              have hchi_a' : minIndicator (fun i : I => (αa ∘ a) i.val) = minIndicator aI := by
                ext i
                have heq_iff : (αa ∘ a) i.val = 0 ↔ aI i = minVal aI := by
                  change aI i + (-minVal aI) = 0 ↔ aI i = minVal aI
                  constructor <;> intro h <;> linarith
                change (if (αa ∘ a) i.val = minVal (fun j : I => (αa ∘ a) j.val)
                  then (1 : ZMod 2) else 0) = if aI i = minVal aI then 1 else 0
                rw [hmin_a']
                exact if_congr heq_iff rfl rfl
              have hchi_b' : minIndicator (fun i : I => (αb ∘ b) i.val) = minIndicator bI := by
                ext i
                have heq_iff : (αb ∘ b) i.val = 0 ↔ bI i = minVal bI := by
                  change bI i + (-minVal bI) = 0 ↔ bI i = minVal bI
                  constructor <;> intro h <;> linarith
                change (if (αb ∘ b) i.val = minVal (fun j : I => (αb ∘ b) j.val)
                  then (1 : ZMod 2) else 0) = if bI i = minVal bI then 1 else 0
                rw [hmin_b']
                exact if_congr heq_iff rfl rfl
              have hlaw := (minIndicator_opMx
                (fun i : I => (αa ∘ a) i.val) (fun i : I => (αb ∘ b) i.val)).2.2.2
                (hmin_a'.trans hmin_b'.symm)
                (by rw [hchi_a', hchi_b']; exact huv)
              rw [hchi_a', hchi_b'] at hlaw
              exact Set.mem_insert_of_mem 0 ⟨fun i : I => c i.val, ⟨c, hcR, rfl⟩, hlaw⟩
  · intro r u hu
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> [left; right] <;> rfl
    rcases hr with rfl | rfl
    · rw [zero_smul]; exact Set.mem_insert 0 _
    · rwa [one_smul]

/-- **Syntactic Normal Form for `opMx`.** A relation `R : Set (Fin n → ℚ)` ($n \ge 1$) is a temporal
relation preserved by `opMx` if and only if for every nonempty `I : Finset (Fin n)` there exists a
`ZMod 2`-submodule `W_I ≤ (I → ZMod 2)` such that
`R = {t | ∀ I (hI : I.Nonempty), minIndicator (fun i : I => t i.1) ∈ W_I}`
(and in this case `W_I` for `I = Finset.univ` can be chosen with carrier `chiZero R`). -/
theorem isPolymorphism_opMx_iff_chiZero_subspace {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opMx R) ↔
      ∃ W : ∀ (I : Finset (Fin n)), I.Nonempty → Submodule (ZMod 2) (I → ZMod 2),
        R = {t | ∀ (I : Finset (Fin n)) (hI : I.Nonempty),
          @minIndicator I _ hI.to_subtype (fun i => t i.val) ∈ W I hI} := by
  classical
  constructor
  · rintro ⟨hR_temp, hR_mx⟩
    choose W hW using fun (I : Finset (Fin n)) (hI : I.Nonempty) =>
      exists_submodule_chiZero_of_opMx hR_temp hR_mx I hI
    refine ⟨W, Set.Subset.antisymm ?_ ?_⟩
    · intro t ht I hI
      let _ : Nonempty I := hI.to_subtype
      change minIndicator (fun i : I => t i.val) ∈ (W I hI : Set (I → ZMod 2))
      rw [hW I hI]
      exact Set.mem_insert_of_mem 0 ⟨fun i : I => t i.val, ⟨t, ht, rfl⟩, rfl⟩
    · have hind : ∀ (k : ℕ) (I : Finset (Fin n)) (hI : I.Nonempty), I.card ≤ k →
          ∀ t : Fin n → ℚ,
            (∀ (J : Finset (Fin n)) (hJ : J.Nonempty), J ⊆ I →
              @minIndicator J _ hJ.to_subtype (fun i => t i.val) ∈
                @chiZero J _ hJ.to_subtype (coordProj J R)) →
            (fun i : I => t i.val) ∈ coordProj I R := by
        intro k
        induction k with
        | zero =>
          intro I hI hk
          exact absurd hI.card_pos (not_lt_of_ge hk)
        | succ k ih =>
          intro I hI hk t hall
          let _ : Nonempty I := hI.to_subtype
          have htI := hall I hI Set.Subset.rfl
          rcases Set.mem_insert_iff.mp htI with h0 | ⟨_, ⟨c, hcR, rfl⟩, hchi_eq⟩
          · exact absurd h0 (minIndicator_ne_zero _)
          · let M : Finset (Fin n) := I.filter fun j => t j = minVal (fun i : I => t i.val)
            by_cases hMI : M = I
            · obtain ⟨i₀, hi₀⟩ := hI
              let α : ℚ ≃o ℚ := OrderIso.addRight (t i₀ - c i₀)
              refine ⟨α ∘ c, hR_temp.map_orderIso α hcR, ?_⟩
              ext ⟨j, hj⟩
              have htj : t j = minVal (fun i : I => t i.val) := by
                have hjM : j ∈ M := hMI ▸ hj
                exact (Finset.mem_filter.mp hjM).2
              have hti₀ : t i₀ = minVal (fun i : I => t i.val) := by
                have hiM : i₀ ∈ M := hMI ▸ hi₀
                exact (Finset.mem_filter.mp hiM).2
              have hcj : c j = minVal (fun i : I => c i.val) := by
                apply (minIndicator_eq_one_iff (fun i : I => c i.val) ⟨j, hj⟩).mp
                rw [hchi_eq]
                exact (minIndicator_eq_one_iff (fun i : I => t i.val) ⟨j, hj⟩).mpr htj
              have hci₀ : c i₀ = minVal (fun i : I => c i.val) := by
                apply (minIndicator_eq_one_iff (fun i : I => c i.val) ⟨i₀, hi₀⟩).mp
                rw [hchi_eq]
                exact (minIndicator_eq_one_iff (fun i : I => t i.val) ⟨i₀, hi₀⟩).mpr hti₀
              change c j + (t i₀ - c i₀) = t j
              linarith
            · let J : Finset (Fin n) := I \ M
              have hJ_ne : J.Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
                hMI (Finset.Subset.antisymm (Finset.filter_subset _ I) hsub)
              have hM_ne : M.Nonempty := by
                obtain ⟨⟨i₀, hi₀⟩, heq₀⟩ := exists_eq_minVal (fun i : I => t i.val)
                exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, heq₀⟩⟩
              have hJ_card : J.card ≤ k := by
                have hsub : M ⊆ I := Finset.filter_subset _ I
                have hdisj : Disjoint J M := Finset.sdiff_disjoint
                have hunion : J ∪ M = I := Finset.sdiff_union_of_subset hsub
                have hcard_eq : J.card + M.card = I.card := by
                  rw [← Finset.card_union_of_disjoint hdisj, hunion]
                have hM_pos : 0 < M.card := hM_ne.card_pos
                omega
              obtain ⟨r, hrR, hr_eq⟩ := ih J hJ_ne hJ_card t
                fun K hK hKJ => hall K hK (hKJ.trans Finset.sdiff_subset)
              have hr_on_J : ∀ j : Fin n, (hj : j ∈ J) → r j = t j := fun j hj =>
                congrFun hr_eq ⟨j, hj⟩
              let _ : Nonempty J := hJ_ne.to_subtype
              let αr : ℚ ≃o ℚ := OrderIso.addRight (1 - minVal r)
              let r' : Fin n → ℚ := αr ∘ r
              have hr'R : r' ∈ R := hR_temp.map_orderIso αr hrR
              have hr'_pos : ∀ z : Fin n, 1 ≤ r' z := by
                intro z
                change 1 ≤ r z + (1 - minVal r)
                linarith [minVal_le r z]
              let topR : ℚ := Finset.univ.sup' Finset.univ_nonempty r' + 2
              have htopR_gt : ∀ z : Fin n, r' z < topR := by
                intro z
                dsimp [topR]
                linarith [Finset.le_sup' r' (Finset.mem_univ z)]
              let mc := minVal (fun i : I => c i.val)
              let mJ := minVal (fun j : J => c j.val)
              have hmc_lt_mJ : mc < mJ := by
                obtain ⟨⟨j₀, hj₀⟩, hj₀_eq⟩ := exists_eq_minVal (fun j : J => c j.val)
                change mc < minVal (fun j : J => c j.val)
                rw [← hj₀_eq]
                have hj₀_I : j₀ ∈ I := (Finset.mem_sdiff.mp hj₀).1
                have hj₀_notM : j₀ ∉ M := (Finset.mem_sdiff.mp hj₀).2
                have hne_t : t j₀ ≠ minVal (fun i : I => t i.val) := fun h =>
                  hj₀_notM (Finset.mem_filter.mpr ⟨hj₀_I, h⟩)
                have hchi0 : minIndicator (fun i : I => c i.val) ⟨j₀, hj₀_I⟩ = 0 := by
                  rw [hchi_eq]
                  exact (minIndicator_eq_zero_iff (fun i : I => t i.val) ⟨j₀, hj₀_I⟩).mpr
                    (lt_of_le_of_ne (minVal_le (fun i : I => t i.val) ⟨j₀, hj₀_I⟩) (Ne.symm hne_t))
                exact (minIndicator_eq_zero_iff (fun i : I => c i.val) ⟨j₀, hj₀_I⟩).mp hchi0
              have htopR_pos : 0 < topR := by linarith [hr'_pos 0, htopR_gt 0]
              obtain ⟨αc, hαc⟩ := exists_rat_orderIso_interpolating ![mc, mJ] ![0, topR]
                (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all)
                (fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all)
              let c' : Fin n → ℚ := αc ∘ c
              have hc'R : c' ∈ R := hR_temp.map_orderIso αc hcR
              let w : Fin n → ℚ := fun l => opMx ![c' l, r' l]
              have hwR : w ∈ R := by
                convert hR_mx ![c', r'] (fun b => by fin_cases b <;> assumption) using 1
                ext l; exact congrArg opMx (fin2_fun_eq_vec (fun b => ![c', r'] b l)).symm
              have hc'_M : ∀ z ∈ M, c' z = 0 := by
                intro z hzM
                have hzI : z ∈ I := (Finset.mem_filter.mp hzM).1
                have htz : t z = minVal (fun i : I => t i.val) := (Finset.mem_filter.mp hzM).2
                have hcz : c z = mc := by
                  apply (minIndicator_eq_one_iff (fun i : I => c i.val) ⟨z, hzI⟩).mp
                  rw [hchi_eq]
                  exact (minIndicator_eq_one_iff (fun i : I => t i.val) ⟨z, hzI⟩).mpr htz
                change αc (c z) = 0
                rw [hcz]
                exact hαc 0
              have hc'_J : ∀ z ∈ J, topR ≤ c' z := by
                intro z hzJ
                have hmJ_le : mJ ≤ c z := minVal_le (fun j : J => c j.val) ⟨z, hzJ⟩
                have htop_eq : αc mJ = topR := hαc 1
                change topR ≤ αc (c z)
                rw [← htop_eq]
                exact αc.le_iff_le.mpr hmJ_le
              have hw_min_rank_M : ∀ z ∈ M,
                  min (c' z) (r' z) = 0 ∧ mxRank ![c' z, r' z] = 0 := by
                intro z hzM
                have hcz := hc'_M z hzM
                have hrz := hr'_pos z
                have hne : c' z ≠ r' z := by linarith
                exact ⟨by rw [hcz, min_eq_left (by linarith)], by simp [mxRank_eq, hne]⟩
              have hw_min_rank_J : ∀ z ∈ J,
                  min (c' z) (r' z) = r' z ∧ mxRank ![c' z, r' z] = 0 := by
                intro z hzJ
                have hlt : r' z < c' z := (htopR_gt z).trans_le (hc'_J z hzJ)
                exact ⟨min_eq_right hlt.le, by simp [mxRank_eq, hlt.ne']⟩
              have hprof_I : ∀ x y : Fin n, x ∈ I → y ∈ I → (w x ≤ w y ↔ t x ≤ t y) := by
                intro x y hxI hyI
                dsimp [w]
                rw [opMx_le_iff, mxPreorder_iff]
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
                by_cases hxM : x ∈ M <;> by_cases hyM : y ∈ M
                · obtain ⟨hmx, hrx⟩ := hw_min_rank_M x hxM
                  obtain ⟨hmy, hry⟩ := hw_min_rank_M y hyM
                  have htx := (Finset.mem_filter.mp hxM).2
                  have hty := (Finset.mem_filter.mp hyM).2
                  rw [hmx, hmy, hrx, hry, htx, hty]
                  simp
                · have hyJ : y ∈ J := Finset.mem_sdiff.mpr ⟨hyI, hyM⟩
                  obtain ⟨hmx, _⟩ := hw_min_rank_M x hxM
                  obtain ⟨hmy, _⟩ := hw_min_rank_J y hyJ
                  have htx := (Finset.mem_filter.mp hxM).2
                  have hty_gt : minVal (fun i : I => t i.val) < t y :=
                    lt_of_le_of_ne (minVal_le (fun i : I => t i.val) ⟨y, hyI⟩)
                      (Ne.symm fun h => hyM (Finset.mem_filter.mpr ⟨hyI, h⟩))
                  rw [hmx, hmy, htx]
                  exact iff_of_true (Or.inl (by linarith [hr'_pos y])) hty_gt.le
                · have hxJ : x ∈ J := Finset.mem_sdiff.mpr ⟨hxI, hxM⟩
                  obtain ⟨hmx, _⟩ := hw_min_rank_J x hxJ
                  obtain ⟨hmy, _⟩ := hw_min_rank_M y hyM
                  have hty := (Finset.mem_filter.mp hyM).2
                  have htx_gt : minVal (fun i : I => t i.val) < t x :=
                    lt_of_le_of_ne (minVal_le (fun i : I => t i.val) ⟨x, hxI⟩)
                      (Ne.symm fun h => hxM (Finset.mem_filter.mpr ⟨hxI, h⟩))
                  rw [hmx, hmy, hty]
                  exact iff_of_false
                    (by rintro (h | ⟨h, _⟩) <;> linarith [hr'_pos x])
                    (by linarith)
                · have hxJ : x ∈ J := Finset.mem_sdiff.mpr ⟨hxI, hxM⟩
                  have hyJ : y ∈ J := Finset.mem_sdiff.mpr ⟨hyI, hyM⟩
                  obtain ⟨hmx, hrx⟩ := hw_min_rank_J x hxJ
                  obtain ⟨hmy, hry⟩ := hw_min_rank_J y hyJ
                  rw [hmx, hmy, hrx, hry]
                  have hr'_iff : r' x ≤ r' y ↔ t x ≤ t y := by
                    change αr (r x) ≤ αr (r y) ↔ t x ≤ t y
                    rw [αr.le_iff_le, hr_on_J x hxJ, hr_on_J y hyJ]
                  constructor
                  · rintro (hlt | ⟨heq, _⟩)
                    · exact hr'_iff.mp hlt.le
                    · exact hr'_iff.mp heq.le
                  · intro hle
                    rcases eq_or_lt_of_le (hr'_iff.mpr hle) with heq | hlt
                    · exact Or.inr ⟨heq, le_rfl⟩
                    · exact Or.inl hlt
              -- Map `w|_I` onto `t|_I` via an order isomorphism `β : ℚ ≃o ℚ`!
              let Sw : Finset ℚ := I.image w
              let listW : List ℚ := Sw.sort (· ≤ ·)
              let srcW : Fin listW.length → ℚ := listW.get
              have hsrcW : StrictMono srcW := strictMono_sort_get Sw
              have hex_pre : ∀ a : Fin listW.length, ∃ x ∈ I, w x = srcW a := by
                intro a
                have hmem : srcW a ∈ Sw := (Sw.mem_sort (· ≤ ·)).mp (List.get_mem listW a)
                exact Finset.mem_image.mp hmem
              choose preW hpreW_I hpreW_eq using hex_pre
              let dstW : Fin listW.length → ℚ := fun a => t (preW a)
              have hdstW : StrictMono dstW := by
                intro a b hab
                have hw_lt : w (preW a) < w (preW b) := by
                  rw [hpreW_eq a, hpreW_eq b]; exact hsrcW hab
                exact lt_of_le_not_ge
                  ((hprof_I _ _ (hpreW_I a) (hpreW_I b)).mp hw_lt.le)
                  (mt (hprof_I _ _ (hpreW_I b) (hpreW_I a)).mpr hw_lt.not_ge)
              obtain ⟨β, hβ⟩ := exists_rat_orderIso_interpolating srcW dstW hsrcW hdstW
              refine ⟨β ∘ w, hR_temp.map_orderIso β hwR, ?_⟩
              ext ⟨i, hi⟩
              have hmem : w i ∈ listW := (Sw.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem w hi)
              obtain ⟨a, ha⟩ := List.mem_iff_get.mp hmem
              change β (w i) = t i
              have hsa : srcW a = w i := ha
              rw [← hsa, hβ a]
              dsimp [dstW]
              have hw_eq : w (preW a) = w i := (hpreW_eq a).trans ha
              exact le_antisymm
                ((hprof_I _ _ (hpreW_I a) hi).mp hw_eq.le)
                ((hprof_I _ _ hi (hpreW_I a)).mp hw_eq.ge)
      intro t ht
      have huniv := hind n Finset.univ Finset.univ_nonempty (by simp) t
        fun J hJ _ => by
          have hmem := ht J hJ
          let _ : Nonempty J := hJ.to_subtype
          change minIndicator (fun i : J => t i.val) ∈ (W J hJ : Set (J → ZMod 2)) at hmem
          rwa [hW J hJ] at hmem
      rcases huniv with ⟨s, hsR, hst⟩
      have hts : t = s := funext fun i => (congrFun hst ⟨i, Finset.mem_univ i⟩).symm
      exact hts ▸ hsR
  · rintro ⟨W, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [isTemporalRelation_iff_orderInvariant]
      intro a b hab ha I hI
      let _ : Nonempty I := hI.to_subtype
      have hchi_ab : minIndicator (fun i : I => b i.val) = minIndicator (fun i : I => a i.val) := by
        ext ⟨k, hk⟩
        have hmin_iff : b k = minVal (fun i : I => b i.val) ↔
            a k = minVal (fun i : I => a i.val) := by
          constructor
          · intro hbk
            apply le_antisymm _ (minVal_le (fun i : I => a i.val) ⟨k, hk⟩)
            refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun ⟨j, hj⟩ _ => ?_
            exact (hab k j).mpr (hbk ▸ minVal_le (fun i : I => b i.val) ⟨j, hj⟩)
          · intro hak
            apply le_antisymm _ (minVal_le (fun i : I => b i.val) ⟨k, hk⟩)
            refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun ⟨j, hj⟩ _ => ?_
            exact (hab k j).mp (hak ▸ minVal_le (fun i : I => a i.val) ⟨j, hj⟩)
        simp [minIndicator, hmin_iff]
      rw [hchi_ab]
      exact ha I hI
    · intro rows hrows I hI
      let _ : Nonempty I := hI.to_subtype
      have h0 := hrows 0 I hI
      have h1 := hrows 1 I hI
      have hfun : (fun i : I => opMx (fun j => rows j i.val)) =
          fun i : I => opMx ![rows 0 i.val, rows 1 i.val] :=
        funext fun i => congrArg opMx (fin2_fun_eq_vec _)
      change minIndicator (fun i : I => opMx (fun j => rows j i.val)) ∈ W I hI
      rw [hfun]
      have hlaw := minIndicator_opMx (fun i : I => rows 0 i.val) (fun i : I => rows 1 i.val)
      rcases lt_trichotomy
        (minVal (fun i : I => rows 0 i.val))
          (minVal (fun i : I => rows 1 i.val)) with hlt | heq | hgt
      · rw [hlaw.1 hlt]; exact h0
      · by_cases hchi :
            minIndicator (fun i : I => rows 0 i.val) = minIndicator (fun i : I => rows 1 i.val)
        · rw [hlaw.2.2.1 heq hchi]; exact h0
        · rw [hlaw.2.2.2 heq hchi]; exact (W I hI).add_mem h0 h1
      · rw [hlaw.2.1 hgt]; exact h1

end SNFMx

section SNFLl

theorem LlClause.isPolymorphism_opLl {n : ℕ} (c : LlClause n) :
    IsPolymorphism opLl {a : Fin n → ℚ | c.Eval a} := by
  intro rows hrows
  by_contra hnot
  have hfun : (fun i => opLl (fun j => rows j i)) = fun i => opLl ![rows 0 i, rows 1 i] :=
    funext fun i => congrArg opLl (fin2_fun_eq_vec _)
  change ¬c.Eval (fun i => opLl (fun j => rows j i)) at hnot
  rw [hfun] at hnot
  have hneq_not : ∀ p ∈ c.neqPairs, rows 0 p.1 = rows 0 p.2 ∧ rows 1 p.1 = rows 1 p.2 := by
    intro p hp
    have heq : opLl ![rows 0 p.1, rows 1 p.1] = opLl ![rows 0 p.2, rows 1 p.2] :=
      not_ne_iff.mp fun hne => hnot (Or.inr ⟨p, hp, hne⟩)
    have hab := injective_opLl heq
    exact ⟨congrFun hab 0, congrFun hab 1⟩
  cases hg : c.headGroup with
  | none =>
    have h0 : ¬c.Eval (rows 0) := by
      rintro (hhead | ⟨p, hp, hne⟩)
      · rw [hg] at hhead; exact hhead
      · exact hne (hneq_not p hp).1
    exact h0 (hrows 0)
  | some xy =>
    rcases xy with ⟨x, ys⟩
    have hle_comb : ∀ y ∈ ys, opLl ![rows 0 x, rows 1 x] ≤ opLl ![rows 0 y, rows 1 y] :=
      fun y hy => le_of_not_gt fun hlt => hnot (Or.inl (by rw [hg]; exact Or.inl ⟨y, hy, hlt⟩))
    have hnot_alleq : c.allowAllEq = true →
        ∃ y₀ ∈ ys, opLl ![rows 0 x, rows 1 x] < opLl ![rows 0 y₀, rows 1 y₀] := by
      intro hflag
      have hnot_eq : ¬∀ y ∈ ys,
          opLl ![rows 0 x, rows 1 x] = opLl ![rows 0 y, rows 1 y] :=
        fun hall => hnot (Or.inl (by rw [hg]; exact Or.inr ⟨hflag, hall⟩))
      obtain ⟨y₀, hy₀_neg⟩ := not_forall.mp hnot_eq
      obtain ⟨hy₀, hne₀⟩ := Classical.not_imp.mp hy₀_neg
      exact ⟨y₀, hy₀, lt_of_le_of_ne (hle_comb y₀ hy₀) hne₀⟩
    by_cases hx0 : rows 0 x ≤ 0
    · have h0_le : ∀ y ∈ ys, rows 0 x ≤ rows 0 y := by
        intro y hy
        have hll := (opLl_le_iff _ _).mp (hle_comb y hy)
        rcases hll with hab | (⟨_, hlt⟩ | ⟨_, heq, _⟩ | ⟨hpos, _, _⟩ | ⟨hpos, _, _⟩)
        · exact (congrFun hab 0).le
        · exact hlt.le
        · exact heq.le
        · exfalso; exact not_lt_of_ge hx0 hpos
        · exfalso; exact not_lt_of_ge hx0 hpos
      rcases hrows 0 with hhead0 | ⟨p, hp, hne⟩
      · rw [hg] at hhead0
        rcases hhead0 with ⟨y, hy, hlt⟩ | ⟨hflag, heq0_all⟩
        · linarith [h0_le y hy]
        · obtain ⟨y₀, hy₀, hlt₀⟩ := hnot_alleq hflag
          have h1_le : ∀ y ∈ ys, rows 1 x ≤ rows 1 y := by
            intro y hy
            have heq0 := heq0_all y hy
            have hll := (opLl_le_iff _ _).mp (hle_comb y hy)
            rcases hll with hab | (⟨_, hlt⟩ | ⟨_, _, h1⟩ | ⟨hpos, _, _⟩ | ⟨hpos, _, _⟩)
            · exact (congrFun hab 1).le
            · exfalso; exact (ne_of_lt hlt) heq0
            · exact h1.le
            · exfalso; exact not_lt_of_ge hx0 hpos
            · exfalso; exact not_lt_of_ge hx0 hpos
          have h1_lt₀ : rows 1 x < rows 1 y₀ := by
            have heq0 := heq0_all y₀ hy₀
            have hll := (opLl_lt_iff _ _).mp hlt₀
            rw [llStrictOrder_iff] at hll
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hll
            rcases hll with ⟨_, hlt⟩ | ⟨_, _, h1⟩ | ⟨hpos, _, _⟩ | ⟨hpos, _, _⟩ <;> linarith
          have hfalse1 : ¬c.Eval (rows 1) := by
            rintro (hhead1 | ⟨p, hp, hne⟩)
            · rw [hg] at hhead1
              rcases hhead1 with ⟨y, hy, hlt⟩ | ⟨_, hall1⟩
              · linarith [h1_le y hy]
              · exact h1_lt₀.ne (hall1 y₀ hy₀)
            · exact hne (hneq_not p hp).2
          exact hfalse1 (hrows 1)
      · exact False.elim (hne (hneq_not p hp).1)
    · rw [not_le] at hx0
      have h1_le : ∀ y ∈ ys, rows 1 x ≤ rows 1 y := by
        intro y hy
        have hll := (opLl_le_iff _ _).mp (hle_comb y hy)
        rcases hll with hab | (⟨h0, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, h1⟩ | ⟨_, h1, _⟩)
        · exact (congrFun hab 1).le
        · exfalso; exact not_le_of_gt hx0 h0
        · exfalso; exact not_le_of_gt hx0 h0
        · exact h1.le
        · exact h1.le
      rcases hrows 1 with hhead1 | ⟨p, hp, hne⟩
      · rw [hg] at hhead1
        rcases hhead1 with ⟨y, hy, hlt⟩ | ⟨hflag, heq1_all⟩
        · linarith [h1_le y hy]
        · obtain ⟨y₀, hy₀, hlt₀⟩ := hnot_alleq hflag
          have h0_le : ∀ y ∈ ys, rows 0 x ≤ rows 0 y := by
            intro y hy
            have heq1 := heq1_all y hy
            have hll := (opLl_le_iff _ _).mp (hle_comb y hy)
            rcases hll with hab | (⟨h0, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, h1⟩ | ⟨_, _, h0⟩)
            · exact (congrFun hab 0).le
            · exfalso; exact not_le_of_gt hx0 h0
            · exfalso; exact not_le_of_gt hx0 h0
            · exfalso; exact (ne_of_lt h1) heq1
            · exact h0.le
          have h0_lt₀ : rows 0 x < rows 0 y₀ := by
            have heq1 := heq1_all y₀ hy₀
            have hll := (opLl_lt_iff _ _).mp hlt₀
            rw [llStrictOrder_iff] at hll
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hll
            rcases hll with ⟨h0, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, h1⟩ | ⟨_, _, h0⟩ <;> linarith
          have hfalse0 : ¬c.Eval (rows 0) := by
            rintro (hhead0 | ⟨p, hp, hne⟩)
            · rw [hg] at hhead0
              rcases hhead0 with ⟨y, hy, hlt⟩ | ⟨_, hall0⟩
              · linarith [h0_le y hy]
              · exact h0_lt₀.ne (hall0 y₀ hy₀)
            · exact hne (hneq_not p hp).1
          exact hfalse0 (hrows 0)
      · exact False.elim (hne (hneq_not p hp).2)

/-- **Syntactic Normal Form for `opLl`.** For $n \ge 1$, a relation `R : Set (Fin n → ℚ)` is a
temporal relation preserved by `opLl` if and only if `R` is the solution set of a finite
conjunction of `LlClause`s. -/
theorem isPolymorphism_opLl_iff_llClauses {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opLl R) ↔
      ∃ cs : List (LlClause n), R = {a | ∀ c ∈ cs, c.Eval a} := by
  classical
  constructor
  · rintro ⟨hR_temp, hR_ll⟩
    have hR_lex : IsPolymorphism opLex R :=
      hR_temp.isPolymorphism_of_mem_localClosure hR_ll opLex_mem_localClosure_opLl
    have hR_inv := (isTemporalRelation_iff_orderInvariant R).mp hR_temp
    have hsep : ∀ u : Fin n → ℚ, u ∉ R →
        ∃ c : LlClause n, (∀ t ∈ R, c.Eval t) ∧ ¬c.Eval u := by
      intro u hu
      by_cases hRne : R.Nonempty
      · by_contra! hall
        let peq : List (Fin n × Fin n) :=
          (Finset.univ.filter fun p : Fin n × Fin n => u p.1 = u p.2).toList
        have hpeq_u : ∀ p ∈ peq, u p.1 = u p.2 := fun p hp =>
          (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
        -- Base witness preserving all equalities of `u`:
        have hex_eq : ∃ w₀ ∈ R, ∀ i j : Fin n, u i = u j → w₀ i = w₀ j := by
          let c₀ : LlClause n := ⟨none, false, peq⟩
          have hnu : ¬c₀.Eval u := by
            rintro (h | ⟨p, hp, hne⟩)
            · exact h
            · exact hne (hpeq_u p hp)
          obtain ⟨w₀, hw₀R, hnw₀⟩ := exists_of_not_forall_mem fun h => hnu (hall c₀ h)
          refine ⟨w₀, hw₀R, fun i j hij => not_ne_iff.mp fun hne => ?_⟩
          exact hnw₀ (Or.inr ⟨(i, j),
            Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩), hne⟩)
        obtain ⟨w₀, hw₀R, hw₀_eq⟩ := hex_eq
        -- Helper: for any `x` and nonempty `G ⊆ {y | u x < u y}`, produce `s ∈ R` preserving
        -- equalities of `u` and satisfying `∀ y ∈ G, s x < s y`!
        have hex_strict : ∀ (x : Fin n) (G : Finset (Fin n)),
            (∀ y ∈ G, u x < u y) →
            ∃ s ∈ R, (∀ i j, u i = u j → s i = s j) ∧ ∀ y ∈ G, s x < s y := by
          intro x G hG_gt
          have hex_step : ∀ B : Finset (Fin n), B.Nonempty → (∀ y ∈ B, u x < u y) →
              ∃ t ∈ R, (∀ i j, u i = u j → t i = t j) ∧
                (∀ y ∈ B, t x ≤ t y) ∧ ∃ y₀ ∈ B, t x < t y₀ := by
            intro B ⟨b₀, hb₀⟩ hB_gt
            let cB : LlClause n := ⟨some (x, B.toList), true, peq⟩
            have hnu : ¬cB.Eval u := by
              rintro ((⟨y, hy, hlt⟩ | ⟨_, hall_eq⟩) | ⟨p, hp, hne⟩)
              · simp only [Finset.mem_toList] at hy; linarith [hB_gt y hy]
              · exact (hB_gt b₀ hb₀).ne (hall_eq b₀ (Finset.mem_toList.mpr hb₀))
              · exact hne (hpeq_u p hp)
            obtain ⟨t, htR, hnt⟩ := exists_of_not_forall_mem fun h => hnu (hall cB h)
            have hteq : ∀ i j, u i = u j → t i = t j := fun i j hij =>
              not_ne_iff.mp fun hne => hnt (Or.inr ⟨(i, j),
                Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩), hne⟩)
            have htle : ∀ y ∈ B, t x ≤ t y := fun y hy =>
              le_of_not_gt fun hlt => hnt (Or.inl (Or.inl ⟨y, Finset.mem_toList.mpr hy, hlt⟩))
            have hnot_all : ¬∀ y ∈ B.toList, t x = t y := fun ha =>
              hnt (Or.inl (Or.inr ⟨rfl, ha⟩))
            obtain ⟨y₀, hy₀_neg⟩ := not_forall.mp hnot_all
            obtain ⟨hy₀L, hne₀⟩ := Classical.not_imp.mp hy₀_neg
            have hy₀B : y₀ ∈ B := Finset.mem_toList.mp hy₀L
            exact ⟨t, htR, hteq, htle, y₀, hy₀B, lt_of_le_of_ne (htle y₀ hy₀B) hne₀⟩
          by_cases hG_ne : G.Nonempty
          · obtain ⟨s₁, hs₁R, hs₁_eq, hs₁_le, _⟩ := hex_step G hG_ne hG_gt
            suffices hshrink : ∀ (k : ℕ) (s : Fin n → ℚ), s ∈ R →
                (∀ i j, u i = u j → s i = s j) →
                (∀ y ∈ G, s x ≤ s y) →
                (G.filter fun y => s x = s y).card ≤ k →
                ∃ s' ∈ R, (∀ i j, u i = u j → s' i = s' j) ∧ ∀ y ∈ G, s' x < s' y from
              hshrink (G.filter fun y => s₁ x = s₁ y).card s₁ hs₁R hs₁_eq hs₁_le le_rfl
            intro k
            induction k with
            | zero =>
              intro s hsR hseq hsle hcard
              have hemp : (G.filter fun y => s x = s y) = ∅ :=
                Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
              refine ⟨s, hsR, hseq, fun y hy => lt_of_le_of_ne (hsle y hy) fun heq => ?_⟩
              exact Finset.notMem_empty y (hemp ▸ Finset.mem_filter.mpr ⟨hy, heq⟩)
            | succ k ih =>
              intro s hsR hseq hsle hcard
              let B := G.filter fun y => s x = s y
              by_cases hB_ne : B.Nonempty
              · obtain ⟨t, htR, hteq, htle, y₀, hy₀B, hty₀⟩ := hex_step B hB_ne
                  fun y hy => hG_gt y (Finset.mem_filter.mp hy).1
                let s' : Fin n → ℚ := fun i => opLex ![s i, t i]
                have hs'R : s' ∈ R := by
                  convert hR_lex ![s, t] (fun b => by fin_cases b <;> assumption) using 1
                  ext i; exact congrArg opLex (fin2_fun_eq_vec (fun j => ![s, t] j i)).symm
                have hs'_eq : ∀ i j, u i = u j → s' i = s' j := fun i j hij => by
                  dsimp [s']; rw [hseq i j hij, hteq i j hij]
                have hs'_le : ∀ y ∈ G, s' x ≤ s' y := by
                  intro y hy
                  dsimp [s']; rw [opLex_le_iff]
                  rcases eq_or_lt_of_le (hsle y hy) with heq_sy | hlt_sy
                  · have hyB : y ∈ B := Finset.mem_filter.mpr ⟨hy, heq_sy⟩
                    rcases eq_or_lt_of_le (htle y hyB) with heq_ty | hlt_ty
                    · left; ext b; fin_cases b <;> assumption
                    · exact Or.inr (Or.inr ⟨heq_sy, hlt_ty⟩)
                  · exact Or.inr (Or.inl hlt_sy)
                have hB'_ssub : (G.filter fun y => s' x = s' y) ⊂ B := by
                  rw [Finset.ssubset_iff_subset_ne]
                  refine ⟨fun y hy => ?_, fun heq_set => ?_⟩
                  · obtain ⟨hyG, hs'y⟩ := Finset.mem_filter.mp hy
                    exact Finset.mem_filter.mpr ⟨hyG, congrFun (injective_opLex hs'y) 0⟩
                  · have hy₀_in : y₀ ∈ G.filter fun y => s' x = s' y := heq_set.symm ▸ hy₀B
                    have hs'y₀ := (Finset.mem_filter.mp hy₀_in).2
                    exact hty₀.ne (congrFun (injective_opLex hs'y₀) 1)
                have hcard' : (G.filter fun y => s' x = s' y).card ≤ k := by
                  have hlt_c := Finset.card_lt_card hB'_ssub
                  dsimp only [B] at hlt_c
                  omega
                exact ih s' hs'R hs'_eq hs'_le hcard'
              · rw [Finset.not_nonempty_iff_eq_empty] at hB_ne
                refine ⟨s, hsR, hseq, fun y hy => lt_of_le_of_ne (hsle y hy) fun heq => ?_⟩
                exact Finset.notMem_empty y (hB_ne ▸ Finset.mem_filter.mpr ⟨hy, heq⟩)
          · rw [Finset.not_nonempty_iff_eq_empty] at hG_ne
            exact ⟨w₀, hw₀R, hw₀_eq, fun _ hy => absurd (hG_ne ▸ hy) (Finset.notMem_empty _)⟩
        -- Build `w ∈ R` matching `u`'s order from top to bottom while preserving all
        -- `u`-equalities!
        let Su : Finset ℚ := Finset.univ.image u
        let vals : List ℚ := Su.sort (· ≤ ·)
        have hvals_mono : StrictMono vals.get := strictMono_sort_get Su
        have hbuild : ∀ m : ℕ, m ≤ vals.length →
            ∃ w ∈ R, (∀ i j, u i = u j → w i = w j) ∧
              ∀ i j : Fin n,
                (∀ idx : Fin vals.length, vals.length - m ≤ idx.val →
                  vals.get idx ≤ u i → vals.get idx ≤ u j → (w i ≤ w j ↔ u i ≤ u j)) := by
          intro m
          induction m with
          | zero =>
            intro _
            exact ⟨w₀, hw₀R, hw₀_eq, fun _ _ idx hle => absurd idx.isLt (not_lt_of_ge hle)⟩
          | succ m ih =>
            intro hm_succ
            obtain ⟨w, hwR, hweq, hw_ord⟩ := ih (Nat.le_of_succ_le hm_succ)
            let kIdx : Fin vals.length := ⟨vals.length - (m + 1), by omega⟩
            let vk : ℚ := vals.get kIdx
            have hex_x : ∃ x : Fin n, u x = vk := by
              have hmem : vk ∈ Su := (Su.mem_sort (· ≤ ·)).mp (List.get_mem vals kIdx)
              obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
              exact ⟨x, hx⟩
            obtain ⟨x, hx_vk⟩ := hex_x
            let Gk : Finset (Fin n) := Finset.univ.filter fun y => vk < u y
            obtain ⟨s, hsR, hseq, hs_gt⟩ := hex_strict x Gk fun y hy =>
              hx_vk ▸ (Finset.mem_filter.mp hy).2
            let α : ℚ ≃o ℚ := OrderIso.addRight (-s x)
            let s' : Fin n → ℚ := α ∘ s
            have hs'R : s' ∈ R := hR_temp.map_orderIso α hsR
            let w' : Fin n → ℚ := fun i => opLl ![s' i, w i]
            have hw'R : w' ∈ R := by
              convert hR_ll ![s', w] (fun b => by fin_cases b <;> assumption) using 1
              ext i; exact congrArg opLl (fin2_fun_eq_vec (fun j => ![s', w] j i)).symm
            have hw'eq : ∀ i j, u i = u j → w' i = w' j := fun i j hij => by
              dsimp [w', s']; rw [hseq i j hij, hweq i j hij]
            refine ⟨w', hw'R, hw'eq, fun i j idx hidx hvi hvj => ?_⟩
            have hvk_le_idx : vk ≤ vals.get idx :=
              hvals_mono.monotone (by change vals.length - (m + 1) ≤ idx.val; omega)
            have hui : vk ≤ u i := hvk_le_idx.trans hvi
            have huj : vk ≤ u j := hvk_le_idx.trans hvj
            have hs'_zero : ∀ z : Fin n, u z = vk → s' z = 0 := fun z hz => by
              change s z + (-s x) = 0; linarith [hseq z x (hz.trans hx_vk.symm)]
            have hs'_pos : ∀ z : Fin n, vk < u z → 0 < s' z := fun z hz => by
              change 0 < s z + (-s x)
              linarith [hs_gt z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)]
            rcases eq_or_lt_of_le hui with hui_eq | hui_gt <;>
              rcases eq_or_lt_of_le huj with huj_eq | huj_gt
            · have hij_eq : u i = u j := hui_eq.symm.trans huj_eq
              simp [hw'eq i j hij_eq, hij_eq]
            · have hlt : w' i < w' j := by
                dsimp [w']; rw [opLl_lt_iff]
                rw [hs'_zero i hui_eq.symm]
                exact Or.inl ⟨le_rfl, hs'_pos j huj_gt⟩
              exact iff_of_true hlt.le (hui_eq ▸ huj_gt.le)
            · have hlt : w' j < w' i := by
                dsimp [w']; rw [opLl_lt_iff]
                rw [hs'_zero j huj_eq.symm]
                exact Or.inl ⟨le_rfl, hs'_pos i hui_gt⟩
              exact iff_of_false hlt.not_ge (by linarith)
            · have hi_pos := hs'_pos i hui_gt
              have hj_pos := hs'_pos j huj_gt
              have himem : u i ∈ vals :=
                (Su.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem u (Finset.mem_univ i))
              have hjmem : u j ∈ vals :=
                (Su.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem u (Finset.mem_univ j))
              obtain ⟨ii, hii⟩ := List.mem_iff_get.mp himem
              obtain ⟨jj, hjj⟩ := List.mem_iff_get.mp hjmem
              have hk_lt_i : kIdx < ii := hvals_mono.lt_iff_lt.mp (hii.symm ▸ hui_gt)
              have hk_lt_j : kIdx < jj := hvals_mono.lt_iff_lt.mp (hjj.symm ▸ huj_gt)
              let mIdx : Fin vals.length := min ii jj
              have hwij := hw_ord i j mIdx
                (by have : kIdx < mIdx := lt_min hk_lt_i hk_lt_j
                    change vals.length - m ≤ mIdx.val
                    have : kIdx.val = vals.length - (m + 1) := rfl; omega)
                ((hvals_mono.monotone (min_le_left ii jj)).trans hii.le)
                ((hvals_mono.monotone (min_le_right ii jj)).trans hjj.le)
              have hwji := hw_ord j i mIdx
                (by have : kIdx < mIdx := lt_min hk_lt_i hk_lt_j
                    change vals.length - m ≤ mIdx.val
                    have : kIdx.val = vals.length - (m + 1) := rfl; omega)
                ((hvals_mono.monotone (min_le_right ii jj)).trans hjj.le)
                ((hvals_mono.monotone (min_le_left ii jj)).trans hii.le)
              constructor
              · intro hle
                dsimp [w'] at hle
                have hll := (opLl_le_iff _ _).mp hle
                rcases hll with hab | (⟨h0, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, h1⟩ | ⟨_, h1, _⟩)
                · exact hwij.mp (congrFun hab 1).le
                · exfalso; exact not_le_of_gt hi_pos h0
                · exfalso; exact not_le_of_gt hi_pos h0
                · exact hwij.mp h1.le
                · exact hwij.mp h1.le
              · intro hle
                rcases eq_or_lt_of_le hle with heq_ij | hlt_ij
                · exact (hw'eq i j heq_ij).le
                · have hw_lt : w i < w j := lt_of_le_not_ge (hwij.mpr hlt_ij.le)
                    (mt hwji.mp hlt_ij.not_ge)
                  dsimp [w']; rw [opLl_le_iff]
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi_pos, hj_pos, hw_lt⟩)))
        obtain ⟨w, hwR, _, hw_full⟩ := hbuild vals.length le_rfl
        have hvals_ne : 0 < vals.length := by
          have hmem : u 0 ∈ vals :=
            (Su.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem u (Finset.mem_univ 0))
          exact List.length_pos_of_mem hmem
        have hmin_le : ∀ i : Fin n, vals.get ⟨0, hvals_ne⟩ ≤ u i := by
          intro i
          have himem : u i ∈ vals :=
            (Su.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem u (Finset.mem_univ i))
          obtain ⟨ii, hii⟩ := List.mem_iff_get.mp himem
          rw [← hii]
          exact hvals_mono.monotone (show (⟨0, hvals_ne⟩ : Fin vals.length) ≤ ii from Nat.zero_le _)
        have hprof : SameOrderProfile w u := fun i j =>
          hw_full i j ⟨0, hvals_ne⟩ (by simp) (hmin_le i) (hmin_le j)
        exact hu (hR_inv hprof hwR)
      · rw [Set.not_nonempty_iff_eq_empty] at hRne
        subst hRne
        exact ⟨⟨none, false, []⟩, fun _ h => False.elim h, by simp [LlClause.eval_iff]⟩
    let Prof := Fin n → Fin n → Bool
    let bad : Finset Prof := Finset.univ.filter fun P =>
      ∃ u : Fin n → ℚ, u ∉ R ∧ ∀ i j, decide (u i ≤ u j) = P i j
    choose uRep huRep_notR huRep_prof using fun P : bad => (Finset.mem_filter.mp P.property).2
    choose cSep hcSep_R hcSep_not using fun P : bad => hsep (uRep P) (huRep_notR P)
    let cs : List (LlClause n) := Finset.univ.toList.map cSep
    refine ⟨cs, Set.Subset.antisymm ?_ ?_⟩
    · intro t ht c hc
      simp only [cs, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hc
      rcases hc with ⟨P, rfl⟩
      exact hcSep_R P t ht
    · intro u hu
      by_contra hu_notR
      let P₀ : Prof := fun i j => decide (u i ≤ u j)
      have hP₀ : P₀ ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu_notR, fun _ _ => rfl⟩
      have hsame : SameOrderProfile (uRep ⟨P₀, hP₀⟩) u := fun i j =>
        decide_eq_decide.mp (huRep_prof ⟨P₀, hP₀⟩ i j)
      have hc_u : (cSep ⟨P₀, hP₀⟩).Eval u :=
        hu _ (List.mem_map.mpr ⟨⟨P₀, hP₀⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
      have hc_rep : (cSep ⟨P₀, hP₀⟩).Eval (uRep ⟨P₀, hP₀⟩) :=
        ((isTemporalRelation_iff_orderInvariant _).mp (cSep ⟨P₀, hP₀⟩).isTemporalRelation)
          (fun i j => (hsame i j).symm) hc_u
      exact hcSep_not ⟨P₀, hP₀⟩ hc_rep
  · rintro ⟨cs, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [isTemporalRelation_iff_orderInvariant]
      intro a b hab ha c hc
      exact ((isTemporalRelation_iff_orderInvariant _).mp c.isTemporalRelation) hab (ha c hc)
    · intro rows hrows c hc
      exact c.isPolymorphism_opLl rows (fun j => hrows j c hc)

end SNFLl

section RelJProperties

theorem isPolymorphism_opMin_relJ : IsPolymorphism opMin relJ := by
  have heq : relJ = {a : Fin 3 → ℚ | ∀ c ∈ ([⟨0, [1], [2]⟩, ⟨1, [0], [2]⟩] : List (MinClause 3)),
      c.Eval a} := by
    rw [relJ_eq_clauses]; ext a; simp [MinClause.eval_iff]
  exact ((isPolymorphism_opMin_iff_minClauses relJ).mpr ⟨_, heq⟩).2

theorem isPolymorphism_opMi_relJ : IsPolymorphism opMi relJ := by
  have heq : relJ = {a : Fin 3 → ℚ | ∀ c ∈
      ([⟨0, some 1, [], [2]⟩, ⟨1, some 0, [], [2]⟩] : List (MiClause 3)), c.Eval a} := by
    rw [relJ_eq_clauses]; ext a; simp [MiClause.eval_iff]
  exact ((isPolymorphism_opMi_iff_miClauses relJ).mpr ⟨_, heq⟩).2

theorem isPolymorphism_opMx_relJ : IsPolymorphism opMx relJ := by
  intro rows hrows
  have h0 := hrows 0
  have h1 := hrows 1
  rw [mem_relJ_iff] at h0 h1 ⊢
  have hfn : ∀ k : Fin 3, (fun j => rows j k) = ![rows 0 k, rows 1 k] :=
    fun k => fin2_fun_eq_vec _
  simp only [hfn]
  have hmx_lt : ∀ a b : Fin 2 → ℚ, min (a 0) (a 1) < min (b 0) (b 1) → opMx a < opMx b := by
    intro a b hlt
    rw [opMx_lt_iff]
    exact ⟨Or.inl hlt, fun h => by rcases h with hg | ⟨he, _⟩ <;> linarith⟩
  by_cases heq0 : rows 0 0 = rows 0 1 <;> by_cases heq1 : rows 1 0 = rows 1 1
  · left
    congr 1
    ext b; fin_cases b <;> assumption
  · have hlt1 : rows 1 2 < rows 1 0 ∧ rows 1 2 < rows 1 1 := h1.resolve_left heq1
    rcases lt_or_ge (rows 0 0) (min (rows 1 0) (rows 1 1)) with hmin0 | hmin1
    · left
      have ha0 : rows 0 0 < rows 1 0 := hmin0.trans_le (min_le_left _ _)
      have ha1 : rows 0 1 < rows 1 1 := heq0 ▸ hmin0.trans_le (min_le_right _ _)
      apply le_antisymm <;> {
        rw [opMx_le_iff, mxPreorder_iff, mxRank_eq, mxRank_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [min_eq_left ha0.le, min_eq_left ha1.le]
        simp only [ha0.ne, ha1.ne, ↓reduceIte]
        simp [heq0] }
    · right
      have hm2 : min (rows 0 2) (rows 1 2) ≤ rows 1 2 := min_le_right _ _
      have hlt_m0 : min (rows 0 2) (rows 1 2) < min (rows 0 0) (rows 1 0) :=
        lt_min ((hm2.trans_lt (lt_min hlt1.1 hlt1.2)).trans_le hmin1) (hm2.trans_lt hlt1.1)
      have hlt_m1 : min (rows 0 2) (rows 1 2) < min (rows 0 1) (rows 1 1) :=
        lt_min (heq0 ▸ (hm2.trans_lt (lt_min hlt1.1 hlt1.2)).trans_le hmin1) (hm2.trans_lt hlt1.2)
      exact ⟨hmx_lt _ _ hlt_m0, hmx_lt _ _ hlt_m1⟩
  · have hlt0 : rows 0 2 < rows 0 0 ∧ rows 0 2 < rows 0 1 := h0.resolve_left heq0
    rcases lt_or_ge (rows 1 0) (min (rows 0 0) (rows 0 1)) with hmin1 | hmin0
    · left
      have hb0 : rows 1 0 < rows 0 0 := hmin1.trans_le (min_le_left _ _)
      have hb1 : rows 1 1 < rows 0 1 := heq1 ▸ hmin1.trans_le (min_le_right _ _)
      apply le_antisymm <;> {
        rw [opMx_le_iff, mxPreorder_iff, mxRank_eq, mxRank_eq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [min_eq_right hb0.le, min_eq_right hb1.le]
        simp only [hb0.ne', hb1.ne', ↓reduceIte]
        simp [heq1] }
    · right
      have hm2 : min (rows 0 2) (rows 1 2) ≤ rows 0 2 := min_le_left _ _
      have hlt_m0 : min (rows 0 2) (rows 1 2) < min (rows 0 0) (rows 1 0) :=
        lt_min (hm2.trans_lt hlt0.1) ((hm2.trans_lt (lt_min hlt0.1 hlt0.2)).trans_le hmin0)
      have hlt_m1 : min (rows 0 2) (rows 1 2) < min (rows 0 1) (rows 1 1) :=
        lt_min (hm2.trans_lt hlt0.2) (heq1 ▸ (hm2.trans_lt (lt_min hlt0.1 hlt0.2)).trans_le hmin0)
      exact ⟨hmx_lt _ _ hlt_m0, hmx_lt _ _ hlt_m1⟩
  · right
    have hlt0 : rows 0 2 < rows 0 0 ∧ rows 0 2 < rows 0 1 := h0.resolve_left heq0
    have hlt1 : rows 1 2 < rows 1 0 ∧ rows 1 2 < rows 1 1 := h1.resolve_left heq1
    have hlt_m0 : min (rows 0 2) (rows 1 2) < min (rows 0 0) (rows 1 0) :=
      lt_min ((min_le_left _ _).trans_lt hlt0.1) ((min_le_right _ _).trans_lt hlt1.1)
    have hlt_m1 : min (rows 0 2) (rows 1 2) < min (rows 0 1) (rows 1 1) :=
      lt_min ((min_le_left _ _).trans_lt hlt0.2) ((min_le_right _ _).trans_lt hlt1.2)
    exact ⟨hmx_lt _ _ hlt_m0, hmx_lt _ _ hlt_m1⟩

theorem isPolymorphism_opPp_relJ : IsPolymorphism opPp relJ :=
  isTemporalRelation_relJ.isPolymorphism_of_mem_localClosure
    isPolymorphism_opMin_relJ opPp_mem_localClosure_opMin

theorem not_isPolymorphism_opLex_relJ : ¬IsPolymorphism opLex relJ := by
  intro h
  let rows : Fin 2 → Fin 3 → ℚ := ![![0, 0, 1], ![1, 2, 0] ]
  have h0 : rows 0 ∈ relJ := Or.inl rfl
  have h1 : rows 1 ∈ relJ := Or.inr ⟨by norm_num [rows], by norm_num [rows]⟩
  have hcomb := h rows (fun b => by fin_cases b <;> assumption)
  have hfn : ∀ k : Fin 3, (fun j => rows j k) = ![rows 0 k, rows 1 k] :=
    fun k => fin2_fun_eq_vec _
  have hlt01 : opLex (fun j => rows j 0) < opLex (fun j => rows j 1) := by
    rw [hfn 0, hfn 1, opLex_lt_iff, lexStrictOrder_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Or.inr ⟨rfl, by norm_num [rows]⟩
  have hlt02 : opLex (fun j => rows j 0) < opLex (fun j => rows j 2) := by
    rw [hfn 0, hfn 2, opLex_lt_iff, lexStrictOrder_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Or.inl (by norm_num [rows])
  rcases hcomb with heq | ⟨hlt20, _⟩
  · exact hlt01.ne heq
  · exact (hlt02.trans hlt20).false

theorem not_isPolymorphism_opLl_relJ : ¬IsPolymorphism opLl relJ :=
  fun h => not_isPolymorphism_opLex_relJ
    (isTemporalRelation_relJ.isPolymorphism_of_mem_localClosure h opLex_mem_localClosure_opLl)

theorem not_isPolymorphism_dualOp_opLl_relJ : ¬IsPolymorphism (dualOp opLl) relJ :=
  fun h => not_isPolymorphism_opLex_relJ
    (isTemporalRelation_relJ.isPolymorphism_of_mem_localClosure h
      opLex_mem_localClosure_dualOp_opLl)

end RelJProperties

end PaperLib.Temporal
