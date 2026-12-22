module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.Algebra.Lie.LowerCentralSeries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Nilpotent Lie Algebra Generation, Nilindex, Grading Maps, and Exponential Derivations

This module develops structural, generation, grading, and automorphism APIs for nilpotent Lie
algebras over commutative rings and fields under standard Lean axioms:

1. **Lower central series bracket inclusions (`namespace LieModule`)**:
   the submultiplicative filtration law
   `⁅lowerCentralSeries R L L a, lowerCentralSeries R L L b⁆ ≤ lowerCentralSeries R L L (a + b + 1)`
   (specialized from `TauCeti.lie_lowerCentralSeries_le`) and centrality of the penultimate
   nonzero term `lowerCentralSeries_le_center_of_succ_eq_bot`.
2. **Index of nilpotency (`namespace LieAlgebra`)**:
   the nilpotency index `LieAlgebra.nilindex R L` (the least `p ≥ 1` with
   `lowerCentralSeries R L L (p - 1) = ⊥`, or `0` when `L` is not nilpotent), with its complete
   characterization API (`nilindex_eq_zero_iff_not_isNilpotent`, `one_le_nilindex_iff_isNilpotent`,
   `isNilpotent_of_one_le_nilindex`, `lowerCentralSeries_nilindex_sub_one_eq_bot`,
   `lowerCentralSeries_ne_bot_of_lt_nilindex_sub_one`, `nilindex_eq_iff`,
   `nilindex_eq_three_iff`).
3. **Abelianization generation for nilpotent and two-generated Lie algebras
   (`namespace LieSubalgebra`)**:
   the Frattini lifting theorem `lieSpan_eq_top_of_sup_lowerCentralSeries_one_eq_top` showing that
   generators modulo `[L, L]` generate any nilpotent Lie algebra, the derived ideal decomposition
   `lowerCentralSeries_one_eq_span_bracket_sup_of_two_generated` for two-generated Lie algebras,
   and linear independence of generating pairs when `3 ≤ LieAlgebra.nilindex K L`
   (`linearIndependent_pair_of_two_generated_of_three_le_nilindex`).
4. **Grading derivations and automorphisms on `2`-step nilpotent Lie algebras
   (`namespace LieAlgebra`)**:
   for any complement `V` to `[L, L]` when `lowerCentralSeries R L L 2 = ⊥`, the degree-weight
   derivation `twoStepGradingDeriv` (acting as `c • ·` on `V` and `(2 * c) • ·` on `[L, L]`) and
   degree-weight automorphism `twoStepGradingAut` (acting as `ε • ·` on `V` and `ε ^ 2 • ·` on
   `[L, L]`).
5. **Truncated exponential automorphisms of nilpotent derivations (`namespace LieDerivation`)**:
   over a field `K` of characteristic zero, the truncated exponential `expNilpotent D q hnilp`
   of a nilpotent Lie derivation `D` (`D ^ q = 0`) as a Lie algebra automorphism with inverse
   `expNilpotent (-D) q`.

## Main declarations

* `LieModule.lowerCentralSeries_bracket_le`,
  `LieModule.lowerCentralSeries_le_center_of_succ_eq_bot`:
  lower central series bracket compatibility and centrality of the last term before `⊥`.
* `LieAlgebra.nilindex`, `LieAlgebra.nilindex_def`,
  `LieAlgebra.nilindex_eq_zero_iff_not_isNilpotent`, `LieAlgebra.one_le_nilindex_iff_isNilpotent`,
  `LieAlgebra.isNilpotent_of_one_le_nilindex`,
  `LieAlgebra.lowerCentralSeries_nilindex_sub_one_eq_bot`,
  `LieAlgebra.lowerCentralSeries_ne_bot_of_lt_nilindex_sub_one`, `LieAlgebra.nilindex_eq_iff`,
  `LieAlgebra.nilindex_eq_three_iff`: index of nilpotency and exact characterizations.
* `LieSubalgebra.lieSpan_eq_top_of_sup_lowerCentralSeries_one_eq_top`,
  `LieSubalgebra.lowerCentralSeries_one_eq_span_bracket_sup_of_two_generated`,
  `LieSubalgebra.linearIndependent_pair_of_two_generated_of_three_le_nilindex`:
  generation of nilpotent Lie algebras modulo `[L, L]` and properties of two-generated algebras.
* `LieAlgebra.twoStepGradingDeriv`, `LieAlgebra.twoStepGradingDeriv_def`,
  `LieAlgebra.twoStepGradingDeriv_apply_of_mem_compl`,
  `LieAlgebra.twoStepGradingDeriv_apply_of_mem_lowerCentralSeries`,
  `LieAlgebra.twoStepGradingAut`, `LieAlgebra.twoStepGradingAut_def`,
  `LieAlgebra.twoStepGradingAut_apply_of_mem_compl`,
  `LieAlgebra.twoStepGradingAut_apply_of_mem_lowerCentralSeries`,
  `LieAlgebra.twoStepGradingAut_symm`, `LieAlgebra.twoStepGradingAut_symm_apply_of_mem_compl`,
  `LieAlgebra.twoStepGradingAut_symm_apply_of_mem_lowerCentralSeries`:
  canonical grading derivations and automorphisms for `2`-step nilpotent Lie algebras.
* `LieDerivation.expNilpotent`, `LieDerivation.expNilpotent_def`,
  `LieDerivation.expNilpotent_apply`, `LieDerivation.expNilpotent_symm`,
  `LieDerivation.expNilpotent_symm_apply`:
  truncated exponential automorphism of a nilpotent Lie derivation in characteristic zero.

## References

* Abror Khudoyberdiyev, Doston Jumaniyozov, *Local derivations and automorphisms of nilpotent
  Lie algebras*, arXiv:2405.04209 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace LieModule

section LowerCentralSeriesBracket

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The bracket of the `a`-th and `b`-th terms of the lower central series of a Lie algebra `L`
is contained in the `(a + b + 1)`-st term. -/
theorem lowerCentralSeries_bracket_le (a b : ℕ) :
    ⁅lowerCentralSeries R L L a, lowerCentralSeries R L L b⁆ ≤
      lowerCentralSeries R L L (a + b + 1) :=
  TauCeti.lie_lowerCentralSeries_le L a b

/-- If `lowerCentralSeries R L L (k + 1) = ⊥`, then `lowerCentralSeries R L L k` lies in the
center of `L`. -/
theorem lowerCentralSeries_le_center_of_succ_eq_bot {k : ℕ}
    (h : lowerCentralSeries R L L (k + 1) = ⊥) :
    lowerCentralSeries R L L k ≤ LieAlgebra.center R L := by
  intro x hx y
  have hyx : ⁅y, x⁆ ∈ lowerCentralSeries R L L (k + 1) := by
    rw [lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hx
  rw [h, LieSubmodule.mem_bot] at hyx
  exact hyx

end LowerCentralSeriesBracket

end LieModule

namespace LieAlgebra

section Nilindex

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

private noncomputable def findNilindex
    (h : ∃ p : ℕ, 1 ≤ p ∧ LieModule.lowerCentralSeries R L L (p - 1) = ⊥) : ℕ :=
  @Nat.find _ (fun _ ↦ Classical.propDecidable _) h

private lemma findNilindex_spec
    (h : ∃ p : ℕ, 1 ≤ p ∧ LieModule.lowerCentralSeries R L L (p - 1) = ⊥) :
    1 ≤ findNilindex R L h ∧ LieModule.lowerCentralSeries R L L (findNilindex R L h - 1) = ⊥ :=
  @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) h

private lemma findNilindex_min'
    (h : ∃ p : ℕ, 1 ≤ p ∧ LieModule.lowerCentralSeries R L L (p - 1) = ⊥)
    {m : ℕ} (hm : 1 ≤ m ∧ LieModule.lowerCentralSeries R L L (m - 1) = ⊥) :
    findNilindex R L h ≤ m :=
  @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) h m hm

private lemma findNilindex_min
    (h : ∃ p : ℕ, 1 ≤ p ∧ LieModule.lowerCentralSeries R L L (p - 1) = ⊥)
    {m : ℕ} (hm : m < findNilindex R L h) :
    ¬ (1 ≤ m ∧ LieModule.lowerCentralSeries R L L (m - 1) = ⊥) :=
  @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) h m hm

/-- The index of nilpotency (`nilindex`) of a Lie algebra `L` over `R`: the least integer `p ≥ 1`
such that `lowerCentralSeries R L L (p - 1) = ⊥`, or `0` if `L` is not nilpotent. -/
noncomputable def nilindex : ℕ :=
  @dite _ (∃ p : ℕ, 1 ≤ p ∧ LieModule.lowerCentralSeries R L L (p - 1) = ⊥)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
    (fun _ ↦ 0)

/-- Unfolding equation for `LieAlgebra.nilindex`. -/
theorem nilindex_def :
    nilindex R L =
      @dite _ (∃ p : ℕ, 1 ≤ p ∧ LieModule.lowerCentralSeries R L L (p - 1) = ⊥)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
        (fun _ ↦ 0) := by
  rfl

variable {R L}

private lemma exists_one_le_lowerCentralSeries_sub_one_eq_bot_iff :
    (∃ p : ℕ, 1 ≤ p ∧ LieModule.lowerCentralSeries R L L (p - 1) = ⊥) ↔
      LieRing.IsNilpotent L := by
  change (∃ p : ℕ, 1 ≤ p ∧ LieModule.lowerCentralSeries R L L (p - 1) = ⊥) ↔
    LieModule.IsNilpotent L L
  rw [LieModule.isNilpotent_iff R L L]
  constructor
  · rintro ⟨p, -, hp⟩
    exact ⟨p - 1, hp⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by omega, by simpa using hk⟩

/-- `LieAlgebra.nilindex R L = 0` if and only if `L` is not nilpotent. -/
theorem nilindex_eq_zero_iff_not_isNilpotent :
    nilindex R L = 0 ↔ ¬ LieRing.IsNilpotent L := by
  rw [nilindex_def]
  split_ifs with h
  · constructor
    · intro h0
      have h1 : 1 ≤ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h :=
        (findNilindex_spec R L h).1
      omega
    · intro hnh
      exact False.elim (hnh (exists_one_le_lowerCentralSeries_sub_one_eq_bot_iff.mp h))
  · exact iff_of_true rfl
      fun hnilp ↦ h (exists_one_le_lowerCentralSeries_sub_one_eq_bot_iff.mpr hnilp)

/-- `1 ≤ LieAlgebra.nilindex R L` if and only if `L` is nilpotent. -/
theorem one_le_nilindex_iff_isNilpotent :
    1 ≤ nilindex R L ↔ LieRing.IsNilpotent L := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, nilindex_eq_zero_iff_not_isNilpotent, not_not]

/-- A Lie algebra with `1 ≤ LieAlgebra.nilindex R L` is nilpotent. -/
theorem isNilpotent_of_one_le_nilindex (h : 1 ≤ nilindex R L) : LieRing.IsNilpotent L :=
  one_le_nilindex_iff_isNilpotent.mp h

/-- For a nilpotent Lie algebra `L`, the `(nilindex R L - 1)`-st term of the lower central series
vanishes. -/
theorem lowerCentralSeries_nilindex_sub_one_eq_bot [LieRing.IsNilpotent L] :
    LieModule.lowerCentralSeries R L L (nilindex R L - 1) = ⊥ := by
  have hex : ∃ p : ℕ, 1 ≤ p ∧ LieModule.lowerCentralSeries R L L (p - 1) = ⊥ :=
    exists_one_le_lowerCentralSeries_sub_one_eq_bot_iff.mpr inferInstance
  rw [nilindex_def]
  split_ifs
  exact (findNilindex_spec R L hex).2

/-- Every term of the lower central series strictly before `nilindex R L - 1` is nonzero. -/
theorem lowerCentralSeries_ne_bot_of_lt_nilindex_sub_one {k : ℕ}
    (hk : k < nilindex R L - 1) :
    LieModule.lowerCentralSeries R L L k ≠ ⊥ := by
  set q := nilindex R L
  have h1 : 1 ≤ nilindex R L := by omega
  have hnilp : LieRing.IsNilpotent L := @isNilpotent_of_one_le_nilindex R L _ _ _ h1
  have hex : ∃ p : ℕ, 1 ≤ p ∧ LieModule.lowerCentralSeries R L L (p - 1) = ⊥ :=
    exists_one_le_lowerCentralSeries_sub_one_eq_bot_iff.mpr hnilp
  have hq : q = findNilindex R L hex := by
    dsimp only [q]
    rw [nilindex_def]
    split_ifs
    rfl
  rw [hq] at hk
  intro hbot
  have hlt : k + 1 < findNilindex R L hex := by omega
  have hmin := findNilindex_min R L hex hlt
  push Not at hmin
  exact hmin (by omega) (by simpa using hbot)

/-- Characterization of `LieAlgebra.nilindex R L = p` for `2 ≤ p`: the `(p - 1)`-st term of the
lower central series is `⊥` while the `(p - 2)`-nd term is nonzero. -/
theorem nilindex_eq_iff {p : ℕ} (hp : 2 ≤ p) :
    nilindex R L = p ↔
      LieModule.lowerCentralSeries R L L (p - 1) = ⊥ ∧
        LieModule.lowerCentralSeries R L L (p - 2) ≠ ⊥ := by
  constructor
  · rintro rfl
    have h1 : 1 ≤ nilindex R L := by omega
    have hnilp : LieRing.IsNilpotent L := @isNilpotent_of_one_le_nilindex R L _ _ _ h1
    exact ⟨lowerCentralSeries_nilindex_sub_one_eq_bot,
      lowerCentralSeries_ne_bot_of_lt_nilindex_sub_one (by omega)⟩
  · rintro ⟨h1, h2⟩
    have hex : ∃ q : ℕ, 1 ≤ q ∧ LieModule.lowerCentralSeries R L L (q - 1) = ⊥ :=
      ⟨p, by omega, h1⟩
    have hqeq : nilindex R L = findNilindex R L hex := by
      rw [nilindex_def]
      split_ifs
      rfl
    have hle : nilindex R L ≤ p := by
      rw [hqeq]
      exact findNilindex_min' R L hex ⟨by omega, h1⟩
    have h1le : 1 ≤ nilindex R L := by
      rw [hqeq]
      exact (findNilindex_spec R L hex).1
    have hnilp : LieRing.IsNilpotent L := @isNilpotent_of_one_le_nilindex R L _ _ _ h1le
    by_contra hne
    have hlt : nilindex R L < p := Nat.lt_of_le_of_ne hle hne
    have hsub : nilindex R L - 1 ≤ p - 2 := by omega
    have hbot : LieModule.lowerCentralSeries R L L (p - 2) ≤ ⊥ := by
      calc
        LieModule.lowerCentralSeries R L L (p - 2)
            ≤ LieModule.lowerCentralSeries R L L (nilindex R L - 1) :=
          LieModule.antitone_lowerCentralSeries R L L hsub
        _ = ⊥ := lowerCentralSeries_nilindex_sub_one_eq_bot
    exact h2 (le_bot_iff.mp hbot)

/-- Characterization of `LieAlgebra.nilindex R L = 3` (`2`-step nilpotent non-abelian Lie
algebras): `lowerCentralSeries R L L 2 = ⊥` and `lowerCentralSeries R L L 1 ≠ ⊥`. -/
theorem nilindex_eq_three_iff :
    nilindex R L = 3 ↔
      LieModule.lowerCentralSeries R L L 2 = ⊥ ∧
        LieModule.lowerCentralSeries R L L 1 ≠ ⊥ :=
  nilindex_eq_iff (by omega)

end Nilindex

end LieAlgebra

namespace LieSubalgebra

section NilpotentGeneration

private lemma lowerCentralSeries_le_lieSpan_sup_succ {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {S : Set L}
    (hS : Submodule.span R S ⊔ (LieModule.lowerCentralSeries R L L 1).toSubmodule = ⊤)
    (k : ℕ) :
    (LieModule.lowerCentralSeries R L L k).toSubmodule ≤
      (lieSpan R L S).toSubmodule ⊔ (LieModule.lowerCentralSeries R L L (k + 1)).toSubmodule := by
  induction k with
  | zero =>
    rw [LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule, zero_add, ← hS]
    exact sup_le_sup_right submodule_span_le_lieSpan _
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨x, -, y, hy, rfl⟩
    have hx : x ∈ Submodule.span R S ⊔ (LieModule.lowerCentralSeries R L L 1).toSubmodule := by
      rw [hS]
      trivial
    rcases Submodule.mem_sup.mp hx with ⟨s₁, hs₁, u₁, hu₁, rfl⟩
    have hy' : y ∈ (lieSpan R L S).toSubmodule ⊔
        (LieModule.lowerCentralSeries R L L (k + 1)).toSubmodule := ih hy
    rcases Submodule.mem_sup.mp hy' with ⟨s₂, hs₂, u₂, hu₂, rfl⟩
    have hu₂k : u₂ ∈ LieModule.lowerCentralSeries R L L k :=
      LieModule.antitone_lowerCentralSeries R L L (Nat.le_succ k) hu₂
    have hs₂k : s₂ ∈ LieModule.lowerCentralSeries R L L k := by
      have hdiff : (s₂ + u₂) - u₂ ∈ LieModule.lowerCentralSeries R L L k := sub_mem hy hu₂k
      simpa using hdiff
    have hexpand : ⁅s₁ + u₁, s₂ + u₂⁆ =
        ⁅s₁, s₂⁆ + ⁅s₁, u₂⁆ + ⁅u₁, s₂⁆ + ⁅u₁, u₂⁆ := by
      simp only [add_lie, lie_add]
      abel
    rw [hexpand]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.mem_sup_left
        ((lieSpan R L S).lie_mem (submodule_span_le_lieSpan hs₁) hs₂)
    · refine Submodule.mem_sup_right ?_
      rw [LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top s₁) hu₂
    · refine Submodule.mem_sup_right ?_
      rw [LieSubmodule.mem_toSubmodule]
      have hbr := LieModule.lowerCentralSeries_bracket_le (R := R) (L := L) 1 k
        (LieSubmodule.lie_mem_lie hu₁ hs₂k)
      have hidx : 1 + k + 1 = k + 1 + 1 := by omega
      rwa [hidx] at hbr
    · refine Submodule.mem_sup_right ?_
      rw [LieSubmodule.mem_toSubmodule]
      have hbr := LieModule.lowerCentralSeries_bracket_le (R := R) (L := L) 1 (k + 1)
        (LieSubmodule.lie_mem_lie hu₁ hu₂)
      exact LieModule.antitone_lowerCentralSeries R L L (by omega) hbr

/-- If `L` is a nilpotent Lie algebra and `S ⊆ L` spans `L` modulo `[L, L]`, then `S` generates `L`
as a Lie subalgebra (`lieSpan K L S = ⊤`). -/
theorem lieSpan_eq_top_of_sup_lowerCentralSeries_one_eq_top {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing.IsNilpotent L] {S : Set L}
    (hS : Submodule.span K S ⊔ (LieModule.lowerCentralSeries K L L 1).toSubmodule = ⊤) :
    lieSpan K L S = ⊤ := by
  have hstep : ∀ k : ℕ,
      (lieSpan K L S).toSubmodule ⊔ (LieModule.lowerCentralSeries K L L k).toSubmodule = ⊤ := by
    intro k
    induction k with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero, LieSubmodule.top_toSubmodule, sup_top_eq]
    | succ k ih =>
      rw [eq_top_iff, ← ih]
      exact sup_le le_sup_left (lowerCentralSeries_le_lieSpan_sup_succ hS k)
  obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent (R := K) (L := L) (M := L)
  have htop : (lieSpan K L S).toSubmodule = ⊤ := by
    have h := hstep n
    rwa [hn, LieSubmodule.bot_toSubmodule, sup_bot_eq] at h
  exact toSubmodule_injective htop

private lemma bracket_mem_span_bracket_sup_of_mem {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {x₁ x₂ : L} {u v : L}
    (hu : u ∈ (R ∙ x₁) ⊔ (R ∙ x₂) ⊔
      ((R ∙ ⁅x₁, x₂⁆) ⊔ (LieModule.lowerCentralSeries R L L 2).toSubmodule))
    (hv : v ∈ (R ∙ x₁) ⊔ (R ∙ x₂) ⊔
      ((R ∙ ⁅x₁, x₂⁆) ⊔ (LieModule.lowerCentralSeries R L L 2).toSubmodule)) :
    ⁅u, v⁆ ∈ (R ∙ ⁅x₁, x₂⁆) ⊔ (LieModule.lowerCentralSeries R L L 2).toSubmodule := by
  set W : Submodule R L := (R ∙ ⁅x₁, x₂⁆) ⊔ (LieModule.lowerCentralSeries R L L 2).toSubmodule
  have hW_le : W ≤ (LieModule.lowerCentralSeries R L L 1).toSubmodule := by
    refine sup_le ?_ (LieModule.antitone_lowerCentralSeries R L L (by omega))
    rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule,
      LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x₁) (LieSubmodule.mem_top x₂)
  rcases Submodule.mem_sup.mp hu with ⟨u₁₂, hu₁₂, w₁, hw₁, rfl⟩
  rcases Submodule.mem_sup.mp hu₁₂ with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu₁ with ⟨a₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu₂ with ⟨a₂, rfl⟩
  rcases Submodule.mem_sup.mp hv with ⟨v₁₂, hv₁₂, w₂, hw₂, rfl⟩
  rcases Submodule.mem_sup.mp hv₁₂ with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv₁ with ⟨b₁, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv₂ with ⟨b₂, rfl⟩
  have hw₁' : w₁ ∈ LieModule.lowerCentralSeries R L L 1 := hW_le hw₁
  have hw₂' : w₂ ∈ LieModule.lowerCentralSeries R L L 1 := hW_le hw₂
  have h12 : ⁅a₁ • x₁ + a₂ • x₂, b₁ • x₁ + b₂ • x₂⁆ ∈ W := by
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero,
      ← lie_skew x₂ x₁, smul_neg, zero_add]
    refine Submodule.add_mem W (Submodule.neg_mem W ?_) ?_
    · refine Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨b₁ * a₂, ?_⟩)
      rw [mul_smul]
    · refine Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨b₂ * a₁, ?_⟩)
      rw [mul_smul]
  have h1w : ⁅a₁ • x₁ + a₂ • x₂, w₂⁆ ∈ W := by
    refine Submodule.mem_sup_right ?_
    rw [LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hw₂'
  have hw2 : ⁅w₁, b₁ • x₁ + b₂ • x₂⁆ ∈ W := by
    rw [← lie_skew]
    refine neg_mem (Submodule.mem_sup_right ?_)
    rw [LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hw₁'
  have hww : ⁅w₁, w₂⁆ ∈ W := by
    refine Submodule.mem_sup_right ?_
    rw [LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top w₁) hw₂'
  have hexpand : ⁅a₁ • x₁ + a₂ • x₂ + w₁, b₁ • x₁ + b₂ • x₂ + w₂⁆ =
      ⁅a₁ • x₁ + a₂ • x₂, b₁ • x₁ + b₂ • x₂⁆ +
        ⁅a₁ • x₁ + a₂ • x₂, w₂⁆ + ⁅w₁, b₁ • x₁ + b₂ • x₂⁆ + ⁅w₁, w₂⁆ := by
    simp only [add_lie, lie_add]
    abel
  rw [hexpand]
  exact add_mem (add_mem (add_mem h12 h1w) hw2) hww

/-- In any Lie algebra generated by two elements `x₁` and `x₂`, the derived ideal `[L, L]`
equals `K ∙ ⁅x₁, x₂⁆ ⊔ lowerCentralSeries K L L 2`. -/
theorem lowerCentralSeries_one_eq_span_bracket_sup_of_two_generated {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] {x₁ x₂ : L}
    (hgen : lieSpan K L ({x₁, x₂} : Set L) = ⊤) :
    (LieModule.lowerCentralSeries K L L 1).toSubmodule =
      (K ∙ ⁅x₁, x₂⁆) ⊔ (LieModule.lowerCentralSeries K L L 2).toSubmodule := by
  set W : Submodule K L := (K ∙ ⁅x₁, x₂⁆) ⊔ (LieModule.lowerCentralSeries K L L 2).toSubmodule
  set H : Submodule K L := (K ∙ x₁) ⊔ (K ∙ x₂) ⊔ W
  have hH_top : H = ⊤ := by
    let Hsub : LieSubalgebra K L :=
      { H with
        lie_mem' := fun hu hv ↦
          Submodule.mem_sup_right (bracket_mem_span_bracket_sup_of_mem hu hv) }
    have hsub : ({x₁, x₂} : Set L) ⊆ Hsub := by
      rintro x (rfl | rfl)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hle : (⊤ : LieSubalgebra K L) ≤ Hsub := by
      rw [← hgen]
      exact lieSpan_le.mpr hsub
    exact top_le_iff.mp hle
  refine le_antisymm ?_ ?_
  · rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.span_le]
    rintro _ ⟨u, -, v, -, rfl⟩
    have hu : u ∈ H := by rw [hH_top]; trivial
    have hv : v ∈ H := by rw [hH_top]; trivial
    exact bracket_mem_span_bracket_sup_of_mem hu hv
  · refine sup_le ?_ (LieModule.antitone_lowerCentralSeries K L L (by omega))
    rw [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule,
      LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x₁) (LieSubmodule.mem_top x₂)

/-- If a Lie algebra `L` over a field `K` is generated by `{x₁, x₂}` and has
`3 ≤ LieAlgebra.nilindex K L`, then `x₁` and `x₂` are linearly independent and
`⁅x₁, x₂⁆ ∉ lowerCentralSeries K L L 2`. -/
theorem linearIndependent_pair_of_two_generated_of_three_le_nilindex {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] {x₁ x₂ : L}
    (hgen : lieSpan K L ({x₁, x₂} : Set L) = ⊤)
    (hp : 3 ≤ LieAlgebra.nilindex K L) :
    LinearIndependent K ![x₁, x₂] ∧ ⁅x₁, x₂⁆ ∉ LieModule.lowerCentralSeries K L L 2 := by
  set q := LieAlgebra.nilindex K L
  have h1 : 1 ≤ LieAlgebra.nilindex K L := by omega
  have hnilp : LieRing.IsNilpotent L := LieAlgebra.isNilpotent_of_one_le_nilindex h1
  have hlt1 : 1 < LieAlgebra.nilindex K L - 1 := by omega
  have hlcs1_ne : LieModule.lowerCentralSeries K L L 1 ≠ ⊥ :=
    LieAlgebra.lowerCentralSeries_ne_bot_of_lt_nilindex_sub_one hlt1
  have hnotmem : ⁅x₁, x₂⁆ ∉ LieModule.lowerCentralSeries K L L 2 := by
    intro hmem
    have heq12 : LieModule.lowerCentralSeries K L L 1 = LieModule.lowerCentralSeries K L L 2 := by
      apply LieSubmodule.toSubmodule_injective
      rw [lowerCentralSeries_one_eq_span_bracket_sup_of_two_generated hgen, sup_eq_right]
      rwa [Submodule.span_singleton_le_iff_mem, LieSubmodule.mem_toSubmodule]
    have hconst : ∀ k : ℕ,
        LieModule.lowerCentralSeries K L L (k + 1) = LieModule.lowerCentralSeries K L L 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [LieModule.lowerCentralSeries_succ, ih, ← LieModule.lowerCentralSeries_succ, ← heq12]
    obtain ⟨n, hn⟩ := LieModule.IsNilpotent.nilpotent (R := K) (L := L) (M := L)
    cases n with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero] at hn
      exact hlcs1_ne (le_bot_iff.mp (hn ▸ le_top))
    | succ k =>
      rw [hconst k] at hn
      exact hlcs1_ne hn
  refine ⟨?_, hnotmem⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  have hg0 : g 0 = 0 := by
    by_contra ha
    have hx1 : x₁ = (-((g 0)⁻¹ * g 1)) • x₂ := by
      have h1 : g 0 • x₁ = -(g 1 • x₂) := eq_neg_of_add_eq_zero_left hg
      calc
        x₁ = (g 0)⁻¹ • (g 0 • x₁) := by rw [inv_smul_smul₀ ha]
        _ = (g 0)⁻¹ • (-(g 1 • x₂)) := by rw [h1]
        _ = (-((g 0)⁻¹ * g 1)) • x₂ := by rw [smul_neg, ← mul_smul, neg_smul]
    have hbr : ⁅x₁, x₂⁆ = 0 := by
      rw [hx1, smul_lie, lie_self, smul_zero]
    exact hnotmem (hbr ▸ zero_mem _)
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_smul, zero_add] at hg
    exact (smul_eq_zero.mp hg).resolve_right fun hx2 ↦ by
      have hbr : ⁅x₁, x₂⁆ = 0 := by rw [hx2, lie_zero]
      exact hnotmem (hbr ▸ zero_mem _)
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

end NilpotentGeneration

end LieSubalgebra

namespace LieAlgebra

section TwoStepGrading

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private lemma bracket_eq_zero_of_mem_lowerCentralSeries_one {w : L}
    (hw : w ∈ LieModule.lowerCentralSeries R L L 1)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥) (x : L) :
    ⁅x, w⁆ = 0 := by
  have hmem : ⁅x, w⁆ ∈ LieModule.lowerCentralSeries R L L 2 := by
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hw
  rwa [h2, LieSubmodule.mem_bot] at hmem

private lemma bracket_eq_zero_of_mem_lowerCentralSeries_one_left {w : L}
    (hw : w ∈ LieModule.lowerCentralSeries R L L 1)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥) (x : L) :
    ⁅w, x⁆ = 0 := by
  rw [← lie_skew, bracket_eq_zero_of_mem_lowerCentralSeries_one hw h2 x, neg_zero]

private noncomputable def twoStepGradingLinearMap (a b : R) (V : Submodule R L)
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule) :
    L →ₗ[R] L :=
  let W := (LieModule.lowerCentralSeries R L L 1).toSubmodule
  let e := V.prodEquivOfIsCompl W hV
  e.toLinearMap ∘ₗ
    (LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id)) ∘ₗ e.symm.toLinearMap

private lemma twoStepGradingLinearMap_apply_left (a b : R) {V : Submodule R L}
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    {v : L} (hv : v ∈ V) :
    twoStepGradingLinearMap a b V hV v = a • v := by
  dsimp only [twoStepGradingLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change (V.prodEquivOfIsCompl _ hV)
    (LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id)
      ((V.prodEquivOfIsCompl _ hV).symm (⟨v, hv⟩ : V))) = a • v
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left, LinearMap.prodMap_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply,
    smul_zero, Submodule.coe_prodEquivOfIsCompl']
  simp

private lemma twoStepGradingLinearMap_apply_right (a b : R) {V : Submodule R L}
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    {w : L} (hw : w ∈ LieModule.lowerCentralSeries R L L 1) :
    twoStepGradingLinearMap a b V hV w = b • w := by
  let W := (LieModule.lowerCentralSeries R L L 1).toSubmodule
  have hw' : w ∈ W := hw
  dsimp only [twoStepGradingLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change (V.prodEquivOfIsCompl W hV)
    (LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id)
      ((V.prodEquivOfIsCompl W hV).symm (⟨w, hw'⟩ : W))) = b • w
  rw [Submodule.prodEquivOfIsCompl_symm_apply_right, LinearMap.prodMap_apply,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply,
    smul_zero, Submodule.coe_prodEquivOfIsCompl']
  simp

private lemma exists_decomp_of_isCompl {V : Submodule R L}
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule) (x : L) :
    ∃ v ∈ V, ∃ w ∈ LieModule.lowerCentralSeries R L L 1, x = v + w := by
  have hx : x ∈ V ⊔ (LieModule.lowerCentralSeries R L L 1).toSubmodule := by
    rw [hV.sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩
  exact ⟨v, hv, w, hw, rfl⟩

/-- The canonical grading Lie derivation on a `2`-step nilpotent Lie algebra (`LCS 2 = ⊥`)
associated with a complement `V` to `[L, L]`, acting as `c • v` on `v ∈ V` and `(2 * c) • w` on
`w ∈ [L, L]`. -/
noncomputable def twoStepGradingDeriv (c : R) (V : Submodule R L)
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥) :
    LieDerivation R L L where
  toLinearMap := twoStepGradingLinearMap c (2 * c) V hV
  leibniz' x y := by
    obtain ⟨v₁, hv₁, w₁, hw₁, rfl⟩ := exists_decomp_of_isCompl hV x
    obtain ⟨v₂, hv₂, w₂, hw₂, rfl⟩ := exists_decomp_of_isCompl hV y
    have hbr_xy : ⁅v₁ + w₁, v₂ + w₂⁆ = ⁅v₁, v₂⁆ := by
      rw [add_lie, lie_add, lie_add,
        bracket_eq_zero_of_mem_lowerCentralSeries_one hw₂ h2 v₁,
        bracket_eq_zero_of_mem_lowerCentralSeries_one_left hw₁ h2 v₂,
        bracket_eq_zero_of_mem_lowerCentralSeries_one hw₂ h2 w₁,
        add_zero, add_zero, add_zero]
    have hbr_mem : ⁅v₁, v₂⁆ ∈ LieModule.lowerCentralSeries R L L 1 := by
      rw [LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v₁) (LieSubmodule.mem_top v₂)
    have hdx : twoStepGradingLinearMap c (2 * c) V hV (v₁ + w₁) = c • v₁ + (2 * c) • w₁ := by
      rw [map_add, twoStepGradingLinearMap_apply_left _ _ hV hv₁,
        twoStepGradingLinearMap_apply_right _ _ hV hw₁]
    have hdy : twoStepGradingLinearMap c (2 * c) V hV (v₂ + w₂) = c • v₂ + (2 * c) • w₂ := by
      rw [map_add, twoStepGradingLinearMap_apply_left _ _ hV hv₂,
        twoStepGradingLinearMap_apply_right _ _ hV hw₂]
    rw [hbr_xy, twoStepGradingLinearMap_apply_right _ _ hV hbr_mem, hdx, hdy,
      add_lie, lie_add, lie_add,
      bracket_eq_zero_of_mem_lowerCentralSeries_one (Submodule.smul_mem _ _ hw₂) h2 v₁,
      bracket_eq_zero_of_mem_lowerCentralSeries_one_left hw₁ h2 (c • v₂),
      bracket_eq_zero_of_mem_lowerCentralSeries_one (Submodule.smul_mem _ _ hw₂) h2 w₁,
      add_lie, lie_add, lie_add,
      bracket_eq_zero_of_mem_lowerCentralSeries_one (Submodule.smul_mem _ _ hw₁) h2 v₂,
      bracket_eq_zero_of_mem_lowerCentralSeries_one_left hw₂ h2 (c • v₁),
      bracket_eq_zero_of_mem_lowerCentralSeries_one (Submodule.smul_mem _ _ hw₁) h2 w₂]
    simp only [add_zero, lie_smul, ← lie_skew v₂ v₁, smul_neg, sub_neg_eq_add]
    rw [two_mul, add_smul]

/-- Unfolding equation for `LieAlgebra.twoStepGradingDeriv`. -/
theorem twoStepGradingDeriv_def (c : R) (V : Submodule R L)
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥) :
    (twoStepGradingDeriv c V hV h2 : L →ₗ[R] L) =
      let W := (LieModule.lowerCentralSeries R L L 1).toSubmodule
      let e := V.prodEquivOfIsCompl W hV
      e.toLinearMap ∘ₗ
        (LinearMap.prodMap (c • LinearMap.id) ((2 * c) • LinearMap.id)) ∘ₗ e.symm.toLinearMap := by
  ext x
  rfl

/-- `twoStepGradingDeriv` scales elements of the complementary subspace `V` by `c`. -/
@[simp, grind =]
theorem twoStepGradingDeriv_apply_of_mem_compl (c : R) {V : Submodule R L}
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥) {v : L} (hv : v ∈ V) :
    twoStepGradingDeriv c V hV h2 v = c • v :=
  twoStepGradingLinearMap_apply_left c (2 * c) hV hv

/-- `twoStepGradingDeriv` scales elements of `[L, L]` by `2 * c`. -/
theorem twoStepGradingDeriv_apply_of_mem_lowerCentralSeries (c : R) {V : Submodule R L}
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥)
    {w : L} (hw : w ∈ LieModule.lowerCentralSeries R L L 1) :
    twoStepGradingDeriv c V hV h2 w = (2 * c) • w :=
  twoStepGradingLinearMap_apply_right c (2 * c) hV hw

/-- The canonical grading Lie automorphism on a `2`-step nilpotent Lie algebra (`LCS 2 = ⊥`)
associated with a unit `ε : Rˣ` and a complement `V` to `[L, L]`, acting as `(ε : R) • v` on
`v ∈ V` and `((ε : R) ^ 2) • w` on `w ∈ [L, L]`. -/
noncomputable def twoStepGradingAut (ε : Rˣ) (V : Submodule R L)
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥) :
    L ≃ₗ⁅R⁆ L :=
  let W := (LieModule.lowerCentralSeries R L L 1).toSubmodule
  let e := V.prodEquivOfIsCompl W hV
  let lin : L ≃ₗ[R] L :=
    e.symm.trans (((LinearEquiv.smulOfUnit ε).prodCongr (LinearEquiv.smulOfUnit (ε ^ 2))).trans e)
  { lin with
    map_lie' := fun {x y} ↦ by
      change lin ⁅x, y⁆ = ⁅lin x, lin y⁆
      have hlin_left : ∀ {v : L}, v ∈ V → lin v = (ε : R) • v := by
        intro v hv
        change e ((LinearEquiv.smulOfUnit ε).prodCongr (LinearEquiv.smulOfUnit (ε ^ 2))
          (e.symm (⟨v, hv⟩ : V))) = (ε : R) • v
        rw [Submodule.prodEquivOfIsCompl_symm_apply_left, LinearEquiv.prodCongr_apply,
          Submodule.coe_prodEquivOfIsCompl']
        simp only [map_zero, ZeroMemClass.coe_zero, add_zero]
        rfl
      have hlin_right : ∀ {w : L}, w ∈ LieModule.lowerCentralSeries R L L 1 →
          lin w = ((ε : R) ^ 2) • w := by
        intro w hw
        have hw' : w ∈ W := hw
        change e ((LinearEquiv.smulOfUnit ε).prodCongr (LinearEquiv.smulOfUnit (ε ^ 2))
          (e.symm (⟨w, hw'⟩ : W))) = ((ε : R) ^ 2) • w
        rw [Submodule.prodEquivOfIsCompl_symm_apply_right, LinearEquiv.prodCongr_apply,
          Submodule.coe_prodEquivOfIsCompl']
        simp only [map_zero, ZeroMemClass.coe_zero, zero_add]
        rfl
      obtain ⟨v₁, hv₁, w₁, hw₁, rfl⟩ := exists_decomp_of_isCompl hV x
      obtain ⟨v₂, hv₂, w₂, hw₂, rfl⟩ := exists_decomp_of_isCompl hV y
      have hbr_xy : ⁅v₁ + w₁, v₂ + w₂⁆ = ⁅v₁, v₂⁆ := by
        rw [add_lie, lie_add, lie_add,
          bracket_eq_zero_of_mem_lowerCentralSeries_one hw₂ h2 v₁,
          bracket_eq_zero_of_mem_lowerCentralSeries_one_left hw₁ h2 v₂,
          bracket_eq_zero_of_mem_lowerCentralSeries_one hw₂ h2 w₁,
          add_zero, add_zero, add_zero]
      have hbr_mem : ⁅v₁, v₂⁆ ∈ LieModule.lowerCentralSeries R L L 1 := by
        rw [LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top v₁) (LieSubmodule.mem_top v₂)
      rw [hbr_xy, hlin_right hbr_mem, map_add, map_add, hlin_left hv₁, hlin_right hw₁,
        hlin_left hv₂, hlin_right hw₂, add_lie, lie_add, lie_add,
        bracket_eq_zero_of_mem_lowerCentralSeries_one (Submodule.smul_mem _ _ hw₂) h2 _,
        bracket_eq_zero_of_mem_lowerCentralSeries_one_left (Submodule.smul_mem _ _ hw₁) h2 _,
        bracket_eq_zero_of_mem_lowerCentralSeries_one (Submodule.smul_mem _ _ hw₂) h2 _,
        add_zero, add_zero, add_zero, smul_lie, lie_smul, ← mul_smul, sq] }

/-- Unfolding equation for `LieAlgebra.twoStepGradingAut`. -/
theorem twoStepGradingAut_def (ε : Rˣ) (V : Submodule R L)
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥) :
    (twoStepGradingAut ε V hV h2 : L ≃ₗ[R] L) =
      let W := (LieModule.lowerCentralSeries R L L 1).toSubmodule
      let e := V.prodEquivOfIsCompl W hV
      e.symm.trans
        (((LinearEquiv.smulOfUnit ε).prodCongr (LinearEquiv.smulOfUnit (ε ^ 2))).trans e) := by
  ext x
  rfl

/-- `twoStepGradingAut` scales elements of the complementary subspace `V` by `(ε : R)`. -/
@[simp, grind =]
theorem twoStepGradingAut_apply_of_mem_compl (ε : Rˣ) {V : Submodule R L}
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥) {v : L} (hv : v ∈ V) :
    twoStepGradingAut ε V hV h2 v = (ε : R) • v := by
  let W := (LieModule.lowerCentralSeries R L L 1).toSubmodule
  change (V.prodEquivOfIsCompl W hV)
    ((LinearEquiv.smulOfUnit ε).prodCongr (LinearEquiv.smulOfUnit (ε ^ 2))
      ((V.prodEquivOfIsCompl W hV).symm (⟨v, hv⟩ : V))) = (ε : R) • v
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left, LinearEquiv.prodCongr_apply,
    Submodule.coe_prodEquivOfIsCompl']
  simp only [map_zero, ZeroMemClass.coe_zero, add_zero]
  rfl

/-- `twoStepGradingAut` scales elements of `[L, L]` by `(ε : R) ^ 2`. -/
theorem twoStepGradingAut_apply_of_mem_lowerCentralSeries (ε : Rˣ) {V : Submodule R L}
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥)
    {w : L} (hw : w ∈ LieModule.lowerCentralSeries R L L 1) :
    twoStepGradingAut ε V hV h2 w = ((ε : R) ^ 2) • w := by
  let W := (LieModule.lowerCentralSeries R L L 1).toSubmodule
  have hw' : w ∈ W := hw
  change (V.prodEquivOfIsCompl W hV)
    ((LinearEquiv.smulOfUnit ε).prodCongr (LinearEquiv.smulOfUnit (ε ^ 2))
      ((V.prodEquivOfIsCompl W hV).symm (⟨w, hw'⟩ : W))) = ((ε : R) ^ 2) • w
  rw [Submodule.prodEquivOfIsCompl_symm_apply_right, LinearEquiv.prodCongr_apply,
    Submodule.coe_prodEquivOfIsCompl']
  simp only [map_zero, ZeroMemClass.coe_zero, zero_add]
  rfl

/-- `(twoStepGradingAut ε).symm` scales elements of the complementary subspace `V` by `ε⁻¹`. -/
@[simp, grind =]
theorem twoStepGradingAut_symm_apply_of_mem_compl (ε : Rˣ) {V : Submodule R L}
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥) {v : L} (hv : v ∈ V) :
    (twoStepGradingAut ε V hV h2).symm v = ((ε⁻¹ : Rˣ) : R) • v := by
  apply (twoStepGradingAut ε V hV h2).injective
  change (twoStepGradingAut ε V hV h2) ((twoStepGradingAut ε V hV h2).symm v) =
    (twoStepGradingAut ε V hV h2) (((ε⁻¹ : Rˣ) : R) • v)
  rw [LieEquiv.apply_symm_apply,
    twoStepGradingAut_apply_of_mem_compl ε hV h2 (Submodule.smul_mem _ _ hv),
    ← mul_smul, Units.mul_inv, one_smul]

/-- `(twoStepGradingAut ε).symm` scales elements of `[L, L]` by `(ε⁻¹ : R) ^ 2`. -/
theorem twoStepGradingAut_symm_apply_of_mem_lowerCentralSeries (ε : Rˣ) {V : Submodule R L}
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥)
    {w : L} (hw : w ∈ LieModule.lowerCentralSeries R L L 1) :
    (twoStepGradingAut ε V hV h2).symm w = (((ε⁻¹ : Rˣ) : R) ^ 2) • w := by
  apply (twoStepGradingAut ε V hV h2).injective
  change (twoStepGradingAut ε V hV h2) ((twoStepGradingAut ε V hV h2).symm w) =
    (twoStepGradingAut ε V hV h2) ((((ε⁻¹ : Rˣ) : R) ^ 2) • w)
  rw [LieEquiv.apply_symm_apply,
    twoStepGradingAut_apply_of_mem_lowerCentralSeries ε hV h2 (Submodule.smul_mem _ _ hw),
    ← mul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]

/-- The inverse of `twoStepGradingAut ε` is `twoStepGradingAut ε⁻¹`. -/
theorem twoStepGradingAut_symm (ε : Rˣ) (V : Submodule R L)
    (hV : IsCompl V (LieModule.lowerCentralSeries R L L 1).toSubmodule)
    (h2 : LieModule.lowerCentralSeries R L L 2 = ⊥) :
    (twoStepGradingAut ε V hV h2).symm = twoStepGradingAut ε⁻¹ V hV h2 := by
  ext x
  obtain ⟨v, hv, w, hw, rfl⟩ := exists_decomp_of_isCompl hV x
  rw [map_add, map_add,
    twoStepGradingAut_symm_apply_of_mem_compl ε hV h2 hv,
    twoStepGradingAut_symm_apply_of_mem_lowerCentralSeries ε hV h2 hw,
    twoStepGradingAut_apply_of_mem_compl ε⁻¹ hV h2 hv,
    twoStepGradingAut_apply_of_mem_lowerCentralSeries ε⁻¹ hV h2 hw]

end TwoStepGrading

end LieAlgebra

namespace LieDerivation

section ExpNilpotent

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

private noncomputable def expEnd (D : LieDerivation K L L) (q : ℕ) : Module.End K L :=
  ∑ k ∈ Finset.range q, ((Nat.factorial k : K)⁻¹) • (D : Module.End K L) ^ k

omit [CharZero K] in
private lemma pow_eq_zero_of_ge {f : Module.End K L} {q k : ℕ} (hq : f ^ q = 0) (hk : q ≤ k) :
    f ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, hq, zero_mul]

omit [CharZero K] in
private lemma end_pow_apply_eq_iterate (D : LieDerivation K L L) (k : ℕ) (x : L) :
    ((D : Module.End K L) ^ k) x = D^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change (D : Module.End K L) (((D : Module.End K L) ^ k) x) = D^[k + 1] x
    rw [ih, Function.iterate_succ_apply']
    rfl

omit [CharZero K] in
private lemma neg_coe_pow_eq_zero (D : LieDerivation K L L) (q : ℕ)
    (hnilp : (D : Module.End K L) ^ q = 0) :
    ((-D : LieDerivation K L L) : Module.End K L) ^ q = 0 := by
  have hneg : ((-D : LieDerivation K L L) : Module.End K L) = -(D : Module.End K L) := by
    ext x
    rfl
  rw [hneg, neg_pow, hnilp, mul_zero]

private lemma inv_factorial_mul_choose (m r : ℕ) (hr : r ≤ m) :
    ((m.factorial : K)⁻¹) * (m.choose r : K) =
      ((r.factorial : K)⁻¹) * (((m - r).factorial : K)⁻¹) := by
  have hfac : m.choose r * r.factorial * (m - r).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hr
  have hm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hr0 : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hmr0 : ((m - r).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - r))
  field_simp
  exact_mod_cast hfac

private lemma expEnd_mul_neg (D : LieDerivation K L L) (q : ℕ)
    (hnilp : (D : Module.End K L) ^ q = 0) :
    expEnd D q * expEnd (-D) q = 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · have h1 : (1 : Module.End K L) = 0 := by simpa using hnilp
    rw [h1]
    simp [expEnd]
  · set f : Module.End K L := (D : Module.End K L)
    have hneg : ((-D : LieDerivation K L L) : Module.End K L) = -f := by
      ext x
      rfl
    have hprod : expEnd D q * expEnd (-D) q =
        ∑ ij ∈ Finset.range q ×ˢ Finset.range q,
          (((ij.1.factorial : K)⁻¹) * ((ij.2.factorial : K)⁻¹) * (-1 : K) ^ ij.2) •
            f ^ (ij.1 + ij.2) := by
      simp only [expEnd, hneg]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← neg_one_smul K f, smul_pow,
        Algebra.mul_smul_comm, smul_smul, smul_smul, ← pow_add, mul_assoc]
    rw [hprod]
    have hsum_anti :
        (∑ ij ∈ Finset.range q ×ˢ Finset.range q,
          (((ij.1.factorial : K)⁻¹) * ((ij.2.factorial : K)⁻¹) * (-1 : K) ^ ij.2) •
            f ^ (ij.1 + ij.2)) =
        ∑ m ∈ Finset.range q, ∑ ij ∈ Finset.antidiagonal m,
          (((ij.1.factorial : K)⁻¹) * ((ij.2.factorial : K)⁻¹) * (-1 : K) ^ ij.2) •
            f ^ (ij.1 + ij.2) := by
      symm
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_subset ?_ ?_
        · intro ij hij
          rcases Finset.mem_biUnion.mp hij with ⟨m, hm, hijm⟩
          rw [Finset.mem_antidiagonal] at hijm
          rw [Finset.mem_range] at hm
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          omega
        · intro ij _ hnotmem
          have hge : q ≤ ij.1 + ij.2 := by
            by_contra hlt
            push Not at hlt
            apply hnotmem
            exact Finset.mem_biUnion.mpr
              ⟨ij.1 + ij.2, Finset.mem_range.mpr hlt, Finset.mem_antidiagonal.mpr rfl⟩
          rw [pow_eq_zero_of_ge hnilp hge, smul_zero]
      · intro m₁ _ m₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro ij hij₁ hij₂
        rw [Finset.mem_antidiagonal] at hij₁ hij₂
        exact hne (hij₁.symm.trans hij₂)
    rw [hsum_anti]
    have hinner : ∀ m ∈ Finset.range q,
        (∑ ij ∈ Finset.antidiagonal m,
          (((ij.1.factorial : K)⁻¹) * ((ij.2.factorial : K)⁻¹) * (-1 : K) ^ ij.2) •
            f ^ (ij.1 + ij.2)) =
        if m = 0 then (1 : Module.End K L) else 0 := by
      intro m _
      have hrewrite :
          (∑ ij ∈ Finset.antidiagonal m,
            (((ij.1.factorial : K)⁻¹) * ((ij.2.factorial : K)⁻¹) * (-1 : K) ^ ij.2) •
              f ^ (ij.1 + ij.2)) =
          (∑ r ∈ Finset.range (m + 1), (m.choose r : K) * (-1 : K) ^ (m - r)) •
            (((m.factorial : K)⁻¹) • f ^ m) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ (((i.factorial : K)⁻¹) * ((j.factorial : K)⁻¹) * (-1 : K) ^ j) •
            f ^ (i + j)) m, Finset.sum_smul]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Nat.add_sub_cancel' hrm, smul_smul, ← inv_factorial_mul_choose (K := K) m r hrm]
        congr 1
        ring
      rw [hrewrite]
      have hbin : (∑ r ∈ Finset.range (m + 1), (m.choose r : K) * (-1 : K) ^ (m - r)) =
          (1 + (-1 : K)) ^ m := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [one_pow, one_mul, mul_comm]
      rw [hbin, add_neg_cancel]
      rcases m with _ | m
      · simp
      · simp [zero_pow (Nat.succ_ne_zero m)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range q) 0]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hqpos) h

private lemma expEnd_map_lie (D : LieDerivation K L L) (q : ℕ)
    (hnilp : (D : Module.End K L) ^ q = 0) (x y : L) :
    expEnd D q ⁅x, y⁆ = ⁅expEnd D q x, expEnd D q y⁆ := by
  set f : Module.End K L := (D : Module.End K L)
  have hlhs : expEnd D q ⁅x, y⁆ =
      ∑ m ∈ Finset.range (2 * q), ((m.factorial : K)⁻¹) • D^[m] ⁅x, y⁆ := by
    simp only [expEnd, LinearMap.sum_apply, LinearMap.smul_apply, end_pow_apply_eq_iterate]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnotmem ↦ ?_
    have hge : q ≤ m := by
      rw [Finset.mem_range] at hnotmem
      omega
    rw [← end_pow_apply_eq_iterate, pow_eq_zero_of_ge hnilp hge, LinearMap.zero_apply, smul_zero]
  have hlhs_expand :
      (∑ m ∈ Finset.range (2 * q), ((m.factorial : K)⁻¹) • D^[m] ⁅x, y⁆) =
      ∑ m ∈ Finset.range (2 * q), ∑ ij ∈ Finset.antidiagonal m,
        (((ij.1.factorial : K)⁻¹) * ((ij.2.factorial : K)⁻¹)) •
          ⁅(f ^ ij.1) x, (f ^ ij.2) y⁆ := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [iterate_apply_lie, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hle : ij.1 ≤ m := by
      rw [Finset.mem_antidiagonal] at hij
      omega
    have hsub : m - ij.1 = ij.2 := by
      rw [Finset.mem_antidiagonal] at hij
      omega
    rw [← end_pow_apply_eq_iterate, ← end_pow_apply_eq_iterate, ← Nat.cast_smul_eq_nsmul K,
      smul_smul, inv_factorial_mul_choose (K := K) m ij.1 hle, hsub]
  have hrhs : ⁅expEnd D q x, expEnd D q y⁆ =
      ∑ ij ∈ Finset.range q ×ˢ Finset.range q,
        (((ij.1.factorial : K)⁻¹) * ((ij.2.factorial : K)⁻¹)) •
          ⁅(f ^ ij.1) x, (f ^ ij.2) y⁆ := by
    simp only [expEnd, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [sum_lie]
    simp_rw [lie_sum]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_lie, lie_smul, smul_smul]
  rw [hlhs, hlhs_expand, hrhs, ← Finset.sum_biUnion]
  · symm
    refine Finset.sum_subset ?_ ?_
    · intro ij hij
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
      refine Finset.mem_biUnion.mpr ⟨ij.1 + ij.2, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_antidiagonal.mpr rfl
    · intro ij hij hnotmem
      rcases Finset.mem_biUnion.mp hij with ⟨m, hm, hijm⟩
      rw [Finset.mem_antidiagonal] at hijm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnotmem
      have hor : q ≤ ij.1 ∨ q ≤ ij.2 := by omega
      rcases hor with h1 | h2
      · rw [pow_eq_zero_of_ge hnilp h1, LinearMap.zero_apply, zero_lie, smul_zero]
      · rw [pow_eq_zero_of_ge hnilp h2, LinearMap.zero_apply, lie_zero, smul_zero]
  · intro m₁ _ m₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ij hij₁ hij₂
    rw [Finset.mem_antidiagonal] at hij₁ hij₂
    exact hne (hij₁.symm.trans hij₂)

/-- The truncated exponential `∑ k ∈ range q, (k! : K)⁻¹ • D ^ k` of a nilpotent Lie derivation `D`
(`D ^ q = 0`) over a field `K` of characteristic zero, bundled as a Lie algebra automorphism
`L ≃ₗ⁅K⁆ L` with inverse `expNilpotent (-D) q`. -/
noncomputable def expNilpotent (D : LieDerivation K L L) (q : ℕ)
    (hnilp : (D : Module.End K L) ^ q = 0) :
    L ≃ₗ⁅K⁆ L where
  toLinearMap := expEnd D q
  invFun := expEnd (-D) q
  left_inv x := by
    have h := LinearMap.congr_fun (expEnd_mul_neg (-D) q (neg_coe_pow_eq_zero D q hnilp)) x
    simpa [neg_neg] using h
  right_inv x := by
    have h := LinearMap.congr_fun (expEnd_mul_neg D q hnilp) x
    simpa using h
  map_lie' {x y} := expEnd_map_lie D q hnilp x y

/-- Unfolding equation for the underlying linear map of `LieDerivation.expNilpotent`. -/
theorem expNilpotent_def (D : LieDerivation K L L) (q : ℕ)
    (hnilp : (D : Module.End K L) ^ q = 0) :
    (expNilpotent D q hnilp : L →ₗ[K] L) =
      ∑ k ∈ Finset.range q, ((Nat.factorial k : K)⁻¹) • (D : Module.End K L) ^ k := by
  ext x
  rfl

/-- Evaluation of `LieDerivation.expNilpotent` on an element `x : L`. -/
@[simp, grind =]
theorem expNilpotent_apply (D : LieDerivation K L L) (q : ℕ)
    (hnilp : (D : Module.End K L) ^ q = 0) (x : L) :
    expNilpotent D q hnilp x =
      ∑ k ∈ Finset.range q, ((Nat.factorial k : K)⁻¹) • ((D : Module.End K L) ^ k) x := by
  change expEnd D q x = _
  simp [expEnd]

/-- The inverse of `LieDerivation.expNilpotent D q hnilp` is `LieDerivation.expNilpotent (-D) q`. -/
theorem expNilpotent_symm (D : LieDerivation K L L) (q : ℕ)
    (hnilp : (D : Module.End K L) ^ q = 0) :
    (expNilpotent D q hnilp).symm =
      expNilpotent (-D) q (by
        have hneg : ((-D : LieDerivation K L L) : Module.End K L) = -(D : Module.End K L) := by
          ext x
          rfl
        rw [hneg, neg_pow, hnilp, mul_zero]) := by
  ext x
  rfl

/-- Evaluation of `(LieDerivation.expNilpotent D q hnilp).symm` on an element `x : L`. -/
@[simp, grind =]
theorem expNilpotent_symm_apply (D : LieDerivation K L L) (q : ℕ)
    (hnilp : (D : Module.End K L) ^ q = 0) (x : L) :
    (expNilpotent D q hnilp).symm x =
      ∑ k ∈ Finset.range q,
        ((Nat.factorial k : K)⁻¹) • (((-D : LieDerivation K L L) : Module.End K L) ^ k) x := by
  change expEnd (-D) q x = _
  simp [expEnd]

end ExpNilpotent

end LieDerivation
