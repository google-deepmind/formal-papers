module

public import PaperLib.RingTheory.Derivation.Polynomial
public import PaperLib.RingTheory.Derivation.VariableSlice

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Ritt–Kolchin Differential Rankings, Leaders, Separants, and Prolongation

Building on `PaperLib.RingTheory.Derivation.VariableSlice`, this module develops Ritt–Kolchin
differential rankings, leaders, initials, separants, and the Ritt–Kolchin prolongation theorem on
`MvPolynomial (ι × ℕ) R`:

- **Differential rankings (`MvPolynomial.DifferentialRanking`)**: bundles well-founded linear
  orders on jet indices `ι × ℕ` satisfying `(i, n) ≺ (i, n + 1)` and shift invariance
  `(i, n) ≺ (j, m) → (i, n + 1) ≺ (j, m + 1)`, with canonical `elimination` and `orderly` rankings
  on well-ordered index types `ι`.
- **Leaders, initials, and separants**: defines `leaderOpt`, `HasLeader`, `initial`, and
  `separant`, proves uniqueness, initial/separant support bounds, and the linear leader criterion
  `hasLeader_of_linear`.
- **Ritt–Kolchin prolongation (`ritt_kolchin_prolongation`,
  `ritt_kolchin_prolongation_polyDeriv`)**: establishes one-step and iterated prolongation for both
  general twisted differential bases `(R, d)` and relative derivations (`d = 0`), together with
  ranking separation benchmarks over `ℚ` and prime-characteristic sharpness over `ZMod 2`.

## Main declarations

- `MvPolynomial.DifferentialRanking`, `MvPolynomial.DifferentialRanking.lt`,
  `MvPolynomial.DifferentialRanking.le`, `MvPolynomial.DifferentialRanking.elimination`,
  `MvPolynomial.DifferentialRanking.orderly`: Ritt–Kolchin differential rankings on `ι × ℕ` and
  canonical elimination and orderly rankings.
- `MvPolynomial.DifferentialRanking.leaderOpt`, `MvPolynomial.DifferentialRanking.HasLeader`,
  `MvPolynomial.DifferentialRanking.initial`, `MvPolynomial.DifferentialRanking.separant`:
  leaders, initials, and separants of differential polynomials in `MvPolynomial (ι × ℕ) R`.
- `MvPolynomial.DifferentialRanking.hasLeader_of_linear`,
  `MvPolynomial.DifferentialRanking.ritt_kolchin_prolongation`,
  `MvPolynomial.DifferentialRanking.ritt_kolchin_prolongation_polyDeriv`: linear leader criterion
  and Ritt–Kolchin prolongation theorem (relative, twisted, and iterated).

## References

* C. Valencia-Negrete, J. Flores, M. Perez, M. Romero de Terreros, M. Favela, *A Differential
  Algebraic Framework for Boundary Layer $α$-Models*, arXiv:2609.16442 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### Ritt–Kolchin differential rankings and canonical rankings -/

/-- A Ritt–Kolchin differential ranking on the jet index set `ι × ℕ`: a well-founded linear order
on `ι × ℕ` satisfying positivity of differentiation `(i, n) ≺ (i, n + 1)` and shift invariance
`(i, n) ≺ (j, m) → (i, n + 1) ≺ (j, m + 1)`. -/
@[ext]
structure DifferentialRanking (ι : Type*) where
  /-- Underlying linear order on jet indices `ι × ℕ`. -/
  linOrd : LinearOrder (ι × ℕ)
  /-- Well-foundedness of the strict ranking relation `linOrd.lt`. -/
  wf : WellFounded linOrd.lt
  /-- Every jet variable ranks strictly below its first derivative `(p.1, p.2 + 1)`. -/
  lt_succ : ∀ p : ι × ℕ, linOrd.lt p (p.1, p.2 + 1)
  /-- Strict ranking inequalities are preserved under simultaneous first differentiation. -/
  succ_lt_succ : ∀ ⦃p q : ι × ℕ⦄, linOrd.lt p q → linOrd.lt (p.1, p.2 + 1) (q.1, q.2 + 1)

namespace DifferentialRanking

section OrderAPI

variable {ι : Type*} (rk : DifferentialRanking ι)

/-- Strict ranking relation `p ≺ q` induced by `rk : DifferentialRanking ι`. -/
def lt (p q : ι × ℕ) : Prop := rk.linOrd.lt p q

/-- Reflexive ranking relation `p ⪯ q` induced by `rk : DifferentialRanking ι`. -/
def le (p q : ι × ℕ) : Prop := rk.linOrd.le p q

/-- Definitional unfolding of `DifferentialRanking.lt`. -/
theorem lt_def (p q : ι × ℕ) : rk.lt p q ↔ rk.linOrd.lt p q := Iff.rfl

/-- Definitional unfolding of `DifferentialRanking.le`. -/
theorem le_def (p q : ι × ℕ) : rk.le p q ↔ rk.linOrd.le p q := Iff.rfl

/-- Reflexivity of `rk.le`. -/
theorem le_refl (p : ι × ℕ) : rk.le p p := rk.linOrd.le_refl p

/-- Transitivity of `rk.le`. -/
theorem le_trans {p q r : ι × ℕ} (hpq : rk.le p q) (hqr : rk.le q r) : rk.le p r :=
  rk.linOrd.le_trans p q r hpq hqr

/-- Antisymmetry of `rk.le`. -/
theorem le_antisymm {p q : ι × ℕ} (hpq : rk.le p q) (hqp : rk.le q p) : p = q :=
  rk.linOrd.le_antisymm p q hpq hqp

/-- Totality of `rk.le`. -/
theorem le_total (p q : ι × ℕ) : rk.le p q ∨ rk.le q p := rk.linOrd.le_total p q

theorem lt_iff_le_not_le {p q : ι × ℕ} : rk.lt p q ↔ rk.le p q ∧ ¬ rk.le q p :=
  rk.linOrd.lt_iff_le_not_ge p q

/-- Irreflexivity of `rk.lt`. -/
theorem lt_irrefl (p : ι × ℕ) : ¬ rk.lt p p := fun h ↦ (rk.lt_iff_le_not_le.mp h).2 (rk.le_refl p)

/-- `rk.lt p q` implies `rk.le p q`. -/
theorem le_of_lt {p q : ι × ℕ} (h : rk.lt p q) : rk.le p q := (rk.lt_iff_le_not_le.mp h).1

/-- Asymmetry of `rk.lt`. -/
theorem lt_asymm {p q : ι × ℕ} (h : rk.lt p q) : ¬ rk.lt q p :=
  fun hqp ↦ (rk.lt_iff_le_not_le.mp h).2 (rk.le_of_lt hqp)

/-- Transitivity of `rk.lt`. -/
theorem lt_trans {p q r : ι × ℕ} (hpq : rk.lt p q) (hqr : rk.lt q r) : rk.lt p r := by
  rw [rk.lt_iff_le_not_le] at hpq hqr ⊢
  exact ⟨rk.le_trans hpq.1 hqr.1, fun hrp ↦ hqr.2 (rk.le_trans hrp hpq.1)⟩

/-- Mixed `<`-`≤` transitivity for `rk`. -/
theorem lt_of_lt_of_le {p q r : ι × ℕ} (hpq : rk.lt p q) (hqr : rk.le q r) : rk.lt p r := by
  rw [rk.lt_iff_le_not_le] at hpq ⊢
  exact ⟨rk.le_trans hpq.1 hqr, fun hrp ↦ hpq.2 (rk.le_trans hqr hrp)⟩

/-- Mixed `≤`-`<` transitivity for `rk`. -/
theorem lt_of_le_of_lt {p q r : ι × ℕ} (hpq : rk.le p q) (hqr : rk.lt q r) : rk.lt p r := by
  rw [rk.lt_iff_le_not_le] at hqr ⊢
  exact ⟨rk.le_trans hpq hqr.1, fun hrp ↦ hqr.2 (rk.le_trans hrp hpq)⟩

/-- Negation of `rk.lt` in terms of reverse `rk.le`. -/
theorem not_lt {p q : ι × ℕ} : ¬ rk.lt p q ↔ rk.le q p := by
  rw [rk.lt_iff_le_not_le]; rcases rk.le_total p q with hpq | hqp <;> tauto

/-- Negation of `rk.le` in terms of reverse `rk.lt`. -/
theorem not_le {p q : ι × ℕ} : ¬ rk.le p q ↔ rk.lt q p := by rw [← rk.not_lt, Classical.not_not]

/-- Trichotomy of `rk.lt`. -/
theorem lt_trichotomy (p q : ι × ℕ) : rk.lt p q ∨ p = q ∨ rk.lt q p := by
  rcases rk.le_total p q with hpq | hqp
  · exact (em (rk.le q p)).elim (fun h ↦ Or.inr (Or.inl (rk.le_antisymm hpq h)))
      (fun h ↦ Or.inl (rk.lt_iff_le_not_le.mpr ⟨hpq, h⟩))
  · exact (em (rk.le p q)).elim (fun h ↦ Or.inr (Or.inl (rk.le_antisymm h hqp)))
      (fun h ↦ Or.inr (Or.inr (rk.lt_iff_le_not_le.mpr ⟨hqp, h⟩)))

/-- Every positive jet shift strictly increases rank: `rk.lt p (p.1, p.2 + k)` for `0 < k`. -/
theorem lt_add_of_pos (p : ι × ℕ) {k : ℕ} (hk : 0 < k) : rk.lt p (p.1, p.2 + k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  induction m with
  | zero => exact rk.lt_succ p
  | succ m ih => exact rk.lt_trans (ih (Nat.succ_pos m)) (rk.lt_succ (p.1, p.2 + (m + 1)))

/-- Strict jet-order monotonicity in the same primary indeterminate: `n < m → (i, n) ≺ (i, m)`. -/
theorem lt_of_snd_lt {i : ι} {n m : ℕ} (h : n < m) : rk.lt (i, n) (i, m) := by
  simpa [Nat.add_sub_of_le h.le] using rk.lt_add_of_pos (i, n) (Nat.sub_pos_of_lt h)

/-- Reflexive jet-order monotonicity in the same primary indeterminate. -/
theorem le_of_snd_le {i : ι} {n m : ℕ} (h : n ≤ m) : rk.le (i, n) (i, m) :=
  (eq_or_lt_of_le h).elim (fun e ↦ e ▸ rk.le_refl (i, n))
    (fun hlt ↦ rk.le_of_lt (rk.lt_of_snd_lt hlt))

/-- Iterated differentiation preserves strict ranking inequalities. -/
theorem add_lt_add_right {p q : ι × ℕ} (h : rk.lt p q) (k : ℕ) :
    rk.lt (p.1, p.2 + k) (q.1, q.2 + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa only [lt_def, Nat.add_assoc] using rk.succ_lt_succ ih

/-- Iterated differentiation preserves reflexive ranking inequalities. -/
theorem add_le_add_right {p q : ι × ℕ} (h : rk.le p q) (k : ℕ) :
    rk.le (p.1, p.2 + k) (q.1, q.2 + k) := by
  rcases rk.lt_trichotomy p q with hlt | rfl | hgt
  · exact rk.le_of_lt (rk.add_lt_add_right hlt k)
  · exact rk.le_refl _
  · exact False.elim ((rk.lt_iff_le_not_le.mp hgt).2 h)

/-- Well-founded induction principle along a differential ranking `rk`. -/
theorem induction {C : ι × ℕ → Prop} (p : ι × ℕ)
    (h : ∀ q, (∀ r, rk.lt r q → C r) → C q) : C p := rk.wf.induction p h

end OrderAPI

section CanonicalRankings

/-- Canonical lexicographic elimination ranking on `ι × ℕ` for a well-ordered index type `ι`,
comparing primary indeterminate indices first and jet orders second. -/
def elimination (ι : Type*) [LinearOrder ι] [WellFoundedLT ι] : DifferentialRanking ι where
  linOrd := LinearOrder.lift' toLex toLex.injective
  wf := (Prod.lex ⟨_, wellFounded_lt⟩ Nat.lt_wfRel).wf
  lt_succ p := Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, Nat.lt_succ_self p.2⟩)
  succ_lt_succ p q hpq := by
    rcases Prod.Lex.toLex_lt_toLex.mp hpq with h1 | ⟨h1, h2⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h1)
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨h1, Nat.add_lt_add_right h2 1⟩)

/-- Strict inequality characterization for `DifferentialRanking.elimination`. -/
@[simp, grind =]
theorem elimination_lt_iff {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {p q : ι × ℕ} :
    (elimination ι).lt p q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2 := by
  change toLex p < toLex q ↔ _; exact Prod.Lex.toLex_lt_toLex

/-- Reflexive inequality characterization for `DifferentialRanking.elimination`. -/
@[simp, grind =]
theorem elimination_le_iff {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {p q : ι × ℕ} :
    (elimination ι).le p q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2 := by
  change toLex p ≤ toLex q ↔ _; exact Prod.Lex.toLex_le_toLex

/-- Canonical orderly ranking on `ι × ℕ` for a well-ordered index type `ι`, comparing jet orders
first and primary indeterminate indices second. -/
def orderly (ι : Type*) [LinearOrder ι] [WellFoundedLT ι] : DifferentialRanking ι where
  linOrd := LinearOrder.lift' (fun p : ι × ℕ ↦ toLex p.swap)
    (toLex.injective.comp Prod.swap_injective)
  wf := InvImage.wf Prod.swap (Prod.lex Nat.lt_wfRel ⟨_, wellFounded_lt⟩).wf
  lt_succ p := Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.lt_succ_self p.2))
  succ_lt_succ p q hpq := by
    rcases Prod.Lex.toLex_lt_toLex.mp hpq with h1 | ⟨h1, h2⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.add_lt_add_right h1 1))
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨congrArg (· + 1) h1, h2⟩)

/-- Strict inequality characterization for `DifferentialRanking.orderly`. -/
@[simp, grind =]
theorem orderly_lt_iff {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {p q : ι × ℕ} :
    (orderly ι).lt p q ↔ p.2 < q.2 ∨ p.2 = q.2 ∧ p.1 < q.1 := by
  change toLex p.swap < toLex q.swap ↔ _; exact Prod.Lex.toLex_lt_toLex

/-- Reflexive inequality characterization for `DifferentialRanking.orderly`. -/
@[simp, grind =]
theorem orderly_le_iff {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] {p q : ι × ℕ} :
    (orderly ι).le p q ↔ p.2 < q.2 ∨ p.2 = q.2 ∧ p.1 ≤ q.1 := by
  change toLex p.swap ≤ toLex q.swap ↔ _; exact Prod.Lex.toLex_le_toLex

end CanonicalRankings

/-! ### Leaders, initials, separants, and Ritt–Kolchin prolongation -/

section LeaderInitialSeparant

variable {R ι : Type*} [CommSemiring R]

private lemma mem_vars_X_eq {q v : ι × ℕ} (hv : v ∈ (X q : MvPolynomial (ι × ℕ) R).vars) :
    v = q := by
  obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support v).mp hv
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)] at hmv
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hmv)

/-- Optional leader of $P \in R\{Y_\iota\}$ with respect to `rk`: `some u` where $u$ is the
`rk.linOrd`-maximum of `P.vars` when `P.vars.Nonempty`, and `none` when `P.vars = ∅`. -/
noncomputable def leaderOpt (rk : DifferentialRanking ι) (P : MvPolynomial (ι × ℕ) R) :
    Option (ι × ℕ) :=
  if h : P.vars.Nonempty then some (@Finset.max' (ι × ℕ) rk.linOrd P.vars h) else none

/-- Definitional unfolding of `DifferentialRanking.leaderOpt`. -/
theorem leaderOpt_def (rk : DifferentialRanking ι) (P : MvPolynomial (ι × ℕ) R) :
    rk.leaderOpt P =
      if h : P.vars.Nonempty then some (@Finset.max' (ι × ℕ) rk.linOrd P.vars h) else none := rfl

@[simp, grind =]
theorem leaderOpt_eq_none_iff (rk : DifferentialRanking ι) (P : MvPolynomial (ι × ℕ) R) :
    rk.leaderOpt P = none ↔ P.vars = ∅ := by
  rw [leaderOpt_def]; split_ifs with h
  · simp [Finset.ne_empty_iff_nonempty.mpr h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Predicate asserting that $u \in \iota \times \mathbb{N}$ is the leader of $P \in R\{Y_\iota\}$
with respect to `rk`. -/
def HasLeader (rk : DifferentialRanking ι) (P : MvPolynomial (ι × ℕ) R) (u : ι × ℕ) : Prop :=
  rk.leaderOpt P = some u

/-- Definitional unfolding of `DifferentialRanking.HasLeader`. -/
theorem hasLeader_def (rk : DifferentialRanking ι) (P : MvPolynomial (ι × ℕ) R) (u : ι × ℕ) :
    rk.HasLeader P u ↔ rk.leaderOpt P = some u := Iff.rfl

/-- `u` is the leader of `P` with respect to `rk` if and only if `u ∈ P.vars` and every variable
in `P.vars` ranks at most `u`. -/
@[simp, grind =]
theorem hasLeader_iff {rk : DifferentialRanking ι} {P : MvPolynomial (ι × ℕ) R} {u : ι × ℕ} :
    rk.HasLeader P u ↔ u ∈ P.vars ∧ ∀ v ∈ P.vars, rk.le v u := by
  rw [hasLeader_def, leaderOpt_def]; split_ifs with h
  · simp only [Option.some.injEq]; exact @Finset.max'_eq_iff (ι × ℕ) rk.linOrd P.vars h u
  · rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h]

/-- The leader of `P` belongs to `P.vars`. -/
theorem HasLeader.mem_vars {rk : DifferentialRanking ι} {P : MvPolynomial (ι × ℕ) R} {u : ι × ℕ}
    (h : rk.HasLeader P u) : u ∈ P.vars := (hasLeader_iff.mp h).1

/-- Every variable of `P` ranks at most the leader of `P`. -/
theorem HasLeader.le_of_mem_vars {rk : DifferentialRanking ι} {P : MvPolynomial (ι × ℕ) R}
    {u v : ι × ℕ} (h : rk.HasLeader P u) (hv : v ∈ P.vars) : rk.le v u :=
  (hasLeader_iff.mp h).2 v hv

/-- Every variable of `P` distinct from its leader ranks strictly below the leader. -/
theorem HasLeader.lt_of_mem_vars_of_ne {rk : DifferentialRanking ι} {P : MvPolynomial (ι × ℕ) R}
    {u v : ι × ℕ} (h : rk.HasLeader P u) (hv : v ∈ P.vars) (hne : v ≠ u) : rk.lt v u :=
  rk.lt_iff_le_not_le.mpr
    ⟨h.le_of_mem_vars hv, fun huv ↦ hne (rk.le_antisymm (h.le_of_mem_vars hv) huv)⟩

/-- Uniqueness of the leader of a differential polynomial with respect to `rk`. -/
theorem HasLeader.unique {rk : DifferentialRanking ι} {P : MvPolynomial (ι × ℕ) R}
    {u v : ι × ℕ} (hu : rk.HasLeader P u) (hv : rk.HasLeader P v) : u = v :=
  Option.some.inj (hu.symm.trans hv)

/-- `P` admits a leader with respect to `rk` if and only if `P.vars` is nonempty. -/
theorem exists_hasLeader_iff_vars_nonempty (rk : DifferentialRanking ι)
    (P : MvPolynomial (ι × ℕ) R) : (∃ u, rk.HasLeader P u) ↔ P.vars.Nonempty :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu.mem_vars⟩, fun h ↦
    ⟨@Finset.max' (ι × ℕ) rk.linOrd P.vars h, by rw [hasLeader_def, leaderOpt_def, dite_eq_left h]⟩⟩

/-- Constant differential polynomials `C r` have no leader. -/
theorem not_hasLeader_C (rk : DifferentialRanking ι) (r : R) (u : ι × ℕ) :
    ¬ rk.HasLeader (C r : MvPolynomial (ι × ℕ) R) u := by simp

/-- The zero polynomial `0` has no leader. -/
theorem not_hasLeader_zero (rk : DifferentialRanking ι) (u : ι × ℕ) :
    ¬ rk.HasLeader (0 : MvPolynomial (ι × ℕ) R) u := by simp

/-- Over a nontrivial base semiring `R`, the jet variable `X u` has leader `u`. -/
theorem hasLeader_X [Nontrivial R] (rk : DifferentialRanking ι) (u : ι × ℕ) :
    rk.HasLeader (X u : MvPolynomial (ι × ℕ) R) u := by simp [rk.le_refl u]

/-- Over a nontrivial base semiring `R`, `differentialX R i` has leader `(i, 0)`. -/
theorem hasLeader_differentialX [Nontrivial R] (rk : DifferentialRanking ι) (i : ι) :
    rk.HasLeader (differentialX R i) (i, 0) := rk.hasLeader_X (i, 0)

/-- The initial $I_P \in R\{Y_\iota\}$ of $P$ with respect to `rk`: `coeffOf u P (P.degreeOf u)`
when $P$ has leader $u$, and $P$ when `P.vars = ∅`. -/
noncomputable def initial (rk : DifferentialRanking ι) (P : MvPolynomial (ι × ℕ) R) :
    MvPolynomial (ι × ℕ) R :=
  match rk.leaderOpt P with | some u => coeffOf u P (P.degreeOf u) | none => P

/-- Definitional unfolding of `DifferentialRanking.initial`. -/
theorem initial_def (rk : DifferentialRanking ι) (P : MvPolynomial (ι × ℕ) R) :
    rk.initial P =
      (match rk.leaderOpt P with | some u => coeffOf u P (P.degreeOf u) | none => P) := rfl

/-- The separant $S_P \in R\{Y_\iota\}$ of $P$ with respect to `rk`: `pderiv u P` when $P$ has
leader $u$, and `0` when `P.vars = ∅`. -/
noncomputable def separant (rk : DifferentialRanking ι) (P : MvPolynomial (ι × ℕ) R) :
    MvPolynomial (ι × ℕ) R :=
  match rk.leaderOpt P with | some u => pderiv u P | none => 0

/-- Definitional unfolding of `DifferentialRanking.separant`. -/
theorem separant_def (rk : DifferentialRanking ι) (P : MvPolynomial (ι × ℕ) R) :
    rk.separant P = (match rk.leaderOpt P with | some u => pderiv u P | none => 0) := rfl

@[simp]
theorem initial_C (rk : DifferentialRanking ι) (r : R) :
    rk.initial (C r : MvPolynomial (ι × ℕ) R) = C r := by
  rw [initial_def, (rk.leaderOpt_eq_none_iff (C r)).mpr vars_C]

@[simp]
theorem initial_zero (rk : DifferentialRanking ι) :
    rk.initial (0 : MvPolynomial (ι × ℕ) R) = 0 := by simpa using rk.initial_C (0 : R)

@[simp]
theorem separant_C (rk : DifferentialRanking ι) (r : R) :
    rk.separant (C r : MvPolynomial (ι × ℕ) R) = 0 := by
  rw [separant_def, (rk.leaderOpt_eq_none_iff (C r)).mpr vars_C]

@[simp]
theorem separant_zero (rk : DifferentialRanking ι) :
    rk.separant (0 : MvPolynomial (ι × ℕ) R) = 0 := by simpa using rk.separant_C (0 : R)

/-- Formula for `rk.initial P` when `rk.HasLeader P u`. -/
theorem HasLeader.initial_eq {rk : DifferentialRanking ι} {P : MvPolynomial (ι × ℕ) R}
    {u : ι × ℕ} (h : rk.HasLeader P u) : rk.initial P = coeffOf u P (P.degreeOf u) := by
  rw [initial_def, h]

/-- Formula for `rk.separant P` when `rk.HasLeader P u`. -/
theorem HasLeader.separant_eq {rk : DifferentialRanking ι} {P : MvPolynomial (ι × ℕ) R}
    {u : ι × ℕ} (h : rk.HasLeader P u) : rk.separant P = pderiv u P := by rw [separant_def, h]

/-- Whenever `P` has a leader, its initial `rk.initial P` is nonzero. -/
theorem HasLeader.initial_ne_zero {rk : DifferentialRanking ι} {P : MvPolynomial (ι × ℕ) R}
    {u : ι × ℕ} (h : rk.HasLeader P u) : rk.initial P ≠ 0 := by
  rw [h.initial_eq]; exact coeffOf_degreeOf_ne_zero_of_mem_vars h.mem_vars

/-- Every jet variable occurring in `rk.initial P` ranks strictly below the leader `u` of `P`. -/
theorem HasLeader.vars_initial_lt {rk : DifferentialRanking ι} {P : MvPolynomial (ι × ℕ) R}
    {u : ι × ℕ} (h : rk.HasLeader P u) : ∀ v ∈ (rk.initial P).vars, rk.lt v u := by
  intro v hv; rw [h.initial_eq] at hv
  obtain ⟨hvP, hne⟩ := mem_vars_coeffOf_imp hv
  exact h.lt_of_mem_vars_of_ne hvP hne

/-- Every jet variable occurring in `rk.separant P` ranks at most the leader `u` of `P`. -/
theorem HasLeader.vars_separant_le {rk : DifferentialRanking ι} {P : MvPolynomial (ι × ℕ) R}
    {u : ι × ℕ} (h : rk.HasLeader P u) : ∀ v ∈ (rk.separant P).vars, rk.le v u := by
  intro v hv; rw [h.separant_eq] at hv
  exact h.le_of_mem_vars (vars_pderiv_subset u P hv)

/-- When `P` has leader `u` of degree `1`, its separant coincides with its initial. -/
theorem HasLeader.separant_eq_initial_of_degreeOf_eq_one {rk : DifferentialRanking ι}
    {P : MvPolynomial (ι × ℕ) R} {u : ι × ℕ} (h : rk.HasLeader P u) (hdeg : P.degreeOf u = 1) :
    rk.separant P = rk.initial P := by
  rw [h.separant_eq, h.initial_eq, hdeg, pderiv_eq_coeffOf_one_of_degreeOf_eq_one hdeg]

/-- Linear leader criterion: if $P = A X_u + B$ with $A \ne 0$, every variable of $A$ strictly
below $u$, and every variable of $B$ strictly below $u$, then $P$ has leader $u$. -/
theorem hasLeader_of_linear (rk : DifferentialRanking ι) {P A B : MvPolynomial (ι × ℕ) R}
    {u : ι × ℕ} (hP : P = A * X u + B) (hA : A ≠ 0)
    (hAv : ∀ v ∈ A.vars, rk.lt v u) (hBv : ∀ v ∈ B.vars, rk.lt v u) : rk.HasLeader P u := by
  classical
  have huA : u ∉ A.vars := fun hu ↦ rk.lt_irrefl u (hAv u hu)
  have huB : u ∉ B.vars := fun hu ↦ rk.lt_irrefl u (hBv u hu)
  refine hasLeader_iff.mpr ⟨mem_vars_linear hP hA huA huB, fun v hv ↦ ?_⟩
  rw [hP] at hv
  rcases Finset.mem_union.mp (vars_add_subset (A * X u) B hv) with hvAX | hvB
  · rcases Finset.mem_union.mp (vars_mul A (X u) hvAX) with hvA | hvX
    · exact rk.le_of_lt (hAv v hvA)
    · rw [mem_vars_X_eq hvX]; exact rk.le_refl u
  · exact rk.le_of_lt (hBv v hvB)

/-- Under the hypotheses of `hasLeader_of_linear`, $P$ has degree $1$ in its leader $u$. -/
theorem degreeOf_eq_one_of_linear (rk : DifferentialRanking ι) {P A B : MvPolynomial (ι × ℕ) R}
    {u : ι × ℕ} (hP : P = A * X u + B) (hA : A ≠ 0)
    (hAv : ∀ v ∈ A.vars, rk.lt v u) (hBv : ∀ v ∈ B.vars, rk.lt v u) : P.degreeOf u = 1 :=
  degreeOf_linear hP hA (fun hu ↦ rk.lt_irrefl u (hAv u hu)) (fun hu ↦ rk.lt_irrefl u (hBv u hu))

/-- Under the hypotheses of `hasLeader_of_linear`, `rk.initial P = A`. -/
theorem initial_eq_of_linear (rk : DifferentialRanking ι) {P A B : MvPolynomial (ι × ℕ) R}
    {u : ι × ℕ} (hP : P = A * X u + B) (hA : A ≠ 0)
    (hAv : ∀ v ∈ A.vars, rk.lt v u) (hBv : ∀ v ∈ B.vars, rk.lt v u) : rk.initial P = A := by
  rw [(rk.hasLeader_of_linear hP hA hAv hBv).initial_eq,
    rk.degreeOf_eq_one_of_linear hP hA hAv hBv]
  exact coeffOf_linear_one hP (fun hu ↦ rk.lt_irrefl u (hAv u hu))
    (fun hu ↦ rk.lt_irrefl u (hBv u hu))

/-- Under the hypotheses of `hasLeader_of_linear`, `rk.separant P = A`. -/
theorem separant_eq_of_linear (rk : DifferentialRanking ι) {P A B : MvPolynomial (ι × ℕ) R}
    {u : ι × ℕ} (hP : P = A * X u + B) (hA : A ≠ 0)
    (hAv : ∀ v ∈ A.vars, rk.lt v u) (hBv : ∀ v ∈ B.vars, rk.lt v u) : rk.separant P = A := by
  rw [(rk.hasLeader_of_linear hP hA hAv hBv).separant_eq]
  exact pderiv_linear hP (fun hu ↦ rk.lt_irrefl u (hAv u hu))
    (fun hu ↦ rk.lt_irrefl u (hBv u hu))

/-- Combined linear leader decomposition: if $P = A X_u + B$ with $A \ne 0$, every variable of $A$
strictly below $u$, and every variable of $B$ strictly below $u$, then `rk.HasLeader P u`,
`P.degreeOf u = 1`, `rk.initial P = A`, and `rk.separant P = A`. -/
theorem hasLeader_degreeOf_initial_separant_of_linear (rk : DifferentialRanking ι)
    {P A B : MvPolynomial (ι × ℕ) R} {u : ι × ℕ} (hP : P = A * X u + B) (hA : A ≠ 0)
    (hAv : ∀ v ∈ A.vars, rk.lt v u) (hBv : ∀ v ∈ B.vars, rk.lt v u) :
    rk.HasLeader P u ∧ P.degreeOf u = 1 ∧ rk.initial P = A ∧ rk.separant P = A :=
  ⟨rk.hasLeader_of_linear hP hA hAv hBv, rk.degreeOf_eq_one_of_linear hP hA hAv hBv,
    rk.initial_eq_of_linear hP hA hAv hBv, rk.separant_eq_of_linear hP hA hAv hBv⟩

end LeaderInitialSeparant

/-! ### Ritt–Kolchin prolongation theorem -/

section TwistedProlongation

variable {k R ι : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]

/-- Linear prolongation decomposition for `MvPolynomial.differentialPolyDeriv`. -/
theorem HasLeader.exists_differentialPolyDeriv_eq {rk : DifferentialRanking ι}
    (d : Derivation k R R) {P : MvPolynomial (ι × ℕ) R} {i : ι} {n : ℕ}
    (hL : rk.HasLeader P (i, n)) :
    ∃ T : MvPolynomial (ι × ℕ) R,
      MvPolynomial.differentialPolyDeriv ι d P = rk.separant P * X (i, n + 1) + T ∧
        ∀ v ∈ T.vars, rk.lt v (i, n + 1) := by
  classical
  let T : MvPolynomial (ι × ℕ) R :=
    coeffDerivation (ι × ℕ) d P + ∑ p ∈ P.vars.erase (i, n), X (p.1, p.2 + 1) * pderiv p P
  refine ⟨T, ?_, ?_⟩
  · rw [differentialPolyDeriv_eq_coeffDerivation_add_sum_vars_pderiv,
      ← Finset.add_sum_erase P.vars (fun p ↦ X (p.1, p.2 + 1) * pderiv p P) hL.mem_vars,
      hL.separant_eq]
    dsimp [T]; ring
  · intro v hv
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with hvc | hvs
    · exact rk.lt_of_le_of_lt (hL.le_of_mem_vars (vars_coeffDerivation_subset d P hvc))
        (rk.lt_succ (i, n))
    · obtain ⟨p, hp, hvp⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hvs)
      have hplt := hL.lt_of_mem_vars_of_ne (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
      rcases Finset.mem_union.mp (vars_mul _ _ hvp) with hvX | hvpd
      · rw [mem_vars_X_eq hvX]; exact rk.succ_lt_succ hplt
      · exact rk.lt_of_le_of_lt (hL.le_of_mem_vars (vars_pderiv_subset p P hvpd))
          (rk.lt_succ (i, n))

/-- **Ritt–Kolchin Prolongation Theorem** for a general twisted differential base `(R, d)`:
if `rk.HasLeader P (i, n)` and `rk.separant P ≠ 0`, then `differentialPolyDeriv ι d P` admits the
linear decomposition `S_P * X (i, n + 1) + T` with all variables of `T` strictly below
`(i, n + 1)`, has leader `(i, n + 1)` of degree `1`, and has initial and separant equal to
`rk.separant P`. -/
theorem ritt_kolchin_prolongation_polyDeriv (rk : DifferentialRanking ι) (d : Derivation k R R)
    {P : MvPolynomial (ι × ℕ) R} {i : ι} {n : ℕ}
    (hL : rk.HasLeader P (i, n)) (hS : rk.separant P ≠ 0) :
    (∃ T : MvPolynomial (ι × ℕ) R,
        MvPolynomial.differentialPolyDeriv ι d P = rk.separant P * X (i, n + 1) + T ∧
          ∀ v ∈ T.vars, rk.lt v (i, n + 1)) ∧
      rk.HasLeader (MvPolynomial.differentialPolyDeriv ι d P) (i, n + 1) ∧
      (MvPolynomial.differentialPolyDeriv ι d P).degreeOf (i, n + 1) = 1 ∧
      rk.initial (MvPolynomial.differentialPolyDeriv ι d P) = rk.separant P ∧
      rk.separant (MvPolynomial.differentialPolyDeriv ι d P) = rk.separant P := by
  obtain ⟨T, hT, hTv⟩ := hL.exists_differentialPolyDeriv_eq d
  have hSv : ∀ v ∈ (rk.separant P).vars, rk.lt v (i, n + 1) :=
    fun v hv ↦ rk.lt_of_le_of_lt (hL.vars_separant_le v hv) (rk.lt_succ (i, n))
  exact ⟨⟨T, hT, hTv⟩, rk.hasLeader_degreeOf_initial_separant_of_linear hT hS hSv hTv⟩

/-- Iterated Ritt–Kolchin prolongation (`m + 1` steps) for a general twisted differential base
`(R, d)`: if `rk.HasLeader P (i, n)` and `rk.separant P ≠ 0`, then for
`Q := (differentialPolyDeriv ι d)^[m + 1] P`, `Q` has leader `(i, n + (m + 1))` of degree `1`,
initial and separant both equal to `rk.separant P`, and linear decomposition
`Q = rk.separant P * X (i, n + (m + 1)) + T` with every variable of `T` ranking strictly below
`(i, n + (m + 1))`. -/
theorem HasLeader.iterate_succ_differentialPolyDeriv {rk : DifferentialRanking ι}
    (d : Derivation k R R) {P : MvPolynomial (ι × ℕ) R} {i : ι} {n : ℕ}
    (hL : rk.HasLeader P (i, n)) (hS : rk.separant P ≠ 0) (m : ℕ) :
    rk.HasLeader ((⇑(MvPolynomial.differentialPolyDeriv ι d))^[m + 1] P) (i, n + (m + 1)) ∧
      ((⇑(MvPolynomial.differentialPolyDeriv ι d))^[m + 1] P).degreeOf (i, n + (m + 1)) = 1 ∧
      rk.initial ((⇑(MvPolynomial.differentialPolyDeriv ι d))^[m + 1] P) = rk.separant P ∧
      rk.separant ((⇑(MvPolynomial.differentialPolyDeriv ι d))^[m + 1] P) = rk.separant P ∧
      (∃ T : MvPolynomial (ι × ℕ) R,
        (⇑(MvPolynomial.differentialPolyDeriv ι d))^[m + 1] P =
          rk.separant P * X (i, n + (m + 1)) + T ∧
          ∀ v ∈ T.vars, rk.lt v (i, n + (m + 1))) := by
  induction m with
  | zero =>
    obtain ⟨hEx, hL1, hdeg1, hI1, hS1⟩ := rk.ritt_kolchin_prolongation_polyDeriv d hL hS
    exact ⟨hL1, hdeg1, hI1, hS1, hEx⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hmL, _, _, hmS, _⟩ := ih
    have hS' : rk.separant ((⇑(MvPolynomial.differentialPolyDeriv ι d))^[m + 1] P) ≠ 0 :=
      hmS ▸ hS
    obtain ⟨⟨T, hT, hTv⟩, hL', hdeg', hI', hS''⟩ :=
      rk.ritt_kolchin_prolongation_polyDeriv d hmL hS'
    rw [hmS] at hT hI' hS''
    exact ⟨by simpa [Nat.add_assoc] using hL', by simpa [Nat.add_assoc] using hdeg', hI', hS'',
      ⟨T, by simpa [Nat.add_assoc] using hT, by simpa [Nat.add_assoc] using hTv⟩⟩

end TwistedProlongation

section RelativeProlongation

variable {R ι : Type*} [CommSemiring R]

/-- Linear prolongation decomposition for `MvPolynomial.differentialDeriv`. -/
theorem HasLeader.exists_differentialDeriv_eq {rk : DifferentialRanking ι}
    {P : MvPolynomial (ι × ℕ) R} {i : ι} {n : ℕ} (hL : rk.HasLeader P (i, n)) :
    ∃ T : MvPolynomial (ι × ℕ) R,
      MvPolynomial.differentialDeriv R ι P = rk.separant P * X (i, n + 1) + T ∧
        ∀ v ∈ T.vars, rk.lt v (i, n + 1) := by
  rw [← differentialPolyDeriv_zero ι]
  exact hL.exists_differentialPolyDeriv_eq (0 : Derivation R R R)

/-- **Ritt–Kolchin Prolongation Theorem**: if `rk.HasLeader P (i, n)` and `rk.separant P ≠ 0`,
then `differentialDeriv R ι P` decomposes as `rk.separant P * X (i, n + 1) + T` with every jet
variable of `T` ranking strictly below `(i, n + 1)`, has leader `(i, n + 1)` of degree `1`, and
has initial and separant both equal to `rk.separant P`. -/
theorem ritt_kolchin_prolongation (rk : DifferentialRanking ι)
    {P : MvPolynomial (ι × ℕ) R} {i : ι} {n : ℕ}
    (hL : rk.HasLeader P (i, n)) (hS : rk.separant P ≠ 0) :
    (∃ T : MvPolynomial (ι × ℕ) R,
        MvPolynomial.differentialDeriv R ι P = rk.separant P * X (i, n + 1) + T ∧
          ∀ v ∈ T.vars, rk.lt v (i, n + 1)) ∧
      rk.HasLeader (MvPolynomial.differentialDeriv R ι P) (i, n + 1) ∧
      (MvPolynomial.differentialDeriv R ι P).degreeOf (i, n + 1) = 1 ∧
      rk.initial (MvPolynomial.differentialDeriv R ι P) = rk.separant P ∧
      rk.separant (MvPolynomial.differentialDeriv R ι P) = rk.separant P := by
  simpa only [differentialPolyDeriv_zero] using
    rk.ritt_kolchin_prolongation_polyDeriv (0 : Derivation R R R) hL hS

/-- If `rk.HasLeader P (i, n)` and `rk.separant P ≠ 0`, then `differentialDeriv R ι P` has leader
`(i, n + 1)`. -/
theorem HasLeader.differentialDeriv {rk : DifferentialRanking ι}
    {P : MvPolynomial (ι × ℕ) R} {i : ι} {n : ℕ}
    (hL : rk.HasLeader P (i, n)) (hS : rk.separant P ≠ 0) :
    rk.HasLeader (MvPolynomial.differentialDeriv R ι P) (i, n + 1) :=
  (rk.ritt_kolchin_prolongation hL hS).2.1

/-- If `rk.HasLeader P (i, n)` and `rk.separant P ≠ 0`, then `differentialDeriv R ι P` has degree
`1` in `(i, n + 1)`. -/
theorem HasLeader.degreeOf_differentialDeriv {rk : DifferentialRanking ι}
    {P : MvPolynomial (ι × ℕ) R} {i : ι} {n : ℕ}
    (hL : rk.HasLeader P (i, n)) (hS : rk.separant P ≠ 0) :
    (MvPolynomial.differentialDeriv R ι P).degreeOf (i, n + 1) = 1 :=
  (rk.ritt_kolchin_prolongation hL hS).2.2.1

/-- If `rk.HasLeader P (i, n)` and `rk.separant P ≠ 0`, then the initial of
`differentialDeriv R ι P` equals `rk.separant P`. -/
theorem HasLeader.initial_differentialDeriv {rk : DifferentialRanking ι}
    {P : MvPolynomial (ι × ℕ) R} {i : ι} {n : ℕ}
    (hL : rk.HasLeader P (i, n)) (hS : rk.separant P ≠ 0) :
    rk.initial (MvPolynomial.differentialDeriv R ι P) = rk.separant P :=
  (rk.ritt_kolchin_prolongation hL hS).2.2.2.1

/-- If `rk.HasLeader P (i, n)` and `rk.separant P ≠ 0`, then the separant of
`differentialDeriv R ι P` equals `rk.separant P`. -/
theorem HasLeader.separant_differentialDeriv {rk : DifferentialRanking ι}
    {P : MvPolynomial (ι × ℕ) R} {i : ι} {n : ℕ}
    (hL : rk.HasLeader P (i, n)) (hS : rk.separant P ≠ 0) :
    rk.separant (MvPolynomial.differentialDeriv R ι P) = rk.separant P :=
  (rk.ritt_kolchin_prolongation hL hS).2.2.2.2

/-- Iterated Ritt–Kolchin prolongation (`m + 1` steps): if `rk.HasLeader P (i, n)` and
`rk.separant P ≠ 0`, then `Q := (differentialDeriv R ι)^[m + 1] P` has leader `(i, n + (m + 1))`
of degree `1`, initial and separant both equal to `rk.separant P`, and linear decomposition
`Q = rk.separant P * X (i, n + (m + 1)) + T` with every variable of `T` ranking strictly below
`(i, n + (m + 1))`. -/
theorem HasLeader.iterate_succ_differentialDeriv {rk : DifferentialRanking ι}
    {P : MvPolynomial (ι × ℕ) R} {i : ι} {n : ℕ}
    (hL : rk.HasLeader P (i, n)) (hS : rk.separant P ≠ 0) (m : ℕ) :
    rk.HasLeader ((⇑(MvPolynomial.differentialDeriv R ι))^[m + 1] P) (i, n + (m + 1)) ∧
      ((⇑(MvPolynomial.differentialDeriv R ι))^[m + 1] P).degreeOf (i, n + (m + 1)) = 1 ∧
      rk.initial ((⇑(MvPolynomial.differentialDeriv R ι))^[m + 1] P) = rk.separant P ∧
      rk.separant ((⇑(MvPolynomial.differentialDeriv R ι))^[m + 1] P) = rk.separant P ∧
      (∃ T : MvPolynomial (ι × ℕ) R,
        (⇑(MvPolynomial.differentialDeriv R ι))^[m + 1] P =
          rk.separant P * X (i, n + (m + 1)) + T ∧
          ∀ v ∈ T.vars, rk.lt v (i, n + (m + 1))) := by
  simpa only [differentialPolyDeriv_zero] using
    hL.iterate_succ_differentialPolyDeriv (0 : Derivation R R R) hS m

end RelativeProlongation

/-! ### Concrete benchmarks over `ℚ` and prime-characteristic sharpness over `ZMod 2` -/

section Benchmarks

/-- Under `elimination (Fin 2)`, `(0, 1)` ranks strictly below `(1, 0)`. -/
theorem elimination_lt_fin_two : (elimination (Fin 2)).lt (0, 1) (1, 0) := by simp

/-- Under `orderly (Fin 2)`, `(1, 0)` ranks strictly below `(0, 1)`. -/
theorem orderly_lt_fin_two : (orderly (Fin 2)).lt (1, 0) (0, 1) := by simp

/-- `elimination (Fin 2)` and `orderly (Fin 2)` are distinct differential rankings on `Fin 2 × ℕ`.
-/
theorem elimination_ne_orderly_fin_two : elimination (Fin 2) ≠ orderly (Fin 2) := fun heq ↦
  (orderly (Fin 2)).lt_asymm orderly_lt_fin_two (heq ▸ elimination_lt_fin_two)

/-- Under `elimination (Fin 2)`, $X_{1, 0} + X_{0, 0} X_{0, 1} \in \mathbb{Q}\{Y_0, Y_1\}$ has
leader `(1, 0)`, initial `1`, and separant `1`. -/
theorem hasLeader_elimination_benchmark_rat :
    (elimination (Fin 2)).HasLeader
        (X (1, 0) + X (0, 0) * X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℚ) (1, 0) ∧
      (elimination (Fin 2)).initial
        (X (1, 0) + X (0, 0) * X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℚ) = 1 ∧
      (elimination (Fin 2)).separant
        (X (1, 0) + X (0, 0) * X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℚ) = 1 := by
  have hBv : ∀ v ∈ (X (0, 0) * X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℚ).vars,
      (elimination (Fin 2)).lt v (1, 0) := fun v hv ↦ by
    rcases Finset.mem_union.mp (vars_mul _ _ hv) with h | h <;> simp [mem_vars_X_eq h]
  have hlin : (X (1, 0) + X (0, 0) * X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℚ) =
      1 * X (1, 0) + X (0, 0) * X (0, 1) := by ring
  obtain ⟨hL, _, hI, hS⟩ := (elimination (Fin 2)).hasLeader_degreeOf_initial_separant_of_linear
    hlin one_ne_zero (by simp) hBv
  exact ⟨hL, hI, hS⟩

/-- Under `orderly (Fin 2)`, $X_{1, 0} + X_{0, 0} X_{0, 1} \in \mathbb{Q}\{Y_0, Y_1\}$ has leader
`(0, 1)`, initial $X_{0, 0}$, and separant $X_{0, 0}$. -/
theorem hasLeader_orderly_benchmark_rat :
    (orderly (Fin 2)).HasLeader
        (X (1, 0) + X (0, 0) * X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℚ) (0, 1) ∧
      (orderly (Fin 2)).initial
        (X (1, 0) + X (0, 0) * X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℚ) = X (0, 0) ∧
      (orderly (Fin 2)).separant
        (X (1, 0) + X (0, 0) * X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℚ) = X (0, 0) := by
  have hAv : ∀ v ∈ (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℚ).vars,
      (orderly (Fin 2)).lt v (0, 1) := fun v hv ↦ by simp [mem_vars_X_eq hv]
  have hBv : ∀ v ∈ (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℚ).vars,
      (orderly (Fin 2)).lt v (0, 1) := fun v hv ↦ by simp [mem_vars_X_eq hv]
  obtain ⟨hL, _, hI, hS⟩ := (orderly (Fin 2)).hasLeader_degreeOf_initial_separant_of_linear
    (add_comm _ _) (X_ne_zero (0, 0)) hAv hBv
  exact ⟨hL, hI, hS⟩

/-- Prolonging $X_{1, 0} + X_{0, 0} X_{0, 1}$ under `elimination (Fin 2)` shifts the leader to
`(1, 1)` with initial `1`. -/
theorem prolongation_elimination_benchmark_rat :
    (elimination (Fin 2)).HasLeader
        (MvPolynomial.differentialDeriv ℚ (Fin 2) (X (1, 0) + X (0, 0) * X (0, 1))) (1, 1) ∧
      (elimination (Fin 2)).initial
        (MvPolynomial.differentialDeriv ℚ (Fin 2) (X (1, 0) + X (0, 0) * X (0, 1))) = 1 := by
  obtain ⟨hL, _, hS⟩ := hasLeader_elimination_benchmark_rat
  have hSne : (elimination (Fin 2)).separant
      (X (1, 0) + X (0, 0) * X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℚ) ≠ 0 := by
    rw [hS]; exact one_ne_zero
  exact ⟨hL.differentialDeriv hSne, (hL.initial_differentialDeriv hSne).trans hS⟩

/-- Prolonging $X_{1, 0} + X_{0, 0} X_{0, 1}$ under `orderly (Fin 2)` shifts the leader to `(0, 2)`
with initial $X_{0, 0}$. -/
theorem prolongation_orderly_benchmark_rat :
    (orderly (Fin 2)).HasLeader
        (MvPolynomial.differentialDeriv ℚ (Fin 2) (X (1, 0) + X (0, 0) * X (0, 1))) (0, 2) ∧
      (orderly (Fin 2)).initial
        (MvPolynomial.differentialDeriv ℚ (Fin 2) (X (1, 0) + X (0, 0) * X (0, 1))) = X (0, 0) := by
  obtain ⟨hL, _, hS⟩ := hasLeader_orderly_benchmark_rat
  have hSne : (orderly (Fin 2)).separant
      (X (1, 0) + X (0, 0) * X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℚ) ≠ 0 := by
    rw [hS]; exact X_ne_zero (0, 0)
  exact ⟨hL.differentialDeriv hSne, (hL.initial_differentialDeriv hSne).trans hS⟩

/-- Over `ZMod 2`, $X_{(), 0}^2$ has leader `((), 0)` under any differential ranking `rk` on
`Unit × ℕ`. -/
theorem hasLeader_sq_zmod_two (rk : DifferentialRanking Unit) :
    rk.HasLeader (X ((), 0) ^ 2 : MvPolynomial (Unit × ℕ) (ZMod 2)) ((), 0) := by
  have hvars : (X ((), 0) ^ 2 : MvPolynomial (Unit × ℕ) (ZMod 2)).vars = {((), 0)} := by
    rw [X_pow_eq_monomial]; exact vars_monomial_single ((), 0) (by decide) one_ne_zero
  rw [hasLeader_iff, hvars]; simp [rk.le_refl ((), 0)]

/-- Over `ZMod 2`, $X_{(), 0}^2$ has nonzero initial `1`. -/
theorem initial_sq_zmod_two (rk : DifferentialRanking Unit) :
    rk.initial (X ((), 0) ^ 2 : MvPolynomial (Unit × ℕ) (ZMod 2)) = 1 := by
  rw [(hasLeader_sq_zmod_two rk).initial_eq, degreeOf_X_self_pow,
    ← one_mul (X ((), 0) ^ 2 : MvPolynomial (Unit × ℕ) (ZMod 2)), coeffOf_mul_X_pow,
    ite_eq_left le_rfl, Nat.sub_self, ← C_1, coeffOf_C, ite_eq_left rfl]

/-- Over `ZMod 2`, the separant of $X_{(), 0}^2$ vanishes because $2 = 0$ in `ZMod 2`. -/
theorem separant_sq_zmod_two_eq_zero (rk : DifferentialRanking Unit) :
    rk.separant (X ((), 0) ^ 2 : MvPolynomial (Unit × ℕ) (ZMod 2)) = 0 := by
  rw [(hasLeader_sq_zmod_two rk).separant_eq, pderiv_pow, pderiv_X_self]
  have h2 : ((2 : ℕ) : MvPolynomial (Unit × ℕ) (ZMod 2)) = 0 := by
    rw [← C_eq_natCast]; have h : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h, map_zero]
  rw [h2, zero_mul, zero_mul]

/-- Sharpness of `rk.separant P ≠ 0` in `ritt_kolchin_prolongation`: over `ZMod 2`,
$X_{(), 0}^2$ has leader `((), 0)` and nonzero initial `1`, yet its derivative under
`differentialDeriv (ZMod 2) Unit` vanishes and therefore has no leader. -/
theorem not_hasLeader_differentialDeriv_sq_zmod_two (rk : DifferentialRanking Unit)
    (u : Unit × ℕ) :
    ¬ rk.HasLeader
      (MvPolynomial.differentialDeriv (ZMod 2) Unit
        (X ((), 0) ^ 2 : MvPolynomial (Unit × ℕ) (ZMod 2))) u := by
  have hderiv : MvPolynomial.differentialDeriv (ZMod 2) Unit
      (X ((), 0) ^ 2 : MvPolynomial (Unit × ℕ) (ZMod 2)) = 0 := by
    simp only [sq, Derivation.leibniz, smul_eq_mul, differentialDeriv_X, ← two_mul]
    have h2 : (2 : MvPolynomial (Unit × ℕ) (ZMod 2)) = 0 := by
      have h : (2 : ZMod 2) = 0 := by decide
      simpa [h] using (map_natCast (C : ZMod 2 →+* MvPolynomial (Unit × ℕ) (ZMod 2)) 2).symm
    rw [h2, zero_mul]
  rw [hderiv]; exact rk.not_hasLeader_zero u

end Benchmarks

end DifferentialRanking

end MvPolynomial
