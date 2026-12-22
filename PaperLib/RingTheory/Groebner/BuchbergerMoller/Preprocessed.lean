module

public import PaperLib.RingTheory.Groebner.BuchbergerMoller.DegreeReducing

/-!
# The Buchberger--Möller Reduction Loop and Preprocessed Initialization

This module formalizes the core Buchberger--Möller reduction loop and preprocessed initialization
for computing the unique reduced monic Gröbner basis of `MvPolynomial.vanishingIdeal K Ξ`, its
monomial escalier, and a unitriangular Newton basis of `MvPolynomial.escalierSubmodule m Ξ` via
`K`-linear algebra on evaluation residuals:

1. **Core state and step**: `MvPolynomial.BuchbergerMollerState` bundles `(groebner, escalier,
   pivots, newton, border)`. Each iteration `MonomialOrder.bmStep` extracts `t := min_m border`,
   reduces `monomial t 1` via `MvPolynomial.bmNewtonReduce`, and either adjoins the monic residual
   `u` to `groebner` (`bmStep_of_border_nonempty_zero`) or normalizes `u` at the first
   non-vanishing point in `enumΞ` and updates `(escalier, pivots, newton, border)`
   (`bmStep_of_border_nonempty_nonzero`).
2. **Preprocessed initialization and correctness**: `MonomialOrder.bmPreprocessedInit` seeds the
   loop from `(N₀, pivots₀, Q₀)` on a nonempty subset `Ξ' ⊆ Ξ` whose `N₀`-supported subspace
   satisfies `MvPolynomial.IsDegreeReducingSpace m Ξ'`. Non-halted steps strictly decrease
   `(Ξ.card - escalier.card, border.card)` and `bmStepBound`
   (`MonomialOrder.bmStep_measure_lt_of_preprocessed`), and `MonomialOrder.bmRun` halts returning
   the reduced monic `m`-Gröbner basis, `standardMonomialsFinset Ξ`, and an extended
   `MvPolynomial.IsNewtonBasis` (`MonomialOrder.bmRun_preprocessed_correct`).

## Main declarations

* `MvPolynomial.BuchbergerMollerState`, `MonomialOrder.bmStep`, `MonomialOrder.bmStepBound`,
  `MonomialOrder.bmRun`, `MonomialOrder.bmPreprocessedInit`,
  `MonomialOrder.bmStep_of_border_eq_empty`, `MonomialOrder.iterate_bmStep_of_border_eq_empty`,
  `MonomialOrder.bmStep_of_border_nonempty_zero`, `MonomialOrder.bmStep_of_border_nonempty_nonzero`.
* `MonomialOrder.bmStep_measure_lt_of_preprocessed`, `MonomialOrder.bmRun_preprocessed_correct`.

## References

* Xiaoying Wang, Shugong Zhang, Tian Dong, *A Bivariate Preprocessing Paradigm for
  Buchberger-Möller Algorithm*, arXiv:1001.1186 (2010) (source licensed under CC BY 3.0).
-/

public section

namespace MvPolynomial

/-- State of the Buchberger--Möller reduction loop over variable type `σ` and scalar type `K`. -/
@[ext]
structure BuchbergerMollerState (σ K : Type*) [CommSemiring K] where
  /-- Current finite set of monic Gröbner basis elements. -/
  groebner : Finset (MvPolynomial σ K)
  /-- Current finite set of standard monomial exponents (escalier). -/
  escalier : Finset (σ →₀ ℕ)
  /-- Ordered list of pivot points selected so far. -/
  pivots : List (σ → K)
  /-- Ordered list of unitriangular Newton basis polynomials corresponding to `pivots`. -/
  newton : List (MvPolynomial σ K)
  /-- Current finite candidate monomial border set. -/
  border : Finset (σ →₀ ℕ)

end MvPolynomial

namespace MonomialOrder

open MvPolynomial

section CoreLoop

/-- One iteration of the **Buchberger--Möller reduction loop** for a monomial order
`m : MonomialOrder σ` and reference point enumeration `enumΞ : List (σ → K)`.
If `S.border` is empty, `S` is returned unchanged; otherwise the `m`-minimal border exponent `t`
is reduced via `bmNewtonReduce` and either appended to `S.groebner` (zero residual on `enumΞ`) or
normalized at the first non-vanishing point of `enumΞ` and appended to `(S.escalier, S.pivots,
S.newton)` with updated border. -/
@[expose] noncomputable def bmStep {σ K : Type*} [Fintype σ] [Field K] (m : MonomialOrder σ)
    (enumΞ : List (σ → K)) (S : BuchbergerMollerState σ K) : BuchbergerMollerState σ K := by
  classical
  exact if hL : S.border.Nonempty then
    let t : σ →₀ ℕ := m.toSyn.symm
      ((@Finset.image _ _ (LinearOrder.toDecidableEq) m.toSyn S.border).min'
        (@Finset.Nonempty.image _ _ (LinearOrder.toDecidableEq) _ hL m.toSyn))
    let L' : Finset (σ →₀ ℕ) := S.border.erase t
    let u : MvPolynomial σ K := bmNewtonReduce S.pivots S.newton (monomial t 1)
    match enumΞ.find? (fun ξ ↦ decide (aeval ξ u ≠ 0)) with
    | none => ⟨insert u S.groebner, S.escalier, S.pivots, S.newton, L'.filter (fun β ↦ ¬ (t ≤ β))⟩
    | some ξ_next =>
        ⟨S.groebner, insert t S.escalier, S.pivots ++ [ξ_next],
          S.newton ++ [C (aeval ξ_next u)⁻¹ * u],
          L' ∪ ((Finset.univ : Finset σ).image (fun i ↦ t + Finsupp.single i 1)).filter
            (fun γ ↦ (∀ β ∈ L', ¬ (β ≤ γ)) ∧ (∀ g ∈ S.groebner, ¬ (m.degree g ≤ γ)))⟩
  else S

/-- Evaluation formula for `MonomialOrder.bmStep` when `S.border` is nonempty and `enumΞ.find?`
selects `ξ_next`. -/
theorem bmStep_of_find_eq_some {σ K : Type*} [Fintype σ] [DecidableEq (σ →₀ ℕ)] [Field K]
    (m : MonomialOrder σ) (enumΞ : List (σ → K)) {S : BuchbergerMollerState σ K}
    (hL : S.border.Nonempty) {ξ_next : σ → K}
    (hfind : (by classical exact enumΞ.find? (fun ξ ↦ decide
      (aeval ξ (bmNewtonReduce S.pivots S.newton
        (monomial (m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))) 1)) ≠ 0))) =
      some ξ_next) :
    let t := m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))
    let L' := S.border.erase t
    let u := bmNewtonReduce S.pivots S.newton (monomial t 1)
    m.bmStep enumΞ S =
      { groebner := S.groebner, escalier := insert t S.escalier
        pivots := S.pivots ++ [ξ_next], newton := S.newton ++ [C (aeval ξ_next u)⁻¹ * u]
        border := L' ∪ ((Finset.univ : Finset σ).image (fun i ↦ t + Finsupp.single i 1)).filter
          (fun γ ↦ (∀ β ∈ L', ¬ (β ≤ γ)) ∧ (∀ g ∈ S.groebner, ¬ (m.degree g ≤ γ))) } := by
  dsimp only; unfold bmStep; rw [dite_eq_left hL]; dsimp only
  classical
  have hf : (enumΞ.find? fun ξ ↦ decide
      (aeval ξ (bmNewtonReduce S.pivots S.newton
        (monomial (m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))) 1)) ≠ 0)) =
      some ξ_next := by convert hfind
  rw [hf]; dsimp only; ext <;> simp

/-- Explicit termination measure `(Fintype.card σ + 1) * (Ξ.card - S.escalier.card) + S.border.card`
bounding the remaining iterations of the Buchberger--Möller loop on `Ξ`. -/
@[expose] def bmStepBound (σ : Type*) [Fintype σ] {K : Type*} [CommSemiring K]
    (Ξ : Finset (σ → K)) (S : BuchbergerMollerState σ K) : ℕ :=
  (Fintype.card σ + 1) * (Ξ.card - S.escalier.card) + S.border.card

/-- Definitional formula for `MonomialOrder.bmStepBound`. -/
theorem bmStepBound_def (σ : Type*) [Fintype σ] {K : Type*} [CommSemiring K] (Ξ : Finset (σ → K))
    (S : BuchbergerMollerState σ K) :
    bmStepBound σ Ξ S = (Fintype.card σ + 1) * (Ξ.card - S.escalier.card) + S.border.card := rfl

/-- Complete execution of the Buchberger--Möller loop from initial state `S`, iterating
`m.bmStep enumΞ` for `bmStepBound σ enumΞ.toFinset S` steps. -/
@[expose] noncomputable def bmRun {σ K : Type*} [Fintype σ] [Field K] (m : MonomialOrder σ)
    (enumΞ : List (σ → K)) (S : BuchbergerMollerState σ K) : BuchbergerMollerState σ K := by
  classical exact (m.bmStep enumΞ)^[bmStepBound σ enumΞ.toFinset S] S

/-- Definitional formula for `MonomialOrder.bmRun`. -/
theorem bmRun_def {σ K : Type*} [Fintype σ] [Field K] [DecidableEq (σ → K)] (m : MonomialOrder σ)
    (enumΞ : List (σ → K)) (S : BuchbergerMollerState σ K) :
    m.bmRun enumΞ S = (m.bmStep enumΞ)^[bmStepBound σ enumΞ.toFinset S] S := by
  unfold bmRun; congr!

/-- **Preprocessed Buchberger--Möller initial state** `(∅, N₀, pivots₀, Q₀, ∂N₀)` seeded from a
known nonempty sub-configuration's escalier `N₀`, ordered pivots `pivots₀`, and Newton basis `Q₀`.
-/
@[expose] noncomputable def bmPreprocessedInit {σ K : Type*} [Fintype σ] [CommSemiring K]
    (N₀ : Finset (σ →₀ ℕ)) (pivots₀ : List (σ → K)) (Q₀ : List (MvPolynomial σ K)) :
    BuchbergerMollerState σ K := by
  classical exact ⟨∅, N₀, pivots₀, Q₀, monomialBorder N₀⟩

/-- Definitional formula for `MonomialOrder.bmPreprocessedInit`. -/
theorem bmPreprocessedInit_def {σ K : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring K]
    (N₀ : Finset (σ →₀ ℕ)) (pivots₀ : List (σ → K)) (Q₀ : List (MvPolynomial σ K)) :
    bmPreprocessedInit N₀ pivots₀ Q₀ = ⟨∅, N₀, pivots₀, Q₀, monomialBorder N₀⟩ :=
  Subsingleton.elim ‹DecidableEq σ› (Classical.decEq σ) ▸ rfl

@[simp, grind =]
theorem bmStep_of_border_eq_empty {σ K : Type*} [Fintype σ] [Field K] (m : MonomialOrder σ)
    (enumΞ : List (σ → K)) {S : BuchbergerMollerState σ K} (h : S.border = ∅) :
    m.bmStep enumΞ S = S := by classical simp [bmStep, h]

theorem iterate_bmStep_of_border_eq_empty {σ K : Type*} [Fintype σ] [Field K]
    (m : MonomialOrder σ) (enumΞ : List (σ → K)) {S : BuchbergerMollerState σ K}
    (h : S.border = ∅) (k : ℕ) :
    (m.bmStep enumΞ)^[k] S = S := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, m.bmStep_of_border_eq_empty enumΞ h]

/-- Characterization of the zero-residual branch of `MonomialOrder.bmStep`. -/
theorem bmStep_of_border_nonempty_zero {σ K : Type*} [Fintype σ] [DecidableEq (σ →₀ ℕ)]
    [Field K] [DecidableEq (MvPolynomial σ K)] (m : MonomialOrder σ)
    (enumΞ : List (σ → K)) {S : BuchbergerMollerState σ K} (hL : S.border.Nonempty)
    (hzero : ∀ ξ ∈ enumΞ,
      aeval ξ (bmNewtonReduce S.pivots S.newton
        (monomial (m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))) 1)) = 0) :
    let t := m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))
    let u := bmNewtonReduce S.pivots S.newton (monomial t 1)
    m.bmStep enumΞ S = ⟨insert u S.groebner, S.escalier, S.pivots, S.newton,
      (S.border.erase t).filter (fun β ↦ ¬ (t ≤ β))⟩ := by
  dsimp only; unfold bmStep; rw [dite_eq_left hL]; dsimp only
  classical
  rcases hfind : (enumΞ.find? fun ξ ↦ decide
      (aeval ξ (bmNewtonReduce S.pivots S.newton
        (monomial (m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))) 1)) ≠ 0))
    with _ | ξ_next
  · dsimp only; ext <;> simp
  · exact absurd (hzero ξ_next (List.mem_of_find?_eq_some hfind))
      (of_decide_eq_true (@List.find?_some (σ → K) _ _ _ hfind))

/-- Characterization of the nonzero-residual pivot branch of `MonomialOrder.bmStep`. -/
theorem bmStep_of_border_nonempty_nonzero {σ K : Type*} [Fintype σ] [DecidableEq (σ →₀ ℕ)]
    [Field K] (m : MonomialOrder σ)
    (enumΞ : List (σ → K)) {S : BuchbergerMollerState σ K} (hL : S.border.Nonempty)
    (hnz : ∃ ξ ∈ enumΞ,
      aeval ξ (bmNewtonReduce S.pivots S.newton
        (monomial (m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))) 1)) ≠ 0) :
    let t := m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))
    let L' := S.border.erase t
    let u := bmNewtonReduce S.pivots S.newton (monomial t 1)
    ∃ ξ_next ∈ enumΞ, aeval ξ_next u ≠ 0 ∧
      m.bmStep enumΞ S =
        { groebner := S.groebner, escalier := insert t S.escalier
          pivots := S.pivots ++ [ξ_next], newton := S.newton ++ [C (aeval ξ_next u)⁻¹ * u]
          border := L' ∪ ((Finset.univ : Finset σ).image (fun i ↦ t + Finsupp.single i 1)).filter
            (fun γ ↦ (∀ β ∈ L', ¬ (β ≤ γ)) ∧ (∀ g ∈ S.groebner, ¬ (m.degree g ≤ γ))) } := by
  dsimp only; unfold bmStep; rw [dite_eq_left hL]; dsimp only
  classical
  rcases hfind : (enumΞ.find? fun ξ ↦ decide
      (aeval ξ (bmNewtonReduce S.pivots S.newton
        (monomial (m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))) 1)) ≠ 0))
    with _ | ξ_next
  · exact let ⟨ξ₀, hξ₀, hne₀⟩ := hnz
      absurd (decide_eq_true hne₀) (List.find?_eq_none.1 hfind ξ₀ hξ₀)
  · refine ⟨ξ_next, List.mem_of_find?_eq_some hfind,
      of_decide_eq_true (@List.find?_some (σ → K) _ _ _ hfind), by dsimp only; ext <;> simp⟩

end CoreLoop

/-! ### Preprocessed Buchberger--Möller Invariants, Termination, and Correctness -/

section PreprocessedCorrectness

/-- Internal 6-invariant bundle `(I1)`–`(I6)` maintained across all reachable states of the
preprocessed Buchberger--Möller loop. -/
private structure bmPreprocessedInv {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (Ξ : Finset (σ → K)) (N₀ : Finset (σ →₀ ℕ)) (pivots₀ : List (σ → K))
    (Q₀ : List (MvPolynomial σ K)) (S : BuchbergerMollerState σ K) : Prop where
  zero_mem : (0 : σ →₀ ℕ) ∈ N₀
  init_sub : N₀ ⊆ S.escalier
  esc_sub : S.escalier ⊆ m.standardMonomialsFinset Ξ
  esc_lower : IsLowerSet (S.escalier : Set (σ →₀ ℕ))
  card_esc : S.escalier.card = S.pivots.length
  pivots_prefix : pivots₀ <+: S.pivots
  pivots_mem : ∀ ξ ∈ S.pivots, ξ ∈ Ξ
  len_newton : S.pivots.length = S.newton.length
  newton_prefix : Q₀ <+: S.newton
  unitri : ∀ i j : Fin S.pivots.length, i ≤ j →
    aeval S.pivots[i.val] (S.newton[j.val]'(len_newton ▸ j.isLt)) = if i = j then 1 else 0
  newton_supp : ∀ j : Fin S.newton.length,
    S.newton[j.val] ∈ restrictSupport K (S.escalier : Set (σ →₀ ℕ))
  tail_ne_zero : ∀ s : ℕ, (hs : pivots₀.length + s < S.newton.length) →
    S.newton[pivots₀.length + s] ≠ 0
  tail_deg_notMem : ∀ s : ℕ, (hs : pivots₀.length + s < S.newton.length) →
    m.degree S.newton[pivots₀.length + s] ∉ N₀
  tail_strictMono : ∀ s₁ s₂ : ℕ, (hlt : s₁ < s₂) → (hs₂ : pivots₀.length + s₂ < S.newton.length) →
    m.degree (S.newton[pivots₀.length + s₁]'(lt_trans (Nat.add_lt_add_left hlt _) hs₂)) ≺[m]
      m.degree S.newton[pivots₀.length + s₂]
  disjoint_border : Disjoint S.border S.escalier
  border_irred : ∀ β ∈ S.border, ∀ g ∈ S.groebner, ¬ m.degree g ≤ β
  compl_div : ∀ γ : σ →₀ ℕ, γ ∉ S.escalier →
    (∃ β ∈ S.border, β ≤ γ) ∨ (∃ g ∈ S.groebner, m.degree g ≤ γ)
  tail_lt_border : ∀ α ∈ S.escalier, α ∉ N₀ → ∀ β ∈ S.border, α ≺[m] β
  groebner_lt_border : ∀ g ∈ S.groebner, ∀ β ∈ S.border, m.degree g ≺[m] β
  groebner_mem : ∀ g ∈ S.groebner, g ∈ vanishingIdeal K (Ξ : Set (σ → K))
  groebner_monic : ∀ g ∈ S.groebner, m.Monic g
  groebner_rem_supp : ∀ g ∈ S.groebner, ∀ α ∈ (g - monomial (m.degree g) 1).support,
    α ∈ S.escalier ∧ α ≺[m] m.degree g
  groebner_antichain : ∀ g ∈ S.groebner, ∀ h ∈ S.groebner, h ≠ g → ¬ m.degree h ≤ m.degree g

private lemma bmPreprocessedInv_span_newton {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {Ξ : Finset (σ → K)} {N₀ : Finset (σ →₀ ℕ)} {pivots₀ : List (σ → K)}
    {Q₀ : List (MvPolynomial σ K)} {S : BuchbergerMollerState σ K}
    (hinv : bmPreprocessedInv m Ξ N₀ pivots₀ Q₀ S) :
    Submodule.span K {q | q ∈ S.newton} = restrictSupport K (S.escalier : Set (σ →₀ ℕ)) := by
  classical
  have hli : LinearIndependent K
      (fun j : Fin S.pivots.length ↦ S.newton[j.val]'(hinv.len_newton ▸ j.isLt)) :=
    (isNewtonBasis_of_unitriangular hinv.len_newton hinv.unitri
      (Ξ := S.pivots.toFinset) (fun _ ↦ List.mem_toFinset.symm)).linearIndependent
  have hrange : Set.range (fun j : Fin S.pivots.length ↦
      S.newton[j.val]'(hinv.len_newton ▸ j.isLt)) =
      {q | q ∈ S.newton} := by
    ext p; simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, hinv.len_newton ▸ j.isLt, hj⟩,
      fun ⟨k, hk, hkp⟩ ↦ ⟨⟨k, hinv.len_newton.symm ▸ hk⟩, hkp⟩⟩
  have hle : Submodule.span K {q | q ∈ S.newton} ≤
      restrictSupport K (S.escalier : Set (σ →₀ ℕ)) :=
    Submodule.span_le.2 fun q hq ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq; exact hinv.newton_supp ⟨k, hk⟩
  let b_esc := basisRestrictSupport K (S.escalier : Set (σ →₀ ℕ))
  have : Module.Finite K (restrictSupport K (S.escalier : Set (σ →₀ ℕ))) :=
    Module.Finite.of_basis b_esc
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [← hrange, Module.finrank_eq_card_basis (Module.Basis.span hli),
    Module.finrank_eq_card_basis b_esc, Fintype.card_fin]
  change S.pivots.length = Fintype.card S.escalier
  rw [Fintype.card_coe, hinv.card_esc]

private lemma bmPreprocessedInv_escalier_eq_union_tail {σ K : Type*} [DecidableEq (σ →₀ ℕ)]
    [Field K] {m : MonomialOrder σ} {Ξ : Finset (σ → K)} {N₀ : Finset (σ →₀ ℕ)}
    {pivots₀ : List (σ → K)} {Q₀ : List (MvPolynomial σ K)} {S : BuchbergerMollerState σ K}
    (hinv : bmPreprocessedInv m Ξ N₀ pivots₀ Q₀ S) (hcard₀ : N₀.card = pivots₀.length) :
    let tail : Finset (σ →₀ ℕ) :=
      (Finset.univ : Finset (Fin (S.newton.length - pivots₀.length))).image
        (fun s ↦ m.degree (S.newton[pivots₀.length + s.val]'(by
          have := hinv.pivots_prefix.length_le; have := hinv.len_newton; omega)))
    Disjoint N₀ tail ∧ S.escalier = N₀ ∪ tail := by
  have hpiv_le : pivots₀.length ≤ S.newton.length :=
    hinv.len_newton ▸ hinv.pivots_prefix.length_le
  set tail : Finset (σ →₀ ℕ) :=
    (Finset.univ : Finset (Fin (S.newton.length - pivots₀.length))).image
      (fun s ↦ m.degree (S.newton[pivots₀.length + s.val]'(by omega)))
  have hdisj : Disjoint N₀ tail := Finset.disjoint_right.2 fun α hα hαN₀ ↦ by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hα
    exact hinv.tail_deg_notMem s.val (by omega) hαN₀
  refine ⟨hdisj, ?_⟩
  have hsub : N₀ ∪ tail ⊆ S.escalier := Finset.union_subset_iff.2 ⟨hinv.init_sub, fun α hα ↦ by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hα
    exact ((mem_restrictSupport_iff K).1 (hinv.newton_supp ⟨pivots₀.length + s.val, by omega⟩))
      (m.degree_mem_support (hinv.tail_ne_zero s.val (by omega)))⟩
  have hinj : Function.Injective
      (fun s : Fin (S.newton.length - pivots₀.length) ↦
        m.degree (S.newton[pivots₀.length + s.val]'(by omega))) := fun s₁ s₂ heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (hinv.tail_strictMono s₁.val s₂.val hlt (by omega)).ne (congrArg m.toSyn heq)
    · exact (hinv.tail_strictMono s₂.val s₁.val hgt (by omega)).ne (congrArg m.toSyn heq.symm)
  have hcard : S.escalier.card ≤ (N₀ ∪ tail).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
      Finset.card_fin, hcard₀, hinv.card_esc, hinv.len_newton]; omega
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private lemma bmPreprocessedInv_init {σ K : Type*} [Fintype σ] [Field K] {m : MonomialOrder σ}
    {Ξ Ξ' : Finset (σ → K)} {N₀ : Finset (σ →₀ ℕ)} {pivots₀ : List (σ → K)}
    {Q₀ : List (MvPolynomial σ K)} (hΞ' : Ξ' ⊆ Ξ) (hne : Ξ'.Nonempty)
    (hpiv_mem : ∀ x, x ∈ pivots₀ ↔ x ∈ Ξ')
    (hN₀ : IsDegreeReducingSpace m Ξ' (restrictSupport K (N₀ : Set (σ →₀ ℕ))))
    (hlen₀ : pivots₀.length = Q₀.length)
    (hQ₀_supp : ∀ j : Fin Q₀.length, Q₀[j.val] ∈ restrictSupport K (N₀ : Set (σ →₀ ℕ)))
    (hQ₀_tri : ∀ i j : Fin pivots₀.length, i ≤ j →
      aeval pivots₀[i.val] (Q₀[j.val]'(hlen₀ ▸ j.isLt)) = if i = j then 1 else 0) :
    bmPreprocessedInv m Ξ N₀ pivots₀ Q₀ (bmPreprocessedInit N₀ pivots₀ Q₀) := by
  classical
  have hN₀_span : IsDegreeReducingSpace m Ξ'
      (Submodule.span K ((fun α ↦ monomial α (1 : K)) '' (N₀ : Set (σ →₀ ℕ)))) := by
    rwa [← restrictSupport_eq_span]
  have hN₀_set : (N₀ : Set (σ →₀ ℕ)) =
      m.standardMonomials (vanishingIdeal K (Ξ' : Set (σ → K))) :=
    eq_standardMonomials_of_isDegreeReducingSpace_span_monomial hN₀_span
  have hN₀_eq : N₀ = m.standardMonomialsFinset Ξ' := by
    rw [← Finset.coe_inj, m.coe_standardMonomialsFinset, hN₀_set]
  have hpiv_nodup : pivots₀.Nodup := nodup_of_unitriangular hlen₀ hQ₀_tri
  have hcard_piv : pivots₀.length = Ξ'.card := by
    have heq : pivots₀.toFinset = Ξ' := by ext x; simp [hpiv_mem]
    rw [← heq, List.toFinset_card_of_nodup hpiv_nodup]
  have h0_mem : (0 : σ →₀ ℕ) ∈ N₀ := by
    rw [hN₀_eq, m.mem_standardMonomialsFinset, m.zero_mem_standardMonomials_vanishingIdeal_iff]
    exact Finset.coe_nonempty.2 hne
  rw [bmPreprocessedInit_def]
  refine
    { zero_mem := h0_mem, init_sub := Finset.Subset.refl _,
      esc_sub := hN₀_eq ▸ m.standardMonomialsFinset_mono hΞ',
      esc_lower := hN₀_set ▸ m.isLowerSet_standardMonomials _,
      card_esc := by rw [hN₀_eq, m.card_standardMonomialsFinset, hcard_piv],
      pivots_prefix := List.prefix_refl _,
      pivots_mem := fun ξ hξ ↦ hΞ' ((hpiv_mem ξ).1 hξ),
      len_newton := hlen₀, newton_prefix := List.prefix_refl _,
      unitri := hQ₀_tri, newton_supp := hQ₀_supp,
      tail_ne_zero := fun s hs ↦ by dsimp at hs; omega,
      tail_deg_notMem := fun s hs ↦ by dsimp at hs; omega,
      tail_strictMono := fun s₁ s₂ _ hs₂ ↦ by dsimp at hs₂; omega,
      disjoint_border := disjoint_monomialBorder N₀, border_irred := by simp,
      compl_div := fun γ hγ ↦ Or.inl ?_,
      tail_lt_border := fun _ hα hnot ↦ absurd hα hnot,
      groebner_lt_border := by simp, groebner_mem := by simp,
      groebner_monic := by simp, groebner_rem_supp := by simp,
      groebner_antichain := by simp }
  obtain ⟨β, hmin, hβγ⟩ := exists_minimal_le_of_notMem (N := (N₀ : Set (σ →₀ ℕ))) hγ
  exact ⟨β, mem_monomialBorder_of_minimal_notMem h0_mem hmin, hβγ⟩

private lemma bmPreprocessedInv_prelim {σ K : Type*} [DecidableEq σ]
    [Field K] {m : MonomialOrder σ} {Ξ Ξ' : Finset (σ → K)} {N₀ : Finset (σ →₀ ℕ)}
    {pivots₀ : List (σ → K)} {Q₀ : List (MvPolynomial σ K)} {S : BuchbergerMollerState σ K}
    (hpiv_mem : ∀ x, x ∈ pivots₀ ↔ x ∈ Ξ')
    (hN₀ : IsDegreeReducingSpace m Ξ' (restrictSupport K (N₀ : Set (σ →₀ ℕ))))
    (hlen₀ : pivots₀.length = Q₀.length)
    (hQ₀_supp : ∀ j : Fin Q₀.length, Q₀[j.val] ∈ restrictSupport K (N₀ : Set (σ →₀ ℕ)))
    (hQ₀_tri : ∀ i j : Fin pivots₀.length, i ≤ j →
      aeval pivots₀[i.val] (Q₀[j.val]'(hlen₀ ▸ j.isLt)) = if i = j then 1 else 0)
    (hinv : bmPreprocessedInv m Ξ N₀ pivots₀ Q₀ S) (hL : S.border.Nonempty) :
    let t := m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))
    let p := bmNewtonInterpolant S.pivots S.newton (monomial t 1)
    let u := bmNewtonReduce S.pivots S.newton (monomial t 1)
    t ∈ S.border ∧ t ∉ S.escalier ∧ t ∉ N₀ ∧
      (∀ β ∈ S.border, t ≼[m] β) ∧
      (∀ β ∈ S.border.erase t, t ≺[m] β) ∧
      IsLowerSet ((insert t S.escalier : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ)) ∧
      (∀ α ∈ m.standardMonomialsFinset Ξ, α ≺[m] t → α ∈ S.escalier) ∧
      (∀ α ∈ p.support, α ∈ S.escalier ∧ α ≺[m] t) ∧
      m.Monic u ∧ m.degree u = t ∧
      (∀ α ∈ (u - monomial t 1).support, α ∈ S.escalier ∧ α ≺[m] t) := by
  classical
  dsimp only
  set t := m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))
  set p := bmNewtonInterpolant S.pivots S.newton (monomial t 1)
  set u := bmNewtonReduce S.pivots S.newton (monomial t 1)
  obtain ⟨t', ht'_mem, ht'_eq⟩ := Finset.mem_image.1 (Finset.min'_mem (S.border.image m.toSyn) _)
  have ht_eq : t = t' := by dsimp [t]; rw [← ht'_eq, AddEquiv.symm_apply_apply]
  have ht_mem : t ∈ S.border := ht_eq ▸ ht'_mem
  have ht_not_esc : t ∉ S.escalier := Finset.disjoint_left.1 hinv.disjoint_border ht_mem
  have ht_not_N₀ : t ∉ N₀ := fun h ↦ ht_not_esc (hinv.init_sub h)
  have ht_le : ∀ β ∈ S.border, t ≼[m] β := fun β hβ ↦ by
    simpa [t] using Finset.min'_le (S.border.image m.toSyn) (m.toSyn β)
      (Finset.mem_image_of_mem m.toSyn hβ)
  have ht_lt_erase : ∀ β ∈ S.border.erase t, t ≺[m] β := fun β hβ ↦
    lt_of_le_of_ne (ht_le β (Finset.mem_of_mem_erase hβ))
      (m.toSyn.injective.ne (Finset.ne_of_mem_erase hβ).symm)
  have hlower_ins : IsLowerSet ((insert t S.escalier : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ)) := by
    intro β α hαβ hβ
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hβ ⊢
    rcases hβ with rfl | hβ_esc
    · rcases eq_or_ne α t with rfl | hne
      · exact Or.inl rfl
      · refine Or.inr (by_contra fun hα_not ↦ ?_)
        have hlt_m : α ≺[m] t := lt_of_le_of_ne (m.toSyn_monotone hαβ) (m.toSyn.injective.ne hne)
        rcases hinv.compl_div α hα_not with ⟨w, hw, hwα⟩ | ⟨g, hg, hgα⟩
        · exact not_lt_of_ge (ht_le w hw) ((m.toSyn_monotone hwα).trans_lt hlt_m)
        · exact hinv.border_irred t ht_mem g hg (hgα.trans hαβ)
    · exact Or.inr (hinv.esc_lower hαβ hβ_esc)
  have hstd_lt : ∀ α ∈ m.standardMonomialsFinset Ξ, α ≺[m] t → α ∈ S.escalier := fun α hα hαt ↦ by
    by_contra hα_not
    rcases hinv.compl_div α hα_not with ⟨w, hw, hwα⟩ | ⟨g, hg, hgα⟩
    · exact not_lt_of_ge (ht_le w hw) ((m.toSyn_monotone hwα).trans_lt hαt)
    · exact (m.mem_standardMonomials_iff.1 (m.mem_standardMonomialsFinset.1 hα))
        g (hinv.groebner_mem g hg) (hinv.groebner_monic g hg).ne_zero hgα
  obtain ⟨piv_tail, hpiv_app⟩ := hinv.pivots_prefix
  obtain ⟨Q_tail, hQ_app⟩ := hinv.newton_prefix
  set p₀ := bmNewtonInterpolant pivots₀ Q₀ (monomial t 1)
  set p_plus := bmNewtonInterpolant piv_tail Q_tail (bmNewtonReduce pivots₀ Q₀ (monomial t 1))
  have hp_split : p = p₀ + p_plus := by
    simp only [p, p₀, p_plus, bmNewtonInterpolant_def, ← hpiv_app, ← hQ_app,
      bmNewtonReduce_append pivots₀ piv_tail Q₀ Q_tail hlen₀]; ring
  have hp₀_proj : p₀ = hN₀.isInterpolationSpace.lagrangeProjector (monomial t 1) :=
    bmNewtonInterpolant_eq_lagrangeProjector hN₀.isInterpolationSpace hlen₀ hQ₀_tri hpiv_mem
      (fun q hq ↦ by obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq; exact hQ₀_supp ⟨j, hj⟩)
      (monomial t 1)
  have hp₀_supp_N₀ : p₀ ∈ restrictSupport K (N₀ : Set (σ →₀ ℕ)) :=
    hp₀_proj ▸ hN₀.isInterpolationSpace.lagrangeProjector_mem (monomial t 1)
  have hdeg_mon : m.withBotDegree (monomial t (1 : K)) = t := by simp [m.withBotDegree_monomial]
  have hp₀_deg_lt : m.toWithBotSyn (m.withBotDegree p₀) <
      m.toWithBotSyn (m.withBotDegree (monomial t (1 : K))) := by
    refine lt_of_le_of_ne (hp₀_proj ▸ hN₀.withBotDegree_lagrangeProjector_le (monomial t 1))
      fun heq ↦ ?_
    rw [hdeg_mon, m.toWithBotSyn_apply_coe] at heq
    have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ by
      rw [h0, m.withBotDegree_zero, m.toWithBotSyn_apply_bot] at heq; exact WithBot.bot_ne_coe heq
    rw [(m.withBotDegree_eq_coe_degree_iff p₀).2 hp₀_ne, m.toWithBotSyn_apply_coe,
      WithBot.coe_inj, EmbeddingLike.apply_eq_iff_eq] at heq
    exact ht_not_N₀
      (heq ▸ ((mem_restrictSupport_iff K).1 hp₀_supp_N₀) (m.degree_mem_support hp₀_ne))
  have hp₀_supp : ∀ α ∈ p₀.support, α ∈ S.escalier ∧ α ≺[m] t := fun α hα ↦ by
    refine ⟨hinv.init_sub (((mem_restrictSupport_iff K).1 hp₀_supp_N₀) hα), ?_⟩
    have hlt := (show (m.toSyn α : WithBot m.syn) ≤ m.toWithBotSyn (m.withBotDegree p₀) by
      simpa [m.toWithBotSyn_apply_coe] using m.le_withBotDegree hα).trans_lt hp₀_deg_lt
    rwa [hdeg_mon, m.toWithBotSyn_apply_coe, WithBot.coe_lt_coe] at hlt
  have htail_len : piv_tail.length = Q_tail.length := by
    have h1 := congrArg List.length hpiv_app; have h2 := congrArg List.length hQ_app
    simp only [List.length_append] at h1 h2; have := hinv.len_newton; omega
  have hp_plus_supp : ∀ α ∈ p_plus.support, α ∈ S.escalier ∧ α ≺[m] t := fun α hα ↦ by
    dsimp only [p_plus] at hα; rw [bmNewtonInterpolant_eq_sum_fin] at hα
    obtain ⟨s, -, hαs⟩ := Finset.mem_biUnion.1 (support_sum hα)
    have hs_q : s.val < Q_tail.length := lt_of_lt_of_le s.isLt (Nat.min_le_right _ _)
    have hidx : pivots₀.length + s.val < S.newton.length := by
      rw [← hQ_app, List.length_append, ← hlen₀]; omega
    have hget_eq : Q_tail[s.val] = S.newton[pivots₀.length + s.val]'hidx := by
      have hget : (Q₀ ++ Q_tail)[Q₀.length + s.val]'(by simp [hs_q]) = Q_tail[s.val] := by simp
      simpa [hQ_app, ← hlen₀] using hget.symm
    have hα_qs : α ∈ (S.newton[pivots₀.length + s.val]'hidx).support := by
      rw [hget_eq, ← smul_eq_C_mul] at hαs; exact support_smul hαs
    have hα_esc := ((mem_restrictSupport_iff K).1 (hinv.newton_supp ⟨_, hidx⟩)) hα_qs
    have hdeg_esc := ((mem_restrictSupport_iff K).1 (hinv.newton_supp ⟨_, hidx⟩))
      (m.degree_mem_support (hinv.tail_ne_zero s.val hidx))
    exact ⟨hα_esc, (m.le_degree hα_qs).trans_lt
      (hinv.tail_lt_border _ hdeg_esc (hinv.tail_deg_notMem s.val hidx) t ht_mem)⟩
  have hp_supp : ∀ α ∈ p.support, α ∈ S.escalier ∧ α ≺[m] t := fun α hα ↦ by
    rw [hp_split] at hα
    rcases Finset.mem_union.1 (support_add hα) with hα0 | hα1
    · exact hp₀_supp α hα0
    · exact hp_plus_supp α hα1
  have hu_eq : u = monomial t 1 - p := bmNewtonReduce_eq_sub_bmNewtonInterpolant _ _ _
  have ht_not_p : t ∉ p.support := fun htp ↦ (hp_supp t htp).2.ne rfl
  have hu_coeff_t : u.coeff t = 1 := by
    rw [hu_eq, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial, ite_eq_left rfl,
      notMem_support_iff.1 ht_not_p, sub_zero]
  have hu_deg : m.degree u = t := m.toSyn.injective (le_antisymm
    (m.degree_le_iff.2 fun α hα ↦ by
      rw [hu_eq] at hα
      rcases Finset.mem_union.1 (support_sub σ _ _ hα) with hαm | hαp
      · rw [Finset.mem_singleton.1 (support_monomial_subset hαm)]
      · exact (hp_supp α hαp).2.le)
    (m.le_degree (mem_support_iff.2 (hu_coeff_t ▸ one_ne_zero))))
  have hu_monic : m.Monic u := by rw [Monic, leadingCoeff, hu_deg, hu_coeff_t]
  have hu_rem : ∀ α ∈ (u - monomial t 1).support, α ∈ S.escalier ∧ α ≺[m] t := by
    rw [show u - monomial t 1 = -p by rw [hu_eq]; ring, support_neg]; exact hp_supp
  exact ⟨ht_mem, ht_not_esc, ht_not_N₀, ht_le, ht_lt_erase, hlower_ins, hstd_lt, hp_supp,
    hu_monic, hu_deg, hu_rem⟩

private lemma bmPreprocessedInv_step {σ K : Type*} [Fintype σ] [Field K] {m : MonomialOrder σ}
    {Ξ Ξ' : Finset (σ → K)} {enumΞ : List (σ → K)} {N₀ : Finset (σ →₀ ℕ)}
    {pivots₀ : List (σ → K)} {Q₀ : List (MvPolynomial σ K)} {S : BuchbergerMollerState σ K}
    (henum : ∀ x, x ∈ enumΞ ↔ x ∈ Ξ) (hpiv_mem : ∀ x, x ∈ pivots₀ ↔ x ∈ Ξ')
    (hN₀ : IsDegreeReducingSpace m Ξ' (restrictSupport K (N₀ : Set (σ →₀ ℕ))))
    (hlen₀ : pivots₀.length = Q₀.length)
    (hQ₀_supp : ∀ j : Fin Q₀.length, Q₀[j.val] ∈ restrictSupport K (N₀ : Set (σ →₀ ℕ)))
    (hQ₀_tri : ∀ i j : Fin pivots₀.length, i ≤ j →
      aeval pivots₀[i.val] (Q₀[j.val]'(hlen₀ ▸ j.isLt)) = if i = j then 1 else 0)
    (hinv : bmPreprocessedInv m Ξ N₀ pivots₀ Q₀ S) (hL : S.border.Nonempty) :
    bmPreprocessedInv m Ξ N₀ pivots₀ Q₀ (m.bmStep enumΞ S) ∧
      Prod.Lex (· < ·) (· < ·)
        (Ξ.card - (m.bmStep enumΞ S).escalier.card, (m.bmStep enumΞ S).border.card)
        (Ξ.card - S.escalier.card, S.border.card) ∧
      bmStepBound σ Ξ (m.bmStep enumΞ S) < bmStepBound σ Ξ S := by
  classical
  obtain ⟨ht_mem, ht_not_esc, ht_not_N₀, ht_le, ht_lt_erase, hlower_ins, hstd_lt, hp_supp,
      hu_monic, hu_deg, hu_rem⟩ :=
    bmPreprocessedInv_prelim hpiv_mem hN₀ hlen₀ hQ₀_supp hQ₀_tri hinv hL
  set t := m.toSyn.symm ((S.border.image m.toSyn).min' (hL.image m.toSyn))
  set p := bmNewtonInterpolant S.pivots S.newton (monomial t 1)
  set u := bmNewtonReduce S.pivots S.newton (monomial t 1)
  by_cases hzero : ∀ ξ ∈ enumΞ, aeval ξ u = 0
  · -- Zero-residual branch
    have hstep := m.bmStep_of_border_nonempty_zero enumΞ hL hzero
    dsimp only at hstep; rw [hstep]
    have hu_van : u ∈ vanishingIdeal K (Ξ : Set (σ → K)) :=
      mem_vanishingIdeal_iff.2 fun ξ hξ ↦ hzero ξ ((henum ξ).2 (Finset.mem_coe.1 hξ))
    have hcard_border : ((S.border.erase t).filter (fun β ↦ ¬ (t ≤ β))).card < S.border.card :=
      (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem ht_mem)
    refine ⟨?_, Prod.Lex.right _ hcard_border, ?_⟩
    · refine
        { zero_mem := hinv.zero_mem, init_sub := hinv.init_sub, esc_sub := hinv.esc_sub,
          esc_lower := hinv.esc_lower, card_esc := hinv.card_esc,
          pivots_prefix := hinv.pivots_prefix, pivots_mem := hinv.pivots_mem,
          len_newton := hinv.len_newton, newton_prefix := hinv.newton_prefix,
          unitri := hinv.unitri, newton_supp := hinv.newton_supp,
          tail_ne_zero := hinv.tail_ne_zero, tail_deg_notMem := hinv.tail_deg_notMem,
          tail_strictMono := hinv.tail_strictMono,
          disjoint_border := Finset.disjoint_left.2 fun β hβ hβe ↦
            Finset.disjoint_left.1 hinv.disjoint_border
              (Finset.mem_of_mem_erase (Finset.mem_filter.1 hβ).1) hβe,
          border_irred := fun β hβ g hg ↦ by
            obtain ⟨hβe, hnot_t⟩ := Finset.mem_filter.1 hβ
            rcases Finset.mem_insert.1 hg with rfl | hgS
            · rwa [hu_deg]
            · exact hinv.border_irred β (Finset.mem_of_mem_erase hβe) g hgS,
          compl_div := fun γ hγ ↦ by
            rcases hinv.compl_div γ hγ with ⟨w, hw, hwγ⟩ | ⟨g, hg, hgγ⟩
            · by_cases htw : t ≤ w
              · exact Or.inr ⟨u, Finset.mem_insert_self u _, hu_deg.symm ▸ (htw.trans hwγ)⟩
              · exact Or.inl ⟨w, Finset.mem_filter.2
                  ⟨Finset.mem_erase.2 ⟨fun hwt ↦ htw (hwt ▸ le_rfl), hw⟩, htw⟩, hwγ⟩
            · exact Or.inr ⟨g, Finset.mem_insert_of_mem hg, hgγ⟩,
          tail_lt_border := fun α hα hnot β hβ ↦
            hinv.tail_lt_border α hα hnot β (Finset.mem_of_mem_erase (Finset.mem_filter.1 hβ).1),
          groebner_lt_border := fun g hg β hβ ↦ by
            rcases Finset.mem_insert.1 hg with rfl | hgS
            · exact hu_deg.symm ▸ ht_lt_erase β (Finset.mem_filter.1 hβ).1
            · exact hinv.groebner_lt_border g hgS β
                (Finset.mem_of_mem_erase (Finset.mem_filter.1 hβ).1),
          groebner_mem := fun g hg ↦ by
            rcases Finset.mem_insert.1 hg with rfl | hgS
            · exact hu_van
            · exact hinv.groebner_mem g hgS,
          groebner_monic := fun g hg ↦ by
            rcases Finset.mem_insert.1 hg with rfl | hgS
            · exact hu_monic
            · exact hinv.groebner_monic g hgS,
          groebner_rem_supp := fun g hg α hα ↦ by
            rcases Finset.mem_insert.1 hg with rfl | hgS
            · rw [hu_deg] at hα ⊢; exact hu_rem α hα
            · exact hinv.groebner_rem_supp g hgS α hα,
          groebner_antichain := fun g hg h hh hne hle ↦ by
            rcases Finset.mem_insert.1 hg with rfl | hgS <;>
              rcases Finset.mem_insert.1 hh with rfl | hhS
            · exact hne rfl
            · rw [hu_deg] at hle; exact hinv.border_irred t ht_mem h hhS hle
            · rw [hu_deg] at hle
              exact not_lt_of_ge (m.toSyn_monotone hle) (hinv.groebner_lt_border g hgS t ht_mem)
            · exact hinv.groebner_antichain g hgS h hhS hne hle }
    · simp only [bmStepBound_def]; exact Nat.add_lt_add_left hcard_border _
  · -- Nonzero-residual pivot branch
    push Not at hzero
    obtain ⟨ξ_next, hξ_enum, hu_ξ_ne, hstep⟩ := m.bmStep_of_border_nonempty_nonzero enumΞ hL hzero
    rw [hstep]
    have ht_std : t ∈ m.standardMonomialsFinset Ξ := by
      by_contra ht_not_std
      let I := vanishingIdeal K (Ξ : Set (σ → K))
      set r_star := m.normalForm I (monomial t 1)
      have hr_supp_std := m.normalForm_mem_restrictSupport I (monomial t 1)
      have hr_sub_mem := m.sub_normalForm_mem I (monomial t 1)
      have hdeg_mon : m.withBotDegree (monomial t (1 : K)) = t := by simp [m.withBotDegree_monomial]
      have hr_deg_lt : m.toWithBotSyn (m.withBotDegree r_star) <
          m.toWithBotSyn (m.withBotDegree (monomial t (1 : K))) := by
        refine lt_of_le_of_ne (m.withBotDegree_normalForm_le I (monomial t 1)) fun heq ↦ ?_
        rw [hdeg_mon, m.toWithBotSyn_apply_coe] at heq
        have hr_ne : r_star ≠ 0 := fun h0 ↦ by
          rw [h0, m.withBotDegree_zero, m.toWithBotSyn_apply_bot] at heq
          exact WithBot.bot_ne_coe heq
        rw [(m.withBotDegree_eq_coe_degree_iff r_star).2 hr_ne, m.toWithBotSyn_apply_coe,
          WithBot.coe_inj, EmbeddingLike.apply_eq_iff_eq] at heq
        exact ht_not_std (m.mem_standardMonomialsFinset.2
          (heq ▸ ((mem_restrictSupport_iff K).1 hr_supp_std) (m.degree_mem_support hr_ne)))
      have hr_in_esc : r_star ∈ restrictSupport K (S.escalier : Set (σ →₀ ℕ)) :=
        (mem_restrictSupport_iff K).2 fun α hα ↦ hstd_lt α
          (m.mem_standardMonomialsFinset.2 (((mem_restrictSupport_iff K).1 hr_supp_std) hα)) <| by
            have hlt := (show (m.toSyn α : WithBot m.syn) ≤ m.toWithBotSyn (m.withBotDegree r_star)
              by simpa [m.toWithBotSyn_apply_coe] using m.le_withBotDegree hα).trans_lt hr_deg_lt
            rwa [hdeg_mon, m.toWithBotSyn_apply_coe, WithBot.coe_lt_coe] at hlt
      have hIS := (isNewtonBasis_of_unitriangular hinv.len_newton hinv.unitri
        (Ξ := S.pivots.toFinset) (fun _ ↦ List.mem_toFinset.symm)).isInterpolationSpace
      have hp_eq_r : p = r_star := hIS.eq_of_sub_mem_vanishingIdeal
        (bmNewtonInterpolant_mem_span _ _ _) ((bmPreprocessedInv_span_newton hinv).symm ▸ hr_in_esc)
        (mem_vanishingIdeal_iff.2 fun ξ hξ ↦ by
          have hξ_piv : ξ ∈ S.pivots := List.mem_toFinset.1 (Finset.mem_coe.1 hξ)
          have h0 := mem_vanishingIdeal_iff.1 hr_sub_mem ξ (hinv.pivots_mem ξ hξ_piv)
          rw [map_sub, sub_eq_zero] at h0
          rw [map_sub, aeval_bmNewtonInterpolant_eq hinv.len_newton hinv.unitri _ hξ_piv, ← h0,
            sub_self])
      have hu_mem_I : u ∈ I := (show u = monomial t 1 - r_star from
        hp_eq_r ▸ bmNewtonReduce_eq_sub_bmNewtonInterpolant _ _ _) ▸ hr_sub_mem
      exact hu_ξ_ne (mem_vanishingIdeal_iff.1 hu_mem_I ξ_next ((henum ξ_next).1 hξ_enum))
    set q_next : MvPolynomial σ K := C (aeval ξ_next u)⁻¹ * u
    set L' := S.border.erase t
    set cand := ((Finset.univ : Finset σ).image (fun i ↦ t + Finsupp.single i 1)).filter
      (fun γ ↦ (∀ β ∈ L', ¬ (β ≤ γ)) ∧ (∀ g ∈ S.groebner, ¬ (m.degree g ≤ γ)))
    have hcinv_ne : C (aeval ξ_next u)⁻¹ ≠ (0 : MvPolynomial σ K) :=
      C_ne_zero.2 (inv_ne_zero hu_ξ_ne)
    have hq_ne_zero : q_next ≠ 0 := mul_ne_zero hcinv_ne hu_monic.ne_zero
    have hq_deg : m.degree q_next = t := by
      rw [m.degree_mul hcinv_ne hu_monic.ne_zero, m.degree_C, zero_add, hu_deg]
    have hu_supp_ins : u ∈ restrictSupport K ((insert t S.escalier : Finset _) : Set _) := by
      rw [mem_restrictSupport_iff]; intro α hα
      have hu_eq : u = monomial t 1 - p := bmNewtonReduce_eq_sub_bmNewtonInterpolant _ _ _
      rw [hu_eq] at hα
      rcases Finset.mem_union.1 (support_sub σ _ _ hα) with hαm | hαp
      · rw [Finset.mem_singleton.1 (support_monomial_subset hαm)]
        exact Finset.mem_coe.2 (Finset.mem_insert_self t _)
      · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (hp_supp α hαp).1)
    have hq_supp_ins : q_next ∈ restrictSupport K ((insert t S.escalier : Finset _) : Set _) := by
      dsimp only [q_next]; rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hu_supp_ins
    have hesc_sub_next : insert t S.escalier ⊆ m.standardMonomialsFinset Ξ :=
      Finset.insert_subset_iff.2 ⟨ht_std, hinv.esc_sub⟩
    have hcard_esc_lt : S.escalier.card < Ξ.card := by
      simpa [m.card_standardMonomialsFinset] using Finset.card_lt_card
        (Finset.ssubset_iff_of_subset hinv.esc_sub |>.2 ⟨t, ht_std, ht_not_esc⟩)
    have hcand_card : cand.card ≤ Fintype.card σ :=
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
    have hborder_card : (L' ∪ cand).card + 1 ≤ S.border.card + Fintype.card σ := by
      have hu_le : (L' ∪ cand).card ≤ L'.card + cand.card := Finset.card_union_le _ _
      have he_eq : L'.card + 1 = S.border.card := Finset.card_erase_add_one ht_mem; omega
    have ht_lt_shift : ∀ i : σ, t ≺[m] t + Finsupp.single i 1 := fun i ↦
      lt_of_le_of_ne (m.toSyn_monotone le_self_add) (m.toSyn.injective.ne fun heq ↦ by
        simpa using congr_arg (fun f : σ →₀ ℕ ↦ f i) heq)
    have ht_lt_next_border : ∀ β ∈ L' ∪ cand, t ≺[m] β := fun β hβ ↦ by
      rcases Finset.mem_union.1 hβ with hβL | hβc
      · exact ht_lt_erase β hβL
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hβc).1; exact ht_lt_shift i
    have hcand_not_esc : ∀ i : σ, t + Finsupp.single i 1 ∉ insert t S.escalier := fun i hmem ↦ by
      rcases Finset.mem_insert.1 hmem with heq | hesc
      · exact (ht_lt_shift i).ne (congrArg m.toSyn heq.symm)
      · have hnot_N₀ : t + Finsupp.single i 1 ∉ N₀ := fun hN ↦ ht_not_N₀ <| by
          have hN₀_span : IsDegreeReducingSpace m Ξ'
              (Submodule.span K ((fun α ↦ monomial α (1 : K)) '' (N₀ : Set (σ →₀ ℕ)))) := by
            rwa [← restrictSupport_eq_span]
          have hN_low : IsLowerSet (N₀ : Set (σ →₀ ℕ)) := by
            rw [eq_standardMonomials_of_isDegreeReducingSpace_span_monomial hN₀_span]
            exact m.isLowerSet_standardMonomials _
          exact hN_low le_self_add hN
        exact not_lt_of_ge (ht_lt_shift i).le (hinv.tail_lt_border _ hesc hnot_N₀ t ht_mem)
    refine ⟨?_, ?_, ?_⟩
    · refine
        { zero_mem := hinv.zero_mem,
          init_sub := Finset.Subset.trans hinv.init_sub (Finset.subset_insert _ _),
          esc_sub := hesc_sub_next, esc_lower := hlower_ins,
          card_esc := by
            rw [Finset.card_insert_of_notMem ht_not_esc, List.length_append, List.length_singleton,
              hinv.card_esc],
          pivots_prefix := hinv.pivots_prefix.trans (List.prefix_append _ _),
          pivots_mem := fun ξ hξ ↦ by
            rcases List.mem_append.1 hξ with hξS | hξ1
            · exact hinv.pivots_mem ξ hξS
            · exact List.mem_singleton.1 hξ1 ▸ (henum ξ_next).1 hξ_enum,
          len_newton := by simp [hinv.len_newton],
          newton_prefix := hinv.newton_prefix.trans (List.prefix_append _ _),
          unitri := fun i j hij ↦ by
            dsimp only at i j ⊢
            have hi_bound : i.val < S.pivots.length + 1 := by simpa using i.isLt
            have hj_bound : j.val < S.pivots.length + 1 := by simpa using j.isLt
            have hj_new : j.val < (S.newton ++ [q_next]).length := by
              simp [← hinv.len_newton, hj_bound]
            by_cases hj : j.val < S.pivots.length
            · have hi : i.val < S.pivots.length := lt_of_le_of_lt hij hj
              rw [List.getElem_append_left hi,
                show (S.newton ++ [q_next])[j.val]'hj_new =
                    S.newton[j.val]'(hinv.len_newton ▸ hj) from
                  List.getElem_append_left (hinv.len_newton ▸ hj)]
              have heq_iff : (i = j) ↔ ((⟨i.val, hi⟩ : Fin S.pivots.length) = ⟨j.val, hj⟩) := by
                simp [Fin.ext_iff]
              simpa [heq_iff] using hinv.unitri ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
            · have hj_eq : j.val = S.pivots.length := by omega
              have hnj : (S.newton ++ [q_next])[j.val]'hj_new = q_next := by
                have hj_n : j.val = S.newton.length := hj_eq.trans hinv.len_newton; simp [hj_n]
              rw [hnj]
              by_cases hi : i.val < S.pivots.length
              · have hne : i ≠ j := fun h ↦ by subst h; omega
                rw [ite_eq_right hne, List.getElem_append_left hi]; dsimp only [q_next]
                rw [map_mul, aeval_bmNewtonReduce_eq_zero hinv.len_newton hinv.unitri _
                  (List.getElem_mem hi), mul_zero]
              · have hi_eq : i.val = S.pivots.length := by omega
                rw [ite_eq_left (Fin.ext (hi_eq.trans hj_eq.symm)),
                  show (S.pivots ++ [ξ_next])[i.val] = ξ_next by simp [hi_eq]]
                dsimp only [q_next]
                rw [map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
                  inv_mul_cancel₀ hu_ξ_ne],
          newton_supp := fun j ↦ by
            dsimp only at j ⊢
            by_cases hj : j.val < S.newton.length
            · rw [List.getElem_append_left hj]
              exact restrictSupport_mono K
                (Finset.coe_subset.2 (Finset.subset_insert t S.escalier))
                (hinv.newton_supp ⟨j.val, hj⟩)
            · have hj_eq : j.val = S.newton.length := by have := j.isLt; simp at this; omega
              simpa [hj_eq] using hq_supp_ins,
          tail_ne_zero := fun s hs ↦ by
            dsimp only at hs ⊢
            by_cases hlt : pivots₀.length + s < S.newton.length
            · rw [List.getElem_append_left hlt]; exact hinv.tail_ne_zero s hlt
            · have heq : pivots₀.length + s = S.newton.length := by simp at hs; omega
              simpa [heq] using hq_ne_zero,
          tail_deg_notMem := fun s hs ↦ by
            dsimp only at hs ⊢
            by_cases hlt : pivots₀.length + s < S.newton.length
            · rw [List.getElem_append_left hlt]; exact hinv.tail_deg_notMem s hlt
            · have heq : pivots₀.length + s = S.newton.length := by simp at hs; omega
              simpa [heq, hq_deg] using ht_not_N₀,
          tail_strictMono := fun s₁ s₂ hlt hs₂ ↦ by
            dsimp only at hs₂ ⊢
            have hs₁_lt : pivots₀.length + s₁ < S.newton.length := by simp at hs₂; omega
            rw [List.getElem_append_left hs₁_lt]
            by_cases hs₂_lt : pivots₀.length + s₂ < S.newton.length
            · rw [List.getElem_append_left hs₂_lt]; exact hinv.tail_strictMono s₁ s₂ hlt hs₂_lt
            · have heq : pivots₀.length + s₂ = S.newton.length := by simp at hs₂; omega
              have hns₂ : (S.newton ++ [q_next])[pivots₀.length + s₂] = q_next := by simp [heq]
              rw [hns₂, hq_deg]
              exact hinv.tail_lt_border _
                (((mem_restrictSupport_iff K).1 (hinv.newton_supp ⟨pivots₀.length + s₁, hs₁_lt⟩))
                  (m.degree_mem_support (hinv.tail_ne_zero s₁ hs₁_lt)))
                (hinv.tail_deg_notMem s₁ hs₁_lt) t ht_mem,
          disjoint_border := Finset.disjoint_left.2 fun β hβ hβe ↦ by
            rcases Finset.mem_union.1 hβ with hβL | hβc
            · rcases Finset.mem_insert.1 hβe with rfl | hβS
              · exact Finset.ne_of_mem_erase hβL rfl
              · exact Finset.disjoint_left.1 hinv.disjoint_border
                  (Finset.mem_of_mem_erase hβL) hβS
            · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hβc).1
              exact hcand_not_esc i hβe,
          border_irred := fun β hβ g hg ↦ by
            rcases Finset.mem_union.1 hβ with hβL | hβc
            · exact hinv.border_irred β (Finset.mem_of_mem_erase hβL) g hg
            · exact (Finset.mem_filter.1 hβc).2.2 g hg,
          compl_div := fun γ hγ ↦ by
            have hγ_ne_t : γ ≠ t := fun h ↦ hγ (h ▸ Finset.mem_insert_self t _)
            rcases hinv.compl_div γ (fun h ↦ hγ (Finset.mem_insert_of_mem h)) with
                ⟨w, hw, hwγ⟩ | ⟨g, hg, hgγ⟩
            · rcases eq_or_ne w t with rfl | hw_ne_t
              · obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.1 fun hsub : γ - t = 0 ↦
                  hγ_ne_t (le_antisymm (tsub_eq_zero_iff_le.1 hsub) hwγ)
                have hshift_le : t + Finsupp.single i₀ 1 ≤ γ := fun j ↦ by
                  rcases eq_or_ne j i₀ with rfl | hji
                  · simp only [add_apply, Finsupp.single_eq_same]
                    have hsub_i : (γ - t) j ≠ 0 := by simpa using hi₀
                    have := hwγ j; rw [Finsupp.tsub_apply] at hsub_i; omega
                  · simp [hji, hwγ j]
                by_cases hcond :
                    (∀ β ∈ L', ¬ (β ≤ t + Finsupp.single i₀ 1)) ∧
                      (∀ g ∈ S.groebner, ¬ (m.degree g ≤ t + Finsupp.single i₀ 1))
                · exact Or.inl ⟨t + Finsupp.single i₀ 1, Finset.mem_union_right _
                    (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i₀), hcond⟩),
                    hshift_le⟩
                · push Not at hcond
                  by_cases hL_div : ∃ β ∈ L', β ≤ t + Finsupp.single i₀ 1
                  · obtain ⟨β, hβL, hβs⟩ := hL_div
                    exact Or.inl ⟨β, Finset.mem_union_left _ hβL, hβs.trans hshift_le⟩
                  · push Not at hL_div
                    obtain ⟨g, hg, hgs⟩ := hcond hL_div
                    exact Or.inr ⟨g, hg, hgs.trans hshift_le⟩
              · exact Or.inl ⟨w, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hw_ne_t, hw⟩), hwγ⟩
            · exact Or.inr ⟨g, hg, hgγ⟩,
          tail_lt_border := fun α hα hnot β hβ ↦ by
            rcases Finset.mem_insert.1 hα with rfl | hαS
            · exact ht_lt_next_border β hβ
            · exact (hinv.tail_lt_border α hαS hnot t ht_mem).trans (ht_lt_next_border β hβ),
          groebner_lt_border := fun g hg β hβ ↦
            (hinv.groebner_lt_border g hg t ht_mem).trans (ht_lt_next_border β hβ),
          groebner_mem := hinv.groebner_mem, groebner_monic := hinv.groebner_monic,
          groebner_rem_supp := fun g hg α hα ↦
            ⟨Finset.mem_insert_of_mem (hinv.groebner_rem_supp g hg α hα).1,
             (hinv.groebner_rem_supp g hg α hα).2⟩,
          groebner_antichain := hinv.groebner_antichain }
    · apply Prod.Lex.left; dsimp only
      have hcard_ins : (insert t S.escalier).card = S.escalier.card + 1 :=
        Finset.card_insert_of_notMem ht_not_esc
      change Ξ.card - (insert t S.escalier).card < Ξ.card - S.escalier.card
      rw [hcard_ins]; omega
    · simp only [bmStepBound_def]
      have hcard_ins : (insert t S.escalier).card = S.escalier.card + 1 :=
        Finset.card_insert_of_notMem ht_not_esc
      change (Fintype.card σ + 1) * (Ξ.card - (insert t S.escalier).card) + (L' ∪ cand).card <
        (Fintype.card σ + 1) * (Ξ.card - S.escalier.card) + S.border.card
      rw [hcard_ins]
      have hsub : Ξ.card - (S.escalier.card + 1) + 1 = Ξ.card - S.escalier.card := by omega
      have hmul : (Fintype.card σ + 1) * (Ξ.card - S.escalier.card) =
          (Fintype.card σ + 1) * (Ξ.card - (S.escalier.card + 1)) + (Fintype.card σ + 1) := by
        rw [← hsub, Nat.mul_add, mul_one]
      omega

private lemma bmPreprocessedInv_halted {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {Ξ : Finset (σ → K)} {N₀ : Finset (σ →₀ ℕ)} {pivots₀ : List (σ → K)}
    {Q₀ : List (MvPolynomial σ K)} {S : BuchbergerMollerState σ K}
    (hinv : bmPreprocessedInv m Ξ N₀ pivots₀ Q₀ S) (hL : S.border = ∅) :
    m.IsReducedGroebnerBasis (S.groebner : Set (MvPolynomial σ K))
      (vanishingIdeal K (Ξ : Set (σ → K))) ∧
    S.escalier = m.standardMonomialsFinset Ξ ∧
    S.pivots.Nodup ∧ (∀ x, x ∈ S.pivots ↔ x ∈ Ξ) ∧ S.pivots.length = Ξ.card ∧
    Submodule.span K {q | q ∈ S.newton} = escalierSubmodule m Ξ := by
  classical
  have hdiv_all : ∀ γ : σ →₀ ℕ, γ ∉ S.escalier → ∃ g ∈ S.groebner, m.degree g ≤ γ := fun γ hγ ↦ by
    rcases hinv.compl_div γ hγ with ⟨β, hβ, -⟩ | hg
    · simp [hL] at hβ
    · exact hg
  have hesc_eq : S.escalier = m.standardMonomialsFinset Ξ := by
    refine Finset.Subset.antisymm hinv.esc_sub fun γ hγ ↦ by_contra fun hnot ↦ ?_
    obtain ⟨g, hg, hdeg⟩ := hdiv_all γ hnot
    exact (m.mem_standardMonomials_iff.1 (m.mem_standardMonomialsFinset.1 hγ))
      g (hinv.groebner_mem g hg) (hinv.groebner_monic g hg).ne_zero hdeg
  have hGB : m.IsGroebnerBasis (S.groebner : Set (MvPolynomial σ K))
      (vanishingIdeal K (Ξ : Set (σ → K))) := by
    refine (m.isGroebnerBasis_iff_forall_exists_degree_le_degree
      fun g hg _ ↦ by rw [(hinv.groebner_monic g hg).leadingCoeff_eq_one]; exact isUnit_one).2
      ⟨fun g hg ↦ hinv.groebner_mem g hg, fun p hp hp0 ↦ ?_⟩
    have hnot_std : m.degree p ∉ m.standardMonomialsFinset Ξ := fun hstd ↦
      (m.mem_standardMonomials_iff.1 (m.mem_standardMonomialsFinset.1 hstd)) p hp hp0 le_rfl
    obtain ⟨g, hg, hdeg⟩ := hdiv_all (m.degree p) (hesc_eq.symm ▸ hnot_std)
    exact ⟨g, hg, (hinv.groebner_monic g hg).ne_zero, hdeg⟩
  have hRGB : m.IsReducedGroebnerBasis (S.groebner : Set (MvPolynomial σ K))
      (vanishingIdeal K (Ξ : Set (σ → K))) :=
    { isGroebnerBasis := hGB, ne_zero := fun g hg ↦ (hinv.groebner_monic g hg).ne_zero,
      monic := fun g hg ↦ hinv.groebner_monic g hg,
      not_degree_le := fun g hg c hc h hh hne hle ↦ by
        rw [show g = monomial (m.degree g) 1 + (g - monomial (m.degree g) 1) by ring] at hc
        rcases Finset.mem_union.1 (support_add hc) with hcm | hcr
        · rw [Finset.mem_singleton.1 (support_monomial_subset hcm)] at hle
          exact hinv.groebner_antichain g hg h hh hne hle
        · exact (m.mem_standardMonomials_iff.1 (m.mem_standardMonomialsFinset.1
            (hesc_eq ▸ (hinv.groebner_rem_supp g hg c hcr).1)))
            h (hinv.groebner_mem h hh) (hinv.groebner_monic h hh).ne_zero hle }
  have hpiv_nodup : S.pivots.Nodup := nodup_of_unitriangular hinv.len_newton hinv.unitri
  have hpiv_len : S.pivots.length = Ξ.card := by
    rw [← hinv.card_esc, hesc_eq, m.card_standardMonomialsFinset]
  have hpiv_finset : S.pivots.toFinset = Ξ := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ hinv.pivots_mem x (List.mem_toFinset.1 hx))
    (by rw [List.toFinset_card_of_nodup hpiv_nodup, hpiv_len])
  exact ⟨hRGB, hesc_eq, hpiv_nodup, fun x ↦ by rw [← List.mem_toFinset, hpiv_finset], hpiv_len,
    by rw [bmPreprocessedInv_span_newton hinv, hesc_eq, m.coe_standardMonomialsFinset]; rfl⟩

private lemma bmPreprocessedInv_iterate_eventually_empty {σ K : Type*} [Fintype σ] [Field K]
    {m : MonomialOrder σ} {Ξ Ξ' : Finset (σ → K)} {enumΞ : List (σ → K)} {N₀ : Finset (σ →₀ ℕ)}
    {pivots₀ : List (σ → K)} {Q₀ : List (MvPolynomial σ K)} (henum : ∀ x, x ∈ enumΞ ↔ x ∈ Ξ)
    (hpiv_mem : ∀ x, x ∈ pivots₀ ↔ x ∈ Ξ')
    (hN₀ : IsDegreeReducingSpace m Ξ' (restrictSupport K (N₀ : Set (σ →₀ ℕ))))
    (hlen₀ : pivots₀.length = Q₀.length)
    (hQ₀_supp : ∀ j : Fin Q₀.length, Q₀[j.val] ∈ restrictSupport K (N₀ : Set (σ →₀ ℕ)))
    (hQ₀_tri : ∀ i j : Fin pivots₀.length, i ≤ j →
      aeval pivots₀[i.val] (Q₀[j.val]'(hlen₀ ▸ j.isLt)) = if i = j then 1 else 0) :
    ∀ B : ℕ, ∀ S : BuchbergerMollerState σ K,
      bmPreprocessedInv m Ξ N₀ pivots₀ Q₀ S → bmStepBound σ Ξ S ≤ B →
        bmPreprocessedInv m Ξ N₀ pivots₀ Q₀ ((m.bmStep enumΞ)^[B] S) ∧
          ((m.bmStep enumΞ)^[B] S).border = ∅ := by
  classical
  intro B; induction B with
  | zero =>
      intro S hinv hB
      simp only [Nat.le_zero, bmStepBound_def, Nat.add_eq_zero_iff, Finset.card_eq_zero] at hB
      exact ⟨hinv, hB.2⟩
  | succ B ih =>
      intro S hinv hB
      by_cases hL : S.border.Nonempty
      · obtain ⟨hinv', -, hlt⟩ :=
          bmPreprocessedInv_step henum hpiv_mem hN₀ hlen₀ hQ₀_supp hQ₀_tri hinv hL
        rw [Function.iterate_succ_apply]
        exact ih (m.bmStep enumΞ S) hinv' (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hB))
      · have hemp := Finset.not_nonempty_iff_eq_empty.1 hL
        rw [m.iterate_bmStep_of_border_eq_empty enumΞ hemp]; exact ⟨hinv, hemp⟩

/-- **Preprocessed Buchberger--Möller Termination and Step-Invariant Theorem**. Starting from
`bmPreprocessedInit N₀ pivots₀ Q₀` for a nonempty subset `Ξ' ⊆ Ξ` whose `N₀`-supported space is
`m`-degree-reducing and spanned by an upper-unitriangular basis `Q₀` on `pivots₀`, every
non-halted step strictly decreases the lexicographic measure
`(Ξ.card - S.escalier.card, S.border.card)` and the explicit bound `bmStepBound σ Ξ S`, halting in
at most `bmStepBound σ Ξ (bmPreprocessedInit N₀ pivots₀ Q₀)` steps. -/
theorem bmStep_measure_lt_of_preprocessed {σ K : Type*} [Fintype σ] [Field K]
    (m : MonomialOrder σ) {Ξ Ξ' : Finset (σ → K)} {enumΞ : List (σ → K)}
    {N₀ : Finset (σ →₀ ℕ)} {pivots₀ : List (σ → K)} {Q₀ : List (MvPolynomial σ K)}
    (henum : ∀ x, x ∈ enumΞ ↔ x ∈ Ξ) (hΞ' : Ξ' ⊆ Ξ) (hne : Ξ'.Nonempty)
    (hpiv_mem : ∀ x, x ∈ pivots₀ ↔ x ∈ Ξ')
    (hN₀ : IsDegreeReducingSpace m Ξ' (restrictSupport K (N₀ : Set (σ →₀ ℕ))))
    (hlen₀ : pivots₀.length = Q₀.length)
    (hQ₀_supp : ∀ j : Fin Q₀.length, Q₀[j.val] ∈ restrictSupport K (N₀ : Set (σ →₀ ℕ)))
    (hQ₀_tri : ∀ i j : Fin pivots₀.length, i ≤ j →
      aeval pivots₀[i.val] (Q₀[j.val]'(hlen₀ ▸ j.isLt)) = if i = j then 1 else 0)
    (k : ℕ)
    (hL : (((m.bmStep enumΞ)^[k] (bmPreprocessedInit N₀ pivots₀ Q₀)).border).Nonempty) :
    let S_k := (m.bmStep enumΞ)^[k] (bmPreprocessedInit N₀ pivots₀ Q₀)
    let S_next := (m.bmStep enumΞ)^[k + 1] (bmPreprocessedInit N₀ pivots₀ Q₀)
    Prod.Lex (· < ·) (· < ·)
      (Ξ.card - S_next.escalier.card, S_next.border.card)
      (Ξ.card - S_k.escalier.card, S_k.border.card) ∧
    bmStepBound σ Ξ S_next < bmStepBound σ Ξ S_k := by
  have hinv_k : bmPreprocessedInv m Ξ N₀ pivots₀ Q₀
      ((m.bmStep enumΞ)^[k] (bmPreprocessedInit N₀ pivots₀ Q₀)) := by
    induction k with
    | zero => exact bmPreprocessedInv_init hΞ' hne hpiv_mem hN₀ hlen₀ hQ₀_supp hQ₀_tri
    | succ j ih =>
        rw [Function.iterate_succ_apply'] at hL ⊢
        by_cases hLj : (((m.bmStep enumΞ)^[j] (bmPreprocessedInit N₀ pivots₀ Q₀)).border).Nonempty
        · exact (bmPreprocessedInv_step henum hpiv_mem hN₀ hlen₀ hQ₀_supp hQ₀_tri
            (ih hLj) hLj).1
        · have hemp := Finset.not_nonempty_iff_eq_empty.1 hLj
          rw [m.bmStep_of_border_eq_empty enumΞ hemp] at hL
          exact absurd hL hLj
  dsimp only
  rw [Function.iterate_succ_apply']
  have hstep := bmPreprocessedInv_step henum hpiv_mem hN₀ hlen₀ hQ₀_supp hQ₀_tri hinv_k hL
  exact ⟨hstep.2.1, hstep.2.2⟩

/-- **Preprocessed Buchberger--Möller Correctness Theorem**
. When `bmRun` is executed from
`bmPreprocessedInit N₀ pivots₀ Q₀` on an enumeration `enumΞ` of `Ξ` seeded from a nonempty subset
`Ξ' ⊆ Ξ`:
1. The loop halts (`border = ∅`) by `bmRun`.
2. `(bmRun...).groebner` is the unique reduced monic `m`-Gröbner basis of `vanishingIdeal K Ξ`,
   with pairwise incomparable leading exponents.
3. `(bmRun...).escalier = m.standardMonomialsFinset Ξ`, decomposing as `N₀` disjointly union the
   strictly `m`-increasing tail leading exponents `m.degree Q[r₀ + s]`.
4. `(bmRun...).pivots` is a duplicate-free enumeration of `Ξ` extending `pivots₀`, and
   `(bmRun...).newton` extends `Q₀` to an upper-unitriangular `K`-basis of `escalierSubmodule m Ξ`
   (bundled as `MvPolynomial.IsNewtonBasis`). -/
theorem bmRun_preprocessed_correct {σ K : Type*} [Fintype σ] [DecidableEq (σ →₀ ℕ)] [Field K]
    (m : MonomialOrder σ) {Ξ Ξ' : Finset (σ → K)} {enumΞ : List (σ → K)}
    {N₀ : Finset (σ →₀ ℕ)} {pivots₀ : List (σ → K)} {Q₀ : List (MvPolynomial σ K)}
    (henum : ∀ x, x ∈ enumΞ ↔ x ∈ Ξ) (hΞ' : Ξ' ⊆ Ξ) (hne : Ξ'.Nonempty)
    (hpiv_mem : ∀ x, x ∈ pivots₀ ↔ x ∈ Ξ')
    (hN₀ : IsDegreeReducingSpace m Ξ' (restrictSupport K (N₀ : Set (σ →₀ ℕ))))
    (hlen₀ : pivots₀.length = Q₀.length)
    (hQ₀_supp : ∀ j : Fin Q₀.length, Q₀[j.val] ∈ restrictSupport K (N₀ : Set (σ →₀ ℕ)))
    (hQ₀_tri : ∀ i j : Fin pivots₀.length, i ≤ j →
      aeval pivots₀[i.val] (Q₀[j.val]'(hlen₀ ▸ j.isLt)) = if i = j then 1 else 0) :
    let S_out := m.bmRun enumΞ (bmPreprocessedInit N₀ pivots₀ Q₀)
    S_out.border = ∅ ∧
    m.IsReducedGroebnerBasis (S_out.groebner : Set (MvPolynomial σ K))
      (vanishingIdeal K (Ξ : Set (σ → K))) ∧
    (∀ g ∈ S_out.groebner, ∀ h ∈ S_out.groebner, h ≠ g → ¬ m.degree h ≤ m.degree g) ∧
    S_out.escalier = m.standardMonomialsFinset Ξ ∧
    pivots₀ <+: S_out.pivots ∧
    Q₀ <+: S_out.newton ∧
    S_out.pivots.Nodup ∧
    (∀ x, x ∈ S_out.pivots ↔ x ∈ Ξ) ∧
    S_out.pivots.length = Ξ.card ∧
    Submodule.span K {q | q ∈ S_out.newton} = escalierSubmodule m Ξ ∧
    ∃ (hlen : S_out.pivots.length = S_out.newton.length)
      (hnodup : S_out.pivots.Nodup) (hmem : ∀ x, x ∈ S_out.pivots ↔ x ∈ Ξ)
      (hpiv_le : pivots₀.length ≤ S_out.newton.length),
      IsNewtonBasis Ξ (escalierSubmodule m Ξ)
        (fun j : Fin S_out.pivots.length ↦ S_out.newton[j.val]'(hlen ▸ j.isLt))
        (pivotsEquivOfNodup hnodup hmem) ∧
      (∀ i j : Fin S_out.pivots.length, i ≤ j →
        aeval S_out.pivots[i.val] (S_out.newton[j.val]'(hlen ▸ j.isLt)) = if i = j then 1 else 0) ∧
      (∀ s₁ s₂ : ℕ, (hlt : s₁ < s₂) → (hs₂ : pivots₀.length + s₂ < S_out.newton.length) →
        m.degree (S_out.newton[pivots₀.length + s₁]'(lt_trans (Nat.add_lt_add_left hlt _) hs₂)) ≺[m]
          m.degree S_out.newton[pivots₀.length + s₂]) ∧
      (∀ s : ℕ, (hs : pivots₀.length + s < S_out.newton.length) →
        m.degree S_out.newton[pivots₀.length + s] ∉ N₀ ∧
          m.degree S_out.newton[pivots₀.length + s] ∈ m.standardMonomialsFinset Ξ) ∧
      Disjoint N₀
        ((Finset.univ : Finset (Fin (S_out.newton.length - pivots₀.length))).image
          (fun s ↦ m.degree (S_out.newton[pivots₀.length + s.val]'(by omega)))) ∧
      m.standardMonomialsFinset Ξ = N₀ ∪
        ((Finset.univ : Finset (Fin (S_out.newton.length - pivots₀.length))).image
          (fun s ↦ m.degree (S_out.newton[pivots₀.length + s.val]'(by omega)))) := by
  classical
  have hinv₀ := bmPreprocessedInv_init hΞ' hne hpiv_mem hN₀ hlen₀ hQ₀_supp hQ₀_tri
  have heq_Ξ : enumΞ.toFinset = Ξ := by ext x; simp [henum]
  have hrun : m.bmRun enumΞ (bmPreprocessedInit N₀ pivots₀ Q₀) =
      (m.bmStep enumΞ)^[bmStepBound σ Ξ (bmPreprocessedInit N₀ pivots₀ Q₀)]
        (bmPreprocessedInit N₀ pivots₀ Q₀) := by rw [m.bmRun_def, heq_Ξ]
  obtain ⟨hinv_out, hemp⟩ := bmPreprocessedInv_iterate_eventually_empty henum hpiv_mem hN₀ hlen₀
    hQ₀_supp hQ₀_tri (bmStepBound σ Ξ (bmPreprocessedInit N₀ pivots₀ Q₀))
    (bmPreprocessedInit N₀ pivots₀ Q₀) hinv₀ le_rfl
  have hinv_run := hrun ▸ hinv_out
  have hemp_run : (m.bmRun enumΞ (bmPreprocessedInit N₀ pivots₀ Q₀)).border = ∅ := hrun ▸ hemp
  obtain ⟨hRGB, hesc_eq, hpiv_nodup, hpiv_Ξ, hpiv_len, hspan_esc⟩ :=
    bmPreprocessedInv_halted hinv_run hemp_run
  obtain ⟨hdisj_tail, hunion_tail⟩ := bmPreprocessedInv_escalier_eq_union_tail hinv_run
    (by simpa [bmPreprocessedInit_def] using hinv₀.card_esc)
  have hpiv_le :
      pivots₀.length ≤ (m.bmRun enumΞ (bmPreprocessedInit N₀ pivots₀ Q₀)).newton.length :=
    hinv_run.len_newton ▸ hinv_run.pivots_prefix.length_le
  refine ⟨hemp_run, hRGB, hinv_run.groebner_antichain, hesc_eq, hinv_run.pivots_prefix,
    hinv_run.newton_prefix, hpiv_nodup, hpiv_Ξ, hpiv_len, hspan_esc, hinv_run.len_newton,
    hpiv_nodup, hpiv_Ξ, hpiv_le,
    hspan_esc ▸ isNewtonBasis_of_unitriangular hinv_run.len_newton hinv_run.unitri hpiv_Ξ,
    hinv_run.unitri, hinv_run.tail_strictMono,
    fun s hs ↦ ⟨hinv_run.tail_deg_notMem s hs, hesc_eq ▸
      ((mem_restrictSupport_iff K).1 (hinv_run.newton_supp ⟨pivots₀.length + s, hs⟩))
        (m.degree_mem_support (hinv_run.tail_ne_zero s hs))⟩,
    hdisj_tail, hesc_eq ▸ hunion_tail⟩

end PreprocessedCorrectness


end MonomialOrder
