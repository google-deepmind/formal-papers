module

public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Quadratic Multilinear Polynomial Forms, Posiforms, Autarkies, and the Roof-Dual Bound

General optimization infrastructure for quadratic multilinear polynomial forms
(`QuadIndex`, `evalQuadForm`), quadratic posiform representations (`PosiformTerm`, `evalLiteral`,
`evalPosiform`, `IsPosiformNonneg`, `IsPosiformRep`), exact multilinear expansion
(`posiformToQuad`), posiform autarkies (`IsAutarky`, `extendAssign`, `unionAssign`,
`maxAutarkyDomain`, `allPosiformAutarkyDomain`), partial optimality (`IsPartiallyOptimal`), and
the roof-dual bound (`roofDualBound`, `IsRoofDualOptimal`), built on `Optimization.Qubo.Basic` and
canonical `Mathlib` carriers (`Finset`, `Fintype`, `Matrix`, `IsGreatest`, and `sSup`).

## Main declarations

- **Quadratic multilinear polynomial forms & QUBO**: `QuadIndex`, `QuadIndex.empty`,
  `QuadIndex.single`, `QuadIndex.pair`, `QuadIndex.pair_comm`,
  `QuadIndex.eq_empty_or_single_or_pair`, `evalQuadForm`, `evalQuadForm_zero`,
  `evalQuadForm_eq_split`, `evalQuadForm_eq_on_binary_iff` (Hammer–Rudeanu uniqueness),
  `IsQuadMinSol`, `exists_isQuadMinSol`, `quadToMatrix`, `quadToMatrix_isSymm`,
  `evalQuadForm_eq_quboObj`, `isQuadMinSol_iff_isQUBOMinSol`, `IsPartiallyOptimal`.
- **Quadratic posiforms and multilinear expansion**: `PosiformTerm`, `PosiformTerm.empty`,
  `PosiformTerm.single`, `PosiformTerm.pair`, `PosiformTerm.pair_comm`,
  `PosiformTerm.single_ne_empty`, `PosiformTerm.pair_ne_empty`, `PosiformTerm.single_ne_pair`,
  `PosiformTerm.eq_empty_or_single_or_pair`, `evalLiteral`, `evalLiteral_nonneg`,
  `evalLiteral_le_one`, `evalPosiform`, `evalPosiform_eq_split`, `sum_posiformTerm_pair_fiber`,
  `evalPosiform_eq_split_pair`, `IsPosiformNonneg`, `IsPosiformRep`, `termQuadCoeff`,
  `posiformToQuad`, `evalQuadForm_posiformToQuad`, `isPosiformRep_iff_posiformToQuad_eq`,
  `exists_isPosiformRep`, `posiformConst_le_evalPosiform`, `posiformConst_le_evalQuadForm`,
  `bddAbove_posiformConst`.
- **Autarkies, maximal autarky domains, and roof-dual bound**: `IsAutarky`, `isAutarky_empty`,
  `extendAssign`, `isBinaryVec_extendAssign`, `IsAutarky.evalPosiform_extendAssign_le`,
  `IsAutarky.isPartiallyOptimal` (Boros–Hammer partial optimality), `unionAssign`,
  `IsAutarky.union`, `IsAutarky.exists_union`, `maxAutarkyDomain`, `mem_maxAutarkyDomain_iff`,
  `subset_maxAutarkyDomain_of_isAutarky`, `exists_isAutarky_maxAutarkyDomain`,
  `isGreatest_maxAutarkyDomain`, `allPosiformAutarkyDomain`, `mem_allPosiformAutarkyDomain_iff`,
  `maxAutarkyDomain_subset_allPosiformAutarkyDomain`, `roofDualBound`,
  `posiformConst_le_roofDualBound`, `roofDualBound_le_of_isBinaryVec`, `IsRoofDualOptimal`.
-/

@[expose] public section

namespace Optimization.Qubo

/-! ### Quadratic multilinear polynomial forms and QUBO -/

section QuadIndex

variable {V : Type*}

/-- Index type `{S ⊆ V : |S| ≤ 2}` of constant, unary, and pairwise monomials on `V`. -/
abbrev QuadIndex (V : Type*) := {S : Finset V // S.card ≤ 2}

namespace QuadIndex

/-- The empty subset `∅` indexing the constant term of a quadratic multilinear form. -/
def empty : QuadIndex V := ⟨∅, by simp⟩

/-- The singleton subset `{v}` indexing the linear term in `x v`. -/
def single (v : V) : QuadIndex V := ⟨{v}, by simp⟩

/-- The unordered pair `{u, v}` indexing the bilinear term `x u * x v` for distinct `u ≠ v`. -/
def pair {u v : V} [DecidableEq V] (h : u ≠ v) : QuadIndex V :=
  ⟨{u, v}, by simp [Finset.card_pair h]⟩

@[simp, grind =] lemma val_empty : (QuadIndex.empty : QuadIndex V).val = ∅ := rfl

@[simp, grind =] lemma val_single (v : V) : (QuadIndex.single v).val = {v} := rfl

@[simp, grind =] lemma val_pair {u v : V} [DecidableEq V] (h : u ≠ v) :
    (QuadIndex.pair h).val = {u, v} := rfl

/-- Unordered pairs are symmetric: `QuadIndex.pair h = QuadIndex.pair h.symm`. -/
theorem pair_comm {u v : V} [DecidableEq V] (h : u ≠ v) :
    QuadIndex.pair h = QuadIndex.pair h.symm := Subtype.ext (Finset.pair_comm u v)

@[simp] theorem single_ne_empty (v : V) : QuadIndex.single v ≠ QuadIndex.empty := fun h ↦
  (Finset.singleton_nonempty v).ne_empty (congrArg Subtype.val h)

@[simp] theorem pair_ne_empty {u v : V} [DecidableEq V] (h : u ≠ v) :
    QuadIndex.pair h ≠ QuadIndex.empty := fun h' ↦
  (Finset.insert_nonempty u {v}).ne_empty (congrArg Subtype.val h')

@[simp] theorem single_ne_pair (w : V) {u v : V} [DecidableEq V] (h : u ≠ v) :
    QuadIndex.single w ≠ QuadIndex.pair h := fun h' ↦ by
  have hcard := congrArg (fun S : QuadIndex V ↦ S.val.card) h'
  simp [Finset.card_pair h] at hcard

/-- `QuadIndex.single` is injective. -/
theorem single_injective : Function.Injective (QuadIndex.single (V := V)) := fun _ _ h ↦
  Finset.singleton_injective (congrArg Subtype.val h)

/-- Every `S : QuadIndex V` is empty, a singleton, or an unordered pair of distinct vertices. -/
theorem eq_empty_or_single_or_pair [DecidableEq V] (S : QuadIndex V) :
    S = QuadIndex.empty ∨ (∃ v, S = QuadIndex.single v) ∨
      ∃ u v, ∃ h : u ≠ v, S = QuadIndex.pair h := by
  have hcases : S.val.card = 0 ∨ S.val.card = 1 ∨ S.val.card = 2 := by have := S.property; omega
  rcases hcases with h0 | h1 | h2
  · exact Or.inl (Subtype.ext (Finset.card_eq_zero.mp h0))
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1; exact Or.inr (Or.inl ⟨v, Subtype.ext hv⟩)
  · obtain ⟨u, v, huv, hp⟩ := Finset.card_eq_two.mp h2
    exact Or.inr (Or.inr ⟨u, v, huv, Subtype.ext hp⟩)

end QuadIndex

end QuadIndex

section QuadForm

variable {V : Type*}

/-- Evaluate the quadratic multilinear polynomial form `∑_{S : |S| ≤ 2} c_S ∏_{v ∈ S} x_v`
at `x : V → ℝ`. -/
def evalQuadForm [Fintype V] (c : QuadIndex V → ℝ) (x : V → ℝ) : ℝ :=
  ∑ S : QuadIndex V, c S * ∏ v ∈ S.val, x v

lemma evalQuadForm_def [Fintype V] (c : QuadIndex V → ℝ) (x : V → ℝ) :
    evalQuadForm c x = ∑ S : QuadIndex V, c S * ∏ v ∈ S.val, x v := rfl

/-- Evaluating a quadratic multilinear form at `0` recovers its constant coefficient `c .empty`. -/
theorem evalQuadForm_zero [Fintype V] (c : QuadIndex V → ℝ) :
    evalQuadForm c 0 = c QuadIndex.empty := by
  classical
  rw [evalQuadForm_def, Finset.sum_eq_single QuadIndex.empty]
  · simp
  · intro S _ hne
    obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp fun h ↦ hne (Subtype.ext h)
    simp [Finset.prod_eq_zero hv]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_univ_le_two_split {α : Type*} [Fintype α]
    (f : {s : Finset α // s.card ≤ 2} → ℝ) :
    ∑ s : {s : Finset α // s.card ≤ 2}, f s =
      f ⟨∅, by simp⟩ + (∑ s ∈ Finset.univ.filter (fun s : {s : Finset α // s.card ≤ 2} ↦
        s.val.card = 1), f s) +
      ∑ s ∈ Finset.univ.filter (fun s : {s : Finset α // s.card ≤ 2} ↦ s.val.card = 2), f s := by
  classical
  let s0 := Finset.univ.filter fun s : {s : Finset α // s.card ≤ 2} ↦ s.val.card = 0
  let s1 := Finset.univ.filter fun s : {s : Finset α // s.card ≤ 2} ↦ s.val.card = 1
  let s2 := Finset.univ.filter fun s : {s : Finset α // s.card ≤ 2} ↦ s.val.card = 2
  have huniv : (Finset.univ : Finset {s : Finset α // s.card ≤ 2}) = s0 ∪ s1 ∪ s2 := by
    ext s; simp only [s0, s1, s2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]; have := s.property; omega
  have hd01 : Disjoint s0 s1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hd012 : Disjoint (s0 ∪ s1) s2 := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega,
     Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
  have hs0 : s0 = {⟨∅, by simp⟩} := by ext s; simp [s0, Finset.card_eq_zero, Subtype.ext_iff]
  conv_lhs => rw [huniv]
  rw [Finset.sum_union hd012, Finset.sum_union hd01, hs0, Finset.sum_singleton]

/-- Split a quadratic multilinear polynomial form into constant, linear, and unordered pairwise
terms. -/
theorem evalQuadForm_eq_split [Fintype V] (c : QuadIndex V → ℝ) (x : V → ℝ) :
    evalQuadForm c x =
      c QuadIndex.empty + ∑ v : V, c (QuadIndex.single v) * x v +
        ∑ S : {S : Finset V // S.card = 2}, c ⟨S.val, S.property.le⟩ * ∏ v ∈ S.val, x v := by
  classical
  rw [evalQuadForm_def, sum_univ_le_two_split]
  have h0 : c ⟨∅, by simp⟩ * ∏ v ∈ (∅ : Finset V), x v = c QuadIndex.empty := by
    simp [QuadIndex.empty]
  have h1 : (∑ S ∈ Finset.univ.filter (fun S : QuadIndex V ↦ S.val.card = 1),
      c S * ∏ v ∈ S.val, x v) = ∑ v : V, c (QuadIndex.single v) * x v := by
    refine (Finset.sum_bij (fun (v : V) _ ↦ QuadIndex.single v) (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ QuadIndex.single_injective h) (fun S hS ↦ ?_) (fun _ _ ↦ by simp)).symm
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by simpa using hS)
    exact ⟨v, Finset.mem_univ v, Subtype.ext hv.symm⟩
  have h2 : (∑ S ∈ Finset.univ.filter (fun S : QuadIndex V ↦ S.val.card = 2),
      c S * ∏ v ∈ S.val, x v) =
      ∑ S : {S : Finset V // S.card = 2}, c ⟨S.val, S.property.le⟩ * ∏ v ∈ S.val, x v :=
    (Finset.sum_bij (fun (S : {S : Finset V // S.card = 2}) _ ↦ ⟨S.val, S.property.le⟩)
      (fun S _ ↦ by simp [S.property])
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun T : QuadIndex V ↦ T.val) h))
      (fun S hS ↦ ⟨⟨S.val, by simpa using hS⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [h0, h1, h2]

private lemma isBinaryVec_indicator [DecidableEq V] (A : Finset V) :
    PaperLib.UnitCommitment.IsBinaryVec (fun v : V ↦ if v ∈ A then (1 : ℝ) else 0) :=
  (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]

private lemma prod_indicator_eq [DecidableEq V] (S A : Finset V) :
    (∏ v ∈ S, if v ∈ A then (1 : ℝ) else 0) = if S ⊆ A then 1 else 0 := by
  by_cases h : S ⊆ A
  · simp only [h, ↓reduceIte]; exact Finset.prod_eq_one fun v hv ↦ by simp [h hv]
  · simp only [h, ↓reduceIte]
    obtain ⟨v, hvS, hvA⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hvS (by simp [hvA])

private lemma evalQuadForm_indicator_single [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) (v : V) :
    evalQuadForm c (fun w ↦ if w ∈ ({v} : Finset V) then 1 else 0) =
      c QuadIndex.empty + c (QuadIndex.single v) := by
  rw [evalQuadForm_eq_split]
  have h1 : (∑ w : V, c (QuadIndex.single w) * if w ∈ ({v} : Finset V) then 1 else 0) =
      c (QuadIndex.single v) := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have h2 : ∑ S : {S : Finset V // S.card = 2},
      c ⟨S.val, S.property.le⟩ * ∏ w ∈ S.val, (if w ∈ ({v} : Finset V) then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [prod_indicator_eq]
    have hns : ¬ S.val ⊆ {v} := fun hsub ↦ by
      have := Finset.card_le_card hsub
      simp [S.property] at this
    simp [hns]
  rw [h1, h2, add_zero]

private lemma evalQuadForm_indicator_pair [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) {u v : V} (h : u ≠ v) :
    evalQuadForm c (fun w ↦ if w ∈ ({u, v} : Finset V) then 1 else 0) =
      c QuadIndex.empty + c (QuadIndex.single u) + c (QuadIndex.single v) +
        c (QuadIndex.pair h) := by
  rw [evalQuadForm_eq_split]
  have h1 : (∑ w : V, c (QuadIndex.single w) * if w ∈ ({u, v} : Finset V) then 1 else 0) =
      c (QuadIndex.single u) + c (QuadIndex.single v) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)) (fun w _ hw ↦ by simp [hw]),
      Finset.sum_pair h]
    simp
  have h2 : ∑ S : {S : Finset V // S.card = 2},
      c ⟨S.val, S.property.le⟩ * ∏ w ∈ S.val, (if w ∈ ({u, v} : Finset V) then 1 else 0) =
      c (QuadIndex.pair h) := by
    rw [Finset.sum_eq_single ⟨{u, v}, Finset.card_pair h⟩]
    · rw [prod_indicator_eq]; simp [QuadIndex.pair]
    · intro S _ hne
      rw [prod_indicator_eq]
      have hns : ¬ S.val ⊆ {u, v} := fun hsub ↦ hne (Subtype.ext
        (Finset.eq_of_subset_of_card_le hsub (by rw [S.property, Finset.card_pair h])))
      simp [hns]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [h1, h2]; ring

/-- **Hammer–Rudeanu Uniqueness Theorem**: two quadratic multilinear polynomial forms agree on all
binary vectors `x ∈ {0, 1}^V` if and only if their coefficient vectors coincide. -/
theorem evalQuadForm_eq_on_binary_iff [Fintype V] (c₁ c₂ : QuadIndex V → ℝ) :
    (∀ x : V → ℝ, PaperLib.UnitCommitment.IsBinaryVec x →
      evalQuadForm c₁ x = evalQuadForm c₂ x) ↔ c₁ = c₂ := by
  constructor
  · intro heq
    classical
    have h0 : c₁ QuadIndex.empty = c₂ QuadIndex.empty := by
      have h := heq 0 PaperLib.UnitCommitment.isBinaryVec_zero
      rwa [evalQuadForm_zero, evalQuadForm_zero] at h
    have h1 : ∀ v : V, c₁ (QuadIndex.single v) = c₂ (QuadIndex.single v) := fun v ↦ by
      have h := heq _ (isBinaryVec_indicator ({v} : Finset V))
      rw [evalQuadForm_indicator_single, evalQuadForm_indicator_single, h0] at h; linarith
    have h2 : ∀ {u v : V} (huv : u ≠ v),
        c₁ (QuadIndex.pair huv) = c₂ (QuadIndex.pair huv) := fun {u v} huv ↦ by
      have h := heq _ (isBinaryVec_indicator ({u, v} : Finset V))
      rw [evalQuadForm_indicator_pair c₁ huv, evalQuadForm_indicator_pair c₂ huv,
        h0, h1 u, h1 v] at h; linarith
    funext S
    rcases QuadIndex.eq_empty_or_single_or_pair S with rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
    · exact h0
    · exact h1 v
    · exact h2 huv
  · rintro rfl _ _; rfl

/-- Predicate asserting that `x` is a global binary minimizer of `evalQuadForm c`. -/
def IsQuadMinSol [Fintype V] (c : QuadIndex V → ℝ) (x : V → ℝ) : Prop :=
  PaperLib.UnitCommitment.IsBinaryVec x ∧
    ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' → evalQuadForm c x ≤ evalQuadForm c x'

lemma isQuadMinSol_def [Fintype V] (c : QuadIndex V → ℝ) (x : V → ℝ) :
    IsQuadMinSol c x = (PaperLib.UnitCommitment.IsBinaryVec x ∧
      ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' → evalQuadForm c x ≤ evalQuadForm c x') := rfl

@[simp, grind =] lemma isQuadMinSol_iff [Fintype V] (c : QuadIndex V → ℝ) (x : V → ℝ) :
    IsQuadMinSol c x ↔ PaperLib.UnitCommitment.IsBinaryVec x ∧
      ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' → evalQuadForm c x ≤ evalQuadForm c x' := Iff.rfl

/-- Every minimizer of a quadratic multilinear form is a binary vector. -/
theorem IsQuadMinSol.isBinaryVec [Fintype V] {c : QuadIndex V → ℝ} {x : V → ℝ}
    (h : IsQuadMinSol c x) : PaperLib.UnitCommitment.IsBinaryVec x := h.1

/-- Every minimizer of `evalQuadForm c` achieves value at most that of any binary vector. -/
theorem IsQuadMinSol.le_of_isBinaryVec [Fintype V] {c : QuadIndex V → ℝ} {x x' : V → ℝ}
    (h : IsQuadMinSol c x) (hx' : PaperLib.UnitCommitment.IsBinaryVec x') :
    evalQuadForm c x ≤ evalQuadForm c x' := h.2 x' hx'

/-- Every quadratic multilinear polynomial form on a finite vertex set admits a global binary
minimizer. -/
theorem exists_isQuadMinSol [Fintype V] (c : QuadIndex V → ℝ) : ∃ x, IsQuadMinSol c x := by
  have hfin : {x : V → ℝ | PaperLib.UnitCommitment.IsBinaryVec x}.Finite :=
    PaperLib.UnitCommitment.finite_isBinaryVec
  have hne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr ⟨0, PaperLib.UnitCommitment.isBinaryVec_zero⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image hfin.toFinset (evalQuadForm c) hne
  exact ⟨x, hfin.mem_toFinset.mp hx, fun x' hx' ↦ hmin x' (hfin.mem_toFinset.mpr hx')⟩

/-- Symmetric zero-diagonal matrix associated with the quadratic terms of `c : QuadIndex V → ℝ`,
placing `c {u, v} / 2` in entries `(u, v)` and `(v, u)` for distinct `u ≠ v`. -/
noncomputable def quadToMatrix [DecidableEq V] (c : QuadIndex V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if h : u = v then 0 else c (QuadIndex.pair h) / 2

lemma quadToMatrix_def [DecidableEq V] (c : QuadIndex V → ℝ) :
    quadToMatrix c = Matrix.of fun u v ↦ if h : u = v then 0 else c (QuadIndex.pair h) / 2 := rfl

@[simp, grind =] lemma quadToMatrix_apply [DecidableEq V] (c : QuadIndex V → ℝ) (u v : V) :
    quadToMatrix c u v = if h : u = v then 0 else c (QuadIndex.pair h) / 2 := rfl

/-- `quadToMatrix c` is always symmetric. -/
theorem quadToMatrix_isSymm [DecidableEq V] (c : QuadIndex V → ℝ) :
    (quadToMatrix c).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, quadToMatrix_apply]
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp only [h, h', ↓reduceDIte, QuadIndex.pair_comm h']

private lemma sum_offDiag_eq_two_mul_sum_card_two [Fintype V] [DecidableEq V]
    (g : {S : Finset V // S.card = 2} → ℝ) :
    (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else g ⟨{u, v}, Finset.card_pair h⟩) =
      2 * ∑ S : {S : Finset V // S.card = 2}, g S := by
  let f : V × V → ℝ := fun p ↦
    if h : p.1 = p.2 then 0 else g ⟨{p.1, p.2}, Finset.card_pair h⟩
  have hfiber : ∑ p : V × V, f p =
      ∑ S : {S : Finset V // S.card = 2},
        ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset V) = S.val),
          f p := by
    symm; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p.1 = p.2
    · simp [f, hp]
    · rw [Finset.sum_eq_single ⟨{p.1, p.2}, Finset.card_pair hp⟩]
      · simp [hp]
      · intro S _ hne
        have hne' : ({p.1, p.2} : Finset V) ≠ S.val := fun h ↦ hne (Subtype.ext h.symm)
        simp [hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hprod : (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
      g ⟨{u, v}, Finset.card_pair h⟩) = ∑ p : V × V, f p := (Fintype.sum_prod_type' _).symm
  rw [hprod, hfiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp S.property
  have hset : Finset.univ.filter
      (fun p : V × V ↦ p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset V) = S.val) = {(u, v), (v, u)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, hS]
    constructor
    · rintro ⟨hab, heq⟩
      have ha : a ∈ ({u, v} : Finset V) := heq ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ ({u, v} : Finset V) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨huv, rfl⟩
      · exact ⟨huv.symm, Finset.pair_comm _ _⟩
  rw [hset, Finset.sum_pair (fun h ↦ huv (congrArg Prod.fst h))]
  have hfuv : f (u, v) = g S := by
    simp only [f, huv, ↓reduceDIte]; exact congrArg g (Subtype.ext hS.symm)
  have hfvu : f (v, u) = g S := by
    simp only [f, huv.symm, ↓reduceDIte]
    exact congrArg g (Subtype.ext (Finset.pair_comm v u |>.trans hS.symm))
  rw [hfuv, hfvu]; ring

/-- **QUBO Bridge Theorem**: evaluating `evalQuadForm c x` equals the matrix-form QUBO objective
`quboObj (quadToMatrix c) (fun v ↦ c (.single v)) (c .empty) x` for every `x : V → ℝ` (and in
particular on binary vectors). -/
theorem evalQuadForm_eq_quboObj [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) (x : V → ℝ) :
    evalQuadForm c x =
      quboObj (quadToMatrix c) (fun v ↦ c (QuadIndex.single v)) (c QuadIndex.empty) x := by
  rw [evalQuadForm_eq_split, quboObj_eq_sum]
  have hquad :
      (∑ u : V, ∑ v : V, quadToMatrix c u v * x u * x v) =
        ∑ S : {S : Finset V // S.card = 2}, c ⟨S.val, S.property.le⟩ * ∏ v ∈ S.val, x v := by
    have hmul := sum_offDiag_eq_two_mul_sum_card_two
      (fun S : {S : Finset V // S.card = 2} ↦ (c ⟨S.val, S.property.le⟩ * ∏ v ∈ S.val, x v) / 2)
    have hrew : (∑ u : V, ∑ v : V, quadToMatrix c u v * x u * x v) =
        ∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
          (c ⟨{u, v}, (Finset.card_pair h).le⟩ * ∏ w ∈ ({u, v} : Finset V), x w) / 2 := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [quadToMatrix_apply]
      by_cases h : u = v
      · simp [h]
      · simp only [h, ↓reduceDIte, Finset.prod_pair h]
        have hidx : QuadIndex.pair h = ⟨{u, v}, (Finset.card_pair h).le⟩ := rfl
        rw [hidx]; ring
    rw [hrew, hmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]; ring

/-- Global minimization of `evalQuadForm c` coincides with `IsQUBOMinSol` for `quadToMatrix c`,
linear vector `c ∘ QuadIndex.single`, and offset `c .empty`. -/
theorem isQuadMinSol_iff_isQUBOMinSol [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) (x : V → ℝ) :
    IsQuadMinSol c x ↔
      IsQUBOMinSol (quadToMatrix c) (fun v ↦ c (QuadIndex.single v)) (c QuadIndex.empty) x := by
  simp only [isQuadMinSol_iff, isQUBOMinSol_iff, evalQuadForm_eq_quboObj]

/-- A partial Boolean assignment `z : S → Bool` is partially optimal (weakly persistent) for `c`
if it extends to some global binary minimizer of `evalQuadForm c`. -/
def IsPartiallyOptimal [Fintype V] (c : QuadIndex V → ℝ) (S : Finset V)
    (z : S → Bool) : Prop :=
  ∃ x, IsQuadMinSol c x ∧ ∀ v : S, x v.val = if z v then 1 else 0

lemma isPartiallyOptimal_def [Fintype V] (c : QuadIndex V → ℝ) (S : Finset V) (z : S → Bool) :
    IsPartiallyOptimal c S z =
      (∃ x, IsQuadMinSol c x ∧ ∀ v : S, x v.val = if z v then 1 else 0) := rfl

@[simp, grind =] lemma isPartiallyOptimal_iff [Fintype V]
    (c : QuadIndex V → ℝ) (S : Finset V) (z : S → Bool) :
    IsPartiallyOptimal c S z ↔
      ∃ x, IsQuadMinSol c x ∧ ∀ v : S, x v.val = if z v then 1 else 0 := Iff.rfl

end QuadForm

/-! ### Quadratic posiforms and exact multilinear expansion -/

section Posiform

variable {V : Type*}

/-- Canonical index type `Y_V` of quadratic posiform terms: functional graphs of partial Boolean
assignments on subsets `S ⊆ V` with `|S| ≤ 2`. -/
abbrev PosiformTerm (V : Type*) :=
  {y : Finset (V × Bool) // y.card ≤ 2 ∧ ∀ p ∈ y, ∀ q ∈ y, p.1 = q.1 → p.2 = q.2}

namespace PosiformTerm

/-- The empty posiform term `∅` indexing the constant offset `β_∅`. -/
def empty : PosiformTerm V := ⟨∅, by simp⟩

/-- The unary posiform term `{(v, b)}` indexing `x_v` (`b = true`) or `1 - x_v` (`b = false`). -/
def single (v : V) (b : Bool) : PosiformTerm V := ⟨{(v, b)}, by simp⟩

/-- The pairwise posiform term `{(u, a), (v, b)}` for distinct `u ≠ v`. -/
def pair [DecidableEq V] {u v : V} (h : u ≠ v) (a b : Bool) : PosiformTerm V :=
  ⟨{(u, a), (v, b)}, by
    refine ⟨Finset.card_le_two, fun p hp q hq hpq ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rfl
    · exact absurd hpq h
    · exact absurd hpq h.symm
    · rfl⟩

@[simp, grind =] lemma val_empty : (PosiformTerm.empty : PosiformTerm V).val = ∅ := rfl

@[simp, grind =] lemma val_single (v : V) (b : Bool) :
    (PosiformTerm.single v b).val = {(v, b)} := rfl

@[simp, grind =] lemma val_pair [DecidableEq V] {u v : V} (h : u ≠ v) (a b : Bool) :
    (PosiformTerm.pair h a b).val = {(u, a), (v, b)} := rfl

/-- Pairwise posiform terms are symmetric under swapping both vertices and Boolean values. -/
theorem pair_comm [DecidableEq V] {u v : V} (h : u ≠ v) (a b : Bool) :
    PosiformTerm.pair h a b = PosiformTerm.pair h.symm b a :=
  Subtype.ext (Finset.pair_comm (u, a) (v, b))

@[simp] theorem single_ne_empty (v : V) (b : Bool) :
    PosiformTerm.single v b ≠ PosiformTerm.empty := fun h ↦
  (Finset.singleton_nonempty (v, b)).ne_empty (congrArg Subtype.val h)

@[simp] theorem pair_ne_empty [DecidableEq V] {u v : V} (h : u ≠ v) (a b : Bool) :
    PosiformTerm.pair h a b ≠ PosiformTerm.empty := fun h' ↦
  (Finset.insert_nonempty (u, a) {(v, b)}).ne_empty (congrArg Subtype.val h')

@[simp] theorem single_ne_pair [DecidableEq V] (w : V) (c : Bool)
    {u v : V} (h : u ≠ v) (a b : Bool) :
    PosiformTerm.single w c ≠ PosiformTerm.pair h a b := fun h' ↦ by
  have hne : (u, a) ≠ (v, b) := fun hp ↦ h (congrArg Prod.fst hp)
  have hcard := congrArg (fun y : PosiformTerm V ↦ y.val.card) h'
  simp [Finset.card_pair hne] at hcard

/-- `PosiformTerm.single` is injective in the pair `(v, b)`. -/
theorem single_injective :
    Function.Injective (fun p : V × Bool ↦ PosiformTerm.single p.1 p.2) := fun _ _ h ↦
  Finset.singleton_injective (congrArg Subtype.val h)

/-- Every quadratic posiform term is empty, a single literal, or a pair of literals on distinct
vertices. -/
theorem eq_empty_or_single_or_pair [DecidableEq V] (y : PosiformTerm V) :
    y = PosiformTerm.empty ∨ (∃ v b, y = PosiformTerm.single v b) ∨
      ∃ u v, ∃ h : u ≠ v, ∃ a b, y = PosiformTerm.pair h a b := by
  have hcases : y.val.card = 0 ∨ y.val.card = 1 ∨ y.val.card = 2 := by have := y.property.1; omega
  rcases hcases with h0 | h1 | h2
  · exact Or.inl (Subtype.ext (Finset.card_eq_zero.mp h0))
  · obtain ⟨⟨v, b⟩, hv⟩ := Finset.card_eq_one.mp h1; exact Or.inr (Or.inl ⟨v, b, Subtype.ext hv⟩)
  · obtain ⟨⟨u, a⟩, ⟨v, b⟩, hne, hpair⟩ := Finset.card_eq_two.mp h2
    have huv : u ≠ v := fun heq ↦ by
      have hu : (u, a) ∈ y.val := hpair ▸ Finset.mem_insert_self _ _
      have hv : (v, b) ∈ y.val := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact hne (Prod.ext heq (y.property.2 (u, a) hu (v, b) hv heq))
    exact Or.inr (Or.inr ⟨u, v, huv, a, b, Subtype.ext hpair⟩)

end PosiformTerm

/-- Evaluate a literal `(v, true) ↦ x v` and `(v, false) ↦ 1 - x v`. -/
def evalLiteral (x : V → ℝ) (p : V × Bool) : ℝ := if p.2 then x p.1 else 1 - x p.1

lemma evalLiteral_def (x : V → ℝ) (p : V × Bool) :
    evalLiteral x p = if p.2 then x p.1 else 1 - x p.1 := rfl

@[simp, grind =] lemma evalLiteral_true (x : V → ℝ) (v : V) : evalLiteral x (v, true) = x v := rfl

@[simp, grind =] lemma evalLiteral_false (x : V → ℝ) (v : V) :
    evalLiteral x (v, false) = 1 - x v := rfl

/-- Any literal evaluated at a coordinate in `[0, 1]` is nonnegative. -/
theorem evalLiteral_nonneg {x : V → ℝ} {p : V × Bool}
    (h0 : 0 ≤ x p.1) (h1 : x p.1 ≤ 1) : 0 ≤ evalLiteral x p := by
  rcases p with ⟨v, _ | _⟩ <;> simp <;> linarith

/-- Any literal evaluated at a coordinate in `[0, 1]` is at most `1`. -/
theorem evalLiteral_le_one {x : V → ℝ} {p : V × Bool}
    (h0 : 0 ≤ x p.1) (h1 : x p.1 ≤ 1) : evalLiteral x p ≤ 1 := by
  rcases p with ⟨v, _ | _⟩ <;> simp <;> linarith

private lemma evalLiteral_eq_zero_of_ne {x : V → ℝ} {v : V} {a b : Bool}
    (hx : x v = if a then 1 else 0) (hne : a ≠ b) : evalLiteral x (v, b) = 0 := by
  cases a <;> cases b <;> simp_all

/-- Evaluate the quadratic posiform `ψ_β(x) = ∑_{y ∈ Y_V} β_y ∏_{p ∈ y} evalLiteral x p`. -/
noncomputable def evalPosiform [Fintype V] (β : PosiformTerm V → ℝ) (x : V → ℝ) : ℝ :=
  let _ := Classical.decEq V
  ∑ y : PosiformTerm V, β y * ∏ p ∈ y.val, evalLiteral x p

lemma evalPosiform_def [Fintype V] [DecidableEq V] (β : PosiformTerm V → ℝ) (x : V → ℝ) :
    evalPosiform β x = ∑ y : PosiformTerm V, β y * ∏ p ∈ y.val, evalLiteral x p := by
  unfold evalPosiform
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

private lemma prod_evalLiteral_pair [DecidableEq V] (x : V → ℝ)
    {u v : V} (h : u ≠ v) (a b : Bool) :
    ∏ p ∈ (PosiformTerm.pair h a b).val, evalLiteral x p =
      evalLiteral x (u, a) * evalLiteral x (v, b) :=
  Finset.prod_pair (fun hp ↦ h (congrArg Prod.fst hp))

private lemma evalPosiform_add [Fintype V] (β₁ β₂ : PosiformTerm V → ℝ) (x : V → ℝ) :
    evalPosiform (β₁ + β₂) x = evalPosiform β₁ x + evalPosiform β₂ x := by
  classical
  simp only [evalPosiform_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma evalPosiform_single_term [Fintype V] [DecidableEq V]
    (y₀ : PosiformTerm V) (a : ℝ) (x : V → ℝ) :
    evalPosiform (fun y ↦ if y = y₀ then a else 0) x =
      a * ∏ p ∈ y₀.val, evalLiteral x p := by
  rw [evalPosiform_def, Finset.sum_eq_single y₀]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Explicit 4-term fiber sum of a posiform over an unordered pair `{u, v}` (`u ≠ v`). -/
theorem sum_posiformTerm_pair_fiber [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (x : V → ℝ) {u v : V} (h : u ≠ v) :
    ∑ y ∈ Finset.univ.filter (fun y : PosiformTerm V ↦ y.val.image Prod.fst = {u, v}),
        β y * ∏ p ∈ y.val, evalLiteral x p =
      β (PosiformTerm.pair h false false) * (1 - x u) * (1 - x v) +
      β (PosiformTerm.pair h false true) * (1 - x u) * x v +
      β (PosiformTerm.pair h true false) * x u * (1 - x v) +
      β (PosiformTerm.pair h true true) * x u * x v := by
  have hbij :
      ∑ y ∈ Finset.univ.filter (fun y : PosiformTerm V ↦ y.val.image Prod.fst = {u, v}),
          β y * ∏ p ∈ y.val, evalLiteral x p =
        ∑ ab : Bool × Bool,
          β (PosiformTerm.pair h ab.1 ab.2) *
            (evalLiteral x (u, ab.1) * evalLiteral x (v, ab.2)) := by
    refine (Finset.sum_bij (fun (ab : Bool × Bool) _ ↦ PosiformTerm.pair h ab.1 ab.2)
      (fun ab _ ↦ by simp [Finset.image_insert]) (fun ab₁ _ ab₂ _ heq ↦ ?_)
      (fun y hy ↦ ?_) (fun ab _ ↦ by rw [prod_evalLiteral_pair])).symm
    · have hval : ({(u, ab₁.1), (v, ab₁.2)} : Finset (V × Bool)) =
          {(u, ab₂.1), (v, ab₂.2)} := congrArg Subtype.val heq
      have h1 : (u, ab₁.1) ∈ ({(u, ab₂.1), (v, ab₂.2)} : Finset (V × Bool)) :=
        hval ▸ Finset.mem_insert_self _ _
      have h2 : (v, ab₁.2) ∈ ({(u, ab₂.1), (v, ab₂.2)} : Finset (V × Bool)) :=
        hval ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      exact Prod.ext (h1.resolve_right fun h' ↦ h h'.1).2
        (h2.resolve_left fun h' ↦ h.symm h'.1).2
    · have himg : y.val.image Prod.fst = {u, v} := by simpa using hy
      have hc2 : (y.val.image Prod.fst).card = 2 := by rw [himg, Finset.card_pair h]
      have hc : y.val.card = 2 := le_antisymm y.property.1 (hc2.symm.trans_le Finset.card_image_le)
      rcases PosiformTerm.eq_empty_or_single_or_pair y with rfl | ⟨_, _, rfl⟩ |
          ⟨u', v', huv', a, b, rfl⟩
      · simp at hc
      · simp at hc
      · have hpeq : ({u', v'} : Finset V) = {u, v} := by simpa using himg
        have hu' : u' ∈ ({u, v} : Finset V) := hpeq ▸ Finset.mem_insert_self u' {v'}
        have hv' : v' ∈ ({u, v} : Finset V) :=
          hpeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v')
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact absurd rfl huv'
        · exact ⟨(a, b), Finset.mem_univ _, rfl⟩
        · exact ⟨(b, a), Finset.mem_univ _, (PosiformTerm.pair_comm huv' a b).symm⟩
        · exact absurd rfl huv'
  rw [hbij, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, evalLiteral_false, evalLiteral_true]
  ring

/-- Split a quadratic posiform into its constant term, unary literal terms, and unordered pairwise
fibers. -/
theorem evalPosiform_eq_split [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (x : V → ℝ) :
    evalPosiform β x =
      β PosiformTerm.empty +
        ∑ v : V, (β (PosiformTerm.single v false) * (1 - x v) +
          β (PosiformTerm.single v true) * x v) +
        ∑ S : {S : Finset V // S.card = 2},
          ∑ y ∈ Finset.univ.filter (fun y : PosiformTerm V ↦ y.val.image Prod.fst = S.val),
            β y * ∏ p ∈ y.val, evalLiteral x p := by
  let s0 : Finset (PosiformTerm V) := Finset.univ.filter fun y ↦ y.val.card = 0
  let s1 : Finset (PosiformTerm V) := Finset.univ.filter fun y ↦ y.val.card = 1
  let s2 : Finset (PosiformTerm V) := Finset.univ.filter fun y ↦ y.val.card = 2
  have huniv : (Finset.univ : Finset (PosiformTerm V)) = s0 ∪ s1 ∪ s2 := by
    ext y; simp only [s0, s1, s2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]; have := y.property.1; omega
  have hd01 : Disjoint s0 s1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hd012 : Disjoint (s0 ∪ s1) s2 := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_filter.mpr fun _ _ h0 h2 ↦ by omega,
     Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega⟩
  have hsum0 : ∑ y ∈ s0, β y * ∏ p ∈ y.val, evalLiteral x p = β PosiformTerm.empty := by
    have hs0 : s0 = {PosiformTerm.empty} := by
      ext y; simp [s0, Finset.card_eq_zero, Subtype.ext_iff]
    rw [hs0, Finset.sum_singleton]; simp
  have hsum1 : ∑ y ∈ s1, β y * ∏ p ∈ y.val, evalLiteral x p =
      ∑ v : V, (β (PosiformTerm.single v false) * (1 - x v) +
        β (PosiformTerm.single v true) * x v) := by
    have hbij : ∑ y ∈ s1, β y * ∏ p ∈ y.val, evalLiteral x p =
        ∑ p : V × Bool, β (PosiformTerm.single p.1 p.2) * evalLiteral x p := by
      refine (Finset.sum_bij (fun (p : V × Bool) _ ↦ PosiformTerm.single p.1 p.2)
        (fun _ _ ↦ by simp [s1]) (fun _ _ _ _ h ↦ PosiformTerm.single_injective h)
        (fun y hy ↦ ?_) (fun _ _ ↦ by simp)).symm
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by simpa [s1] using hy)
      exact ⟨p, Finset.mem_univ p, Subtype.ext hp.symm⟩
    rw [hbij, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_comm]
  have hcard_img : ∀ y : PosiformTerm V, (y.val.image Prod.fst).card = y.val.card := fun y ↦
    Finset.card_image_of_injOn fun p hp q hq hpq ↦ Prod.ext hpq (y.property.2 p hp q hq hpq)
  have hsum2 : ∑ y ∈ s2, β y * ∏ p ∈ y.val, evalLiteral x p =
      ∑ S : {S : Finset V // S.card = 2},
        ∑ y ∈ Finset.univ.filter (fun y : PosiformTerm V ↦ y.val.image Prod.fst = S.val),
          β y * ∏ p ∈ y.val, evalLiteral x p := by
    symm; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ s2
    · have hyc : y.val.card = 2 := by simpa [s2] using hy
      rw [Finset.sum_eq_single ⟨y.val.image Prod.fst, by rw [hcard_img y, hyc]⟩]
      · simp [hyc]
      · intro S _ hne
        have hne' : y.val.image Prod.fst ≠ S.val := fun h ↦ hne (Subtype.ext h.symm)
        simp [hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hyc : y.val.card ≠ 2 := by simpa [s2] using hy
      simp only [hyc, ↓reduceIte]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      have hne : y.val.image Prod.fst ≠ S.val := fun h ↦ hyc (by rw [← hcard_img y, h, S.property])
      simp [hne]
  rw [evalPosiform_def]
  conv_lhs => rw [huniv]
  rw [Finset.sum_union hd012, Finset.sum_union hd01, hsum0, hsum1, hsum2]

/-- Explicit 4-term pairwise expansion of a quadratic posiform over ordered distinct vertex pairs
divided by `2`. -/
theorem evalPosiform_eq_split_pair [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (x : V → ℝ) :
    evalPosiform β x =
      β PosiformTerm.empty +
        ∑ v : V, (β (PosiformTerm.single v false) * (1 - x v) +
          β (PosiformTerm.single v true) * x v) +
        (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
          β (PosiformTerm.pair h false false) * (1 - x u) * (1 - x v) +
          β (PosiformTerm.pair h false true) * (1 - x u) * x v +
          β (PosiformTerm.pair h true false) * x u * (1 - x v) +
          β (PosiformTerm.pair h true true) * x u * x v) / 2 := by
  rw [evalPosiform_eq_split]
  have hpair := sum_offDiag_eq_two_mul_sum_card_two
    (fun S : {S : Finset V // S.card = 2} ↦
      ∑ y ∈ Finset.univ.filter (fun y : PosiformTerm V ↦ y.val.image Prod.fst = S.val),
        β y * ∏ p ∈ y.val, evalLiteral x p)
  have hrew :
      (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
        β (PosiformTerm.pair h false false) * (1 - x u) * (1 - x v) +
        β (PosiformTerm.pair h false true) * (1 - x u) * x v +
        β (PosiformTerm.pair h true false) * x u * (1 - x v) +
        β (PosiformTerm.pair h true true) * x u * x v) =
      ∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
        ∑ y ∈ Finset.univ.filter (fun y : PosiformTerm V ↦ y.val.image Prod.fst = {u, v}),
          β y * ∏ p ∈ y.val, evalLiteral x p := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : u = v
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact (sum_posiformTerm_pair_fiber β x h).symm
  rw [hrew, hpair]; ring

/-- Nonnegativity of all non-constant coefficients of a quadratic posiform (`β_y ≥ 0` for
`y ≠ ∅`). -/
def IsPosiformNonneg (β : PosiformTerm V → ℝ) : Prop :=
  ∀ y : PosiformTerm V, y ≠ PosiformTerm.empty → 0 ≤ β y

lemma isPosiformNonneg_def (β : PosiformTerm V → ℝ) :
    IsPosiformNonneg β = (∀ y : PosiformTerm V, y ≠ PosiformTerm.empty → 0 ≤ β y) := rfl

@[simp, grind =] lemma isPosiformNonneg_iff (β : PosiformTerm V → ℝ) :
    IsPosiformNonneg β ↔
      ∀ y : PosiformTerm V, y ≠ PosiformTerm.empty → 0 ≤ β y := Iff.rfl

private lemma IsPosiformNonneg.add {β₁ β₂ : PosiformTerm V → ℝ}
    (h₁ : IsPosiformNonneg β₁) (h₂ : IsPosiformNonneg β₂) :
    IsPosiformNonneg (β₁ + β₂) := fun y hy ↦ add_nonneg (h₁ y hy) (h₂ y hy)

/-- Predicate asserting that `β` is a quadratic posiform representation of `c` (`β ∈ P_2(c)`):
nonnegative non-constant coefficients and `evalPosiform β x = evalQuadForm c x` on `{0, 1}^V`. -/
def IsPosiformRep [Fintype V] (c : QuadIndex V → ℝ) (β : PosiformTerm V → ℝ) : Prop :=
  IsPosiformNonneg β ∧
    ∀ x : V → ℝ, PaperLib.UnitCommitment.IsBinaryVec x → evalPosiform β x = evalQuadForm c x

lemma isPosiformRep_def [Fintype V] (c : QuadIndex V → ℝ) (β : PosiformTerm V → ℝ) :
    IsPosiformRep c β = (IsPosiformNonneg β ∧
      ∀ x : V → ℝ, PaperLib.UnitCommitment.IsBinaryVec x →
        evalPosiform β x = evalQuadForm c x) := rfl

@[simp, grind =] lemma isPosiformRep_iff [Fintype V] (c : QuadIndex V → ℝ)
    (β : PosiformTerm V → ℝ) :
    IsPosiformRep c β ↔ IsPosiformNonneg β ∧
      ∀ x : V → ℝ, PaperLib.UnitCommitment.IsBinaryVec x →
        evalPosiform β x = evalQuadForm c x := Iff.rfl

/-- Every posiform representation has nonnegative non-constant coefficients. -/
theorem IsPosiformRep.isPosiformNonneg [Fintype V] {c : QuadIndex V → ℝ}
    {β : PosiformTerm V → ℝ} (h : IsPosiformRep c β) : IsPosiformNonneg β := h.1

/-- Every posiform representation agrees with `evalQuadForm c` on all binary vectors. -/
theorem IsPosiformRep.eval_eq [Fintype V] {c : QuadIndex V → ℝ} {β : PosiformTerm V → ℝ}
    (h : IsPosiformRep c β) (x : V → ℝ) (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    evalPosiform β x = evalQuadForm c x := h.2 x hx

/-- Coefficient of the monomial `∏_{v ∈ S} x_v` in the multilinear expansion of
`∏_{p ∈ y} evalLiteral x p`. -/
noncomputable def termQuadCoeff (y : PosiformTerm V) (S : QuadIndex V) : ℝ :=
  let _ := Classical.decEq V
  let pos := (y.val.filter fun p ↦ p.2 = true).image Prod.fst
  let supp := y.val.image Prod.fst
  if pos ⊆ S.val ∧ S.val ⊆ supp then (-1 : ℝ) ^ (S.val.card - pos.card) else 0

lemma termQuadCoeff_def [DecidableEq V] (y : PosiformTerm V) (S : QuadIndex V) :
    termQuadCoeff y S =
      if (y.val.filter fun p ↦ p.2 = true).image Prod.fst ⊆ S.val ∧
          S.val ⊆ y.val.image Prod.fst then
        (-1 : ℝ) ^ (S.val.card - ((y.val.filter fun p ↦ p.2 = true).image Prod.fst).card)
      else 0 := by
  unfold termQuadCoeff; congr!

private lemma prod_one_sub_eq_sum_powerset (A : Finset V) (x : V → ℝ) :
    ∏ v ∈ A, (1 - x v) = ∑ T ∈ A.powerset, (-1 : ℝ) ^ T.card * ∏ v ∈ T, x v := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · have h1 : (1 - x a) * ∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ v ∈ T, x v =
          (∑ T ∈ s.powerset, (-1 : ℝ) ^ T.card * ∏ v ∈ T, x v) +
            ∑ T ∈ s.powerset, (-x a) * ((-1) ^ T.card * ∏ v ∈ T, x v) := by
        rw [sub_mul, one_mul, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1]; congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun T hT ↦ ?_
        have haT : a ∉ T := fun h ↦ ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, Finset.prod_insert haT, pow_succ]; ring
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha₁ : a ∉ T₁ := fun h ↦ ha (Finset.mem_powerset.mp hT₁ h)
        have ha₂ : a ∉ T₂ := fun h ↦ ha (Finset.mem_powerset.mp hT₂ h)
        simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
          congrArg (fun B ↦ B.erase a) heq
    · rw [Finset.disjoint_left]
      intro B hBs hBimg
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hBimg
      exact ha (Finset.mem_powerset.mp hBs (Finset.mem_insert_self a T))

private lemma sum_termQuadCoeff_mul_prod [Fintype V] (y : PosiformTerm V) (x : V → ℝ) :
    ∑ S : QuadIndex V, termQuadCoeff y S * ∏ v ∈ S.val, x v =
      ∏ p ∈ y.val, evalLiteral x p := by
  classical
  let yPos : Finset (V × Bool) := y.val.filter fun p ↦ p.2 = true
  let yNeg : Finset (V × Bool) := y.val.filter fun p ↦ p.2 = false
  let pos : Finset V := yPos.image Prod.fst
  let neg : Finset V := yNeg.image Prod.fst
  let supp : Finset V := y.val.image Prod.fst
  have hdisj_pn : Disjoint yPos yNeg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp [h1] at h2
  have hunion_pn : yPos ∪ yNeg = y.val := by ext ⟨v, b⟩; cases b <;> simp [yPos, yNeg]
  have hdisj_v : Disjoint pos neg := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hv2
    simp only [yPos, yNeg, Finset.mem_filter] at hp hq
    have := y.property.2 p hp.1 q hq.1 hqp.symm; simp [hp.2, hq.2] at this
  have hsupp_eq : supp = pos ∪ neg := by
    simp [supp, pos, neg, ← hunion_pn, Finset.image_union]
  have hprod_yPos : ∏ p ∈ yPos, evalLiteral x p = ∏ v ∈ pos, x v := by
    rw [Finset.prod_image]
    · exact Finset.prod_congr rfl fun p hp ↦ by
        simp [evalLiteral_def, (Finset.mem_filter.mp hp).2]
    · intro p hp q hq hpq
      exact Prod.ext hpq (y.property.2 p (Finset.mem_filter.mp hp).1 q
          (Finset.mem_filter.mp hq).1 hpq)
  have hprod_yNeg : ∏ p ∈ yNeg, evalLiteral x p = ∏ v ∈ neg, (1 - x v) := by
    rw [Finset.prod_image]
    · exact Finset.prod_congr rfl fun p hp ↦ by
        simp [evalLiteral_def, (Finset.mem_filter.mp hp).2]
    · intro p hp q hq hpq
      exact Prod.ext hpq (y.property.2 p (Finset.mem_filter.mp hp).1 q
          (Finset.mem_filter.mp hq).1 hpq)
  have hrhs : ∏ p ∈ y.val, evalLiteral x p =
      ∑ T ∈ neg.powerset, (-1 : ℝ) ^ T.card * ∏ v ∈ pos ∪ T, x v := by
    rw [← hunion_pn, Finset.prod_union hdisj_pn, hprod_yPos, hprod_yNeg,
      prod_one_sub_eq_sum_powerset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.prod_union (hdisj_v.mono_right (Finset.mem_powerset.mp hT))]; ring
  rw [hrhs]
  have hfilter : ∑ S : QuadIndex V, termQuadCoeff y S * ∏ v ∈ S.val, x v =
      ∑ S ∈ Finset.univ.filter (fun S : QuadIndex V ↦ pos ⊆ S.val ∧ S.val ⊆ supp),
        (-1 : ℝ) ^ (S.val.card - pos.card) * ∏ v ∈ S.val, x v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [termQuadCoeff_def, yPos, pos, supp]; split_ifs <;> ring
  rw [hfilter]
  have hpos_sub : pos ⊆ supp := by rw [hsupp_eq]; exact Finset.subset_union_left
  have hneg_sub : neg ⊆ supp := by rw [hsupp_eq]; exact Finset.subset_union_right
  refine (Finset.sum_bij
    (fun (T : Finset V) (hT : T ∈ neg.powerset) ↦
      (⟨pos ∪ T, (Finset.card_le_card (Finset.union_subset hpos_sub
        ((Finset.mem_powerset.mp hT).trans hneg_sub))).trans
        (Finset.card_image_le.trans y.property.1)⟩ : QuadIndex V))
    (fun T hT ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.subset_union_left,
        Finset.union_subset hpos_sub ((Finset.mem_powerset.mp hT).trans hneg_sub)⟩)
    (fun T₁ hT₁ T₂ hT₂ heq ↦ by
      have h1 : Disjoint pos T₁ := hdisj_v.mono_right (Finset.mem_powerset.mp hT₁)
      have h2 : Disjoint pos T₂ := hdisj_v.mono_right (Finset.mem_powerset.mp hT₂)
      simpa [Finset.union_sdiff_cancel_left h1, Finset.union_sdiff_cancel_left h2] using
        congrArg (fun B ↦ B \ pos) (congrArg Subtype.val heq))
    (fun S hS ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsupp_eq] at hS
      refine ⟨S.val \ pos, Finset.mem_powerset.mpr fun v hv ↦ ?_,
        Subtype.ext (Finset.union_sdiff_of_subset hS.1)⟩
      rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvpos⟩
      exact (Finset.mem_union.mp (hS.2 hvS)).resolve_left hvpos)
    (fun T hT ↦ by
      have hcard : (pos ∪ T).card - pos.card = T.card := by
        rw [Finset.card_union_of_disjoint (hdisj_v.mono_right (Finset.mem_powerset.mp hT)),
          Nat.add_sub_cancel_left]
      exact congrArg (fun k ↦ (-1 : ℝ) ^ k * ∏ v ∈ pos ∪ T, x v) hcard.symm)).symm

/-- Algebraic expansion mapping a posiform coefficient vector `β : PosiformTerm V → ℝ` to its
unique multilinear quadratic coefficient vector `posiformToQuad β : QuadIndex V → ℝ`. -/
noncomputable def posiformToQuad [Fintype V] (β : PosiformTerm V → ℝ) : QuadIndex V → ℝ :=
  let _ := Classical.decEq V
  fun S ↦ ∑ y : PosiformTerm V, β y * termQuadCoeff y S

lemma posiformToQuad_apply [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (S : QuadIndex V) :
    posiformToQuad β S = ∑ y : PosiformTerm V, β y * termQuadCoeff y S := by
  unfold posiformToQuad
  exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

/-- Exact polynomial identity: `evalQuadForm (posiformToQuad β) x = evalPosiform β x` holds for
every real vector `x : V → ℝ`. -/
theorem evalQuadForm_posiformToQuad [Fintype V] (β : PosiformTerm V → ℝ) (x : V → ℝ) :
    evalQuadForm (posiformToQuad β) x = evalPosiform β x := by
  classical
  rw [evalQuadForm_def, evalPosiform_def]
  simp_rw [posiformToQuad_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_termQuadCoeff_mul_prod]

/-- Algebraic characterization of `P_2(c)`: `β` represents `c` as a quadratic posiform if and only
if `β` has nonnegative non-constant coefficients and expands to `c`. -/
theorem isPosiformRep_iff_posiformToQuad_eq [Fintype V]
    (c : QuadIndex V → ℝ) (β : PosiformTerm V → ℝ) :
    IsPosiformRep c β ↔ IsPosiformNonneg β ∧ posiformToQuad β = c := by
  rw [isPosiformRep_iff, ← evalQuadForm_eq_on_binary_iff]
  exact and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ by rw [evalQuadForm_posiformToQuad]

private lemma exists_posiform_for_monomial [Fintype V] (S : QuadIndex V) (a : ℝ) :
    ∃ β : PosiformTerm V → ℝ, IsPosiformNonneg β ∧
      ∀ x : V → ℝ, evalPosiform β x = a * ∏ v ∈ S.val, x v := by
  classical
  let δ (y₀ : PosiformTerm V) (r : ℝ) : PosiformTerm V → ℝ := fun y ↦ if y = y₀ then r else 0
  have hδ_nn : ∀ (y₀ : PosiformTerm V) (r : ℝ), (y₀ = PosiformTerm.empty ∨ 0 ≤ r) →
      IsPosiformNonneg (δ y₀ r) := fun y₀ r hr y hy ↦ by
    simp only [δ]; split_ifs with heq
    · subst heq; exact hr.resolve_left hy
    · exact le_rfl
  rcases QuadIndex.eq_empty_or_single_or_pair S with rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · exact ⟨δ PosiformTerm.empty a, hδ_nn _ _ (Or.inl rfl), fun x ↦ by
      simp [δ, evalPosiform_single_term]⟩
  · by_cases ha : 0 ≤ a
    · exact ⟨δ (PosiformTerm.single v true) a, hδ_nn _ _ (Or.inr ha), fun x ↦ by
        simp [δ, evalPosiform_single_term]⟩
    · push Not at ha
      refine ⟨δ PosiformTerm.empty a + δ (PosiformTerm.single v false) (-a),
        (hδ_nn _ _ (Or.inl rfl)).add (hδ_nn _ _ (Or.inr (by linarith))), fun x ↦ ?_⟩
      simp only [evalPosiform_add, δ, evalPosiform_single_term, PosiformTerm.val_empty,
        Finset.prod_empty, PosiformTerm.val_single, Finset.prod_singleton, evalLiteral_false,
        QuadIndex.val_single]
      ring
  · by_cases ha : 0 ≤ a
    · refine ⟨δ (PosiformTerm.pair huv true true) a, hδ_nn _ _ (Or.inr ha), fun x ↦ ?_⟩
      simp only [δ, evalPosiform_single_term, prod_evalLiteral_pair, evalLiteral_true,
        QuadIndex.val_pair, Finset.prod_pair huv]
    · push Not at ha
      have hna : 0 ≤ -a := by linarith
      refine ⟨δ PosiformTerm.empty a + δ (PosiformTerm.pair huv false false) (-a) +
          δ (PosiformTerm.pair huv false true) (-a) + δ (PosiformTerm.pair huv true false) (-a),
        (((hδ_nn _ _ (Or.inl rfl)).add (hδ_nn _ _ (Or.inr hna))).add
          (hδ_nn _ _ (Or.inr hna))).add (hδ_nn _ _ (Or.inr hna)), fun x ↦ ?_⟩
      simp only [evalPosiform_add, δ, evalPosiform_single_term, PosiformTerm.val_empty,
        Finset.prod_empty, prod_evalLiteral_pair, evalLiteral_false, evalLiteral_true,
        QuadIndex.val_pair, Finset.prod_pair huv]
      ring

/-- Every quadratic multilinear polynomial form admits at least one quadratic posiform
representation (`P_2(c) ≠ ∅`). -/
theorem exists_isPosiformRep [Fintype V] (c : QuadIndex V → ℝ) :
    ∃ β, IsPosiformRep c β := by
  classical
  choose βs hnn heval using fun S : QuadIndex V ↦ exists_posiform_for_monomial S (c S)
  refine ⟨fun y ↦ ∑ S : QuadIndex V, βs S y,
    fun y hy ↦ Finset.sum_nonneg fun S _ ↦ hnn S y hy, fun x _ ↦ ?_⟩
  rw [evalPosiform_def, evalQuadForm_def]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [← evalPosiform_def, heval S x]

/-- For any nonnegative quadratic posiform `β` and binary vector `x`, the constant offset `β_∅`
lower-bounds `evalPosiform β x`. -/
theorem posiformConst_le_evalPosiform [Fintype V] {β : PosiformTerm V → ℝ}
    (hβ : IsPosiformNonneg β) {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    β PosiformTerm.empty ≤ evalPosiform β x := by
  classical
  rw [evalPosiform_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ PosiformTerm.empty)]
  have h0 : β PosiformTerm.empty * ∏ p ∈ PosiformTerm.empty.val, evalLiteral x p =
      β PosiformTerm.empty := by simp
  have hrest : 0 ≤ ∑ y ∈ Finset.univ.erase PosiformTerm.empty,
      β y * ∏ p ∈ y.val, evalLiteral x p :=
    Finset.sum_nonneg fun y hy ↦ mul_nonneg (hβ y (Finset.ne_of_mem_erase hy))
      (Finset.prod_nonneg fun p _ ↦ evalLiteral_nonneg (hx.nonneg p.1) (hx.le_one p.1))
  linarith

/-- For any posiform representation `β ∈ P_2(c)` and binary vector `x`, the constant term `β_∅`
lower-bounds `evalQuadForm c x`. -/
theorem posiformConst_le_evalQuadForm [Fintype V] {c : QuadIndex V → ℝ}
    {β : PosiformTerm V → ℝ} (hβ : IsPosiformRep c β)
    {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    β PosiformTerm.empty ≤ evalQuadForm c x := by
  rw [← hβ.eval_eq x hx]
  exact posiformConst_le_evalPosiform hβ.isPosiformNonneg hx

/-- The set of constant terms `{β_∅ | β ∈ P_2(c)}` is bounded above (by `evalQuadForm c 0`). -/
theorem bddAbove_posiformConst [Fintype V] (c : QuadIndex V → ℝ) :
    BddAbove {r : ℝ | ∃ β, IsPosiformRep c β ∧ β PosiformTerm.empty = r} :=
  ⟨evalQuadForm c 0, fun _ ⟨_, hβ, hr⟩ ↦
    hr ▸ posiformConst_le_evalQuadForm hβ PaperLib.UnitCommitment.isBinaryVec_zero⟩

end Posiform

/-! ### Autarkies, maximal autarky domains, and the roof-dual bound -/

section Autarky

variable {V : Type*}

/-- A partial Boolean assignment `z : S → Bool` is an *autarky* of the quadratic posiform `β` if
every term `y ∈ Y_V` either has `β y = 0`, does not intersect `S`, or contains a literal in `S`
falsified by `z`. -/
def IsAutarky (β : PosiformTerm V → ℝ) (S : Finset V) (z : S → Bool) : Prop :=
  ∀ y : PosiformTerm V, β y = 0 ∨ (∀ p ∈ y.val, p.1 ∉ S) ∨
    ∃ p ∈ y.val, ∃ hp : p.1 ∈ S, z ⟨p.1, hp⟩ ≠ p.2

lemma isAutarky_def (β : PosiformTerm V → ℝ) (S : Finset V) (z : S → Bool) :
    IsAutarky β S z = (∀ y : PosiformTerm V, β y = 0 ∨ (∀ p ∈ y.val, p.1 ∉ S) ∨
      ∃ p ∈ y.val, ∃ hp : p.1 ∈ S, z ⟨p.1, hp⟩ ≠ p.2) := rfl

@[simp, grind =] lemma isAutarky_iff (β : PosiformTerm V → ℝ) (S : Finset V) (z : S → Bool) :
    IsAutarky β S z ↔ ∀ y : PosiformTerm V, β y = 0 ∨ (∀ p ∈ y.val, p.1 ∉ S) ∨
      ∃ p ∈ y.val, ∃ hp : p.1 ∈ S, z ⟨p.1, hp⟩ ≠ p.2 := Iff.rfl

/-- The empty partial assignment is always an autarky of any quadratic posiform. -/
theorem isAutarky_empty (β : PosiformTerm V → ℝ) (z : (∅ : Finset V) → Bool) :
    IsAutarky β ∅ z := fun _ ↦ Or.inr (Or.inl fun _ _ ↦ Finset.notMem_empty _)

/-- Override a real vector `x : V → ℝ` on `S` with the `{0, 1}` values of `z : S → Bool`. -/
def extendAssign [DecidableEq V] (S : Finset V) (z : S → Bool) (x : V → ℝ) : V → ℝ :=
  fun v ↦ if hv : v ∈ S then (if z ⟨v, hv⟩ then 1 else 0) else x v

lemma extendAssign_def [DecidableEq V] (S : Finset V) (z : S → Bool) (x : V → ℝ) :
    extendAssign S z x =
      fun v ↦ if hv : v ∈ S then (if z ⟨v, hv⟩ then 1 else 0) else x v := rfl

@[simp] lemma extendAssign_of_mem [DecidableEq V] {S : Finset V} (z : S → Bool)
    (x : V → ℝ) {v : V} (hv : v ∈ S) :
    extendAssign S z x v = if z ⟨v, hv⟩ then 1 else 0 := by simp [extendAssign, hv]

@[simp] lemma extendAssign_of_notMem [DecidableEq V] {S : Finset V} (z : S → Bool)
    (x : V → ℝ) {v : V} (hv : v ∉ S) :
    extendAssign S z x v = x v := by simp [extendAssign, hv]

/-- Overriding a binary vector with a partial Boolean assignment yields a binary vector. -/
theorem isBinaryVec_extendAssign [DecidableEq V] {S : Finset V} (z : S → Bool)
    {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    PaperLib.UnitCommitment.IsBinaryVec (extendAssign S z x) :=
  (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun v ↦ by
    by_cases hv : v ∈ S
    · rw [extendAssign_of_mem z x hv]; cases z ⟨v, hv⟩ <;> simp
    · rw [extendAssign_of_notMem z x hv]; exact (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx v

/-- Replacing coordinates in `S` by an autarky `z` of a nonnegative posiform `β` never increases
`evalPosiform β` on binary vectors. -/
theorem IsAutarky.evalPosiform_extendAssign_le [Fintype V] [DecidableEq V]
    {β : PosiformTerm V → ℝ} {S : Finset V} {z : S → Bool}
    (hβ : IsPosiformNonneg β) (hz : IsAutarky β S z)
    {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    evalPosiform β (extendAssign S z x) ≤ evalPosiform β x := by
  rw [evalPosiform_def, evalPosiform_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rcases hz y with hzero | hdisj | ⟨p, hp_mem, hpS, hne⟩
  · simp [hzero]
  · have hprod : ∏ p ∈ y.val, evalLiteral (extendAssign S z x) p =
        ∏ p ∈ y.val, evalLiteral x p :=
      Finset.prod_congr rfl fun p hp ↦ by
        simp only [evalLiteral_def, extendAssign_of_notMem z x (hdisj p hp)]
    rw [hprod]
  · have hy_ne : y ≠ PosiformTerm.empty := fun h ↦ by
      rw [h, PosiformTerm.val_empty] at hp_mem; exact Finset.notMem_empty p hp_mem
    have hprod0 : ∏ q ∈ y.val, evalLiteral (extendAssign S z x) q = 0 :=
      Finset.prod_eq_zero hp_mem (evalLiteral_eq_zero_of_ne (extendAssign_of_mem z x hpS) hne)
    rw [hprod0, mul_zero]
    exact mul_nonneg (hβ y hy_ne)
      (Finset.prod_nonneg fun q _ ↦ evalLiteral_nonneg (hx.nonneg q.1) (hx.le_one q.1))

/-- **Boros–Hammer Partial Optimality Theorem**: every autarky of any quadratic posiform
representation `β ∈ P_2(c)` is a partially optimal assignment for `c`. -/
theorem IsAutarky.isPartiallyOptimal [Fintype V] {c : QuadIndex V → ℝ}
    {β : PosiformTerm V → ℝ} {S : Finset V} {z : S → Bool}
    (hβ : IsPosiformRep c β) (hz : IsAutarky β S z) :
    IsPartiallyOptimal c S z := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_isQuadMinSol c
  let x := extendAssign S z x₀
  have hx_bin : PaperLib.UnitCommitment.IsBinaryVec x := isBinaryVec_extendAssign z hx₀.isBinaryVec
  refine ⟨x, ⟨hx_bin, fun x' hx' ↦ ?_⟩, fun v ↦ extendAssign_of_mem z x₀ v.property⟩
  calc
    evalQuadForm c x = evalPosiform β x := (hβ.eval_eq x hx_bin).symm
    _ ≤ evalPosiform β x₀ :=
      hz.evalPosiform_extendAssign_le hβ.isPosiformNonneg hx₀.isBinaryVec
    _ = evalQuadForm c x₀ := hβ.eval_eq x₀ hx₀.isBinaryVec
    _ ≤ evalQuadForm c x' := hx₀.le_of_isBinaryVec hx'

/-- Left-biased union of two partial Boolean assignments `z₁ : S₁ → Bool` and `z₂ : S₂ → Bool`,
agreeing with `z₁` on `S₁` and with `z₂` on `S₂ \ S₁`. -/
def unionAssign [DecidableEq V] {S₁ S₂ : Finset V}
    (z₁ : S₁ → Bool) (z₂ : S₂ → Bool) : ↥(S₁ ∪ S₂) → Bool :=
  fun v ↦ if hv : v.val ∈ S₁ then z₁ ⟨v.val, hv⟩
    else z₂ ⟨v.val, (Finset.mem_union.mp v.property).resolve_left hv⟩

lemma unionAssign_def [DecidableEq V] {S₁ S₂ : Finset V}
    (z₁ : S₁ → Bool) (z₂ : S₂ → Bool) :
    unionAssign z₁ z₂ = fun v ↦ if hv : v.val ∈ S₁ then z₁ ⟨v.val, hv⟩
      else z₂ ⟨v.val, (Finset.mem_union.mp v.property).resolve_left hv⟩ := rfl

@[simp] lemma unionAssign_of_mem_left [DecidableEq V] {S₁ S₂ : Finset V}
    (z₁ : S₁ → Bool) (z₂ : S₂ → Bool) {v : V} (hv : v ∈ S₁) :
    unionAssign z₁ z₂ ⟨v, Finset.mem_union_left S₂ hv⟩ = z₁ ⟨v, hv⟩ := by
  simp [unionAssign, hv]

@[simp] lemma unionAssign_of_notMem_left [DecidableEq V] {S₁ S₂ : Finset V}
    (z₁ : S₁ → Bool) (z₂ : S₂ → Bool) {v : V} (hv₁ : v ∉ S₁) (hv₂ : v ∈ S₂) :
    unionAssign z₁ z₂ ⟨v, Finset.mem_union_right S₁ hv₂⟩ = z₂ ⟨v, hv₂⟩ := by
  simp [unionAssign, hv₁]

/-- Autarkies of a quadratic posiform are closed under left-biased union `unionAssign`. -/
theorem IsAutarky.union [DecidableEq V] {β : PosiformTerm V → ℝ}
    {S₁ S₂ : Finset V} {z₁ : S₁ → Bool} {z₂ : S₂ → Bool}
    (h₁ : IsAutarky β S₁ z₁) (h₂ : IsAutarky β S₂ z₂) :
    IsAutarky β (S₁ ∪ S₂) (unionAssign z₁ z₂) := by
  intro y
  rcases h₁ y with hzero | hdisj₁ | ⟨p, hp_mem, hp₁, hne₁⟩
  · exact Or.inl hzero
  · rcases h₂ y with hzero | hdisj₂ | ⟨p, hp_mem, hp₂, hne₂⟩
    · exact Or.inl hzero
    · exact Or.inr (Or.inl fun p hp hm ↦
        (Finset.mem_union.mp hm).elim (hdisj₁ p hp) (hdisj₂ p hp))
    · refine Or.inr (Or.inr ⟨p, hp_mem, Finset.mem_union_right S₁ hp₂, ?_⟩)
      rw [unionAssign_of_notMem_left z₁ z₂ (hdisj₁ p hp_mem) hp₂]; exact hne₂
  · refine Or.inr (Or.inr ⟨p, hp_mem, Finset.mem_union_left S₂ hp₁, ?_⟩)
    rw [unionAssign_of_mem_left z₁ z₂ hp₁]; exact hne₁

/-- The union of two autarky domains of `β` is again an autarky domain of `β`. -/
theorem IsAutarky.exists_union [DecidableEq V] {β : PosiformTerm V → ℝ}
    {S₁ S₂ : Finset V} {z₁ : S₁ → Bool} {z₂ : S₂ → Bool}
    (h₁ : IsAutarky β S₁ z₁) (h₂ : IsAutarky β S₂ z₂) :
    ∃ z : ↥(S₁ ∪ S₂) → Bool, IsAutarky β (S₁ ∪ S₂) z :=
  ⟨unionAssign z₁ z₂, h₁.union h₂⟩

/-- The unique inclusion-maximal autarky domain `S(β) ⊆ V` of a quadratic posiform `β`. -/
noncomputable def maxAutarkyDomain [Fintype V] (β : PosiformTerm V → ℝ) : Finset V :=
  let _ := Classical.decPred fun v : V ↦
    ∃ S : Finset V, ∃ z : S → Bool, IsAutarky β S z ∧ v ∈ S
  Finset.univ.filter fun v : V ↦
    ∃ S : Finset V, ∃ z : S → Bool, IsAutarky β S z ∧ v ∈ S

@[simp, grind =] theorem mem_maxAutarkyDomain_iff [Fintype V]
    (β : PosiformTerm V → ℝ) (v : V) :
    v ∈ maxAutarkyDomain β ↔
      ∃ S : Finset V, ∃ z : S → Bool, IsAutarky β S z ∧ v ∈ S := by
  simp [maxAutarkyDomain]

/-- Every autarky domain of `β` is contained in `maxAutarkyDomain β`. -/
theorem subset_maxAutarkyDomain_of_isAutarky [Fintype V] {β : PosiformTerm V → ℝ}
    {S : Finset V} {z : S → Bool} (h : IsAutarky β S z) : S ⊆ maxAutarkyDomain β :=
  fun v hv ↦ (mem_maxAutarkyDomain_iff β v).mpr ⟨S, z, h, hv⟩

/-- There exists an autarky of `β` whose domain is the entire `maxAutarkyDomain β`. -/
theorem exists_isAutarky_maxAutarkyDomain [Fintype V] (β : PosiformTerm V → ℝ) :
    ∃ z : maxAutarkyDomain β → Bool, IsAutarky β (maxAutarkyDomain β) z := by
  classical
  have hcover : ∀ T : Finset V, T ⊆ maxAutarkyDomain β →
      ∃ S : Finset V, T ⊆ S ∧ ∃ z : S → Bool, IsAutarky β S z := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, Finset.empty_subset ∅,
        fun v ↦ False.elim (Finset.notMem_empty v.val v.property), isAutarky_empty β _⟩
    | insert v T _ ih =>
      intro hsub
      obtain ⟨S₁, z₁, h₁, hv₁⟩ := (mem_maxAutarkyDomain_iff β v).mp
        (hsub (Finset.mem_insert_self v T))
      obtain ⟨S₂, hTS₂, z₂, h₂⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert v T) hsub)
      obtain ⟨z, hz⟩ := h₁.exists_union h₂
      exact ⟨S₁ ∪ S₂, Finset.insert_subset (Finset.mem_union_left S₂ hv₁)
        (hTS₂.trans Finset.subset_union_right), z, hz⟩
  obtain ⟨S, hmaxS, z, hz⟩ := hcover (maxAutarkyDomain β) Finset.Subset.rfl
  obtain rfl : S = maxAutarkyDomain β :=
    Finset.Subset.antisymm (subset_maxAutarkyDomain_of_isAutarky hz) hmaxS
  exact ⟨z, hz⟩

/-- `maxAutarkyDomain β` is the greatest element (under inclusion) of the family of autarky
domains of `β`. -/
theorem isGreatest_maxAutarkyDomain [Fintype V] (β : PosiformTerm V → ℝ) :
    IsGreatest {S : Finset V | ∃ z : S → Bool, IsAutarky β S z} (maxAutarkyDomain β) :=
  ⟨exists_isAutarky_maxAutarkyDomain β,
    fun _ ⟨_, h⟩ ↦ subset_maxAutarkyDomain_of_isAutarky h⟩

/-- The union `S(c) = ⋃ {S(β) | β ∈ P_2(c)}` of all variables fixable by an autarky of some
quadratic posiform representing `c`. -/
noncomputable def allPosiformAutarkyDomain [Fintype V] (c : QuadIndex V → ℝ) : Finset V :=
  let _ := Classical.decPred fun v : V ↦
    ∃ β, IsPosiformRep c β ∧ v ∈ maxAutarkyDomain β
  Finset.univ.filter fun v : V ↦ ∃ β, IsPosiformRep c β ∧ v ∈ maxAutarkyDomain β

@[simp, grind =] theorem mem_allPosiformAutarkyDomain_iff [Fintype V]
    (c : QuadIndex V → ℝ) (v : V) :
    v ∈ allPosiformAutarkyDomain c ↔
      ∃ β, IsPosiformRep c β ∧ v ∈ maxAutarkyDomain β := by
  simp [allPosiformAutarkyDomain]

/-- For every `β ∈ P_2(c)`, `maxAutarkyDomain β ⊆ allPosiformAutarkyDomain c`. -/
theorem maxAutarkyDomain_subset_allPosiformAutarkyDomain [Fintype V]
    {c : QuadIndex V → ℝ} {β : PosiformTerm V → ℝ} (hβ : IsPosiformRep c β) :
    maxAutarkyDomain β ⊆ allPosiformAutarkyDomain c :=
  fun v hv ↦ (mem_allPosiformAutarkyDomain_iff c v).mpr ⟨β, hβ, hv⟩

/-- The roof-dual bound `r(c) = sup {β_∅ | β ∈ P_2(c)}` of a QUBO instance `c`. -/
noncomputable def roofDualBound [Fintype V] (c : QuadIndex V → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ β, IsPosiformRep c β ∧ β PosiformTerm.empty = r}

lemma roofDualBound_def [Fintype V] (c : QuadIndex V → ℝ) :
    roofDualBound c =
      sSup {r : ℝ | ∃ β, IsPosiformRep c β ∧ β PosiformTerm.empty = r} := rfl

/-- The constant offset of any `β ∈ P_2(c)` is at most `roofDualBound c`. -/
theorem posiformConst_le_roofDualBound [Fintype V] {c : QuadIndex V → ℝ}
    {β : PosiformTerm V → ℝ} (hβ : IsPosiformRep c β) :
    β PosiformTerm.empty ≤ roofDualBound c :=
  le_csSup (bddAbove_posiformConst c) ⟨β, hβ, rfl⟩

/-- The roof-dual bound `roofDualBound c` lower-bounds `evalQuadForm c x` on every binary vector
`x ∈ {0, 1}^V`. -/
theorem roofDualBound_le_of_isBinaryVec [Fintype V] (c : QuadIndex V → ℝ)
    {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    roofDualBound c ≤ evalQuadForm c x := by
  obtain ⟨β₀, hβ₀⟩ := exists_isPosiformRep c
  exact csSup_le ⟨β₀ PosiformTerm.empty, β₀, hβ₀, rfl⟩
    fun _ ⟨_, hβ, hr⟩ ↦ hr ▸ posiformConst_le_evalQuadForm hβ hx

/-- A posiform representation `β ∈ P_2(c)` is roof-dual-optimal if its constant offset attains
`roofDualBound c`. -/
def IsRoofDualOptimal [Fintype V] (c : QuadIndex V → ℝ) (β : PosiformTerm V → ℝ) : Prop :=
  IsPosiformRep c β ∧ β PosiformTerm.empty = roofDualBound c

lemma isRoofDualOptimal_def [Fintype V] (c : QuadIndex V → ℝ) (β : PosiformTerm V → ℝ) :
    IsRoofDualOptimal c β = (IsPosiformRep c β ∧ β PosiformTerm.empty = roofDualBound c) := rfl

@[simp, grind =] lemma isRoofDualOptimal_iff [Fintype V]
    (c : QuadIndex V → ℝ) (β : PosiformTerm V → ℝ) :
    IsRoofDualOptimal c β ↔
      IsPosiformRep c β ∧ β PosiformTerm.empty = roofDualBound c := Iff.rfl

end Autarky

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private def witnessQuadFin2 : QuadIndex (Fin 2) → ℝ := fun S ↦
  if S = QuadIndex.single 0 then -1 else if S = QuadIndex.single 1 then 1 else 0

private def witnessPosiformFin2 : PosiformTerm (Fin 2) → ℝ :=
  (fun y ↦ if y = PosiformTerm.empty then (-1 : ℝ) else 0) +
  (fun y ↦ if y = PosiformTerm.single 0 false then (1 : ℝ) else 0) +
  (fun y ↦ if y = PosiformTerm.single 1 true then (1 : ℝ) else 0)

private lemma evalQuadForm_witnessQuadFin2 (x : Fin 2 → ℝ) :
    evalQuadForm witnessQuadFin2 x = -x 0 + x 1 := by
  rw [evalQuadForm_eq_split]
  have hne : QuadIndex.single (0 : Fin 2) ≠ QuadIndex.single 1 := fun h ↦ by
    have := QuadIndex.single_injective h; norm_num at this
  have h2 : ∑ S : {S : Finset (Fin 2) // S.card = 2},
      witnessQuadFin2 ⟨S.val, S.property.le⟩ * ∏ v ∈ S.val, x v = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hns : ∀ v : Fin 2, (⟨S.val, S.property.le⟩ : QuadIndex (Fin 2)) ≠ QuadIndex.single v :=
      fun v h ↦ by
        have hc := congrArg (fun T : QuadIndex (Fin 2) ↦ T.val.card) h
        simp [S.property] at hc
    simp [witnessQuadFin2, hns 0, hns 1]
  rw [h2, add_zero, Fin.sum_univ_two]
  simp [witnessQuadFin2, (QuadIndex.single_ne_empty _).symm, hne.symm]

private lemma evalPosiform_witnessPosiformFin2 (x : Fin 2 → ℝ) :
    evalPosiform witnessPosiformFin2 x = -x 0 + x 1 := by
  simp only [witnessPosiformFin2, evalPosiform_add, evalPosiform_single_term,
    PosiformTerm.val_empty, Finset.prod_empty, PosiformTerm.val_single, Finset.prod_singleton,
    evalLiteral_false, evalLiteral_true]
  ring

private lemma isPosiformNonneg_witnessFin2 : IsPosiformNonneg witnessPosiformFin2 := by
  intro y hy
  simp only [witnessPosiformFin2, Pi.add_apply, hy, ↓reduceIte, zero_add]
  split_ifs <;> norm_num

private lemma isPosiformRep_witnessFin2 : IsPosiformRep witnessQuadFin2 witnessPosiformFin2 :=
  ⟨isPosiformNonneg_witnessFin2, fun x _ ↦ by
    rw [evalPosiform_witnessPosiformFin2, evalQuadForm_witnessQuadFin2]⟩

private lemma isAutarky_witnessFin2 :
    IsAutarky witnessPosiformFin2 Finset.univ (fun v ↦ v.val == 0) := by
  intro y
  by_cases h0 : y = PosiformTerm.empty
  · subst h0; exact Or.inr (Or.inl fun _ hp ↦ (Finset.notMem_empty _ hp).elim)
  · by_cases h1 : y = PosiformTerm.single 0 false
    · subst h1; exact Or.inr (Or.inr ⟨(0, false), by simp, Finset.mem_univ 0, by decide⟩)
    · by_cases h2 : y = PosiformTerm.single 1 true
      · subst h2; exact Or.inr (Or.inr ⟨(1, true), by simp, Finset.mem_univ 1, by decide⟩)
      · exact Or.inl (by simp [witnessPosiformFin2, h0, h1, h2])

private lemma isQuadMinSol_witnessFin2 : IsQuadMinSol witnessQuadFin2 (![(1 : ℝ), 0]) := by
  refine ⟨(PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
    fin_cases i <;> [exact Or.inr rfl; exact Or.inl rfl], fun x' hx' ↦ ?_⟩
  rw [evalQuadForm_witnessQuadFin2, evalQuadForm_witnessQuadFin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [hx'.le_one 0, hx'.nonneg 1]

/-- Positive `Fin 2` witness for `IsPosiformNonneg`. -/
theorem exists_isPosiformNonneg_fin_two :
    ∃ β : PosiformTerm (Fin 2) → ℝ, IsPosiformNonneg β :=
  ⟨witnessPosiformFin2, isPosiformNonneg_witnessFin2⟩

/-- Negative `Fin 2` witness for `IsPosiformNonneg`: `-x₀` has a negative coefficient. -/
theorem exists_not_isPosiformNonneg_fin_two :
    ∃ β : PosiformTerm (Fin 2) → ℝ, ¬ IsPosiformNonneg β :=
  ⟨fun y ↦ if y = PosiformTerm.single 0 true then -1 else 0, fun h ↦ by
    have h0 := h (PosiformTerm.single 0 true) (PosiformTerm.single_ne_empty 0 true)
    simp only [↓reduceIte] at h0; linarith⟩

/-- Positive `Fin 2` witness for `IsPosiformRep`. -/
theorem exists_isPosiformRep_fin_two :
    ∃ c : QuadIndex (Fin 2) → ℝ, ∃ β, IsPosiformRep c β :=
  ⟨witnessQuadFin2, witnessPosiformFin2, isPosiformRep_witnessFin2⟩

/-- Negative `Fin 2` witness for `IsPosiformRep`: the zero posiform fails for `-x₀ + x₁`. -/
theorem exists_not_isPosiformRep_fin_two :
    ∃ c : QuadIndex (Fin 2) → ℝ, ∃ β, ¬ IsPosiformRep c β := by
  refine ⟨witnessQuadFin2, 0, fun h ↦ ?_⟩
  have heq := h.eval_eq (![(1 : ℝ), 0]) isQuadMinSol_witnessFin2.isBinaryVec
  rw [evalPosiform_def, evalQuadForm_witnessQuadFin2] at heq
  simp at heq

/-- Positive `Fin 2` witness for `IsAutarky` on a nonempty domain. -/
theorem exists_isAutarky_fin_two :
    ∃ β : PosiformTerm (Fin 2) → ℝ, ∃ S : Finset (Fin 2), ∃ z : S → Bool,
      S.Nonempty ∧ IsAutarky β S z :=
  ⟨witnessPosiformFin2, Finset.univ, fun v ↦ v.val == 0, ⟨0, Finset.mem_univ 0⟩,
    isAutarky_witnessFin2⟩

/-- Negative `Fin 2` witness for `IsAutarky`. -/
theorem exists_not_isAutarky_fin_two :
    ∃ β : PosiformTerm (Fin 2) → ℝ, ∃ S : Finset (Fin 2), ∃ z : S → Bool,
      ¬ IsAutarky β S z := by
  refine ⟨witnessPosiformFin2, Finset.univ, fun _ ↦ false, fun h ↦ ?_⟩
  rcases h (PosiformTerm.single 0 false) with h0 | h1 | ⟨p, hp, _, hne⟩
  · have hne01 : PosiformTerm.single (0 : Fin 2) false ≠ PosiformTerm.single 1 true :=
      fun heq ↦ by
        have := congrArg Prod.fst
          (@PosiformTerm.single_injective (Fin 2) (0, false) (1, true) heq)
        norm_num at this
    simp [witnessPosiformFin2, PosiformTerm.single_ne_empty, hne01] at h0
  · exact h1 (0, false) (by simp) (Finset.mem_univ 0)
  · simp only [PosiformTerm.val_single, Finset.mem_singleton] at hp
    subst hp; simp at hne

/-- Positive `Fin 2` witness for `IsQuadMinSol`. -/
theorem exists_isQuadMinSol_fin_two :
    ∃ c : QuadIndex (Fin 2) → ℝ, ∃ x, IsQuadMinSol c x :=
  ⟨witnessQuadFin2, ![(1 : ℝ), 0], isQuadMinSol_witnessFin2⟩

/-- Negative `Fin 2` witness for `IsQuadMinSol`: `![0, 1]` fails to minimize `-x₀ + x₁`. -/
theorem exists_not_isQuadMinSol_fin_two :
    ∃ c : QuadIndex (Fin 2) → ℝ, ∃ x, ¬ IsQuadMinSol c x := by
  refine ⟨witnessQuadFin2, ![(0 : ℝ), 1], fun h ↦ ?_⟩
  have hle := h.le_of_isBinaryVec isQuadMinSol_witnessFin2.isBinaryVec
  rw [evalQuadForm_witnessQuadFin2, evalQuadForm_witnessQuadFin2] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  linarith

/-- Positive `Fin 2` witness for `IsPartiallyOptimal` on a nonempty domain. -/
theorem exists_isPartiallyOptimal_fin_two :
    ∃ c : QuadIndex (Fin 2) → ℝ, ∃ S : Finset (Fin 2), ∃ z : S → Bool,
      S.Nonempty ∧ IsPartiallyOptimal c S z :=
  ⟨witnessQuadFin2, Finset.univ, fun v ↦ v.val == 0, ⟨0, Finset.mem_univ 0⟩,
    isAutarky_witnessFin2.isPartiallyOptimal isPosiformRep_witnessFin2⟩

/-- Negative `Fin 2` witness for `IsPartiallyOptimal`. -/
theorem exists_not_isPartiallyOptimal_fin_two :
    ∃ c : QuadIndex (Fin 2) → ℝ, ∃ S : Finset (Fin 2), ∃ z : S → Bool,
      ¬ IsPartiallyOptimal c S z := by
  refine ⟨witnessQuadFin2, Finset.univ, fun _ ↦ false, ?_⟩
  rintro ⟨x, hx_min, hx_eq⟩
  have hle := hx_min.le_of_isBinaryVec isQuadMinSol_witnessFin2.isBinaryVec
  rw [evalQuadForm_witnessQuadFin2, evalQuadForm_witnessQuadFin2] at hle
  have hx0 : x 0 = 0 := by simpa using hx_eq ⟨0, Finset.mem_univ 0⟩
  have hx1 : x 1 = 0 := by simpa using hx_eq ⟨1, Finset.mem_univ 1⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  linarith

/-- Positive `Fin 2` witness for `IsRoofDualOptimal`. -/
theorem exists_isRoofDualOptimal_fin_two :
    ∃ c : QuadIndex (Fin 2) → ℝ, ∃ β, IsRoofDualOptimal c β := by
  refine ⟨witnessQuadFin2, witnessPosiformFin2, isPosiformRep_witnessFin2,
    le_antisymm (posiformConst_le_roofDualBound isPosiformRep_witnessFin2) ?_⟩
  have hle := roofDualBound_le_of_isBinaryVec witnessQuadFin2
    isQuadMinSol_witnessFin2.isBinaryVec
  rw [evalQuadForm_witnessQuadFin2] at hle
  simp only [witnessPosiformFin2, Pi.add_apply, ↓reduceIte,
    (PosiformTerm.single_ne_empty _ _).symm, Matrix.cons_val_zero, Matrix.cons_val_one] at hle ⊢
  linarith

end Witnesses

end Optimization.Qubo
