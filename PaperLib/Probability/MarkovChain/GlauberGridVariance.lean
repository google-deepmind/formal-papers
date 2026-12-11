/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.GlauberGridTowerChain
import PaperLib.Probability.MarkovChain.GlauberGridLocalDrift

/-!
# Variance of the Coupled Chain with Tower Moves

[GMP2004, Section 6.B]: the coupled chain changes the distance with
probability bounded below. The case analysis there uses tower moves that start at a cell with
exactly one higher neighbor in a height lift. This file shows that such a tower always exists.

## Main definitions

- `ProbabilityTheory.IsStraightStep`: three cells continue in a straight line.
- `ProbabilityTheory.negColoring`: the coloring $u \mapsto -c(u)$.
- `ProbabilityTheory.Improves`: two colorings have lifts of equal parity that are closer than two
  given height functions.
- `ProbabilityTheory.HasGoodLine`: a window of $(m + n - 1)!$ consecutive thresholds that all give
  improving steps.

## Main results

- `ProbabilityTheory.exists_isTower_of_unique_higher`: if `r` is the only neighbor of
  `x` above `x` in a height lift, then the straight tower from `x` through `r` exists.

## References

- [GMP2004] L. A. Goldberg, R. Martin, M. Paterson, *Random sampling of 3-colourings in
  $\mathbb{Z}^2$*, Random Structures Algorithms **24** (2004), no. 3, 279–302,
  DOI `10.1002/rsa.20002`.
-/

public section

open scoped BigOperators
open Finset Combinatorics.Grid

namespace ProbabilityTheory

variable {m n : ℕ}

/-! ### 1. Towers through a unique higher neighbor -/

section UniqueHigher

/-- `s` continues the step from `a` to `b` in a straight line. -/
def IsStraightStep (a b s : Fin m × Fin n) : Prop :=
  (a.fst : ℕ) + s.fst = 2 * b.fst ∧ (a.snd : ℕ) + s.snd = 2 * b.snd

/-- Definitional unfolding of `ProbabilityTheory.IsStraightStep`. -/
lemma isStraightStep_def (a b s : Fin m × Fin n) :
    IsStraightStep a b s ↔ (a.fst : ℕ) + s.fst = 2 * b.fst ∧ (a.snd : ℕ) + s.snd = 2 * b.snd :=
  Iff.rfl

/-- A neighbor `w` of `r` that is neither `x` nor the straight continuation of the step from `x`
to `r` closes a unit square with a neighbor `u ≠ r` of `x`. -/
private lemma exists_square_of_adj {x r w : Fin m × Fin n} (hxr : (rectGridGraph m n).Adj x r)
    (hrw : (rectGridGraph m n).Adj r w) (hwx : w ≠ x) (hs : ¬ IsStraightStep x r w) :
    ∃ u, (rectGridGraph m n).Adj x u ∧ (rectGridGraph m n).Adj u w ∧ u ≠ r := by
  rw [isStraightStep_def] at hs
  rcases rectGridGraph_adj_iff.mp hxr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases rectGridGraph_adj_iff.mp hrw with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exfalso
    rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
    · exact hs ⟨by rw [h1, h3]; omega, by omega⟩
    · exact hwx (Prod.ext (h3.symm.trans h1.symm) (Fin.ext (by omega)))
    · exact hwx (Prod.ext (h3.symm.trans h1.symm) (Fin.ext (by omega)))
    · exact hs ⟨by rw [h1, h3]; omega, by omega⟩
  · refine ⟨(w.fst, x.snd), ?_, ?_, ?_⟩
    · exact rectGridGraph_adj_iff.mpr (.inr ⟨rfl, by rw [h1]; omega⟩)
    · exact rectGridGraph_adj_iff.mpr (.inl ⟨rfl, by rw [← h3]; omega⟩)
    · intro he
      have := congrArg (fun z : Fin m × Fin n ↦ (z.snd : ℕ)) he
      simp only at this
      omega
  · refine ⟨(x.fst, w.snd), ?_, ?_, ?_⟩
    · exact rectGridGraph_adj_iff.mpr (.inl ⟨rfl, by rw [h1]; omega⟩)
    · exact rectGridGraph_adj_iff.mpr (.inr ⟨rfl, by rw [← h3]; omega⟩)
    · intro he
      have := congrArg (fun z : Fin m × Fin n ↦ (z.fst : ℕ)) he
      simp only at this
      omega
  · exfalso
    rcases h2 with h2 | h2 <;> rcases h4 with h4 | h4
    · exact hs ⟨by omega, by rw [h1, h3]; omega⟩
    · exact hwx (Prod.ext (Fin.ext (by omega)) (h3.symm.trans h1.symm))
    · exact hwx (Prod.ext (Fin.ext (by omega)) (h3.symm.trans h1.symm))
    · exact hs ⟨by omega, by rw [h1, h3]; omega⟩

variable {c : (rectGridGraph m n).Coloring (Fin 3)} {h : Fin m × Fin n → ℤ}

/-- Two cells with the same height in a height lift have the same color. -/
private lemma color_eq_of_isHeightLift (hl : IsHeightLift c h) {u v : Fin m × Fin n}
    (he : h u = h v) : c u = c v := by
  have hu := hl.emod_three u
  have hv := hl.emod_three v
  rw [he, hv] at hu
  exact Fin.ext (by exact_mod_cast hu.symm)

/-- Two cells with the same color in a height lift have heights congruent modulo $3$. -/
private lemma emod_eq_of_isHeightLift (hl : IsHeightLift c h) {u v : Fin m × Fin n}
    (he : c u = c v) : h u % 3 = h v % 3 := by
  rw [hl.emod_three u, hl.emod_three v, he]

/-- If `r` is the only neighbor above `x`, then every neighbor of `r` other than the straight
continuation of the step from `x` to `r` lies at the height of `x`. -/
lemma height_eq_of_unique_higher (hl : IsHeightLift c h) {x r : Fin m × Fin n}
    (hxr : (rectGridGraph m n).Adj x r) (hr : h r = h x + 1)
    (hlow : ∀ w, (rectGridGraph m n).Adj x w → w ≠ r → h w = h x - 1) {w : Fin m × Fin n}
    (hrw : (rectGridGraph m n).Adj r w) (hs : ¬ IsStraightStep x r w) : h w = h x := by
  by_cases hwx : w = x
  · rw [hwx]
  obtain ⟨u, hxu, huw, hur⟩ := exists_square_of_adj hxr hrw hwx hs
  have hu := hlow u hxu hur
  have h1 := hl.isHeightFn.sub_eq_one_or hrw
  have h2 := hl.isHeightFn.sub_eq_one_or huw
  omega

/-- If `r` is the only neighbor of `x` above `x` in a height lift, then the straight tower from
`x` through `r` exists: it climbs one level per step and ends at the first cell with no higher
neighbor. -/
theorem exists_isTower_of_unique_higher (hl : IsHeightLift c h) :
    ∀ (x r : Fin m × Fin n), (rectGridGraph m n).Adj x r → h r = h x + 1 →
      (∀ w, (rectGridGraph m n).Adj x w → w ≠ r → h w = h x - 1) →
      ∃ p k, IsTower c p k ∧ p 0 = x ∧ p 1 = r := by
  classical
  intro x₀ r₀
  set M : ℤ := Finset.univ.sup' ⟨x₀, Finset.mem_univ x₀⟩ h
  have hM : ∀ v, h v ≤ M := fun v ↦ Finset.le_sup' h (Finset.mem_univ v)
  suffices H : ∀ N : ℕ, ∀ (x r : Fin m × Fin n), (M - h x).toNat ≤ N →
      (rectGridGraph m n).Adj x r → h r = h x + 1 →
      (∀ w, (rectGridGraph m n).Adj x w → w ≠ r → h w = h x - 1) →
      ∃ p k, IsTower c p k ∧ p 0 = x ∧ p 1 = r from
    H _ x₀ r₀ le_rfl
  intro N
  induction N with
  | zero =>
    intro x r hN hxr hr _
    have := hM r
    omega
  | succ N ih =>
    intro x r hN hxr hr hlow
    have hunique : ∀ w, (rectGridGraph m n).Adj x w → c w = c r → w = r := by
      intro w hxw hc
      by_contra hwr
      have hw := hlow w hxw hwr
      have := emod_eq_of_isHeightLift hl hc
      omega
    by_cases hnext : ∃ s, (rectGridGraph m n).Adj r s ∧ IsStraightStep x r s ∧ h s = h r + 1
    · obtain ⟨s, hrs, hst, hsr⟩ := hnext
      have hlow' : ∀ w, (rectGridGraph m n).Adj r w → w ≠ s → h w = h r - 1 := by
        intro w hrw hws
        by_cases hsw : IsStraightStep x r w
        · exfalso
          refine hws (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
          · have := hsw.left; have := hst.left; omega
          · have := hsw.right; have := hst.right; omega
        · have := height_eq_of_unique_higher hl hxr hr hlow hrw hsw
          omega
      obtain ⟨p, k, hp, hp0, hp1⟩ := ih r s (by omega) hrs hsr hlow'
      refine ⟨fun i ↦ Nat.casesOn i x p, k + 1, ?_, rfl, hp0⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simpa [hp0] using hxr
        | succ i => simpa using hp.adj i (by omega)
      · intro i hi
        cases i with
        | zero =>
          simp only [hp0, hp1]
          exact hst
        | succ i => simpa using hp.straight i (by omega)
      · intro i hi w hw hc
        cases i with
        | zero =>
          simp only [hp0] at hw hc ⊢
          exact hunique w hw hc
        | succ i => simpa using hp.unique i (by omega) w (by simpa using hw) (by simpa using hc)
      · intro w w' hw hw'
        simpa using hp.last w w' (by simpa using hw) (by simpa using hw')
    · simp only [not_exists, not_and] at hnext
      have hall : ∀ w, (rectGridGraph m n).Adj r w → h w = h x := by
        intro w hrw
        by_cases hsw : IsStraightStep x r w
        · have h1 := hl.isHeightFn.sub_eq_one_or hrw
          have h2 := hnext w hrw hsw
          omega
        · exact height_eq_of_unique_higher hl hxr hr hlow hrw hsw
      refine ⟨fun i ↦ if i = 0 then x else r, 1, ?_, rfl, rfl⟩
      refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
      · intro i hi
        obtain rfl : i = 0 := by omega
        simpa using hxr
      · intro i hi
        omega
      · intro i hi w hw hc
        obtain rfl : i = 0 := by omega
        simp only [↓reduceIte] at hw hc ⊢
        exact hunique w hw hc
      · intro w w' hw hw'
        simp only [one_ne_zero, ↓reduceIte] at hw hw'
        exact color_eq_of_isHeightLift hl ((hall w hw).trans (hall w' hw').symm)

/-- Non-vacuity: three cells of one column in a straight line. -/
example : IsStraightStep (m := 3) (n := 1) (0, 0) (1, 0) (2, 0) := ⟨by decide, by decide⟩

end UniqueHigher

/-! ### Color negation -/

section Neg

/-- The coloring $u \mapsto -c(u)$, which is proper since negation on `Fin 3` is injective. -/
@[expose]
def negColoring (c : (rectGridGraph m n).Coloring (Fin 3)) : (rectGridGraph m n).Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun u ↦ -c u) fun hadj heq ↦ c.valid hadj (neg_injective heq)

/-- Pointwise evaluation of `ProbabilityTheory.negColoring`. -/
@[simp]
lemma negColoring_apply (c : (rectGridGraph m n).Coloring (Fin 3)) (u : Fin m × Fin n) :
    negColoring c u = -c u := rfl

/-- Negating twice gives back the coloring. -/
@[simp]
lemma negColoring_negColoring (c : (rectGridGraph m n).Coloring (Fin 3)) :
    negColoring (negColoring c) = c := by
  ext u
  simp

private lemma fin_three_neg_val (a : Fin 3) : (((-a : Fin 3) : ℕ) : ℤ) = (-((a : ℕ) : ℤ)) % 3 := by
  fin_cases a <;> rfl

/-- Negated heights lift the negated coloring. -/
theorem isHeightLift_neg {c : (rectGridGraph m n).Coloring (Fin 3)} {h : Fin m × Fin n → ℤ}
    (hl : IsHeightLift c h) : IsHeightLift (negColoring c) (fun u ↦ -h u) := by
  refine ⟨hl.isHeightFn.neg, fun u ↦ ?_⟩
  -- the lifted height at `u` is `-h u` by beta reduction
  change (-h u) % 3 = _
  rw [negColoring_apply, fin_three_neg_val, ← hl.emod_three u]
  omega

variable {c : (rectGridGraph m n).Coloring (Fin 3)} {x : Fin m × Fin n} {col : Fin 3}

private lemma isFreeColor_neg : IsFreeColor (negColoring c) x (-col) ↔ IsFreeColor c x col := by
  simp only [isFreeColor_def, negColoring_apply, ne_eq, neg_inj]

private lemma glauberStep_neg :
    glauberStep (negColoring c) x (-col) = negColoring (glauberStep c x col) := by
  ext u
  simp only [glauberStep_apply, negColoring_apply, ne_eq, neg_inj]
  split_ifs <;> rfl

private lemma isTower_neg {p : ℕ → Fin m × Fin n} {k : ℕ} :
    IsTower (negColoring c) p k ↔ IsTower c p k := by
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro i hi w hw hc
    exact h4 i hi w hw (by simp [hc])
  · intro w w' hw hw'
    simpa using h5 w w' hw hw'
  · intro i hi w hw hc
    exact h4 i hi w hw (neg_injective hc)
  · intro w w' hw hw'
    simp [h5 w w' hw hw']

private lemma isTowerAt_neg {p : ℕ → Fin m × Fin n} {k : ℕ} :
    IsTowerAt (negColoring c) x (-col) p k ↔ IsTowerAt c x col p k := by
  simp only [isTowerAt_def, isTower_neg, negColoring_apply, neg_inj]

private lemma hasTowerAt_neg : HasTowerAt (negColoring c) x (-col) ↔ HasTowerAt c x col := by
  simp only [hasTowerAt_def, isTowerAt_neg]

private lemma auxAccept_neg : auxAccept (negColoring c) x (-col) = auxAccept c x col := by
  by_cases hf : IsFreeColor c x col
  · rw [auxAccept_of_isFreeColor hf, auxAccept_of_isFreeColor (isFreeColor_neg.mpr hf)]
  have hf' : ¬ IsFreeColor (negColoring c) x (-col) := fun h ↦ hf (isFreeColor_neg.mp h)
  by_cases ht : HasTowerAt c x col
  · rw [auxAccept_of_isTowerAt hf ht.spec, auxAccept_of_isTowerAt hf' (isTowerAt_neg.mpr ht.spec)]
  · rw [auxAccept_of_not hf ht, auxAccept_of_not hf' fun h ↦ ht (hasTowerAt_neg.mp h)]

private lemma towerMove_neg {p : ℕ → Fin m × Fin n} {k : ℕ} (ht : IsTower c p k)
    (ht' : IsTower (negColoring c) p k) : towerMove ht' = negColoring (towerMove ht) := by
  ext u
  simp only [towerMove_def, towerShift_apply, towerShiftColor_def, negColoring_apply]
  split_ifs <;> congr 1; abel

private lemma auxResult_neg :
    auxResult (negColoring c) x (-col) = negColoring (auxResult c x col) := by
  by_cases hf : IsFreeColor c x col
  · rw [auxResult_of_isFreeColor hf, auxResult_of_isFreeColor (isFreeColor_neg.mpr hf),
      glauberStep_neg]
  have hf' : ¬ IsFreeColor (negColoring c) x (-col) := fun h ↦ hf (isFreeColor_neg.mp h)
  by_cases ht : HasTowerAt c x col
  · rw [auxResult_of_isTowerAt hf ht.spec, auxResult_of_isTowerAt hf' (isTowerAt_neg.mpr ht.spec),
      towerMove_neg]
  · rw [auxResult_of_not hf ht, auxResult_of_not hf' fun h ↦ ht (hasTowerAt_neg.mp h)]

/-- **Color negation commutes with the chain**: the seed $(x, -c, u)$ moves $-\sigma$ to the
negation of where $(x, c, u)$ moves $\sigma$. -/
theorem auxStep_neg (u : Fin (auxDen m n)) :
    auxStep (negColoring c) (x, -col, u) = negColoring (auxStep c (x, col, u)) := by
  simp only [auxStep_def, auxAccept_neg, auxResult_neg]
  split_ifs <;> rfl

end Neg

/-! ### Improving steps -/

section Improve

/-- The colorings $\sigma'$, $\tau'$ have lifts of equal parity that are closer than $h_1$, $h_2$
in `ProbabilityTheory.heightDist`. -/
def Improves (h₁ h₂ : Fin m × Fin n → ℤ) (σ' τ' : (rectGridGraph m n).Coloring (Fin 3)) : Prop :=
  ∃ g₁ g₂, IsHeightLift σ' g₁ ∧ IsHeightLift τ' g₂ ∧ (∀ u, (g₁ u - g₂ u) % 2 = 0) ∧
    heightDist g₁ g₂ < heightDist h₁ h₂

variable {h₁ h₂ : Fin m × Fin n → ℤ} {σ τ σ' τ' : (rectGridGraph m n).Coloring (Fin 3)}

/-- `Improves` is symmetric in the two colorings and their lifts. -/
lemma Improves.swap (hi : Improves h₁ h₂ σ' τ') : Improves h₂ h₁ τ' σ' := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hpar, hlt⟩ := hi
  refine ⟨g₂, g₁, hg₂, hg₁, fun u ↦ by have := hpar u; omega, ?_⟩
  rwa [heightDist_comm, heightDist_comm h₂]

private lemma heightDist_neg (a b : Fin m × Fin n → ℤ) :
    heightDist (fun u ↦ -a u) (fun u ↦ -b u) = heightDist b a := by
  simp only [heightDist_def]
  exact sum_congr rfl fun u _ ↦ by omega

private lemma Improves.neg (hi : Improves h₁ h₂ σ' τ') :
    Improves (fun u ↦ -h₂ u) (fun u ↦ -h₁ u) (negColoring τ') (negColoring σ') := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hpar, hlt⟩ := hi
  refine ⟨fun u ↦ -g₂ u, fun u ↦ -g₁ u, isHeightLift_neg hg₂, isHeightLift_neg hg₁,
    fun u ↦ by have := hpar u; beta_reduce; omega, ?_⟩
  rwa [heightDist_neg, heightDist_neg]

/-- An improving step lowers the distance of a pair whose lifts realize it. -/
private lemma Improves.dist_lt (hd : 2 * (glauberGraph m n).dist σ τ = heightDist h₁ h₂)
    (hi : Improves h₁ h₂ σ' τ') : (glauberGraph m n).dist σ' τ' < (glauberGraph m n).dist σ τ := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hpar, hlt⟩ := hi
  have h3 : 2 * (glauberGraph m n).dist σ' τ' ≤ heightDist g₁ g₂ :=
    two_mul_dist_le_heightDist hg₁ hg₂ hpar
  have h4 : heightDist g₁ g₂ < heightDist h₁ h₂ := hlt
  omega

/-- Pointwise no farther and strictly closer somewhere is an improvement. -/
lemma improves_of_le {g₁ g₂ : Fin m × Fin n → ℤ} (hg₁ : IsHeightLift σ' g₁)
    (hg₂ : IsHeightLift τ' g₂) (hpar : ∀ u, (g₁ u - g₂ u) % 2 = 0)
    (hle : ∀ u, (g₁ u - g₂ u).natAbs ≤ (h₁ u - h₂ u).natAbs)
    (hlt : ∃ u, (g₁ u - g₂ u).natAbs < (h₁ u - h₂ u).natAbs) : Improves h₁ h₂ σ' τ' := by
  refine ⟨g₁, g₂, hg₁, hg₂, hpar, ?_⟩
  obtain ⟨v, hv⟩ := hlt
  simp only [heightDist_def]
  exact sum_lt_sum (fun u _ ↦ hle u) ⟨v, mem_univ v, hv⟩

/-- Seeds $(x, c, u)$ with $u$ in a window of $(m+n-1)!$ consecutive thresholds that all give
improving steps. -/
def HasGoodLine (h₁ h₂ : Fin m × Fin n → ℤ) (σ τ : (rectGridGraph m n).Coloring (Fin 3)) :
    Prop :=
  ∃ x col lo, lo + (m + n - 1).factorial ≤ auxDen m n ∧
    ∀ u : Fin (auxDen m n), lo ≤ (u : ℕ) → (u : ℕ) < lo + (m + n - 1).factorial →
      Improves h₁ h₂ (auxStep σ (x, col, u)) (auxStep τ (x, col, u))

/-- `HasGoodLine` is symmetric in the two colorings and their lifts. -/
lemma HasGoodLine.swap (hg : HasGoodLine h₁ h₂ σ τ) : HasGoodLine h₂ h₁ τ σ := by
  obtain ⟨x, col, lo, hlo, hu⟩ := hg
  exact ⟨x, col, lo, hlo, fun u h1 h2 ↦ (hu u h1 h2).swap⟩

private lemma HasGoodLine.of_neg
    (hg : HasGoodLine (fun u ↦ -h₂ u) (fun u ↦ -h₁ u) (negColoring τ) (negColoring σ)) :
    HasGoodLine h₁ h₂ σ τ := by
  obtain ⟨x, col, lo, hlo, hu⟩ := hg
  refine ⟨x, -col, lo, hlo, fun u h1 h2 ↦ ?_⟩
  have e : ∀ c : (rectGridGraph m n).Coloring (Fin 3),
      auxStep (negColoring c) (x, col, u) = negColoring (auxStep c (x, -col, u)) := by
    intro c
    rw [← auxStep_neg, neg_neg]
  have := (hu u h1 h2).neg
  rw [e, e] at this
  simpa only [neg_neg, negColoring_negColoring] using this

/-- A good line gives $(m+n-1)!$ seeds that change the distance. -/
theorem HasGoodLine.card_le (hd : 2 * (glauberGraph m n).dist σ τ = heightDist h₁ h₂)
    (hg : HasGoodLine h₁ h₂ σ τ) :
    (m + n - 1).factorial ≤ (univ.filter fun θ : AuxSeed m n ↦
      (glauberGraph m n).dist (auxStep σ θ) (auxStep τ θ) ≠ (glauberGraph m n).dist σ τ).card := by
  obtain ⟨x, col, lo, hlo, hgood⟩ := hg
  set F := (m + n - 1).factorial
  set S : Finset (Fin (auxDen m n)) := univ.filter fun u ↦ lo ≤ (u : ℕ) ∧ (u : ℕ) < lo + F
  have hS : S.card = F := by
    have hmap : S.map Fin.valEmbedding = Finset.Ico lo (lo + F) := by
      ext a
      simp only [S, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · intro ha
        exact ⟨⟨a, by omega⟩, ha, rfl⟩
    rw [← card_map, hmap, Nat.card_Ico]
    omega
  rw [← hS]
  refine card_le_card_of_injOn (fun u ↦ (x, col, u)) (fun u hu ↦ ?_) ?_
  · simp only [S, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ((hgood u hu.left hu.right).dist_lt hd).ne
  · intro a _ b _ hab
    simpa using hab

end Improve

/-! ### The improving moves -/

section Moves

variable {c σ τ σ' τ' : (rectGridGraph m n).Coloring (Fin 3)} {h₁ h₂ : Fin m × Fin n → ℤ}
  {x : Fin m × Fin n} {col : Fin 3}

private lemma auxStep_of_le {u : Fin (auxDen m n)} (hu : auxAccept c x col ≤ (u : ℕ)) :
    auxStep c (x, col, u) = c := by
  rw [auxStep_def]
  exact ite_eq_right (Nat.not_lt.mpr hu)

/-- A tower move is accepted with threshold at most $(m+n)!$. -/
lemma auxAccept_le_of_not_free (hf : ¬ IsFreeColor c x col) :
    auxAccept c x col ≤ (m + n).factorial := by
  by_cases ht : HasTowerAt c x col
  · rw [auxAccept_of_isTowerAt hf ht.spec]
    have hk := ht.spec.left.one_le
    apply Nat.div_le_of_le_mul
    split_ifs <;> nlinarith [Nat.factorial_pos (m + n)]
  · rw [auxAccept_of_not hf ht]
    exact Nat.zero_le _

private lemma color_eq_of_emod {g g' : Fin m × Fin n → ℤ} (hl : IsHeightLift σ g)
    (hl' : IsHeightLift τ g') {u v : Fin m × Fin n} (he : g u % 3 = g' v % 3) : σ u = τ v := by
  have h1 := hl.emod_three u
  have h2 := hl'.emod_three v
  exact Fin.ext (by omega)

/-- Heights rise by at most one per step along a tower. -/
private lemma height_le_of_isTower {p : ℕ → Fin m × Fin n} {k : ℕ} (ht : IsTower c p k)
    {g : Fin m × Fin n → ℤ} (hg : IsHeightFn (rectGridGraph m n) g) :
    ∀ i ≤ k, g (p i) ≤ g (p 0) + i := by
  intro i
  induction i with
  | zero => intro; simp
  | succ i ih =>
    intro hi
    have := ih (by omega)
    rcases hg.sub_eq_one_or (ht.adj i (by omega)) with h | h <;> push_cast <;> omega

private lemma improves_update (hpar : ∀ u, (h₁ u - h₂ u) % 2 = 0) {z : Fin m × Fin n} {a b : ℤ}
    (hg₁ : IsHeightLift σ' (Function.update h₁ z a))
    (hg₂ : IsHeightLift τ' (Function.update h₂ z b)) (hab : (a - b) % 2 = 0)
    (hlt : (a - b).natAbs < (h₁ z - h₂ z).natAbs) : Improves h₁ h₂ σ' τ' := by
  refine improves_of_le hg₁ hg₂ (fun u ↦ ?_) (fun u ↦ ?_) ⟨z, by simpa using hlt⟩
  · rcases eq_or_ne u z with rfl | hu
    · simpa using hab
    · simpa [Function.update_of_ne hu] using hpar u
  · rcases eq_or_ne u z with rfl | hu
    · simpa using hlt.le
    · simp [Function.update_of_ne hu]

variable (hl₁ : IsHeightLift σ h₁) (hl₂ : IsHeightLift τ h₂)
  (hpar : ∀ u, (h₁ u - h₂ u) % 2 = 0) {H : ℤ} (hmax : ∀ u, h₁ u - h₂ u ≤ H)
include hl₁ hl₂ hpar hmax

omit hmax in
/-- **The flip move.** At a cell $z$ of maximal $h_1 - h_2 = H \ge 2$ that is a local maximum of
$h_1$, recoloring $z$ downwards in $h_1$ improves for $2 (m+n)!$ thresholds, unless
$H \equiv 0 \pmod 3$ and $z$ is also a local maximum of $h_2$. -/
theorem hasGoodLine_of_flip (hm : 1 ≤ m) (hn : 1 ≤ n) {z : Fin m × Fin n}
    (hz : h₁ z - h₂ z = H) (hH : 2 ≤ H)
    (hloc : ∀ w, (rectGridGraph m n).Adj z w → h₁ w = h₁ z - 1)
    (hcase : H % 3 ≠ 0 ∨ ∃ o, (rectGridGraph m n).Adj z o ∧ h₂ o = h₂ z + 1) :
    HasGoodLine h₁ h₂ σ τ := by
  obtain ⟨hmv, hflip⟩ := isGlauberMove_of_forall_adj_height_eq hl₁ (s := -1) (Or.inr rfl)
    (fun w hw ↦ by rw [hloc w hw]; ring)
  have hfree := And.left hmv
  set col := residueThree (h₁ z + 2 * -1) with hcol
  have hcolv : ((col : ℕ) : ℤ) = (h₁ z + 2 * -1) % 3 := residueThree_coe _
  clear_value col
  have hF := Nat.factorial_pos (m + n)
  have hF1 : (m + n - 1).factorial ≤ (m + n).factorial := Nat.factorial_le (by omega)
  refine ⟨z, col, (m + n).factorial, ?_, fun u hu1 hu2 ↦ ?_⟩
  · rw [auxDen_def]
    omega
  have hacc : 3 * (m + n).factorial ≤ auxAccept σ z col := by
    rw [auxAccept_of_isFreeColor hfree]
    split_ifs <;> omega
  rw [auxStep_of_lt (by omega), auxResult_of_isFreeColor hfree]
  have hg₁ := hmv.isHeightLift_glauberStep hl₁
  rw [hflip] at hg₁
  have hpz := hpar z
  have hl₂' : IsHeightLift τ (Function.update h₂ z (h₂ z)) := by simpa using hl₂
  by_cases hf : IsFreeColor τ z col
  · have hacc₂ : 3 * (m + n).factorial ≤ auxAccept τ z col := by
      rw [auxAccept_of_isFreeColor hf]
      split_ifs <;> omega
    rw [auxStep_of_lt (by omega), auxResult_of_isFreeColor hf]
    by_cases hc : col = τ z
    · have e : glauberStep τ z col = τ := by
        rw [hc]
        exact glauberStep_self τ z
      rw [e]
      exact improves_update hpar hg₁ hl₂' (by omega) (by omega)
    · have hmv₂ : IsGlauberMove τ z col := ⟨hf, hc⟩
      have hg₂ := hmv₂.isHeightLift_glauberStep hl₂
      have h2z := hl₂.emod_three z
      have hne : ((col : ℕ) : ℤ) ≠ ((τ z : ℕ) : ℤ) := fun h ↦ hc (Fin.ext (by exact_mod_cast h))
      have hcl := col.isLt
      have htl := (τ z).isLt
      have key : (h₂ z + 2) % 3 = ((col : ℕ) : ℤ) := by
        by_contra hk
        have h3 : H % 3 = 0 := by
          rcases (by omega : h₂ z % 3 = 0 ∨ h₂ z % 3 = 1 ∨ h₂ z % 3 = 2) with h | h | h <;> omega
        rcases hcase with h | ⟨o, ho, ho2⟩
        · exact h h3
        · apply hf o ho
          apply Fin.ext
          have := hl₂.emod_three o
          omega
      have hb : flipHeight (h₂ z) col = h₂ z + 2 := by rw [flipHeight_def, ite_eq_left key]
      rw [hb] at hg₂
      exact improves_update hpar hg₁ hg₂ (by omega) (by omega)
  · rw [auxStep_of_le (by have := auxAccept_le_of_not_free hf; omega)]
    exact improves_update hpar hg₁ hl₂' (by omega) (by omega)

/-- **The tower move.** At a cell $z$ of maximal $h_1 - h_2 = H \ge 2$, $H \equiv 0 \pmod 3$,
with exactly one neighbor $r$ above it in $h_1$ and a neighbor $o$ below it in $h_1$ and above it
in $h_2$, the tower move of $h_1$ through $r$ improves, and $h_2$ cannot move. -/
theorem hasGoodLine_of_tower (hm : 1 ≤ m) (hn : 1 ≤ n) {z : Fin m × Fin n}
    (hz : h₁ z - h₂ z = H) (hH : 2 ≤ H) (h3 : H % 3 = 0) {r : Fin m × Fin n}
    (hzr : (rectGridGraph m n).Adj z r) (hr : h₁ r = h₁ z + 1)
    (hlow : ∀ w, (rectGridGraph m n).Adj z w → w ≠ r → h₁ w = h₁ z - 1) {o : Fin m × Fin n}
    (hzo : (rectGridGraph m n).Adj z o) (ho₁ : h₁ o = h₁ z - 1) (ho₂ : h₂ o = h₂ z + 1) :
    HasGoodLine h₁ h₂ σ τ := by
  obtain ⟨p, k, ht, hp0, hp1⟩ := exists_isTower_of_unique_higher hl₁ z r hzr hr hlow
  have hat : IsTowerAt σ z (σ r) p k := ⟨ht, hp0, by rw [hp1]⟩
  have hnf : ¬ IsFreeColor σ z (σ r) := fun h ↦ h r hzr rfl
  have hr₂ : h₂ r = h₂ z + 1 := by
    have := hmax r
    rcases hl₂.isHeightFn.sub_eq_one_or hzr with h | h <;> omega
  have hτr : τ r = σ r := color_eq_of_emod hl₂ hl₁ (by omega)
  have hτo : τ o = σ r := color_eq_of_emod hl₂ hl₁ (by omega)
  have hro : r ≠ o := fun h ↦ by rw [h] at hr; omega
  have hnf₂ : ¬ IsFreeColor τ z (σ r) := fun h ↦ h r hzr hτr.symm
  have hnt₂ : ¬ HasTowerAt τ z (σ r) := by
    rintro ⟨q, k', hq, hq0, hq1⟩
    have e1 := hq.unique 0 hq.one_le r (hq0 ▸ hzr) (by rw [zero_add, hq1, hτr])
    have e2 := hq.unique 0 hq.one_le o (hq0 ▸ hzo) (by rw [zero_add, hq1, hτo])
    exact hro (e1.trans e2.symm)
  have hk1 := ht.add_one_le_max
  have hF := Nat.factorial_pos (m + n - 1)
  have hfac : (m + n).factorial = (m + n) * (m + n - 1).factorial := by
    conv_lhs => rw [show m + n = (m + n - 1) + 1 by omega]
    rw [Nat.factorial_succ]
    congr 1
    omega
  have hacc : (m + n - 1).factorial ≤ auxAccept σ z (σ r) := by
    rw [auxAccept_of_isTowerAt hnf hat, Nat.le_div_iff_mul_le (by omega), hfac]
    have hmax' : k + 1 ≤ m + n := by omega
    split_ifs <;> nlinarith
  refine ⟨z, σ r, 0, ?_, fun u _ hu2 ↦ ?_⟩
  · rw [auxDen_def, hfac]
    nlinarith
  rw [auxStep_of_lt (by omega), auxResult_of_isTowerAt hnf hat,
    auxStep_of_le (by rw [auxAccept_of_not hnf₂ hnt₂]; omega)]
  have hg₁ := ht.isHeightLift_towerShift hl₁ 0
  have hslope : h₁ (p 1) - h₁ (p 0) = 1 := by rw [hp0, hp1, hr]; ring
  have hcell : ∀ v ∈ towerCells p 0 k, 2 ≤ h₁ v - h₂ v := by
    intro v hv
    obtain ⟨i, -, hi, rfl⟩ := mem_towerCells.mp hv
    have e1 := ht.height_eq hl₁ hi
    have e2 := height_le_of_isTower ht hl₂.isHeightFn i hi
    rw [hslope, hp0] at e1
    rw [hp0] at e2
    omega
  have hz0 : z ∈ towerCells p 0 k := mem_towerCells.mpr ⟨0, le_rfl, Nat.zero_le _, hp0⟩
  refine improves_of_le hg₁ hl₂ (fun v ↦ ?_) (fun v ↦ ?_) ⟨z, ?_⟩
  · have := hpar v
    simp only [towerShiftHeight_def, hslope]
    split_ifs <;> omega
  · simp only [towerShiftHeight_def, hslope]
    split_ifs with h
    · have := hcell v h
      omega
    · exact le_rfl
  · rw [towerShiftHeight_def, ite_eq_left hz0, hslope]
    omega

end Moves

/-! ### The variance bound -/

section Variance

variable {σ τ : (rectGridGraph m n).Coloring (Fin 3)} {h₁ h₂ : Fin m × Fin n → ℤ}

/-- The three kinds of neighbor of a cell where $h_1 - h_2$ is maximal. -/
lemma nbr_cases (hl₁ : IsHeightLift σ h₁) (hl₂ : IsHeightLift τ h₂) {H : ℤ}
    (hmax : ∀ u, h₁ u - h₂ u ≤ H) {z w : Fin m × Fin n} (hz : h₁ z - h₂ z = H)
    (hw : (rectGridGraph m n).Adj z w) :
    (h₁ w = h₁ z + 1 ∧ h₂ w = h₂ z + 1) ∨ (h₁ w = h₁ z - 1 ∧ h₂ w = h₂ z - 1) ∨
      (h₁ w = h₁ z - 1 ∧ h₂ w = h₂ z + 1) := by
  have := hmax w
  rcases hl₁.isHeightFn.sub_eq_one_or hw with h | h <;>
    rcases hl₂.isHeightFn.sub_eq_one_or hw with h' | h' <;> omega

private lemma isHeightLift_add_six (hl : IsHeightLift τ h₂) :
    IsHeightLift τ (fun u ↦ h₂ u + 6) := by
  refine ⟨isHeightFn_iff.mpr fun a b hab ↦ ?_, fun u ↦ ?_⟩
  · have := isHeightFn_iff.mp hl.isHeightFn hab
    rwa [show h₂ a + 6 - (h₂ b + 6) = h₂ a - h₂ b by ring]
  · have := hl.emod_three u
    beta_reduce
    omega

private lemma not_five_nbrs (hm : 2 ≤ m) (hn : 2 ≤ n) {z r r' e e' o : Fin m × Fin n}
    (hzr : (rectGridGraph m n).Adj z r) (hzr' : (rectGridGraph m n).Adj z r')
    (hze : (rectGridGraph m n).Adj z e) (hze' : (rectGridGraph m n).Adj z e')
    (hzo : (rectGridGraph m n).Adj z o) (hrr' : r ≠ r') (hee' : e ≠ e')
    (hr : h₁ r = h₁ z + 1) (hr' : h₁ r' = h₁ z + 1) (he : h₁ e = h₁ z - 1 ∧ h₂ e = h₂ z - 1)
    (he' : h₁ e' = h₁ z - 1 ∧ h₂ e' = h₂ z - 1) (ho : h₁ o = h₁ z - 1 ∧ h₂ o = h₂ z + 1) :
    False := by
  have hsub : ({r, r', e, e', o} : Finset (Fin m × Fin n)) ⊆ gridNbrs z := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact mem_gridNbrs.mpr ‹_›
  have hne' : ∀ a b : Fin m × Fin n, h₁ a ≠ h₁ b ∨ h₂ a ≠ h₂ b → a ≠ b := by
    rintro a b h rfl
    simp at h
  have h5 : ({r, r', e, e', o} : Finset (Fin m × Fin n)).card = 5 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton]
      exact hne' _ _ (by omega)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hee', hne' _ _ (by omega)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hne' _ _ (by omega), hne' _ _ (by omega), hne' _ _ (by omega)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hrr', hne' _ _ (by omega), hne' _ _ (by omega), hne' _ _ (by omega)⟩
  have h4 : (gridNbrs z).card ≤ 4 := by
    rw [card_gridNbrs hm hn]
    split_ifs <;> omega
  have := card_le_card hsub
  omega

private lemma neg_pair_facts (hl₁ : IsHeightLift σ h₁) (hl₂ : IsHeightLift τ h₂)
    (hpar : ∀ u, (h₁ u - h₂ u) % 2 = 0) {H : ℤ} (hmax : ∀ u, h₁ u - h₂ u ≤ H) :
    IsHeightLift (negColoring τ) (fun u ↦ -h₂ u) ∧ IsHeightLift (negColoring σ) (fun u ↦ -h₁ u) ∧
      (∀ u, ((fun u ↦ -h₂ u) u - (fun u ↦ -h₁ u) u) % 2 = 0) ∧
      ∀ u, (fun u ↦ -h₂ u) u - (fun u ↦ -h₁ u) u ≤ H :=
  ⟨isHeightLift_neg hl₂, isHeightLift_neg hl₁, fun u ↦ by have := hpar u; beta_reduce; omega,
    fun u ↦ by have := hmax u; beta_reduce; omega⟩

/-- **The boundary case of [GMP2004, Section 6.B]**, $H \equiv 0 \pmod 3$: a cell $z$ of maximal
$h_1 - h_2 = H$ with a neighbor $o$ outside the maximum set. -/
private theorem hasGoodLine_of_boundary (hm : 2 ≤ m) (hn : 2 ≤ n) (hl₁ : IsHeightLift σ h₁)
    (hl₂ : IsHeightLift τ h₂) (hpar : ∀ u, (h₁ u - h₂ u) % 2 = 0) {H : ℤ}
    (hmax : ∀ u, h₁ u - h₂ u ≤ H) (hH : 2 ≤ H) (h3 : H % 3 = 0) {z o : Fin m × Fin n}
    (hz : h₁ z - h₂ z = H) (hzo : (rectGridGraph m n).Adj z o) (ho₁ : h₁ o = h₁ z - 1)
    (ho₂ : h₂ o = h₂ z + 1) : HasGoodLine h₁ h₂ σ τ := by
  obtain ⟨hn₁, hn₂, hpar', hmax'⟩ := neg_pair_facts hl₁ hl₂ hpar hmax
  by_cases hU : ∀ w, (rectGridGraph m n).Adj z w → h₁ w = h₁ z - 1
  · exact hasGoodLine_of_flip hl₁ hl₂ hpar (by omega) (by omega) hz hH hU (Or.inr ⟨o, hzo, ho₂⟩)
  by_cases hD : ∀ w, (rectGridGraph m n).Adj z w → h₂ w = h₂ z + 1
  · apply HasGoodLine.of_neg
    refine hasGoodLine_of_flip hn₁ hn₂ hpar' (by omega) (by omega) (z := z) (by omega)
      hH (fun w hw ↦ ?_) (Or.inr ⟨o, hzo, by omega⟩)
    have := hD w hw
    omega
  obtain ⟨r, hzr, hr⟩ : ∃ r, (rectGridGraph m n).Adj z r ∧ h₁ r ≠ h₁ z - 1 := by
    by_contra hc
    exact hU fun w hw ↦ by_contra fun hw' ↦ hc ⟨w, hw, hw'⟩
  obtain ⟨e, hze, he⟩ : ∃ e, (rectGridGraph m n).Adj z e ∧ h₂ e ≠ h₂ z + 1 := by
    by_contra hc
    exact hD fun w hw ↦ by_contra fun hw' ↦ hc ⟨w, hw, hw'⟩
  have hr₁ : h₁ r = h₁ z + 1 := by
    rcases nbr_cases hl₁ hl₂ hmax hz hzr with h | h | h <;> omega
  have he₁₂ : h₁ e = h₁ z - 1 ∧ h₂ e = h₂ z - 1 := by
    rcases nbr_cases hl₁ hl₂ hmax hz hze with h | h | h
    · omega
    · exact h
    · omega
  by_cases hUr : ∀ w, (rectGridGraph m n).Adj z w → w ≠ r → h₁ w = h₁ z - 1
  · exact hasGoodLine_of_tower hl₁ hl₂ hpar hmax (by omega) (by omega) hz hH h3 hzr hr₁ hUr hzo
      ho₁ ho₂
  by_cases hDe : ∀ w, (rectGridGraph m n).Adj z w → w ≠ e → h₂ w = h₂ z + 1
  · apply HasGoodLine.of_neg
    refine hasGoodLine_of_tower hn₁ hn₂ hpar' hmax' (by omega) (by omega) (z := z)
      (by omega) hH h3 hze (by omega) (fun w hw hwe ↦ ?_) hzo
      (by omega) (by omega)
    have := hDe w hw hwe
    omega
  exfalso
  obtain ⟨r', hzr', hr'r, hr'⟩ : ∃ r', (rectGridGraph m n).Adj z r' ∧ r' ≠ r ∧
      h₁ r' ≠ h₁ z - 1 := by
    by_contra hc
    exact hUr fun w hw hwr ↦ by_contra fun hw' ↦ hc ⟨w, hw, hwr, hw'⟩
  obtain ⟨e', hze', he'e, he'⟩ : ∃ e', (rectGridGraph m n).Adj z e' ∧ e' ≠ e ∧
      h₂ e' ≠ h₂ z + 1 := by
    by_contra hc
    exact hDe fun w hw hwe ↦ by_contra fun hw' ↦ hc ⟨w, hw, hwe, hw'⟩
  have hr'₁ : h₁ r' = h₁ z + 1 := by
    rcases nbr_cases hl₁ hl₂ hmax hz hzr' with h | h | h <;> omega
  have he'₁₂ : h₁ e' = h₁ z - 1 ∧ h₂ e' = h₂ z - 1 := by
    rcases nbr_cases hl₁ hl₂ hmax hz hze' with h | h | h
    · omega
    · exact h
    · omega
  exact not_five_nbrs hm hn hzr hzr' hze hze' hzo hr'r.symm he'e.symm hr₁ hr'₁ he₁₂ he'₁₂ ⟨ho₁, ho₂⟩

/-- **Variance step ([GMP2004, Section 6.B]).** If lifts $h_1, h_2$ of $\sigma, \tau$ realize their
distance and $h_1 > h_2$ somewhere, some window of $(m+n-1)!$ seeds improves. -/
theorem hasGoodLine_of_pos (hm : 2 ≤ m) (hn : 2 ≤ n) (hl₁ : IsHeightLift σ h₁)
    (hl₂ : IsHeightLift τ h₂) (hpar : ∀ u, (h₁ u - h₂ u) % 2 = 0)
    (hd : 2 * (glauberGraph m n).dist σ τ = heightDist h₁ h₂) (hpos : ∃ v, h₂ v < h₁ v) :
    HasGoodLine h₁ h₂ σ τ := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v₀, hv₀⟩ := hpos
  have hne : (univ : Finset (Fin m × Fin n)).Nonempty := ⟨v₀, mem_univ _⟩
  obtain ⟨z₀, -, hz₀⟩ := exists_mem_eq_sup' hne fun u ↦ h₁ u - h₂ u
  set H := univ.sup' hne fun u ↦ h₁ u - h₂ u with hHdef
  have hmax : ∀ u, h₁ u - h₂ u ≤ H := fun u ↦ le_sup' (fun u ↦ h₁ u - h₂ u) (mem_univ u)
  clear_value H
  have hH : 2 ≤ H := by
    have := hmax v₀
    have := hpar z₀
    omega
  by_cases h3 : H % 3 = 0
  · -- `R ≠ univ`: otherwise shifting $h_2$ by $6$ would bring the lifts closer.
    have hout : ∃ w, h₁ w - h₂ w ≠ H := by
      by_contra hall
      have hall' : ∀ u, h₁ u - h₂ u = H := fun u ↦ by
        by_contra h
        exact hall ⟨u, h⟩
      have hH6 : 6 ≤ H := by
        have := hpar z₀
        omega
      have h6 := two_mul_dist_le_heightDist hl₁ (isHeightLift_add_six hl₂)
        (fun u ↦ by have := hpar u; omega)
      have hlt : heightDist h₁ (fun u ↦ h₂ u + 6) < heightDist h₁ h₂ := by
        simp only [heightDist_def]
        exact sum_lt_sum (fun u _ ↦ by have := hall' u; omega)
          ⟨z₀, mem_univ _, by have := hall' z₀; omega⟩
      omega
    obtain ⟨w₀, hw₀⟩ := hout
    obtain ⟨p⟩ := (connected_rectGridGraph (m := m) (n := n)).preconnected z₀ w₀
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {u | h₁ u - h₂ u = H} hz₀.symm hw₀
    have hz : h₁ d.fst - h₂ d.fst = H := hd1
    have ho : h₁ d.snd - h₂ d.snd ≠ H := hd2
    have ho₁₂ : h₁ d.snd = h₁ d.fst - 1 ∧ h₂ d.snd = h₂ d.fst + 1 := by
      rcases nbr_cases hl₁ hl₂ hmax hz d.adj with h | h | h
      · omega
      · omega
      · exact h
    exact hasGoodLine_of_boundary hm hn hl₁ hl₂ hpar hmax hH h3 hz d.adj ho₁₂.left ho₁₂.right
  · obtain ⟨z, hzR, hzmax⟩ := (univ.filter fun u ↦ h₁ u - h₂ u = H).exists_max_image h₁
      ⟨z₀, by simp [hz₀]⟩
    have hz : h₁ z - h₂ z = H := (mem_filter.mp hzR).right
    refine hasGoodLine_of_flip hl₁ hl₂ hpar (by omega) (by omega) hz hH (fun w hw ↦ ?_) (Or.inl h3)
    rcases nbr_cases hl₁ hl₂ hmax hz hw with h | h | h
    · have := hzmax w (by simp only [mem_filter, mem_univ, true_and]; omega)
      omega
    · exact h.left
    · exact h.left

/-- At least $(m+n-1)!$ seeds change the distance of two distinct colorings. -/
private theorem factorial_le_card_dist_auxStep_ne (hm : 2 ≤ m) (hn : 2 ≤ n) (hne : σ ≠ τ) :
    (m + n - 1).factorial ≤ (univ.filter fun θ : AuxSeed m n ↦
      (glauberGraph m n).dist (auxStep σ θ) (auxStep τ θ) ≠ (glauberGraph m n).dist σ τ).card := by
  have hl₁ := isHeightLift_heightLift σ
  obtain ⟨g, hl₂, hpar, hd⟩ := exists_isHeightLift_two_mul_dist_eq hl₁ τ
  by_cases hpos : ∃ v, g v < heightLift σ v
  · exact (hasGoodLine_of_pos hm hn hl₁ hl₂ hpar hd hpos).card_le hd
  have hneg : ∃ v, heightLift σ v < g v := by
    by_contra hc
    apply hne
    ext u
    have h1 : heightLift σ u = g u := by
      rcases lt_trichotomy (heightLift σ u) (g u) with h | h | h
      · exact absurd ⟨u, h⟩ hc
      · exact h
      · exact absurd ⟨u, h⟩ hpos
    exact congrArg Fin.val (color_eq_of_emod hl₁ hl₂ (by rw [h1]))
  have hd' : 2 * (glauberGraph m n).dist τ σ = heightDist g (heightLift σ) := by
    rw [SimpleGraph.dist_comm, heightDist_comm]
    exact hd
  exact ((hasGoodLine_of_pos hm hn hl₂ hl₁ (fun u ↦ by have := hpar u; omega) hd'
    hneg).swap).card_le hd

end Variance

/-! ### Mixing time of the chain with tower moves -/

section AuxMixing

/-- The uniform distribution on proper $3$-colorings satisfies detailed balance for
`ProbabilityTheory.auxMatrix`. -/
theorem isReversibleMeasure_auxMatrix_uniformDist (m n : ℕ) :
    IsReversibleMeasure (auxMatrix m n)
      (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) := by
  intro c c'
  simp only [uniformDist_apply]
  rw [(isSymm_auxMatrix m n).apply c' c]

/-- The variance bound in real form: a $1 / (48 m n (m + n))$ fraction of the seeds changes the
distance of two distinct colorings. -/
theorem card_dist_auxStep_ne_ge (hm : 2 ≤ m) (hn : 2 ≤ n)
    {σ τ : (rectGridGraph m n).Coloring (Fin 3)} (hne : σ ≠ τ) :
    (1 / (48 * m * n * (m + n)) : ℝ) * Fintype.card (AuxSeed m n) ≤
      ((univ.filter fun θ : AuxSeed m n ↦
        (glauberGraph m n).dist (auxStep σ θ) (auxStep τ θ) ≠
          (glauberGraph m n).dist σ τ).card : ℝ) := by
  refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr (factorial_le_card_dist_auxStep_ne hm hn hne))
  have hfac : (m + n).factorial = (m + n) * (m + n - 1).factorial := by
    rw [← Nat.mul_factorial_pred (by omega)]
  simp only [Fintype.card_prod, Fintype.card_fin, auxDen_def, hfac]
  have hmn : ((m + n - 1 : ℕ) : ℝ) = (m : ℝ) + n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hs0 : (m : ℝ) + n ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Mixing time of the chain with tower moves.** For $m, n \ge 2$ the Goldberg–Martin–Paterson
chain with tower moves mixes within $\lceil 4 D^2 \cdot 48 m n (m + n) \rceil + 1$ steps, where
$D = m n (m + n)$ bounds the diameter of the Glauber graph. -/
theorem mixingTime_auxMatrix_le (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (auxMatrix m n).mixingTime (uniformDist ((rectGridGraph m n).Coloring (Fin 3))) (1 / 4) ≤
      ⌈4 * ((m * n * (m + n) : ℕ) : ℝ) ^ 2 / (1 / (48 * m * n * (m + n)))⌉₊ + 1 := by
  have : Nonempty ((rectGridGraph m n).Coloring (Fin 3)) :=
    ⟨heightColoring (RectGridHeightFn.standard m n) (RectGridHeightFn.standard m n).isHeight⟩
  have : Nonempty (Fin (auxDen m n)) := ⟨⟨0, auxDen_pos m n⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [auxMatrix_def]
  refine mixingTime_seedMatrix_le_of_drift (Φ := (glauberGraph m n).dist)
    ((isReversibleMeasure_auxMatrix_uniformDist m n).isStationaryMeasure
      (isStochasticMatrix_auxMatrix (by omega) (by omega)))
    (isProbDist_uniformDist _) (fun _ ↦ SimpleGraph.dist_self) dist_glauberGraph_le
    (sum_dist_auxStep_le_mul hm hn) (fun _ _ h ↦ card_dist_auxStep_ne_ge hm hn h) ?_
  have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  positivity

end AuxMixing

end ProbabilityTheory
