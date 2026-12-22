module

public import PaperLib.Combinatorics.Digraph.BoxProduct
public import PaperLib.Combinatorics.Digraph.PathHomology
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Cartesian Cross Product of Path Complexes and Leibniz Boundary Law

This module develops the shuffle-signed Cartesian cross product on regular GLMY path spaces
under standard Lean axioms:

1. **Step-like paths, shuffles, interleaving, and elevation**: `ElementaryPath.IsStepLike`,
   `projLeft`, `projRight`, `StepShuffle`, `interleave`, `shuffleElevation`, `stepShuffleEquiv`.
2. **Cross product and Leibniz boundary law**: `crossProduct`, `crossProduct_regBasisElem`,
   `crossProduct_apply_interleave`, and the boundary Leibniz formulas
   `regularBoundary_crossProduct_succ_zero`, `regularBoundary_crossProduct_zero_succ`, and
   `regularBoundary_crossProduct_succ_succ`.

## Literature references

- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Homotopy theory for digraphs*, Pure Appl.
  Math. Q. 10 (2014), no. 4, 619–674.
- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*,
  Comm. Anal. Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*,
  J. Math. Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.ElementaryPath.IsStepLike`, `PathHomology.projLeft`, `PathHomology.projRight`,
  `PathHomology.StepShuffle`, `PathHomology.interleave`, `PathHomology.shuffleElevation`,
  `PathHomology.stepShuffleEquiv`
- `PathHomology.crossProduct`, `PathHomology.regularBoundary_crossProduct_succ_zero`,
  `PathHomology.regularBoundary_crossProduct_zero_succ`,
  `PathHomology.regularBoundary_crossProduct_succ_succ`

## References

* Alexander Grigor'yan, Yong Lin, Shing-Tung Yau, *Torsion of digraphs and path complexes*,
  arXiv:2012.07302 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace PathHomology

section CastAndStepLike
variable {V : Type*} {X : Type*} {Y : Type*}

namespace ElementaryPath

/-- Reindex an elementary `p`-path along `h : p = q`. -/
def cast {p q : ℕ} (h : p = q) (γ : ElementaryPath V p) : ElementaryPath V q :=
  γ ∘ Fin.cast (congrArg (· + 1) h.symm)

theorem cast_def {p q : ℕ} (h : p = q) (γ : ElementaryPath V p) :
    γ.cast h = γ ∘ Fin.cast (congrArg (· + 1) h.symm) := by rfl

@[simp, grind =] theorem cast_apply {p q : ℕ} (h : p = q) (γ : ElementaryPath V p)
    (k : Fin (q + 1)) : γ.cast h k = γ (Fin.cast (congrArg (· + 1) h.symm) k) := by rfl

@[simp] theorem cast_rfl {p : ℕ} (γ : ElementaryPath V p) : γ.cast rfl = γ := by rfl

theorem cast_self {p : ℕ} (h : p = p) (γ : ElementaryPath V p) : γ.cast h = γ := by rfl

@[simp] theorem cast_cast {p q r : ℕ} (h₁ : p = q) (h₂ : q = r) (γ : ElementaryPath V p) :
    (γ.cast h₁).cast h₂ = γ.cast (h₁.trans h₂) := by rfl

theorem IsRegular.cast {p q : ℕ} (h : p = q) {γ : ElementaryPath V p} (hγ : γ.IsRegular) :
    (γ.cast h).IsRegular := by subst h; exact hγ

/-- An elementary `r`-path on `X × Y` is step-like if each step fixes one coordinate. -/
def IsStepLike {r : ℕ} (z : ElementaryPath (X × Y) r) : Prop :=
  ∀ k : Fin r, (z k.castSucc).1 = (z k.succ).1 ∨ (z k.castSucc).2 = (z k.succ).2

theorem isStepLike_def {r : ℕ} (z : ElementaryPath (X × Y) r) : z.IsStepLike =
    ∀ k : Fin r, (z k.castSucc).1 = (z k.succ).1 ∨ (z k.castSucc).2 = (z k.succ).2 := by rfl

@[simp, grind =] theorem isStepLike_iff {r : ℕ} {z : ElementaryPath (X × Y) r} : z.IsStepLike ↔
    ∀ k : Fin r, (z k.castSucc).1 = (z k.succ).1 ∨ (z k.castSucc).2 = (z k.succ).2 := by rfl

theorem isStepLike_zero (z : ElementaryPath (X × Y) 0) : z.IsStepLike := fun k ↦ k.elim0

theorem isStepLike_singleton (p : X × Y) : (singleton p).IsStepLike := isStepLike_zero _

theorem isStepLike_pair_iff {p q : X × Y} :
    (pair p q).IsStepLike ↔ p.1 = q.1 ∨ p.2 = q.2 :=
  ⟨fun h ↦ by simpa using h 0, fun h k ↦ by fin_cases k; simpa using h⟩

theorem IsStepLike.cast {p q : ℕ} (h : p = q) {z : ElementaryPath (X × Y) p}
    (hz : z.IsStepLike) : (z.cast h).IsStepLike := by subst h; exact hz

end ElementaryPath

namespace RegularPath

/-- Reindex a regular `p`-path along `h : p = q`. -/
def cast {p q : ℕ} (h : p = q) (γ : RegularPath V p) : RegularPath V q :=
    ⟨γ.val.cast h, γ.property.cast h⟩

theorem cast_def {p q : ℕ} (h : p = q) (γ : RegularPath V p) :
    γ.cast h = ⟨γ.val.cast h, γ.property.cast h⟩ := by rfl

@[simp, grind =] theorem cast_coe {p q : ℕ} (h : p = q) (γ : RegularPath V p) :
    (γ.cast h).val = γ.val.cast h := by rfl

@[simp] theorem cast_rfl {p : ℕ} (γ : RegularPath V p) : γ.cast rfl = γ := by ext; rfl

theorem cast_self {p : ℕ} (h : p = p) (γ : RegularPath V p) : γ.cast h = γ := by ext; rfl

@[simp] theorem cast_cast {p q r : ℕ} (h₁ : p = q) (h₂ : q = r) (γ : RegularPath V p) :
    (γ.cast h₁).cast h₂ = γ.cast (h₁.trans h₂) := by ext; rfl

/-- Equivalence reindexing regular paths along `h : p = q`. -/
def castEquiv {p q : ℕ} (h : p = q) : RegularPath V p ≃ RegularPath V q :=
  ⟨cast h, cast h.symm, fun _ ↦ by simp, fun _ ↦ by simp⟩

@[simp] theorem castEquiv_apply {p q : ℕ} (h : p = q) (γ : RegularPath V p) :
    castEquiv h γ = γ.cast h := by rfl

@[simp] theorem castEquiv_symm {p q : ℕ} (h : p = q) :
    (castEquiv (V := V) h).symm = castEquiv h.symm := by rfl

/-- At each step of a regular step-like path, exclusively either `X` or `Y` moves. -/
theorem step_dichotomy {r : ℕ} {z : RegularPath (X × Y) r} (hz : z.val.IsStepLike) (k : Fin r) :
    ((z.val k.castSucc).1 ≠ (z.val k.succ).1 ∧ (z.val k.castSucc).2 = (z.val k.succ).2) ∨
      ((z.val k.castSucc).1 = (z.val k.succ).1 ∧ (z.val k.castSucc).2 ≠ (z.val k.succ).2) := by
  have hne := ElementaryPath.isRegular_iff.mp z.property k
  rcases ElementaryPath.isStepLike_iff.mp hz k with hx | hy
  exacts [Or.inr ⟨hx, fun hy ↦ hne (Prod.ext hx hy)⟩, Or.inl ⟨fun hx ↦ hne (Prod.ext hx hy), hy⟩]

end RegularPath

namespace RegularPathSpace

/-- Linear isomorphism reindexing `RegularPathSpace R V p` along `h : p = q`. -/
noncomputable def cast (R : Type*) [CommRing R] {V : Type*} {p q : ℕ} (h : p = q) :
    RegularPathSpace R V p ≃ₗ[R] RegularPathSpace R V q :=
  Finsupp.domLCongr (RegularPath.castEquiv h)

theorem cast_def (R : Type*) [CommRing R] {V : Type*} {p q : ℕ} (h : p = q) :
    cast R (V := V) h = Finsupp.domLCongr (RegularPath.castEquiv h) := by rfl

@[simp] theorem cast_regBasisElem (R : Type*) [CommRing R] {p q : ℕ} (h : p = q)
    (γ : RegularPath V p) : cast R h (regBasisElem R γ) = regBasisElem R (γ.cast h) := by
  rw [cast_def, regBasisElem_def, regBasisElem_def]
  exact Finsupp.domLCongr_single (RegularPath.castEquiv h) γ 1

@[simp] theorem cast_apply (R : Type*) [CommRing R] {p q : ℕ} (h : p = q)
    (v : RegularPathSpace R V p) (γ : RegularPath V q) : cast R h v γ = v (γ.cast h.symm) := by
  subst h; induction v using Finsupp.induction_linear with
  | zero => simp | add _ _ ha hb => simp [ha, hb]
  | single δ _ => by_cases hδ : δ = γ <;> simp [cast_def, hδ, Ne.symm]

@[simp] theorem cast_rfl (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    cast R (V := V) (rfl : p = p) = LinearEquiv.refl R (RegularPathSpace R V p) := by ext v γ; simp

theorem cast_self (R : Type*) [CommRing R] {V : Type*} {p : ℕ} (h : p = p)
    (v : RegularPathSpace R V p) : cast R h v = v := by ext γ; simp

@[simp] theorem cast_symm (R : Type*) [CommRing R] {V : Type*} {p q : ℕ} (h : p = q) :
    (cast R (V := V) h).symm = cast R h.symm := by subst h; simp

@[simp] theorem cast_cast (R : Type*) [CommRing R] {V : Type*} {p q r : ℕ}
    (h₁ : p = q) (h₂ : q = r) (v : RegularPathSpace R V p) :
    cast R h₂ (cast R h₁ v) = cast R (h₁.trans h₂) v := by subst h₁ h₂; simp

theorem regularBoundary_cast (R : Type*) [CommRing R] {V : Type*} {p q : ℕ} (h : p = q)
    (v : RegularPathSpace R V (p + 1)) : regularBoundary R V q
      (cast R (congrArg (· + 1) h) v) = cast R h (regularBoundary R V p v) := by subst h; simp

end RegularPathSpace
end CastAndStepLike

section StepShufflesAndProjections
variable {X : Type*} {Y : Type*}

private theorem reg_lin_eq {R V M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {p : ℕ} {f g : RegularPathSpace R V p →ₗ[R] M}
    (h : ∀ x, f (regBasisElem R x) = g (regBasisElem R x)) (u : RegularPathSpace R V p) :
    f u = g u :=
  LinearMap.congr_fun
    (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (by simpa [regBasisElem_def] using h x)) u

private def countBefore {r : ℕ} (s : Finset (Fin r)) (m : Fin (r + 1)) : ℕ :=
  (s.filter fun k : Fin r ↦ (k : ℕ) < (m : ℕ)).card

@[simp] private theorem countBefore_zero {r : ℕ} (s : Finset (Fin r)) : countBefore s 0 = 0 := by
  simp [countBefore]

private theorem countBefore_le_card {r : ℕ} (s : Finset (Fin r)) (m : Fin (r + 1)) :
    countBefore s m ≤ s.card := Finset.card_filter_le _ _

private theorem countBefore_succ {r : ℕ} (s : Finset (Fin r)) (k : Fin r) :
    countBefore s k.succ = countBefore s k.castSucc + if k ∈ s then 1 else 0 := by
  classical
  by_cases hk : k ∈ s
  · have heq : s.filter (fun t : Fin r ↦ (t : ℕ) < k.val + 1) =
        insert k (s.filter fun t : Fin r ↦ (t : ℕ) < k.val) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨ht, h⟩ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim
        (fun hlt ↦ Or.inr ⟨ht, hlt⟩) fun h' ↦ Or.inl (Fin.ext h'),
        by rintro (rfl | ⟨ht, hlt⟩); exacts [⟨hk, Nat.lt_succ_self _⟩, ⟨ht, by omega⟩]⟩
    simp only [countBefore, Fin.val_succ, Fin.val_castSucc, heq, hk, ↓reduceIte]
    exact Finset.card_insert_of_notMem (by simp)
  · have heq : s.filter (fun t : Fin r ↦ (t : ℕ) < k.val + 1) =
        s.filter fun t : Fin r ↦ (t : ℕ) < k.val := by
      ext t; simp only [Finset.mem_filter]
      exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h)).elim id
        fun h' ↦ absurd (Fin.ext h' ▸ ht) hk⟩, fun ⟨ht, h⟩ ↦ ⟨ht, by omega⟩⟩
    simp only [countBefore, Fin.val_succ, Fin.val_castSucc, heq, hk, ↓reduceIte, add_zero]

private theorem countBefore_univ {r : ℕ} (m : Fin (r + 1)) :
    countBefore (Finset.univ : Finset (Fin r)) m = (m : ℕ) := by
  induction m using Fin.induction with | zero => simp | succ _ ih => simp [countBefore_succ, ih]

private theorem countBefore_add_compl {r : ℕ} (s : Finset (Fin r)) (m : Fin (r + 1)) :
    countBefore s m + countBefore sᶜ m = (m : ℕ) := by
  induction m using Fin.induction with | zero => simp | succ k ih =>
    by_cases hk : k ∈ s <;> simp only [countBefore_succ, Finset.mem_compl, hk, ↓reduceIte,
      not_true_eq_false, not_false_eq_true, Fin.val_succ, Fin.val_castSucc] at ih ⊢ <;> omega

private theorem countBefore_le_val {r : ℕ} (s : Finset (Fin r)) (m : Fin (r + 1)) :
    countBefore s m ≤ (m : ℕ) := by have := countBefore_add_compl s m; omega

private theorem countBefore_orderEmbOfFin {r p : ℕ} (s : Finset (Fin r)) (hs : s.card = p)
    (j : Fin p) : countBefore s (s.orderEmbOfFin hs j).castSucc = j.val := by
  let c := s.orderEmbOfFin hs
  have himg : s.filter (fun t : Fin r ↦ (t : ℕ) < ((c j).castSucc : ℕ)) =
      Finset.image c (Finset.univ.filter fun i : Fin p ↦ (i : ℕ) < (j.castSucc : ℕ)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Fin.val_castSucc]
    refine ⟨fun ⟨ht, hlt⟩ ↦ ?_, fun ⟨i, hij, h⟩ ↦ ⟨?_, h ▸ c.lt_iff_lt.mpr hij⟩⟩
    · obtain ⟨i, hi⟩ : t ∈ Set.range c := Finset.range_orderEmbOfFin (s := s) hs ▸ ht
      exact ⟨i, c.lt_iff_lt.mp (hi ▸ hlt), hi⟩
    · exact h ▸ Finset.mem_coe.mp (Finset.range_orderEmbOfFin (s := s) hs ▸ Set.mem_range_self i)
  rw [countBefore, himg, Finset.card_image_of_injective _ c.injective]; exact countBefore_univ _

private theorem countBefore_orderEmbOfFin_succ {r p : ℕ} (s : Finset (Fin r)) (hs : s.card = p)
    (j : Fin p) : countBefore s (s.orderEmbOfFin hs j).succ = j.val + 1 := by
  have hmem : s.orderEmbOfFin hs j ∈ s :=
    Finset.mem_coe.mp (Finset.range_orderEmbOfFin (s := s) hs ▸ Set.mem_range_self j)
  simp [countBefore_succ, hmem, countBefore_orderEmbOfFin]

/-- Step indices in `Fin r` where a regular path `z` on `X × Y` fixes its second coordinate. -/
noncomputable def xStepFinset {r : ℕ} (z : RegularPath (X × Y) r) : Finset (Fin r) :=
  @Finset.filter (Fin r) (fun k ↦ (z.val k.castSucc).2 = (z.val k.succ).2)
    (Classical.decPred _) Finset.univ

theorem xStepFinset_def {r : ℕ} (z : RegularPath (X × Y) r) :
    xStepFinset z = @Finset.filter (Fin r) (fun k ↦ (z.val k.castSucc).2 = (z.val k.succ).2)
      (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_xStepFinset_iff {r : ℕ} {z : RegularPath (X × Y) r} {k : Fin r} :
    k ∈ xStepFinset z ↔ (z.val k.castSucc).2 = (z.val k.succ).2 := by
  simp only [xStepFinset_def, @Finset.mem_filter (Fin r) _ (Classical.decPred _),
    Finset.mem_univ, true_and]

/-- Number of `X`-steps strictly before vertex index `m : Fin (r + 1)`. -/
noncomputable def stepLeftCount {r : ℕ} (z : RegularPath (X × Y) r) (m : Fin (r + 1)) : ℕ :=
  countBefore (xStepFinset z) m

theorem stepLeftCount_def {r : ℕ} (z : RegularPath (X × Y) r) (m : Fin (r + 1)) :
    stepLeftCount z m =
      ((xStepFinset z).filter fun k : Fin r ↦ (k : ℕ) < (m : ℕ)).card := by rfl

/-- Number of `Y`-steps strictly before vertex index `m : Fin (r + 1)`. -/
noncomputable def stepRightCount {r : ℕ} (z : RegularPath (X × Y) r) (m : Fin (r + 1)) : ℕ :=
  (m : ℕ) - stepLeftCount z m

theorem stepRightCount_def {r : ℕ} (z : RegularPath (X × Y) r) (m : Fin (r + 1)) :
    stepRightCount z m = (m : ℕ) - stepLeftCount z m := by rfl

/-- Total number of `X`-steps in `z`. -/
noncomputable def projLeftLen {r : ℕ} (z : RegularPath (X × Y) r) : ℕ := (xStepFinset z).card

theorem projLeftLen_def {r : ℕ} (z : RegularPath (X × Y) r) :
    projLeftLen z = (xStepFinset z).card := by rfl

/-- Total number of `Y`-steps in `z`. -/
noncomputable def projRightLen {r : ℕ} (z : RegularPath (X × Y) r) : ℕ := r - projLeftLen z

theorem projRightLen_def {r : ℕ} (z : RegularPath (X × Y) r) :
    projRightLen z = r - projLeftLen z := by rfl

theorem projLeftLen_le {r : ℕ} (z : RegularPath (X × Y) r) : projLeftLen z ≤ r := by
  simpa [projLeftLen_def] using Finset.card_le_univ (xStepFinset z)

theorem projLeftLen_add_projRightLen {r : ℕ} (z : RegularPath (X × Y) r) :
    projLeftLen z + projRightLen z = r := Nat.add_sub_of_le (projLeftLen_le z)

private theorem card_compl_xStepFinset {r : ℕ} (z : RegularPath (X × Y) r) :
    (xStepFinset z)ᶜ.card = projRightLen z := by
  rw [Finset.card_compl, Fintype.card_fin, projRightLen_def, projLeftLen_def]

theorem stepLeftCount_le {r : ℕ} (z : RegularPath (X × Y) r) (m : Fin (r + 1)) :
    stepLeftCount z m ≤ projLeftLen z := countBefore_le_card _ _

private theorem stepRightCount_eq_countBefore_compl {r : ℕ} (z : RegularPath (X × Y) r)
    (m : Fin (r + 1)) : stepRightCount z m = countBefore (xStepFinset z)ᶜ m := by
  have h := countBefore_add_compl (xStepFinset z) m
  change stepLeftCount z m + countBefore (xStepFinset z)ᶜ m = (m : ℕ) at h
  rw [stepRightCount_def]; omega

theorem stepRightCount_le {r : ℕ} (z : RegularPath (X × Y) r) (m : Fin (r + 1)) :
    stepRightCount z m ≤ projRightLen z := by
  rw [stepRightCount_eq_countBefore_compl, ← card_compl_xStepFinset z]
  exact countBefore_le_card _ _

private def projAlongElem {V : Type*} {r p : ℕ} (z : RegularPath (X × Y) r)
    (coord : X × Y → V) (s : Finset (Fin r)) (hs : s.card = p) : ElementaryPath V p :=
  Fin.cases (coord (z.val 0)) fun j ↦ coord (z.val (s.orderEmbOfFin hs j).succ)

private theorem projAlongElem_eq {V : Type*} {r p : ℕ} (z : RegularPath (X × Y) r)
    (coord : X × Y → V) (s : Finset (Fin r)) (hs : s.card = p)
    (hconst : ∀ k : Fin r, k ∉ s → coord (z.val k.succ) = coord (z.val k.castSucc))
    (m : Fin (r + 1)) : coord (z.val m) = projAlongElem z coord s hs
      ⟨countBefore s m, Nat.lt_succ_of_le (hs ▸ countBefore_le_card s m)⟩ := by
  induction m using Fin.induction with
  | zero => simp [projAlongElem]
  | succ k ih =>
    by_cases hk : k ∈ s
    · obtain ⟨j, hj⟩ : k ∈ Set.range (s.orderEmbOfFin hs) :=
        Finset.range_orderEmbOfFin (s := s) hs ▸ hk
      have hfin : (⟨countBefore s k.succ,
          Nat.lt_succ_of_le (hs ▸ countBefore_le_card s k.succ)⟩ : Fin (p + 1)) = j.succ :=
        Fin.ext (by
          change countBefore s k.succ = j.val + 1; rw [← hj, countBefore_orderEmbOfFin_succ])
      rw [hfin]; simp [projAlongElem, hj]
    · have hfin : (⟨countBefore s k.succ,
          Nat.lt_succ_of_le (hs ▸ countBefore_le_card s k.succ)⟩ : Fin (p + 1)) =
          ⟨countBefore s k.castSucc, Nat.lt_succ_of_le (hs ▸ countBefore_le_card s k.castSucc)⟩ :=
        Fin.ext (by simp [countBefore_succ, hk])
      rw [hconst k hk, hfin, ih]

private theorem projAlongElem_isRegular {V : Type*} {r p : ℕ} (z : RegularPath (X × Y) r)
    (coord : X × Y → V) (s : Finset (Fin r)) (hs : s.card = p)
    (hconst : ∀ k : Fin r, k ∉ s → coord (z.val k.succ) = coord (z.val k.castSucc))
    (hne : ∀ k : Fin r, k ∈ s → coord (z.val k.castSucc) ≠ coord (z.val k.succ)) :
    (projAlongElem z coord s hs).IsRegular := by
  rw [ElementaryPath.isRegular_iff]; intro j; let k := s.orderEmbOfFin hs j
  have h := projAlongElem_eq z coord s hs hconst k.castSucc
  have hfin : (⟨countBefore s k.castSucc,
      Nat.lt_succ_of_le (hs ▸ countBefore_le_card s k.castSucc)⟩ : Fin (p + 1)) = j.castSucc :=
    Fin.ext (countBefore_orderEmbOfFin s hs j)
  rw [hfin] at h; rw [← h]
  exact hne k (Finset.mem_coe.mp (Finset.range_orderEmbOfFin (s := s) hs ▸ Set.mem_range_self j))

/-- First-coordinate regular projection of a step-like regular path `z`. -/
noncomputable def projLeft {r : ℕ} (z : RegularPath (X × Y) r) (hz : z.val.IsStepLike) :
    RegularPath X (projLeftLen z) :=
  ⟨projAlongElem z Prod.fst (xStepFinset z) (projLeftLen_def z).symm,
    projAlongElem_isRegular z Prod.fst (xStepFinset z) (projLeftLen_def z).symm
      (fun k hk ↦ (RegularPath.step_dichotomy hz k).elim
        (fun ⟨_, h⟩ ↦ absurd (mem_xStepFinset_iff.mpr h) hk) (fun ⟨h, _⟩ ↦ h.symm))
      (fun k hk ↦ (RegularPath.step_dichotomy hz k).elim
        (fun ⟨h, _⟩ ↦ h) (fun ⟨_, h⟩ ↦ absurd (mem_xStepFinset_iff.mp hk) h))⟩

/-- Second-coordinate regular projection of a step-like regular path `z`. -/
noncomputable def projRight {r : ℕ} (z : RegularPath (X × Y) r) (_hz : z.val.IsStepLike) :
    RegularPath Y (projRightLen z) :=
  ⟨projAlongElem z Prod.snd (xStepFinset z)ᶜ (card_compl_xStepFinset z),
    projAlongElem_isRegular z Prod.snd (xStepFinset z)ᶜ (card_compl_xStepFinset z)
      (fun k hk ↦ (mem_xStepFinset_iff.mp (by simpa using hk)).symm)
      (fun k hk ↦ mt mem_xStepFinset_iff.mpr (Finset.mem_compl.mp hk))⟩

@[simp] theorem projLeft_apply_zero {r : ℕ} (z : RegularPath (X × Y) r) (_hz : z.val.IsStepLike) :
    (projLeft z _hz).val 0 = (z.val 0).1 := by rfl

@[simp] theorem projRight_apply_zero {r : ℕ} (z : RegularPath (X × Y) r) (_hz : z.val.IsStepLike) :
    (projRight z _hz).val 0 = (z.val 0).2 := by rfl

theorem projLeft_stepLeftCount {r : ℕ} (z : RegularPath (X × Y) r) (hz : z.val.IsStepLike)
    (m : Fin (r + 1)) :
    (projLeft z hz).val ⟨stepLeftCount z m, Nat.lt_succ_of_le (stepLeftCount_le z m)⟩ =
        (z.val m).1 :=
  (projAlongElem_eq z Prod.fst (xStepFinset z) (projLeftLen_def z).symm (fun k hk ↦
    (RegularPath.step_dichotomy hz k).elim (fun ⟨_, h⟩ ↦ absurd (mem_xStepFinset_iff.mpr h) hk)
      (fun ⟨h, _⟩ ↦ h.symm)) m).symm

theorem projRight_stepRightCount {r : ℕ} (z : RegularPath (X × Y) r) (hz : z.val.IsStepLike)
    (m : Fin (r + 1)) :
    (projRight z hz).val ⟨stepRightCount z m, Nat.lt_succ_of_le (stepRightCount_le z m)⟩ =
      (z.val m).2 := by
  have h := (projAlongElem_eq z Prod.snd (xStepFinset z)ᶜ (card_compl_xStepFinset z)
    (fun k hk ↦ (mem_xStepFinset_iff.mp (by simpa using hk)).symm) m).symm
  have hfin : (⟨countBefore (xStepFinset z)ᶜ m, Nat.lt_succ_of_le
      ((card_compl_xStepFinset z) ▸ countBefore_le_card _ m)⟩ : Fin (projRightLen z + 1)) =
      ⟨stepRightCount z m, Nat.lt_succ_of_le (stepRightCount_le z m)⟩ :=
    Fin.ext (stepRightCount_eq_countBefore_compl z m).symm
  rwa [hfin] at h

/-- A `(p, q)`-shuffle is a subset of `p` horizontal (`X`-step) positions in `Fin (p + q)`. -/
abbrev StepShuffle (p q : ℕ) : Type := {s : Finset (Fin (p + q)) // s.card = p}

namespace StepShuffle

/-- Number of horizontal steps of `σ` strictly before vertex index `m : Fin (p + q + 1)`. -/
def leftCount {p q : ℕ} (σ : StepShuffle p q) (m : Fin (p + q + 1)) : ℕ := countBefore σ.val m

theorem leftCount_def {p q : ℕ} (σ : StepShuffle p q) (m : Fin (p + q + 1)) :
    σ.leftCount m = (σ.val.filter fun k : Fin (p + q) ↦ (k : ℕ) < (m : ℕ)).card := by rfl

@[simp] theorem leftCount_zero {p q : ℕ} (σ : StepShuffle p q) : σ.leftCount 0 = 0 :=
  countBefore_zero _

theorem leftCount_le {p q : ℕ} (σ : StepShuffle p q) (m : Fin (p + q + 1)) :
    σ.leftCount m ≤ p := (countBefore_le_card σ.val m).trans_eq σ.property

theorem rightCount_le {p q : ℕ} (σ : StepShuffle p q) (m : Fin (p + q + 1)) :
    (m : ℕ) - σ.leftCount m ≤ q := by
  have hc := countBefore_add_compl σ.val m; have hle := countBefore_le_card σ.valᶜ m
  have hcard : σ.valᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin, σ.property]; omega
  change σ.leftCount m + countBefore σ.valᶜ m = (m : ℕ) at hc; omega

/-- Canonical `0`-elevation `(p, q)`-shuffle taking all `p` `X`-steps before all `q` `Y`-steps. -/
def canonical (p q : ℕ) : StepShuffle p q := ⟨Finset.univ.image (Fin.castAdd q), by
  rw [Finset.card_image_of_injective _ (Fin.castAdd_injective p q), Finset.card_univ,
    Fintype.card_fin]⟩

@[simp] theorem mem_canonical_iff {p q : ℕ} {k : Fin (p + q)} :
    k ∈ (canonical p q).val ↔ (k : ℕ) < p := by
  rw [canonical]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.isLt, fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩⟩

@[simp] theorem leftCount_canonical_zero_right {p : ℕ} (m : Fin (p + 0 + 1)) :
    (canonical p 0).leftCount m = (m : ℕ) := by
  have heq : (canonical p 0).val = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun k ↦ mem_canonical_iff.mpr k.isLt
  rw [leftCount, heq]; exact countBefore_univ m

@[simp] theorem leftCount_canonical_zero_left {q : ℕ} (m : Fin (0 + q + 1)) :
    (canonical 0 q).leftCount m = 0 := by
  have heq : (canonical 0 q).val = ∅ :=
    Finset.eq_empty_of_forall_notMem fun k hk ↦ by have := mem_canonical_iff.mp hk; omega
  rw [leftCount_def, heq]; simp

end StepShuffle

theorem card_stepShuffle (p q : ℕ) : Fintype.card (StepShuffle p q) = Nat.choose (p + q) p := by
  let e : StepShuffle p q ≃ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))) :=
    ⟨fun σ ↦ ⟨σ.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, σ.property⟩⟩,
     fun s ↦ ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- Number of cells below the staircase represented by `σ : StepShuffle p q` (elevation `L`). -/
def shuffleElevation {p q : ℕ} (σ : StepShuffle p q) : ℕ :=
  ∑ k ∈ σ.val, ((k : ℕ) - σ.leftCount k.castSucc)

theorem shuffleElevation_def {p q : ℕ} (σ : StepShuffle p q) :
    shuffleElevation σ = ∑ k ∈ σ.val, ((k : ℕ) - σ.leftCount k.castSucc) := by rfl

@[simp] theorem shuffleElevation_canonical (p q : ℕ) :
    shuffleElevation (StepShuffle.canonical p q) = 0 := by
  rw [shuffleElevation_def]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkp : (k : ℕ) < p := StepShuffle.mem_canonical_iff.mp hk
  have hfilt : (StepShuffle.canonical p q).val.filter (fun t : Fin (p + q) ↦
      (t : ℕ) < (k.castSucc : ℕ)) =
      Finset.univ.filter (fun t : Fin (p + q) ↦ (t : ℕ) < (k.castSucc : ℕ)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, StepShuffle.mem_canonical_iff,
      Fin.val_castSucc]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hkp, h⟩⟩
  have hcb : (StepShuffle.canonical p q).leftCount k.castSucc = (k : ℕ) := by
    rw [StepShuffle.leftCount_def, hfilt]; exact countBefore_univ k.castSucc
  rw [hcb, Nat.sub_self]

/-- Elevation `L(z)` of a regular path `z` on `X × Y`. -/
noncomputable def elevation {r : ℕ} (z : RegularPath (X × Y) r) : ℕ :=
  ∑ k ∈ xStepFinset z, ((k : ℕ) - stepLeftCount z k.castSucc)

theorem elevation_def {r : ℕ} (z : RegularPath (X × Y) r) :
    elevation z = ∑ k ∈ xStepFinset z, ((k : ℕ) - stepLeftCount z k.castSucc) := by rfl

private theorem compl_card_stepShuffle {p q : ℕ} (σ : StepShuffle p q) : σ.valᶜ.card = q := by
  rw [Finset.card_compl, Fintype.card_fin, σ.property]; omega

private def interleaveElem {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) : ElementaryPath (X × Y) (p + q) := fun m ↦
  (x.val ⟨σ.leftCount m, Nat.lt_succ_of_le (σ.leftCount_le m)⟩,
   y.val ⟨(m : ℕ) - σ.leftCount m, Nat.lt_succ_of_le (σ.rightCount_le m)⟩)

private theorem interleaveElem_step {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) (k : Fin (p + q)) :
    (k ∈ σ.val → (interleaveElem x y σ k.castSucc).1 ≠ (interleaveElem x y σ k.succ).1 ∧
      (interleaveElem x y σ k.castSucc).2 = (interleaveElem x y σ k.succ).2) ∧
    (k ∉ σ.val → (interleaveElem x y σ k.castSucc).1 = (interleaveElem x y σ k.succ).1 ∧
      (interleaveElem x y σ k.castSucc).2 ≠ (interleaveElem x y σ k.succ).2) := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hsucc : σ.leftCount k.succ = σ.leftCount k.castSucc + 1 := by
      simp [StepShuffle.leftCount, countBefore_succ, hk]
    have hle := σ.leftCount_le k.succ; let i : Fin p := ⟨σ.leftCount k.castSucc, by omega⟩
    refine ⟨?_, congrArg y.val (Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))⟩
    simpa only [interleaveElem, show (⟨σ.leftCount k.castSucc, Nat.lt_succ_of_le (by omega)⟩ :
      Fin (p + 1)) = i.castSucc from rfl, show (⟨σ.leftCount k.succ, Nat.lt_succ_of_le hle⟩ :
      Fin (p + 1)) = i.succ from Fin.ext hsucc] using ElementaryPath.isRegular_iff.mp x.property i
  · have hsucc : σ.leftCount k.succ = σ.leftCount k.castSucc := by
      simp [StepShuffle.leftCount, countBefore_succ, hk]
    have hc1 := countBefore_add_compl σ.val k.castSucc; have hc2 :=
        countBefore_add_compl σ.val k.succ
    have hcle := countBefore_le_card σ.valᶜ k.succ; have hcard := compl_card_stepShuffle σ
    change σ.leftCount k.castSucc + countBefore σ.valᶜ k.castSucc = k.val at hc1
    change σ.leftCount k.succ + countBefore σ.valᶜ k.succ = k.val + 1 at hc2
    let j : Fin q := ⟨k.val - σ.leftCount k.castSucc, by omega⟩
    refine ⟨congrArg x.val (Fin.ext hsucc.symm), ?_⟩
    simpa only [interleaveElem, Fin.val_castSucc, show (⟨k.val - σ.leftCount k.castSucc,
      Nat.lt_succ_of_le (σ.rightCount_le k.castSucc)⟩ : Fin (q + 1)) = j.castSucc from rfl,
      show (⟨(k.succ : ℕ) - σ.leftCount k.succ, Nat.lt_succ_of_le (σ.rightCount_le k.succ)⟩ :
        Fin (q + 1)) = j.succ from Fin.ext (by dsimp [j]; simp only [hsucc]; omega)]
      using ElementaryPath.isRegular_iff.mp y.property j

private theorem interleaveElem_isRegular {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) : (interleaveElem x y σ).IsRegular := by
  rw [ElementaryPath.isRegular_iff]; intro k; by_cases hk : k ∈ σ.val
  · exact fun heq ↦ ((interleaveElem_step x y σ k).1 hk).1 (congrArg Prod.fst heq)
  · exact fun heq ↦ ((interleaveElem_step x y σ k).2 hk).2 (congrArg Prod.snd heq)

/-- Interleave regular paths `x : RegularPath X p` and `y : RegularPath Y q` along a
`(p, q)`-shuffle `σ` to produce a step-like regular `(p + q)`-path on `X × Y`. -/
def interleave {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q) (σ : StepShuffle p q) :
    RegularPath (X × Y) (p + q) := ⟨interleaveElem x y σ, interleaveElem_isRegular x y σ⟩

@[simp, grind =] theorem interleave_apply {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) (m : Fin (p + q + 1)) : (interleave x y σ).val m =
      (x.val ⟨σ.leftCount m, Nat.lt_succ_of_le (σ.leftCount_le m)⟩,
       y.val ⟨(m : ℕ) - σ.leftCount m, Nat.lt_succ_of_le (σ.rightCount_le m)⟩) := by rfl

theorem interleave_isStepLike {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) : (interleave x y σ).val.IsStepLike := by
  rw [ElementaryPath.isStepLike_iff]; intro k; by_cases hk : k ∈ σ.val
  exacts [Or.inr ((interleaveElem_step x y σ k).1 hk).2,
    Or.inl ((interleaveElem_step x y σ k).2 hk).1]

@[simp] theorem xStepFinset_interleave {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) : xStepFinset (interleave x y σ) = σ.val := by
  ext k; rw [mem_xStepFinset_iff]; by_cases hk : k ∈ σ.val
  exacts [iff_of_true ((interleaveElem_step x y σ k).1 hk).2 hk,
    iff_of_false ((interleaveElem_step x y σ k).2 hk).2 hk]

@[simp] theorem projLeftLen_interleave {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) : projLeftLen (interleave x y σ) = p := by
  rw [projLeftLen_def, xStepFinset_interleave, σ.property]

@[simp] theorem projRightLen_interleave {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) : projRightLen (interleave x y σ) = q := by
  rw [projRightLen_def, projLeftLen_interleave]; omega

@[simp] theorem elevation_interleave {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) : elevation (interleave x y σ) = shuffleElevation σ := by
  simp [elevation_def, shuffleElevation_def, stepLeftCount_def, StepShuffle.leftCount_def]

private theorem projAlong_interleave_cast {V : Type*} {r p q : ℕ} (z : RegularPath (X × Y) r)
    (coord : X × Y → V) (s : Finset (Fin r)) (hs : s.card = p) (hq : s.card = q)
    (u : RegularPath V q) (hcoord : ∀ m : Fin (r + 1), coord (z.val m) = u.val ⟨countBefore s m,
      Nat.lt_succ_of_le (hq ▸ countBefore_le_card s m)⟩) :
    (projAlongElem z coord s hs).cast (hs.symm.trans hq) = u.val := by
  subst hs hq; ext i; rw [ElementaryPath.cast_rfl]; cases i using Fin.cases with
  | zero => simpa [projAlongElem] using hcoord 0
  | succ j =>
    have h1 := hcoord (s.orderEmbOfFin rfl j).succ
    have hfin : (⟨countBefore s (s.orderEmbOfFin rfl j).succ,
        Nat.lt_succ_of_le (countBefore_le_card s (s.orderEmbOfFin rfl j).succ)⟩ :
        Fin (s.card + 1)) = j.succ := Fin.ext (countBefore_orderEmbOfFin_succ s rfl j)
    rw [hfin] at h1; simpa [projAlongElem] using h1

theorem projLeft_interleave {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) :
    (projLeft (interleave x y σ) (interleave_isStepLike x y σ)).cast
      (projLeftLen_interleave x y σ) = x :=
  Subtype.ext (projAlong_interleave_cast _ Prod.fst _ (projLeftLen_def _).symm
    (by rw [xStepFinset_interleave, σ.property]) x fun m ↦ congrArg x.val
      (Fin.ext (by simp [StepShuffle.leftCount, xStepFinset_interleave])))

theorem projRight_interleave {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q)
    (σ : StepShuffle p q) :
    (projRight (interleave x y σ) (interleave_isStepLike x y σ)).cast
      (projRightLen_interleave x y σ) = y :=
  Subtype.ext (projAlong_interleave_cast _ Prod.snd _ (card_compl_xStepFinset _)
    (by rw [xStepFinset_interleave]; exact compl_card_stepShuffle σ) y fun m ↦
      congrArg y.val (Fin.ext (by
        have hc := countBefore_add_compl σ.val m
        change σ.leftCount m + countBefore σ.valᶜ m = m.val at hc
        simp only [xStepFinset_interleave]; omega)))

theorem interleave_eq_cast_iff {p₁ q₁ p₂ q₂ r : ℕ} (h₁ : p₁ + q₁ = r) (h₂ : p₂ + q₂ = r)
    {x₁ : RegularPath X p₁} {y₁ : RegularPath Y q₁} {σ₁ : StepShuffle p₁ q₁}
    {x₂ : RegularPath X p₂} {y₂ : RegularPath Y q₂} {σ₂ : StepShuffle p₂ q₂}
    (heq : (interleave x₁ y₁ σ₁).cast h₁ = (interleave x₂ y₂ σ₂).cast h₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hs : ∀ {a b : ℕ} (hab : a = b) (z : RegularPath (X × Y) a),
      projLeftLen (z.cast hab) = projLeftLen z := by rintro _ _ rfl _; rfl
  have hp : p₁ = p₂ := by
    rw [← projLeftLen_interleave x₁ y₁ σ₁, ← hs h₁ _, heq, hs h₂ _, projLeftLen_interleave]
  exact ⟨hp, by omega⟩

theorem interleave_injective_triple {p q : ℕ} {x₁ x₂ : RegularPath X p}
    {y₁ y₂ : RegularPath Y q} {σ₁ σ₂ : StepShuffle p q}
    (h : interleave x₁ y₁ σ₁ = interleave x₂ y₂ σ₂) : x₁ = x₂ ∧ y₁ = y₂ ∧ σ₁ = σ₂ := by
  have hL : ∀ {a b : RegularPath (X × Y) (p + q)} (_ : a = b) (ha : a.val.IsStepLike)
      (hb : b.val.IsStepLike) (hla : projLeftLen a = p) (hlb : projLeftLen b = p),
      (projLeft a ha).cast hla = (projLeft b hb).cast hlb := by rintro _ _ rfl _ _ _ _; rfl
  have hR : ∀ {a b : RegularPath (X × Y) (p + q)} (_ : a = b) (ha : a.val.IsStepLike)
      (hb : b.val.IsStepLike) (hra : projRightLen a = q) (hrb : projRightLen b = q),
      (projRight a ha).cast hra = (projRight b hb).cast hrb := by rintro _ _ rfl _ _ _ _; rfl
  refine ⟨?_, ?_, Subtype.ext (by rw [← xStepFinset_interleave x₁ y₁ σ₁,
      ← xStepFinset_interleave x₂ y₂ σ₂, h])⟩
  · rw [← projLeft_interleave x₁ y₁ σ₁, ← projLeft_interleave x₂ y₂ σ₂]; exact hL h _ _ _ _
  · rw [← projRight_interleave x₁ y₁ σ₁, ← projRight_interleave x₂ y₂ σ₂]; exact hR h _ _ _ _

private def castFinEmb {a b : ℕ} (h : a = b) : Fin a ↪ Fin b := ⟨Fin.cast h, Fin.cast_injective h⟩

/-- Shuffle associated to a regular path `z` on `X × Y`. -/
noncomputable def StepShuffle.ofPath {r : ℕ} (z : RegularPath (X × Y) r) :
    StepShuffle (projLeftLen z) (projRightLen z) :=
  ⟨(xStepFinset z).map (castFinEmb (projLeftLen_add_projRightLen z).symm), by
    rw [Finset.card_map, projLeftLen_def]⟩

theorem eq_interleave_proj {r : ℕ} (z : RegularPath (X × Y) r) (hz : z.val.IsStepLike) :
    z = (interleave (projLeft z hz) (projRight z hz) (StepShuffle.ofPath z)).cast
      (projLeftLen_add_projRightLen z) := by
  apply RegularPath.ext; intro m
  rw [RegularPath.cast_coe, ElementaryPath.cast_apply, interleave_apply]
  have hcnt : (StepShuffle.ofPath z).leftCount
      (Fin.cast (congrArg (· + 1) (projLeftLen_add_projRightLen z).symm) m) =
      stepLeftCount z m := by
    rw [StepShuffle.leftCount_def, stepLeftCount_def, StepShuffle.ofPath, Finset.filter_map,
      Finset.card_map]; congr 1
  ext
  · dsimp; rw [← projLeft_stepLeftCount z hz m]
    exact congrArg (projLeft z hz).val (Fin.ext hcnt.symm)
  · dsimp; rw [← projRight_stepRightCount z hz m]
    exact congrArg (projRight z hz).val (Fin.ext (by simp [stepRightCount_def, hcnt]))

/-- Explicit bijection between `StepShuffle p q` and step-like regular `(p + q)`-paths on
`X × Y` with given regular projections `x : RegularPath X p` and `y : RegularPath Y q`. -/
noncomputable def stepShuffleEquiv {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q) :
    StepShuffle p q ≃
      {z : RegularPath (X × Y) (p + q) // ∃ (hz : z.val.IsStepLike)
        (hl : projLeftLen z = p) (hr : projRightLen z = q),
        (projLeft z hz).cast hl = x ∧ (projRight z hz).cast hr = y} where
  toFun σ := ⟨interleave x y σ, interleave_isStepLike x y σ, projLeftLen_interleave x y σ,
    projRightLen_interleave x y σ, projLeft_interleave x y σ, projRight_interleave x y σ⟩
  invFun z := ⟨xStepFinset z.val, projLeftLen_def z.val ▸ z.property.choose_spec.choose⟩
  left_inv σ := Subtype.ext (xStepFinset_interleave x y σ)
  right_inv := by
    rintro ⟨z, hz, hl, hr, hx, hy⟩; apply Subtype.ext
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (u : RegularPath X a₁)
        (v : RegularPath Y b₁) (σ : StepShuffle a₁ b₁) (σ' : StepShuffle a₂ b₂),
        σ.val.map (castFinEmb (by omega)) = σ'.val →
        (interleave u v σ).cast (by omega) = interleave (u.cast ha) (v.cast hb) σ' := by
      rintro _ _ _ _ rfl rfl u v σ σ' hσ
      have : σ = σ' := Subtype.ext (by simpa [castFinEmb] using hσ); subst this; simp
    have hmap : ((StepShuffle.ofPath z).val.map (castFinEmb (projLeftLen_add_projRightLen z))) =
        (⟨xStepFinset z, projLeftLen_def z ▸ hl⟩ : StepShuffle p q).val := by
      ext k; simp [StepShuffle.ofPath, castFinEmb]
    have hid := hcast hl hr (projLeft z hz) (projRight z hz) (StepShuffle.ofPath z) _ hmap
    rw [hx, hy] at hid; exact hid.symm.trans (eq_interleave_proj z hz).symm

end StepShufflesAndProjections

section CrossProductAndLeibniz
variable {X : Type*} {Y : Type*}

namespace StepShuffle

/-- Swap two step positions `a` and `b` in a `(p, q)`-shuffle. -/
def swap {p q : ℕ} (σ : StepShuffle p q) (a b : Fin (p + q)) : StepShuffle p q :=
  ⟨σ.val.map (Equiv.swap a b).toEmbedding, by rw [Finset.card_map, σ.property]⟩

@[simp] theorem mem_swap_iff {p q : ℕ} (σ : StepShuffle p q) (a b k : Fin (p + q)) :
    k ∈ (σ.swap a b).val ↔ Equiv.swap a b k ∈ σ.val := by
  simp only [swap, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨by rintro ⟨c, hc, rfl⟩; simpa using hc,
    fun h ↦ ⟨Equiv.swap a b k, h, Equiv.swap_apply_self a b k⟩⟩

@[simp] theorem swap_swap {p q : ℕ} (σ : StepShuffle p q) (a b : Fin (p + q)) :
    (σ.swap a b).swap a b = σ := by ext k; simp

end StepShuffle

private theorem leftCount_swap_succ {p q : ℕ} (σ : StepShuffle p q) {a b k : Fin (p + q)}
    (hab : (a : ℕ) + 1 = (b : ℕ)) (hka : k ≠ a) (hkb : k ≠ b) :
    (σ.swap a b).leftCount k.castSucc = σ.leftCount k.castSucc := by
  rw [StepShuffle.leftCount_def, StepShuffle.leftCount_def, StepShuffle.swap, Finset.filter_map,
    Finset.card_map]; congr 1; ext t
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply, Fin.val_castSucc]
  have := Fin.val_ne_of_ne hka; have := Fin.val_ne_of_ne hkb; refine and_congr_right fun _ ↦ ?_
  by_cases hta : t = a; · rw [hta, Equiv.swap_apply_left]; omega
  · by_cases htb : t = b; · rw [htb, Equiv.swap_apply_right]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hta htb]

private theorem shuffleElevation_swap_succ {p q : ℕ} (σ : StepShuffle p q)
    {a b : Fin (p + q)} (hab : (a : ℕ) + 1 = (b : ℕ)) (ha : a ∈ σ.val) (hb : b ∉ σ.val) :
    shuffleElevation (σ.swap a b) = shuffleElevation σ + 1 := by
  rw [shuffleElevation_def, shuffleElevation_def, StepShuffle.swap, Finset.sum_map]
  simp only [Equiv.toEmbedding_apply]
  have hterm : ∀ k ∈ σ.val, ((Equiv.swap a b k : Fin (p + q)) : ℕ) -
      (σ.swap a b).leftCount (Equiv.swap a b k).castSucc =
      ((k : ℕ) - σ.leftCount k.castSucc) + (if k = a then 1 else 0) := by
    intro k hk; have hkb : k ≠ b := fun h ↦ hb (h ▸ hk)
    by_cases hka : k = a
    · simp only [hka, Equiv.swap_apply_left, ↓reduceIte]
      have hcnt : (σ.swap a b).leftCount b.castSucc = σ.leftCount a.castSucc := by
        rw [StepShuffle.leftCount_def, StepShuffle.leftCount_def, StepShuffle.swap,
          Finset.filter_map, Finset.card_map]; congr 1; ext t
        simp only [Finset.mem_filter, Function.comp_apply, Equiv.toEmbedding_apply,
          Fin.val_castSucc]
        refine and_congr_right fun ht ↦ ?_; have htb : t ≠ b := fun h ↦ hb (h ▸ ht)
        by_cases hta : t = a; · rw [hta, Equiv.swap_apply_left]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hta htb]
          have := Fin.val_ne_of_ne hta; have := Fin.val_ne_of_ne htb; omega
      have hle := countBefore_le_val σ.val a.castSucc
      change σ.leftCount a.castSucc ≤ a.val at hle; rw [hcnt]; omega
    · simp only [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, ↓reduceIte, add_zero,
        leftCount_swap_succ σ hab hka hkb]
  change (∑ x ∈ σ.val, (((Equiv.swap a b x : Fin (p + q)) : ℕ) -
      (σ.swap a b).leftCount (Equiv.swap a b x).castSucc)) = _
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun hna ↦ absurd ha hna]

private theorem exists_lt_notMem_of_mem_ge {p q : ℕ} {σ : StepShuffle p q} {a : Fin (p + q)}
    (ha : a ∈ σ.val) (hge : p ≤ (a : ℕ)) :
    ∃ b : Fin (p + q), (b : ℕ) < (a : ℕ) ∧ b ∉ σ.val := by
  have hnot : ¬ ((StepShuffle.canonical p q).val ⊆ σ.val) := fun hsub ↦ by
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [σ.property,
        (StepShuffle.canonical p q).property])
    have := heq ▸ ha; rw [StepShuffle.mem_canonical_iff] at this; omega
  obtain ⟨b, hbcan, hbnot⟩ := Finset.not_subset.mp hnot
  rw [StepShuffle.mem_canonical_iff] at hbcan; exact ⟨b, by omega, hbnot⟩

theorem shuffleElevation_eq_zero_iff {p q : ℕ} (σ : StepShuffle p q) :
    shuffleElevation σ = 0 ↔ σ = StepShuffle.canonical p q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ shuffleElevation_canonical p q⟩
  rw [shuffleElevation_def, Finset.sum_eq_zero_iff] at h; apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le _ (by rw [σ.property, (StepShuffle.canonical p q).property])
  intro a ha; rw [StepShuffle.mem_canonical_iff]; by_contra hge; push Not at hge
  obtain ⟨b, hba, hbnot⟩ := exists_lt_notMem_of_mem_ge ha hge
  let S₁ := σ.val.filter fun t : Fin (p + q) ↦ (t : ℕ) < a.val
  let S₂ := Finset.univ.filter fun t : Fin (p + q) ↦ (t : ℕ) < a.val
  have hss : S₁ ⊂ S₂ := Finset.ssubset_iff_of_subset (fun t ht ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2) |>.mpr
    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, fun hb ↦ hbnot (Finset.mem_filter.mp hb).1⟩
  have hlt := Finset.card_lt_card hss; have hcard2 : S₂.card = a.val := countBefore_univ a.castSucc
  have ha0 := h a ha; have hle := countBefore_le_val σ.val a.castSucc
  change a.val - S₁.card = 0 at ha0; omega

theorem exists_corner_of_ne_canonical {p q : ℕ} {σ : StepShuffle p q}
    (hσ : σ ≠ StepShuffle.canonical p q) :
    ∃ (a b : Fin (p + q)), (a : ℕ) + 1 = (b : ℕ) ∧ a ∉ σ.val ∧ b ∈ σ.val := by
  by_contra hnone; push Not at hnone
  have hdown : ∀ (n m : ℕ) (hn : n < p + q) (hm : m < p + q),
      n ≤ m → ⟨m, hm⟩ ∈ σ.val → ⟨n, hn⟩ ∈ σ.val := by
    intro n m hn hm hle hmem; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with | zero => simpa using hmem | succ d ih =>
      exact ih (by omega) (Nat.le_add_right n d) (by
        by_contra hnot; exact hnone ⟨n + d, by omega⟩ ⟨n + d + 1, hm⟩ rfl hnot hmem)
  apply hσ; apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le _ (by rw [σ.property, (StepShuffle.canonical p q).property])
  intro a ha; rw [StepShuffle.mem_canonical_iff]; by_contra hge; push Not at hge
  obtain ⟨b, hba, hbnot⟩ := exists_lt_notMem_of_mem_ge ha hge
  exact hbnot (hdown b.val a.val b.isLt a.isLt (by omega) ha)

/-- Bilinear cross product `× : RegularPathSpace R X p →ₗ[R] RegularPathSpace R Y q →ₗ[R]
RegularPathSpace R (X × Y) (p + q)` weighted by `(-1) ^ shuffleElevation σ`. -/
noncomputable def crossProduct (R : Type*) [CommRing R] (p q : ℕ) :
    RegularPathSpace R X p →ₗ[R] RegularPathSpace R Y q →ₗ[R]
      RegularPathSpace R (X × Y) (p + q) :=
  Finsupp.linearCombination R fun x : RegularPath X p ↦
    Finsupp.linearCombination R fun y : RegularPath Y q ↦
      ∑ σ : StepShuffle p q, (-1 : R) ^ shuffleElevation σ • regBasisElem R (interleave x y σ)

theorem crossProduct_def (R : Type*) [CommRing R] (p q : ℕ) :
    crossProduct (X := X) (Y := Y) R p q = Finsupp.linearCombination R fun x : RegularPath X p ↦
      Finsupp.linearCombination R fun y : RegularPath Y q ↦
        ∑ σ : StepShuffle p q, (-1 : R) ^ shuffleElevation σ • regBasisElem R (interleave x y σ) :=
  by rfl

@[simp, grind =] theorem crossProduct_regBasisElem (R : Type*) [CommRing R] {p q : ℕ}
    (x : RegularPath X p) (y : RegularPath Y q) :
    crossProduct R p q (regBasisElem R x) (regBasisElem R y) =
      ∑ σ : StepShuffle p q, (-1 : R) ^ shuffleElevation σ • regBasisElem R (interleave x y σ) :=
  by rw [crossProduct_def, regBasisElem_def, regBasisElem_def, Finsupp.linearCombination_single,
    one_smul, Finsupp.linearCombination_single, one_smul]

theorem crossProduct_apply_interleave (R : Type*) [CommRing R] {p q : ℕ}
    (u : RegularPathSpace R X p) (v : RegularPathSpace R Y q)
    (x : RegularPath X p) (y : RegularPath Y q) (σ : StepShuffle p q) :
    crossProduct R p q u v (interleave x y σ) = (-1 : R) ^ shuffleElevation σ * u x * v y := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, add_apply, ha, hb]; ring
  | single x' c =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, add_apply, ha, hb]; ring
    | single y' d =>
      have hx : Finsupp.single x' c = c • regBasisElem R x' := by simp [regBasisElem_def]
      have hy : Finsupp.single y' d = d • regBasisElem R y' := by simp [regBasisElem_def]
      simp only [hx, hy, map_smul, LinearMap.smul_apply, crossProduct_regBasisElem,
        smul_apply, smul_eq_mul]
      rw [← FunLike.evalAddMonoidHom_apply _ (interleave x y σ), map_sum, Finset.sum_eq_single σ]
      · simp only [FunLike.evalAddMonoidHom_apply, smul_apply, smul_eq_mul, regBasisElem_def]
        by_cases hxy : x' = x ∧ y' = y
        · rcases hxy with ⟨rfl, rfl⟩; simp; ring
        · have hne : interleave x' y' σ ≠ interleave x y σ := fun he ↦
            hxy ⟨(interleave_injective_triple he).1, (interleave_injective_triple he).2.1⟩
          simp only [Finsupp.single_eq_of_ne hne.symm, mul_zero]
          rcases not_and_or.mp hxy with h | h <;> simp [Finsupp.single_eq_of_ne (Ne.symm h)]
      · intro τ _ hne
        simp [regBasisElem_def, Finsupp.single_eq_of_ne
          (fun he ↦ hne (interleave_injective_triple he.symm).2.2)]
      · simp

private theorem dropFirst_apply {V : Type*} {r : ℕ} (γ : RegularPath V (r + 1))
    (k : Fin (r + 1)) : γ.dropFirst.val k = γ.val k.succ := by
  rw [RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply]

private theorem dropLast_singleton {V : Type*} (γ : RegularPath V 1) :
    γ.dropLast = RegularPath.singleton (γ.val 0) :=
  RegularPath.ext fun k ↦ by fin_cases k; simp [RegularPath.dropLast_coe]

private def regCons {V : Type*} {r : ℕ} (v : V) (γ : RegularPath V r) (hv : v ≠ γ.val 0) :
    RegularPath V (r + 1) :=
  ⟨Fin.cons v γ.val, by rw [ElementaryPath.isRegular_iff]; intro k; cases k using Fin.cases with
    | zero => simpa using hv | succ j => simpa using ElementaryPath.isRegular_iff.mp γ.property j⟩

@[simp] private theorem regCons_zero {V : Type*} {r : ℕ} (v : V) (γ : RegularPath V r)
    (hv : v ≠ γ.val 0) : (regCons v γ hv).val 0 = v := rfl

@[simp] private theorem regCons_succ {V : Type*} {r : ℕ} (v : V) (γ : RegularPath V r)
    (hv : v ≠ γ.val 0) (k : Fin r.succ) : (regCons v γ hv).val k.succ = γ.val k := rfl

@[simp] private theorem regCons_dropFirst {V : Type*} {r : ℕ} (v : V) (γ : RegularPath V r)
    (hv : v ≠ γ.val 0) : (regCons v γ hv).dropFirst = γ :=
  RegularPath.ext fun k ↦ by simp [dropFirst_apply]

private theorem regCons_self_dropFirst {V : Type*} {r : ℕ} (γ : RegularPath V (r + 1))
    (hv : γ.val 0 ≠ γ.dropFirst.val 0) : regCons (γ.val 0) γ.dropFirst hv = γ :=
  RegularPath.ext fun k ↦ by cases k using Fin.cases <;> simp [dropFirst_apply]

private noncomputable def consMap (R : Type*) [CommRing R] {V : Type*} (r : ℕ) (v : V) :
    RegularPathSpace R V r →ₗ[R] RegularPathSpace R V (r + 1) :=
  let := Classical.decEq V
  Finsupp.linearCombination R fun γ : RegularPath V r ↦
    if h : v ≠ γ.val 0 then regBasisElem R (regCons v γ h) else 0

@[simp] private theorem consMap_regBasisElem (R : Type*) [CommRing R] {V : Type*} {r : ℕ}
    (v : V) (γ : RegularPath V r) (h : v ≠ γ.val 0) :
    consMap R r v (regBasisElem R γ) = regBasisElem R (regCons v γ h) := by
  rw [consMap, regBasisElem_def, Finsupp.linearCombination_single, one_smul]
  split_ifs with h' <;> [rfl; exact absurd h h']

private theorem consMap_regBasisElem_of_eq (R : Type*) [CommRing R] {V : Type*} {r : ℕ}
    (v : V) (γ : RegularPath V r) (h : v = γ.val 0) :
    consMap R r v (regBasisElem R γ) = 0 := by
  rw [consMap, regBasisElem_def, Finsupp.linearCombination_single, one_smul]
  split_ifs with h' <;> [exact absurd h h'; rfl]

private theorem consMap_dropFirst (R : Type*) [CommRing R] {V : Type*} {r : ℕ}
    (γ : RegularPath V (r + 1)) :
    consMap R r (γ.val 0) (regBasisElem R γ.dropFirst) = regBasisElem R γ := by
  have hv : γ.val 0 ≠ γ.dropFirst.val 0 :=
      dropFirst_apply γ 0 ▸ ElementaryPath.isRegular_iff.mp γ.property 0
  rw [consMap_regBasisElem R (γ.val 0) γ.dropFirst hv, regCons_self_dropFirst]

@[simp] private theorem consMap_cast (R : Type*) [CommRing R] {V : Type*} {a b : ℕ} (h : a = b)
    (v : V) (w : RegularPathSpace R V a) :
    RegularPathSpace.cast R (congrArg (· + 1) h) (consMap R a v w) =
      consMap R b v (RegularPathSpace.cast R h w) := by subst h; simp

private theorem cast_consMap_succ_add (R : Type*) [CommRing R] {V : Type*} (a b : ℕ) (v : V)
    (w : RegularPathSpace R V (a + (b + 1))) :
    RegularPathSpace.cast R (Nat.succ_add a (b + 1)).symm (consMap R (a + (b + 1)) v w) =
      consMap R (a + 1 + b) v (RegularPathSpace.cast R (Nat.succ_add a b).symm w) := by
  rw [← consMap_cast R (Nat.succ_add a b).symm]; rfl

private theorem regularBoundary_consMap_regBasisElem (R : Type*) [CommRing R] {V : Type*}
    {r : ℕ} (v : V) (γ : RegularPath V (r + 1)) (hv : v ≠ γ.val 0) :
    regularBoundary R V (r + 1) (consMap R (r + 1) v (regBasisElem R γ)) =
      regBasisElem R γ - consMap R r v (regularBoundary R V r (regBasisElem R γ)) := by
  classical
  rw [consMap_regBasisElem R v γ hv, regularBoundary_regBasisElem, regularBoundary_regBasisElem,
    Fin.sum_univ_succ, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
  · have hd0 : (regCons v γ hv).val.deleteAt 0 = γ.val := by ext k; simp [regCons]
    simp only [hd0 ▸ γ.property, ↓reduceDIte, Fin.val_zero, pow_zero, one_smul]
    exact congrArg (regBasisElem R) (RegularPath.ext (congrFun hd0))
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdj : (regCons v γ hv).val.deleteAt j.succ = Fin.cons v (γ.val.deleteAt j) := by
      ext k; cases k using Fin.cases <;> simp [regCons, ElementaryPath.deleteAt_apply]
    have hreg_iff : ((regCons v γ hv).val.deleteAt j.succ).IsRegular ↔
        ∃ h : (γ.val.deleteAt j).IsRegular, v ≠ (γ.val.deleteAt j) 0 := by
      rw [hdj, ElementaryPath.isRegular_iff]
      exact ⟨fun h ↦ ⟨ElementaryPath.isRegular_iff.mpr fun k ↦ by simpa using h k.succ,
        by simpa using h 0⟩, fun ⟨hr, hv'⟩ k ↦ Fin.cases (by simpa using hv')
        (fun k ↦ by simpa using ElementaryPath.isRegular_iff.mp hr k) k⟩
    by_cases h2 : (γ.val.deleteAt j).IsRegular
    · by_cases hv' : v = (γ.val.deleteAt j) 0
      · have h1 : ¬ ((regCons v γ hv).val.deleteAt j.succ).IsRegular :=
          fun h ↦ (hreg_iff.mp h).2 hv'
        simp only [h1, h2, ↓reduceDIte, map_smul,
          consMap_regBasisElem_of_eq R v ⟨γ.val.deleteAt j, h2⟩ hv', smul_zero, neg_zero]
      · have h1 : ((regCons v γ hv).val.deleteAt j.succ).IsRegular := hreg_iff.mpr ⟨h2, hv'⟩
        simp only [h1, h2, ↓reduceDIte, map_smul, consMap_regBasisElem R v ⟨γ.val.deleteAt j, h2⟩
            hv',
          Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
        exact congrArg (fun p ↦ -((-1 : R) ^ j.val • regBasisElem R p)) (RegularPath.ext fun k ↦ by
          change ((regCons v γ hv).val.deleteAt j.succ) k = _; rw [hdj]; rfl)
    · have h1 : ¬ ((regCons v γ hv).val.deleteAt j.succ).IsRegular := fun h ↦ h2 (hreg_iff.mp h).1
      simp only [h1, h2, ↓reduceDIte, map_zero, neg_zero]

private theorem regularBoundary_regBasisElem_succ (R : Type*) [CommRing R] {V : Type*} {r : ℕ}
    (γ : RegularPath V (r + 2)) :
    regularBoundary R V (r + 1) (regBasisElem R γ) = regBasisElem R γ.dropFirst -
        consMap R r (γ.val 0) (regularBoundary R V r (regBasisElem R γ.dropFirst)) := by
  have hv : γ.val 0 ≠ γ.dropFirst.val 0 :=
      dropFirst_apply γ 0 ▸ ElementaryPath.isRegular_iff.mp γ.property 0
  rw [← consMap_dropFirst R γ]; exact regularBoundary_consMap_regBasisElem R
      (γ.val 0) γ.dropFirst hv

private theorem regularBoundary_consMap_sum {R : Type*} [CommRing R] {V : Type*} {r : ℕ}
    (v : V) {ι : Type*} (s : Finset ι) (c : ι → R) (γ : ι → RegularPath V (r + 1))
    (h : ∀ i ∈ s, v ≠ (γ i).val 0) :
    regularBoundary R V (r + 1) (consMap R (r + 1) v (∑ i ∈ s, c i • regBasisElem R (γ i))) =
      (∑ i ∈ s, c i • regBasisElem R (γ i)) -
        consMap R r v (regularBoundary R V r (∑ i ∈ s, c i • regBasisElem R (γ i))) := by
  simp only [map_sum, map_smul]
  rw [Finset.sum_congr rfl fun i hi ↦ by
    rw [regularBoundary_consMap_regBasisElem R v (γ i) (h i hi), smul_sub], Finset.sum_sub_distrib]

private def consZeroEmb (p q : ℕ) : Fin (p + (q + 1)) ↪ Fin ((p + 1) + (q + 1)) :=
  ⟨fun b ↦ Fin.cast (Nat.succ_add p (q + 1)).symm b.succ,
   fun _ _ h ↦ Fin.succ_injective _ (Fin.cast_injective _ h)⟩

private theorem consZeroEmb_val {p q : ℕ} (b : Fin (p + (q + 1))) :
    (consZeroEmb p q b : ℕ) = b.val + 1 := by simp [consZeroEmb]

private theorem consZeroEmb_ne_zero {p q : ℕ} (b : Fin (p + (q + 1))) :
    consZeroEmb p q b ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [consZeroEmb] at this

private def StepShuffle.consZero {p q : ℕ} (τ : StepShuffle p (q + 1)) :
    StepShuffle (p + 1) (q + 1) :=
  ⟨insert 0 (τ.val.map (consZeroEmb p q)), by
    rw [Finset.card_insert_of_notMem, Finset.card_map, τ.property]
    simp [Finset.mem_map, consZeroEmb_ne_zero]⟩

private def StepShuffle.consSucc {p q : ℕ} (τ : StepShuffle (p + 1) q) :
    StepShuffle (p + 1) (q + 1) := ⟨τ.val.map (Fin.succEmb _), by rw [Finset.card_map, τ.property]⟩

private theorem leftCount_consZero {p q : ℕ} (τ : StepShuffle p (q + 1))
    (m : Fin (p + (q + 1) + 1)) : (StepShuffle.consZero τ).leftCount
      (Fin.cast (congrArg (· + 1) (Nat.succ_add p (q + 1)).symm) m.succ) = τ.leftCount m + 1 := by
  induction m using Fin.induction with
  | zero =>
    have hm : Fin.cast (congrArg (· + 1) (Nat.succ_add p (q + 1)).symm) (0 : Fin _).succ =
        (0 : Fin ((p + 1) + (q + 1))).succ := Fin.ext rfl
    rw [hm, StepShuffle.leftCount, countBefore_succ]; simp [StepShuffle.consZero]
  | succ k ih =>
    have hm : Fin.cast (congrArg (· + 1) (Nat.succ_add p (q + 1)).symm) k.succ.succ =
        (consZeroEmb p q k).succ := Fin.ext (by simp [consZeroEmb_val])
    have hm0 : Fin.cast (congrArg (· + 1) (Nat.succ_add p (q + 1)).symm) k.castSucc.succ =
        (consZeroEmb p q k).castSucc := Fin.ext (by simp [consZeroEmb_val])
    have hmem : consZeroEmb p q k ∈ (StepShuffle.consZero τ).val ↔ k ∈ τ.val := by
      simp [StepShuffle.consZero, consZeroEmb_ne_zero]
    rw [hm, StepShuffle.leftCount, countBefore_succ, ← hm0]
    change (StepShuffle.consZero τ).leftCount _ + _ = _; rw [ih]
    by_cases hk : k ∈ τ.val <;> simp only [hmem, hk, ↓reduceIte, StepShuffle.leftCount,
      countBefore_succ]

private theorem leftCount_consSucc {p q : ℕ} (τ : StepShuffle (p + 1) q)
    (m : Fin ((p + 1) + q + 1)) : (StepShuffle.consSucc τ).leftCount m.succ = τ.leftCount m := by
  rw [StepShuffle.leftCount_def, StepShuffle.leftCount_def, StepShuffle.consSucc, Finset.filter_map,
    Finset.card_map]; congr 1

private theorem shuffleElevation_consZero {p q : ℕ} (τ : StepShuffle p (q + 1)) :
    shuffleElevation (StepShuffle.consZero τ) = shuffleElevation τ := by
  rw [shuffleElevation_def, shuffleElevation_def, StepShuffle.consZero, Finset.sum_insert
    (by simp [Finset.mem_map, consZeroEmb_ne_zero]), Finset.sum_map]
  simp only [Fin.val_zero, Fin.castSucc_zero, StepShuffle.leftCount_zero, Nat.sub_self, zero_add]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hm : Fin.cast (congrArg (· + 1) (Nat.succ_add p (q + 1)).symm) b.castSucc.succ =
      (consZeroEmb p q b).castSucc := Fin.ext (by simp [consZeroEmb_val])
  have hcm := leftCount_consZero τ b.castSucc; rw [hm] at hcm
  have hle := countBefore_le_val τ.val b.castSucc
  change (consZeroEmb p q b : ℕ) -
      (StepShuffle.consZero τ).leftCount (consZeroEmb p q b).castSucc =
          b.val - τ.leftCount b.castSucc
  rw [hcm, consZeroEmb_val]; omega

private theorem shuffleElevation_consSucc {p q : ℕ} (τ : StepShuffle (p + 1) q) :
    shuffleElevation (StepShuffle.consSucc τ) = shuffleElevation τ + (p + 1) := by
  rw [shuffleElevation_def, shuffleElevation_def, StepShuffle.consSucc, Finset.sum_map]
  simp only [Fin.coe_succEmb]
  have hterm : ∀ b ∈ τ.val, ((b.succ : Fin ((p + 1) + (q + 1))) : ℕ) -
      (StepShuffle.consSucc τ).leftCount b.succ.castSucc =
      ((b : ℕ) - τ.leftCount b.castSucc) + 1 := fun b _ ↦ by
    have hm : b.succ.castSucc = (b.castSucc : Fin ((p + 1) + q + 1)).succ := rfl
    rw [hm, leftCount_consSucc]
    have hle := countBefore_le_val τ.val b.castSucc; change τ.leftCount b.castSucc ≤ b.val at hle
    simp only [Fin.val_succ]; omega
  rw [Finset.sum_congr rfl fun b hb ↦ by simpa [StepShuffle.consSucc] using hterm b hb,
    Finset.sum_add_distrib, Finset.sum_const, τ.property, smul_eq_mul, mul_one]; rfl

private theorem crossProduct_regBasisElem_succ_succ (R : Type*) [CommRing R] {p q : ℕ}
    (x : RegularPath X (p + 1)) (y : RegularPath Y (q + 1)) :
    crossProduct R (p + 1) (q + 1) (regBasisElem R x) (regBasisElem R y) =
      consMap R (p + 1 + q) (x.val 0, y.val 0)
        (RegularPathSpace.cast R (Nat.succ_add p q).symm
          (crossProduct R p (q + 1) (regBasisElem R x.dropFirst) (regBasisElem R y))) +
      (-1 : R) ^ (p + 1) • consMap R (p + 1 + q) (x.val 0, y.val 0)
        (crossProduct R (p + 1) q (regBasisElem R x) (regBasisElem R y.dropFirst)) := by
  classical
  rw [crossProduct_regBasisElem, crossProduct_regBasisElem, crossProduct_regBasisElem,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (StepShuffle (p + 1) (q + 1)))
      (fun σ ↦ (0 : Fin ((p + 1) + (q + 1))) ∈ σ.val)]
  simp only [map_sum, map_smul, RegularPathSpace.cast_regBasisElem, Finset.smul_sum]; congr 1
  · symm; refine Finset.sum_bij (fun τ _ ↦ StepShuffle.consZero τ) ?_ ?_ ?_ ?_
    · exact fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
    · intro τ₁ _ τ₂ _ h; apply Subtype.ext; ext k
      simpa [StepShuffle.consZero, (consZeroEmb p q).injective.eq_iff, consZeroEmb_ne_zero k] using
        congrArg (fun σ : StepShuffle (p + 1) (q + 1) ↦ consZeroEmb p q k ∈ σ.val) h
    · intro σ hσ; rw [Finset.mem_filter] at hσ
      let τs := (σ.val.erase 0).preimage (consZeroEmb p q) (consZeroEmb p q).injective.injOn
      have himg : σ.val.erase 0 = τs.map (consZeroEmb p q) := by
        ext t; simp only [τs, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase, ne_eq]
        refine ⟨fun ⟨ht0, ht⟩ ↦ ?_, fun ⟨k, hk, he⟩ ↦ he ▸ hk⟩
        have : 0 < t.val := Fin.pos_of_ne_zero ht0
        have hteq : consZeroEmb p q ⟨t.val - 1, by omega⟩ = t :=
          Fin.ext (by simp [consZeroEmb_val]; omega)
        exact ⟨⟨t.val - 1, by omega⟩, ⟨hteq.symm ▸ ht0, hteq.symm ▸ ht⟩, hteq⟩
      have hcard : τs.card = p := by
        have hc := congrArg Finset.card himg
        rw [Finset.card_erase_of_mem hσ.2, Finset.card_map, σ.property] at hc; omega
      refine ⟨⟨τs, hcard⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      change insert 0 (τs.map (consZeroEmb p q)) = σ.val; rw [← himg, Finset.insert_erase hσ.2]
    · intro τ _
      have hne : (x.val 0, y.val 0) ≠
          ((interleave x.dropFirst y τ).cast (Nat.succ_add p q).symm).val 0 := fun h ↦ by
        have hz : (Fin.cast (congrArg (· + 1) (Nat.succ_add p q)) 0 : Fin (p + (q + 1) + 1)) = 0 :=
          Fin.ext rfl
        have h0 := congrArg Prod.fst h
        simp only [RegularPath.cast_coe, ElementaryPath.cast_apply, hz, interleave_apply,
          StepShuffle.leftCount_zero] at h0
        exact ElementaryPath.isRegular_iff.mp x.property 0 (dropFirst_apply x 0 ▸ h0)
      rw [consMap_regBasisElem _ _ _ hne, shuffleElevation_consZero]
      refine congrArg (_ • regBasisElem R ·) (RegularPath.ext fun m ↦ ?_)
      cases m using Fin.cases with | zero => simp [interleave_apply] | succ k =>
        set k' : Fin (p + (q + 1) + 1) := Fin.cast (congrArg (· + 1) (Nat.succ_add p q)) k
        have h1 : Fin.cast (congrArg (· + 1) (Nat.succ_add p (q + 1)).symm) k'.succ = k.succ :=
          Fin.ext (by simp [k'])
        have hcm : (StepShuffle.consZero τ).leftCount k.succ = τ.leftCount k' + 1 := by
          simpa [h1] using leftCount_consZero τ k'
        rw [regCons_succ, interleave_apply, RegularPath.cast_coe, ElementaryPath.cast_apply,
          interleave_apply]; ext
        · rw [dropFirst_apply]; exact congrArg x.val (Fin.ext hcm.symm)
        · exact (congrArg y.val (Fin.ext (by simp [hcm, k']))).symm
  · symm; refine Finset.sum_bij (fun τ _ ↦ StepShuffle.consSucc τ) ?_ ?_ ?_ ?_
    · exact fun τ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [StepShuffle.consSucc, Finset.mem_map]⟩
    · intro τ₁ _ τ₂ _ h; apply Subtype.ext; ext k
      simpa [StepShuffle.consSucc] using
        congrArg (fun σ : StepShuffle (p + 1) (q + 1) ↦ k.succ ∈ σ.val) h
    · intro σ hσ; rw [Finset.mem_filter] at hσ
      let τs := σ.val.preimage Fin.succ (Fin.succ_injective _).injOn
      have himg : σ.val = τs.map (Fin.succEmb _) := by
        ext t; simp only [τs, Finset.mem_map, Fin.coe_succEmb, Finset.mem_preimage]
        exact ⟨Fin.cases (fun h ↦ absurd h hσ.2) (fun k hk ↦ ⟨k, hk, rfl⟩) t,
          fun ⟨k, hk, he⟩ ↦ he ▸ hk⟩
      have hcard : τs.card = p + 1 := by
        have := congrArg Finset.card himg
        rw [Finset.card_map, σ.property] at this
        omega
      exact ⟨⟨τs, hcard⟩, Finset.mem_univ _, Subtype.ext himg.symm⟩
    · intro τ _
      have hne : (x.val 0, y.val 0) ≠ (interleave x y.dropFirst τ).val 0 := fun h ↦ by
        have h0 := congrArg Prod.snd h
        simp only [interleave_apply, StepShuffle.leftCount_zero] at h0
        exact ElementaryPath.isRegular_iff.mp y.property 0 (dropFirst_apply y 0 ▸ h0)
      rw [consMap_regBasisElem _ _ _ hne, shuffleElevation_consSucc,
        pow_add (-1 : R) (shuffleElevation τ) (p + 1), mul_comm _ ((-1 : R) ^ (p + 1)), mul_smul]
      refine congrArg ((-1 : R) ^ (p + 1) • (-1 : R) ^ shuffleElevation τ • regBasisElem R ·)
        (RegularPath.ext fun m ↦ ?_)
      cases m using Fin.cases with | zero => simp [interleave_apply] | succ k =>
        have hcm := leftCount_consSucc τ k
        have hle := countBefore_le_val τ.val k; change τ.leftCount k ≤ k.val at hle
        simp only [regCons_succ, interleave_apply]; ext
        · exact congrArg x.val (Fin.ext hcm.symm)
        · rw [dropFirst_apply]; exact congrArg y.val (Fin.ext (by simp [hcm]; omega))

private theorem canonical_eq_of_zero_right {m : ℕ} (σ : StepShuffle m 0) :
    σ = StepShuffle.canonical m 0 := Subtype.ext (Finset.eq_of_subset_of_card_le
  (fun k _ ↦ StepShuffle.mem_canonical_iff.mpr k.isLt) (by rw [σ.property,
      (StepShuffle.canonical m 0).property]))

private theorem canonical_eq_of_zero_left {m : ℕ} (σ : StepShuffle 0 m) :
    σ = StepShuffle.canonical 0 m :=
        Subtype.ext (by ext k; simp [Finset.card_eq_zero.mp σ.property])

private theorem consMap_crossProduct_left (R : Type*) [CommRing R] {a : ℕ} (v₀ : X)
    (u : RegularPathSpace R X a) :
    (∀ y : RegularPath Y 0,
      crossProduct R (a + 1) 0 (consMap R a v₀ u) (regBasisElem R y) =
        consMap R (a + 0) (v₀, y.val 0) (crossProduct R a 0 u (regBasisElem R y))) ∧
    (∀ (b : ℕ) (y : RegularPath Y (b + 1)),
      crossProduct R (a + 1) (b + 1) (consMap R a v₀ u) (regBasisElem R y) =
        consMap R (a + 1 + b) (v₀, y.val 0) (RegularPathSpace.cast R (Nat.succ_add a b).symm
          (crossProduct R a (b + 1) u (regBasisElem R y))) + (-1 : R) ^ (a + 1) •
          consMap R (a + 1 + b) (v₀, y.val 0)
            (crossProduct R (a + 1) b (consMap R a v₀ u) (regBasisElem R y.dropFirst))) := by
  classical
  refine ⟨fun y ↦ reg_lin_eq (f := (crossProduct R (a + 1) 0).flip (regBasisElem R y) ∘ₗ
      consMap R a v₀) (g := consMap R (a + 0) (v₀, y.val 0) ∘ₗ
      (crossProduct R a 0).flip (regBasisElem R y)) (fun x ↦ ?_) u,
    fun b y ↦ reg_lin_eq (f := (crossProduct R (a + 1) (b + 1)).flip (regBasisElem R y) ∘ₗ
      consMap R a v₀) (g := (consMap R (a + 1 + b) (v₀, y.val 0) ∘ₗ
      (RegularPathSpace.cast R (Nat.succ_add a b).symm).toLinearMap ∘ₗ
      (crossProduct R a (b + 1)).flip (regBasisElem R y)) + (-1 : R) ^ (a + 1) •
      (consMap R (a + 1 + b) (v₀, y.val 0) ∘ₗ
      (crossProduct R (a + 1) b).flip (regBasisElem R y.dropFirst) ∘ₗ consMap R a v₀))
      (fun x ↦ ?_) u⟩
  · dsimp only [LinearMap.comp_apply, LinearMap.flip_apply]
    by_cases hvx : v₀ = x.val 0
    · rw [consMap_regBasisElem_of_eq R v₀ x hvx, map_zero, LinearMap.zero_apply,
        crossProduct_regBasisElem, Finset.sum_eq_single (StepShuffle.canonical a 0)
          (fun σ _ h ↦ absurd (canonical_eq_of_zero_right σ) h) (by simp),
        shuffleElevation_canonical, pow_zero, one_smul]
      exact (consMap_regBasisElem_of_eq R (v₀, y.val 0) _ (by simp [hvx])).symm
    · rw [consMap_regBasisElem R v₀ x hvx, crossProduct_regBasisElem, crossProduct_regBasisElem,
        Finset.sum_eq_single (StepShuffle.canonical (a + 1) 0)
          (fun σ _ h ↦ absurd (canonical_eq_of_zero_right σ) h) (by simp),
        Finset.sum_eq_single (StepShuffle.canonical a 0)
          (fun σ _ h ↦ absurd (canonical_eq_of_zero_right σ) h) (by simp),
        shuffleElevation_canonical, shuffleElevation_canonical, pow_zero, one_smul, one_smul,
        consMap_regBasisElem R (v₀, y.val 0) _ (by simp [hvx])]
      congr 1; refine RegularPath.ext fun m ↦ ?_
      cases m using Fin.cases with | zero => simp | succ i =>
        have hi : (⟨i.val + 1, by omega⟩ : Fin (a + 1 + 1)) = i.succ := rfl
        simp [interleave_apply, hi, StepShuffle.leftCount_canonical_zero_right]
  · dsimp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearEquiv.coe_toLinearMap]
    by_cases hvx : v₀ = x.val 0
    · rw [consMap_regBasisElem_of_eq R v₀ x hvx]
      simp only [map_zero, LinearMap.zero_apply, smul_zero, add_zero, crossProduct_regBasisElem,
        map_sum]
      exact (Finset.sum_eq_zero fun σ _ ↦ by
        rw [map_smul, map_smul, RegularPathSpace.cast_regBasisElem,
          consMap_regBasisElem_of_eq _ _ _ (by simp [hvx]), smul_zero]).symm
    · rw [consMap_regBasisElem R v₀ x hvx, crossProduct_regBasisElem_succ_succ, regCons_dropFirst,
        regCons_zero]

private theorem consMap_crossProduct_right (R : Type*) [CommRing R] {b : ℕ} (w₀ : Y)
    (v : RegularPathSpace R Y b) :
    (∀ x : RegularPath X 0,
      crossProduct R 0 (b + 1) (regBasisElem R x) (consMap R b w₀ v) =
        RegularPathSpace.cast R (Nat.zero_add (b + 1)).symm (consMap R b (x.val 0, w₀)
          (RegularPathSpace.cast R (Nat.zero_add b) (crossProduct R 0 b (regBasisElem R x) v)))) ∧
    (∀ (a : ℕ) (x : RegularPath X (a + 1)),
      crossProduct R (a + 1) (b + 1) (regBasisElem R x) (consMap R b w₀ v) =
        consMap R (a + 1 + b) (x.val 0, w₀) (RegularPathSpace.cast R (Nat.succ_add a b).symm
          (crossProduct R a (b + 1) (regBasisElem R x.dropFirst) (consMap R b w₀ v))) +
        (-1 : R) ^ (a + 1) • consMap R (a + 1 + b) (x.val 0, w₀)
          (crossProduct R (a + 1) b (regBasisElem R x) v)) := by
  classical
  refine ⟨fun x ↦ reg_lin_eq (f := crossProduct R 0 (b + 1) (regBasisElem R x) ∘ₗ consMap R b w₀)
      (g := (RegularPathSpace.cast R (Nat.zero_add (b + 1)).symm).toLinearMap ∘ₗ
        consMap R b (x.val 0, w₀) ∘ₗ (RegularPathSpace.cast R (Nat.zero_add b)).toLinearMap ∘ₗ
        crossProduct R 0 b (regBasisElem R x)) (fun y ↦ ?_) v,
    fun a x ↦ reg_lin_eq (f := crossProduct R (a + 1) (b + 1) (regBasisElem R x) ∘ₗ consMap R b w₀)
      (g := (consMap R (a + 1 + b) (x.val 0, w₀) ∘ₗ
        (RegularPathSpace.cast R (Nat.succ_add a b).symm).toLinearMap ∘ₗ
        crossProduct R a (b + 1) (regBasisElem R x.dropFirst) ∘ₗ consMap R b w₀) +
        (-1 : R) ^ (a + 1) • (consMap R (a + 1 + b) (x.val 0, w₀) ∘ₗ
        crossProduct R (a + 1) b (regBasisElem R x))) (fun y ↦ ?_) v⟩
  · dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    by_cases hwy : w₀ = y.val 0
    · rw [consMap_regBasisElem_of_eq R w₀ y hwy, map_zero, crossProduct_regBasisElem,
        Finset.sum_eq_single (StepShuffle.canonical 0 b)
          (fun σ _ h ↦ absurd (canonical_eq_of_zero_left σ) h) (by simp),
        shuffleElevation_canonical, pow_zero, one_smul, RegularPathSpace.cast_regBasisElem,
        consMap_regBasisElem_of_eq _ _ _ (by simp [hwy]), map_zero]
    · rw [consMap_regBasisElem R w₀ y hwy, crossProduct_regBasisElem, crossProduct_regBasisElem,
        Finset.sum_eq_single (StepShuffle.canonical 0 (b + 1))
          (fun σ _ h ↦ absurd (canonical_eq_of_zero_left σ) h) (by simp),
        Finset.sum_eq_single (StepShuffle.canonical 0 b)
          (fun σ _ h ↦ absurd (canonical_eq_of_zero_left σ) h) (by simp),
        shuffleElevation_canonical, shuffleElevation_canonical, pow_zero, one_smul, one_smul,
        RegularPathSpace.cast_regBasisElem, consMap_regBasisElem R (x.val 0, w₀) _ (by simp [hwy]),
        RegularPathSpace.cast_regBasisElem]
      congr 1; refine RegularPath.ext fun m ↦ ?_
      rw [RegularPath.cast_coe, ElementaryPath.cast_apply, interleave_apply]
      cases m using Fin.cases with | zero => simp | succ i =>
        let j : Fin (b + 1) := Fin.cast (Nat.zero_add (b + 1)) i
        have hfi : Fin.cast (congrArg (· + 1) (Nat.zero_add (b + 1))) i.succ = j.succ := rfl
        rw [hfi, regCons_succ, RegularPath.cast_coe, ElementaryPath.cast_apply, interleave_apply]
        simp only [StepShuffle.leftCount_canonical_zero_left, Nat.sub_zero]; rfl
  · dsimp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    by_cases hwy : w₀ = y.val 0
    · rw [consMap_regBasisElem_of_eq R w₀ y hwy]
      simp only [map_zero, zero_add, crossProduct_regBasisElem, map_sum, map_smul]
      rw [Finset.sum_eq_zero fun σ _ ↦ by
        rw [consMap_regBasisElem_of_eq _ _ _ (by simp [hwy]), smul_zero], smul_zero]
    · rw [consMap_regBasisElem R w₀ y hwy, crossProduct_regBasisElem_succ_succ, regCons_dropFirst,
        regCons_zero]

theorem regularBoundary_crossProduct_succ_zero (R : Type*) [CommRing R] {p : ℕ}
    (u : RegularPathSpace R X (p + 1)) (v : RegularPathSpace R Y 0) :
    regularBoundary R (X × Y) p (crossProduct R (p + 1) 0 u v) =
      crossProduct R p 0 (regularBoundary R X p u) v := by
  classical
  refine reg_lin_eq (f := regularBoundary R (X × Y) p ∘ₗ (crossProduct R (p + 1) 0).flip v)
    (g := (crossProduct R p 0).flip v ∘ₗ regularBoundary R X p) (fun x ↦
      reg_lin_eq (f := regularBoundary R (X × Y) p ∘ₗ crossProduct R (p + 1) 0 (regBasisElem R x))
        (g := crossProduct R p 0 (regularBoundary R X p (regBasisElem R x))) (fun y ↦ ?_) v) u
  dsimp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [crossProduct_regBasisElem, Finset.sum_eq_single (StepShuffle.canonical (p + 1) 0)
    (fun σ _ h ↦ absurd (canonical_eq_of_zero_right σ) h) (by simp), shuffleElevation_canonical,
    pow_zero, one_smul, regularBoundary_regBasisElem, regularBoundary_regBasisElem, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdel : (interleave x y (StepShuffle.canonical (p + 1) 0)).val.deleteAt k =
      fun m ↦ (x.val.deleteAt k m, y.val 0) := by ext m <;> simp
  have hreg : ((interleave x y (StepShuffle.canonical (p + 1) 0)).val.deleteAt k).IsRegular ↔
      (x.val.deleteAt k).IsRegular := by
    rw [hdel, ElementaryPath.isRegular_iff, ElementaryPath.isRegular_iff]
    exact forall_congr' fun m ↦ by simp [Prod.ext_iff]
  by_cases h2 : (x.val.deleteAt k).IsRegular
  · simp only [hreg.mpr h2, h2, ↓reduceDIte, map_smul, LinearMap.smul_apply]
    rw [crossProduct_regBasisElem, Finset.sum_eq_single (StepShuffle.canonical p 0)
      (fun σ _ h ↦ absurd (canonical_eq_of_zero_right σ) h) (by simp),
      shuffleElevation_canonical, pow_zero, one_smul]
    exact congrArg (fun z ↦ (-1 : R) ^ k.val • regBasisElem R z) (RegularPath.ext fun m ↦ by simp)
  · simp only [mt hreg.mp h2, h2, ↓reduceDIte, map_zero, LinearMap.zero_apply]

theorem regularBoundary_crossProduct_zero_succ (R : Type*) [CommRing R] {q : ℕ}
    (u : RegularPathSpace R X 0) (v : RegularPathSpace R Y (q + 1)) :
    regularBoundary R (X × Y) q
        (RegularPathSpace.cast R (Nat.zero_add (q + 1)) (crossProduct R 0 (q + 1) u v)) =
      RegularPathSpace.cast R (Nat.zero_add q)
        (crossProduct R 0 q u (regularBoundary R Y q v)) := by
  classical
  refine reg_lin_eq (f := regularBoundary R (X × Y) q ∘ₗ
      (RegularPathSpace.cast R (Nat.zero_add (q + 1))).toLinearMap ∘ₗ
      (crossProduct R 0 (q + 1)).flip v) (g := (RegularPathSpace.cast R
      (Nat.zero_add q)).toLinearMap ∘ₗ (crossProduct R 0 q).flip (regularBoundary R Y q v))
    (fun x ↦ reg_lin_eq (f := regularBoundary R (X × Y) q ∘ₗ
      (RegularPathSpace.cast R (Nat.zero_add (q + 1))).toLinearMap ∘ₗ
      crossProduct R 0 (q + 1) (regBasisElem R x)) (g := (RegularPathSpace.cast R
      (Nat.zero_add q)).toLinearMap ∘ₗ crossProduct R 0 q (regBasisElem R x) ∘ₗ
      regularBoundary R Y q) (fun y ↦ ?_) v) u
  dsimp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearEquiv.coe_toLinearMap]
  rw [crossProduct_regBasisElem, Finset.sum_eq_single (StepShuffle.canonical 0 (q + 1))
    (fun σ _ h ↦ absurd (canonical_eq_of_zero_left σ) h) (by simp), shuffleElevation_canonical,
    pow_zero, one_smul, RegularPathSpace.cast_regBasisElem, regularBoundary_regBasisElem,
    regularBoundary_regBasisElem, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdel : ((interleave x y (StepShuffle.canonical 0 (q + 1))).cast
      (Nat.zero_add (q + 1))).val.deleteAt k = fun m ↦ (x.val 0, y.val.deleteAt k m) := by
    ext m <;> simp
  have hreg : (((interleave x y (StepShuffle.canonical 0 (q + 1))).cast
      (Nat.zero_add (q + 1))).val.deleteAt k).IsRegular ↔ (y.val.deleteAt k).IsRegular := by
    rw [hdel, ElementaryPath.isRegular_iff, ElementaryPath.isRegular_iff]
    exact forall_congr' fun m ↦ by simp [Prod.ext_iff]
  by_cases h2 : (y.val.deleteAt k).IsRegular
  · simp only [hreg.mpr h2, h2, ↓reduceDIte, map_smul]
    rw [crossProduct_regBasisElem, Finset.sum_eq_single (StepShuffle.canonical 0 q)
      (fun σ _ h ↦ absurd (canonical_eq_of_zero_left σ) h) (by simp),
      shuffleElevation_canonical, pow_zero, one_smul, RegularPathSpace.cast_regBasisElem]
    exact congrArg (fun z ↦ (-1 : R) ^ k.val • regBasisElem R z) (RegularPath.ext fun m ↦ by simp)
  · simp only [mt hreg.mp h2, h2, ↓reduceDIte, map_zero]

private theorem consMap_crossProduct_left_singleton (R : Type*) [CommRing R] {a : ℕ}
    (x : RegularPath X (a + 1)) (w₀ : Y) :
    consMap R a (x.val 0, w₀) (crossProduct R a 0 (regBasisElem R x.dropFirst)
        (regBasisElem R (RegularPath.singleton w₀))) =
      crossProduct R (a + 1) 0 (regBasisElem R x) (regBasisElem R (RegularPath.singleton w₀)) := by
  have h1 := (consMap_crossProduct_left R (x.val 0) (regBasisElem R x.dropFirst)).1
    (RegularPath.singleton w₀)
  rw [consMap_dropFirst] at h1
  simpa [RegularPath.singleton_coe, ElementaryPath.singleton_apply] using h1.symm

private theorem consMap_crossProduct_right_singleton (R : Type*) [CommRing R] {b : ℕ}
    (v₀ : X) (y : RegularPath Y (b + 1)) :
    consMap R b (v₀, y.val 0) (RegularPathSpace.cast R (Nat.zero_add b)
        (crossProduct R 0 b (regBasisElem R (RegularPath.singleton v₀))
          (regBasisElem R y.dropFirst))) =
      RegularPathSpace.cast R (Nat.zero_add (b + 1))
        (crossProduct R 0 (b + 1) (regBasisElem R (RegularPath.singleton v₀))
          (regBasisElem R y)) := by
  have h1 := (consMap_crossProduct_right R (y.val 0) (regBasisElem R y.dropFirst)).1
    (RegularPath.singleton v₀)
  rw [consMap_dropFirst] at h1
  have h2 := congrArg (RegularPathSpace.cast R (Nat.zero_add (b + 1))) h1
  simp only [RegularPathSpace.cast_cast, RegularPathSpace.cast_self] at h2
  simpa [RegularPath.singleton_coe, ElementaryPath.singleton_apply] using h2.symm

private theorem consMap_crossProduct_right_singleton_cast (R : Type*) [CommRing R] {q' : ℕ}
    (v₀ : X) (y : RegularPath Y (q' + 1 + 1)) :
    RegularPathSpace.cast R (Nat.succ_add 0 (q' + 1)).symm
        (crossProduct R 0 (q' + 1 + 1) (regBasisElem R (RegularPath.singleton v₀))
          (regBasisElem R y)) =
      consMap R (0 + 1 + q') (v₀, y.val 0)
        (RegularPathSpace.cast R (Nat.succ_add 0 q').symm
          (crossProduct R 0 (q' + 1) (regBasisElem R (RegularPath.singleton v₀))
            (regBasisElem R y.dropFirst))) := by
  have h1 := consMap_crossProduct_right_singleton R (b := q' + 1) v₀ y
  have hdeg : q' + 1 = 0 + 1 + q' := (Nat.zero_add (q' + 1)).symm.trans (Nat.succ_add 0 q').symm
  have h2 := congrArg (RegularPathSpace.cast R (congrArg (· + 1) hdeg)) h1
  rw [consMap_cast R hdeg] at h2; simpa only [RegularPathSpace.cast_cast] using h2.symm

private theorem regularBoundary_crossProduct_basis_ind (R : Type*) [CommRing R] (n : ℕ) :
    ∀ (p q : ℕ), p + q = n → ∀ (x : RegularPath X (p + 1)) (y : RegularPath Y (q + 1)),
      regularBoundary R (X × Y) (p + 1 + q)
          (crossProduct R (p + 1) (q + 1) (regBasisElem R x) (regBasisElem R y)) =
        RegularPathSpace.cast R (Nat.succ_add p q).symm
          (crossProduct R p (q + 1) (regularBoundary R X p (regBasisElem R x)) (regBasisElem R y)) +
        (-1 : R) ^ (p + 1) • crossProduct R (p + 1) q (regBasisElem R x)
          (regularBoundary R Y q (regBasisElem R y)) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
    intro p q hpq x y
    let v₀ := x.val 0; let w₀ := y.val 0; let z₀ := (v₀, w₀)
    have hvx : v₀ ≠ x.dropFirst.val 0 :=
        dropFirst_apply x 0 ▸ ElementaryPath.isRegular_iff.mp x.property 0
    have hwy : w₀ ≠ y.dropFirst.val 0 :=
        dropFirst_apply y 0 ▸ ElementaryPath.isRegular_iff.mp y.property 0
    let A₀ := crossProduct R p (q + 1) (regBasisElem R x.dropFirst) (regBasisElem R y)
    let B := crossProduct R (p + 1) q (regBasisElem R x) (regBasisElem R y.dropFirst)
    have hL : regularBoundary R (X × Y) (p + 1 + q) (consMap R (p + 1 + q) z₀
        (RegularPathSpace.cast R (Nat.succ_add p q).symm A₀)) =
        RegularPathSpace.cast R (Nat.succ_add p q).symm A₀ -
        RegularPathSpace.cast R (Nat.succ_add p q).symm
          (consMap R (p + q) z₀ (regularBoundary R (X × Y) (p + q) A₀)) := by
      rw [← consMap_cast R (Nat.succ_add p q).symm z₀ A₀,
        RegularPathSpace.regularBoundary_cast R (Nat.succ_add p q).symm, ← map_sub]
      congr 1; simp only [A₀, crossProduct_regBasisElem]
      exact regularBoundary_consMap_sum (r := p + q) z₀ Finset.univ
        (fun σ : StepShuffle p (q + 1) ↦ (-1 : R) ^ shuffleElevation σ)
        (fun σ ↦ interleave (p := p) (q := q + 1) x.dropFirst y σ) fun σ _ heq ↦ hvx (by
          have h0 := congrArg Prod.fst heq
          simp only [z₀, v₀, interleave_apply, StepShuffle.leftCount_zero] at h0; exact h0)
    have hR : regularBoundary R (X × Y) (p + 1 + q) (consMap R (p + 1 + q) z₀ B) =
        B - RegularPathSpace.cast R (Nat.succ_add p q).symm (consMap R (p + q) z₀
          (regularBoundary R (X × Y) (p + q) (RegularPathSpace.cast R (Nat.succ_add p q) B))) := by
      have hc := consMap_cast R (Nat.succ_add p q).symm z₀
        (RegularPathSpace.cast R (Nat.succ_add p q) B)
      rw [RegularPathSpace.cast_cast, RegularPathSpace.cast_self] at hc
      rw [← hc, RegularPathSpace.regularBoundary_cast R (Nat.succ_add p q).symm]
      have hcb := regularBoundary_consMap_sum (r := p + q) z₀ Finset.univ
        (fun σ : StepShuffle (p + 1) q ↦ (-1 : R) ^ shuffleElevation σ)
        (fun σ ↦ (interleave x y.dropFirst σ).cast (Nat.succ_add p q)) fun σ _ heq ↦ hwy (by
          have hz : (Fin.cast (congrArg (· + 1) (Nat.succ_add p q).symm) 0 :
              Fin (p + 1 + q + 1)) = 0 := Fin.ext rfl
          have h0 := congrArg Prod.snd heq
          simp only [z₀, w₀, RegularPath.cast_coe, ElementaryPath.cast_apply, hz,
            interleave_apply, StepShuffle.leftCount_zero] at h0; exact h0)
      have hsum : (∑ σ : StepShuffle (p + 1) q, (-1 : R) ^ shuffleElevation σ •
          regBasisElem R ((interleave x y.dropFirst σ).cast (Nat.succ_add p q))) =
          RegularPathSpace.cast R (Nat.succ_add p q) B := by
        simp only [B, crossProduct_regBasisElem, map_sum, map_smul,
          RegularPathSpace.cast_regBasisElem]
      rw [hsum] at hcb; rw [hcb, map_sub, RegularPathSpace.cast_cast, RegularPathSpace.cast_self]
    rw [crossProduct_regBasisElem_succ_succ, map_add, map_smul, hL, hR]
    cases p with
    | zero =>
      cases q with
      | zero =>
        have h0A := regularBoundary_crossProduct_zero_succ R (regBasisElem R x.dropFirst)
          (regBasisElem R y)
        have h0B := regularBoundary_crossProduct_succ_zero R (regBasisElem R x)
          (regBasisElem R y.dropFirst)
        simp only [RegularPathSpace.cast_self, zero_add, pow_one, neg_smul, one_smul, A₀, B]
          at h0A ⊢
        rw [h0A, h0B, regularBoundary_regBasisElem_zero R x, regularBoundary_regBasisElem_zero R y,
          dropLast_singleton x, dropLast_singleton y]
        simp only [map_sub, LinearMap.sub_apply]
        rw [consMap_crossProduct_left_singleton R x w₀,
          show consMap R 0 z₀ (crossProduct R 0 0 (regBasisElem R (RegularPath.singleton v₀))
            (regBasisElem R y.dropFirst)) =
            crossProduct R 0 1 (regBasisElem R (RegularPath.singleton v₀)) (regBasisElem R y) from
          by simpa using consMap_crossProduct_right_singleton R v₀ y]; abel
      | succ q' =>
        have ihR := ih q' (by omega) 0 q' (Nat.zero_add q') x y.dropFirst
        have h0 := regularBoundary_crossProduct_zero_succ R (regBasisElem R x.dropFirst)
          (regBasisElem R y)
        have h0' : regularBoundary R (X × Y) (0 + (q' + 1)) A₀ =
            crossProduct R 0 (q' + 1) (regBasisElem R x.dropFirst)
              (regularBoundary R Y (q' + 1) (regBasisElem R y)) := by
          rw [RegularPathSpace.regularBoundary_cast R (Nat.zero_add (q' + 1)) A₀] at h0
          simpa only [RegularPathSpace.cast_cast, RegularPathSpace.cast_self] using
            congrArg (RegularPathSpace.cast R (Nat.zero_add (q' + 1)).symm) h0
        have hB0 :=
          RegularPathSpace.regularBoundary_cast R (q := 0 + (q' + 1)) (Nat.succ_add 0 q') B
        have hcL := (consMap_crossProduct_right R w₀
          (regularBoundary R Y q' (regBasisElem R y.dropFirst))).2 0 x
        have hc0 := consMap_crossProduct_right_singleton_cast R v₀ y
        have hpow0 : (-1 : R) ^ (0 + 1) = (-1 : R) := by simp
        rw [hpow0] at ihR hcL ⊢; simp only [neg_smul, one_smul] at ihR hcL ⊢
        rw [h0', hB0, ihR, regularBoundary_regBasisElem_zero R x,
          regularBoundary_regBasisElem_succ R y, dropLast_singleton x]
        simp only [map_sub, LinearMap.sub_apply, map_add]
        dsimp only [z₀, v₀, w₀, A₀, B] at hcL hc0 ⊢
        rw [hcL, hc0]; repeat rw [cast_consMap_succ_add R 0 q']
        simp only [RegularPathSpace.cast_cast, RegularPathSpace.cast_self, map_neg]; abel_nf
    | succ p' =>
      cases q with
      | zero =>
        have ihL := ih p' (by omega) p' 0 rfl x.dropFirst y
        have h1 := regularBoundary_crossProduct_succ_zero R (regBasisElem R x)
          (regBasisElem R y.dropFirst)
        have hB : regularBoundary R (X × Y) (p' + 1 + 0)
            (RegularPathSpace.cast R (Nat.succ_add (p' + 1) 0) B) =
            crossProduct R (p' + 1) 0 (regularBoundary R X (p' + 1) (regBasisElem R x))
              (regBasisElem R y.dropFirst) := by simpa [B, RegularPathSpace.cast_self] using h1
        rw [ihL, hB, regularBoundary_regBasisElem_succ R x, regularBoundary_regBasisElem_zero R y,
          dropLast_singleton y]
        have hcR := (consMap_crossProduct_left R v₀
          (regularBoundary R X p' (regBasisElem R x.dropFirst))).2 0 y
        have hc0 := consMap_crossProduct_left_singleton R x w₀
        simp only [map_sub, LinearMap.sub_apply, map_add, map_smul,
          RegularPathSpace.cast_self] at hcR ⊢
        rw [hcR, ← hc0]
        have hpow : (-1 : R) ^ (p' + 1 + 1) = - (-1 : R) ^ (p' + 1) := by rw [pow_succ]; ring
        simp only [smul_sub, hpow, neg_smul, sub_neg_eq_add]; abel
      | succ q' =>
        have ihL := ih (p' + (q' + 1)) (by omega) p' (q' + 1) rfl x.dropFirst y
        have ihR := ih ((p' + 1) + q') (by omega) (p' + 1) q' rfl x y.dropFirst
        have hB := RegularPathSpace.regularBoundary_cast R (q := p' + 1 + (q' + 1))
          (Nat.succ_add (p' + 1) q') B
        rw [ihL, hB, ihR, regularBoundary_regBasisElem_succ R x,
          regularBoundary_regBasisElem_succ R y]
        have hcL := (consMap_crossProduct_left R v₀
          (regularBoundary R X p' (regBasisElem R x.dropFirst))).2 (q' + 1) y
        have hcR := (consMap_crossProduct_right R w₀
          (regularBoundary R Y q' (regBasisElem R y.dropFirst))).2 (p' + 1) x
        have hcL' := congrArg (RegularPathSpace.cast R (Nat.succ_add (p' + 1) (q' + 1)).symm) hcL
        simp only [map_add, map_sub, map_smul, LinearMap.sub_apply] at hcL' hcR ⊢
        rw [cast_consMap_succ_add R (p' + 1) q', cast_consMap_succ_add R (p' + 1) q'] at hcL'
        dsimp only [z₀, v₀, w₀, A₀, B] at hcL' hcR ⊢; rw [hcL', hcR]
        have hpow : (-1 : R) ^ (p' + 1 + 1) = - (-1 : R) ^ (p' + 1) := by rw [pow_succ]; ring
        simp only [smul_add, smul_sub, hpow, neg_smul, sub_neg_eq_add]
        repeat rw [cast_consMap_succ_add R (p' + 1) q']
        simp only [RegularPathSpace.cast_cast, RegularPathSpace.cast_self]; abel_nf

theorem regularBoundary_crossProduct_succ_succ (R : Type*) [CommRing R] {p q : ℕ}
    (u : RegularPathSpace R X (p + 1)) (v : RegularPathSpace R Y (q + 1)) :
    regularBoundary R (X × Y) (p + 1 + q) (crossProduct R (p + 1) (q + 1) u v) =
      RegularPathSpace.cast R (Nat.succ_add p q).symm
        (crossProduct R p (q + 1) (regularBoundary R X p u) v) +
      (-1 : R) ^ (p + 1) • crossProduct R (p + 1) q u (regularBoundary R Y q v) := by
  refine reg_lin_eq (f := regularBoundary R (X × Y) (p + 1 + q) ∘ₗ
      (crossProduct R (p + 1) (q + 1)).flip v)
    (g := (RegularPathSpace.cast R (Nat.succ_add p q).symm).toLinearMap ∘ₗ
      (crossProduct R p (q + 1)).flip v ∘ₗ regularBoundary R X p +
      (-1 : R) ^ (p + 1) • (crossProduct R (p + 1) q).flip (regularBoundary R Y q v))
    (fun x ↦ ?_) u
  refine reg_lin_eq (f := regularBoundary R (X × Y) (p + 1 + q) ∘ₗ
      crossProduct R (p + 1) (q + 1) (regBasisElem R x))
    (g := (RegularPathSpace.cast R (Nat.succ_add p q).symm).toLinearMap ∘ₗ
      crossProduct R p (q + 1) (regularBoundary R X p (regBasisElem R x)) +
      (-1 : R) ^ (p + 1) • (crossProduct R (p + 1) q (regBasisElem R x) ∘ₗ
        regularBoundary R Y q)) (fun y ↦ ?_) v
  exact regularBoundary_crossProduct_basis_ind R (p + q) p q rfl x y

end CrossProductAndLeibniz

end PathHomology
