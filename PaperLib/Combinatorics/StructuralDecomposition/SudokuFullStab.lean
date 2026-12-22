module

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuStabZero

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Full Setwise Stabilizer Subgroup `FullStab(s0Star)`

This module characterizes the pointwise stabilizer `Matrix.PtStab` (order 24) and the full setwise
stabilizer `Matrix.FullStab` (order 144) of `Matrix.s0Star = (0, 17, 64)`, proves the exact
$6 \times 4 \times 6$ factorization of `Matrix.FullStab`, and verifies kernel-native action tables
for `Matrix.fullAct`.

## Main declarations

* `Matrix.PtStab`, `Matrix.card_ptStab`
* `Matrix.FullStab`, `Matrix.fullStabPi`, `Matrix.fullStabPiHom`, `Matrix.fullAct`,
  `Matrix.innerSum_fullAct`, `Matrix.fullAct_mem_mixedOrdered`
* `Matrix.card_fullStab`, `Matrix.fullStabOfIdx`, `Matrix.fullStabOfIdx_bijective`,
  `Matrix.fullActFast`, `Matrix.fullActFast_eq`
-/

@[expose] public section

namespace Matrix

section FullStabGroup

/-- Pointwise stabilizer subgroup of `Matrix.s0Star = (0, 17, 64)` in `S_9`. -/
def PtStab : Subgroup (Equiv.Perm (Fin 9)) where
  carrier := {g | actTriple g s0Star = s0Star}
  one_mem' := actTriple_one s0Star
  mul_mem' {a b} ha hb := by change actTriple (a * b) s0Star = s0Star; rw [actTriple_mul, hb, ha]
  inv_mem' {a} ha := by
    change actTriple a⁻¹ s0Star = s0Star
    have h := congrArg (actTriple a⁻¹) ha
    rw [← actTriple_mul, inv_mul_cancel, actTriple_one] at h
    exact h.symm

/-- `Fintype` instance for `Matrix.PtStab`. -/
noncomputable instance : Fintype PtStab :=
  @Subtype.fintype _ _ (fun g ↦ inferInstanceAs (Decidable (actTriple g s0Star = s0Star)))
    inferInstance

private lemma stackMult_zero_eq_six_iff (x y : Fin 280) :
    stackMult 0 x y = 6 ↔ ∃ t : Fin 54, x = (mix0Pair t).1 ∧ y = (mix0Pair t).2 := by
  rw [stackMult_zero_eq]
  constructor
  · intro h
    by_cases h0 : x = 0 ∧ y = 0
    · simp only [h0, and_self, ↓reduceIte] at h; omega
    · simp only [h0, ↓reduceIte, zero_add] at h
      have hpos : 0 < ∑ t : Fin 54,
          if x = (mix0Pair t).1 ∧ y = (mix0Pair t).2 then 1 else 0 := by omega
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
      have hpair : x = (mix0Pair t).1 ∧ y = (mix0Pair t).2 := by
        by_contra hc; simp [hc] at ht
      exact ⟨t, hpair.1, hpair.2⟩
  · rintro ⟨t, rfl, rfl⟩
    have hne : ¬ ((mix0Pair t).1 = 0 ∧ (mix0Pair t).2 = 0) := fun h ↦ (mix0Pair_ne t).1 h.1
    simp only [hne, ↓reduceIte, zero_add]
    have hsum1 : (∑ t' : Fin 54,
        if (mix0Pair t).1 = (mix0Pair t').1 ∧ (mix0Pair t).2 = (mix0Pair t').2
        then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne'
        have h1 : (mix0Pair t).1 ≠ (mix0Pair t').1 := fun h ↦
          hne' (mix0Pair_fst_strictMono.injective h).symm
        simp [h1]
      · intro h; exact absurd (Finset.mem_univ t) h
    rw [hsum1]

/-- Exact cardinality `|PtStab| = 24`. -/
theorem card_ptStab : Fintype.card PtStab = 24 := by
  let act2 : Stab0 → Fin 280 × Fin 280 → Fin 280 × Fin 280 :=
    fun g p ↦ (actPart g.val p.1, actPart g.val p.2)
  have h1 : ∀ p, act2 1 p = p := fun p ↦ by simp [act2]
  have hm : ∀ g₁ g₂ p, act2 (g₁ * g₂) p = act2 g₁ (act2 g₂ p) := fun g₁ g₂ p ↦ by
    simp [act2, actPart_mul]
  have hs0 : stackMult 0 17 64 = 6 := by
    have h0 : stackMult 0 (mix0Pair 0).1 (mix0Pair 0).2 = 6 :=
      (stackMult_zero_eq_six_iff _ _).mpr ⟨0, rfl, rfl⟩
    have hm1 : (mix0Pair 0).1 = 17 := congrArg (fun q ↦ q.2.1) s0Star_eq
    have hm2 : (mix0Pair 0).2 = 64 := congrArg (fun q ↦ q.2.2) s0Star_eq
    rwa [hm1, hm2] at h0
  have hos := card_orbit_mul_card_stab act2 h1 hm (17, 64)
  have horb : (Finset.univ.image fun g : Stab0 ↦ act2 g (17, 64)) =
      Finset.univ.image mix0Pair := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, act2]
    constructor
    · rintro ⟨g, hg⟩
      rcases Prod.mk.inj hg with ⟨hx, hy⟩
      have hsm : stackMult 0 x y = 6 := by
        rw [← mem_stab0_iff.mp g.property, ← hx, ← hy, stackMult_actPart]
        exact hs0
      obtain ⟨t, ht1, ht2⟩ := (stackMult_zero_eq_six_iff x y).mp hsm
      exact ⟨t, Prod.ext ht1.symm ht2.symm⟩
    · rintro ⟨t, ht⟩
      have ha := stab0Mix_act t
      rw [s0Star_eq] at ha
      dsimp only at ha
      have hmem : stab0Mix t ∈ Stab0 := mem_stab0_iff.mpr ha.1
      let g0 : Stab0 := ⟨stab0Mix t, hmem⟩
      have hg0 : g0.val = stab0Mix t := rfl
      refine ⟨g0, ?_⟩
      rw [hg0, ha.2.1, ha.2.2, ← ht]
  have hcardOrb :
      (Finset.univ.image fun g : Stab0 ↦ act2 g (17, 64)).card = 54 := by
    rw [horb, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦
      mix0Pair_fst_strictMono.injective (congrArg Prod.fst h)), Finset.card_univ, Fintype.card_fin]
  have hstabCard : (Finset.univ.filter fun g : Stab0 ↦ act2 g (17, 64) = (17, 64)).card =
      Fintype.card PtStab := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨g.val, ?_⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨⟨g, ?_⟩, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · change actTriple g.val s0Star = s0Star
      rw [s0Star_eq, actTriple_def]; dsimp only
      dsimp only [act2] at hg
      rcases Prod.mk.inj hg with ⟨hx, hy⟩
      rw [mem_stab0_iff.mp g.property, hx, hy]
    · change actTriple g s0Star = s0Star at hg
      rw [s0Star_eq, actTriple_def] at hg; dsimp only at hg
      exact mem_stab0_iff.mpr (Prod.mk.inj hg).1
    · change actTriple g s0Star = s0Star at hg
      rw [s0Star_eq, actTriple_def] at hg; dsimp only at hg
      simp only [act2]
      exact (Prod.mk.inj hg).2
  rw [hcardOrb, hstabCard, card_stab0] at hos
  omega

/-- Full setwise stabilizer subgroup of `Matrix.s0Star = (0, 17, 64)` in `S_9`. -/
def FullStab : Subgroup (Equiv.Perm (Fin 9)) where
  carrier := {g | ∃ π : Equiv.Perm (Fin 3), permTriple π (actTriple g s0Star) = s0Star}
  one_mem' := ⟨1, by simp⟩
  mul_mem' {a b} := by
    rintro ⟨πa, ha⟩ ⟨πb, hb⟩
    refine ⟨πa * πb, ?_⟩
    rw [permTriple_mul, actTriple_mul, ← actTriple_permTriple, hb, ha]
  inv_mem' {a} := by
    rintro ⟨π, h⟩
    refine ⟨π⁻¹, ?_⟩
    have h1 := congrArg (fun s ↦ permTriple π⁻¹ (actTriple a⁻¹ s)) h
    rw [actTriple_permTriple, ← permTriple_mul, inv_mul_cancel, permTriple_one,
      ← actTriple_mul, inv_mul_cancel, actTriple_one] at h1
    exact h1.symm

/-- `Fintype` instance for `Matrix.FullStab`. -/
noncomputable instance : Fintype FullStab :=
  @Subtype.fintype _ _
    (fun g ↦ inferInstanceAs
      (Decidable (∃ π : Equiv.Perm (Fin 3), permTriple π (actTriple g s0Star) = s0Star)))
    inferInstance

/-- Unique coordinate permutation `π : Equiv.Perm (Fin 3)` induced by `g : Matrix.FullStab`. -/
noncomputable def fullStabPi (g : FullStab) : Equiv.Perm (Fin 3) :=
  Classical.choose g.property

/-- Defining property of `Matrix.fullStabPi`. -/
lemma permTriple_fullStabPi (g : FullStab) :
    permTriple (fullStabPi g) (actTriple g.val s0Star) = s0Star :=
  Classical.choose_spec g.property

/-- Uniqueness of the coordinate permutation restoring `Matrix.s0Star`. -/
lemma fullStabPi_unique (g : FullStab) (π : Equiv.Perm (Fin 3))
    (h : permTriple π (actTriple g.val s0Star) = s0Star) : π = fullStabPi g := by
  have h1 : permTriple (π * (fullStabPi g)⁻¹) s0Star = s0Star := by
    rw [permTriple_mul]
    have hinv : permTriple (fullStabPi g)⁻¹ s0Star = actTriple g.val s0Star := by
      have h0 := congrArg (permTriple (fullStabPi g)⁻¹) (permTriple_fullStabPi g)
      rw [← permTriple_mul, inv_mul_cancel, permTriple_one] at h0
      exact h0.symm
    rw [hinv, h]
  have hid : ∀ σ : Equiv.Perm (Fin 3), permTriple σ s0Star = s0Star → σ = 1 := by
    intro σ hσ
    obtain ⟨i, rfl⟩ := s3Perm_bijective.2 σ
    rw [permTriple_s3Perm, s0Star_eq] at hσ
    fin_cases i
    · rfl
    · exact absurd hσ (by decide)
    · exact absurd hσ (by decide)
    · exact absurd hσ (by decide)
    · exact absurd hσ (by decide)
    · exact absurd hσ (by decide)
  exact eq_of_mul_inv_eq_one (hid _ h1)

/-- Group homomorphism `Matrix.FullStab →* Equiv.Perm (Fin 3)` via `Matrix.fullStabPi`. -/
noncomputable def fullStabPiHom : FullStab →* Equiv.Perm (Fin 3) where
  toFun := fullStabPi
  map_one' := (fullStabPi_unique 1 1 (by simp)).symm
  map_mul' a b := by
    refine (fullStabPi_unique (a * b) (fullStabPi a * fullStabPi b) ?_).symm
    change permTriple (fullStabPi a * fullStabPi b) (actTriple (a.val * b.val) s0Star) = s0Star
    rw [permTriple_mul, actTriple_mul, ← actTriple_permTriple, permTriple_fullStabPi,
      permTriple_fullStabPi]

/-- Left action of `Matrix.FullStab` on ordered stack triples preserving `Matrix.s0Star`. -/
noncomputable def fullAct (g : FullStab) (s : Fin 280 × Fin 280 × Fin 280) :
    Fin 280 × Fin 280 × Fin 280 :=
  permTriple (fullStabPi g) (actTriple g.val s)

/-- Identity law for `Matrix.fullAct`. -/
@[simp]
lemma fullAct_one (s : Fin 280 × Fin 280 × Fin 280) : fullAct 1 s = s := by
  simp only [fullAct]
  have h1 : fullStabPi 1 = 1 := fullStabPiHom.map_one
  rw [h1, permTriple_one]; exact actTriple_one s

/-- Composition law for `Matrix.fullAct`. -/
lemma fullAct_mul (a b : FullStab) (s : Fin 280 × Fin 280 × Fin 280) :
    fullAct (a * b) s = fullAct a (fullAct b s) := by
  simp only [fullAct]
  have hm : fullStabPi (a * b) = fullStabPi a * fullStabPi b := fullStabPiHom.map_mul a b
  change permTriple (fullStabPi (a * b)) (actTriple (a.val * b.val) s) = _
  rw [hm, permTriple_mul, actTriple_mul, ← actTriple_permTriple]

/-- `Matrix.fullAct` fixes `Matrix.s0Star`. -/
lemma fullAct_s0Star (g : FullStab) : fullAct g s0Star = s0Star :=
  permTriple_fullStabPi g

/-- `Matrix.innerSum Matrix.s0Star` is invariant under `Matrix.fullAct`. -/
lemma innerSum_fullAct (g : FullStab) (s : Fin 280 × Fin 280 × Fin 280) :
    innerSum s0Star (fullAct g s) = innerSum s0Star s := by
  conv_lhs => rw [← fullAct_s0Star g]
  simp only [fullAct]
  rw [innerSum_permTriple, innerSum_actTriple]

private lemma stackMult_permTripleIdx (i : Fin 6) (a b c : Fin 280) (ha : stackMult a b c = 6) :
    let r := permTripleIdx i (a, b, c)
    stackMult r.1 r.2.1 r.2.2 = 6 := by
  fin_cases i
  · exact ha
  · change stackMult a c b = 6; rw [stackMult_swap12]; exact ha
  · change stackMult b a c = 6; rw [stackMult_swap01]; exact ha
  · change stackMult c a b = 6; rw [stackMult_swap01, stackMult_swap12]; exact ha
  · change stackMult b c a = 6; rw [stackMult_swap12, stackMult_swap01]; exact ha
  · change stackMult c b a = 6
    rw [stackMult_swap01, stackMult_swap12, stackMult_swap01]; exact ha

/-- `Matrix.fullAct` preserves membership in `Matrix.mixedOrderedFinset`. -/
lemma fullAct_mem_mixedOrdered (g : FullStab) {s : Fin 280 × Fin 280 × Fin 280}
    (hs : s ∈ mixedOrderedFinset) : fullAct g s ∈ mixedOrderedFinset := by
  rw [mem_mixedOrderedFinset_iff] at hs ⊢
  simp only [fullAct]
  obtain ⟨i, hi⟩ := s3Perm_bijective.2 (fullStabPi g)
  rw [← hi, permTriple_s3Perm, actTriple_def]
  exact stackMult_permTripleIdx i (actPart g.val s.1) (actPart g.val s.2.1) (actPart g.val s.2.2)
    (by rw [stackMult_actPart]; exact hs)


/-- 36-bit inverse permutation codes for the 6 `S_3`-coset reps of `Matrix.FullStab`. -/
def coset6Code : Fin 6 → ℕ
  | ⟨0, _⟩ => 36344967696
  | ⟨1, _⟩ => 14301954576
  | ⟨2, _⟩ => 35776766736
  | ⟨3, _⟩ => 14870128656
  | ⟨4, _⟩ => 10575184656
  | ⟨5, _⟩ => 10006968336

/-- 36-bit inverse permutation codes for the 4 `H6`-coset reps in `Matrix.PtStab`. -/
def coset4Code : Fin 4 → ℕ
  | ⟨0, _⟩ => 36344967696
  | ⟨1, _⟩ => 36093309456
  | ⟨2, _⟩ => 36343984656
  | ⟨3, _⟩ => 36092326416

/-- 36-bit inverse permutation codes for the 6 elements of `H6 ⊆ Matrix.PtStab`. -/
def h6Code : Fin 6 → ℕ
  | ⟨0, _⟩ => 36344967696
  | ⟨1, _⟩ => 36092326401
  | ⟨2, _⟩ => 14295246951
  | ⟨3, _⟩ => 14042605686
  | ⟨4, _⟩ => 8865153861
  | ⟨5, _⟩ => 8614478676


private def permTripleNat (i : Fin 6) (a b c : ℕ) : ℕ × ℕ × ℕ :=
  match i with
  | ⟨0, _⟩ => (a, b, c)
  | ⟨1, _⟩ => (a, c, b)
  | ⟨2, _⟩ => (b, a, c)
  | ⟨3, _⟩ => (c, a, b)
  | ⟨4, _⟩ => (b, c, a)
  | ⟨5, _⟩ => (c, b, a)

private lemma coset6_valid (i : Fin 6) :
    validPerm9Code (coset6Code i) = true ∧
      permTripleNat i (actPartFast (coset6Code i) 0)
        (actPartFast (coset6Code i) 17) (actPartFast (coset6Code i) 64) = (0, 17, 64) := by
  revert i; decide

/-- Validity and `Matrix.s0Star`-fixing property of `Matrix.coset4Code`. -/
lemma coset4_valid (i : Fin 4) :
    validPerm9Code (coset4Code i) = true ∧
      actPartFast (coset4Code i) 0 = 0 ∧
      actPartFast (coset4Code i) 17 = 17 ∧
      actPartFast (coset4Code i) 64 = 64 := by
  revert i; decide

/-- Validity and `Matrix.s0Star`-fixing property of `Matrix.h6Code`. -/
lemma h6_valid (i : Fin 6) :
    validPerm9Code (h6Code i) = true ∧
      actPartFast (h6Code i) 0 = 0 ∧
      actPartFast (h6Code i) 17 = 17 ∧
      actPartFast (h6Code i) 64 = 64 := by
  revert i; decide

/-- Action specification of `Matrix.coset6Code` on `Matrix.s0Star`. -/
lemma coset6_spec (i : Fin 6) :
    permTriple (s3Perm i) (actTriple (perm9OfCode (coset6Code i)) s0Star) = s0Star := by
  have h := coset6_valid i
  rw [permTriple_s3Perm, s0Star_eq]
  have h0 := actPart_perm9OfCode_val h.1 0
  have h1 := actPart_perm9OfCode_val h.1 17
  have h2 := actPart_perm9OfCode_val h.1 64
  have hnat := h.2
  fin_cases i
  · exact Prod.ext (Fin.ext (h0.trans (congrArg Prod.fst hnat)))
      (Prod.ext (Fin.ext (h1.trans (congrArg (fun q ↦ q.2.1) hnat)))
        (Fin.ext (h2.trans (congrArg (fun q ↦ q.2.2) hnat))))
  · exact Prod.ext (Fin.ext (h0.trans (congrArg Prod.fst hnat)))
      (Prod.ext (Fin.ext (h2.trans (congrArg (fun q ↦ q.2.1) hnat)))
        (Fin.ext (h1.trans (congrArg (fun q ↦ q.2.2) hnat))))
  · exact Prod.ext (Fin.ext (h1.trans (congrArg Prod.fst hnat)))
      (Prod.ext (Fin.ext (h0.trans (congrArg (fun q ↦ q.2.1) hnat)))
        (Fin.ext (h2.trans (congrArg (fun q ↦ q.2.2) hnat))))
  · exact Prod.ext (Fin.ext (h2.trans (congrArg Prod.fst hnat)))
      (Prod.ext (Fin.ext (h0.trans (congrArg (fun q ↦ q.2.1) hnat)))
        (Fin.ext (h1.trans (congrArg (fun q ↦ q.2.2) hnat))))
  · exact Prod.ext (Fin.ext (h1.trans (congrArg Prod.fst hnat)))
      (Prod.ext (Fin.ext (h2.trans (congrArg (fun q ↦ q.2.1) hnat)))
        (Fin.ext (h0.trans (congrArg (fun q ↦ q.2.2) hnat))))
  · exact Prod.ext (Fin.ext (h2.trans (congrArg Prod.fst hnat)))
      (Prod.ext (Fin.ext (h1.trans (congrArg (fun q ↦ q.2.1) hnat)))
        (Fin.ext (h0.trans (congrArg (fun q ↦ q.2.2) hnat))))

/-- The 6 `S_3`-coset representatives in `Matrix.FullStab`. -/
noncomputable def coset6 (i : Fin 6) : FullStab :=
  ⟨perm9OfCode (coset6Code i), ⟨s3Perm i, coset6_spec i⟩⟩

/-- Action specification of `Matrix.coset4Code` on `Matrix.s0Star`. -/
lemma coset4_spec (i : Fin 4) :
    permTriple 1 (actTriple (perm9OfCode (coset4Code i)) s0Star) = s0Star := by
  have h := coset4_valid i
  rw [permTriple_one, s0Star_eq, actTriple_def]
  exact Prod.ext (Fin.ext ((actPart_perm9OfCode_val h.1 0).trans h.2.1))
    (Prod.ext (Fin.ext ((actPart_perm9OfCode_val h.1 17).trans h.2.2.1))
      (Fin.ext ((actPart_perm9OfCode_val h.1 64).trans h.2.2.2)))

/-- Action specification of `Matrix.h6Code` on `Matrix.s0Star`. -/
lemma h6_spec (i : Fin 6) :
    permTriple 1 (actTriple (perm9OfCode (h6Code i)) s0Star) = s0Star := by
  have h := h6_valid i
  rw [permTriple_one, s0Star_eq, actTriple_def]
  exact Prod.ext (Fin.ext ((actPart_perm9OfCode_val h.1 0).trans h.2.1))
    (Prod.ext (Fin.ext ((actPart_perm9OfCode_val h.1 17).trans h.2.2.1))
      (Fin.ext ((actPart_perm9OfCode_val h.1 64).trans h.2.2.2)))

/-- The 4 `H6`-coset representatives in `Matrix.PtStab ⊆ Matrix.FullStab`. -/
noncomputable def coset4 (i : Fin 4) : FullStab :=
  ⟨perm9OfCode (coset4Code i), ⟨1, coset4_spec i⟩⟩

/-- The 6 elements of the subgroup `H6 ⊆ Matrix.PtStab ⊆ Matrix.FullStab`. -/
noncomputable def h6 (i : Fin 6) : FullStab :=
  ⟨perm9OfCode (h6Code i), ⟨1, h6_spec i⟩⟩

private lemma coset6_val (i : Fin 6) : (coset6 i).val = perm9OfCode (coset6Code i) := rfl

private lemma coset4_val (i : Fin 4) : (coset4 i).val = perm9OfCode (coset4Code i) := rfl

private lemma h6_val (i : Fin 6) : (h6 i).val = perm9OfCode (h6Code i) := rfl

/-- `Matrix.fullStabPi (Matrix.coset6 i) = Matrix.s3Perm i`. -/
lemma fullStabPi_coset6 (i : Fin 6) : fullStabPi (coset6 i) = s3Perm i :=
  (fullStabPi_unique (coset6 i) (s3Perm i) (coset6_spec i)).symm

/-- `Matrix.fullStabPi (Matrix.coset4 i) = 1`. -/
lemma fullStabPi_coset4 (i : Fin 4) : fullStabPi (coset4 i) = 1 :=
  (fullStabPi_unique (coset4 i) 1 (coset4_spec i)).symm

/-- `Matrix.fullStabPi (Matrix.h6 i) = 1`. -/
lemma fullStabPi_h6 (i : Fin 6) : fullStabPi (h6 i) = 1 :=
  (fullStabPi_unique (h6 i) 1 (h6_spec i)).symm

/-- Exact cardinality `|FullStab| = 144`. -/
theorem card_fullStab : Fintype.card FullStab = 144 := by
  have hsurj : Function.Surjective fullStabPiHom := fun π ↦ by
    obtain ⟨i, rfl⟩ := s3Perm_bijective.2 π
    exact ⟨coset6 i, fullStabPi_coset6 i⟩
  have hcard := card_domain_eq_card_ker_mul_card_range fullStabPiHom hsurj
  have hker : (Finset.univ.filter fun g : FullStab ↦ fullStabPiHom g = 1).card =
      Fintype.card PtStab := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨g.val, ?_⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨⟨g, ⟨1, by rwa [permTriple_one]⟩⟩, ?_⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    · have h1 := permTriple_fullStabPi g
      have h2 : fullStabPi g = 1 := hg
      rwa [h2, permTriple_one] at h1
    · exact (fullStabPi_unique ⟨g, ⟨1, by rwa [permTriple_one]⟩⟩ 1 (by rwa [permTriple_one])).symm
  have h6card : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  rw [hcard, hker, card_ptStab, h6card]

/-- Bijective parameterization `Fin 6 × Fin 4 × Fin 6 → Matrix.FullStab` via `c6 * c4 * h6`. -/
noncomputable def fullStabOfIdx (p : Fin 6 × Fin 4 × Fin 6) : FullStab :=
  coset6 p.1 * coset4 p.2.1 * h6 p.2.2

/-- `Matrix.fullStabOfIdx` is bijective onto `Matrix.FullStab`. -/
theorem fullStabOfIdx_bijective : Function.Bijective fullStabOfIdx := by
  have hcard : Fintype.card (Fin 6 × Fin 4 × Fin 6) = Fintype.card FullStab := by
    rw [card_fullStab, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine (Fintype.bijective_iff_injective_and_card fullStabOfIdx).mpr ⟨?_, hcard⟩
  have h24 : ∀ (p q : Fin 4 × Fin 6),
      (∀ x : Fin 9, nib (h6Code p.2) (nib (coset4Code p.1) x.val) =
        nib (h6Code q.2) (nib (coset4Code q.1) x.val)) → p = q := by
    decide
  rintro ⟨i6, i4, ih⟩ ⟨j6, j4, jh⟩ heq
  have hpi : s3Perm i6 = s3Perm j6 := by
    have h1 := congrArg fullStabPiHom heq
    simp only [fullStabOfIdx, map_mul] at h1
    change fullStabPi (coset6 i6) * fullStabPi (coset4 i4) * fullStabPi (h6 ih) =
      fullStabPi (coset6 j6) * fullStabPi (coset4 j4) * fullStabPi (h6 jh) at h1
    simpa [fullStabPi_coset6, fullStabPi_coset4, fullStabPi_h6] using h1
  have h6eq : i6 = j6 := s3Perm_bijective.1 hpi
  subst h6eq
  have hrem : coset4 i4 * h6 ih = coset4 j4 * h6 jh := by
    have h1 : coset6 i6 * (coset4 i4 * h6 ih) = coset6 i6 * (coset4 j4 * h6 jh) := by
      simpa [fullStabOfIdx, mul_assoc] using heq
    exact mul_left_cancel h1
  have hpq : (i4, ih) = (j4, jh) := by
    apply h24
    intro x
    have hx := congrArg (fun g : FullStab ↦ (g.val.symm x).val) hrem
    change ((perm9OfCode (h6Code ih)).symm ((perm9OfCode (coset4Code i4)).symm x)).val =
      ((perm9OfCode (h6Code jh)).symm ((perm9OfCode (coset4Code j4)).symm x)).val at hx
    rw [perm9OfCode_symm_val (h6_valid ih).1, perm9OfCode_symm_val (coset4_valid i4).1,
      perm9OfCode_symm_val (h6_valid jh).1, perm9OfCode_symm_val (coset4_valid j4).1] at hx
    exact hx
  exact Prod.ext rfl hpq


/-- Packed 9-bit action table for `Matrix.coset6 1` on `Fin 280`. -/
def tblC6i1 : ℕ := packWords 288 [
  0x1c0ec5228160a85e2d158c05c311e8f0803f221087c43209140c03038240204040080a00,
  0x0803426120f080461f1109442241389828160c854301b0b8683a1c198c86c341c8dc6a3a,
  0x3a9cce2763a1dcca6434198d669339b0d46d3c9e0f87b401f8f47f3ea04140f060381611,
  0x241288e4d261249e4e2d170be5b2f184ba6031988a0522a944a85729958b258379b8e470,
  0x6b361b4d76cb6da4d36ab5227128ac522f16874421f1184c22170a86c32090682c1c8c4b,
  0x60305fefe80c0207027d3f1f6fd572c960b157acd56aa56ab1e8f67c3d5eef9783c5e6f2,
  0x6432594cb4d275369e4e27d2e964c265c0e171b89c8e56e375bcdf6130d8ac46331d7cbf,
  0x5eaf168b65aadd48a752aa14ca950a8144a3753addaec773bdcce7743a598cd67b39a0d1,
  0x00000000000000000048a4126924aa51188e46a3d0e8644a21168a4121106855cae176ba]

/-- Packed 9-bit action table for `Matrix.coset6 2` on `Fin 280`. -/
def tblC6i2 : ℕ := packWords 288 [
  0x190d05a2f188b05c30158a4502a0300c00090280810040081c200d0504c1e0c090381611,
  0x1e8f07e3e128884c2313890421e1007c36180e0643a1a0b8502c151b8e476361c0e86a33,
  0x53a9546a1502893c9c4d27d3a9b4ca5d2c98261248c4f259209c4a239348a41219088840,
  0x582c55eb355aa95aac4925522944824d1e8c47235108b43a290c8942a0908835429948a9,
  0x2b164aa582a15ca65029144ec74391dcea73389bcdc70361a8d06d359a4ce65321995cb2,
  0x61afa070280bf5f8fb803fdfcfa3e200fc7f3ea04f2783d9e8c0632f988bc612e968b85b,
  0x673319ac885c36190682c1e130885411c8e571b7dbade71381c2dc6331d8ac15fb0188c2,
  0x5b2d574b95c2d22b178b4421f1189c4a290e773bddae973ba1d8ea75b99a0d167b2d92ca,
  0x0000000000000000007c3ddf2f179bc9e8f67abc1b4d96db4daad46b361aed25eaf176b7]

/-- Packed 9-bit action table for `Matrix.coset6 3` on `Fin 280`. -/
def tblC6i3 : ℕ := packWords 288 [
  0x118942c150d050381d0b860321b1f8f8803d20908784322114261205040160c068381e11,
  0x048200c031a0cc70321d0ec6a361b8e45429170a06031158b05a2f1007c481e1309c4222,
  0x48a411e954a249088344a090e8642a2d148856ab166ab592c554b057ab80e05020080200,
  0x251208e46279389849512854ea052a9146a95429930974ea59369a4ca7d3c9c47235268c,
  0x83c1a1b058642e090a84c21e6f27cbc5f0f7783d9eaf46ab51b6d36d365a4d86bb589a4b,
  0x613116cb55dadd7abc5a2e570ba40a00fe7e3e9f0f67a3c9e223108bc3e2d15874522712,
  0x6e385c0e22b954a8592c158a4512814d94c967b2da2d06433598ce602fd8ac163b197cc3,
  0x81c09f4ff7f400c25f2f18cc4602e16cb45d7439ddae977bb9cceb753b1bcdd71b7dcae4,
  0x0000000000000000003a9cce4773b1d0e06f371c4d669341b4d86a33194c8677e3ee02fd]

/-- Packed 9-bit action table for `Matrix.coset6 4` on `Fin 280`. -/
def tblC6i4 : ℕ := packWords 288 [
  0x1309030190a06c2a160b874381a0482000060080806040281c7e3e228f488431e1088240,
  0x09848200d1b0dc6439198d06a3b1d0e0582d140bc522a158c4602e1108c3c250f8804227,
  0x7c3dde0f3793c5b0d76db59b4d969355a8d33d9e90279401fcf07e3e9f0140b060381e11,
  0x58ac15eae56ab156aa8a44e2f128b4561d118843e150986c22190b8241e0d057b3d5f2f4,
  0x33194d664349a0ce6d361a8b85b30968be5e2e98cc46029144ae502a950a6592c15966b2,
  0x6330572b85dad16cb55d2f578b72692c9448239189e4e26124e06f3a9b8e672389dcec74,
  0x71395c8df44a1d0c8441a09168a442159acc67b2194c967345a0cb61b098abe602fd88c7,
  0x7e3ee0103813f52691482391a8c4aa51248f75ba9dae67439dd8ef773a5c2e071b71bcdd,
  0x00000000000000000053a9548a250a8152a85328d3a9b4d2612e964fa7938997fbfa02fa]

/-- Packed 9-bit action table for `Matrix.coset6 5` on `Fin 280`. -/
def tblC6i5 : ℕ := packWords 288 [
  0x1c8d8602e150c45029158b45e2c08034221305838240c078287a3c228fc82431f1088840,
  0x0300c12081209c3e261007842251108c341d0a8702c140b86c30191d0e0683b190cc6a37,
  0x8bc5a1d13894520d0585c1e1b0c82426110a55aa95cad592c158b157acc0e01020080a00,
  0x3f1fcfa813c9e0f67a78bcdf0f27bbe5e0f47b3d5a6d56d351b2db69359b0d78843e2b11,
  0x412110e83432250a8845a2942a0522894ea551aa14ca94ba5934984ea6d329e4e27cf880,
  0x63b11f8fb80be9fefe7ec0e05002312c904a23934984927939188e48a35209347a492a94,
  0x65b41a2ce341acd26532198d86a3699dbade71b71c0e16fb91cae25fb018abe6130d82c6,
  0x5cae16ebd5e2e8e475399bcdc703b1d0ee7173ba1dae6753add2ee77bb192ca67b2198cd,
  0x0000000000000000002f978c25a2e16cc06331174aa542b940a4512b164b0535b2d576b4]

/-- Fast lookup of `Matrix.coset6 i` acting on partition index `p`. -/
def appC6 (i : Fin 6) (p : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => get9 tblC6i1 p
  | ⟨2, _⟩ => get9 tblC6i2 p
  | ⟨3, _⟩ => get9 tblC6i3 p
  | ⟨4, _⟩ => get9 tblC6i4 p
  | ⟨5, _⟩ => get9 tblC6i5 p

private lemma appC6_eq_actPartFast (i : Fin 6) (p : Fin 280) :
    appC6 i p.val = actPartFast (coset6Code i) p.val :=
  app_of_tbl6 coset6Code tblC6i1 tblC6i2 tblC6i3 tblC6i4 tblC6i5
    (coset6_valid 0).1 (by decide) rfl i p

/-- Packed 9-bit action table for `Matrix.coset4 1` on `Fin 280`. -/
def tblC4i1 : ℕ := packWords 288 [
  0x10078381d0d86830190b8542c140904c22100703c1a0b060281009038180805018040400,
  0x1f0fc7a3c188c05e2e168b0562a148a0763a1c8e06e361a8d066321309c4a241108c421f,
  0x2f17cba5b2e168b0592b958a85529944a4502713c9a4c2512c9247241188a43221048440,
  0x401f4fc7c3d1ecf278369b0d66a349a0ce6632990ee763a9d0e672389c0de6e3118cc260,
  0x54aa14ea652a9146a250a81289549a49209147a351c8c4522d12884321d0a8342209027f,
  0x64b2178bd5dae970b95bad56cb459ac564af582b958ad55aa93e9e4ea71369a4ca612e96,
  0x74ba1cee66db65b4d76c359a8d569b498ec662b1186c260b017ebe68b419ece66b3196ca,
  0x7fbf9fafc7dbe9f2f77c3d5ecf4793cde2f072b91c6e270b81bede6eb71deee76bb1d6ea,
  0x00000000000000000086c32170a84c220f0682c122f168ac52271288c421f0e81c0a0300]

/-- Packed 9-bit action table for `Matrix.coset4 2` on `Fin 280`. -/
def tblC4i2 : ℕ := packWords 288 [
  0x0a8504e26128904622108803e1e09848220d0602c200f0702812080380c0401030140800,
  0x1f8f8783d1d8e06e3a1c8d86a34190cc622e168c05e2c158a850290e870361a0c8602e16,
  0x2a950a65228940c66230980be5e2e970b65a279389a492411c984b251188a42209108640,
  0x3ea00fe7c3d9e8f0793b9d0e6763a9c8e270371bcda6a349b0d66833998c8652c960ae56,
  0x4fa71369e4ea6932984b25d168a44a210e8642a1106824aa51269248a411e8e46a31027e,
  0x6eb717abc5dae972b85bad96ab459ac15eb258ab95aac552ad52a652aa14ea451a8940a1,
  0x60b017ebe7cbe1eef67abd1e6f278bc1deee76bb1d6ea74ba1cee672b91c6e270b81bede,
  0x7f3fdfafb7e3e9b6da6cb61aed66ab51a6d268b419ece66b3196ca64b218ec662b1186c2,
  0x0000000000000000008b45e2b148944e230f8843a190d85c2a110983c160d048140e0300]

/-- Packed 9-bit action table for `Matrix.coset4 3` on `Fin 280`. -/
def tblC4i3 : ℕ := packWords 288 [
  0x0b0504c271289044231087c401e0904c220d05830200e0782810090380c0202030100a00,
  0x1f0fc783d188b85a30178b0562a140a476381b8e872361a8d064330e074361a0c0642e15,
  0x2a154a65129140c46330980bc5f2e96cb85a2713c9a4923920984a259188a412110c8840,
  0x3f1fd007c3d1ecf079369a8d26c359a0ce6632194ee74399d8ea72389c0dc6f2c164ae56,
  0x54a994aa853a9146a250285148b44a210c8742a0d08824a2552692482451e8d47231027d,
  0x73b9978bd5dae970b95bad56cb459abd60b1592b958ad552ad3e9c4da793a9a4ca612c97,
  0x65b2992c87cbddf0f57b3d1e4f378bc1cae471b89c2e06fb79badc77bb9daec75ba9d2e8,
  0x7f3fdfafb7e3e9b6d96d35db0d66a355a6d263b198ac461b0982c05faf9a2d067b399acc,
  0x00000000000000000086436170a844260f05834122d178ac52251388c3e210e8140e0300]

/-- Fast lookup of `Matrix.coset4 i` acting on partition index `p`. -/
def appC4 (i : Fin 4) (p : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => get9 tblC4i1 p
  | ⟨2, _⟩ => get9 tblC4i2 p
  | ⟨3, _⟩ => get9 tblC4i3 p

private lemma tblC4_ok :
    checkPow2 (fun p ↦ if Nat.ble 280 p then true else
      Nat.beq (get9 tblC4i1 p) (actPartFast (coset4Code 1) p) &&
      Nat.beq (get9 tblC4i2 p) (actPartFast (coset4Code 2) p) &&
      Nat.beq (get9 tblC4i3 p) (actPartFast (coset4Code 3) p)) 9 0 = true := rfl

private lemma appC4_eq_actPartFast (i : Fin 4) (p : Fin 280) :
    appC4 i p.val = actPartFast (coset4Code i) p.val := by
  have hp := forall_of_checkPow2 tblC4_ok p.val (Nat.zero_le _)
    (Nat.lt_of_lt_of_le p.isLt (by decide))
  have hble : Nat.ble 280 p.val = false := by
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  simp only [hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at hp
  fin_cases i
  · have h1 : perm9OfCode (coset4Code 0) = 1 := by
      apply Equiv.ext; intro x
      apply (perm9OfCode (coset4Code 0)).symm.injective
      apply Fin.ext; rw [Equiv.symm_apply_apply]
      have h0 : ∀ x : Fin 9, nib (coset4Code 0) x.val = x.val := by decide
      exact ((perm9OfCode_symm_val (coset4_valid 0).1 x).trans (h0 x)).symm
    have hid : (actPart (perm9OfCode (coset4Code 0)) p).val = p.val := by rw [h1, actPart_one]
    change p.val = actPartFast (coset4Code 0) p.val
    rw [← actPart_perm9OfCode_val (coset4_valid 0).1 p]
    exact hid.symm
  · exact hp.1.1
  · exact hp.1.2
  · exact hp.2

/-- Packed 9-bit action table for `Matrix.h6 1` on `Fin 280`. -/
def tblH6i1 : ℕ := packWords 288 [
  0x0b0504c271289044231087c401e0904c220d05830200e0782810090380c0202030100a00,
  0x1f0fc783d188b85a30178b0562a140a476381b8e872361a8d064330e074361a0c0642e15,
  0x6eb9d5496502320d107e34d7ec955a5d428282439f4d25f321e0dc732d08a412110c8840,
  0x65b7dd2b74ca8d0a8f88b5194f2742d558a241a360ed5603cdbcb656a61088e82c3df6f1,
  0x8536186f670ae4f6662917211127f3d1c0ea3c190dc5a84c4dfed661330f26537941fac1,
  0x2a92e171580ab934a43e1a0e446803119ce2762e8ce712997628d766bd5d6b83d1c0a25b,
  0x3f1a4be4881b19a09e54220d8762b1322ed967ac54e863f9d4a84a86b698ab24ea1d006b,
  0x44a4d02573093604e4772714c92351d0c0498b3dddaaf52a40fa732f11e18f871ac13691,
  0x00000000000000000068bbd78a945250ee58311398ee55ea7d169536964c64f6dbe576b3]

/-- Packed 9-bit action table for `Matrix.h6 2` on `Fin 280`. -/
def tblH6i2 : ℕ := packWords 288 [
  0x338209f0e098fd467b1aab4e20926be8222a5119868983801d02fd228c6226d1dc1cee00,
  0x59c0058365a2f172bd5c2dd76ba5aad88d0b52455347c80ab8d07227410243e4c9e856ac,
  0x6f9fc60f236008c71013911d2801d3ccec0130bf04a2f741ac72de3a80c14a98527e2840,
  0x86b962e3c7cc0c5032412290e8b43215128841a10b50875449c0787f3d0c86e314184c43,
  0x30271dca6721260492351d0b6970f839b84a14a34ca042e284400f7312c668e378143cef,
  0x3e9ccbaab10841e04c1ea3cf206123ad3ae15383526ff170e1a6d76d361b2d26db59a8d5,
  0x86244fc69113b164f65402d2b13208dd7ec462b0d8cbe63b0982c02f2bddaa57b91e2c90,
  0x0a858281c0e86c46e258bd53c0c4a424842d64b399ecd68321a2cc65b28beb071a6df048,
  0x0000000000000000002a950a65628948a0582c95dcedd553c52ca0464161efb0c8602e1a]

/-- Packed 9-bit action table for `Matrix.h6 3` on `Fin 280`. -/
def tblH6i3 : ℕ := packWords 288 [
  0x56826084e090f8f4991599d58087d13422343826054665101dfa81228ecef07189b62200,
  0x802cc6c2c23455350b521f202ae391a168bd5c2f172b75dae96cb58713c263f3da8c6a71,
  0x3f32c70746a8120a580e104fac1171a9a8057d95c363739b005a696501815144fc295240,
  0x63c31a23d8136c66292844d8509661e5fed637995189548251228f49a491c8d879643a42,
  0x78bd9eef57c3c1f2f479bc940520b03090c8191b908024b1442a0b23af85064418042916,
  0x74ba154530b83492d21e1e10a030d295869b66841fc891d0c0aca863279a04c81a20ec6c,
  0x72b81bede0cabd889c6b83e108a220bcaab262a75b44b86a1d006b73bb1daeb77399deea,
  0x1007c3c271309430b067299b00e8922c86392a2c59ea76c92a2e863f9d5bae271b85c8dc,
  0x0000000000000000005fb2556d350a5d0510833f0bc5f2e980b85b2d18cc4611108c4224]

/-- Packed 9-bit action table for `Matrix.h6 4` on `Fin 280`. -/
def tblH6i4 : ℕ := packWords 288 [
  0x7f3f4c25726acdb6f95da4d12811286c22ae6b3d17492441143c1405118a05a5a2310400,
  0x12068f8b7032ade05d260f442103ca3c06aa6914c923c0b834f0857e3edf5008140e02ff,
  0x8643617098441cc458272a5a2ef5e25114771307024a4663a97291438ec0ed378980ac40,
  0x7397caa3611864e4b602a85cc5c258cc400f37a3804a06414890320b030dc8483416090a,
  0x21a999cd8580e4300e8922cd86a33998d26b34194c86d7935158a2653a16a8d41c4410c9,
  0x8ba18602e158a85a2f160a450311f341dcf86d0d03e158aaf482a8763d964371102e2695,
  0x6eb71cae03d335d6f56b9c0b6518a2e0faa576bdd5e732f11e2c903fa9d9ed9589d4a84a,
  0x38ab4130e2784d329b4ea7938984ba593e9a60b0d8ac6623017ebe63b09bee171b91c4de,
  0x00000000000000000074a0074443b3cc03103189d967e1c108e8d50243cb21d519ec6a3f]

/-- Packed 9-bit action table for `Matrix.h6 5` on `Fin 280`. -/
def tblH6i5 : ℕ := packWords 288 [
  0x49a05f6fc7d402070280bf9fefd0d89422ba442495cf46b114281e052d1048c23168a000,
  0x0d0916e7c0194c92aa690f02e0d429e00c5d262ade03d108411e792b9849ab37cb6d7689,
  0x72b1d7a8b4a9b61f10874522f168ac4a27110e89c26b84324134e0610c40e56303c5a640,
  0x2f3757e2c0c0896a68009448e965f0a02a0b41990085b2525db8290f8391a652c98c9e9f,
  0x213d5629e710b4460c4a425aaf356a61bcc05b2111d073a1d8e2703a9cce46e379dc1254,
  0x68b30703a1a8d072371b0c8663b1fb65eee4630a82c205e42c88d757a71882f0c83d1508,
  0x2f922189151a9d4aa65428940a154a91d2eb76bb9d8e873b99deea65b359ed06732992c8,
  0x5619c104e82048f6e161b61ec662917214b9402758ada591acaa4b86a1cfc9b71be16069,
  0x0000000000000000003eb045c416a1a80a5882870fedf1810de46c0118a0c263d264563e]

/-- Fast lookup of `Matrix.h6 i` acting on partition index `p`. -/
def appH6 (i : Fin 6) (p : ℕ) : ℕ :=
  match i with
  | ⟨0, _⟩ => p
  | ⟨1, _⟩ => get9 tblH6i1 p
  | ⟨2, _⟩ => get9 tblH6i2 p
  | ⟨3, _⟩ => get9 tblH6i3 p
  | ⟨4, _⟩ => get9 tblH6i4 p
  | ⟨5, _⟩ => get9 tblH6i5 p

private lemma appH6_eq_actPartFast (i : Fin 6) (p : Fin 280) :
    appH6 i p.val = actPartFast (h6Code i) p.val :=
  app_of_tbl6 h6Code tblH6i1 tblH6i2 tblH6i3 tblH6i4 tblH6i5
    (h6_valid 0).1 (by decide) rfl i p


/-- Fast lookup of `Matrix.fullAct (Matrix.fullStabOfIdx (i6, i4, ih))` on raw indices. -/
def fullActFast (i6 : Fin 6) (i4 : Fin 4) (ih : Fin 6) (a x y : ℕ) : ℕ × ℕ × ℕ :=
  let u := appC6 i6 (appC4 i4 (appH6 ih a))
  let v := appC6 i6 (appC4 i4 (appH6 ih x))
  let w := appC6 i6 (appC4 i4 (appH6 ih y))
  match i6 with
  | ⟨0, _⟩ => (u, v, w)
  | ⟨1, _⟩ => (u, w, v)
  | ⟨2, _⟩ => (v, u, w)
  | ⟨3, _⟩ => (w, u, v)
  | ⟨4, _⟩ => (v, w, u)
  | ⟨5, _⟩ => (w, v, u)

/-- Soundness of `Matrix.fullActFast`: matches `Matrix.fullAct (Matrix.fullStabOfIdx i) s`. -/
theorem fullActFast_eq (i : Fin 6 × Fin 4 × Fin 6) (s : Fin 280 × Fin 280 × Fin 280) :
    let r := fullAct (fullStabOfIdx i) s
    (r.1.val, r.2.1.val, r.2.2.val) = fullActFast i.1 i.2.1 i.2.2 s.1.val s.2.1.val s.2.2.val := by
  rcases i with ⟨i6, i4, ih⟩
  have hpi : fullStabPi (fullStabOfIdx (i6, i4, ih)) = s3Perm i6 := by
    change fullStabPiHom (coset6 i6 * coset4 i4 * h6 ih) = s3Perm i6
    simp only [map_mul]
    change fullStabPi (coset6 i6) * fullStabPi (coset4 i4) * fullStabPi (h6 ih) = s3Perm i6
    simp [fullStabPi_coset6, fullStabPi_coset4, fullStabPi_h6]
  have happ : ∀ p : Fin 280,
      (actPart (fullStabOfIdx (i6, i4, ih)).val p).val = appC6 i6 (appC4 i4 (appH6 ih p.val)) := by
    intro p
    have hmul : (fullStabOfIdx (i6, i4, ih)).val =
        (coset6 i6).val * (coset4 i4).val * (h6 ih).val := rfl
    rw [hmul]
    simp only [actPart_mul]
    rw [coset6_val, coset4_val, h6_val,
      actPart_perm9OfCode_val (coset6_valid i6).1, ← appC6_eq_actPartFast i6,
      actPart_perm9OfCode_val (coset4_valid i4).1, ← appC4_eq_actPartFast i4,
      actPart_perm9OfCode_val (h6_valid ih).1, ← appH6_eq_actPartFast ih]
  have h1 := happ s.1
  have h2 := happ s.2.1
  have h3 := happ s.2.2
  dsimp only [fullAct, fullActFast]
  rw [hpi, permTriple_s3Perm, actTriple_def]
  generalize actPart (fullStabOfIdx (i6, i4, ih)).val s.1 = a at h1 ⊢
  generalize actPart (fullStabOfIdx (i6, i4, ih)).val s.2.1 = b at h2 ⊢
  generalize actPart (fullStabOfIdx (i6, i4, ih)).val s.2.2 = c at h3 ⊢
  generalize appC6 i6 (appC4 i4 (appH6 ih s.1.val)) = u at h1 ⊢
  generalize appC6 i6 (appC4 i4 (appH6 ih s.2.1.val)) = v at h2 ⊢
  generalize appC6 i6 (appC4 i4 (appH6 ih s.2.2.val)) = w at h3 ⊢
  fin_cases i6
  · exact Prod.ext h1 (Prod.ext h2 h3)
  · exact Prod.ext h1 (Prod.ext h3 h2)
  · exact Prod.ext h2 (Prod.ext h1 h3)
  · exact Prod.ext h3 (Prod.ext h1 h2)
  · exact Prod.ext h2 (Prod.ext h3 h1)
  · exact Prod.ext h3 (Prod.ext h2 h1)

end FullStabGroup

end Matrix

