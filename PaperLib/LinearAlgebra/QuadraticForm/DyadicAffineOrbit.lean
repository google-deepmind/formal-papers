module

public import PaperLib.LinearAlgebra.QuadraticForm.DyadicIntercalate

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-!
# Affine `GL₄(𝔽₂)` Orbits of `10`-Element Subsets of `Fin 16`

This module constructs `𝔽₂`-linear and affine transformations on `Fin 16` (`Matrix.dyadicAffineMap`,
`Matrix.isDyadicGL4`), proves bi-affine isotopy invariance of `Matrix.dyadicIntercalateMatrix`
(`Matrix.dyadicIntercalateMatrix_biaffine_isotopic`), and establishes that every `10`-element subset
of `Fin 16` lies in the `Aff₄(𝔽₂)`-orbit of one of three canonical representatives
`Matrix.dyadicTenOrbitRep` (`Matrix.exists_dyadicTenOrbitRep`).

## Main declarations

* `Matrix.dyadicAffineMap`, `Matrix.dyadicAffineMap_zero_input`: `𝔽₂`-affine transformation
  `x ↦ L(x) ^^^ s` on `Fin 16`.
* `Matrix.isDyadicGL4`: Boolean invertibility predicate for `L ∈ GL₄(𝔽₂)`.
* `Matrix.dyadicTenOrbitRep`, `Matrix.dyadicTenOrbitRep_zero`, `Matrix.dyadicTenOrbitRep_one`,
  `Matrix.dyadicTenOrbitRep_two`: the three canonical `Aff₄(𝔽₂)` orbit representatives `R₀, R₁, R₂`
  of `10`-element subsets of `Fin 16`.
* `Matrix.dyadicIntercalateMatrix_biaffine_isotopic`: bi-affine transformations induce isotopies of
  `10 × 10` dyadic intercalate matrices over `Fin 16`.
* `Matrix.exists_dyadicTenOrbitRep`: every `10 × 10` dyadic intercalate matrix over `Fin 16` is
  permutation-isotopic to one whose row coordinates enumerate `Matrix.dyadicTenOrbitRep k`.

## References

* Jun Zhu, *On a Conjecture of D. B. Shapiro*, arXiv:2606.10391 (2026) (source licensed under
  CC0 1.0).
-/

public section

namespace Matrix

section DyadicAffineOrbit

/-! ### Section 1: `GL₄(𝔽₂)` maps, bi-affine isotopies, and hyperplane pigeonhole -/

private lemma xor_four_swap (p q r s : ℕ) : (p ^^^ q) ^^^ (r ^^^ s) = (p ^^^ r) ^^^ (q ^^^ s) := by
  rw [Nat.xor_assoc p q, ← Nat.xor_assoc q r, Nat.xor_comm q r, Nat.xor_assoc r q,
    ← Nat.xor_assoc p r]

private lemma cond_bool_xor (b1 b2 : Bool) (v : ℕ) :
    cond (Bool.xor b1 b2) v 0 = cond b1 v 0 ^^^ cond b2 v 0 := by
  cases b1 <;> cases b2 <;> simp

/-- `𝔽₂`-affine transformation `x ↦ L(x) ^^^ s` on `Fin 16` with column basis images `e0..e3`. -/
@[expose] def dyadicAffineMap (e0 e1 e2 e3 s x : Fin 16) : Fin 16 :=
  let v0 : ℕ := cond (x.val.testBit 0) e0.val 0
  let v1 : ℕ := cond (x.val.testBit 1) e1.val 0
  let v2 : ℕ := cond (x.val.testBit 2) e2.val 0
  let v3 : ℕ := cond (x.val.testBit 3) e3.val 0
  have h0 : v0 < 16 := by dsimp [v0]; cases x.val.testBit 0 <;> simp [e0.isLt]
  have h1 : v1 < 16 := by dsimp [v1]; cases x.val.testBit 1 <;> simp [e1.isLt]
  have h2 : v2 < 16 := by dsimp [v2]; cases x.val.testBit 2 <;> simp [e2.isLt]
  have h3 : v3 < 16 := by dsimp [v3]; cases x.val.testBit 3 <;> simp [e3.isLt]
  ⟨((v0 ^^^ v1) ^^^ (v2 ^^^ v3)) ^^^ s.val,
    Nat.xor_lt_two_pow (n := 4)
      (Nat.xor_lt_two_pow (n := 4)
        (Nat.xor_lt_two_pow (n := 4) h0 h1)
        (Nat.xor_lt_two_pow (n := 4) h2 h3))
      s.isLt⟩

/-- Evaluating `Matrix.dyadicAffineMap` at `0` yields the translation vector `s`. -/
@[simp]
theorem dyadicAffineMap_zero_input (e0 e1 e2 e3 s : Fin 16) :
    dyadicAffineMap e0 e1 e2 e3 s 0 = s := by
  apply Fin.ext
  change ((0 ^^^ 0) ^^^ (0 ^^^ 0)) ^^^ s.val = s.val
  simp

/-- Invertibility predicate testing whether `e0, e1, e2, e3` span `𝔽₂⁴` (`GL₄(𝔽₂)`). -/
@[expose] def isDyadicGL4 (e0 e1 e2 e3 : Fin 16) : Bool :=
  (List.finRange 16).all fun y ↦
    (List.finRange 16).any fun x ↦ dyadicAffineMap e0 e1 e2 e3 0 x == y

private abbrev affEval := dyadicAffineMap

private abbrev isGL4 := isDyadicGL4

private lemma affEval_zero_xor (e0 e1 e2 e3 x y : Fin 16) :
    (affEval e0 e1 e2 e3 0 ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩).val =
      (affEval e0 e1 e2 e3 0 x).val ^^^ (affEval e0 e1 e2 e3 0 y).val := by
  change (((cond ((x.val ^^^ y.val).testBit 0) e0.val 0 ^^^
      cond ((x.val ^^^ y.val).testBit 1) e1.val 0) ^^^
      (cond ((x.val ^^^ y.val).testBit 2) e2.val 0 ^^^
      cond ((x.val ^^^ y.val).testBit 3) e3.val 0)) ^^^ 0) =
    ((((cond (x.val.testBit 0) e0.val 0 ^^^ cond (x.val.testBit 1) e1.val 0) ^^^
      (cond (x.val.testBit 2) e2.val 0 ^^^ cond (x.val.testBit 3) e3.val 0)) ^^^ 0) ^^^
    (((cond (y.val.testBit 0) e0.val 0 ^^^ cond (y.val.testBit 1) e1.val 0) ^^^
      (cond (y.val.testBit 2) e2.val 0 ^^^ cond (y.val.testBit 3) e3.val 0)) ^^^ 0))
  simp only [Nat.xor_zero, Nat.testBit_xor, cond_bool_xor]
  rw [xor_four_swap (cond (x.val.testBit 0) e0.val 0) (cond (y.val.testBit 0) e0.val 0),
    xor_four_swap (cond (x.val.testBit 2) e2.val 0) (cond (y.val.testBit 2) e2.val 0),
    xor_four_swap]

private lemma affEval_val_eq (e0 e1 e2 e3 s x : Fin 16) :
    (affEval e0 e1 e2 e3 s x).val = (affEval e0 e1 e2 e3 0 x).val ^^^ s.val := by
  change _ ^^^ s.val = (_ ^^^ 0) ^^^ s.val
  rw [Nat.xor_zero]

/-- When `Matrix.isDyadicGL4 e0 e1 e2 e3 = true`, `Matrix.dyadicAffineMap` is injective. -/
theorem dyadicAffineMap_injective {e0 e1 e2 e3 : Fin 16}
    (hGL : isDyadicGL4 e0 e1 e2 e3 = true) (s : Fin 16) :
    Function.Injective (dyadicAffineMap e0 e1 e2 e3 s) := by
  have hsurj : Function.Surjective (affEval e0 e1 e2 e3 0) := by
    intro y
    simp only [isDyadicGL4, List.all_eq_true, List.any_eq_true, List.mem_finRange,
      beq_iff_eq, true_and, forall_true_left] at hGL
    exact hGL y
  have hinj0 : Function.Injective (affEval e0 e1 e2 e3 0) :=
    (Finite.surjective_iff_bijective.mp hsurj).1
  intro x y h
  have hv : (affEval e0 e1 e2 e3 s x).val ^^^ s.val =
      (affEval e0 e1 e2 e3 s y).val ^^^ s.val :=
    congrArg (· ^^^ s.val) (congrArg (Fin.val : Fin 16 → ℕ) h)
  rw [affEval_val_eq e0 e1 e2 e3 s x, affEval_val_eq e0 e1 e2 e3 s y,
    Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
    Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hv
  exact hinj0 (Fin.ext hv)

private abbrev affEval_injective := @dyadicAffineMap_injective

private def listNodup16 : List (Fin 16) → Bool
  | [] => true
  | x :: xs => (!xs.any (· == x)) && listNodup16 xs

private lemma listNodup16_nodup : ∀ L : List (Fin 16), listNodup16 L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodup16, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx ↦ h.1 x hx rfl, listNodup16_nodup xs h.2⟩

private def checkAffLists (e0 e1 e2 e3 s : Fin 16) (src dst : List (Fin 16)) : Bool :=
  isGL4 e0 e1 e2 e3 &&
  (src.length == dst.length) &&
  listNodup16 src &&
  listNodup16 dst &&
  src.all (fun x ↦ dst.any (· == affEval e0 e1 e2 e3 s x))

private lemma affImg_eq_toFinset_of_check {e0 e1 e2 e3 s : Fin 16} {src dst : List (Fin 16)}
    (h : checkAffLists e0 e1 e2 e3 s src dst = true) :
    isGL4 e0 e1 e2 e3 = true ∧
      src.toFinset.image (affEval e0 e1 e2 e3 s) = dst.toFinset := by
  simp only [checkAffLists, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.any_eq_true] at h
  rcases h with ⟨⟨⟨⟨hGL, hlen⟩, hnd_s0⟩, hnd_d0⟩, hall⟩
  have hnd_s := listNodup16_nodup src hnd_s0
  have hnd_d := listNodup16_nodup dst hnd_d0
  refine ⟨hGL, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_⟩
  · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hall x (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (hzx ▸ hz)
  · rw [Finset.card_image_of_injective _ (affEval_injective hGL s),
      List.toFinset_card_of_nodup hnd_s, List.toFinset_card_of_nodup hnd_d, hlen]

private def DyadicIsotopic (S T S' T' : Finset (Fin 16)) : Prop :=
  S.card = 10 ∧ T.card = 10 ∧ S'.card = 10 ∧ T'.card = 10 ∧
  ∀ (u v u' v' : Fin 10 → Fin 16),
    Function.Injective u → Function.Injective v →
    Function.Injective u' → Function.Injective v' →
    Finset.univ.image u = S → Finset.univ.image v = T →
    Finset.univ.image u' = S' → Finset.univ.image v' = T' →
    ∃ (p q : Equiv.Perm (Fin 10)) (σ : Equiv.Perm (Fin 16)),
      ∀ i j, dyadicIntercalateMatrix (n := 4) u v i j =
        σ (dyadicIntercalateMatrix (n := 4) u' v' (p i) (q j))

private lemma perm_align_ten {u u' : Fin 10 → Fin 16} (hu : Function.Injective u)
    (himg : Finset.univ.image u = Finset.univ.image u') :
    ∃ p : Equiv.Perm (Fin 10), ∀ i, u' (p i) = u i := by
  have hex : ∀ i, ∃ k, u' k = u i := fun i ↦ by
    have hm : u i ∈ Finset.univ.image u' := himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  let f : Fin 10 → Fin 10 := fun i ↦ (hex i).choose
  have hf_spec : ∀ i, u' (f i) = u i := fun i ↦ (hex i).choose_spec
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    hu ((hf_spec i₁).symm.trans ((congrArg u' h).trans (hf_spec i₂)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), hf_spec⟩

private lemma dyadicIsotopic_refl {S T : Finset (Fin 16)} (hS : S.card = 10) (hT : T.card = 10) :
    DyadicIsotopic S T S T := by
  refine ⟨hS, hT, hS, hT, fun u v u' v' hu hv _ _ huS hvT hu'S hv'T ↦ ?_⟩
  obtain ⟨p, hp⟩ := perm_align_ten hu (huS.trans hu'S.symm)
  obtain ⟨q, hq⟩ := perm_align_ten hv (hvT.trans hv'T.symm)
  refine ⟨p, q, Equiv.refl _, fun i j ↦ Fin.ext ?_⟩
  change (u i).val ^^^ (v j).val = (u' (p i)).val ^^^ (v' (q j)).val
  rw [hp i, hq j]

private lemma dyadicIsotopic_trans {S₁ T₁ S₂ T₂ S₃ T₃ : Finset (Fin 16)}
    (h₁ : DyadicIsotopic S₁ T₁ S₂ T₂) (h₂ : DyadicIsotopic S₂ T₂ S₃ T₃) :
    DyadicIsotopic S₁ T₁ S₃ T₃ := by
  refine ⟨h₁.1, h₁.2.1, h₂.2.2.1, h₂.2.2.2.1,
    fun u₁ v₁ u₃ v₃ hu₁ hv₁ hu₃ hv₃ hu₁S hv₁T hu₃S hv₃T ↦ ?_⟩
  let eS : Fin 10 ≃ S₂ := (Fin.castOrderIso h₁.2.2.1.symm).toEquiv.trans S₂.equivFin.symm
  let eT : Fin 10 ≃ T₂ := (Fin.castOrderIso h₁.2.2.2.1.symm).toEquiv.trans T₂.equivFin.symm
  let u₂ : Fin 10 → Fin 16 := fun i ↦ (eS i).val
  let v₂ : Fin 10 → Fin 16 := fun j ↦ (eT j).val
  have hu₂ : Function.Injective u₂ := Subtype.val_injective.comp eS.injective
  have hv₂ : Function.Injective v₂ := Subtype.val_injective.comp eT.injective
  have hu₂S : Finset.univ.image u₂ = S₂ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact (eS i).property
    · rw [Finset.card_image_of_injective _ hu₂, Finset.card_univ, Fintype.card_fin, h₁.2.2.1]
  have hv₂T : Finset.univ.image v₂ = T₂ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact (eT j).property
    · rw [Finset.card_image_of_injective _ hv₂, Finset.card_univ, Fintype.card_fin, h₁.2.2.2.1]
  obtain ⟨p₁, q₁, σ₁, hM₁⟩ :=
    h₁.2.2.2.2 u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hu₁S hv₁T hu₂S hv₂T
  obtain ⟨p₂, q₂, σ₂, hM₂⟩ :=
    h₂.2.2.2.2 u₂ v₂ u₃ v₃ hu₂ hv₂ hu₃ hv₃ hu₂S hv₂T hu₃S hv₃T
  refine ⟨p₁.trans p₂, q₁.trans q₂, σ₂.trans σ₁, fun i j ↦ ?_⟩
  rw [hM₁ i j, hM₂ (p₁ i) (q₁ j)]
  rfl

private lemma dyadicIsotopic_of_biaffine {S T S' T' : Finset (Fin 16)}
    (hS : S.card = 10) (hT : T.card = 10)
    {e0 e1 e2 e3 sR sC : Fin 16} (hGL : isGL4 e0 e1 e2 e3 = true)
    (hS' : S.image (affEval e0 e1 e2 e3 sR) = S')
    (hT' : T.image (affEval e0 e1 e2 e3 sC) = T') :
    DyadicIsotopic S T S' T' := by
  have hφR := affEval_injective hGL sR
  have hφC := affEval_injective hGL sC
  have hS'_card : S'.card = 10 := by rw [← hS', Finset.card_image_of_injective _ hφR, hS]
  have hT'_card : T'.card = 10 := by rw [← hT', Finset.card_image_of_injective _ hφC, hT]
  refine ⟨hS, hT, hS'_card, hT'_card, fun u v u' v' hu hv _ _ huS hvT hu'S hv'T ↦ ?_⟩
  have hu_img : Finset.univ.image (affEval e0 e1 e2 e3 sR ∘ u) = Finset.univ.image u' := by
    rw [← Finset.image_image, huS, hS', hu'S]
  have hv_img : Finset.univ.image (affEval e0 e1 e2 e3 sC ∘ v) = Finset.univ.image v' := by
    rw [← Finset.image_image, hvT, hT', hv'T]
  obtain ⟨p, hp⟩ := perm_align_ten (hφR.comp hu) hu_img
  obtain ⟨q, hq⟩ := perm_align_ten (hφC.comp hv) hv_img
  let sRC : Fin 16 := ⟨sR.val ^^^ sC.val, Nat.xor_lt_two_pow (n := 4) sR.isLt sC.isLt⟩
  have hψ_inj := affEval_injective hGL sRC
  let ψ : Equiv.Perm (Fin 16) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hψ_inj)
  refine ⟨p, q, ψ.symm, fun i j ↦ ψ.injective ?_⟩
  rw [ψ.apply_symm_apply]
  refine Fin.ext ?_
  have hψ_app : (ψ (dyadicIntercalateMatrix (n := 4) u v i j)).val =
      (affEval e0 e1 e2 e3 sRC (dyadicIntercalateMatrix (n := 4) u v i j)).val := rfl
  rw [hψ_app, affEval_val_eq, dyadicIntercalateMatrix_val, hp i, hq j]
  change (affEval e0 e1 e2 e3 0 ⟨(u i).val ^^^ (v j).val, _⟩).val ^^^ (sR.val ^^^ sC.val) =
    (affEval e0 e1 e2 e3 sR (u i)).val ^^^ (affEval e0 e1 e2 e3 sC (v j)).val
  rw [affEval_zero_xor, affEval_val_eq e0 e1 e2 e3 sR, affEval_val_eq e0 e1 e2 e3 sC, xor_four_swap]

/-- Bi-affine transformations `(L, sR, sC)` induce permutation isotopies on `10 × 10` dyadic
intercalate matrices over `Fin 16`. -/
theorem dyadicIntercalateMatrix_biaffine_isotopic
    {u v u' v' : Fin 10 → Fin 16} (hu : Function.Injective u) (hv : Function.Injective v)
    (hu' : Function.Injective u') (hv' : Function.Injective v')
    {e0 e1 e2 e3 sR sC : Fin 16} (hGL : isDyadicGL4 e0 e1 e2 e3 = true)
    (hR : (Finset.univ.image u).image (dyadicAffineMap e0 e1 e2 e3 sR) = Finset.univ.image u')
    (hC : (Finset.univ.image v).image (dyadicAffineMap e0 e1 e2 e3 sC) = Finset.univ.image v') :
    ∃ (p q : Equiv.Perm (Fin 10)) (σ : Equiv.Perm (Fin 16)),
      ∀ i j, dyadicIntercalateMatrix (n := 4) u v i j =
        σ (dyadicIntercalateMatrix (n := 4) u' v' (p i) (q j)) :=
  (dyadicIsotopic_of_biaffine
    (by rw [Finset.card_image_of_injective _ hu]; decide)
    (by rw [Finset.card_image_of_injective _ hv]; decide)
    hGL hR hC).2.2.2.2 u v u' v' hu hv hu' hv' rfl rfl rfl rfl

private def dot4 (m : ℕ) (x : Fin 16) : Bool :=
  Bool.xor
    (Bool.xor (m.testBit 0 && x.val.testBit 0) (m.testBit 1 && x.val.testBit 1))
    (Bool.xor (m.testBit 2 && x.val.testBit 2) (m.testBit 3 && x.val.testBit 3))

private lemma and_bool_xor (bm b1 b2 : Bool) :
    (bm && Bool.xor b1 b2) = Bool.xor (bm && b1) (bm && b2) := by
  cases bm <;> cases b1 <;> cases b2 <;> rfl

private lemma bool_xor_four_swap (p q r s : Bool) :
    Bool.xor (Bool.xor p q) (Bool.xor r s) = Bool.xor (Bool.xor p r) (Bool.xor q s) := by
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

private lemma dot4_xor (m : ℕ) (x y : Fin 16) :
    dot4 m ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩ =
      Bool.xor (dot4 m x) (dot4 m y) := by
  simp only [dot4, Nat.testBit_xor, and_bool_xor]
  rw [bool_xor_four_swap (m.testBit 0 && x.val.testBit 0),
    bool_xor_four_swap (m.testBit 2 && x.val.testBit 2),
    bool_xor_four_swap]

private lemma card_dot4_true_of_ne_zero (d : Fin 16) (hd : d ≠ 0) :
    ((Finset.univ : Finset (Fin 15)).filter fun m ↦ dot4 (m.val + 1) d = true).card = 8 := by
  revert d hd; decide

private lemma exists_hyperplane_six {S : Finset (Fin 16)} (hS : S.card = 10) :
    ∃ (m : Fin 15) (b : Bool), 6 ≤ (S.filter fun x ↦ dot4 (m.val + 1) x == b).card := by
  by_contra hno
  push Not at hno
  have hc_sum : ∀ m : Fin 15,
      (S.filter fun x ↦ dot4 (m.val + 1) x == false).card +
        (S.filter fun x ↦ dot4 (m.val + 1) x == true).card = 10 := fun m ↦ by
    have hu : (S.filter fun x ↦ dot4 (m.val + 1) x == false) ∪
        (S.filter fun x ↦ dot4 (m.val + 1) x == true) = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; cases dot4 (m.val + 1) x <;> simp
    have hd : Disjoint (S.filter fun x ↦ dot4 (m.val + 1) x == false)
        (S.filter fun x ↦ dot4 (m.val + 1) x == true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
        rw [beq_iff_eq] at h1 h2; rw [h1] at h2; cases h2
    have hcard := (Finset.card_union_of_disjoint hd).symm
    rw [hu, hS] at hcard; exact hcard
  have hc_eq5 : ∀ m : Fin 15,
      (S.filter fun x ↦ dot4 (m.val + 1) x == false).card = 5 ∧
        (S.filter fun x ↦ dot4 (m.val + 1) x == true).card = 5 := fun m ↦ by
    have h0 := hno m false
    have h1 := hno m true
    have hs := hc_sum m
    omega
  let sep : Fin 15 → Fin 16 → Fin 16 → ℕ := fun m x y ↦
    if Bool.xor (dot4 (m.val + 1) x) (dot4 (m.val + 1) y) = true then 1 else 0
  have hsum_xy : ∑ x ∈ S, ∑ y ∈ S, ∑ m : Fin 15, sep m x y = 720 := by
    have hinner : ∀ x ∈ S, ∑ y ∈ S, ∑ m : Fin 15, sep m x y = 72 := fun x hx ↦ by
      rw [← Finset.add_sum_erase S _ hx]
      have hxx : ∑ m : Fin 15, sep m x x = 0 := Finset.sum_eq_zero fun m _ ↦ by simp [sep]
      rw [hxx, zero_add]
      have her : ∀ y ∈ S.erase x, ∑ m : Fin 15, sep m x y = 8 := fun y hy ↦ by
        have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        let d : Fin 16 := ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow (n := 4) x.isLt y.isLt⟩
        have hd0 : d ≠ 0 := fun hd ↦ hne (Fin.ext (by
          have hv : (x.val ^^^ y.val) ^^^ y.val = 0 ^^^ y.val :=
            congrArg (· ^^^ y.val) (congrArg (Fin.val : Fin 16 → ℕ) hd)
          simpa [Nat.xor_assoc] using hv))
        have hsum_f : (∑ m : Fin 15, sep m x y) =
            ((Finset.univ : Finset (Fin 15)).filter fun m ↦ dot4 (m.val + 1) d = true).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp [sep, d]
          rw [dot4_xor]
        rw [hsum_f, card_dot4_true_of_ne_zero d hd0]
      rw [Finset.sum_congr rfl her, Finset.sum_const, Finset.card_erase_of_mem hx, hS]
      rfl
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hS]
    rfl
  have hsum_m : ∑ x ∈ S, ∑ y ∈ S, ∑ m : Fin 15, sep m x y = 750 := by
    conv_lhs =>
      arg 2; ext x
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hm50 : ∀ m ∈ (Finset.univ : Finset (Fin 15)), ∑ x ∈ S, ∑ y ∈ S, sep m x y = 50 :=
      fun m _ ↦ by
        let S₀ := S.filter fun x ↦ dot4 (m.val + 1) x == false
        let S₁ := S.filter fun x ↦ dot4 (m.val + 1) x == true
        have hu : S₀ ∪ S₁ = S := by
          ext x; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
          cases dot4 (m.val + 1) x <;> simp
        have hd : Disjoint S₀ S₁ :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
            rw [beq_iff_eq] at h1 h2; rw [h1] at h2; cases h2
        rw [← hu, Finset.sum_union hd]
        have hs0 : ∀ x ∈ S₀, ∑ y ∈ S₀ ∪ S₁, sep m x y = S₁.card := fun x hx ↦ by
          rw [Finset.sum_union hd]
          have hx0 : dot4 (m.val + 1) x = false := beq_iff_eq.mp (Finset.mem_filter.mp hx).2
          have h00 : ∑ y ∈ S₀, sep m x y = 0 := Finset.sum_eq_zero fun y hy ↦ by
            have hy0 : dot4 (m.val + 1) y = false := beq_iff_eq.mp (Finset.mem_filter.mp hy).2
            simp [sep, hx0, hy0]
          have h01 : ∑ y ∈ S₁, sep m x y = S₁.card := by
            have h1 : ∀ y ∈ S₁, sep m x y = 1 := fun y hy ↦ by
              have hy1 : dot4 (m.val + 1) y = true := beq_iff_eq.mp (Finset.mem_filter.mp hy).2
              simp [sep, hx0, hy1]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
          omega
        have hs1 : ∀ x ∈ S₁, ∑ y ∈ S₀ ∪ S₁, sep m x y = S₀.card := fun x hx ↦ by
          rw [Finset.sum_union hd]
          have hx1 : dot4 (m.val + 1) x = true := beq_iff_eq.mp (Finset.mem_filter.mp hx).2
          have h10 : ∑ y ∈ S₀, sep m x y = S₀.card := by
            have h1 : ∀ y ∈ S₀, sep m x y = 1 := fun y hy ↦ by
              have hy0 : dot4 (m.val + 1) y = false := beq_iff_eq.mp (Finset.mem_filter.mp hy).2
              simp [sep, hx1, hy0]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
          have h11 : ∑ y ∈ S₁, sep m x y = 0 := Finset.sum_eq_zero fun y hy ↦ by
            have hy1 : dot4 (m.val + 1) y = true := beq_iff_eq.mp (Finset.mem_filter.mp hy).2
            simp [sep, hx1, hy1]
          omega
        rw [Finset.sum_congr rfl hs0, Finset.sum_congr rfl hs1, Finset.sum_const,
          Finset.sum_const, smul_eq_mul, smul_eq_mul, (hc_eq5 m).1, (hc_eq5 m).2]
    rw [Finset.sum_congr rfl hm50, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rfl
  omega

/-! ### Section 3: Witness tables and small-domain decoders -/

private def pairs21Arr : Array (Fin 8 × Fin 8) := #[
  (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,3), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5),
  (3,6), (3,7), (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)
]

private def triples35Arr : Array (Fin 8 × Fin 8 × Fin 8) := #[
  (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,2,7), (1,3,4), (1,3,5), (1,3,6), (1,3,7), (1,4,5),
  (1,4,6), (1,4,7), (1,5,6), (1,5,7), (1,6,7), (2,3,4), (2,3,5), (2,3,6), (2,3,7), (2,4,5),
  (2,4,6), (2,4,7), (2,5,6), (2,5,7), (2,6,7), (3,4,5), (3,4,6), (3,4,7), (3,5,6), (3,5,7),
  (3,6,7), (4,5,6), (4,5,7), (4,6,7), (5,6,7)
]


private def hypWitnessArr : Array (ℕ) := #[
  0x4218, 0x4281, 0x4298, 0x4821, 0x4a18, 0x4a81, 0x4a98, 0x8421, 0xc218, 0xc281, 0xc298, 0xc821,
  0xca18, 0xca81, 0xca98
]

private def pair6WitnessArr : Array (ℕ) := #[
  0x68742, 0x48542, 0x28342, 0x8142, 0x28432, 0x8412, 0x8421
]

private def r8WitnessArr : Array (ℕ) := #[
  0x8421, 0x8412, 0x8432, 0x8142, 0x8342, 0x8542, 0x8742
]

private def r7WitnessArr : Array (ℕ) := #[
  0x108421, 0x109421, 0x108241, 0x109241, 0x14c641, 0x14d641, 0x10a421, 0x108214, 0x14c614,
  0x109214, 0x14d614, 0x14c254, 0x108654, 0x109654, 0x14d254, 0x10a241, 0x10a214, 0x14e254,
  0x10a654, 0x14e614, 0x14e641
]

private def r6WitnessArr : Array (ℕ) := #[
  0x4821, 0x102841, 0x102941, 0x146c41, 0x146d41, 0x112941, 0x112841, 0x156d41, 0x156c41, 0x4281,
  0x1464c1, 0x1464d1, 0x1564d1, 0x1564c1, 0x8ca81, 0x142c41, 0x142d41, 0x106841, 0x106941,
  0x1424c1, 0x14421c, 0x208421, 0x20a421, 0x144e1c, 0x14e4c1, 0x1424d1, 0x20c421, 0x1442dc,
  0x144edc, 0x21e421, 0x15f4d1, 0x10a841, 0x11b941, 0x14ec41, 0x15fd41
]

/-! ### Section 4: Decoding witnesses and reducing `A` to `R₀, R₁, R₂` -/

private def f16Mod (w : ℕ) : Fin 16 := ⟨w % 16, Nat.mod_lt _ (by decide)⟩

private def unpackCols (w : ℕ) : Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
  (f16Mod w, f16Mod (w / 16), f16Mod (w / 256), f16Mod (w / 4096))

private def loEmb (x : Fin 8) : Fin 16 := ⟨x.val, by omega⟩

private lemma xor8_lt16 (x : Fin 8) : x.val ^^^ 8 < 16 := by revert x; decide

private def hiEmb (x : Fin 8) : Fin 16 := ⟨x.val ^^^ 8, xor8_lt16 x⟩

private lemma loEmb_inj : Function.Injective loEmb :=
  fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) h)

private lemma hiEmb_inj : Function.Injective hiEmb := by decide

private lemma xor8_lt8_of_ge8 (z : Fin 16) (hz : ¬ z.val < 8) : z.val ^^^ 8 < 8 := by
  revert z hz; decide

private lemma hiEmb_xor8_eq (z : Fin 16) (hz : ¬ z.val < 8) :
    hiEmb ⟨z.val ^^^ 8, xor8_lt8_of_ge8 z hz⟩ = z := by
  revert z hz; decide

private lemma ge8_hiEmb (y : Fin 8) : 8 ≤ (hiEmb y).val := by revert y; decide

private def loSet (S : Finset (Fin 16)) : Finset (Fin 8) :=
  Finset.univ.filter fun x : Fin 8 ↦ loEmb x ∈ S

private def hiSet (S : Finset (Fin 16)) : Finset (Fin 8) :=
  Finset.univ.filter fun x : Fin 8 ↦ hiEmb x ∈ S

private lemma eq_lo_union_hi (S : Finset (Fin 16)) :
    S = (loSet S).image loEmb ∪ (hiSet S).image hiEmb := by
  ext z
  simp only [Finset.mem_union, Finset.mem_image, loSet, hiSet, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro hz
    by_cases hz8 : z.val < 8
    · exact Or.inl ⟨⟨z.val, hz8⟩, hz, rfl⟩
    · exact Or.inr ⟨⟨z.val ^^^ 8, xor8_lt8_of_ge8 z hz8⟩,
        (hiEmb_xor8_eq z hz8).symm ▸ hz, hiEmb_xor8_eq z hz8⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx

private lemma card_lo_add_hi (S : Finset (Fin 16)) :
    (loSet S).card + (hiSet S).card = S.card := by
  have hd : Disjoint ((loSet S).image loEmb) ((hiSet S).image hiEmb) := by
    refine Finset.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, _, hy⟩
    have hlt : (loEmb x).val < 8 := x.isLt
    have hge : 8 ≤ (hiEmb y).val := ge8_hiEmb y
    rw [← hy] at hlt; omega
  have hc := Finset.card_union_of_disjoint hd
  rw [← eq_lo_union_hi S, Finset.card_image_of_injective _ loEmb_inj,
    Finset.card_image_of_injective _ hiEmb_inj] at hc
  exact hc.symm

private lemma lo_hi_toFinset (L₀ L₁ : List (Fin 8)) :
    (L₀.map loEmb ++ L₁.map hiEmb).toFinset =
      L₀.toFinset.image loEmb ∪ L₁.toFinset.image hiEmb := by
  ext z; simp [List.mem_map]

private def sortedList8 (U : Finset (Fin 8)) : List (Fin 8) :=
  (List.finRange 8).filter (· ∈ U)

private lemma mem_sortedList8 {U : Finset (Fin 8)} {x : Fin 8} :
    x ∈ sortedList8 U ↔ x ∈ U := by
  simp [sortedList8, List.mem_finRange]

private lemma sortedList8_toFinset (U : Finset (Fin 8)) : (sortedList8 U).toFinset = U := by
  ext x; simp [mem_sortedList8]

private lemma sortedList8_length (U : Finset (Fin 8)) : (sortedList8 U).length = U.card := by
  have hnd : (sortedList8 U).Nodup := (List.nodup_finRange 8).filter _
  calc (sortedList8 U).length = (sortedList8 U).toFinset.card :=
        (List.toFinset_card_of_nodup hnd).symm
    _ = U.card := by rw [sortedList8_toFinset]

private lemma pairwise_filter_lt (p : Fin 8 → Bool) :
    ∀ l : List (Fin 8), l.Pairwise (· < ·) → (l.filter p).Pairwise (· < ·)
  | [], _ => .nil
  | a :: l, h => by
    rcases List.pairwise_cons.mp h with ⟨ha, hl⟩
    simp only [List.filter_cons]
    split_ifs
    · exact List.pairwise_cons.mpr ⟨fun b hb ↦ ha b (List.mem_of_mem_filter hb),
        pairwise_filter_lt p l hl⟩
    · exact pairwise_filter_lt p l hl

private lemma sortedList8_pairwise (U : Finset (Fin 8)) : (sortedList8 U).Pairwise (· < ·) := by
  have hfr : (List.finRange 8).Pairwise (· < ·) := by decide
  exact pairwise_filter_lt _ _ hfr

private def findPair21 (u v : Fin 8) : Fin 21 :=
  ((List.finRange 21).find? fun t ↦ pairs21Arr.getD t.val (0, 0) == (u, v)).getD 0

private lemma pairs21_find (u v : Fin 8) (hu : 0 < u.val) (huv : u < v) :
    pairs21Arr.getD (findPair21 u v).val (0, 0) = (u, v) := by
  revert u v hu huv; decide

private def findTriple35 (u v w : Fin 8) : Fin 35 :=
  ((List.finRange 35).find? fun t ↦ triples35Arr.getD t.val (0, 0, 0) == (u, v, w)).getD 0

private lemma triples35_find (u v w : Fin 8) (hu : 0 < u.val) (huv : u < v) (hvw : v < w) :
    triples35Arr.getD (findTriple35 u v w).val (0, 0, 0) = (u, v, w) := by
  fin_cases u <;> first | exact absurd hu (by decide) | (revert v w huv hvw; decide)

/-- The three canonical `Aff₄(𝔽₂)` orbit representatives of `10`-element subsets of `Fin 16`. -/
@[expose] def dyadicTenOrbitRep : Fin 3 → List (Fin 16)
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  | 1 => [0, 1, 2, 3, 4, 5, 6, 8, 9, 10]
  | 2 => [0, 1, 2, 3, 4, 5, 8, 10, 12, 15]

/-- Explicit value of `Matrix.dyadicTenOrbitRep 0`. -/
@[simp]
theorem dyadicTenOrbitRep_zero : dyadicTenOrbitRep 0 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := rfl

/-- Explicit value of `Matrix.dyadicTenOrbitRep 1`. -/
@[simp]
theorem dyadicTenOrbitRep_one : dyadicTenOrbitRep 1 = [0, 1, 2, 3, 4, 5, 6, 8, 9, 10] := rfl

/-- Explicit value of `Matrix.dyadicTenOrbitRep 2`. -/
@[simp]
theorem dyadicTenOrbitRep_two : dyadicTenOrbitRep 2 = [0, 1, 2, 3, 4, 5, 8, 10, 12, 15] := rfl

private abbrev RList := dyadicTenOrbitRep

private lemma hypWitness_gl4 (m : Fin 15) :
    let (e0, e1, e2, e3) := unpackCols (hypWitnessArr.getD m.val 0)
    isGL4 e0 e1 e2 e3 = true := by
  revert m; decide

private lemma hypWitness_lt8 (m : Fin 15) (b : Bool) (x : Fin 16) :
    let (e0, e1, e2, e3) := unpackCols (hypWitnessArr.getD m.val 0)
    ((affEval e0 e1 e2 e3 (if b then 8 else 0) x).val < 8) ↔ dot4 (m.val + 1) x = b := by
  cases b <;> (revert m x; decide)

private lemma reduce_to_six_lo {S T : Finset (Fin 16)} (hS : S.card = 10) (hT : T.card = 10) :
    ∃ S₁ T₁ : Finset (Fin 16), DyadicIsotopic S T S₁ T₁ ∧ 6 ≤ (loSet S₁).card := by
  obtain ⟨m, b, hb6⟩ := exists_hyperplane_six hS
  let w := hypWitnessArr.getD m.val 0
  rcases h_unp : unpackCols w with ⟨e0, e1, e2, e3⟩
  have hGL : isGL4 e0 e1 e2 e3 = true := by
    have h := hypWitness_gl4 m; dsimp only at h; rwa [h_unp] at h
  let sR : Fin 16 := if b then 8 else 0
  let S₁ := S.image (affEval e0 e1 e2 e3 sR)
  let T₁ := T.image (affEval e0 e1 e2 e3 0)
  refine ⟨S₁, T₁, dyadicIsotopic_of_biaffine hS hT hGL (sR := sR) (sC := 0) rfl rfl, ?_⟩
  have hφ := affEval_injective hGL sR
  have hlt_b : ∀ x : Fin 16, dot4 (m.val + 1) x = b → (affEval e0 e1 e2 e3 sR x).val < 8 :=
    fun x hxb ↦ by
      have h := hypWitness_lt8 m b x; dsimp only at h; rw [h_unp] at h; exact h.mpr hxb
  have hsub : (S.filter fun x ↦ dot4 (m.val + 1) x == b).image
      (fun x ↦ ⟨(affEval e0 e1 e2 e3 sR x).val % 8, Nat.mod_lt _ (by decide)⟩) ⊆ loSet S₁ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxS, hxb⟩
    have hlt8 := hlt_b x (beq_iff_eq.mp hxb)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hlo : loEmb ⟨(affEval e0 e1 e2 e3 sR x).val % 8, Nat.mod_lt _ (by decide)⟩ =
        affEval e0 e1 e2 e3 sR x := Fin.ext (Nat.mod_eq_of_lt hlt8)
    rw [hlo]
    exact Finset.mem_image_of_mem _ hxS
  have hinj_on : Set.InjOn (fun x ↦ (⟨(affEval e0 e1 e2 e3 sR x).val % 8,
      Nat.mod_lt _ (by decide)⟩ : Fin 8)) (S.filter fun x ↦ dot4 (m.val + 1) x == b) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hv := congrArg (Fin.val : Fin 8 → ℕ) heq
    dsimp only at hv
    rw [Nat.mod_eq_of_lt (hlt_b x₁ (beq_iff_eq.mp (Finset.mem_filter.mp hx₁).2)),
      Nat.mod_eq_of_lt (hlt_b x₂ (beq_iff_eq.mp (Finset.mem_filter.mp hx₂).2))] at hv
    exact hφ (Fin.ext hv)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj_on] at hle
  omega

private def checkPreserveLo (e0 e1 e2 e3 s : Fin 16) : Bool :=
  isGL4 e0 e1 e2 e3 &&
  (List.finRange 16).all fun z ↦ ((affEval e0 e1 e2 e3 s z).val < 8) == (z.val < 8)

private lemma loSet_image_of_preserveLo {e0 e1 e2 e3 s : Fin 16}
    (hp : checkPreserveLo e0 e1 e2 e3 s = true) (S : Finset (Fin 16)) :
    loSet (S.image (affEval e0 e1 e2 e3 s)) =
      (loSet S).image fun x ↦ ⟨(affEval e0 e1 e2 e3 s (loEmb x)).val, by
        simp only [checkPreserveLo, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
        exact of_decide_eq_true ((hp.2 (loEmb x) (List.mem_finRange _)).trans
          (decide_eq_true x.isLt))⟩ := by
  simp only [checkPreserveLo, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hp
  ext y
  simp only [loSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨z, hzS, hzy⟩
    have hz_lt : z.val < 8 := by
      have h1 := hp.2 z (List.mem_finRange z)
      rw [hzy] at h1
      exact of_decide_eq_true (h1.symm.trans (decide_eq_true y.isLt))
    refine ⟨⟨z.val, hz_lt⟩, hzS, Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) hzy)⟩
  · rintro ⟨x, hxS, rfl⟩
    exact ⟨loEmb x, hxS, rfl⟩

private lemma pair6Witness_ok (w : Fin 7) :
    let code := pair6WitnessArr.getD w.val 0
    let (e0, e1, e2, e3) := unpackCols code
    let s := f16Mod (code / 65536)
    checkPreserveLo e0 e1 e2 e3 s &&
      (affEval e0 e1 e2 e3 s 7 == 7) &&
      (affEval e0 e1 e2 e3 s ⟨w.val, by omega⟩ == 6) := by
  revert w; decide

private lemma shift_lo_preserve (c : Fin 8) : checkPreserveLo 1 2 4 8 (loEmb c) = true := by
  revert c; decide

private lemma gl4_id_true : isGL4 1 2 4 8 = true := by decide

private lemma xor7_lt8 (x : Fin 8) : x.val ^^^ 7 < 8 := by revert x; decide

private lemma affEval_shift7_eq7 (z x : Fin 8)
    (h : (affEval 1 2 4 8 (loEmb ⟨x.val ^^^ 7, xor7_lt8 x⟩) (loEmb z)).val = 7) : z = x := by
  revert z x h; decide

private lemma affEval_shift_eq_xor (z y sh : Fin 8)
    (h : (affEval 1 2 4 8 (loEmb sh) (loEmb z)).val = y.val ^^^ sh.val) : z = y := by
  have hid : ∀ w : Fin 16, affEval 1 2 4 8 0 w = w := by decide
  rw [affEval_val_eq, hid (loEmb z)] at h
  change z.val ^^^ sh.val = y.val ^^^ sh.val at h
  have hv := congrArg (· ^^^ sh.val) h
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero,
    Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hv
  exact Fin.ext hv

private lemma xor7_lt7_of_lt (x y : Fin 8) (hxy : x < y) :
    y.val ^^^ (x.val ^^^ 7) < 7 := by
  revert x y hxy; decide

private lemma mem_07_all (z : Fin 8) : z ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).toFinset := by
  revert z; decide

private lemma mem_06_of_ne7 (z : Fin 8) (h : z ≠ 7) :
    z ∈ ([0, 1, 2, 3, 4, 5, 6] : List (Fin 8)).toFinset := by
  revert z h; decide

private lemma mem_05_of_ne67 (z : Fin 8) (h7 : z ≠ 7) (h6 : z ≠ 6) :
    z ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 8)).toFinset := by
  revert z h7 h6; decide

private lemma normalize_lo_prefix {S₁ T₁ : Finset (Fin 16)}
    (hS₁ : S₁.card = 10) (hT₁ : T₁.card = 10) (h6 : 6 ≤ (loSet S₁).card) :
    ∃ S₂ T₂ : Finset (Fin 16), DyadicIsotopic S₁ T₁ S₂ T₂ ∧
      (loSet S₂ = ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).toFinset ∨
       loSet S₂ = ([0, 1, 2, 3, 4, 5, 6] : List (Fin 8)).toFinset ∨
       loSet S₂ = ([0, 1, 2, 3, 4, 5] : List (Fin 8)).toFinset) := by
  let K : Finset (Fin 8) := Finset.univ \ loSet S₁
  have hK_sum : K.card + (loSet S₁).card = 8 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (loSet S₁))
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hlen := sortedList8_length K
  have hpw := sortedList8_pairwise K
  rcases hL : sortedList8 K with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · refine ⟨S₁, T₁, dyadicIsotopic_refl hS₁ hT₁, Or.inl ?_⟩
    have hK0 : K = ∅ := by rw [← sortedList8_toFinset K, hL]; rfl
    ext z
    have hm : z ∉ K := by rw [hK0]; simp
    have hm' : z ∈ loSet S₁ := by
      simp only [K, Finset.mem_sdiff, Finset.mem_univ, true_and] at hm; tauto
    exact ⟨fun _ ↦ mem_07_all z, fun _ ↦ hm'⟩
  · let sh : Fin 8 := ⟨x.val ^^^ 7, xor7_lt8 x⟩
    have hp := shift_lo_preserve sh
    let S₂ := S₁.image (affEval 1 2 4 8 (loEmb sh))
    let T₂ := T₁.image (affEval 1 2 4 8 0)
    refine ⟨S₂, T₂,
      dyadicIsotopic_of_biaffine hS₁ hT₁ gl4_id_true (sR := loEmb sh) (sC := 0) rfl rfl,
      Or.inr (Or.inl ?_)⟩
    have hK_eq : K = {x} := by rw [← sortedList8_toFinset K, hL]; rfl
    have h7_not : (7 : Fin 8) ∉ loSet S₂ := by
      rw [loSet_image_of_preserveLo hp S₁, Finset.mem_image]
      rintro ⟨z, hz, hz7⟩
      have hzx := affEval_shift7_eq7 z x (congrArg (Fin.val : Fin 8 → ℕ) hz7)
      have hxK : x ∈ K := by rw [hK_eq]; simp
      exact (Finset.mem_sdiff.mp hxK).2 (hzx ▸ hz)
    have hsub : loSet S₂ ⊆ ([0, 1, 2, 3, 4, 5, 6] : List (Fin 8)).toFinset :=
      fun z hz ↦ mem_06_of_ne7 z (fun h ↦ h7_not (h ▸ hz))
    have hcard7 : (loSet S₂).card = 7 := by
      rw [loSet_image_of_preserveLo hp S₁, Finset.card_image_of_injective]
      · rw [hL] at hlen; dsimp at hlen; omega
      · intro a b hab
        exact loEmb_inj (affEval_injective gl4_id_true (loEmb sh)
          (Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) hab)))
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard7]; decide)
  · have hxy : x < y := (List.pairwise_cons.mp (hL ▸ hpw)).1 y (by simp)
    have hK_eq : K = {x, y} := by rw [← sortedList8_toFinset K, hL]; ext z; simp
    let sh : Fin 8 := ⟨x.val ^^^ 7, xor7_lt8 x⟩
    have hp1 := shift_lo_preserve sh
    let S' := S₁.image (affEval 1 2 4 8 (loEmb sh))
    let T' := T₁.image (affEval 1 2 4 8 0)
    have hiso1 := dyadicIsotopic_of_biaffine hS₁ hT₁ gl4_id_true
      (sR := loEmb sh) (sC := 0) (S' := S') (T' := T') rfl rfl
    let w' : Fin 8 := ⟨y.val ^^^ sh.val, Nat.xor_lt_two_pow (n := 3) y.isLt sh.isLt⟩
    have hw'_lt7 : w'.val < 7 := xor7_lt7_of_lt x y hxy
    let code := pair6WitnessArr.getD w'.val 0
    rcases h_unp : unpackCols code with ⟨e0, e1, e2, e3⟩
    let s2 := f16Mod (code / 65536)
    have hok := pair6Witness_ok ⟨w'.val, hw'_lt7⟩
    dsimp only at hok; rw [h_unp] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨hp2, h7_fix⟩, hw_6⟩
    have hGL2 : isGL4 e0 e1 e2 e3 = true := by
      simp only [checkPreserveLo, Bool.and_eq_true] at hp2; exact hp2.1
    let S₂ := S'.image (affEval e0 e1 e2 e3 s2)
    let T₂ := T'.image (affEval e0 e1 e2 e3 0)
    have hiso2 := dyadicIsotopic_of_biaffine hiso1.2.2.1 hiso1.2.2.2.1 hGL2
      (sR := s2) (sC := 0) (S' := S₂) (T' := T₂) rfl rfl
    refine ⟨S₂, T₂, dyadicIsotopic_trans hiso1 hiso2, Or.inr (Or.inr ?_)⟩
    have hx_not : x ∉ loSet S₁ := fun hx ↦ (Finset.mem_sdiff.mp (hK_eq ▸ by simp : x ∈ K)).2 hx
    have hy_not : y ∉ loSet S₁ := fun hy ↦ (Finset.mem_sdiff.mp (hK_eq ▸ by simp : y ∈ K)).2 hy
    have h7_not' : (7 : Fin 8) ∉ loSet S' := by
      rw [loSet_image_of_preserveLo hp1 S₁, Finset.mem_image]
      rintro ⟨z, hz, hz7⟩
      exact hx_not ((affEval_shift7_eq7 z x (congrArg (Fin.val : Fin 8 → ℕ) hz7)) ▸ hz)
    have hw_not' : w' ∉ loSet S' := by
      rw [loSet_image_of_preserveLo hp1 S₁, Finset.mem_image]
      rintro ⟨z, hz, hzw⟩
      exact hy_not ((affEval_shift_eq_xor z y sh (congrArg (Fin.val : Fin 8 → ℕ) hzw)) ▸ hz)
    have h7_not2 : (7 : Fin 8) ∉ loSet S₂ := by
      rw [loSet_image_of_preserveLo hp2 S', Finset.mem_image]
      rintro ⟨z, hz, hz7⟩
      have hz_eq7 : z = 7 := by
        have heq : affEval e0 e1 e2 e3 s2 (loEmb z) = affEval e0 e1 e2 e3 s2 7 :=
          Fin.ext ((congrArg (Fin.val : Fin 8 → ℕ) hz7).trans
            (congrArg (Fin.val : Fin 16 → ℕ) h7_fix).symm)
        exact Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) (affEval_injective hGL2 s2 heq))
      exact h7_not' (hz_eq7 ▸ hz)
    have h6_not2 : (6 : Fin 8) ∉ loSet S₂ := by
      rw [loSet_image_of_preserveLo hp2 S', Finset.mem_image]
      rintro ⟨z, hz, hz6⟩
      have hz_eqw : z = w' := by
        have heq : affEval e0 e1 e2 e3 s2 (loEmb z) = affEval e0 e1 e2 e3 s2 (loEmb w') :=
          Fin.ext ((congrArg (Fin.val : Fin 8 → ℕ) hz6).trans
            (congrArg (Fin.val : Fin 16 → ℕ) hw_6).symm)
        exact loEmb_inj (affEval_injective hGL2 s2 heq)
      exact hw_not' (hz_eqw ▸ hz)
    have hsub : loSet S₂ ⊆ ([0, 1, 2, 3, 4, 5] : List (Fin 8)).toFinset :=
      fun z hz ↦ mem_05_of_ne67 z (fun h ↦ h7_not2 (h ▸ hz)) (fun h ↦ h6_not2 (h ▸ hz))
    have hcard6 : (loSet S₂).card = 6 := by
      rw [loSet_image_of_preserveLo hp2 S', Finset.card_image_of_injective,
        loSet_image_of_preserveLo hp1 S₁, Finset.card_image_of_injective]
      · rw [hL] at hlen; dsimp at hlen; omega
      · intro a b hab
        exact loEmb_inj (affEval_injective gl4_id_true (loEmb sh)
          (Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) hab)))
      · intro a b hab
        exact loEmb_inj (affEval_injective hGL2 s2 (Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) hab)))
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard6]; decide)
  · rw [hL] at hlen; dsimp at hlen; omega

private lemma shear_props (a : Fin 8) :
    isGL4 1 2 4 (hiEmb a) = true ∧
      (∀ x : Fin 8, affEval 1 2 4 (hiEmb a) 0 (loEmb x) = loEmb x) ∧
      (∀ x : Fin 8, affEval 1 2 4 (hiEmb a) 0 (hiEmb x) =
        hiEmb ⟨x.val ^^^ a.val, Nat.xor_lt_two_pow (n := 3) x.isLt a.isLt⟩) := by
  fin_cases a <;> decide

private lemma r8Witness_ok (t : Fin 7) :
    let code := r8WitnessArr.getD t.val 0
    let (e0, e1, e2, e3) := unpackCols code
    let s := f16Mod (code / 65536)
    let k : Fin 3 := ⟨(code / 1048576) % 3, Nat.mod_lt _ (by decide)⟩
    let src := ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map loEmb ++
      ([0, ⟨t.val + 1, by omega⟩] : List (Fin 8)).map hiEmb
    checkAffLists e0 e1 e2 e3 s src (RList k) = true := by
  revert t; decide

private def checkR7Witness (t : Fin 21) : Bool :=
  let code := r7WitnessArr.getD t.val 0
  let (e0, e1, e2, e3) := unpackCols code
  let s := f16Mod (code / 65536)
  let k : Fin 3 := ⟨(code / 1048576) % 3, Nat.mod_lt _ (by decide)⟩
  let p := pairs21Arr.getD t.val (0, 0)
  let src := ([0, 1, 2, 3, 4, 5, 6] : List (Fin 8)).map loEmb ++ [0, p.1, p.2].map hiEmb
  checkAffLists e0 e1 e2 e3 s src (RList k)

private lemma r7Witness_ok (t : Fin 21) : checkR7Witness t = true := by
  revert t; decide

private def checkR6Witness (t : Fin 35) : Bool :=
  let code := r6WitnessArr.getD t.val 0
  let (e0, e1, e2, e3) := unpackCols code
  let s := f16Mod (code / 65536)
  let k : Fin 3 := ⟨(code / 1048576) % 3, Nat.mod_lt _ (by decide)⟩
  let p := triples35Arr.getD t.val (0, 0, 0)
  let src := ([0, 1, 2, 3, 4, 5] : List (Fin 8)).map loEmb ++ [0, p.1, p.2.1, p.2.2].map hiEmb
  checkAffLists e0 e1 e2 e3 s src (RList k)

private lemma r6Witness_ok (t : Fin 35) : checkR6Witness t = true := by
  revert t; decide

private lemma reduce_A_to_Rk {S T : Finset (Fin 16)} (hS : S.card = 10) (hT : T.card = 10) :
    ∃ (k : Fin 3) (T₄ : Finset (Fin 16)), DyadicIsotopic S T (RList k).toFinset T₄ := by
  obtain ⟨S₁, T₁, hiso1, h6⟩ := reduce_to_six_lo hS hT
  obtain ⟨S₂, T₂, hiso2, hlo_cases⟩ := normalize_lo_prefix hiso1.2.2.1 hiso1.2.2.2.1 h6
  have hiso12 := dyadicIsotopic_trans hiso1 hiso2
  have hS₂ := hiso12.2.2.1
  have hT₂ := hiso12.2.2.2.1
  have hhi_pos : 0 < (hiSet S₂).card := by
    have hsum := card_lo_add_hi S₂
    have hlo_le8 : (loSet S₂).card ≤ 8 := le_trans (Finset.card_le_univ _) (by decide)
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hhi_pos
  obtain ⟨hGL_sh, hlo_sh, hhi_sh⟩ := shear_props a
  let S₃ := S₂.image (affEval 1 2 4 (hiEmb a) 0)
  let T₃ := T₂.image (affEval 1 2 4 (hiEmb a) 0)
  have hiso3 := dyadicIsotopic_of_biaffine hS₂ hT₂ hGL_sh
    (sR := 0) (sC := 0) (S' := S₃) (T' := T₃) rfl rfl
  have hiso13 := dyadicIsotopic_trans hiso12 hiso3
  have hlo_S₃ : loSet S₃ = loSet S₂ := by
    ext x
    simp only [loSet, Finset.mem_filter, Finset.mem_univ, true_and, S₃, Finset.mem_image]
    constructor
    · rintro ⟨z, hz, hzx⟩
      rw [← hlo_sh x] at hzx
      exact (affEval_injective hGL_sh 0 hzx) ▸ hz
    · intro hx
      exact ⟨loEmb x, hx, hlo_sh x⟩
  have h0_hi : (0 : Fin 8) ∈ hiSet S₃ := by
    simp only [hiSet, Finset.mem_filter, Finset.mem_univ, true_and, S₃, Finset.mem_image]
    refine ⟨hiEmb a, (Finset.mem_filter.mp ha).2, ?_⟩
    rw [hhi_sh a]
    congr 1; ext; exact Nat.xor_self a.val
  let U' := (hiSet S₃).erase 0
  have hhi_eq : hiSet S₃ = insert 0 U' := (Finset.insert_erase h0_hi).symm
  have hU'_0 : ∀ u ∈ U', 0 < u.val := fun u hu ↦
    Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h0)
  have hlen_U := sortedList8_length U'
  have hpw_U := sortedList8_pairwise U'
  have hsum₃ := card_lo_add_hi S₃
  rw [hiso13.2.2.1, hlo_S₃] at hsum₃
  have hU'_card : U'.card + 1 = (hiSet S₃).card := Finset.card_erase_add_one h0_hi
  rcases hlo_cases with h8 | h7 | h6'
  · have hlo8 : (loSet S₂).card = 8 := by rw [h8]; decide
    have hc1 : (sortedList8 U').length = 1 := by omega
    rcases hLU : sortedList8 U' with _ | ⟨u, _ | _⟩ <;> (rw [hLU] at hc1; cases hc1)
    have hu_mem : u ∈ U' := mem_sortedList8.mp (by rw [hLU]; simp)
    have hu_pos : 0 < u.val := hU'_0 u hu_mem
    let t : Fin 7 := ⟨u.val - 1, by omega⟩
    have hut : (⟨t.val + 1, by omega⟩ : Fin 8) = u := Fin.ext (by dsimp [t]; omega)
    have hhi_L : hiSet S₃ = ([0, ⟨t.val + 1, by omega⟩] : List (Fin 8)).toFinset := by
      rw [hhi_eq, hut, ← sortedList8_toFinset U', hLU]; ext z; simp
    have hS₃_eq : S₃ = (([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map loEmb ++
        ([0, ⟨t.val + 1, by omega⟩] : List (Fin 8)).map hiEmb).toFinset := by
      rw [eq_lo_union_hi S₃, hlo_S₃, h8, hhi_L, lo_hi_toFinset]
    let code := r8WitnessArr.getD t.val 0
    rcases h_unp : unpackCols code with ⟨e0, e1, e2, e3⟩
    let s := f16Mod (code / 65536)
    let k : Fin 3 := ⟨(code / 1048576) % 3, Nat.mod_lt _ (by decide)⟩
    have hok := r8Witness_ok t; dsimp only at hok; rw [h_unp] at hok
    obtain ⟨hGL, himg⟩ := affImg_eq_toFinset_of_check hok
    rw [← hS₃_eq] at himg
    exact ⟨k, T₃.image (affEval e0 e1 e2 e3 0), dyadicIsotopic_trans hiso13
      (dyadicIsotopic_of_biaffine hiso13.2.2.1 hiso13.2.2.2.1 hGL
        (sR := s) (sC := 0) himg rfl)⟩
  · have hlo7 : (loSet S₂).card = 7 := by rw [h7]; decide
    have hc2 : (sortedList8 U').length = 2 := by omega
    rcases hLU : sortedList8 U' with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> (rw [hLU] at hc2; cases hc2)
    have huv : u < v := (List.pairwise_cons.mp (hLU ▸ hpw_U)).1 v (by simp)
    have hu_pos : 0 < u.val := hU'_0 u (mem_sortedList8.mp (by rw [hLU]; simp))
    let t := findPair21 u v
    have hpt : pairs21Arr.getD t.val (0, 0) = (u, v) := pairs21_find u v hu_pos huv
    have hhi_L : hiSet S₃ = ([0, u, v] : List (Fin 8)).toFinset := by
      rw [hhi_eq, ← sortedList8_toFinset U', hLU]; ext z; simp
    have hS₃_eq : S₃ = (([0, 1, 2, 3, 4, 5, 6] : List (Fin 8)).map loEmb ++
        [0, u, v].map hiEmb).toFinset := by
      rw [eq_lo_union_hi S₃, hlo_S₃, h7, hhi_L, lo_hi_toFinset]
    let code := r7WitnessArr.getD t.val 0
    rcases h_unp : unpackCols code with ⟨e0, e1, e2, e3⟩
    let s := f16Mod (code / 65536)
    let k : Fin 3 := ⟨(code / 1048576) % 3, Nat.mod_lt _ (by decide)⟩
    have hok := r7Witness_ok t; simp only [checkR7Witness] at hok; rw [h_unp, hpt] at hok
    obtain ⟨hGL, himg⟩ := affImg_eq_toFinset_of_check hok
    rw [← hS₃_eq] at himg
    exact ⟨k, T₃.image (affEval e0 e1 e2 e3 0), dyadicIsotopic_trans hiso13
      (dyadicIsotopic_of_biaffine hiso13.2.2.1 hiso13.2.2.2.1 hGL
        (sR := s) (sC := 0) himg rfl)⟩
  · have hlo6 : (loSet S₂).card = 6 := by rw [h6']; decide
    have hc3 : (sortedList8 U').length = 3 := by omega
    rcases hLU : sortedList8 U' with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | _⟩⟩⟩ <;>
      (rw [hLU] at hc3; cases hc3)
    have hpw1 := List.pairwise_cons.mp (hLU ▸ hpw_U)
    have huv : u < v := hpw1.1 v (by simp)
    have hvw : v < w := (List.pairwise_cons.mp hpw1.2).1 w (by simp)
    have hu_pos : 0 < u.val := hU'_0 u (mem_sortedList8.mp (by rw [hLU]; simp))
    let t := findTriple35 u v w
    have hpt : triples35Arr.getD t.val (0, 0, 0) = (u, v, w) := triples35_find u v w hu_pos huv hvw
    have hhi_L : hiSet S₃ = ([0, u, v, w] : List (Fin 8)).toFinset := by
      rw [hhi_eq, ← sortedList8_toFinset U', hLU]; ext z; simp
    have hS₃_eq : S₃ = (([0, 1, 2, 3, 4, 5] : List (Fin 8)).map loEmb ++
        [0, u, v, w].map hiEmb).toFinset := by
      rw [eq_lo_union_hi S₃, hlo_S₃, h6', hhi_L, lo_hi_toFinset]
    let code := r6WitnessArr.getD t.val 0
    rcases h_unp : unpackCols code with ⟨e0, e1, e2, e3⟩
    let s := f16Mod (code / 65536)
    let k : Fin 3 := ⟨(code / 1048576) % 3, Nat.mod_lt _ (by decide)⟩
    have hok := r6Witness_ok t; simp only [checkR6Witness] at hok; rw [h_unp, hpt] at hok
    obtain ⟨hGL, himg⟩ := affImg_eq_toFinset_of_check hok
    rw [← hS₃_eq] at himg
    exact ⟨k, T₃.image (affEval e0 e1 e2 e3 0), dyadicIsotopic_trans hiso13
      (dyadicIsotopic_of_biaffine hiso13.2.2.1 hiso13.2.2.2.1 hGL
        (sR := s) (sC := 0) himg rfl)⟩

/-- Every `10 × 10` dyadic intercalate matrix over `Fin 16` is permutation-isotopic to one whose
row coordinate image equals `(Matrix.dyadicTenOrbitRep k).toFinset` for some `k : Fin 3`. -/
theorem exists_dyadicTenOrbitRep {u v : Fin 10 → Fin 16}
    (hu : Function.Injective u) (hv : Function.Injective v) :
    ∃ (k : Fin 3) (u' v' : Fin 10 → Fin 16) (p q : Equiv.Perm (Fin 10)) (σ : Equiv.Perm (Fin 16)),
      Function.Injective u' ∧ Function.Injective v' ∧
        Finset.univ.image u' = (dyadicTenOrbitRep k).toFinset ∧
        ∀ i j, dyadicIntercalateMatrix (n := 4) u v i j =
          σ (dyadicIntercalateMatrix (n := 4) u' v' (p i) (q j)) := by
  have hS : (Finset.univ.image u).card = 10 := by rw [Finset.card_image_of_injective _ hu]; decide
  have hT : (Finset.univ.image v).card = 10 := by rw [Finset.card_image_of_injective _ hv]; decide
  obtain ⟨k, T₄, hiso⟩ := reduce_A_to_Rk hS hT
  let eR : Fin 10 ≃ (dyadicTenOrbitRep k).toFinset :=
    (Fin.castOrderIso hiso.2.2.1.symm).toEquiv.trans (dyadicTenOrbitRep k).toFinset.equivFin.symm
  let eT : Fin 10 ≃ T₄ := (Fin.castOrderIso hiso.2.2.2.1.symm).toEquiv.trans T₄.equivFin.symm
  let u' : Fin 10 → Fin 16 := fun i ↦ (eR i).val
  let v' : Fin 10 → Fin 16 := fun j ↦ (eT j).val
  have hu' : Function.Injective u' := Subtype.val_injective.comp eR.injective
  have hv' : Function.Injective v' := Subtype.val_injective.comp eT.injective
  have hu'_img : Finset.univ.image u' = (dyadicTenOrbitRep k).toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (eR i).property
    · rw [Finset.card_image_of_injective _ hu', Finset.card_univ, Fintype.card_fin, hiso.2.2.1]
  have hv'_img : Finset.univ.image v' = T₄ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (eT j).property
    · rw [Finset.card_image_of_injective _ hv', Finset.card_univ, Fintype.card_fin, hiso.2.2.2.1]
  obtain ⟨p, q, σ, hM⟩ := hiso.2.2.2.2 u v u' v' hu hv hu' hv' rfl rfl hu'_img hv'_img
  exact ⟨k, u', v', p, q, σ, hu', hv', hu'_img, hM⟩

end DyadicAffineOrbit

end Matrix

end
