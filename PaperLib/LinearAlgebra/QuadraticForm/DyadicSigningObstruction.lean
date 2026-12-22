module

public import PaperLib.LinearAlgebra.QuadraticForm.DyadicAffineOrbit

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signing Obstructions and Uniqueness for `10 × 10` Dyadic Intercalate Matrices

Building on `PaperLib.LinearAlgebra.QuadraticForm.DyadicAffineOrbit`, this module classifies
all pairs `(R_k, B)` (`k ∈ {0, 1, 2}`, `|B| = 10`) under `Stab_{Aff₄(𝔽₂)}(R_k) × Fin 16` into `70`
bi-affine equivalence classes, refutes the `69` non-canonical classes via explicit odd-length
monochromatic rectangle parity cycles, and proves
`Matrix.dyadicIntercalateMatrix_ten_sixteen_unique_of_isConsistentlySigned`.

## Main declarations

* `Matrix.dyadicIntercalateMatrix_ten_sixteen_unique_of_isConsistentlySigned`: if `u, v : Fin 10 →
  Fin 16` are injective and `Matrix.dyadicIntercalateMatrix u v` is consistently signed, then it is
  isotopic via permutations `p, q : Equiv.Perm (Fin 10)` and `σ : Equiv.Perm (Fin 16)` to
  `Matrix.yiuIntercalateMatrix`.

## References

* Jun Zhu, *On a Conjecture of D. B. Shapiro*, arXiv:2606.10391 (2026) (source licensed under
  CC0 1.0).
-/

public section

namespace Matrix

section DyadicSigningObstruction

/-! ### Section 1: Odd monochromatic rectangle parity cycles -/

private def toggleCell (p : Fin 10 × Fin 10) : List (Fin 10 × Fin 10) → List (Fin 10 × Fin 10)
  | [] => [p]
  | q :: qs => if p == q then qs else q :: toggleCell p qs

private lemma toggleCell_prod (f : Fin 10 × Fin 10 → ℤ) (hf : ∀ p, f p = 1 ∨ f p = -1)
    (p : Fin 10 × Fin 10) :
    ∀ S : List (Fin 10 × Fin 10), ((toggleCell p S).map f).prod = f p * (S.map f).prod
  | [] => by simp [toggleCell]
  | q :: qs => by
    simp only [toggleCell]
    by_cases hpq : p = q
    · subst hpq
      have hsq : f p * f p = 1 := by rcases hf p with h | h <;> simp [h]
      simp [← mul_assoc, hsq]
    · have hbeq : (p == q) = false := beq_false_of_ne hpq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons,
        toggleCell_prod f hf p qs, mul_left_comm]

private lemma foldr_toggleCell_prod (f : Fin 10 × Fin 10 → ℤ) (hf : ∀ p, f p = 1 ∨ f p = -1) :
    ∀ cs : List (Fin 10 × Fin 10), ((cs.foldr toggleCell []).map f).prod = (cs.map f).prod
  | [] => rfl
  | p :: cs => by
    simp only [List.foldr_cons, List.map_cons, List.prod_cons,
      toggleCell_prod f hf p (cs.foldr toggleCell []), foldr_toggleCell_prod f hf cs]

private def unpackRect (r : ℕ) : Fin 10 × Fin 10 × Fin 10 × Fin 10 :=
  (⟨(r % 16) % 10, Nat.mod_lt _ (by decide)⟩,
   ⟨((r / 16) % 16) % 10, Nat.mod_lt _ (by decide)⟩,
   ⟨((r / 256) % 16) % 10, Nat.mod_lt _ (by decide)⟩,
   ⟨((r / 4096) % 16) % 10, Nat.mod_lt _ (by decide)⟩)

private def rectCorners : List ℕ → List (Fin 10 × Fin 10)
  | [] => []
  | r :: rs =>
    let (i, i', j, j') := unpackRect r
    (i, j) :: (i, j') :: (i', j) :: (i', j') :: rectCorners rs

private def checkRectCycle (M : Matrix (Fin 10) (Fin 10) (Fin 16)) (L : List ℕ) : Bool :=
  (L.length % 2 == 1) &&
  (L.all fun r ↦
    let (i, i', j, j') := unpackRect r
    (i != i') && (j != j') && (M i j == M i' j')) &&
  ((rectCorners L).foldr toggleCell [] == [])

private lemma rectCorners_prod_neg {M : Matrix (Fin 10) (Fin 10) (Fin 16)}
    {ε : Fin 10 → Fin 10 → ℤ} (hε : M.IsConsistentlySigned ε) :
    ∀ L : List ℕ,
      (∀ r ∈ L,
        let (i, i', j, j') := unpackRect r
        i ≠ i' ∧ j ≠ j' ∧ M i j = M i' j') →
      ((rectCorners L).map fun p ↦ ε p.1 p.2).prod = (-1 : ℤ) ^ L.length
  | [], _ => rfl
  | r :: rs, hL => by
    have hr := hL r (List.mem_cons_self ..)
    rcases h_unp : unpackRect r with ⟨i, i', j, j'⟩
    rw [h_unp] at hr
    have hrs := rectCorners_prod_neg hε rs (fun r' hr' ↦ hL r' (List.mem_cons_of_mem _ hr'))
    simp only [rectCorners, h_unp, List.map_cons, List.prod_cons, List.length_cons]
    have hrect := hε.rect_neg_one hr.1 hr.2.1 hr.2.2
    have hassoc :
        ε i j * (ε i j' * (ε i' j * (ε i' j' * ((rectCorners rs).map fun p ↦ ε p.1 p.2).prod))) =
          (ε i j * ε i j' * ε i' j * ε i' j') * ((rectCorners rs).map fun p ↦ ε p.1 p.2).prod := by
      ring
    rw [hassoc, hrect, hrs, pow_succ']

private lemma not_isConsistentlySigned_of_checkRectCycle
    {M : Matrix (Fin 10) (Fin 10) (Fin 16)} {L : List ℕ}
    (hchk : checkRectCycle M L = true) (ε : Fin 10 → Fin 10 → ℤ) :
    ¬ M.IsConsistentlySigned ε := by
  intro hε
  simp only [checkRectCycle, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨hodd, hrects⟩, heven⟩
  let f : Fin 10 × Fin 10 → ℤ := fun p ↦ ε p.1 p.2
  have hprod_neg : ((rectCorners L).map f).prod = -1 := by
    rw [rectCorners_prod_neg hε L (fun r hr ↦ by
      have h := hrects r hr
      exact ⟨h.1.1, h.1.2, h.2⟩)]
    have hlen : L.length = 2 * (L.length / 2) + 1 := by omega
    rw [hlen, pow_add, pow_mul]
    norm_num
  have hprod_pos : ((rectCorners L).map f).prod = 1 := by
    rw [← foldr_toggleCell_prod f (fun p ↦ hε.pm_one p.1 p.2), heven]
    rfl
  omega

/-! ### Section 2: Bi-affine equivalence helpers from `DyadicAffineOrbit` -/

private abbrev affEval := dyadicAffineMap

private abbrev isGL4 := isDyadicGL4

private abbrev RList := dyadicTenOrbitRep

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

private lemma gl4_id_true : isGL4 1 2 4 8 = true := by decide

private lemma affEval_id_zero (z : Fin 16) : affEval 1 2 4 8 0 z = z := by revert z; decide

private lemma dyadicIsotopic_refl {S T : Finset (Fin 16)} (hS : S.card = 10) (hT : T.card = 10) :
    DyadicIsotopic S T S T := by
  refine ⟨hS, hT, hS, hT, fun u v u' v' hu hv hu' hv' huS hvT hu'S hv'T ↦ ?_⟩
  have hR : (Finset.univ.image u).image (affEval 1 2 4 8 0) = Finset.univ.image u' := by
    rw [huS, hu'S]; ext z; simp [affEval_id_zero]
  have hC : (Finset.univ.image v).image (affEval 1 2 4 8 0) = Finset.univ.image v' := by
    rw [hvT, hv'T]; ext z; simp [affEval_id_zero]
  exact dyadicIntercalateMatrix_biaffine_isotopic hu hv hu' hv' gl4_id_true hR hC

private lemma dyadicIsotopic_of_biaffine {S T S' T' : Finset (Fin 16)}
    (hS : S.card = 10) (hT : T.card = 10)
    {e0 e1 e2 e3 sR sC : Fin 16} (hGL : isGL4 e0 e1 e2 e3 = true)
    (hS' : S.image (affEval e0 e1 e2 e3 sR) = S')
    (hT' : T.image (affEval e0 e1 e2 e3 sC) = T') :
    DyadicIsotopic S T S' T' := by
  have hS'_c : S'.card = 10 := by
    rw [← hS', Finset.card_image_of_injective _ (affEval_injective hGL sR), hS]
  have hT'_c : T'.card = 10 := by
    rw [← hT', Finset.card_image_of_injective _ (affEval_injective hGL sC), hT]
  refine ⟨hS, hT, hS'_c, hT'_c, fun u v u' v' hu hv hu' hv' huS hvT hu'S hv'T ↦
    dyadicIntercalateMatrix_biaffine_isotopic hu hv hu' hv' hGL
      (by rw [huS, hS', hu'S]) (by rw [hvT, hT', hv'T])⟩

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
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (eS i).property
    · rw [Finset.card_image_of_injective _ hu₂, Finset.card_univ, Fintype.card_fin, h₁.2.2.1]
  have hv₂T : Finset.univ.image v₂ = T₂ := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (eT j).property
    · rw [Finset.card_image_of_injective _ hv₂, Finset.card_univ, Fintype.card_fin, h₁.2.2.2.1]
  obtain ⟨p₁, q₁, σ₁, hM₁⟩ := h₁.2.2.2.2 u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hu₁S hv₁T hu₂S hv₂T
  obtain ⟨p₂, q₂, σ₂, hM₂⟩ := h₂.2.2.2.2 u₂ v₂ u₃ v₃ hu₂ hv₂ hu₃ hv₃ hu₂S hv₂T hu₃S hv₃T
  exact ⟨p₁.trans p₂, q₁.trans q₂, σ₂.trans σ₁, fun i j ↦ by rw [hM₁ i j, hM₂ (p₁ i) (q₁ j)]; rfl⟩

private def checkPreserveLo (e0 e1 e2 e3 s : Fin 16) : Bool :=
  isGL4 e0 e1 e2 e3 &&
  (List.finRange 16).all fun z ↦ ((affEval e0 e1 e2 e3 s z).val < 8) == (z.val < 8)

/-! ### Section 3: Stabilizer witness tables and odd-cycle certificates -/

private def pairs28Arr : Array (Fin 8 × Fin 8) := #[
  (0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7),
  (2,3), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7), (4,5), (4,6), (4,7), (5,6),
  (5,7), (6,7)
]

private def triples56Arr : Array (Fin 8 × Fin 8 × Fin 8) := #[
  (0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,1,6), (0,1,7), (0,2,3), (0,2,4), (0,2,5), (0,2,6),
  (0,2,7), (0,3,4), (0,3,5), (0,3,6), (0,3,7), (0,4,5), (0,4,6), (0,4,7), (0,5,6), (0,5,7),
  (0,6,7), (1,2,3), (1,2,4), (1,2,5), (1,2,6), (1,2,7), (1,3,4), (1,3,5), (1,3,6), (1,3,7),
  (1,4,5), (1,4,6), (1,4,7), (1,5,6), (1,5,7), (1,6,7), (2,3,4), (2,3,5), (2,3,6), (2,3,7),
  (2,4,5), (2,4,6), (2,4,7), (2,5,6), (2,5,7), (2,6,7), (3,4,5), (3,4,6), (3,4,7), (3,5,6),
  (3,5,7), (3,6,7), (4,5,6), (4,5,7), (4,6,7), (5,6,7)
]

private def quads70Arr : Array (Fin 8 × Fin 8 × Fin 8 × Fin 8) := #[
  (0,1,2,3), (0,1,2,4), (0,1,2,5), (0,1,2,6), (0,1,2,7), (0,1,3,4), (0,1,3,5), (0,1,3,6),
  (0,1,3,7), (0,1,4,5), (0,1,4,6), (0,1,4,7), (0,1,5,6), (0,1,5,7), (0,1,6,7), (0,2,3,4),
  (0,2,3,5), (0,2,3,6), (0,2,3,7), (0,2,4,5), (0,2,4,6), (0,2,4,7), (0,2,5,6), (0,2,5,7),
  (0,2,6,7), (0,3,4,5), (0,3,4,6), (0,3,4,7), (0,3,5,6), (0,3,5,7), (0,3,6,7), (0,4,5,6),
  (0,4,5,7), (0,4,6,7), (0,5,6,7), (1,2,3,4), (1,2,3,5), (1,2,3,6), (1,2,3,7), (1,2,4,5),
  (1,2,4,6), (1,2,4,7), (1,2,5,6), (1,2,5,7), (1,2,6,7), (1,3,4,5), (1,3,4,6), (1,3,4,7),
  (1,3,5,6), (1,3,5,7), (1,3,6,7), (1,4,5,6), (1,4,5,7), (1,4,6,7), (1,5,6,7), (2,3,4,5),
  (2,3,4,6), (2,3,4,7), (2,3,5,6), (2,3,5,7), (2,3,6,7), (2,4,5,6), (2,4,5,7), (2,4,6,7),
  (2,5,6,7), (3,4,5,6), (3,4,5,7), (3,4,6,7), (3,5,6,7), (4,5,6,7)
]


private def canonB0Arr0 : Array (List (Fin 8)) := #[
  [0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7], [1, 3, 4, 5, 6, 7],
  [3, 4, 5, 6, 7], [1, 3, 5, 6, 7]
]

private def b0WitnessArr0 : Array (ℕ) := #[
  0x8421, 0x1008421, 0x1108421, 0x1208421, 0x1308421, 0x1408421, 0x1508421, 0x1608421, 0x1708421,
  0x2008421, 0x3008421, 0x3008431, 0x3008241, 0x3008341, 0x3008641, 0x3008741, 0x3108431,
  0x3108421, 0x3108341, 0x3108241, 0x3108741, 0x3108641, 0x2208421, 0x3408641, 0x3408741,
  0x3408241, 0x3408341, 0x3508741, 0x3508641, 0x3508341, 0x3508241, 0x2408421, 0x3408421,
  0x3408431, 0x3508431, 0x3508421, 0x2608421, 0x4008421, 0x4108421, 0x4008241, 0x4108241,
  0x4008641, 0x4108641, 0x4208421, 0x5008421, 0x5008521, 0x5208421, 0x5208521, 0x5008431,
  0x5008531, 0x5208531, 0x5208431, 0x4208241, 0x5408421, 0x5408431, 0x5408531, 0x5408521,
  0x4208641, 0x4308421, 0x5108531, 0x5108431, 0x5308431, 0x5308531, 0x5108521, 0x5108421,
  0x5308521, 0x5308421, 0x4308241, 0x5508521, 0x5508531, 0x5508431, 0x5508421, 0x4308641,
  0x4408641, 0x4508641, 0x4408241, 0x4508241, 0x4608641, 0x5608421, 0x5708531, 0x5708431,
  0x5608521, 0x4608241, 0x4708641, 0x5708521, 0x5608431, 0x5608531, 0x5708421, 0x4708241,
  0x4408421, 0x4508421, 0x4608421, 0x4708421
]

private def b1WitnessArr_0_0 : Array (ℕ) := #[
  0x8421, 0x1008421, 0x1008431, 0x1008241, 0x1008341, 0x1008641, 0x1008741, 0x1108431, 0x1108421,
  0x1108341, 0x1108241, 0x1108741, 0x1108641, 0x208421, 0x1408641, 0x1408741, 0x1408241,
  0x1408341, 0x1508741, 0x1508641, 0x1508341, 0x1508241, 0x408421, 0x1408421, 0x1408431,
  0x1508431, 0x1508421, 0x608421
]

private def b1WitnessArr_0_1 : Array (ℕ) := #[
  0x276f421, 0x276e421, 0x276f241, 0x276e241, 0x276f641, 0x276e641, 0x274d421, 0x376f421,
  0x377f521, 0x374d421, 0x375d521, 0x377f431, 0x376f531, 0x375d531, 0x374d431, 0x274d241,
  0x372b421, 0x373b431, 0x373b531, 0x372b521, 0x274d641, 0x274c421, 0x376e531, 0x377e431,
  0x374c431, 0x375c531, 0x377e521, 0x376e421, 0x375c521, 0x374c421, 0x274c241, 0x372a521,
  0x373a531, 0x373a431, 0x372a421, 0x274c641, 0x272b641, 0x272a641, 0x272b241, 0x272a241,
  0x2709641, 0x3709421, 0x3708531, 0x3708431, 0x3709521, 0x2709241, 0x2708641, 0x3708521,
  0x3709431, 0x3709531, 0x3708421, 0x2708241, 0x272b421, 0x272a421, 0x2709421, 0x2708421
]

private def b1WitnessArr_0_2 : Array (ℕ) := #[
  0x464c421, 0x566e421, 0x577f521, 0x566e621, 0x577f721, 0x567f521, 0x576e421, 0x567f721,
  0x576e621, 0x464c241, 0x566e261, 0x577f271, 0x567f271, 0x576e261, 0x464c641, 0x564c621,
  0x575d721, 0x564c421, 0x575d521, 0x564c261, 0x6608421, 0x766e421, 0x764c421, 0x6608521,
  0x562a261, 0x575d271, 0x762a421, 0x6608431, 0x6608531, 0x7708421, 0x562a271, 0x562a421,
  0x562a521, 0x562a621, 0x562a721, 0x565d721, 0x574c621, 0x565d521, 0x574c421, 0x565d271,
  0x7608421, 0x6708531, 0x6708431, 0x772a421, 0x572a271, 0x574c261, 0x6708521, 0x774c421,
  0x776e421, 0x6708421, 0x572a261, 0x572a521, 0x572a421, 0x572a721, 0x572a621, 0x4608641,
  0x5608261, 0x5608271, 0x5708271, 0x5708261, 0x4608241, 0x5608621, 0x5608721, 0x5608421,
  0x5608521, 0x5708721, 0x5708621, 0x5708521, 0x5708421, 0x4608421
]

private def b1WitnessArr_0_3 : Array (ℕ) := #[
  0x854c421, 0x954d421, 0x955d521, 0x976f621, 0x977f721, 0x955c521, 0x954c421, 0x977e721,
  0x976e621, 0xa508421, 0xb54d421, 0xc54d421, 0xc54c421, 0xb54c421, 0xa508621, 0x956f621,
  0x957f721, 0x974d421, 0x975d521, 0xb509421, 0xd509421, 0xe54d421, 0xe74d421, 0xd509521,
  0xb709421, 0xc509421, 0xe509421, 0xf708421, 0xf708521, 0xe708421, 0xc708421, 0x9509421,
  0x9509521, 0x9509621, 0x9509721, 0x957e721, 0x956e621, 0x975c521, 0x974c421, 0xc508421,
  0xe709421, 0xf508521, 0xf508421, 0xe508421, 0xc709421, 0xb508421, 0xd508521, 0xe74c421,
  0xe54c421, 0xd508421, 0xb708421, 0x9508521, 0x9508421, 0x9508721, 0x9508621, 0xa708621,
  0xb74d421, 0xc74c421, 0xc74d421, 0xb74c421, 0xa708421, 0x9709621, 0x9709721, 0x9709421,
  0x9709521, 0x9708721, 0x9708621, 0x9708521, 0x9708421, 0x8508421
]

private def b1WitnessArr_0_4 : Array (ℕ) := #[
  0x10708421, 0x10709421, 0x11708421, 0x11709421, 0x11708621, 0x11709621, 0x1072a421, 0x12708421,
  0x12708521, 0x1272a421, 0x1272a521, 0x12609431, 0x12609531, 0x1263b531, 0x1263b431, 0x1174c421,
  0x1274c421, 0x1264d431, 0x1265d531, 0x1275c521, 0x1174c621, 0x1072b421, 0x12608531, 0x12608431,
  0x1263a431, 0x1263a531, 0x12709521, 0x12709421, 0x1272b521, 0x1272b421, 0x1174d421, 0x1275d521,
  0x1265c531, 0x1264c431, 0x1274d421, 0x1174d621, 0x1172a621, 0x1172b621, 0x1172a421, 0x1172b421,
  0x1176e621, 0x1276e421, 0x1266e531, 0x1267e431, 0x1277e521, 0x1176e421, 0x1176f621, 0x1277f521,
  0x1267f431, 0x1266f531, 0x1276f421, 0x1176f421, 0x1074c421, 0x1074d421, 0x1076e421, 0x1076f421
]

private def b1WitnessArr_0_5 : Array (ℕ) := #[
  0x12f08421, 0x12f09421, 0x12f08241, 0x12f09241, 0x12b4c641, 0x12b4d641, 0x12f2a421, 0x13708421,
  0x14508261, 0x1372a421, 0x1456e261, 0x14508621, 0x14709421, 0x1472a421, 0x1452b621, 0x12f2a241,
  0x1374c421, 0x1456e621, 0x1474c421, 0x1452b261, 0x12b6e641, 0x12f2b421, 0x14708421, 0x14509621,
  0x1452a621, 0x1472b421, 0x14509261, 0x13709421, 0x1456f261, 0x1372b421, 0x12f2b241, 0x1452a261,
  0x1474d421, 0x1456f621, 0x1374d421, 0x12b6f641, 0x12b08641, 0x12b09641, 0x12f4c241, 0x12f4d241,
  0x12b2a641, 0x1376e421, 0x1476e421, 0x1454c621, 0x1454d261, 0x12f6e241, 0x12b2b641, 0x1454c261,
  0x1454d621, 0x1476f421, 0x1376f421, 0x12f6f241, 0x12f4c421, 0x12f4d421, 0x12f6e421, 0x12f6f421
]

private def canonB0Arr1 : Array (List (Fin 8)) := #[
  [0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7], [1, 2, 3, 5, 6, 7],
  [3, 4, 5, 6, 7], [2, 3, 5, 6, 7]
]

private def b0WitnessArr1 : Array (ℕ) := #[
  0x8421, 0x1008421, 0x1108421, 0x1208421, 0x1308421, 0x1408421, 0x1508421, 0x1608421, 0x1708421,
  0x2008421, 0x2008412, 0x2028432, 0x3008421, 0x3019521, 0x302a621, 0x303b721, 0x2228432,
  0x2208412, 0x3119521, 0x3108421, 0x313b721, 0x312a621, 0x2208421, 0x322a621, 0x323b721,
  0x3208421, 0x3219521, 0x333b721, 0x332a621, 0x3319521, 0x3308421, 0x2408421, 0x2408412,
  0x2428432, 0x2628432, 0x2608412, 0x2608421, 0x4008421, 0x4108421, 0x5008421, 0x5108421,
  0x502a621, 0x512a621, 0x4208421, 0x5008412, 0x502a612, 0x5108412, 0x512a612, 0x5028432,
  0x500a632, 0x510a632, 0x5128432, 0x5408421, 0x5408412, 0x5428432, 0x540a632, 0x542a612,
  0x542a621, 0x4308421, 0x520a632, 0x5228432, 0x5328432, 0x530a632, 0x522a612, 0x5208412,
  0x532a612, 0x5308412, 0x5508421, 0x562a612, 0x560a632, 0x5628432, 0x5608412, 0x552a621,
  0x522a621, 0x532a621, 0x5208421, 0x5308421, 0x562a621, 0x5508412, 0x570a632, 0x5728432,
  0x552a612, 0x5608421, 0x572a621, 0x572a612, 0x5528432, 0x550a632, 0x5708412, 0x5708421,
  0x4408421, 0x4508421, 0x4608421, 0x4708421
]

private def b1WitnessArr_1_0 : Array (ℕ) := #[
  0x15008421, 0x15008412, 0x15028432, 0x16008421, 0x16119521, 0x1622a621, 0x1633b721, 0x15228432,
  0x15208412, 0x16019521, 0x16108421, 0x1623b721, 0x1632a621, 0x15208421, 0x1602a621, 0x1613b721,
  0x16208421, 0x16319521, 0x1603b721, 0x1612a621, 0x16219521, 0x16308421, 0x15408421, 0x15408412,
  0x15428432, 0x15628432, 0x15608412, 0x15608421
]

private def b1WitnessArr_1_1 : Array (ℕ) := #[
  0x1e73b721, 0x1e72a621, 0x1d72a621, 0x1c718413, 0x1b72b731, 0x1b72a621, 0x1e719521, 0x1d72a612,
  0x1b72b713, 0x1c718431, 0x1b72a612, 0x1d70a632, 0x1b71b723, 0x1b70a632, 0x1c708421, 0x1a72b713,
  0x1a72b731, 0x1a73b721, 0x1971b732, 0x1973b712, 0x1973b721, 0x1e708421, 0x1d728432, 0x1b728423,
  0x1b728432, 0x1c719521, 0x1d708412, 0x1b718413, 0x1c709531, 0x1b708412, 0x1a718413, 0x1a73a631,
  0x1a72a621, 0x19739532, 0x19719512, 0x1972a621, 0x1d708421, 0x1c709513, 0x1b718431, 0x1b708421,
  0x1a73a613, 0x1a718431, 0x1a719521, 0x19728432, 0x1972a612, 0x19719521, 0x1a709513, 0x1a709531,
  0x1a708421, 0x1970a632, 0x19708412, 0x19708421, 0x18728432, 0x18708412, 0x18708421, 0x17708421
]

private def b1WitnessArr_1_2 : Array (ℕ) := #[
  0x27608421, 0x2662a621, 0x2673b721, 0x2362a621, 0x2373b721, 0x2663b721, 0x2672a621, 0x2363b721,
  0x2372a621, 0x2462a621, 0x2162a621, 0x2162b731, 0x2172b731, 0x2172a621, 0x1f62a621, 0x26608421,
  0x26719521, 0x23608421, 0x23719521, 0x25608421, 0x21904812, 0x22609531, 0x22718431, 0x21b26a12,
  0x20608421, 0x25618431, 0x22619521, 0x21924832, 0x21b06a32, 0x22708421, 0x20618431, 0x1a905913,
  0x1aa36a13, 0x19a26a21, 0x19b37b21, 0x26619521, 0x26708421, 0x23619521, 0x23708421, 0x25718431,
  0x22608421, 0x21906a32, 0x21b24832, 0x22719521, 0x20718431, 0x25708421, 0x21926a12, 0x22618431,
  0x22709531, 0x21b04812, 0x20708421, 0x1a936a13, 0x1aa05913, 0x19a37b21, 0x19b26a21, 0x24608421,
  0x21608421, 0x21618431, 0x21718431, 0x21708421, 0x1f608421, 0x1a914813, 0x1aa27b13, 0x19a04821,
  0x19b15921, 0x1a927b13, 0x1aa14813, 0x19a15921, 0x19b04821, 0x15a04821
]

private def b1WitnessArr_1_3 : Array (ℕ) := #[
  0x1e704821, 0x2e328432, 0x2c328423, 0x2c328432, 0x2d328432, 0x2e308412, 0x2c318413, 0x2d308412,
  0x2c308412, 0x33318413, 0x34728432, 0x34708412, 0x31728423, 0x31718413, 0x32708421, 0x2e308421,
  0x2d308421, 0x2c318431, 0x2c308421, 0x34328432, 0x33318431, 0x34708421, 0x31728432, 0x32708412,
  0x31718431, 0x34308412, 0x34308421, 0x33308421, 0x32728432, 0x31708412, 0x31708421, 0x2e728432,
  0x2e708412, 0x2e708421, 0x2b708421, 0x2b308421, 0x2a318413, 0x2a318431, 0x2a308421, 0x31328423,
  0x31328432, 0x32328432, 0x2f328432, 0x30718413, 0x30718431, 0x31318413, 0x32308412, 0x31308412,
  0x30318413, 0x2f308412, 0x30708421, 0x2c728423, 0x2c718413, 0x2d708421, 0x2a718413, 0x32308421,
  0x31318431, 0x31308421, 0x30318431, 0x30308421, 0x2f308421, 0x2c728432, 0x2d708412, 0x2c718431,
  0x2a718431, 0x2d728432, 0x2c708412, 0x2c708421, 0x2a708421, 0x1ef04821
]

private def b1WitnessArr_1_4 : Array (ℕ) := #[
  0x16b04821, 0x16b15921, 0x1bb04821, 0x1ba14831, 0x1ca14813, 0x1d826a21, 0x16b26a21, 0x1bb04812,
  0x1ca14831, 0x1ba14813, 0x1d826a12, 0x1cb15921, 0x1b906a32, 0x1b917b23, 0x1da24832, 0x23b04821,
  0x23b04812, 0x26b24832, 0x23906a32, 0x26926a12, 0x26926a21, 0x16b37b21, 0x1cb04821, 0x1b924832,
  0x1b924823, 0x1da06a32, 0x1bb26a12, 0x1ca05931, 0x1ba27b13, 0x1d804812, 0x23b15921, 0x23b26a12,
  0x26b06a32, 0x23924832, 0x26904812, 0x26937b21, 0x1bb26a21, 0x1ba27b31, 0x1ca05913, 0x1d804821,
  0x23b26a21, 0x23b15912, 0x26b17b32, 0x23935932, 0x26937b12, 0x26904821, 0x23b37b21, 0x23b37b12,
  0x26b35932, 0x23917b32, 0x26915912, 0x26915921, 0x28708421, 0x29708421, 0x29708412, 0x29528432
]

private def b1WitnessArr_1_5 : Array (ℕ) := #[
  0x1bf04821, 0x1bf14831, 0x2fb04821, 0x2fa15921, 0x32d26a21, 0x32c37b21, 0x1ce05913, 0x30b04821,
  0x30a15921, 0x31e05913, 0x31d36a13, 0x30b14831, 0x30a05931, 0x31d06a23, 0x31e35923, 0x35708421,
  0x38708421, 0x38718431, 0x38609531, 0x38619521, 0x3b708421, 0x1df04821, 0x31b04821, 0x31a15921,
  0x34e15912, 0x34c37b12, 0x31b14831, 0x31a05931, 0x34c17b32, 0x34e35932, 0x36708421, 0x39708421,
  0x39718431, 0x39609531, 0x39619521, 0x3c708421, 0x32b04821, 0x32a15921, 0x33a05913, 0x33936a13,
  0x37708421, 0x39b19512, 0x3a718431, 0x3a609531, 0x3993b712, 0x3d708421, 0x37718431, 0x3a708421,
  0x39b39532, 0x3991b732, 0x3a619521, 0x3d718431, 0x23704821, 0x23615921, 0x26704821, 0x26615921
]

private def canonB0Arr2 : Array (List (Fin 8)) := #[
  [0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7], [2, 3, 4, 5, 6, 7], [1, 3, 4, 5, 6, 7],
  [3, 4, 5, 6, 7], [1, 3, 5, 6, 7]
]

private def b0WitnessArr2 : Array (ℕ) := #[
  0x8421, 0x1008421, 0x1108421, 0x1208421, 0x1308421, 0x1408421, 0x1508421, 0x1608421, 0x1708421,
  0x2008421, 0x3008421, 0x300c431, 0x3008241, 0x300c341, 0x3048641, 0x304c741, 0x310c431,
  0x3108421, 0x310c341, 0x3108241, 0x314c741, 0x3148641, 0x2208421, 0x3448641, 0x344c741,
  0x3408241, 0x340c341, 0x354c741, 0x3548641, 0x350c341, 0x3508241, 0x2408421, 0x3408421,
  0x340c431, 0x350c431, 0x3508421, 0x2608421, 0x4008421, 0x4108421, 0x4008241, 0x4108241,
  0x4048641, 0x4148641, 0x4208421, 0x5008421, 0x500a521, 0x5208421, 0x520a521, 0x500c431,
  0x501e531, 0x521e531, 0x520c431, 0x4208241, 0x5408421, 0x540c431, 0x541e531, 0x540a521,
  0x4248641, 0x4308421, 0x511e531, 0x510c431, 0x530c431, 0x531e531, 0x510a521, 0x5108421,
  0x530a521, 0x5308421, 0x4308241, 0x550a521, 0x551e531, 0x550c431, 0x5508421, 0x4348641,
  0x4448641, 0x4548641, 0x4408241, 0x4508241, 0x4648641, 0x5608421, 0x571e531, 0x570c431,
  0x560a521, 0x4608241, 0x4748641, 0x570a521, 0x560c431, 0x561e531, 0x5708421, 0x4708241,
  0x4408421, 0x4508421, 0x4608421, 0x4708421
]

private def b1WitnessArr_2_0 : Array (ℕ) := #[
  0x3e008421, 0x3f008421, 0x3f40c431, 0x3f008241, 0x3f40c341, 0x3f048641, 0x3f44c741, 0x3f50c431,
  0x3f108421, 0x3f50c341, 0x3f108241, 0x3f54c741, 0x3f148641, 0x3e208421, 0x3f448641, 0x3f04c741,
  0x3f408241, 0x3f00c341, 0x3f14c741, 0x3f548641, 0x3f10c341, 0x3f508241, 0x3e408421, 0x3f408421,
  0x3f00c431, 0x3f10c431, 0x3f508421, 0x3e608421
]

private def b1WitnessArr_2_1 : Array (ℕ) := #[
  0x4071e531, 0x4070f531, 0x4071e351, 0x4070f351, 0x4074e651, 0x4075f651, 0x4071d431, 0x4275a751,
  0x4270f351, 0x4270a251, 0x4275f651, 0x4270f531, 0x4170f531, 0x4271d431, 0x4171d431, 0x4071d341,
  0x4270a521, 0x4275d741, 0x4271d341, 0x4171b521, 0x4075d741, 0x4070c431, 0x4171e531, 0x4271e531,
  0x4170c431, 0x4270c431, 0x4271e351, 0x4274b751, 0x4274e651, 0x4271b251, 0x4070c341, 0x4170a521,
  0x4270c341, 0x4274c741, 0x4271b521, 0x4074c741, 0x4075a751, 0x4074b751, 0x4070a251, 0x4071b251,
  0x40759641, 0x41719421, 0x42759641, 0x42719241, 0x42708421, 0x40719241, 0x40748641, 0x42719421,
  0x42708241, 0x42748641, 0x41708421, 0x40708241, 0x4070a521, 0x4071b521, 0x40719421, 0x40708421
]

private def b1WitnessArr_2_2 : Array (ℕ) := #[
  0x3fb0c832, 0x41b2da32, 0x42b1d932, 0x41b1d932, 0x42b2da32, 0x4291d932, 0x4192da32, 0x4292da32,
  0x4191d932, 0x3fb0c382, 0x41b1d392, 0x42b2d3a2, 0x4292d3a2, 0x4191d392, 0x3fb8cb82, 0x4290c832,
  0x4193cb32, 0x4293cb32, 0x4190c832, 0x4290c382, 0x41711429, 0x44648641, 0x44608241, 0x41713d29,
  0x42904182, 0x4193c3b2, 0x44608421, 0x417154b9, 0x41787db9, 0x43708421, 0x419151b2, 0x42914912,
  0x41905a12, 0x42904812, 0x41915b12, 0x41b3cb32, 0x42b0c832, 0x41b0c832, 0x42b3cb32, 0x41b3c3b2,
  0x43608421, 0x41e87db9, 0x41e154b9, 0x44708421, 0x41b151b2, 0x42b0c382, 0x41e13d29, 0x44708241,
  0x44748641, 0x41e11429, 0x42b04182, 0x41b05a12, 0x42b14912, 0x41b15b12, 0x42b04812, 0x3f984982,
  0x41914192, 0x429051a2, 0x42b051a2, 0x41b14192, 0x3f904182, 0x41914912, 0x42905a12, 0x41904812,
  0x42915b12, 0x42b05a12, 0x41b14912, 0x42b15b12, 0x41b04812, 0x3f904812
]

private def b1WitnessArr_2_3 : Array (ℕ) := #[
  0x3fb08c23, 0x4290fc54, 0x42c0a854, 0x4295f954, 0x42c5ad54, 0x42c4e854, 0x4294bc54, 0x42c1ed54,
  0x4291b954, 0x407041c3, 0x42c89428, 0x45519421, 0x45508421, 0x42c01428, 0x407c4dc3, 0x42c5f954,
  0x4295ad54, 0x42c0fc54, 0x4290a854, 0x40dcd43c, 0x3fc89428, 0x40ffe53f, 0x40cfe53f, 0x3fc8bc28,
  0x40ecd43c, 0x44c4e854, 0x41faa52b, 0x4270458a, 0x42784d8a, 0x41d1152b, 0x4490a854, 0x40c46814,
  0x40d47c14, 0x40c56914, 0x40d57d14, 0x4291ed54, 0x42c1b954, 0x4294e854, 0x42c4bc54, 0x44c0a854,
  0x41daa52b, 0x42f84d8a, 0x42f0458a, 0x41f1152b, 0x4494e854, 0x40d0143c, 0x3fc03c28, 0x40c0153f,
  0x40f0153f, 0x3fc01428, 0x40e0143c, 0x40d03c14, 0x40c02814, 0x40d13d14, 0x40c12914, 0x40bc4dc3,
  0x42e89428, 0x45708421, 0x45719421, 0x42e01428, 0x40b041c3, 0x40d56914, 0x40c57d14, 0x40d46814,
  0x40c47c14, 0x40c13d14, 0x40d12914, 0x40c03c14, 0x40d02814, 0x3ea04812
]

private def b1WitnessArr_2_4 : Array (ℕ) := #[
  0x3fd02814, 0x3fd46814, 0x42e12b15, 0x42e47b15, 0x42e02a15, 0x42e57a15, 0x3fd03c14, 0x40e12b15,
  0x40e03f15, 0x40e02a15, 0x40e13e15, 0x42f04c13, 0x41e27d13, 0x42f14d13, 0x41e37c13, 0x42b4cb45,
  0x42c3bc23, 0x40b4cb45, 0x40b0cf45, 0x41d2ad23, 0x42b0cf45, 0x3fd47c14, 0x41e14d13, 0x42f37c13,
  0x41e04c13, 0x42f27d13, 0x40e56f15, 0x40e47b15, 0x40e46e15, 0x40e57a15, 0x42b19b45, 0x41d19d23,
  0x40b59f45, 0x40b19b45, 0x42c08c23, 0x42b59f45, 0x42e56f15, 0x42e03f15, 0x42e46e15, 0x42e13e15,
  0x42b08a45, 0x41d08c23, 0x40b48e45, 0x40b08a45, 0x42c19d23, 0x42b48e45, 0x42b5da45, 0x42c2ad23,
  0x40b5da45, 0x40b1de45, 0x41d3bc23, 0x42b1de45, 0x3f90a854, 0x3f94e854, 0x3f94bc54, 0x3f90fc54
]

private def b1WitnessArr_2_5 : Array (ℕ) := #[
  0x40c12b15, 0x40c47b15, 0x40c121b5, 0x40c471b5, 0x427fbec3, 0x427c8ec3, 0x40d02a15, 0x3ee01428,
  0x40f1143d, 0x3ff0143c, 0x40e1153e, 0x40f1134d, 0x40b8c74d, 0x42f1134d, 0x42b8c74d, 0x40d021a5,
  0x3ff0134c, 0x40e1135e, 0x42f1143d, 0x42b8c47d, 0x417c8ec3, 0x40d57a15, 0x40b5174d, 0x40fcc34d,
  0x42b5174d, 0x42fcc34d, 0x40fcc43d, 0x3ee89428, 0x40eff53e, 0x3ffcd43c, 0x40d571a5, 0x42b5147d,
  0x42fcc43d, 0x40eff35e, 0x3ffcd34c, 0x417fbec3, 0x407a2ab5, 0x407f7ab5, 0x42b3b2c3, 0x42b082c3,
  0x407a2ba5, 0x3fb4174c, 0x40b4165e, 0x42c2173d, 0x42cfc37d, 0x41b082c3, 0x407f7ba5, 0x42c2137d,
  0x42cfc73d, 0x40baf65e, 0x3fb8d74c, 0x41b3b2c3, 0x42b3bc23, 0x42b08c23, 0x41b08c23, 0x41b3bc23
]

private def canonPairsArr : Array (Fin 3 × List (Fin 16)) := #[
  (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), (0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10]),
  (0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10]), (0, [0, 1, 2, 3, 4, 5, 6, 8, 10, 12]),
  (0, [0, 1, 2, 3, 4, 5, 8, 9, 10, 11]), (0, [0, 1, 2, 3, 4, 5, 8, 9, 10, 12]),
  (0, [0, 1, 2, 3, 4, 5, 8, 10, 12, 14]), (0, [0, 1, 2, 3, 4, 5, 8, 10, 12, 15]),
  (0, [0, 1, 2, 3, 4, 6, 8, 9, 10, 11]), (0, [0, 1, 2, 3, 4, 6, 8, 9, 10, 12]),
  (0, [0, 1, 2, 3, 4, 6, 8, 9, 12, 13]), (0, [0, 1, 2, 3, 4, 6, 8, 9, 12, 14]),
  (0, [0, 1, 2, 3, 4, 6, 8, 9, 12, 15]), (0, [0, 1, 2, 3, 4, 6, 8, 10, 12, 14]),
  (0, [0, 1, 2, 3, 4, 6, 8, 10, 12, 15]), (0, [0, 1, 2, 3, 4, 6, 8, 11, 12, 15]),
  (0, [0, 1, 2, 3, 4, 8, 9, 10, 11, 12]), (0, [0, 1, 2, 3, 4, 8, 9, 10, 12, 13]),
  (0, [0, 1, 2, 3, 4, 8, 9, 10, 12, 14]), (0, [0, 1, 2, 4, 6, 8, 9, 10, 12, 14]),
  (0, [0, 1, 2, 4, 6, 8, 9, 10, 12, 15]), (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  (1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12]), (1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10]),
  (1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 11]), (1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 12]),
  (1, [0, 1, 2, 3, 4, 5, 6, 8, 11, 12]), (1, [0, 1, 2, 3, 4, 5, 6, 8, 12, 13]),
  (1, [0, 1, 2, 3, 4, 5, 6, 8, 12, 15]), (1, [0, 1, 2, 3, 4, 5, 6, 11, 12, 13]),
  (1, [0, 1, 2, 3, 4, 5, 6, 12, 13, 14]), (1, [0, 1, 2, 3, 4, 5, 8, 9, 12, 13]),
  (1, [0, 1, 2, 3, 4, 5, 8, 9, 12, 14]), (1, [0, 1, 2, 3, 4, 5, 8, 10, 12, 13]),
  (1, [0, 1, 2, 3, 4, 5, 8, 10, 12, 15]), (1, [0, 1, 2, 3, 4, 5, 8, 12, 13, 14]),
  (1, [0, 1, 2, 3, 4, 5, 10, 11, 12, 13]), (1, [0, 1, 2, 3, 4, 5, 10, 11, 12, 14]),
  (1, [0, 1, 2, 3, 4, 5, 10, 12, 13, 14]), (1, [0, 1, 2, 3, 4, 5, 12, 13, 14, 15]),
  (1, [0, 1, 2, 3, 4, 8, 12, 13, 14, 15]), (1, [0, 1, 2, 3, 4, 9, 12, 13, 14, 15]),
  (1, [0, 1, 2, 4, 5, 6, 8, 9, 10, 12]), (1, [0, 1, 2, 4, 5, 6, 8, 9, 10, 15]),
  (1, [0, 1, 2, 4, 5, 6, 8, 9, 11, 12]), (1, [0, 1, 2, 4, 5, 6, 8, 9, 11, 14]),
  (1, [0, 1, 2, 4, 5, 6, 8, 9, 11, 15]), (1, [0, 1, 2, 4, 5, 6, 8, 9, 12, 13]),
  (1, [0, 1, 2, 4, 5, 6, 8, 9, 12, 14]), (1, [0, 1, 2, 4, 5, 6, 8, 9, 12, 15]),
  (1, [0, 1, 2, 4, 5, 6, 8, 9, 14, 15]), (1, [0, 1, 2, 4, 5, 6, 8, 11, 12, 15]),
  (1, [0, 1, 2, 4, 5, 6, 8, 11, 13, 15]), (1, [0, 1, 2, 4, 5, 8, 9, 12, 13, 14]),
  (1, [0, 1, 2, 4, 5, 8, 9, 12, 13, 15]), (1, [0, 1, 2, 4, 5, 8, 9, 12, 14, 15]),
  (1, [0, 1, 2, 4, 5, 8, 10, 12, 13, 14]), (1, [0, 1, 2, 4, 5, 8, 10, 12, 13, 15]),
  (1, [0, 1, 2, 4, 5, 8, 10, 13, 14, 15]), (1, [0, 1, 2, 4, 5, 10, 11, 12, 13, 14]),
  (1, [0, 1, 2, 4, 5, 10, 11, 12, 13, 15]), (1, [0, 1, 2, 4, 5, 10, 11, 12, 14, 15]),
  (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]), (2, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10]),
  (2, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10]), (2, [0, 1, 2, 3, 4, 5, 6, 8, 10, 12]),
  (2, [0, 1, 2, 3, 4, 5, 6, 8, 10, 13]), (2, [0, 1, 2, 3, 4, 5, 8, 10, 12, 15]),
  (2, [0, 1, 2, 3, 4, 5, 8, 10, 13, 14]), (2, [0, 1, 2, 3, 4, 6, 8, 11, 12, 13])
]

private def unsignableCyclesArr : Array (List ℕ) := #[
  [0x3210, 0x3120, 0x4040, 0x4260, 0x8080, 0x8190, 0x3021, 0x5041, 0x5261, 0x9082, 0x9192,
   0x8484, 0x8594, 0x9486, 0x9596],
  [0x3210, 0x3120, 0x4040, 0x4260, 0x7080, 0x7190, 0x3021, 0x5041, 0x5261, 0x9082, 0x9192,
   0x7484, 0x7594, 0x9486, 0x9596],
  [0x3210, 0x3120, 0x5140, 0x5360, 0x8280, 0x8390, 0x3021, 0x5041, 0x5261, 0x8082, 0x8192,
   0x9084, 0x9194, 0x9286, 0x9396],
  [0x7610, 0x8620, 0x4040, 0x4260, 0x8280, 0x7090, 0x9621, 0x5041, 0x5261, 0x7081, 0x9281,
   0x8082, 0x9092, 0x7584, 0x7494, 0x9586, 0x9496],
  [0x3210, 0x3120, 0x5140, 0x5360, 0x8280, 0x8390, 0x3021, 0x5041, 0x5261, 0x8082, 0x8192,
   0x9084, 0x9194, 0x9286, 0x9396],
  [0x3210, 0x3120, 0x5140, 0x4260, 0x8480, 0x8590, 0x3021, 0x5041, 0x5261, 0x4062, 0x5162,
   0x9482, 0x9592, 0x8084, 0x8194, 0x9086, 0x9196],
  [0x1010, 0x3210, 0x5410, 0x3120, 0x5140, 0x4260, 0x6080, 0x6190, 0x3021, 0x5041, 0x5261,
   0x6181, 0x8581, 0x6091, 0x8491, 0x4062, 0x5162, 0x9582, 0x9492, 0x8084, 0x8194, 0x9186,
   0x9096],
  [0x3210, 0x7610, 0x3120, 0x8620, 0x4040, 0x4150, 0x8280, 0x7090, 0x3021, 0x9621, 0x7081,
   0x9281, 0x5042, 0x5152, 0x8082, 0x9092, 0x7654, 0x8664, 0x8584, 0x7494, 0x9665, 0x7485,
   0x9585, 0x8486, 0x9496],
  [0x1010, 0x3120, 0x4040, 0x4260, 0x8280, 0x8390, 0x3021, 0x4141, 0x4361, 0x8082, 0x8192,
   0x9084, 0x9194, 0x9286, 0x9396],
  [0x1010, 0x7610, 0x2020, 0x2130, 0x4040, 0x8640, 0x8480, 0x7090, 0x4141, 0x9641, 0x7081,
   0x9481, 0x7632, 0x5042, 0x8662, 0x8582, 0x7292, 0x5143, 0x9663, 0x7283, 0x9583, 0x8084,
   0x9094, 0x8286, 0x9296],
  [0x1010, 0x2020, 0x5420, 0x2130, 0x8640, 0x5060, 0x6080, 0x8480, 0x5431, 0x8741, 0x5161,
   0x7081, 0x8491, 0x5042, 0x9642, 0x6282, 0x9482, 0x5143, 0x9743, 0x7283, 0x9493, 0x8084,
   0x8194, 0x9086, 0x9196],
  [0x7610, 0x5420, 0x4040, 0x5060, 0x7180, 0x6190, 0x9821, 0x4141, 0x5161, 0x7081, 0x9581,
   0x6091, 0x8491, 0x8582, 0x9492, 0x8084, 0x8194, 0x9186, 0x9096],
  [0x1010, 0x3120, 0x5420, 0x7620, 0x8640, 0x5060, 0x8480, 0x7390, 0x3021, 0x5341, 0x5161,
   0x5042, 0x9642, 0x9482, 0x7192, 0x8084, 0x9394, 0x9086, 0x9196],
  [0x1010, 0x5420, 0x4040, 0x5060, 0x6080, 0x6190, 0x9821, 0x4141, 0x5161, 0x6181, 0x9581,
   0x6091, 0x8491, 0x8582, 0x9492, 0x8084, 0x8194, 0x9186, 0x9096],
  [0x1010, 0x5420, 0x4040, 0x5060, 0x6080, 0x6190, 0x9821, 0x4141, 0x5161, 0x6181, 0x9581,
   0x6091, 0x8491, 0x8582, 0x9492, 0x8084, 0x8194, 0x9186, 0x9096],
  [0x1010, 0x3210, 0x8710, 0x7520, 0x4040, 0x4260, 0x7280, 0x5190, 0x8290, 0x7390, 0x8521,
   0x4141, 0x4361, 0x5091, 0x7291, 0x7082, 0x8092, 0x9084, 0x9194, 0x9286, 0x9396],
  [0x3210, 0x3120, 0x8540, 0x8760, 0x7280, 0x5190, 0x3021, 0x9541, 0x9761, 0x5091, 0x7291,
   0x7082, 0x7192, 0x8084, 0x9094, 0x8286, 0x9296],
  [0x1010, 0x7520, 0x7630, 0x4040, 0x8540, 0x6180, 0x8480, 0x4141, 0x8641, 0x6081, 0x8491,
   0x9542, 0x4062, 0x7082, 0x9482, 0x9643, 0x4163, 0x7183, 0x9493, 0x8084, 0x8194, 0x9086,
   0x9196],
  [0x1010, 0x4320, 0x7520, 0x7630, 0x8540, 0x4060, 0x6180, 0x8380, 0x4331, 0x8641, 0x4161,
   0x6081, 0x8391, 0x4042, 0x9542, 0x7082, 0x9382, 0x4143, 0x9643, 0x7183, 0x9393, 0x8084,
   0x8194, 0x9086, 0x9196],
  [0x6510, 0x4320, 0x3040, 0x4060, 0x6180, 0x5190, 0x9821, 0x3141, 0x4161, 0x6081, 0x9481,
   0x5091, 0x8391, 0x8482, 0x9392, 0x8084, 0x8194, 0x9186, 0x9096],
  [0x7610, 0x6420, 0x4040, 0x7250, 0x8070, 0x8290, 0x7421, 0x4051, 0x6251, 0x9071, 0x9291,
   0x6042, 0x7052, 0x8474, 0x8694, 0x9475, 0x9695],
  [0x1010, 0x3210, 0x7610, 0x6420, 0x6240, 0x4150, 0x7250, 0x6350, 0x8070, 0x8290, 0x7421,
   0x4051, 0x6251, 0x8171, 0x8391, 0x6042, 0x7052, 0x9074, 0x9294, 0x9175, 0x9395],
  [0x3210, 0x3120, 0x4040, 0x4150, 0x7070, 0x7290, 0x3021, 0x8071, 0x8291, 0x6042, 0x6152,
   0x7474, 0x7694, 0x8475, 0x8695],
  [0x3210, 0x3120, 0x4040, 0x4150, 0x7070, 0x7290, 0x3021, 0x8071, 0x8291, 0x6042, 0x6152,
   0x7474, 0x7694, 0x8475, 0x8695],
  [0x3210, 0x3120, 0x6240, 0x6350, 0x8170, 0x8390, 0x3021, 0x8071, 0x8291, 0x6042, 0x6152,
   0x9074, 0x9294, 0x9175, 0x9395],
  [0x1010, 0x3120, 0x6240, 0x6350, 0x7070, 0x7290, 0x3021, 0x7171, 0x7391, 0x6042, 0x6152,
   0x9074, 0x9294, 0x9175, 0x9395],
  [0x3210, 0x3120, 0x6240, 0x4150, 0x8470, 0x8690, 0x3021, 0x4051, 0x6251, 0x9471, 0x9691,
   0x6042, 0x6152, 0x8074, 0x8294, 0x9075, 0x9295],
  [0x1010, 0x8740, 0x4150, 0x7070, 0x8470, 0x6521, 0x6431, 0x4051, 0x8751, 0x7171, 0x8571,
   0x6042, 0x9752, 0x9572, 0x7092, 0x6143, 0x9743, 0x9473, 0x7193, 0x8074, 0x9194, 0x8175,
   0x9095],
  [0x3210, 0x3120, 0x6240, 0x4150, 0x8470, 0x8690, 0x3021, 0x4051, 0x6251, 0x9471, 0x9691,
   0x6042, 0x6152, 0x8074, 0x8294, 0x9075, 0x9295],
  [0x3210, 0x3120, 0x6240, 0x4150, 0x7470, 0x7690, 0x3021, 0x4051, 0x6251, 0x8471, 0x8691,
   0x6042, 0x6152, 0x7074, 0x7294, 0x8075, 0x8295],
  [0x3210, 0x5410, 0x7610, 0x2020, 0x8640, 0x5050, 0x8470, 0x7390, 0x3021, 0x5041, 0x9641,
   0x9471, 0x7291, 0x5342, 0x5252, 0x8074, 0x9394, 0x9075, 0x9295],
  [0x3210, 0x3120, 0x8640, 0x8750, 0x7170, 0x6290, 0x3021, 0x7071, 0x7291, 0x9642, 0x9752,
   0x6092, 0x7192, 0x8074, 0x9094, 0x8175, 0x9195],
  [0x1010, 0x5410, 0x2020, 0x2130, 0x8640, 0x5050, 0x6070, 0x8470, 0x5041, 0x9641, 0x6171,
   0x9471, 0x5432, 0x8742, 0x5252, 0x7072, 0x8492, 0x5243, 0x9743, 0x7173, 0x9493, 0x8074,
   0x8294, 0x9075, 0x9295],
  [0x5410, 0x7620, 0x5140, 0x4150, 0x6070, 0x7090, 0x9821, 0x5041, 0x9741, 0x4051, 0x8651,
   0x6171, 0x7191, 0x8742, 0x9652, 0x8074, 0x9194, 0x8175, 0x9095],
  [0x5410, 0x2020, 0x2130, 0x4040, 0x7640, 0x4150, 0x8650, 0x7470, 0x8570, 0x5041, 0x4051,
   0x4242, 0x9642, 0x9472, 0x6092, 0x5243, 0x9653, 0x9573, 0x6193, 0x7074, 0x9094, 0x8075,
   0x9195],
  [0x3210, 0x2020, 0x3120, 0x5140, 0x5050, 0x3021, 0x2031, 0x5432, 0x7632, 0x8642, 0x5252,
   0x7172, 0x8492, 0x5243, 0x9643, 0x7073, 0x9493, 0x9174, 0x8294, 0x9075, 0x9295],
  [0x3210, 0x3120, 0x9640, 0x9750, 0x6270, 0x7190, 0x3021, 0x7271, 0x7091, 0x8642, 0x8752,
   0x6072, 0x7172, 0x8074, 0x9094, 0x8175, 0x9195],
  [0x1010, 0x9720, 0x9640, 0x4150, 0x7470, 0x6090, 0x9821, 0x4051, 0x9651, 0x8471, 0x6191,
   0x7642, 0x8652, 0x7074, 0x9094, 0x8075, 0x9195],
  [0x7610, 0x8620, 0x4040, 0x5050, 0x7570, 0x8490, 0x9621, 0x7471, 0x9491, 0x4242, 0x5252,
   0x8472, 0x9572, 0x8274, 0x8094, 0x9275, 0x9095],
  [0x7610, 0x8620, 0x6540, 0x7550, 0x6470, 0x8490, 0x9621, 0x7471, 0x9491, 0x8542, 0x9552,
   0x6074, 0x8094, 0x7075, 0x9095],
  [0x9810, 0x9630, 0x6470, 0x8490, 0x8631, 0x6541, 0x7551, 0x7471, 0x9491, 0x8543, 0x9553,
   0x6074, 0x8094, 0x7075, 0x9095],
  [0x4310, 0x8620, 0x5430, 0x4140, 0x5240, 0x4050, 0x3150, 0x8090, 0x6290, 0x4041, 0x3051,
   0x8072, 0x6092, 0x5143, 0x9853, 0x8173, 0x9493, 0x9074, 0x9294, 0x9175, 0x8495],
  [0x7610, 0x2020, 0x3040, 0x3150, 0x6070, 0x7170, 0x8270, 0x8090, 0x2121, 0x5331, 0x8631,
   0x3051, 0x5251, 0x7071, 0x8191, 0x5042, 0x5152, 0x5143, 0x9643, 0x8173, 0x9373, 0x6374,
   0x9194, 0x9275, 0x9095],
  [0x7610, 0x5320, 0x5240, 0x3150, 0x7170, 0x6290, 0x8621, 0x7071, 0x8091, 0x5042, 0x9852,
   0x6092, 0x9392, 0x9074, 0x9294, 0x9175, 0x8395],
  [0x1010, 0x2020, 0x5320, 0x8720, 0x5240, 0x3150, 0x7170, 0x8190, 0x2121, 0x8271, 0x8091,
   0x5042, 0x9752, 0x8172, 0x9372, 0x9274, 0x9094, 0x7375, 0x9195],
  [0x1010, 0x2020, 0x2130, 0x8630, 0x3040, 0x3150, 0x6070, 0x8190, 0x2121, 0x2031, 0x5331,
   0x3051, 0x5251, 0x8271, 0x8091, 0x5042, 0x5152, 0x5143, 0x9643, 0x8073, 0x9373, 0x6374,
   0x9194, 0x9275, 0x9095],
  [0x1010, 0x2020, 0x5240, 0x3150, 0x8370, 0x8590, 0x2121, 0x3051, 0x5251, 0x9371, 0x9591,
   0x5042, 0x5152, 0x8074, 0x8294, 0x9075, 0x9295],
  [0x1010, 0x2020, 0x8640, 0x8750, 0x7170, 0x6290, 0x2121, 0x7071, 0x7291, 0x9642, 0x9752,
   0x6092, 0x7192, 0x8074, 0x9094, 0x8175, 0x9195],
  [0x1010, 0x4310, 0x7610, 0x2020, 0x4140, 0x3150, 0x7170, 0x6290, 0x2121, 0x4041, 0x8741,
   0x3051, 0x8651, 0x7071, 0x7291, 0x9742, 0x9652, 0x6092, 0x7192, 0x8074, 0x9194, 0x8175,
   0x9095],
  [0x1010, 0x2020, 0x5240, 0x3150, 0x8570, 0x8390, 0x2121, 0x3051, 0x5251, 0x9571, 0x9391,
   0x5042, 0x5152, 0x8274, 0x8094, 0x9275, 0x9095],
  [0x1010, 0x2020, 0x2130, 0x7630, 0x8640, 0x3150, 0x8370, 0x7190, 0x2121, 0x5421, 0x7621,
   0x2031, 0x5331, 0x3051, 0x8651, 0x8471, 0x7091, 0x5042, 0x9652, 0x7172, 0x9472, 0x5143,
   0x9643, 0x7073, 0x9373, 0x8074, 0x9194, 0x8175, 0x9095],
  [0x1010, 0x9820, 0x9740, 0x8650, 0x6070, 0x7190, 0x7621, 0x6171, 0x7091, 0x8742, 0x9652,
   0x8174, 0x9194, 0x8075, 0x9095],
  [0x1010, 0x6510, 0x8710, 0x2020, 0x7540, 0x3150, 0x8550, 0x7650, 0x7370, 0x5290, 0x2121,
   0x3051, 0x7551, 0x8371, 0x6291, 0x9542, 0x9652, 0x5092, 0x6192, 0x7074, 0x9094, 0x8075,
   0x9195],
  [0x1010, 0x4310, 0x6510, 0x2020, 0x4140, 0x7540, 0x8640, 0x8550, 0x7370, 0x5290, 0x2121,
   0x4041, 0x8541, 0x8371, 0x6291, 0x9642, 0x9552, 0x5092, 0x6192, 0x7074, 0x9194, 0x8075,
   0x9095],
  [0x6510, 0x8720, 0x7540, 0x3150, 0x6170, 0x8390, 0x9721, 0x3051, 0x7551, 0x6071, 0x9391,
   0x8542, 0x9552, 0x7074, 0x8094, 0x7175, 0x9095],
  [0x1010, 0x6520, 0x7540, 0x3150, 0x7370, 0x6090, 0x9821, 0x3051, 0x9651, 0x8371, 0x6191,
   0x9542, 0x8652, 0x7074, 0x9094, 0x8075, 0x9195],
  [0x1010, 0x4310, 0x8710, 0x6520, 0x4140, 0x8550, 0x7370, 0x6090, 0x9721, 0x4041, 0x9641,
   0x8371, 0x6191, 0x7642, 0x9552, 0x7074, 0x9194, 0x8075, 0x9095],
  [0x1010, 0x4310, 0x9810, 0x9720, 0x4140, 0x7550, 0x5070, 0x8390, 0x8721, 0x4041, 0x7541,
   0x5171, 0x9391, 0x8542, 0x9552, 0x7174, 0x8094, 0x7075, 0x9095],
  [0x6510, 0x9720, 0x9540, 0x3150, 0x7370, 0x6190, 0x9821, 0x3051, 0x9551, 0x8371, 0x6091,
   0x7542, 0x8552, 0x7074, 0x9094, 0x8075, 0x9195],
  [0x4310, 0x6510, 0x8710, 0x9820, 0x4140, 0x9550, 0x7370, 0x6190, 0x9721, 0x4041, 0x9541,
   0x8371, 0x6091, 0x7542, 0x8552, 0x7074, 0x9194, 0x8075, 0x9095],
  [0x1010, 0x6510, 0x9810, 0x2020, 0x8540, 0x3150, 0x9550, 0x8650, 0x5270, 0x8390, 0x2121,
   0x3051, 0x8551, 0x6271, 0x9391, 0x7542, 0x7652, 0x5072, 0x6172, 0x7074, 0x8094, 0x7175,
   0x9095],
  [0x7610, 0x2020, 0x7430, 0x6240, 0x8060, 0x8480, 0x2031, 0x6431, 0x7241, 0x9061, 0x9481,
   0x6042, 0x8262, 0x8682, 0x7043, 0x9263, 0x9683],
  [0x1010, 0x5410, 0x7610, 0x6420, 0x2130, 0x7430, 0x6530, 0x6240, 0x8060, 0x8480, 0x2031,
   0x6431, 0x7241, 0x8161, 0x8581, 0x6042, 0x9062, 0x9482, 0x7043, 0x9163, 0x9583],
  [0x5410, 0x6420, 0x6530, 0x5140, 0x8160, 0x8580, 0x5041, 0x8061, 0x8481, 0x6042, 0x9062,
   0x9482, 0x6143, 0x9163, 0x9583],
  [0x1010, 0x6420, 0x6530, 0x5140, 0x7060, 0x7480, 0x5041, 0x7161, 0x7581, 0x6042, 0x8062,
   0x8482, 0x6143, 0x8163, 0x8583],
  [0x1010, 0x6420, 0x6530, 0x5140, 0x7060, 0x7480, 0x5041, 0x7161, 0x7581, 0x6042, 0x8062,
   0x8482, 0x6143, 0x8163, 0x8583],
  [0x3210, 0x3120, 0x2130, 0x8640, 0x6060, 0x8080, 0x3021, 0x9821, 0x2031, 0x7631, 0x9741,
   0x6161, 0x8181, 0x8742, 0x7062, 0x9182, 0x9643, 0x7163, 0x9083],
  [0x1010, 0x7620, 0x9830, 0x9740, 0x6060, 0x8180, 0x8641, 0x6161, 0x8081, 0x9642, 0x7062,
   0x9082, 0x8743, 0x7163, 0x9183],
  [0x1010, 0x3210, 0x2020, 0x3120, 0x8640, 0x6060, 0x8080, 0x3021, 0x2031, 0x9641, 0x6161,
   0x9081, 0x9832, 0x9742, 0x7162, 0x8282, 0x8743, 0x7063, 0x9283]
]

/-! ### Section 4: Decoding witnesses and reducing `(R_k, B)` to `70` canonical orbits -/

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

private def findPair28 (x y : Fin 8) : Fin 28 :=
  ((List.finRange 28).find? fun t ↦ pairs28Arr.getD t.val (0, 0) == (x, y)).getD 0

private lemma pairs28_find (x y : Fin 8) (hxy : x < y) :
    pairs28Arr.getD (findPair28 x y).val (0, 0) = (x, y) := by
  revert x y hxy; decide

private def findTriple56 (x y z : Fin 8) : Fin 56 :=
  ((List.finRange 56).find? fun t ↦ triples56Arr.getD t.val (0, 0, 0) == (x, y, z)).getD 0

private lemma triples56_find (x y z : Fin 8) (hxy : x < y) (hyz : y < z) :
    triples56Arr.getD (findTriple56 x y z).val (0, 0, 0) = (x, y, z) := by
  fin_cases x <;> (revert y z hxy hyz; decide)

private def findQuad70 (w x y z : Fin 8) : Fin 70 :=
  ((List.finRange 70).find? fun t ↦ quads70Arr.getD t.val (0, 0, 0, 0) == (w, x, y, z)).getD 0

private lemma quads70_find (w x y z : Fin 8) (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    quads70Arr.getD (findQuad70 w x y z).val (0, 0, 0, 0) = (w, x, y, z) := by
  fin_cases w <;> fin_cases x <;> (revert y z hwx hxy hyz; decide)

/-! ### Section 5: Normalizing `B` relative to `R_k` into `70` canonical orbits -/

private lemma forall_fin70 {P : Fin 70 → Prop}
    (h0 : ∀ s : Fin 24, P ⟨s.val, by omega⟩)
    (h1 : ∀ s : Fin 23, P ⟨s.val + 24, by omega⟩)
    (h2 : ∀ s : Fin 23, P ⟨s.val + 47, by omega⟩) : ∀ t : Fin 70, P t := fun t ↦ by
  by_cases ht1 : t.val < 24
  · exact h0 ⟨t.val, ht1⟩
  · by_cases ht2 : t.val < 47
    · have heq : (⟨(⟨t.val - 24, by omega⟩ : Fin 23).val + 24, by omega⟩ : Fin 70) = t :=
        Fin.ext (by dsimp; omega)
      exact heq ▸ h1 ⟨t.val - 24, by omega⟩
    · have heq : (⟨(⟨t.val - 47, by omega⟩ : Fin 23).val + 47, by omega⟩ : Fin 70) = t :=
        Fin.ext (by dsimp; omega)
      exact heq ▸ h2 ⟨t.val - 47, by omega⟩

private lemma forall_fin93 {P : Fin 93 → Prop}
    (h0 : ∀ s : Fin 16, P ⟨s.val, by omega⟩)
    (h1 : ∀ s : Fin 16, P ⟨s.val + 16, by omega⟩)
    (h2 : ∀ s : Fin 16, P ⟨s.val + 32, by omega⟩)
    (h3 : ∀ s : Fin 15, P ⟨s.val + 48, by omega⟩)
    (h4 : ∀ s : Fin 15, P ⟨s.val + 63, by omega⟩)
    (h5 : ∀ s : Fin 15, P ⟨s.val + 78, by omega⟩) : ∀ t : Fin 93, P t := fun t ↦ by
  by_cases ht1 : t.val < 16
  · exact h0 ⟨t.val, ht1⟩
  · by_cases ht2 : t.val < 32
    · have heq : (⟨(⟨t.val - 16, by omega⟩ : Fin 16).val + 16, by omega⟩ : Fin 93) = t :=
        Fin.ext (by dsimp; omega)
      exact heq ▸ h1 ⟨t.val - 16, by omega⟩
    · by_cases ht3 : t.val < 48
      · have heq : (⟨(⟨t.val - 32, by omega⟩ : Fin 16).val + 32, by omega⟩ : Fin 93) = t :=
          Fin.ext (by dsimp; omega)
        exact heq ▸ h2 ⟨t.val - 32, by omega⟩
      · by_cases ht4 : t.val < 63
        · have heq : (⟨(⟨t.val - 48, by omega⟩ : Fin 15).val + 48, by omega⟩ : Fin 93) = t :=
            Fin.ext (by dsimp; omega)
          exact heq ▸ h3 ⟨t.val - 48, by omega⟩
        · by_cases ht5 : t.val < 78
          · have heq : (⟨(⟨t.val - 63, by omega⟩ : Fin 15).val + 63, by omega⟩ : Fin 93) = t :=
              Fin.ext (by dsimp; omega)
            exact heq ▸ h4 ⟨t.val - 63, by omega⟩
          · have heq : (⟨(⟨t.val - 78, by omega⟩ : Fin 15).val + 78, by omega⟩ : Fin 93) = t :=
              Fin.ext (by dsimp; omega)
            exact heq ▸ h5 ⟨t.val - 78, by omega⟩

private def b0List93 (idx : ℕ) : List (Fin 8) :=
  if idx = 0 then List.finRange 8
  else if idx < 9 then
    (List.finRange 8).filter fun z ↦ z != ⟨(idx - 1) % 8, Nat.mod_lt _ (by decide)⟩
  else if idx < 37 then
    let p := pairs28Arr.getD (idx - 9) (0, 0)
    (List.finRange 8).filter fun z ↦ (z != p.1) && (z != p.2)
  else
    let p := triples56Arr.getD (idx - 37) (0, 0, 0)
    (List.finRange 8).filter fun z ↦ (z != p.1) && (z != p.2.1) && (z != p.2.2)

private lemma exists_b0Idx93 {B₀ : Finset (Fin 8)} (h5 : 5 ≤ B₀.card) :
    ∃ t : Fin 93, B₀ = (b0List93 t.val).toFinset := by
  let K : Finset (Fin 8) := Finset.univ \ B₀
  have hK_sum : K.card + B₀.card = 8 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B₀)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hlen := sortedList8_length K
  have hpw := sortedList8_pairwise K
  have hB₀_compl : ∀ z : Fin 8, z ∈ B₀ ↔ z ∉ K := fun z ↦ by simp [K]
  rcases hL : sortedList8 K with _ | ⟨x, _ | ⟨y, _ | ⟨w, _ | _⟩⟩⟩
  · refine ⟨0, ?_⟩
    have hK : K = ∅ := by rw [← sortedList8_toFinset K, hL]; rfl
    ext z; simp [b0List93, hB₀_compl, hK]
  · refine ⟨⟨1 + x.val, by omega⟩, ?_⟩
    have hK : K = {x} := by rw [← sortedList8_toFinset K, hL]; rfl
    ext z
    have ht1 : 1 + x.val < 9 := by omega
    have hmod : x.val % 8 = x.val := Nat.mod_eq_of_lt x.isLt
    simp [b0List93, ht1, hmod, hB₀_compl, hK]
  · have hxy : x < y := (List.pairwise_cons.mp (hL ▸ hpw)).1 y (by simp)
    let p := findPair28 x y
    have hp : pairs28Arr.getD p.val (0, 0) = (x, y) := pairs28_find x y hxy
    refine ⟨⟨9 + p.val, by omega⟩, ?_⟩
    have hK : K = {x, y} := by rw [← sortedList8_toFinset K, hL]; ext z; simp
    ext z
    have ht1 : ¬ 9 + p.val < 9 := by omega
    have ht2 : 9 + p.val < 37 := by omega
    have hsub : 9 + p.val - 9 = p.val := by omega
    simp [b0List93, ht1, ht2, hsub, hp, hB₀_compl, hK, not_or]
  · have hpw1 := List.pairwise_cons.mp (hL ▸ hpw)
    have hxy : x < y := hpw1.1 y (by simp)
    have hyw : y < w := (List.pairwise_cons.mp hpw1.2).1 w (by simp)
    let p := findTriple56 x y w
    have hp : triples56Arr.getD p.val (0, 0, 0) = (x, y, w) := triples56_find x y w hxy hyw
    refine ⟨⟨37 + p.val, by omega⟩, ?_⟩
    have hK : K = {x, y, w} := by rw [← sortedList8_toFinset K, hL]; ext z; simp
    ext z
    have ht1 : ¬ 37 + p.val < 9 := by omega
    have ht2 : ¬ 37 + p.val < 37 := by omega
    have hsub : 37 + p.val - 37 = p.val := by omega
    simp [b0List93, ht1, ht2, hsub, hp, hB₀_compl, hK, not_or, and_assoc]
  · rw [hL] at hlen; dsimp at hlen; omega

private def canonB0 (k : Fin 3) (c : Fin 6) : List (Fin 8) :=
  match k with
  | 0 => canonB0Arr0.getD c.val []
  | 1 => canonB0Arr1.getD c.val []
  | 2 => canonB0Arr2.getD c.val []

private def b0WitnessCode (k : Fin 3) (idx : ℕ) : ℕ :=
  match k with
  | 0 => b0WitnessArr0.getD idx 0
  | 1 => b0WitnessArr1.getD idx 0
  | 2 => b0WitnessArr2.getD idx 0

private def checkB0Witness (k : Fin 3) (idx : ℕ) : Bool :=
  let code := b0WitnessCode k idx
  let (e0, e1, e2, e3) := unpackCols code
  let sR := f16Mod (code / 65536)
  let sC := f16Mod (code / 1048576)
  let cid : Fin 6 := ⟨(code / 16777216) % 6, Nat.mod_lt _ (by decide)⟩
  checkAffLists e0 e1 e2 e3 sR (RList k) (RList k) &&
  checkPreserveLo e0 e1 e2 e3 sC &&
  checkAffLists e0 e1 e2 e3 sC ((b0List93 idx).map loEmb) ((canonB0 k cid).map loEmb)

private lemma b0Witness_ok (k : Fin 3) (t : Fin 93) : checkB0Witness k t.val = true := by
  fin_cases k <;> (revert t; apply forall_fin93 <;> decide)

private lemma RList_card10 (k : Fin 3) : (RList k).toFinset.card = 10 := by
  fin_cases k <;> decide

private lemma affEval_shift8_iff (x : Fin 8) (z : Fin 16) :
    affEval 1 2 4 8 8 z = loEmb x ↔ z = hiEmb x := by
  revert x z; decide

private lemma reduce_B_to_canonB0 (k : Fin 3) {T : Finset (Fin 16)} (hT : T.card = 10) :
    ∃ (cid : Fin 6) (T₆ : Finset (Fin 16)),
      DyadicIsotopic (RList k).toFinset T (RList k).toFinset T₆ ∧
        loSet T₆ = (canonB0 k cid).toFinset := by
  have hRk := RList_card10 k
  have hex5 : ∃ T₅ : Finset (Fin 16),
      DyadicIsotopic (RList k).toFinset T (RList k).toFinset T₅ ∧ 5 ≤ (loSet T₅).card := by
    by_cases h5 : 5 ≤ (loSet T).card
    · exact ⟨T, dyadicIsotopic_refl hRk hT, h5⟩
    · have hidR : (RList k).toFinset.image (affEval 1 2 4 8 0) = (RList k).toFinset := by
        ext z; simp [affEval_id_zero]
      let T₅ := T.image (affEval 1 2 4 8 8)
      refine ⟨T₅,
        dyadicIsotopic_of_biaffine hRk hT gl4_id_true (sR := 0) (sC := 8) hidR rfl, ?_⟩
      have hswap : loSet T₅ = hiSet T := by
        ext x
        simp only [loSet, hiSet, Finset.mem_filter, Finset.mem_univ, true_and, T₅, Finset.mem_image]
        constructor
        · rintro ⟨z, hz, hzx⟩; rwa [← (affEval_shift8_iff x z).mp hzx]
        · intro hx; exact ⟨hiEmb x, hx, (affEval_shift8_iff x (hiEmb x)).mpr rfl⟩
      have hsum := card_lo_add_hi T
      rw [hswap]; omega
  obtain ⟨T₅, hiso5, h5⟩ := hex5
  obtain ⟨t, ht⟩ := exists_b0Idx93 h5
  let code := b0WitnessCode k t.val
  rcases h_unp : unpackCols code with ⟨e0, e1, e2, e3⟩
  let sR := f16Mod (code / 65536)
  let sC := f16Mod (code / 1048576)
  let cid : Fin 6 := ⟨(code / 16777216) % 6, Nat.mod_lt _ (by decide)⟩
  have hok := b0Witness_ok k t
  simp only [checkB0Witness, Bool.and_eq_true] at hok
  rw [h_unp] at hok
  rcases hok with ⟨⟨hRk_aff, hpC⟩, hb0_aff⟩
  dsimp only at hRk_aff hpC hb0_aff
  obtain ⟨hGL, hRk_img⟩ := affImg_eq_toFinset_of_check hRk_aff
  obtain ⟨_, hb0_img⟩ := affImg_eq_toFinset_of_check hb0_aff
  let T₆ := T₅.image (affEval e0 e1 e2 e3 sC)
  have hiso6 := dyadicIsotopic_of_biaffine hRk hiso5.2.2.2.1 hGL
    (sR := sR) (sC := sC) (T' := T₆) hRk_img rfl
  refine ⟨cid, T₆, dyadicIsotopic_trans hiso5 hiso6, ?_⟩
  have hlo_img : (loSet T₆).image loEmb = ((canonB0 k cid).toFinset).image loEmb := by
    have hlo_char : ∀ S : Finset (Fin 16),
        (loSet S).image loEmb = S.filter (fun z ↦ z.val < 8) := fun S ↦ by
      ext z
      simp only [loSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨hxz ▸ hx, hxz ▸ x.isLt⟩,
        fun ⟨hz, hlt⟩ ↦ ⟨⟨z.val, hlt⟩, hz, rfl⟩⟩
    have hmap_to : ∀ L : List (Fin 8), L.toFinset.image loEmb = (L.map loEmb).toFinset :=
      fun L ↦ by ext z; simp
    rw [hmap_to, ← hb0_img, ← hmap_to, ← ht, hlo_char T₆, hlo_char T₅]
    simp only [checkPreserveLo, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
      decide_eq_decide] at hpC
    ext z
    simp only [T₆, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨w, hw, hwz⟩, hlt⟩ ↦ ⟨w, ⟨hw, (hpC.2 w (List.mem_finRange w)).mp (hwz ▸ hlt)⟩, hwz⟩,
      fun ⟨w, ⟨hw, hlt⟩, hwz⟩ ↦ ⟨⟨w, hw, hwz⟩, hwz ▸ (hpC.2 w (List.mem_finRange w)).mpr hlt⟩⟩
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp (hlo_img ▸ Finset.mem_image_of_mem loEmb hx) with ⟨y, hy, hyx⟩
    exact (loEmb_inj hyx) ▸ hy
  · intro hx
    rcases Finset.mem_image.mp (hlo_img.symm ▸ Finset.mem_image_of_mem loEmb hx) with ⟨y, hy, hyx⟩
    exact (loEmb_inj hyx) ▸ hy

private def b1List (c : Fin 6) (idx : ℕ) : List (Fin 8) :=
  match c with
  | 0 => let p := pairs28Arr.getD idx (0, 0); [p.1, p.2]
  | 1 => let p := triples56Arr.getD idx (0, 0, 0); [p.1, p.2.1, p.2.2]
  | 2 => let p := quads70Arr.getD idx (0, 0, 0, 0); [p.1, p.2.1, p.2.2.1, p.2.2.2]
  | 3 => let p := quads70Arr.getD idx (0, 0, 0, 0); [p.1, p.2.1, p.2.2.1, p.2.2.2]
  | 4 =>
    let p := triples56Arr.getD idx (0, 0, 0)
    (List.finRange 8).filter fun u ↦ (u != p.1) && (u != p.2.1) && (u != p.2.2)
  | 5 =>
    let p := triples56Arr.getD idx (0, 0, 0)
    (List.finRange 8).filter fun u ↦ (u != p.1) && (u != p.2.1) && (u != p.2.2)

private def b1Bound : Fin 6 → ℕ
  | 0 => 28 | 1 => 56 | 2 => 70 | 3 => 70 | 4 => 56 | 5 => 56

private def b1WitnessCode (k : Fin 3) (c : Fin 6) (idx : ℕ) : ℕ :=
  match k, c with
  | 0, 0 => b1WitnessArr_0_0.getD idx 0 | 0, 1 => b1WitnessArr_0_1.getD idx 0
  | 0, 2 => b1WitnessArr_0_2.getD idx 0 | 0, 3 => b1WitnessArr_0_3.getD idx 0
  | 0, 4 => b1WitnessArr_0_4.getD idx 0 | 0, 5 => b1WitnessArr_0_5.getD idx 0
  | 1, 0 => b1WitnessArr_1_0.getD idx 0 | 1, 1 => b1WitnessArr_1_1.getD idx 0
  | 1, 2 => b1WitnessArr_1_2.getD idx 0 | 1, 3 => b1WitnessArr_1_3.getD idx 0
  | 1, 4 => b1WitnessArr_1_4.getD idx 0 | 1, 5 => b1WitnessArr_1_5.getD idx 0
  | 2, 0 => b1WitnessArr_2_0.getD idx 0 | 2, 1 => b1WitnessArr_2_1.getD idx 0
  | 2, 2 => b1WitnessArr_2_2.getD idx 0 | 2, 3 => b1WitnessArr_2_3.getD idx 0
  | 2, 4 => b1WitnessArr_2_4.getD idx 0 | 2, 5 => b1WitnessArr_2_5.getD idx 0

private def checkB1Witness (k : Fin 3) (c : Fin 6) (idx : ℕ) : Bool :=
  let code := b1WitnessCode k c idx
  let (e0, e1, e2, e3) := unpackCols code
  let sR := f16Mod (code / 65536)
  let sC := f16Mod (code / 1048576)
  let pid : Fin 70 := ⟨(code / 16777216) % 70, Nat.mod_lt _ (by decide)⟩
  let cp := canonPairsArr.getD pid.val (0, [])
  (cp.1 == k) &&
  checkAffLists e0 e1 e2 e3 sR (RList k) (RList k) &&
  checkAffLists e0 e1 e2 e3 sC ((canonB0 k c).map loEmb ++ (b1List c idx).map hiEmb) cp.2

private lemma b1Witness_ok_28 (k : Fin 3) (t : Fin 28) : checkB1Witness k 0 t.val = true := by
  fin_cases k <;> (revert t; decide)

private lemma b1Witness_ok_56_1 (k : Fin 3) (t : Fin 56) : checkB1Witness k 1 t.val = true := by
  fin_cases k <;> (revert t; decide)

private lemma b1Witness_ok_70_2 (k : Fin 3) (t : Fin 70) : checkB1Witness k 2 t.val = true := by
  fin_cases k <;> (revert t; apply forall_fin70 <;> decide)

private lemma b1Witness_ok_70_3 (k : Fin 3) (t : Fin 70) : checkB1Witness k 3 t.val = true := by
  fin_cases k <;> (revert t; apply forall_fin70 <;> decide)

private lemma b1Witness_ok_56_4 (k : Fin 3) (t : Fin 56) : checkB1Witness k 4 t.val = true := by
  fin_cases k <;> (revert t; decide)

private lemma b1Witness_ok_56_5 (k : Fin 3) (t : Fin 56) : checkB1Witness k 5 t.val = true := by
  fin_cases k <;> (revert t; decide)

private lemma canonB0_card0 (k : Fin 3) : (canonB0 k 0).toFinset.card = 8 := by
  fin_cases k <;> decide

private lemma canonB0_card1 (k : Fin 3) : (canonB0 k 1).toFinset.card = 7 := by
  fin_cases k <;> decide

private lemma canonB0_card2 (k : Fin 3) : (canonB0 k 2).toFinset.card = 6 := by
  fin_cases k <;> decide

private lemma canonB0_card3 (k : Fin 3) : (canonB0 k 3).toFinset.card = 6 := by
  fin_cases k <;> decide

private lemma canonB0_card4 (k : Fin 3) : (canonB0 k 4).toFinset.card = 5 := by
  fin_cases k <;> decide

private lemma canonB0_card5 (k : Fin 3) : (canonB0 k 5).toFinset.card = 5 := by
  fin_cases k <;> decide

private lemma c_fin6_cases (c : Fin 6) :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by
  revert c; decide

private lemma exists_b1Idx (k : Fin 3) (c : Fin 6) {T : Finset (Fin 16)}
    (hT : T.card = 10) (hlo : loSet T = (canonB0 k c).toFinset) :
    ∃ (t : Fin (b1Bound c)),
      hiSet T = (b1List c t.val).toFinset ∧ checkB1Witness k c t.val = true := by
  have hsum := card_lo_add_hi T
  rw [hT, hlo] at hsum
  have hlen := sortedList8_length (hiSet T)
  have hpw := sortedList8_pairwise (hiSet T)
  rcases c_fin6_cases c with rfl | rfl | rfl | rfl | rfl | rfl
  · have hc0 := canonB0_card0 k
    have hb2 : (sortedList8 (hiSet T)).length = 2 := by rw [hc0] at hsum; rw [hlen]; omega
    rcases hL : sortedList8 (hiSet T) with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> (rw [hL] at hb2; cases hb2)
    have hxy : x < y := (List.pairwise_cons.mp (hL ▸ hpw)).1 y (by simp)
    let p := findPair28 x y
    refine ⟨p, ?_, b1Witness_ok_28 k p⟩
    rw [← sortedList8_toFinset (hiSet T), hL]
    congr 1; simp only [b1List]; rw [pairs28_find x y hxy]
  · have hc1 := canonB0_card1 k
    have hb3 : (sortedList8 (hiSet T)).length = 3 := by rw [hc1] at hsum; rw [hlen]; omega
    rcases hL : sortedList8 (hiSet T) with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;>
      (rw [hL] at hb3; cases hb3)
    have hpw1 := List.pairwise_cons.mp (hL ▸ hpw)
    let p := findTriple56 x y z
    refine ⟨p, ?_, b1Witness_ok_56_1 k p⟩
    rw [← sortedList8_toFinset (hiSet T), hL]
    congr 1; simp only [b1List]
    rw [triples56_find x y z (hpw1.1 y (by simp)) ((List.pairwise_cons.mp hpw1.2).1 z (by simp))]
  · have hc2 := canonB0_card2 k
    have hb4 : (sortedList8 (hiSet T)).length = 4 := by rw [hc2] at hsum; rw [hlen]; omega
    rcases hL : sortedList8 (hiSet T) with _ | ⟨w, _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩⟩ <;>
      (rw [hL] at hb4; cases hb4)
    have hpw1 := List.pairwise_cons.mp (hL ▸ hpw)
    have hpw2 := List.pairwise_cons.mp hpw1.2
    have hpw3 := List.pairwise_cons.mp hpw2.2
    let p := findQuad70 w x y z
    refine ⟨p, ?_, b1Witness_ok_70_2 k p⟩
    rw [← sortedList8_toFinset (hiSet T), hL]
    congr 1; simp only [b1List]
    rw [quads70_find w x y z (hpw1.1 x (by simp)) (hpw2.1 y (by simp)) (hpw3.1 z (by simp))]
  · have hc3 := canonB0_card3 k
    have hb4 : (sortedList8 (hiSet T)).length = 4 := by rw [hc3] at hsum; rw [hlen]; omega
    rcases hL : sortedList8 (hiSet T) with _ | ⟨w, _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩⟩ <;>
      (rw [hL] at hb4; cases hb4)
    have hpw1 := List.pairwise_cons.mp (hL ▸ hpw)
    have hpw2 := List.pairwise_cons.mp hpw1.2
    have hpw3 := List.pairwise_cons.mp hpw2.2
    let p := findQuad70 w x y z
    refine ⟨p, ?_, b1Witness_ok_70_3 k p⟩
    rw [← sortedList8_toFinset (hiSet T), hL]
    congr 1; simp only [b1List]
    rw [quads70_find w x y z (hpw1.1 x (by simp)) (hpw2.1 y (by simp)) (hpw3.1 z (by simp))]
  · have hc4 := canonB0_card4 k
    let K := Finset.univ \ hiSet T
    have hK3 : (sortedList8 K).length = 3 := by
      rw [sortedList8_length]
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (hiSet T))
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hs' : K.card + (hiSet T).card = 8 := hs
      rw [hc4] at hsum; omega
    have hpwK := sortedList8_pairwise K
    rcases hL : sortedList8 K with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;>
      (rw [hL] at hK3; cases hK3)
    have hpw1 := List.pairwise_cons.mp (hL ▸ hpwK)
    let p := findTriple56 x y z
    have hp : triples56Arr.getD p.val (0, 0, 0) = (x, y, z) :=
      triples56_find x y z (hpw1.1 y (by simp)) ((List.pairwise_cons.mp hpw1.2).1 z (by simp))
    have hK_eq : K = {x, y, z} := by rw [← sortedList8_toFinset K, hL]; ext u; simp
    refine ⟨p, ?_, b1Witness_ok_56_4 k p⟩
    ext u
    have hu_iff : u ∈ hiSet T ↔ u ∉ K := by simp [K]
    rw [hu_iff, hK_eq]
    simp only [b1List, hp, List.mem_toFinset, List.mem_filter, List.mem_finRange,
      Bool.and_eq_true, bne_iff_ne, ne_eq, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have hc5 := canonB0_card5 k
    let K := Finset.univ \ hiSet T
    have hK3 : (sortedList8 K).length = 3 := by
      rw [sortedList8_length]
      have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (hiSet T))
      rw [Finset.card_univ, Fintype.card_fin] at hs
      have hs' : K.card + (hiSet T).card = 8 := hs
      rw [hc5] at hsum; omega
    have hpwK := sortedList8_pairwise K
    rcases hL : sortedList8 K with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;>
      (rw [hL] at hK3; cases hK3)
    have hpw1 := List.pairwise_cons.mp (hL ▸ hpwK)
    let p := findTriple56 x y z
    have hp : triples56Arr.getD p.val (0, 0, 0) = (x, y, z) :=
      triples56_find x y z (hpw1.1 y (by simp)) ((List.pairwise_cons.mp hpw1.2).1 z (by simp))
    have hK_eq : K = {x, y, z} := by rw [← sortedList8_toFinset K, hL]; ext u; simp
    refine ⟨p, ?_, b1Witness_ok_56_5 k p⟩
    ext u
    have hu_iff : u ∈ hiSet T ↔ u ∉ K := by simp [K]
    rw [hu_iff, hK_eq]
    simp only [b1List, hp, List.mem_toFinset, List.mem_filter, List.mem_finRange,
      Bool.and_eq_true, bne_iff_ne, ne_eq, Finset.mem_insert, Finset.mem_singleton]
    tauto

private lemma classify_Rk_pair_into_70 (k : Fin 3) {T₄ : Finset (Fin 16)} (hT₄ : T₄.card = 10) :
    ∃ pid : Fin 70,
      DyadicIsotopic (RList k).toFinset T₄
        (RList (canonPairsArr.getD pid.val (0, [])).1).toFinset
        (canonPairsArr.getD pid.val (0, [])).2.toFinset := by
  have hisoA : DyadicIsotopic (RList k).toFinset T₄ (RList k).toFinset T₄ :=
    dyadicIsotopic_refl (RList_card10 k) hT₄
  obtain ⟨cid, T₆, hisoB0, hlo6⟩ := reduce_B_to_canonB0 k hisoA.2.2.2.1
  have hiso1 := dyadicIsotopic_trans hisoA hisoB0
  obtain ⟨t, hhi6, hok⟩ := exists_b1Idx k cid hiso1.2.2.2.1 hlo6
  let code := b1WitnessCode k cid t.val
  rcases h_unp : unpackCols code with ⟨e0, e1, e2, e3⟩
  let sR := f16Mod (code / 65536)
  let sC := f16Mod (code / 1048576)
  let pid : Fin 70 := ⟨(code / 16777216) % 70, Nat.mod_lt _ (by decide)⟩
  simp only [checkB1Witness, Bool.and_eq_true, beq_iff_eq] at hok
  rw [h_unp] at hok
  rcases hok with ⟨⟨hcp_k, hRk_aff⟩, hC_aff⟩
  obtain ⟨hGL, hRk_img⟩ := affImg_eq_toFinset_of_check hRk_aff
  obtain ⟨_, hC_img⟩ := affImg_eq_toFinset_of_check hC_aff
  have hT₆_eq : T₆ = ((canonB0 k cid).map loEmb ++ (b1List cid t.val).map hiEmb).toFinset := by
    rw [eq_lo_union_hi T₆, hlo6, hhi6, lo_hi_toFinset]
  rw [← hT₆_eq] at hC_img
  refine ⟨pid, ?_⟩
  rw [hcp_k]
  exact dyadicIsotopic_trans hiso1
    (dyadicIsotopic_of_biaffine hiso1.2.2.1 hiso1.2.2.2.1 hGL
      (sR := sR) (sC := sC) hRk_img hC_img)

/-! ### Section 6: Refuting the `69` non-Yiu orbits and proving main uniqueness -/

private def canonMat (idx : ℕ) : Matrix (Fin 10) (Fin 10) (Fin 16) :=
  let cp := canonPairsArr.getD idx (0, [])
  let u : Fin 10 → Fin 16 := fun i ↦ (RList cp.1).getD i.val 0
  let v : Fin 10 → Fin 16 := fun j ↦ cp.2.getD j.val 0
  dyadicIntercalateMatrix (n := 4) u v

private def checkCanonPair (pid : Fin 70) : Bool :=
  let cp := canonPairsArr.getD pid.val (0, [])
  (RList cp.1).length == 10 && listNodup16 (RList cp.1) &&
    (cp.2.length == 10) && listNodup16 cp.2

private lemma canonPairs_props_bool (pid : Fin 70) : checkCanonPair pid = true := by
  revert pid; apply forall_fin70 <;> decide

private lemma forall_fin69 {P : Fin 69 → Prop}
    (h0 : ∀ s : Fin 12, P ⟨s.val, by omega⟩)
    (h1 : ∀ s : Fin 12, P ⟨s.val + 12, by omega⟩)
    (h2 : ∀ s : Fin 12, P ⟨s.val + 24, by omega⟩)
    (h3 : ∀ s : Fin 11, P ⟨s.val + 36, by omega⟩)
    (h4 : ∀ s : Fin 11, P ⟨s.val + 47, by omega⟩)
    (h5 : ∀ s : Fin 11, P ⟨s.val + 58, by omega⟩) : ∀ r : Fin 69, P r := fun r ↦ by
  by_cases hr1 : r.val < 12
  · exact h0 ⟨r.val, hr1⟩
  · by_cases hr2 : r.val < 24
    · have heq : (⟨(⟨r.val - 12, by omega⟩ : Fin 12).val + 12, by omega⟩ : Fin 69) = r :=
        Fin.ext (by dsimp; omega)
      exact heq ▸ h1 ⟨r.val - 12, by omega⟩
    · by_cases hr3 : r.val < 36
      · have heq : (⟨(⟨r.val - 24, by omega⟩ : Fin 12).val + 24, by omega⟩ : Fin 69) = r :=
          Fin.ext (by dsimp; omega)
        exact heq ▸ h2 ⟨r.val - 24, by omega⟩
      · by_cases hr4 : r.val < 47
        · have heq : (⟨(⟨r.val - 36, by omega⟩ : Fin 11).val + 36, by omega⟩ : Fin 69) = r :=
            Fin.ext (by dsimp; omega)
          exact heq ▸ h3 ⟨r.val - 36, by omega⟩
        · by_cases hr5 : r.val < 58
          · have heq : (⟨(⟨r.val - 47, by omega⟩ : Fin 11).val + 47, by omega⟩ : Fin 69) = r :=
              Fin.ext (by dsimp; omega)
            exact heq ▸ h4 ⟨r.val - 47, by omega⟩
          · have heq : (⟨(⟨r.val - 58, by omega⟩ : Fin 11).val + 58, by omega⟩ : Fin 69) = r :=
              Fin.ext (by dsimp; omega)
            exact heq ▸ h5 ⟨r.val - 58, by omega⟩

private lemma unsignable_cycles_ok (r : Fin 69) :
    checkRectCycle (canonMat (r.val + 1)) (unsignableCyclesArr.getD r.val []) = true := by
  revert r; apply forall_fin69 <;> decide

private lemma canonMat_zero_eq_yiu : canonMat 0 = yiuIntercalateMatrix := by
  ext i j
  revert i j; decide

private lemma list_getD_eq_getElem : ∀ (L : List (Fin 16)) (n : ℕ) (hn : n < L.length),
    L.getD n 0 = L[n]
  | [], _, hn => absurd hn (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, hn => list_getD_eq_getElem xs n (Nat.lt_of_succ_lt_succ hn)

private lemma list10_enum_props {L : List (Fin 16)} (hlen : L.length = 10) (hnd : L.Nodup) :
    Function.Injective (fun i : Fin 10 ↦ L.getD i.val 0) ∧
      Finset.univ.image (fun i : Fin 10 ↦ L.getD i.val 0) = L.toFinset := by
  have hget : ∀ i : Fin 10, L.getD i.val 0 = L[i.val]'(by omega) := fun i ↦
    list_getD_eq_getElem L i.val (by omega)
  have hinj : Function.Injective (fun i : Fin 10 ↦ L.getD i.val 0) := fun i₁ i₂ h ↦ by
    dsimp only at h
    rw [hget i₁, hget i₂] at h
    have hidx : (⟨i₁.val, by omega⟩ : Fin L.length) = ⟨i₂.val, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) h
    exact Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hidx)
  refine ⟨hinj, Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_⟩
  · rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
    rw [hget i]
    exact List.mem_toFinset.mpr (List.getElem_mem _)
  · rw [Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hnd,
      Finset.card_univ, Fintype.card_fin, hlen]

/-- Every consistently signed `10 × 10` dyadic intercalate matrix over `Fin 16` is isotopic via row
and column permutations and a permutation of `Fin 16` to `Matrix.yiuIntercalateMatrix`. -/
theorem dyadicIntercalateMatrix_ten_sixteen_unique_of_isConsistentlySigned
    {u v : Fin 10 → Fin 16} {ε : Fin 10 → Fin 10 → ℤ}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hε : (dyadicIntercalateMatrix (n := 4) u v).IsConsistentlySigned ε) :
    ∃ (p q : Equiv.Perm (Fin 10)) (σ : Equiv.Perm (Fin 16)),
      ∀ i j, dyadicIntercalateMatrix (n := 4) u v i j =
        σ (yiuIntercalateMatrix (p i) (q j)) := by
  obtain ⟨k, u₁, v₁, p₁, q₁, σ₁, hu₁, hv₁, hu₁_img, hM₁⟩ := exists_dyadicTenOrbitRep hu hv
  have hT₁ : (Finset.univ.image v₁).card = 10 := by
    rw [Finset.card_image_of_injective _ hv₁]; decide
  obtain ⟨pid, hiso⟩ := classify_Rk_pair_into_70 k hT₁
  have hcp := canonPairs_props_bool pid
  simp only [checkCanonPair, Bool.and_eq_true, beq_iff_eq] at hcp
  rcases hcp with ⟨⟨⟨hr_len, hr_nd0⟩, hc_len⟩, hc_nd0⟩
  obtain ⟨hur, hur_img⟩ := list10_enum_props hr_len (listNodup16_nodup _ hr_nd0)
  obtain ⟨hvc, hvc_img⟩ := list10_enum_props hc_len (listNodup16_nodup _ hc_nd0)
  obtain ⟨p₂, q₂, σ₂, hM₂⟩ := hiso.2.2.2.2 u₁ v₁ _ _ hu₁ hv₁ hur hvc hu₁_img rfl hur_img hvc_img
  let p : Equiv.Perm (Fin 10) := p₁.trans p₂
  let q : Equiv.Perm (Fin 10) := q₁.trans q₂
  let σ : Equiv.Perm (Fin 16) := σ₂.trans σ₁
  have hM : ∀ i j, dyadicIntercalateMatrix (n := 4) u v i j =
      σ (canonMat pid.val (p i) (q j)) := fun i j ↦ by
    rw [hM₁ i j, hM₂ (p₁ i) (q₁ j)]; rfl
  by_cases hpid0 : pid.val = 0
  · refine ⟨p, q, σ, fun i j ↦ ?_⟩
    rw [hM i j, hpid0, canonMat_zero_eq_yiu]
  · exfalso
    let r : Fin 69 := ⟨pid.val - 1, by omega⟩
    have hr_pid : r.val + 1 = pid.val := by dsimp [r]; omega
    let ε' : Fin 10 → Fin 10 → ℤ := fun i j ↦ ε (p.symm i) (q.symm j)
    have hsub := hε.submatrix p.symm.injective q.symm.injective
    have hmap := hsub.map σ.symm.injective
    have hmat_eq : ((dyadicIntercalateMatrix (n := 4) u v).submatrix p.symm q.symm).map σ.symm =
        canonMat (r.val + 1) := by
      rw [hr_pid]
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.map_apply, Matrix.submatrix_apply, hM,
        p.apply_symm_apply, q.apply_symm_apply, σ.symm_apply_apply]
    rw [hmat_eq] at hmap
    exact not_isConsistentlySigned_of_checkRectCycle (unsignable_cycles_ok r) ε' hmap

end DyadicSigningObstruction

end Matrix

end
