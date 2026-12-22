module

public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Order.Atoms

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Order.Zorn

/-!
# Hyperideals, Radicals, and $n$-ary $S$-Primary Structures in Krasner $(m, n)$-Hyperrings

This module develops the ideal theory of commutative Krasner $(m, n)$-hyperrings
(`CommKrasnerMNHyperring A m n`), covering:

1. **Two-slot reduction of $m$-ary hyperaddition and $n$-ary multiplication**: proving via
   `CanonicalNAryHypergroup.hadd_assoc` that every $m$-ary hypersum `hadd v` lies in nested binary
   hyperadditions `haddTwo`, and via `CommKrasnerMNHyperring.hmul_eq_foldr` that $n$-ary products
   reduce to iterated binary multiplications `mulTwo`.
2. **Hyperideals (`MNHyperideal A`) and complete lattice structure**: `SetLike`, `PartialOrder`,
   two-slot constructor `MNHyperideal.ofHaddTwo`, `CompleteLattice (MNHyperideal A)`, Galois
   insertion `MNHyperideal.giSpan` for `MNHyperideal.span`, principal hyperideals
   `MNHyperideal.principal`, colon hyperideals `MNHyperideal.colon`, and $n$-ary hyperideal
   products `MNHyperideal.naryProd`.
3. **Prime hyperideals and radicals (`MNHyperideal.IsPrime`, `MNHyperideal.rad`)**: elementwise
   and two-slot characterizations of primeness, Krull's radical theorem `MNHyperideal.mem_rad_iff`
   via Zorn's lemma, Ameri–Norouzi's $n$-ary radical characterization
   `MNHyperideal.mem_rad_iff_nary`, and compatibility of `rad` with finite intersections and
   $n$-ary products.
4. **$n$-ary multiplicative sets and $S$-prime / $S$-primary structures**:
   `IsNAryMultiplicative`, radical disjointness `disjoint_rad_of_disjoint`, $n$-ary prime
   (`IsNAryPrime`), weak and strict $n$-ary primary (`IsNAryPrimary`, `IsStrictNAryPrimary`),
   $n$-ary $S$-prime (`IsNArySPrime`), and weak and strict $n$-ary $S$-primary
   (`IsNArySPrimary`, `IsStrictNArySPrimary`) hyperideals, together with concrete witnesses over
   `DiscreteMN ℤ m n`.

## Main declarations

- `MNHyperideal`, `MNHyperideal.ofHaddTwo`, `MNHyperideal.instCompleteLattice`,
  `MNHyperideal.span`, `MNHyperideal.giSpan`, `MNHyperideal.principal`, `MNHyperideal.colon`,
  `MNHyperideal.naryProd`: hyperideals of a commutative Krasner $(m, n)$-hyperring and their
  lattice and algebraic operations.
- `MNHyperideal.IsPrime`, `MNHyperideal.isPrime_iff_forall_hmul`,
  `MNHyperideal.isPrime_iff_mulTwo`, `MNHyperideal.rad`, `MNHyperideal.mem_rad_iff`,
  `MNHyperideal.mem_rad_iff_nary`: prime hyperideals and radical characterizations.
- `IsNAryMultiplicative`, `mpow_mem_of_isNAryMultiplicative`, `disjoint_rad_of_disjoint`,
  `MNHyperideal.IsNAryPrime`, `MNHyperideal.IsNAryPrimary`,
  `MNHyperideal.IsStrictNAryPrimary`, `MNHyperideal.IsNArySPrime`,
  `MNHyperideal.IsNArySPrimary`, `MNHyperideal.IsStrictNArySPrimary`: $n$-ary multiplicative
  subsets and $n$-ary prime, primary, $S$-prime, and $S$-primary hyperideal predicates.

## References

* Mahdi Anbarloei, *On weakly S-primary hyyperideals*, arXiv:2408.01758 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Two-Slot Calculus for $m$-ary Hyperaddition and $n$-ary Multiplication -/

namespace CanonicalNAryHypergroup
open NAryHyperAdd

section TwoSlotCalculus
variable {A : Type*} {m : ℕ} [CanonicalNAryHypergroup A m]

private lemma hadd_subset_of_haddTwo_aux (S : Set A) (hzero : (0 : A) ∈ S)
    (hhadd : ∀ {a b : A}, a ∈ S → b ∈ S → haddTwo a b ⊆ S) :
    ∀ (k : ℕ) (_hk2 : 2 ≤ k) (_hkm : k ≤ m) (u : Fin m → A),
      (∀ i, u i ∈ S) → (∀ i : Fin m, k ≤ i.val → u i = 0) → hadd u ⊆ S := by
  intro k
  induction k with
  | zero => intro hk2; omega
  | succ k ih =>
      intro hk2 hkm u huS hu0
      have hm : 2 ≤ m := two_le_add A
      by_cases hk1 : k = 1
      · subst hk1
        have hu_eq : u = NAry.twoSlot m (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) 0 := by
          ext i; rw [NAry.twoSlot_apply]; split_ifs with h0 h1
          · rw [(Fin.ext h0 : i = ⟨0, by omega⟩)]
          · rw [(Fin.ext h1 : i = ⟨1, by omega⟩)]
          · exact hu0 i (by omega)
        rw [hu_eq, ← haddTwo_def]
        exact hhadd (huS ⟨0, by omega⟩) (huS ⟨1, by omega⟩)
      · let ik : Fin m := ⟨k, by omega⟩
        let im1 : Fin m := ⟨m - 1, by omega⟩
        let i₀ : Fin m := ⟨0, by omega⟩
        let a : A := u ik
        let u' : Fin m → A := Function.update u ik 0
        have hu'S : ∀ i, u' i ∈ S := fun i ↦ by
          rcases eq_or_ne i ik with rfl | hi
          · simpa [u'] using hzero
          · simpa [u', hi] using huS i
        have hu'0 : ∀ i : Fin m, k ≤ i.val → u' i = 0 := fun i hik ↦ by
          rcases eq_or_ne i ik with rfl | hi
          · simp [u']
          · have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
            simpa [u', hi] using hu0 i (by omega)
        have ihu' : hadd u' ⊆ S := ih (by omega) (by omega) u' hu'S hu'0
        let w : Fin (2 * m - 1) → A := fun t ↦
          if ht : t.val < m then u' ⟨t.val, ht⟩ else if t.val = m then a else 0
        have hassoc := hadd_assoc i₀ im1 (Fin.mk_lt_mk.mpr (by omega)) w
        have hleft : NAry.hyperopAssocSlice i₀ hadd w ⊆ S := by
          intro z hz
          rw [NAry.mem_hyperopAssocSlice_iff] at hz
          rcases hz with ⟨y, hy, hz⟩
          have hinner : (fun r : Fin m ↦ w ⟨i₀.val + r.val, by omega⟩) = u' := by
            ext r; have hr : i₀.val + r.val < m := by dsimp [i₀]; omega
            simp only [w, hr, ↓reduceDIte]; congr 1; ext; dsimp [i₀]; omega
          have hyS : y ∈ S := ihu' (hinner ▸ hy)
          have houter : (fun r : Fin m ↦
              if r.val < i₀.val then w ⟨r.val, by omega⟩
              else if r.val = i₀.val then y
              else w ⟨r.val + m - 1, by omega⟩) = NAry.twoSlot m y a 0 := by
            ext r; rw [NAry.twoSlot_apply]; dsimp only [i₀, w]
            split_ifs <;> first | rfl | omega
          rw [houter, ← haddTwo_def] at hz
          exact hhadd hyS (huS ik) hz
        intro z hz
        apply hleft
        rw [hassoc, NAry.mem_hyperopAssocSlice_iff]
        refine ⟨a, ?_, ?_⟩
        · have hinner : (fun r : Fin m ↦ w ⟨im1.val + r.val, by omega⟩) =
              Function.update (fun _ ↦ (0 : A)) ⟨1, by omega⟩ a := by
            ext r; rcases eq_or_ne r ⟨1, by omega⟩ with rfl | hr
            · dsimp only [w, im1]; split_ifs <;> first | rfl | omega
            · have hr1 : r.val ≠ 1 := fun h ↦ hr (Fin.ext h)
              rw [Function.update_of_ne hr]; dsimp only [w, im1]
              split_ifs with hlt
              · exact hu'0 ⟨im1.val + r.val, hlt⟩
                  (by dsimp only; have hm1 : im1.val = m - 1 := rfl; omega)
              · exfalso; omega
              · rfl
          rw [hinner, hadd_single_zero]; exact Set.mem_singleton a
        · let τ : Equiv.Perm (Fin m) := Equiv.swap ik im1
          have houter : (fun r : Fin m ↦
              if r.val < im1.val then w ⟨r.val, by omega⟩
              else if r.val = im1.val then a
              else w ⟨r.val + m - 1, by omega⟩) = u ∘ τ := by
            ext r
            rcases eq_or_ne r im1 with rfl | hrim1
            · simp only [lt_irrefl, ↓reduceIte, Function.comp_apply, τ, Equiv.swap_apply_right, a]
            · have hlt : r.val < im1.val := by
                have hne : r.val ≠ m - 1 := fun h ↦ hrim1 (Fin.ext h)
                have hrlt := r.isLt; dsimp [im1]; omega
              simp only [hlt, ↓reduceIte, w, r.isLt, ↓reduceDIte, Function.comp_apply]
              rcases eq_or_ne r ik with rfl | hrik
              · have hiklt : k < m - 1 := by
                  have hne : ik.val ≠ im1.val := fun h ↦ hrim1 (Fin.ext h)
                  dsimp [ik, im1] at hne; omega
                simp only [u', Function.update_self, τ, Equiv.swap_apply_left]
                exact (hu0 im1 (by dsimp [im1]; omega)).symm
              · simp only [u', Function.update_of_ne hrik, τ,
                  Equiv.swap_apply_of_ne_of_ne hrik hrim1]
          rwa [houter, hadd_comm τ u]

/-- Any subset `S` containing `0` and closed under binary hyperaddition `haddTwo` is closed
under all `m`-ary hypersums `hadd v`. -/
theorem hadd_subset_of_haddTwo (S : Set A) (hzero : (0 : A) ∈ S)
    (hhadd : ∀ {a b : A}, a ∈ S → b ∈ S → haddTwo a b ⊆ S)
    (v : Fin m → A) (hv : ∀ i, v i ∈ S) : hadd v ⊆ S :=
  hadd_subset_of_haddTwo_aux S hzero hhadd m (two_le_add A) le_rfl v hv
    fun i hi ↦ absurd hi (not_le_of_gt i.isLt)

/-- Associativity of binary setwise hyperaddition induced by `haddTwo`:
`⋃ u ∈ haddTwo x y, haddTwo u z = ⋃ v ∈ haddTwo y z, haddTwo x v`. -/
theorem haddTwo_assoc_union (x y z : A) :
    (⋃ u ∈ haddTwo x y, haddTwo u z) = ⋃ v ∈ haddTwo y z, haddTwo x v := by
  have hm : 2 ≤ m := two_le_add A
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let im1 : Fin m := ⟨m - 1, by omega⟩
  let w : Fin (2 * m - 1) → A := fun t ↦
    if t.val = 0 then x else if t.val = 1 then y else if t.val = m then z else 0
  have hassoc := hadd_assoc i₀ i₁ (Fin.mk_lt_mk.mpr (by omega)) w
  have hinner0 : (fun r : Fin m ↦ w ⟨i₀.val + r.val, by omega⟩) = NAry.twoSlot m x y 0 := by
    ext r; have hrm : r.val ≠ m := by omega
    rw [NAry.twoSlot_apply]; simp only [i₀, Nat.zero_add, w, hrm, ↓reduceIte]
  have hslice0 : NAry.hyperopAssocSlice i₀ hadd w = ⋃ u ∈ haddTwo x y, haddTwo u z := by
    rw [NAry.hyperopAssocSlice_def, hinner0, ← haddTwo_def]
    refine Set.iUnion₂_congr fun u _ ↦ ?_
    have houter : (fun r : Fin m ↦
        if r.val < i₀.val then w ⟨r.val, by omega⟩
        else if r.val = i₀.val then u
        else w ⟨r.val + m - 1, by omega⟩) = NAry.twoSlot m u z 0 := by
      ext r; rw [NAry.twoSlot_apply]; dsimp only [i₀, w]
      split_ifs <;> first | rfl | omega
    rw [houter, haddTwo_def]
  have hinner1 : hadd (fun r : Fin m ↦ w ⟨i₁.val + r.val, by omega⟩) = haddTwo y z := by
    let τ : Equiv.Perm (Fin m) := Equiv.swap i₁ im1
    have hcomp : NAry.twoSlot m y z 0 ∘ τ =
        fun r : Fin m ↦ w ⟨i₁.val + r.val, by omega⟩ := by
      ext r
      have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      have hi0m : i₀ ≠ im1 := by simp [i₀, im1, Fin.ext_iff]; omega
      rw [Function.comp_apply, NAry.twoSlot_apply]
      rcases eq_or_ne r i₀ with rfl | hr0
      · simp only [τ, Equiv.swap_apply_of_ne_of_ne hi01 hi0m,
          i₀, i₁, w, Nat.add_zero, one_ne_zero, ↓reduceIte]
      · rcases eq_or_ne r im1 with rfl | hrm
        · have h1m : 1 + (m - 1) = m := by omega
          have hm0 : m ≠ 0 := by omega
          have hm1 : m ≠ 1 := by omega
          simp only [τ, Equiv.swap_apply_right, i₁, im1, w, h1m, hm0, hm1,
            ↓reduceIte, one_ne_zero]
        · have hτ0 : (τ r).val ≠ 0 := fun h ↦ hr0 (τ.injective ((Fin.ext h : τ r = i₀).trans
            (Equiv.swap_apply_of_ne_of_ne hi01 hi0m).symm))
          have hτ1 : (τ r).val ≠ 1 := fun h ↦ hrm (τ.injective ((Fin.ext h : τ r = i₁).trans
            (Equiv.swap_apply_right i₁ im1).symm))
          have hr0' : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
          have hrm' : r.val ≠ m - 1 := fun h ↦ hrm (Fin.ext h)
          have h1r0 : 1 + r.val ≠ 0 := by omega
          have h1r1 : 1 + r.val ≠ 1 := by omega
          have h1rm : 1 + r.val ≠ m := by omega
          simp only [hτ0, hτ1, ↓reduceIte, i₁, w, h1r0, h1r1, h1rm]
    rw [← hcomp, hadd_comm τ (NAry.twoSlot m y z 0), haddTwo_def]
  have hslice1 : NAry.hyperopAssocSlice i₁ hadd w = ⋃ v ∈ haddTwo y z, haddTwo x v := by
    rw [NAry.hyperopAssocSlice_def, hinner1]
    refine Set.iUnion₂_congr fun v _ ↦ ?_
    have houter : (fun r : Fin m ↦
        if r.val < i₁.val then w ⟨r.val, by omega⟩
        else if r.val = i₁.val then v
        else w ⟨r.val + m - 1, by omega⟩) = NAry.twoSlot m x v 0 := by
      ext r; rw [NAry.twoSlot_apply]; dsimp only [i₁, w]
      split_ifs <;> first | rfl | omega
    rw [houter, haddTwo_def]
  rw [← hslice0, ← hslice1, hassoc]

end TwoSlotCalculus

end CanonicalNAryHypergroup

namespace CommKrasnerMNHyperring
open CanonicalNAryHypergroup NAryHyperAdd

section TwoSlotMulCalculus
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]

private lemma foldr_mulTwo_mem_of_exists_mem {S : Set A}
    (hmul₂ : ∀ (r : A) {a : A}, a ∈ S → mulTwo r a ∈ S) :
    ∀ L : List A, (∃ x ∈ L, x ∈ S) → L.foldr mulTwo 1 ∈ S := by
  intro L
  induction L with
  | nil => rintro ⟨_, hx, _⟩; cases hx
  | cons b bs ih =>
      rintro ⟨x, hx, hxS⟩
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hxbs
      · rw [mulTwo_comm]; exact hmul₂ _ hxS
      · exact hmul₂ b (ih ⟨x, hxbs, hxS⟩)

/-- Any subset `S` closed under left binary multiplication `mulTwo r ·` absorbs `n`-ary
products `hmul a` whenever at least one coordinate `a i` lies in `S`. -/
theorem hmul_mem_of_mulTwo {S : Set A} (hmul₂ : ∀ (r : A) {a : A}, a ∈ S → mulTwo r a ∈ S)
    (i : Fin n) (a : Fin n → A) (ha : a i ∈ S) : hmul a ∈ S := by
  rw [hmul_eq_foldr]
  refine foldr_mulTwo_mem_of_exists_mem hmul₂ (List.ofFn a) ⟨a i, ?_, ha⟩
  have hlt : i.val < (List.ofFn a).length := by simp
  have hmem : (List.ofFn a)[i.val] ∈ List.ofFn a := List.getElem_mem hlt
  rwa [List.getElem_ofFn] at hmem

private lemma ofFn_zipWith {k : ℕ} (r v : Fin k → A) :
    List.ofFn (fun i ↦ mulTwo (r i) (v i)) = List.zipWith mulTwo (List.ofFn r) (List.ofFn v) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons,
        ih (fun i ↦ r i.succ) (fun i ↦ v i.succ)]

private lemma foldr_mulTwo_zipWith (L₁ L₂ : List A) (hlen : L₁.length = L₂.length) :
    (List.zipWith mulTwo L₁ L₂).foldr mulTwo 1 =
      mulTwo (L₁.foldr mulTwo 1) (L₂.foldr mulTwo 1) := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp_all
  | cons a as ih =>
      cases L₂ with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.zipWith_cons_cons, List.foldr_cons, ih bs hlen]
          rw [mulTwo_assoc, ← mulTwo_assoc b, mulTwo_comm b (as.foldr mulTwo 1),
            mulTwo_assoc (as.foldr mulTwo 1), ← mulTwo_assoc]

/-- Coordinatewise distributivity of `hmul` over `mulTwo`:
`hmul (fun i ↦ mulTwo (r i) (v i)) = mulTwo (hmul r) (hmul v)`. -/
theorem hmul_mulTwo (r v : Fin n → A) :
    hmul (fun i ↦ mulTwo (r i) (v i)) = mulTwo (hmul r) (hmul v) := by
  rw [hmul_eq_foldr, hmul_eq_foldr, hmul_eq_foldr, ofFn_zipWith]
  exact foldr_mulTwo_zipWith (List.ofFn r) (List.ofFn v) (by simp)

end TwoSlotMulCalculus

end CommKrasnerMNHyperring

/-! ### Section 2: Hyperideals (`MNHyperideal`) and Complete Lattice Structure -/

/-- A hyperideal of a commutative Krasner `(m, n)`-hyperring `A`: an additive canonical
subhypergroup (`0 ∈ carrier`, closed under `m`-ary hyperaddition and negation) absorbing
`n`-ary multiplication whenever any factor belongs to `carrier`. -/
@[ext] structure MNHyperideal (A : Type*) {m n : outParam ℕ} [CommKrasnerMNHyperring A m n] where
  /-- Underlying subset of elements of `A`. -/
  carrier : Set A
  /-- Membership of the scalar additive identity `0`. -/
  zero_mem' : (0 : A) ∈ carrier
  /-- Closure under `m`-ary hyperaddition. -/
  hadd_mem' : ∀ v : Fin m → A, (∀ i, v i ∈ carrier) → NAryHyperAdd.hadd v ⊆ carrier
  /-- Closure under unary negation. -/
  neg_mem' : ∀ {x : A}, x ∈ carrier → -x ∈ carrier
  /-- Multiplicative absorption of `n`-ary products when any factor lies in `carrier`. -/
  hmul_mem' : ∀ (i : Fin n) (a : Fin n → A), a i ∈ carrier →
    CommKrasnerMNHyperring.hmul a ∈ carrier

namespace MNHyperideal
open CanonicalNAryHypergroup CommKrasnerMNHyperring NAryHyperAdd

section BasicAndLattice
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {Q Q₁ Q₂ : MNHyperideal A} {x y a b : A}

/-- `SetLike` coercion from `MNHyperideal A` to `Set A`. -/
instance instSetLike : SetLike (MNHyperideal A) A where
  coe Q := Q.carrier
  coe_injective Q₁ Q₂ h := by cases Q₁; cases Q₂; congr

/-- Definitional membership in the underlying carrier set of a hyperideal. -/
@[grind =] theorem mem_carrier : x ∈ Q.carrier ↔ x ∈ Q := Iff.rfl

/-- Every hyperideal contains `0`. -/
@[simp] theorem zero_mem (Q : MNHyperideal A) : (0 : A) ∈ Q := Q.zero_mem'

/-- Every hyperideal is closed under `m`-ary hyperaddition. -/
theorem hadd_mem (Q : MNHyperideal A) (v : Fin m → A) (hv : ∀ i, v i ∈ Q) :
    NAryHyperAdd.hadd v ⊆ (Q : Set A) := Q.hadd_mem' v hv

/-- Every hyperideal is closed under additive negation. -/
theorem neg_mem (Q : MNHyperideal A) (hx : x ∈ Q) : -x ∈ Q := Q.neg_mem' hx

/-- Negation invariance of membership in a hyperideal. -/
@[simp, grind =] theorem neg_mem_iff : -x ∈ Q ↔ x ∈ Q :=
  ⟨fun h ↦ CanonicalNAryHypergroup.neg_neg x ▸ Q.neg_mem h, Q.neg_mem⟩

/-- Every hyperideal absorbs `n`-ary multiplication whenever any factor belongs to `Q`. -/
theorem hmul_mem (Q : MNHyperideal A) (i : Fin n) (a : Fin n → A) (ha : a i ∈ Q) :
    CommKrasnerMNHyperring.hmul a ∈ Q := Q.hmul_mem' i a ha

/-- Every hyperideal is closed under the binary hyperaddition shadow `haddTwo`. -/
theorem haddTwo_subset (Q : MNHyperideal A) {a b : A} (ha : a ∈ Q) (hb : b ∈ Q) :
    haddTwo a b ⊆ (Q : Set A) := by
  rw [haddTwo_def]
  refine Q.hadd_mem (NAry.twoSlot m a b 0) fun j ↦ ?_
  rw [NAry.twoSlot_apply]
  split_ifs
  · exact ha
  · exact hb
  · exact Q.zero_mem

/-- Every hyperideal absorbs left binary multiplication `mulTwo r ·`. -/
theorem mulTwo_mem (Q : MNHyperideal A) (r : A) {a : A} (ha : a ∈ Q) : mulTwo r a ∈ Q := by
  have hn : 2 ≤ n := two_le_mul A
  rw [mulTwo_def]
  exact Q.hmul_mem ⟨1, by omega⟩ (NAry.twoSlot n r a 1) ha

/-- Every hyperideal absorbs right binary multiplication `mulTwo · r`. -/
theorem mulTwo_mem_right (Q : MNHyperideal A) {a : A} (r : A) (ha : a ∈ Q) : mulTwo a r ∈ Q := by
  rw [mulTwo_comm]
  exact Q.mulTwo_mem r ha

/-- Positive powers `mpow a k` (`1 ≤ k`) of elements in a hyperideal remain in the hyperideal. -/
theorem mpow_mem (Q : MNHyperideal A) {a : A} (ha : a ∈ Q) {k : ℕ} (hk : 1 ≤ k) :
    mpow a k ∈ Q := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  rw [mpow_succ]
  exact Q.mulTwo_mem (mpow a k') ha

/-- If `mpow a u ∈ Q` and `u ≤ v`, then `mpow a v ∈ Q`. -/
theorem mpow_mem_of_le (Q : MNHyperideal A) {a : A} {u v : ℕ} (huv : u ≤ v)
    (hu : mpow a u ∈ Q) : mpow a v ∈ Q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le huv
  rw [mpow_add]
  exact Q.mulTwo_mem_right (mpow a k) hu

/-- Two-slot constructor for `MNHyperideal A` from `0`, `haddTwo`, `neg`, and `mulTwo` closure. -/
def ofHaddTwo (S : Set A) (hzero : (0 : A) ∈ S)
    (hhadd : ∀ {a b : A}, a ∈ S → b ∈ S → haddTwo a b ⊆ S)
    (hneg : ∀ {a : A}, a ∈ S → -a ∈ S)
    (hmul₂ : ∀ (r : A) {a : A}, a ∈ S → mulTwo r a ∈ S) : MNHyperideal A where
  carrier := S
  zero_mem' := hzero
  hadd_mem' := hadd_subset_of_haddTwo S hzero hhadd
  neg_mem' := hneg
  hmul_mem' := CommKrasnerMNHyperring.hmul_mem_of_mulTwo hmul₂

/-- Membership characterization for `MNHyperideal.ofHaddTwo`. -/
@[simp, grind =] theorem mem_ofHaddTwo {S : Set A} {hzero hhadd hneg hmul₂} :
    x ∈ ofHaddTwo S hzero hhadd hneg hmul₂ ↔ x ∈ S := Iff.rfl

/-- Complete lattice structure on `MNHyperideal A`. -/
instance instCompleteLattice : CompleteLattice (MNHyperideal A) where
  le Q₁ Q₂ := ∀ ⦃x⦄, x ∈ Q₁ → x ∈ Q₂
  lt Q₁ Q₂ := (∀ ⦃x⦄, x ∈ Q₁ → x ∈ Q₂) ∧ ¬ ∀ ⦃x⦄, x ∈ Q₂ → x ∈ Q₁
  le_refl _ _ hx := hx
  le_trans _ _ _ h₁ h₂ _ hx := h₂ (h₁ hx)
  le_antisymm _ _ h₁ h₂ := SetLike.ext fun x ↦ ⟨@h₁ x, @h₂ x⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  top :=
    { carrier := Set.univ
      zero_mem' := trivial
      hadd_mem' := fun _ _ _ _ ↦ trivial
      neg_mem' := fun _ ↦ trivial
      hmul_mem' := fun _ _ _ ↦ trivial }
  le_top _ _ _ := trivial
  bot :=
    { carrier := {0}
      zero_mem' := rfl
      hadd_mem' := fun v hv ↦ by
        have hm : 2 ≤ m := two_le_add A
        have hv0 : v = Function.update (fun _ ↦ (0 : A)) ⟨0, by omega⟩ 0 := by
          ext i; rw [Set.mem_singleton_iff.mp (hv i)]
          rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi <;> simp [*]
        rw [hv0, hadd_single_zero]
      neg_mem' := fun hx ↦ by
        rw [Set.mem_singleton_iff.mp hx, CanonicalNAryHypergroup.neg_zero]; rfl
      hmul_mem' := fun i a ha ↦ hmul_zero a ⟨i, Set.mem_singleton_iff.mp ha⟩ }
  bot_le Q _ hx := (Set.mem_singleton_iff.mp hx) ▸ Q.zero_mem
  inf Q₁ Q₂ :=
    { carrier := (Q₁ : Set A) ∩ Q₂
      zero_mem' := ⟨Q₁.zero_mem, Q₂.zero_mem⟩
      hadd_mem' := fun v hv _ hz ↦
        ⟨Q₁.hadd_mem v (fun i ↦ (hv i).1) hz, Q₂.hadd_mem v (fun i ↦ (hv i).2) hz⟩
      neg_mem' := fun hx ↦ ⟨Q₁.neg_mem hx.1, Q₂.neg_mem hx.2⟩
      hmul_mem' := fun i a ha ↦ ⟨Q₁.hmul_mem i a ha.1, Q₂.hmul_mem i a ha.2⟩ }
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sup Q₁ Q₂ := ofHaddTwo (⋃ x ∈ Q₁, ⋃ y ∈ Q₂, haddTwo x y)
    (Set.mem_iUnion₂.mpr ⟨0, Q₁.zero_mem, Set.mem_iUnion₂.mpr ⟨0, Q₂.zero_mem, by simp⟩⟩)
    (fun {a b} ha hb z hz ↦ by
      simp only [Set.mem_iUnion, exists_prop] at ha hb ⊢
      rcases ha with ⟨x₁, hx₁, y₁, hy₁, ha⟩
      rcases hb with ⟨x₂, hx₂, y₂, hy₂, hb⟩
      rcases Set.mem_iUnion₂.mp (haddTwo_assoc_union x₁ y₁ b ▸
        Set.mem_iUnion₂.mpr ⟨a, ha, hz⟩) with ⟨v, hv, hxv⟩
      rcases Set.mem_iUnion₂.mp ((haddTwo_assoc_union y₁ x₂ y₂).symm ▸
        Set.mem_iUnion₂.mpr ⟨b, hb, hv⟩) with ⟨w, hw, hwy⟩
      rw [haddTwo_comm y₁ x₂] at hw
      rcases Set.mem_iUnion₂.mp ((haddTwo_assoc_union x₁ w y₂).symm ▸
        Set.mem_iUnion₂.mpr ⟨v, hwy, hxv⟩) with ⟨s, hs, hsy⟩
      rcases Set.mem_iUnion₂.mp ((haddTwo_assoc_union x₁ x₂ y₁).symm ▸
        Set.mem_iUnion₂.mpr ⟨w, hw, hs⟩) with ⟨u, hu, huy⟩
      rcases Set.mem_iUnion₂.mp (haddTwo_assoc_union u y₁ y₂ ▸
        Set.mem_iUnion₂.mpr ⟨s, huy, hsy⟩) with ⟨t, ht, hut⟩
      exact ⟨u, Q₁.haddTwo_subset hx₁ hx₂ hu, t, Q₂.haddTwo_subset hy₁ hy₂ ht, hut⟩)
    (fun {a} ha ↦ by
      simp only [Set.mem_iUnion, exists_prop] at ha ⊢
      rcases ha with ⟨x, hx, y, hy, hxy⟩
      exact ⟨-x, Q₁.neg_mem hx, -y, Q₂.neg_mem hy, neg_mem_haddTwo_iff.mpr hxy⟩)
    (fun r {a} ha ↦ by
      simp only [Set.mem_iUnion, exists_prop] at ha ⊢
      rcases ha with ⟨x, hx, y, hy, hxy⟩
      have hmem : mulTwo r a ∈ (mulTwo r ·) '' haddTwo x y := ⟨a, hxy, rfl⟩
      rw [mulTwo_haddTwo] at hmem
      exact ⟨mulTwo r x, Q₁.mulTwo_mem r hx, mulTwo r y, Q₂.mulTwo_mem r hy, hmem⟩)
  le_sup_left Q₁ Q₂ x hx :=
    Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion₂.mpr ⟨0, Q₂.zero_mem, by simp⟩⟩
  le_sup_right Q₁ Q₂ x hx :=
    Set.mem_iUnion₂.mpr ⟨0, Q₁.zero_mem, Set.mem_iUnion₂.mpr ⟨x, hx, by simp⟩⟩
  sup_le _ _ K h₁ h₂ _ hx := by
    change _ ∈ (⋃ a ∈ _, ⋃ b ∈ _, haddTwo a b) at hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨a, ha, b, hb, hab⟩
    exact K.haddTwo_subset (h₁ ha) (h₂ hb) hab
  sInf 𝒮 :=
    { carrier := ⋂ Q ∈ 𝒮, (Q : Set A)
      zero_mem' := Set.mem_iInter₂.mpr fun Q _ ↦ Q.zero_mem
      hadd_mem' := fun v hv _ hz ↦ Set.mem_iInter₂.mpr fun Q hQ ↦
        Q.hadd_mem v (fun i ↦ Set.mem_iInter₂.mp (hv i) Q hQ) hz
      neg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun Q hQ ↦ Q.neg_mem (Set.mem_iInter₂.mp hx Q hQ)
      hmul_mem' := fun i a ha ↦ Set.mem_iInter₂.mpr fun Q hQ ↦
        Q.hmul_mem i a (Set.mem_iInter₂.mp ha Q hQ) }
  isGLB_sInf _ := ⟨fun Q hQ _ hx ↦ Set.mem_iInter₂.mp hx Q hQ,
    fun _ hK _ hx ↦ Set.mem_iInter₂.mpr fun Q hQ ↦ hK hQ hx⟩
  sSup 𝒮 :=
    { carrier := ⋂ K ∈ {K : MNHyperideal A | ∀ Q ∈ 𝒮, ∀ ⦃x⦄, x ∈ Q → x ∈ K}, (K : Set A)
      zero_mem' := Set.mem_iInter₂.mpr fun K _ ↦ K.zero_mem
      hadd_mem' := fun v hv _ hz ↦ Set.mem_iInter₂.mpr fun K hK ↦
        K.hadd_mem v (fun i ↦ Set.mem_iInter₂.mp (hv i) K hK) hz
      neg_mem' := fun hx ↦ Set.mem_iInter₂.mpr fun K hK ↦ K.neg_mem (Set.mem_iInter₂.mp hx K hK)
      hmul_mem' := fun i a ha ↦ Set.mem_iInter₂.mpr fun K hK ↦
        K.hmul_mem i a (Set.mem_iInter₂.mp ha K hK) }
  isLUB_sSup _ := ⟨fun _ hQ _ hx ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hK _ hQ hx,
    fun K hK _ hx ↦ Set.mem_iInter₂.mp hx K hK⟩

/-- Carrier set of the bottom hyperideal `⊥`. -/
@[simp] theorem coe_bot : ((⊥ : MNHyperideal A) : Set A) = {0} := rfl

/-- Membership in `⊥` is equality with `0`. -/
@[simp, grind =] theorem mem_bot : x ∈ (⊥ : MNHyperideal A) ↔ x = 0 := Iff.rfl

/-- Carrier set of the top hyperideal `⊤`. -/
@[simp] theorem coe_top : ((⊤ : MNHyperideal A) : Set A) = Set.univ := rfl

/-- Every element belongs to `⊤`. -/
@[simp] theorem mem_top (x : A) : x ∈ (⊤ : MNHyperideal A) := trivial

/-- Carrier set of the binary infimum `Q₁ ⊓ Q₂`. -/
@[simp] theorem coe_inf (Q₁ Q₂ : MNHyperideal A) :
    ((Q₁ ⊓ Q₂ : MNHyperideal A) : Set A) = (Q₁ : Set A) ∩ Q₂ := rfl

/-- Membership in `Q₁ ⊓ Q₂` is conjunction of membership in `Q₁` and `Q₂`. -/
@[simp, grind =] theorem mem_inf : x ∈ Q₁ ⊓ Q₂ ↔ x ∈ Q₁ ∧ x ∈ Q₂ := Iff.rfl

/-- Carrier set of the set-indexed infimum `sInf 𝒮`. -/
@[simp] theorem coe_sInf (𝒮 : Set (MNHyperideal A)) :
    ((sInf 𝒮 : MNHyperideal A) : Set A) = ⋂ Q ∈ 𝒮, (Q : Set A) := rfl

/-- Membership in `sInf 𝒮` is universal membership across `𝒮`. -/
@[simp, grind =] theorem mem_sInf {𝒮 : Set (MNHyperideal A)} :
    x ∈ sInf 𝒮 ↔ ∀ Q ∈ 𝒮, x ∈ Q := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl

/-- Carrier set of the indexed infimum `⨅ i, Q i`. -/
@[simp] theorem coe_iInf {ι : Sort*} (Q : ι → MNHyperideal A) :
    ((⨅ i, Q i : MNHyperideal A) : Set A) = ⋂ i, (Q i : Set A) := by
  ext y; simp [iInf]

/-- Membership in `⨅ i, Q i` is universal membership across all indices `i`. -/
@[simp, grind =] theorem mem_iInf {ι : Sort*} {Q : ι → MNHyperideal A} :
    x ∈ ⨅ i, Q i ↔ ∀ i, x ∈ Q i := by
  rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

/-- Membership in the binary supremum `Q₁ ⊔ Q₂` is given by binary hyperaddition `haddTwo`. -/
theorem mem_sup_iff : x ∈ Q₁ ⊔ Q₂ ↔ ∃ a ∈ Q₁, ∃ b ∈ Q₂, x ∈ haddTwo a b := by
  change x ∈ (⋃ a ∈ Q₁, ⋃ b ∈ Q₂, haddTwo a b) ↔ _
  simp only [Set.mem_iUnion, exists_prop]

/-- A hyperideal equals `⊤` if and only if it contains `1`. -/
theorem eq_top_iff_one_mem (Q : MNHyperideal A) : Q = ⊤ ↔ (1 : A) ∈ Q :=
  ⟨fun h ↦ h ▸ mem_top 1, fun h1 ↦ SetLike.ext fun x ↦
    ⟨fun _ ↦ mem_top x, fun _ ↦ mulTwo_one x ▸ Q.mulTwo_mem x h1⟩⟩

end BasicAndLattice

/-! ### Section 3: Span, Principal Hyperideals, Colon Hyperideals, and $n$-ary Products -/

section Operations
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {Q : MNHyperideal A} {x y a : A}

/-- Hyperideal generated by a subset `X ⊆ A`. -/
def span (X : Set A) : MNHyperideal A := sInf {Q : MNHyperideal A | X ⊆ Q}

/-- Definitional unfolding of `MNHyperideal.span`. -/
lemma span_def (X : Set A) : span X = sInf {Q : MNHyperideal A | X ⊆ Q} := rfl

/-- Membership characterization for `MNHyperideal.span X`. -/
theorem mem_span_iff {X : Set A} : x ∈ span X ↔ ∀ Q : MNHyperideal A, X ⊆ Q → x ∈ Q :=
  mem_sInf

/-- The generating subset `X` is contained in `MNHyperideal.span X`. -/
theorem subset_span {X : Set A} : X ⊆ (span X : Set A) := fun _ hx ↦
  mem_span_iff.mpr fun _ hQ ↦ hQ hx

/-- `MNHyperideal.span X` is the least hyperideal containing `X`. -/
theorem span_le {X : Set A} : span X ≤ Q ↔ X ⊆ Q :=
  ⟨fun h _ hx ↦ h (subset_span hx), fun h _ hx ↦ mem_span_iff.mp hx Q h⟩

/-- `MNHyperideal.span` forms a `GaloisInsertion` with the carrier coercion
`MNHyperideal A → Set A`. -/
def giSpan : GaloisInsertion (span (A := A)) (↑) :=
  ⟨fun X _ ↦ span X, fun _ _ ↦ span_le, fun _ ↦ subset_span, fun _ _ ↦ rfl⟩

/-- Principal hyperideal generated by a single element `x : A`. -/
def principal (x : A) : MNHyperideal A :=
  ofHaddTwo {y : A | ∃ r : A, y = mulTwo r x}
    ⟨0, (zero_mulTwo x).symm⟩
    (fun {a b} ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ z hz ↦ by
      subst hr₁ hr₂; rcases haddTwo_mulTwo r₁ r₂ x ▸ hz with ⟨w, _, rfl⟩; exact ⟨w, rfl⟩)
    (fun {a} ⟨r, hr⟩ ↦ ⟨-r, by rw [hr, neg_mulTwo]⟩)
    (fun r {a} ⟨r', hr'⟩ ↦ ⟨mulTwo r r', by rw [hr', mulTwo_assoc]⟩)

/-- Membership in `MNHyperideal.principal x` is existence of a scalar multiple `mulTwo r x`. -/
@[simp, grind =] theorem mem_principal_iff : y ∈ principal x ↔ ∃ r : A, y = mulTwo r x := Iff.rfl

/-- Every element `x : A` belongs to its own principal hyperideal `principal x`. -/
theorem mem_principal_self (x : A) : x ∈ principal x := ⟨1, (one_mulTwo x).symm⟩

/-- `principal x ≤ Q` if and only if `x ∈ Q`. -/
theorem principal_le_iff : principal x ≤ Q ↔ x ∈ Q :=
  ⟨fun h ↦ h (mem_principal_self x), fun hx _ ⟨r, hy⟩ ↦ hy ▸ Q.mulTwo_mem r hx⟩

/-- `MNHyperideal.span {x}` coincides with `MNHyperideal.principal x`. -/
@[simp] theorem span_singleton_eq_principal (x : A) : span {x} = principal x :=
  le_antisymm (span_le.mpr (Set.singleton_subset_iff.mpr (mem_principal_self x)))
    (principal_le_iff.mpr (subset_span rfl))

/-- Colon (residual) hyperideal `(Q : x) = {a : A | mulTwo a x ∈ Q}`. -/
def colon (Q : MNHyperideal A) (x : A) : MNHyperideal A :=
  ofHaddTwo {a : A | mulTwo a x ∈ Q}
    (by simp [Q.zero_mem])
    (fun {a b} ha hb z hz ↦ Q.haddTwo_subset ha hb (haddTwo_mulTwo a b x ▸ ⟨z, hz, rfl⟩))
    (fun {a} ha ↦ by simpa using Q.neg_mem ha)
    (fun r {a} ha ↦ by
      change mulTwo (mulTwo r a) x ∈ Q
      exact (mulTwo_assoc r a x).symm ▸ Q.mulTwo_mem r ha)

/-- Membership in `colon Q x` is `mulTwo a x ∈ Q`. -/
@[simp, grind =] theorem mem_colon_iff : a ∈ colon Q x ↔ mulTwo a x ∈ Q := Iff.rfl

/-- Every hyperideal `Q` is contained in `colon Q x`. -/
theorem le_colon (Q : MNHyperideal A) (x : A) : Q ≤ colon Q x :=
  fun _ ha ↦ Q.mulTwo_mem_right x ha

/-- The $n$-ary product hyperideal generated by all `hmul v` with `v i ∈ Q i`. -/
def naryProd (Q : Fin n → MNHyperideal A) : MNHyperideal A :=
  span (NAry.opSet CommKrasnerMNHyperring.hmul (fun i ↦ (Q i : Set A)))

/-- Definitional unfolding of `MNHyperideal.naryProd`. -/
lemma naryProd_def (Q : Fin n → MNHyperideal A) :
    naryProd Q = span (NAry.opSet CommKrasnerMNHyperring.hmul (fun i ↦ (Q i : Set A))) := rfl

/-- Any $n$-ary product `hmul v` with `v i ∈ Q i` for all `i` lies in `naryProd Q`. -/
theorem hmul_mem_naryProd {Q : Fin n → MNHyperideal A} {v : Fin n → A} (hv : ∀ i, v i ∈ Q i) :
    CommKrasnerMNHyperring.hmul v ∈ naryProd Q :=
  subset_span ⟨v, hv, rfl⟩

/-- The $n$-ary hyperideal product `naryProd Q` is contained in the intersection `⨅ i, Q i`. -/
theorem naryProd_le_iInf (Q : Fin n → MNHyperideal A) : naryProd Q ≤ ⨅ i, Q i := by
  rw [naryProd_def, span_le]; rintro y ⟨v, hv, rfl⟩
  exact (SetLike.mem_coe.trans mem_iInf).mpr fun i ↦ (Q i).hmul_mem i v (hv i)

end Operations

/-! ### Section 4: Prime Hyperideals and Radicals (`IsPrime`, `rad`) -/

section PrimeAndRadical
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {P Q Q₁ Q₂ : MNHyperideal A} {x : A}

/-- A hyperideal `P` is prime if `P ≠ ⊤` and whenever `naryProd Q ≤ P`, some factor `Q i ≤ P`. -/
def IsPrime (P : MNHyperideal A) : Prop :=
  P ≠ ⊤ ∧ ∀ Q : Fin n → MNHyperideal A, naryProd Q ≤ P → ∃ i : Fin n, Q i ≤ P

/-- Definitional unfolding of `MNHyperideal.IsPrime`. -/
lemma isPrime_def (P : MNHyperideal A) :
    P.IsPrime = (P ≠ ⊤ ∧ ∀ Q : Fin n → MNHyperideal A, naryProd Q ≤ P → ∃ i : Fin n, Q i ≤ P) :=
  rfl

/-- Characterization of `MNHyperideal.IsPrime` in terms of hyperideal products. -/
@[grind =] theorem isPrime_iff :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ Q : Fin n → MNHyperideal A, naryProd Q ≤ P → ∃ i : Fin n, Q i ≤ P :=
  Iff.rfl

/-- A prime hyperideal is proper (`P ≠ ⊤`). -/
theorem IsPrime.ne_top (hP : P.IsPrime) : P ≠ ⊤ := hP.1

/-- Elementwise characterization of prime hyperideals via $n$-ary products `hmul v`. -/
theorem isPrime_iff_forall_hmul :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ v : Fin n → A, hmul v ∈ P → ∃ i : Fin n, v i ∈ P := by
  refine ⟨fun ⟨hPtop, hP⟩ ↦ ⟨hPtop, fun v hv ↦ ?_⟩, fun ⟨hPtop, hP⟩ ↦ ⟨hPtop, fun Q hQP ↦ ?_⟩⟩
  · have hle : naryProd (fun i ↦ principal (v i)) ≤ P := by
      rw [naryProd_def, span_le]; rintro y ⟨w, hw, rfl⟩
      choose r hr using hw; have hw_eq : w = fun i ↦ mulTwo (r i) (v i) := funext hr
      rw [hw_eq, hmul_mulTwo]; exact P.mulTwo_mem (hmul r) hv
    obtain ⟨i, hi⟩ := hP (fun i ↦ principal (v i)) hle
    exact ⟨i, principal_le_iff.mp hi⟩
  · by_contra hnot; push Not at hnot
    have hex : ∀ i : Fin n, ∃ v : A, v ∈ Q i ∧ v ∉ P := fun i ↦ by
      simpa only [not_imp] using not_forall.mp (hnot i)
    choose v hvQ hvP using hex
    obtain ⟨i, hi⟩ := hP v (hQP (hmul_mem_naryProd hvQ))
    exact hvP i hi

private lemma exists_mem_of_foldr_mulTwo_mem (hPtop : P ≠ ⊤)
    (h2 : ∀ x y : A, mulTwo x y ∈ P → x ∈ P ∨ y ∈ P) :
    ∀ L : List A, L.foldr mulTwo 1 ∈ P → ∃ x ∈ L, x ∈ P := by
  intro L
  induction L with
  | nil =>
      intro h1; rw [List.foldr_nil] at h1
      exact absurd ((eq_top_iff_one_mem P).mpr h1) hPtop
  | cons a as ih =>
      intro haas; rw [List.foldr_cons] at haas
      rcases h2 a (as.foldr mulTwo 1) haas with ha | has
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨x, hx, hxP⟩ := ih has; exact ⟨x, List.mem_cons_of_mem a hx, hxP⟩

/-- Two-slot characterization of prime hyperideals via binary multiplication `mulTwo`. -/
theorem isPrime_iff_mulTwo :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ x y : A, mulTwo x y ∈ P → x ∈ P ∨ y ∈ P := by
  rw [isPrime_iff_forall_hmul]
  refine ⟨fun ⟨hPtop, hP⟩ ↦ ⟨hPtop, fun x y hxy ↦ ?_⟩, fun ⟨hPtop, h2⟩ ↦ ⟨hPtop, fun v hv ↦ ?_⟩⟩
  · rw [mulTwo_def] at hxy
    obtain ⟨i, hi⟩ := hP (NAry.twoSlot n x y 1) hxy
    rw [NAry.twoSlot_apply] at hi
    split_ifs at hi with hi0 hi1
    · exact Or.inl hi
    · exact Or.inr hi
    · exact absurd ((eq_top_iff_one_mem P).mpr hi) hPtop
  · rw [hmul_eq_foldr] at hv
    obtain ⟨x, hx, hxP⟩ := exists_mem_of_foldr_mulTwo_mem hPtop h2 (List.ofFn v) hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_ofFn] at hk
    exact ⟨⟨k, hk⟩, by simpa using hxP⟩

/-- The radical `Q.rad` of a hyperideal `Q`, defined as the intersection of all prime hyperideals
containing `Q`. -/
def rad (Q : MNHyperideal A) : MNHyperideal A :=
  sInf {P : MNHyperideal A | Q ≤ P ∧ P.IsPrime}

/-- Definitional unfolding of `MNHyperideal.rad`. -/
lemma rad_def (Q : MNHyperideal A) :
    Q.rad = sInf {P : MNHyperideal A | Q ≤ P ∧ P.IsPrime} := rfl

private lemma mpow_mem_prime_imp {P : MNHyperideal A} (hP : P.IsPrime) {x : A} :
    ∀ u : ℕ, 1 ≤ u → mpow x u ∈ P → x ∈ P := by
  intro u
  induction u with
  | zero => intro hu; omega
  | succ u ih =>
      intro _ hux
      by_cases hu0 : u = 0
      · subst hu0; simpa using hux
      · rw [mpow_succ] at hux
        rcases (isPrime_iff_mulTwo.mp hP).2 (mpow x u) x hux with h1 | h2
        · exact ih (by omega) h1
        · exact h2

/-- Krull's radical theorem: `x ∈ Q.rad` if and only if some positive power `mpow x u` (`1 ≤ u`)
lies in `Q`. -/
theorem mem_rad_iff : x ∈ Q.rad ↔ ∃ u : ℕ, 1 ≤ u ∧ mpow x u ∈ Q := by
  refine ⟨fun hx ↦ ?_, fun ⟨u, hu, hux⟩ ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    let S : Set A := {y : A | ∃ u : ℕ, 1 ≤ u ∧ y = mpow x u}
    let ℱ : Set (MNHyperideal A) := {I : MNHyperideal A | Q ≤ I ∧ Disjoint (I : Set A) S}
    have hQℱ : Q ∈ ℱ := ⟨le_rfl, Set.disjoint_left.mpr fun y hyQ ⟨u, hu, hyu⟩ ↦
      hnot u hu (hyu ▸ hyQ)⟩
    obtain ⟨P, hQP, hmax⟩ := zorn_le_nonempty₀ ℱ (fun c hc hchain I₀ hI₀ ↦ by
      let U : MNHyperideal A := ofHaddTwo (⋃ I ∈ c, (I : Set A))
        (Set.mem_iUnion₂.mpr ⟨I₀, hI₀, I₀.zero_mem⟩)
        (fun {a b} ha hb ↦ by
          rcases Set.mem_iUnion₂.mp ha with ⟨I₁, hI₁, haI₁⟩
          rcases Set.mem_iUnion₂.mp hb with ⟨I₂, hI₂, hbI₂⟩
          rcases hchain.total hI₁ hI₂ with h12 | h21
          · exact (I₂.haddTwo_subset (h12 haI₁) hbI₂).trans (Set.subset_biUnion_of_mem hI₂)
          · exact (I₁.haddTwo_subset haI₁ (h21 hbI₂)).trans (Set.subset_biUnion_of_mem hI₁))
        (fun {a} ha ↦ by
          rcases Set.mem_iUnion₂.mp ha with ⟨I, hI, haI⟩
          exact Set.mem_iUnion₂.mpr ⟨I, hI, I.neg_mem haI⟩)
        (fun r {a} ha ↦ by
          rcases Set.mem_iUnion₂.mp ha with ⟨I, hI, haI⟩
          exact Set.mem_iUnion₂.mpr ⟨I, hI, I.mulTwo_mem r haI⟩)
      have hUℱ : U ∈ ℱ := ⟨(hc hI₀).1.trans (fun _ hy ↦ Set.mem_biUnion hI₀ hy),
        Set.disjoint_left.mpr fun y hyU hyS ↦ by
          rcases Set.mem_iUnion₂.mp hyU with ⟨I, hI, hyI⟩
          exact Set.disjoint_left.mp (hc hI).2 hyI hyS⟩
      exact ⟨U, hUℱ, fun I hI _ hy ↦ Set.mem_biUnion hI hy⟩) Q hQℱ
    obtain ⟨hQP', hdisj⟩ := hmax.prop
    have hxP : x ∉ P := fun h ↦ Set.disjoint_left.mp hdisj h ⟨1, le_rfl, (mpow_one x).symm⟩
    have hPprime : P.IsPrime := by
      rw [isPrime_iff_mulTwo]
      refine ⟨fun htop ↦ hxP (htop ▸ mem_top x), fun a b hab ↦ ?_⟩
      by_contra hnotab
      push Not at hnotab
      rcases hnotab with ⟨haP, hbP⟩
      have hPa : P < P ⊔ principal a := lt_of_le_not_ge le_sup_left fun h ↦
        haP (h ((le_sup_right : principal a ≤ P ⊔ principal a) (mem_principal_self a)))
      have hPb : P < P ⊔ principal b := lt_of_le_not_ge le_sup_left fun h ↦
        hbP (h ((le_sup_right : principal b ≤ P ⊔ principal b) (mem_principal_self b)))
      have hdisja : ¬ Disjoint ((P ⊔ principal a : MNHyperideal A) : Set A) S := fun h ↦
        hPa.ne (hmax.eq_of_le ⟨hQP'.trans le_sup_left, h⟩ hPa.le)
      have hdisjb : ¬ Disjoint ((P ⊔ principal b : MNHyperideal A) : Set A) S := fun h ↦
        hPb.ne (hmax.eq_of_le ⟨hQP'.trans le_sup_left, h⟩ hPb.le)
      rcases Set.not_disjoint_iff.mp hdisja with ⟨_, hz₁, u₁, hu₁, rfl⟩
      rcases Set.not_disjoint_iff.mp hdisjb with ⟨_, hz₂, u₂, hu₂, rfl⟩
      rw [SetLike.mem_coe, mem_sup_iff] at hz₁ hz₂
      rcases hz₁ with ⟨p₁, hp₁, y₁, hy₁, hz₁⟩
      rcases hz₂ with ⟨p₂, hp₂, y₂, hy₂, hz₂⟩
      rw [mem_principal_iff] at hy₁ hy₂
      rcases hy₁ with ⟨r₁, rfl⟩
      rcases hy₂ with ⟨r₂, rfl⟩
      have hprod1 : mulTwo (mpow x u₁) (mpow x u₂) ∈
          haddTwo (mulTwo p₁ (mpow x u₂)) (mulTwo (mulTwo r₁ a) (mpow x u₂)) := by
        rw [← haddTwo_mulTwo]; exact ⟨mpow x u₁, hz₁, rfl⟩
      have hprod2 : mulTwo (mulTwo r₁ a) (mpow x u₂) ∈
          haddTwo (mulTwo (mulTwo r₁ a) p₂) (mulTwo (mulTwo r₁ a) (mulTwo r₂ b)) := by
        rw [← mulTwo_haddTwo]; exact ⟨mpow x u₂, hz₂, rfl⟩
      have hterm2 : mulTwo (mulTwo r₁ a) (mpow x u₂) ∈ P := by
        refine P.haddTwo_subset (P.mulTwo_mem (mulTwo r₁ a) hp₂) ?_ hprod2
        have heq : mulTwo (mulTwo r₁ a) (mulTwo r₂ b) = mulTwo (mulTwo r₁ r₂) (mulTwo a b) := by
          rw [mulTwo_assoc, ← mulTwo_assoc a r₂ b, mulTwo_comm a r₂,
            mulTwo_assoc r₂ a b, ← mulTwo_assoc]
        exact heq ▸ P.mulTwo_mem (mulTwo r₁ r₂) hab
      have hmemP : mpow x (u₁ + u₂) ∈ P :=
        mpow_add x u₁ u₂ ▸ P.haddTwo_subset (P.mulTwo_mem_right (mpow x u₂) hp₁) hterm2 hprod1
      exact Set.disjoint_left.mp hdisj hmemP ⟨u₁ + u₂, by omega, rfl⟩
    rw [rad_def, mem_sInf] at hx; exact hxP (hx P ⟨hQP', hPprime⟩)
  · rw [rad_def, mem_sInf]; rintro P ⟨hQP, hPprime⟩; exact mpow_mem_prime_imp hPprime u hu (hQP hux)

/-- Ameri–Norouzi's $n$-ary characterization of the radical `Q.rad` via prefix products
`NAry.powPrefix` and iterated $n$-ary products `NAry.iterOp`. -/
theorem mem_rad_iff_nary :
    x ∈ Q.rad ↔
      ∃ u : ℕ,
        (1 ≤ u ∧ u ≤ n ∧ hmul (NAry.powPrefix n x 1 u) ∈ Q) ∨
        (∃ l : ℕ, 1 ≤ l ∧ u = l * (n - 1) + 1 ∧
          NAry.iterOp (two_le_mul A) hmul l (fun _ ↦ x) ∈ Q) := by
  rw [mem_rad_iff]
  refine ⟨fun ⟨u, hu, hux⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · by_cases hun : u ≤ n
    · exact ⟨u, Or.inl ⟨hu, hun, (hmul_powPrefix_eq_mpow x hun).symm ▸ hux⟩⟩
    · have hn : 2 ≤ n := two_le_mul A
      have huu' : u ≤ u * (n - 1) + 1 :=
        le_trans (by simpa using Nat.mul_le_mul_left u (by omega : 1 ≤ n - 1)) (Nat.le_succ _)
      exact ⟨u * (n - 1) + 1, Or.inr ⟨u, hu, rfl,
        iterOp_const_eq_mpow u x ▸ Q.mpow_mem_of_le huu' hux⟩⟩
  · rcases hu with ⟨hu1, hun, huQ⟩ | ⟨l, hl, rfl, hlQ⟩
    · exact ⟨u, hu1, hmul_powPrefix_eq_mpow x hun ▸ huQ⟩
    · exact ⟨l * (n - 1) + 1, by omega, iterOp_const_eq_mpow l x ▸ hlQ⟩

/-- Every hyperideal is contained in its radical (`Q ≤ Q.rad`). -/
theorem le_rad (Q : MNHyperideal A) : Q ≤ Q.rad := le_sInf fun _ hP ↦ hP.1

/-- The radical operator `MNHyperideal.rad` is monotone. -/
theorem rad_mono {Q₁ Q₂ : MNHyperideal A} (h : Q₁ ≤ Q₂) : Q₁.rad ≤ Q₂.rad :=
  sInf_le_sInf fun _ hP ↦ ⟨h.trans hP.1, hP.2⟩

/-- The radical of a radical hyperideal equals itself (`Q.rad.rad = Q.rad`). -/
@[simp] theorem rad_rad (Q : MNHyperideal A) : Q.rad.rad = Q.rad := by
  refine le_antisymm (fun x hx ↦ ?_) (le_rad Q.rad)
  rcases mem_rad_iff.mp hx with ⟨u, hu, hux⟩
  rcases mem_rad_iff.mp hux with ⟨v, hv, huvx⟩
  rw [← mpow_mul] at huvx
  exact mem_rad_iff.mpr ⟨u * v, Nat.succ_le_of_lt (Nat.mul_pos hu hv), huvx⟩

/-- The radical distributes over binary intersections: `(Q₁ ⊓ Q₂).rad = Q₁.rad ⊓ Q₂.rad`. -/
theorem rad_inf (Q₁ Q₂ : MNHyperideal A) : (Q₁ ⊓ Q₂).rad = Q₁.rad ⊓ Q₂.rad := by
  refine le_antisymm (le_inf (rad_mono inf_le_left) (rad_mono inf_le_right)) fun x hx ↦ ?_
  rw [mem_inf, mem_rad_iff, mem_rad_iff] at hx
  rcases hx with ⟨⟨u₁, hu₁, hx₁⟩, ⟨u₂, hu₂, hx₂⟩⟩
  exact mem_rad_iff.mpr ⟨u₁ + u₂, by omega,
    ⟨Q₁.mpow_mem_of_le (by omega) hx₁, Q₂.mpow_mem_of_le (by omega) hx₂⟩⟩

private lemma le_sum_fin {k : ℕ} (f : Fin k → ℕ) (j : Fin k) : f j ≤ ∑ i : Fin k, f i := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
      rw [Fin.sum_univ_succ]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact Nat.le_add_right _ _
      · exact le_trans (ih (fun i ↦ f i.succ) j') (Nat.le_add_left _ _)

/-- The radical distributes over nonempty finite intersections `⨅ j : Fin k, Q j` (`1 ≤ k`). -/
theorem rad_iInf_fin {k : ℕ} (hk : 1 ≤ k) (Q : Fin k → MNHyperideal A) :
    (⨅ j, Q j).rad = ⨅ j, (Q j).rad := by
  refine le_antisymm (le_iInf fun j ↦ rad_mono (iInf_le Q j)) fun x hx ↦ ?_
  have hx' : ∀ j : Fin k, ∃ u : ℕ, 1 ≤ u ∧ mpow x u ∈ Q j :=
    fun j ↦ mem_rad_iff.mp (mem_iInf.mp hx j)
  choose u hu hux using hx'
  exact mem_rad_iff.mpr ⟨∑ j : Fin k, u j, le_trans (hu ⟨0, hk⟩) (le_sum_fin u ⟨0, hk⟩),
    mem_iInf.mpr fun j ↦ (Q j).mpow_mem_of_le (le_sum_fin u j) (hux j)⟩

/-- The radical of an $n$-ary hyperideal product equals the intersection of the radicals:
`(naryProd Q).rad = ⨅ i, (Q i).rad`. -/
theorem rad_naryProd (Q : Fin n → MNHyperideal A) :
    (naryProd Q).rad = ⨅ i, (Q i).rad := by
  have hn : 2 ≤ n := two_le_mul A
  refine le_antisymm (le_trans (rad_mono (naryProd_le_iInf Q)) (rad_iInf_fin (by omega) Q).le)
    fun x hx ↦ ?_
  rw [← rad_iInf_fin (by omega)] at hx
  rcases mem_rad_iff.mp hx with ⟨u, hu, hux⟩
  refine mem_rad_iff.mpr ⟨u * n, Nat.succ_le_of_lt (Nat.mul_pos hu (by omega)), ?_⟩
  have hn_eq : 1 * (n - 1) + 1 = n := by omega
  rw [mpow_mul, congrArg (mpow (mpow x u)) hn_eq.symm, ← iterOp_const_eq_mpow 1 (mpow x u)]
  have hconst : NAry.iterOp (two_le_mul A) hmul 1 (fun _ ↦ mpow x u) =
      hmul (fun _ : Fin n ↦ mpow x u) := by
    rw [NAry.iterOp_succ]; congr 1; ext j; split_ifs <;> simp
  exact hconst ▸ hmul_mem_naryProd (mem_iInf.mp hux)

end PrimeAndRadical

end MNHyperideal

/-! ### Section 5: $n$-ary Multiplicative Sets and $S$-Prime / $S$-Primary Structures -/

section NArySPrimary
open CanonicalNAryHypergroup CommKrasnerMNHyperring MNHyperideal

/-- A subset `S : Set A` is `n`-ary multiplicative if it is nonempty and closed under `hmul`. -/
def IsNAryMultiplicative {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    (S : Set A) : Prop :=
  S.Nonempty ∧ ∀ v : Fin n → A, (∀ i, v i ∈ S) → hmul v ∈ S

/-- Definitional unfolding of `IsNAryMultiplicative`. -/
lemma isNAryMultiplicative_def {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    (S : Set A) :
    IsNAryMultiplicative S = (S.Nonempty ∧ ∀ v : Fin n → A, (∀ i, v i ∈ S) → hmul v ∈ S) := rfl

private lemma iterOp_mem_of_isNAryMultiplicative {A : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A m n] {S : Set A} (hS : IsNAryMultiplicative S) :
    ∀ (l : ℕ) (v : Fin (l * (n - 1) + 1) → A),
      (∀ i, v i ∈ S) → NAry.iterOp (two_le_mul A) hmul l v ∈ S := by
  intro l
  induction l with
  | zero => intro v hv; rw [NAry.iterOp_zero]; exact hv _
  | succ l ih =>
      intro v hv
      rw [NAry.iterOp_succ]
      refine hS.2 _ fun j ↦ ?_
      split_ifs
      · exact ih _ fun k ↦ hv _
      · exact hv _

/-- Every `n`-ary multiplicative set `S` contains `mpow s (l * (n - 1) + 1)` for all `s ∈ S`
and `l : ℕ`. -/
theorem mpow_mem_of_isNAryMultiplicative {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    {S : Set A} (hS : IsNAryMultiplicative S) {s : A} (hs : s ∈ S) (l : ℕ) :
    mpow s (l * (n - 1) + 1) ∈ S := by
  rw [← iterOp_const_eq_mpow]
  exact iterOp_mem_of_isNAryMultiplicative hS l (fun _ ↦ s) fun _ ↦ hs

namespace MNHyperideal
variable {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
variable {P Q : MNHyperideal A} {S : Set A}

/-- If a hyperideal `Q` is disjoint from an `n`-ary multiplicative set `S`, then so is its radical
`Q.rad`. -/
theorem disjoint_rad_of_disjoint (hS : IsNAryMultiplicative S)
    (hdisj : Disjoint (Q : Set A) S) : Disjoint (Q.rad : Set A) S := by
  rw [Set.disjoint_left]
  intro s hsQ hsS
  rw [SetLike.mem_coe, mem_rad_iff] at hsQ
  rcases hsQ with ⟨u, _, huQ⟩
  have hn : 2 ≤ n := two_le_mul A
  have hu_le : u ≤ u * (n - 1) + 1 :=
    le_trans (by simpa using Nat.mul_le_mul_left u (by omega : 1 ≤ n - 1)) (Nat.le_succ _)
  exact Set.disjoint_left.mp hdisj (Q.mpow_mem_of_le hu_le huQ)
    (mpow_mem_of_isNAryMultiplicative hS hsS u)

/-- A hyperideal `P` is `n`-ary prime if `P ≠ ⊤` and `hmul v ∈ P` implies `v i ∈ P` for some
`i : Fin n`. -/
def IsNAryPrime (P : MNHyperideal A) : Prop :=
  P ≠ ⊤ ∧ ∀ v : Fin n → A, hmul v ∈ P → ∃ i : Fin n, v i ∈ P

/-- Definitional unfolding of `MNHyperideal.IsNAryPrime`. -/
lemma isNAryPrime_def (P : MNHyperideal A) :
    P.IsNAryPrime = (P ≠ ⊤ ∧ ∀ v : Fin n → A, hmul v ∈ P → ∃ i : Fin n, v i ∈ P) := rfl

/-- `MNHyperideal.IsPrime` coincides with `MNHyperideal.IsNAryPrime`. -/
theorem isPrime_iff_isNAryPrime : P.IsPrime ↔ P.IsNAryPrime :=
  isPrime_iff_forall_hmul

/-- A hyperideal `Q` is (existentially) `n`-ary primary if `Q ≠ ⊤` and `hmul v ∈ Q` implies
`v i ∈ Q` or `hmul (Function.update v i 1) ∈ Q.rad` for some `i : Fin n`. -/
def IsNAryPrimary (Q : MNHyperideal A) : Prop :=
  Q ≠ ⊤ ∧ ∀ v : Fin n → A, hmul v ∈ Q →
    ∃ i : Fin n, v i ∈ Q ∨ hmul (Function.update v i 1) ∈ Q.rad

/-- Definitional unfolding of `MNHyperideal.IsNAryPrimary`. -/
lemma isNAryPrimary_def (Q : MNHyperideal A) :
    Q.IsNAryPrimary = (Q ≠ ⊤ ∧ ∀ v : Fin n → A, hmul v ∈ Q →
      ∃ i : Fin n, v i ∈ Q ∨ hmul (Function.update v i 1) ∈ Q.rad) := rfl

/-- A hyperideal `Q` is strictly (universally) `n`-ary primary if `Q ≠ ⊤` and `hmul v ∈ Q`
implies `v i ∈ Q` or `hmul (Function.update v i 1) ∈ Q.rad` for every `i : Fin n`. -/
def IsStrictNAryPrimary (Q : MNHyperideal A) : Prop :=
  Q ≠ ⊤ ∧ ∀ v : Fin n → A, hmul v ∈ Q →
    ∀ i : Fin n, v i ∈ Q ∨ hmul (Function.update v i 1) ∈ Q.rad

/-- Definitional unfolding of `MNHyperideal.IsStrictNAryPrimary`. -/
lemma isStrictNAryPrimary_def (Q : MNHyperideal A) :
    Q.IsStrictNAryPrimary = (Q ≠ ⊤ ∧ ∀ v : Fin n → A, hmul v ∈ Q →
      ∀ i : Fin n, v i ∈ Q ∨ hmul (Function.update v i 1) ∈ Q.rad) := rfl

/-- Every strictly `n`-ary primary hyperideal is `n`-ary primary. -/
theorem IsStrictNAryPrimary.isNAryPrimary (hQ : Q.IsStrictNAryPrimary) : Q.IsNAryPrimary :=
  ⟨hQ.1, fun v hv ↦
    let hn : 2 ≤ n := two_le_mul A
    ⟨⟨0, by omega⟩, hQ.2 v hv ⟨0, by omega⟩⟩⟩

private lemma update_twoSlot_zero {A : Type*} [One A] (k : ℕ) (hk : 0 < k) (a b s : A) :
    Function.update (NAry.twoSlot k a b 1) ⟨0, hk⟩ s = NAry.twoSlot k s b 1 := by
  ext j; rw [NAry.twoSlot_apply]
  rcases eq_or_ne j ⟨0, hk⟩ with rfl | hj
  · simp
  · have hj' : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    rw [Function.update_of_ne hj, NAry.twoSlot_apply]; simp [hj']

private lemma update_twoSlot2_one {A : Type*} [One A] (a b s : A) :
    Function.update (NAry.twoSlot 2 a b 1) ⟨1, by omega⟩ s = NAry.twoSlot 2 a s 1 := by
  ext j; rw [NAry.twoSlot_apply]
  rcases eq_or_ne j ⟨1, by omega⟩ with rfl | hj
  · simp
  · have hj' : j.val ≠ 1 := fun h ↦ hj (Fin.ext h)
    have hj0 : j.val = 0 := by omega
    rw [Function.update_of_ne hj, NAry.twoSlot_apply]; simp [hj0]

private lemma fin2_eq_twoSlot {A : Type*} [One A] (v : Fin 2 → A) :
    v = NAry.twoSlot 2 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) 1 := by
  ext j; rw [NAry.twoSlot_apply]
  rcases eq_or_ne j.val 0 with hj0 | hj0
  · simp [(Fin.ext hj0 : j = ⟨0, by omega⟩)]
  · have hj1 : j.val = 1 := by omega
    simp [(Fin.ext hj1 : j = ⟨1, by omega⟩)]

/-- For binary multiplication (`n = 2`), a hyperideal `Q` is `2`-ary primary if and only if
`Q ≠ ⊤` and `mulTwo a b ∈ Q` implies `a ∈ Q.rad` or `b ∈ Q.rad`. -/
theorem isNAryPrimary_iff_mulTwo_of_eq_two (hn : n = 2) :
    Q.IsNAryPrimary ↔ Q ≠ ⊤ ∧ ∀ a b : A, mulTwo a b ∈ Q → a ∈ Q.rad ∨ b ∈ Q.rad := by
  subst hn
  refine ⟨fun ⟨hQtop, hQ⟩ ↦ ⟨hQtop, fun a b hab ↦ ?_⟩, fun ⟨hQtop, h2⟩ ↦ ⟨hQtop, fun v hv ↦ ?_⟩⟩
  · obtain ⟨i, hi⟩ := hQ (NAry.twoSlot 2 a b 1) (mulTwo_def a b ▸ hab)
    rcases eq_or_ne i.val 0 with hi0 | hi0
    · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hieq, NAry.twoSlot_mk_zero, update_twoSlot_zero, ← mulTwo_def, one_mulTwo] at hi
      exact hi.imp (fun ha ↦ le_rad Q ha) id
    · have hi1 : i.val = 1 := by omega
      have hieq : i = ⟨1, by omega⟩ := Fin.ext hi1
      rw [hieq, NAry.twoSlot_mk_one, update_twoSlot2_one, ← mulTwo_def, mulTwo_one] at hi
      exact hi.elim (fun hb ↦ Or.inr (le_rad Q hb)) Or.inl
  · have hmul2 : mulTwo (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) ∈ Q := by
      rw [mulTwo_def, ← fin2_eq_twoSlot v]; exact hv
    rcases h2 (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) hmul2 with h0 | h1
    · refine ⟨⟨1, by omega⟩, Or.inr ?_⟩
      have hupd : Function.update v ⟨1, by omega⟩ 1 = NAry.twoSlot 2 (v ⟨0, by omega⟩) 1 1 := by
        conv_lhs => rw [fin2_eq_twoSlot v]
        exact update_twoSlot2_one _ _ _
      rwa [hupd, ← mulTwo_def, mulTwo_one]
    · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
      have hupd : Function.update v ⟨0, by omega⟩ 1 = NAry.twoSlot 2 1 (v ⟨1, by omega⟩) 1 := by
        conv_lhs => rw [fin2_eq_twoSlot v]
        exact update_twoSlot_zero 2 (by omega) _ _ 1
      rwa [hupd, ← mulTwo_def, one_mulTwo]

/-- Two-slot characterization of strictly `n`-ary primary hyperideals. -/
theorem isStrictNAryPrimary_iff_mulTwo :
    Q.IsStrictNAryPrimary ↔ Q ≠ ⊤ ∧ ∀ a b : A, mulTwo a b ∈ Q → a ∈ Q ∨ b ∈ Q.rad := by
  refine ⟨fun ⟨hQtop, hQ⟩ ↦ ⟨hQtop, fun a b hab ↦ ?_⟩, fun ⟨hQtop, h2⟩ ↦ ⟨hQtop, fun v hv i ↦ ?_⟩⟩
  · have hn : 2 ≤ n := two_le_mul A
    have h0 := hQ (NAry.twoSlot n a b 1) (mulTwo_def a b ▸ hab) ⟨0, by omega⟩
    rwa [NAry.twoSlot_mk_zero, update_twoSlot_zero, ← mulTwo_def, one_mulTwo] at h0
  · have hmul_eq : mulTwo (v i) (hmul (Function.update v i 1)) ∈ Q := by
      rw [← hmul_update v i (v i), Function.update_eq_self]; exact hv
    exact h2 (v i) (hmul (Function.update v i 1)) hmul_eq

/-- Every `n`-ary prime hyperideal is strictly `n`-ary primary. -/
theorem IsNAryPrime.isStrictNAryPrimary (hP : P.IsNAryPrime) : P.IsStrictNAryPrimary := by
  rw [isStrictNAryPrimary_iff_mulTwo]
  have h2 := isPrime_iff_mulTwo.mp (isPrime_iff_isNAryPrime.mpr hP)
  exact ⟨h2.1, fun a b hab ↦ (h2.2 a b hab).imp id fun hb ↦ le_rad P hb⟩

/-- The radical of a strictly `n`-ary primary hyperideal is prime. -/
theorem IsStrictNAryPrimary.rad_isPrime (hQ : Q.IsStrictNAryPrimary) : Q.rad.IsPrime := by
  rw [isStrictNAryPrimary_iff_mulTwo] at hQ
  rw [isPrime_iff_mulTwo]
  refine ⟨fun htop ↦ hQ.1 ((eq_top_iff_one_mem Q).mpr ?_), fun a b hab ↦ ?_⟩
  · rcases mem_rad_iff.mp (htop ▸ mem_top 1) with ⟨u, _, hu1⟩
    simpa using hu1
  · rcases mem_rad_iff.mp hab with ⟨u, hu, huab⟩
    rw [← mulTwo_mpow] at huab
    rcases hQ.2 (mpow a u) (mpow b u) huab with ha | hb
    · exact Or.inl (mem_rad_iff.mpr ⟨u, hu, ha⟩)
    · rw [← rad_rad Q]; exact Or.inr (mem_rad_iff.mpr ⟨u, hu, hb⟩)

/-- A hyperideal `P` is `n`-ary `S`-prime if `Disjoint (P : Set A) S` and there exists `s ∈ S`
such that `hmul v ∈ P` implies `mulTwo s (v i) ∈ P` for some `i : Fin n`. -/
def IsNArySPrime (P : MNHyperideal A) (S : Set A) : Prop :=
  Disjoint (P : Set A) S ∧
    ∃ s ∈ S, ∀ v : Fin n → A, hmul v ∈ P → ∃ i : Fin n, mulTwo s (v i) ∈ P

/-- Definitional unfolding of `MNHyperideal.IsNArySPrime`. -/
lemma isNArySPrime_def (P : MNHyperideal A) (S : Set A) :
    P.IsNArySPrime S = (Disjoint (P : Set A) S ∧
      ∃ s ∈ S, ∀ v : Fin n → A, hmul v ∈ P → ∃ i : Fin n, mulTwo s (v i) ∈ P) := rfl

/-- Two-slot necessary condition for `MNHyperideal.IsNArySPrime`. -/
theorem IsNArySPrime.mulTwo_or_mulTwo (hP : P.IsNArySPrime S) :
    ∃ s ∈ S, ∀ a b : A, mulTwo a b ∈ P → mulTwo s a ∈ P ∨ mulTwo s b ∈ P := by
  rcases hP with ⟨hdisj, s, hs, h⟩
  refine ⟨s, hs, fun a b hab ↦ ?_⟩
  rw [mulTwo_def] at hab
  obtain ⟨i, hi⟩ := h (NAry.twoSlot n a b 1) hab
  rw [NAry.twoSlot_apply] at hi
  split_ifs at hi with hi0 hi1
  · exact Or.inl hi
  · exact Or.inr hi
  · rw [mulTwo_one] at hi
    exact absurd hs (Set.disjoint_left.mp hdisj hi)

/-- Sufficient two-slot criterion for `MNHyperideal.IsNArySPrime` over an `n`-ary multiplicative
set `S`. -/
theorem isNArySPrime_of_mulTwo (hS : IsNAryMultiplicative S)
    (hdisj : Disjoint (P : Set A) S) {s : A} (hs : s ∈ S)
    (h2 : ∀ a b : A, mulTwo a b ∈ P → mulTwo s a ∈ P ∨ mulTwo s b ∈ P) :
    P.IsNArySPrime S := by
  have hn : 2 ≤ n := two_le_mul A
  have hs_pow : mpow s n ∈ S := by
    have h1 := mpow_mem_of_isNAryMultiplicative hS hs 1
    have hn_eq : 1 * (n - 1) + 1 = n := by omega
    rwa [hn_eq] at h1
  have hlist : ∀ (k : ℕ) (L : List A), L.length = k → L.foldr mulTwo 1 ∈ P →
      ∃ x ∈ L, mulTwo (mpow s k) x ∈ P := by
    intro k
    induction k with
    | zero =>
        intro L hlen h1
        rw [List.length_eq_zero_iff] at hlen; subst hlen; rw [List.foldr_nil] at h1
        exact absurd hs (Set.disjoint_left.mp hdisj (by simpa using P.mulTwo_mem s h1))
    | succ k ih =>
        intro L hlen haas
        cases L with
        | nil => simp at hlen
        | cons a as =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            rw [List.foldr_cons] at haas
            rcases h2 a (as.foldr mulTwo 1) haas with hsa | hsas
            · refine ⟨a, List.mem_cons_self, ?_⟩
              rw [← hlen, mpow_succ, mulTwo_assoc]; exact P.mulTwo_mem (mpow s as.length) hsa
            · cases as with
              | nil =>
                  rw [List.foldr_nil, mulTwo_one] at hsas
                  exact absurd hs (Set.disjoint_left.mp hdisj hsas)
              | cons b bs =>
                  have hfold : (mulTwo s b :: bs).foldr mulTwo 1 ∈ P := by
                    rw [List.foldr_cons, mulTwo_assoc]; exact hsas
                  obtain ⟨y, hy, hyP⟩ := ih (mulTwo s b :: bs) (by simpa using hlen) hfold
                  rcases List.mem_cons.mp hy with rfl | hybs
                  · refine ⟨b, List.mem_cons_of_mem a List.mem_cons_self, ?_⟩
                    rwa [mpow_succ, mulTwo_assoc (mpow s k) s b]
                  · refine ⟨y, List.mem_cons_of_mem a (List.mem_cons_of_mem b hybs), ?_⟩
                    rw [mpow_succ, mulTwo_assoc, mulTwo_comm s y, ← mulTwo_assoc, mulTwo_comm _ s]
                    exact P.mulTwo_mem s hyP
  refine ⟨hdisj, mpow s n, hs_pow, fun v hv ↦ ?_⟩
  rw [hmul_eq_foldr] at hv
  obtain ⟨x, hx, hxP⟩ := hlist n (List.ofFn v) (by simp) hv
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_ofFn] at hk
  exact ⟨⟨k, hk⟩, by simpa using hxP⟩

/-- A hyperideal `Q` is (existentially) `n`-ary `S`-primary if `Disjoint (Q : Set A) S` and
there exists `s ∈ S` such that `hmul v ∈ Q` implies `mulTwo s (v i) ∈ Q` or
`hmul (Function.update v i s) ∈ Q.rad` for some `i : Fin n`. -/
def IsNArySPrimary (Q : MNHyperideal A) (S : Set A) : Prop :=
  Disjoint (Q : Set A) S ∧
    ∃ s ∈ S, ∀ v : Fin n → A, hmul v ∈ Q →
      ∃ i : Fin n, mulTwo s (v i) ∈ Q ∨ hmul (Function.update v i s) ∈ Q.rad

/-- Definitional unfolding of `MNHyperideal.IsNArySPrimary`. -/
lemma isNArySPrimary_def (Q : MNHyperideal A) (S : Set A) :
    Q.IsNArySPrimary S = (Disjoint (Q : Set A) S ∧
      ∃ s ∈ S, ∀ v : Fin n → A, hmul v ∈ Q →
        ∃ i : Fin n, mulTwo s (v i) ∈ Q ∨ hmul (Function.update v i s) ∈ Q.rad) := rfl

/-- A hyperideal `Q` is strictly (universally) `n`-ary `S`-primary if `Disjoint (Q : Set A) S`
and there exists `s ∈ S` such that `hmul v ∈ Q` implies `mulTwo s (v i) ∈ Q` or
`hmul (Function.update v i s) ∈ Q.rad` for every `i : Fin n`. -/
def IsStrictNArySPrimary (Q : MNHyperideal A) (S : Set A) : Prop :=
  Disjoint (Q : Set A) S ∧
    ∃ s ∈ S, ∀ v : Fin n → A, hmul v ∈ Q →
      ∀ i : Fin n, mulTwo s (v i) ∈ Q ∨ hmul (Function.update v i s) ∈ Q.rad

/-- Definitional unfolding of `MNHyperideal.IsStrictNArySPrimary`. -/
lemma isStrictNArySPrimary_def (Q : MNHyperideal A) (S : Set A) :
    Q.IsStrictNArySPrimary S = (Disjoint (Q : Set A) S ∧
      ∃ s ∈ S, ∀ v : Fin n → A, hmul v ∈ Q →
        ∀ i : Fin n, mulTwo s (v i) ∈ Q ∨ hmul (Function.update v i s) ∈ Q.rad) := rfl

/-- Every strictly `n`-ary `S`-primary hyperideal is `n`-ary `S`-primary. -/
theorem IsStrictNArySPrimary.isNArySPrimary (hQ : Q.IsStrictNArySPrimary S) :
    Q.IsNArySPrimary S :=
  ⟨hQ.1, let ⟨s, hs, h⟩ := hQ.2
    let hn : 2 ≤ n := two_le_mul A
    ⟨s, hs, fun v hv ↦ ⟨⟨0, by omega⟩, h v hv ⟨0, by omega⟩⟩⟩⟩

/-- Two-slot characterization of strictly `n`-ary `S`-primary hyperideals. -/
theorem isStrictNArySPrimary_iff_mulTwo :
    Q.IsStrictNArySPrimary S ↔
      Disjoint (Q : Set A) S ∧
        ∃ s ∈ S, ∀ a b : A, mulTwo a b ∈ Q → mulTwo s a ∈ Q ∨ mulTwo s b ∈ Q.rad := by
  refine ⟨fun ⟨hdisj, s, hs, h⟩ ↦ ⟨hdisj, s, hs, fun a b hab ↦ ?_⟩,
    fun ⟨hdisj, s, hs, h2⟩ ↦ ⟨hdisj, s, hs, fun v hv i ↦ ?_⟩⟩
  · have hn : 2 ≤ n := two_le_mul A
    have h0 := h (NAry.twoSlot n a b 1) (mulTwo_def a b ▸ hab) ⟨0, by omega⟩
    rwa [NAry.twoSlot_mk_zero, update_twoSlot_zero, ← mulTwo_def] at h0
  · have hmul_eq : mulTwo (v i) (hmul (Function.update v i 1)) ∈ Q := by
      rw [← hmul_update v i (v i), Function.update_eq_self]; exact hv
    exact (h2 (v i) (hmul (Function.update v i 1)) hmul_eq).imp id
      fun hR ↦ (hmul_update v i s).symm ▸ hR

/-- Every `n`-ary `S`-prime hyperideal is strictly `n`-ary `S`-primary. -/
theorem IsNArySPrime.isStrictNArySPrimary (hP : P.IsNArySPrime S) :
    P.IsStrictNArySPrimary S := by
  rw [isStrictNArySPrimary_iff_mulTwo]
  obtain ⟨s, hs, h2⟩ := hP.mulTwo_or_mulTwo
  exact ⟨hP.1, s, hs, fun a b hab ↦ (h2 a b hab).imp id fun hb ↦ le_rad P hb⟩

/-- The radical of a strictly `n`-ary `S`-primary hyperideal over an `n`-ary multiplicative set
`S` is `n`-ary `S`-prime. -/
theorem IsStrictNArySPrimary.rad_isNArySPrime (hS : IsNAryMultiplicative S)
    (hQ : Q.IsStrictNArySPrimary S) : Q.rad.IsNArySPrime S := by
  rcases isStrictNArySPrimary_iff_mulTwo.mp hQ with ⟨hdisj, s, hs, h2⟩
  refine isNArySPrime_of_mulTwo hS (disjoint_rad_of_disjoint hS hdisj) hs fun a b hab ↦ ?_
  rcases mem_rad_iff.mp hab with ⟨u, hu, huab⟩
  rw [← mulTwo_mpow] at huab
  obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  rcases h2 (mpow a (u' + 1)) (mpow b (u' + 1)) huab with hsa | hsb
  · exact Or.inl (mem_rad_iff.mpr ⟨u' + 1, by omega,
      by rw [← mulTwo_mpow, mpow_succ s u', mulTwo_assoc]; exact Q.mulTwo_mem (mpow s u') hsa⟩)
  · rw [← rad_rad Q]
    exact Or.inr (mem_rad_iff.mpr ⟨u' + 1, by omega,
      by rw [← mulTwo_mpow, mpow_succ s u', mulTwo_assoc]; exact Q.rad.mulTwo_mem (mpow s u') hsb⟩)

end MNHyperideal

export MNHyperideal (IsNAryPrime IsNAryPrimary IsStrictNAryPrimary IsNArySPrime
  IsNArySPrimary IsStrictNArySPrimary disjoint_rad_of_disjoint)

end NArySPrimary

/-! ### Section 6: Concrete Benchmark Witnesses over `DiscreteMN ℤ m n` -/

namespace DiscreteMN
open CommKrasnerMNHyperring MNHyperideal

section IntBenchmark

private lemma mulTwo_mk_int {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)] (a b : ℤ) :
    mulTwo (⟨a⟩ : DiscreteMN ℤ m n) ⟨b⟩ = ⟨a * b⟩ := by
  have hn : 2 ≤ n := Fact.out
  rw [mulTwo_def, hmul_apply]; ext
  have hn2 : n = 2 + (n - 2) := by omega
  let g : Fin n → ℤ := fun i ↦ (NAry.twoSlot n (⟨a⟩ : DiscreteMN ℤ m n) ⟨b⟩ 1 i).val
  change (∏ i : Fin n, g i) = a * b
  rw [← Equiv.prod_comp (finCongr hn2).symm g, Fin.prod_univ_add, Fin.prod_univ_two]
  have h0 : g ((finCongr hn2).symm (Fin.castAdd (n - 2) 0)) = a := by
    dsimp only [g]; rw [NAry.twoSlot_apply]; simp
  have h1 : g ((finCongr hn2).symm (Fin.castAdd (n - 2) 1)) = b := by
    dsimp only [g]; rw [NAry.twoSlot_apply]; simp
  have htail : (∏ r : Fin (n - 2), g ((finCongr hn2).symm (Fin.natAdd 2 r))) = 1 := by
    refine Finset.prod_eq_one fun r _ ↦ ?_
    dsimp only [g]; rw [NAry.twoSlot_apply]
    split_ifs with h1 h2
    · exfalso; simp at h1
    · exfalso; simp at h2; omega
    · rfl
  rw [h0, h1, htail, mul_one]

private lemma mpow_mk_int {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)] (a : ℤ) (u : ℕ) :
    mpow (⟨a⟩ : DiscreteMN ℤ m n) u = ⟨a ^ u⟩ := by
  induction u with | zero => ext; simp | succ u ih => rw [mpow_succ, ih, mulTwo_mk_int, pow_succ]

private lemma mem_principal_mk_iff {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)] (x y : ℤ) :
    (⟨y⟩ : DiscreteMN ℤ m n) ∈ principal (⟨x⟩ : DiscreteMN ℤ m n) ↔ ∃ r : ℤ, y = x * r := by
  rw [mem_principal_iff]
  refine ⟨fun ⟨⟨r⟩, hr⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨⟨r⟩, ?_⟩⟩
  · rw [mulTwo_mk_int, DiscreteMN.ext_iff] at hr; exact hr.trans (mul_comm r x)
  · rw [mulTwo_mk_int, DiscreteMN.ext_iff]; exact hr.trans (mul_comm x r)

private lemma mem_rad_principal_mk_iff {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)] (x y : ℤ) :
    (⟨y⟩ : DiscreteMN ℤ m n) ∈ (principal (⟨x⟩ : DiscreteMN ℤ m n)).rad ↔
      ∃ u : ℕ, 1 ≤ u ∧ ∃ r : ℤ, y ^ u = x * r := by
  rw [mem_rad_iff]
  refine ⟨fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, ?_⟩⟩
  · rw [mpow_mk_int, mem_principal_mk_iff] at hux; exact hux
  · rw [mpow_mk_int, mem_principal_mk_iff]; exact hux

private lemma pow2_ne_three_mul (k : ℕ) (r : ℤ) : (2 : ℤ) ^ k ≠ 3 * r := by
  intro hkr
  have hmod : ((2 : ℤ) ^ k) % 3 = 0 := Int.emod_eq_zero_of_dvd ⟨r, hkr⟩
  have hcases : ∀ t : ℕ, ((2 : ℤ) ^ t) % 3 = 1 ∨ ((2 : ℤ) ^ t) % 3 = 2 := fun t ↦ by
    induction t with
    | zero => decide
    | succ t ih => rcases ih with h | h <;> rw [pow_succ, Int.mul_emod, h] <;> decide
  rcases hcases k with h | h <;> omega

private lemma not_two_mul_eq_pow9 (u : ℕ) (r : ℤ) : 2 * r ≠ (9 : ℤ) ^ u := by
  intro h
  have hmod : ((9 : ℤ) ^ u) % 2 = 0 := Int.emod_eq_zero_of_dvd ⟨r, h.symm⟩
  have hne : ∀ t : ℕ, ((9 : ℤ) ^ t) % 2 = 1 := fun t ↦ by
    induction t with | zero => decide | succ t ih => rw [pow_succ, Int.mul_emod, ih]; decide
  rw [hne u] at hmod; omega

private lemma dvd_two_of_mul_dvd_four {a b q : ℤ} (hq : a * b = 4 * q)
    (ha : ¬ ∃ r, a = 4 * r) : b = 2 * (b / 2) := by
  have hmod : ((a % 4) * (b % 4)) % 4 = 0 := by
    rw [← Int.mul_emod, hq]; exact Int.emod_eq_zero_of_dvd ⟨q, rfl⟩
  have ha0 : a % 4 ≠ 0 := fun h ↦ ha ⟨a / 4, by omega⟩
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with h | h | h | h <;>
    simp only [h] at ha0 hmod
  · exact absurd rfl ha0
  all_goals
    rcases (by omega : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3) with hb | hb | hb | hb <;>
      rw [hb] at hmod <;> first | (exfalso; revert hmod; decide) | omega

private lemma dvd_three_of_mul_dvd_three {a b q : ℤ} (hq : a * b = 3 * q)
    (ha : ¬ ∃ r, a = 3 * r) : b = 3 * (b / 3) := by
  have hmod : ((a % 3) * (b % 3)) % 3 = 0 := by
    rw [← Int.mul_emod, hq]; exact Int.emod_eq_zero_of_dvd ⟨q, rfl⟩
  have ha0 : a % 3 ≠ 0 := fun h ↦ ha ⟨a / 3, by omega⟩
  rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with h | h | h <;>
    simp only [h] at ha0 hmod
  · exact absurd rfl ha0
  all_goals
    rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with hb | hb | hb <;>
      rw [hb] at hmod <;> first | (exfalso; revert hmod; decide) | omega

private lemma dvd_three_of_mul_dvd_nine {a b q : ℤ} (hq : a * b = 9 * q)
    (ha : ¬ ∃ r, a = 9 * r) : b = 3 * (b / 3) := by
  by_cases hb3 : b = 3 * (b / 3)
  · exact hb3
  · have hab3 : a * b = 3 * (3 * q) := hq.trans (by rw [← Int.mul_assoc]; rfl)
    have ha3 : a = 3 * (a / 3) := by
      by_contra ha3'
      exact hb3 (dvd_three_of_mul_dvd_three hab3 fun ⟨r, hr⟩ ↦ ha3' (by omega))
    have h1 : (a / 3) * b = 3 * q :=
      Int.eq_of_mul_eq_mul_left (by decide : (3 : ℤ) ≠ 0) (by rw [← Int.mul_assoc, ← ha3, hab3])
    exact dvd_three_of_mul_dvd_three h1 fun ⟨r, hr⟩ ↦ ha ⟨r, by omega⟩

private lemma mulTwo_mk_mem_principal {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)] (a b : ℤ) :
    mulTwo (⟨a⟩ : DiscreteMN ℤ m n) ⟨b⟩ ∈ principal (⟨a * b⟩ : DiscreteMN ℤ m n) := by
  rw [mulTwo_mk_int, mem_principal_mk_iff]; exact ⟨1, (Int.mul_one _).symm⟩

private lemma nine_not_mem_rad_principal36 {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    (⟨9⟩ : DiscreteMN ℤ m n) ∉ (principal (⟨36⟩ : DiscreteMN ℤ m n)).rad := by
  rw [mem_rad_principal_mk_iff]
  rintro ⟨u, hu, r, hr⟩
  obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  rw [pow_succ] at hr; exact not_two_mul_eq_pow9 (u' + 1) (2 * 9 * r) (by omega)

/-- In `DiscreteMN ℤ m n`, the principal hyperideal generated by `⟨4⟩` is strictly `n`-ary primary
and not prime. -/
theorem exists_strictNAryPrimary_not_isPrime {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    ∃ Q : MNHyperideal (DiscreteMN ℤ m n), Q.IsStrictNAryPrimary ∧ ¬ Q.IsPrime := by
  refine ⟨principal (⟨4⟩ : DiscreteMN ℤ m n), ?_, ?_⟩
  · rw [isStrictNAryPrimary_iff_mulTwo]
    refine ⟨fun htop ↦ ?_, fun ⟨a⟩ ⟨b⟩ hab ↦ ?_⟩
    · obtain ⟨r, hr⟩ := (mem_principal_mk_iff (m := m) (n := n) 4 1).mp (htop ▸ mem_top 1); omega
    · rw [mulTwo_mk_int, mem_principal_mk_iff] at hab
      rw [mem_principal_mk_iff, mem_rad_principal_mk_iff]
      rcases hab with ⟨q, hq⟩
      by_cases ha : ∃ r : ℤ, a = 4 * r
      · exact Or.inl ha
      · obtain ⟨k, rfl⟩ : ∃ k : ℤ, b = 2 * k := ⟨b / 2, dvd_two_of_mul_dvd_four hq ha⟩
        refine Or.inr ⟨2, by omega, ⟨k * k, ?_⟩⟩
        have h42 : (4 : ℤ) = 2 * 2 := rfl
        rw [sq, h42]; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  · intro hprime
    rw [isPrime_iff_mulTwo] at hprime
    rcases hprime.2 ⟨2⟩ ⟨2⟩ (mulTwo_mk_mem_principal 2 2) with h2 | h2 <;>
      · obtain ⟨r, hr⟩ := (mem_principal_mk_iff (m := m) (n := n) 4 2).mp h2; omega

private def pow2Set (m n : ℕ) : Set (DiscreteMN ℤ m n) := {z | ∃ k : ℕ, z.val = (2 : ℤ) ^ k}

private lemma pow2Set_isNAryMultiplicative (m n : ℕ) [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    IsNAryMultiplicative (pow2Set m n) := by
  refine ⟨⟨⟨1⟩, 0, rfl⟩, fun v hv ↦ ?_⟩
  choose k hk using hv
  refine ⟨∑ i : Fin n, k i, ?_⟩
  rw [hmul_apply]; change (∏ i : Fin n, (v i).val) = (2 : ℤ) ^ ∑ i : Fin n, k i
  simp_rw [hk]; rw [Finset.prod_pow_eq_pow_sum]

private lemma disjoint_principal_pow2Set {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    {c : ℤ} (hc : ∃ q : ℤ, c = 3 * q) :
    Disjoint (principal (⟨c⟩ : DiscreteMN ℤ m n) : Set _) (pow2Set m n) := by
  rcases hc with ⟨q, rfl⟩
  rw [Set.disjoint_left]; rintro ⟨z⟩ hz ⟨k, hzk⟩
  obtain ⟨r, rfl⟩ := (mem_principal_mk_iff (m := m) (n := n) (3 * q) z).mp hz
  exact pow2_ne_three_mul k (q * r) (by simpa [mul_assoc] using hzk.symm)

private lemma principal36_strictNArySPrimary_not_narySPrime (m n : ℕ)
    [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    (principal (⟨36⟩ : DiscreteMN ℤ m n)).IsStrictNArySPrimary (pow2Set m n) ∧
      ¬ (principal (⟨36⟩ : DiscreteMN ℤ m n)).IsNArySPrime (pow2Set m n) := by
  refine ⟨?_, ?_⟩
  · rw [isStrictNArySPrimary_iff_mulTwo]
    refine ⟨disjoint_principal_pow2Set ⟨12, rfl⟩, ⟨4⟩, ⟨2, rfl⟩, fun ⟨a⟩ ⟨b⟩ hab ↦ ?_⟩
    rw [mulTwo_mk_int, mem_principal_mk_iff] at hab
    rw [mulTwo_mk_int, mulTwo_mk_int, mem_principal_mk_iff, mem_rad_principal_mk_iff]
    rcases hab with ⟨q, hq⟩
    by_cases ha9 : ∃ r : ℤ, a = 9 * r
    · rcases ha9 with ⟨r, rfl⟩; exact Or.inl ⟨r, by omega⟩
    · have hab9 : a * b = 9 * (4 * q) := hq.trans (by rw [← Int.mul_assoc]; rfl)
      obtain ⟨k, rfl⟩ : ∃ k : ℤ, b = 3 * k := ⟨b / 3, dvd_three_of_mul_dvd_nine hab9 ha9⟩
      refine Or.inr ⟨2, by omega, ⟨4 * (k * k), ?_⟩⟩
      have h36eq : (36 : ℤ) = 4 * 3 * 3 := rfl
      rw [sq, h36eq]; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  · intro hsprime
    obtain ⟨⟨s⟩, ⟨k, hk⟩, h2⟩ := hsprime.mulTwo_or_mulTwo
    rcases h2 ⟨6⟩ ⟨6⟩ (mulTwo_mk_mem_principal 6 6) with h6 | h6 <;>
      · obtain ⟨r, hr⟩ := (mem_principal_mk_iff (m := m) (n := n) 36 (s * 6)).mp
          (by simpa [mulTwo_mk_int] using h6)
        exact pow2_ne_three_mul k (2 * r) (by dsimp at hk; omega)

/-- In `DiscreteMN ℤ m n`, for the `n`-ary multiplicative set `S = {⟨2 ^ k⟩ | k : ℕ}`,
`principal ⟨12⟩` is `n`-ary `S`-prime (and not prime), while `principal ⟨36⟩` is strictly `n`-ary
`S`-primary and neither `n`-ary `S`-prime nor strictly `n`-ary primary. -/
theorem exists_narySPrime_and_strictNArySPrimary {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)] :
    ∃ S : Set (DiscreteMN ℤ m n), IsNAryMultiplicative S ∧
      (∃ P : MNHyperideal (DiscreteMN ℤ m n), P.IsNArySPrime S ∧ ¬ P.IsPrime) ∧
      (∃ Q : MNHyperideal (DiscreteMN ℤ m n),
        Q.IsStrictNArySPrimary S ∧ ¬ Q.IsNArySPrime S ∧ ¬ Q.IsStrictNAryPrimary) := by
  have hS := pow2Set_isNAryMultiplicative m n
  obtain ⟨h36prim, h36nprime⟩ := principal36_strictNArySPrimary_not_narySPrime m n
  refine ⟨pow2Set m n, hS, ⟨principal (⟨12⟩ : DiscreteMN ℤ m n), ?_, ?_⟩,
    ⟨principal (⟨36⟩ : DiscreteMN ℤ m n), h36prim, h36nprime, ?_⟩⟩
  · refine isNArySPrime_of_mulTwo hS (disjoint_principal_pow2Set ⟨4, rfl⟩) ⟨2, rfl⟩
      fun ⟨a⟩ ⟨b⟩ hab ↦ ?_
    rw [mulTwo_mk_int, mem_principal_mk_iff] at hab
    rw [mulTwo_mk_int, mulTwo_mk_int, mem_principal_mk_iff, mem_principal_mk_iff]
    rcases hab with ⟨q, hq⟩
    by_cases ha3 : ∃ r : ℤ, a = 3 * r
    · rcases ha3 with ⟨r, rfl⟩; exact Or.inl ⟨r, by omega⟩
    · have hab3 : a * b = 3 * (4 * q) := hq.trans (by rw [← Int.mul_assoc]; rfl)
      have hb3 := dvd_three_of_mul_dvd_three hab3 ha3
      exact Or.inr ⟨b / 3, by omega⟩
  · intro hprime
    rw [isPrime_iff_mulTwo] at hprime
    rcases hprime.2 ⟨3⟩ ⟨4⟩ (mulTwo_mk_mem_principal 3 4) with h3 | h4
    · obtain ⟨r, hr⟩ := (mem_principal_mk_iff (m := m) (n := n) 12 3).mp h3; omega
    · obtain ⟨r, hr⟩ := (mem_principal_mk_iff (m := m) (n := n) 12 4).mp h4; omega
  · intro hprim
    rw [isStrictNAryPrimary_iff_mulTwo] at hprim
    rcases hprim.2 ⟨4⟩ ⟨9⟩ (mulTwo_mk_mem_principal 4 9) with h4 | h9
    · obtain ⟨r, hr⟩ := (mem_principal_mk_iff (m := m) (n := n) 36 4).mp h4; omega
    · exact nine_not_mem_rad_principal36 h9

/-- In `DiscreteMN ℤ m 2`, `principal ⟨36⟩` is strictly `2`-ary `S`-primary and neither `2`-ary
`S`-prime nor `2`-ary primary. -/
theorem exists_strictNArySPrimary_not_naryPrimary_two {m n : ℕ} [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (hn : n = 2) :
    ∃ S : Set (DiscreteMN ℤ m n), IsNAryMultiplicative S ∧
      ∃ Q : MNHyperideal (DiscreteMN ℤ m n),
        Q.IsStrictNArySPrimary S ∧ ¬ Q.IsNArySPrime S ∧ ¬ Q.IsNAryPrimary := by
  subst hn
  obtain ⟨h36prim, h36nprime⟩ := principal36_strictNArySPrimary_not_narySPrime m 2
  refine ⟨pow2Set m 2, pow2Set_isNAryMultiplicative m 2,
    principal (⟨36⟩ : DiscreteMN ℤ m 2), h36prim, h36nprime, fun hprim ↦ ?_⟩
  rw [isNAryPrimary_iff_mulTwo_of_eq_two rfl] at hprim
  rcases hprim.2 ⟨4⟩ ⟨9⟩ (mulTwo_mk_mem_principal 4 9) with h4 | h9
  · rcases (mem_rad_principal_mk_iff (m := m) (n := 2) 36 4).mp h4 with ⟨u, hu, r, hr⟩
    obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
    rw [pow_succ] at hr
    have h4pow : (4 : ℤ) ^ (u' + 1) = (2 : ℤ) ^ (2 * (u' + 1)) := by rw [pow_mul]; rfl
    exact pow2_ne_three_mul (2 * (u' + 1)) (12 * r) (by rw [← h4pow]; omega)
  · exact nine_not_mem_rad_principal36 h9

end IntBenchmark

end DiscreteMN
