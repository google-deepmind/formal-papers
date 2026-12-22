module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Quotient

/-!
# Cycle-Count Algebra for Finite Permutations

Elementary permutation cycle-counting lemmas for combinatorial map surgeries: multiplying by a
transposition (merging or splitting cycles) and puncturing an element out of a permutation.

## Main declarations

* `Group.orbitSetoid`: `Setoid` of `Equiv.Perm.SameCycle`.
* `Group.numCycles`: number of cycles (orbits) of a permutation.
* `Group.sameCycle_mul_swap_iff_of_not_sameCycle` and `Group.not_sameCycle_mul_swap_of_sameCycle`:
  orbit evolution under multiplying by `Equiv.swap a b`.
* `Group.numCycles_mul_swap_of_not_sameCycle` and `Group.numCycles_mul_swap_of_sameCycle`:
  cycle-count change `±1` under multiplying by a transposition.
* `Group.puncturePerm`: restricting a permutation to `{x // x ≠ a}` by skipping `a`.
* `Group.numCycles_puncturePerm_of_ne` and `Group.numCycles_puncturePerm_of_eq`:
  cycle-count invariance / decrement under puncturing.
-/

@[expose] public section

namespace Group

section PermCycles

/-- Orbit equivalence relation of a permutation `p`. -/
def orbitSetoid {α : Type*} (p : Equiv.Perm α) : Setoid α :=
  ⟨p.SameCycle, Equiv.Perm.SameCycle.equivalence p⟩

/-- Number of cycles (orbits) of a permutation `p`. -/
noncomputable def numCycles {α : Type*} (p : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (orbitSetoid p))

@[simp] theorem orbitSetoid_rel {α : Type*} (p : Equiv.Perm α) (x y : α) :
    (orbitSetoid p).r x y ↔ p.SameCycle x y := Iff.rfl

theorem exists_pos_pow_apply_eq {α : Type*} [Finite α] (p : Equiv.Perm α) (x : α) :
    ∃ k : ℕ, 0 < k ∧ (p ^ k) x = x := by
  let instF : Fintype α := Fintype.ofFinite α
  have hlt : @Fintype.card α instF < Fintype.card (Fin (@Fintype.card α instF + 1)) := by simp
  obtain ⟨i, j, hne, heq⟩ :=
    @Fintype.exists_ne_map_eq_of_card_lt (Fin (@Fintype.card α instF + 1)) α _ instF
      (fun n ↦ (p ^ n.val) x) hlt
  have hne' : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with hlt' | hgt'
  · refine ⟨j.val - i.val, by omega, ?_⟩
    have hmul : (p ^ i.val) ((p ^ (j.val - i.val)) x) = (p ^ i.val) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt')]
      exact heq.symm
    exact (p ^ i.val).injective hmul
  · refine ⟨i.val - j.val, by omega, ?_⟩
    have hmul : (p ^ j.val) ((p ^ (i.val - j.val)) x) = (p ^ j.val) x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hgt')]
      exact heq
    exact (p ^ j.val).injective hmul

theorem sameCycle_iff_exists_nat_pow {α : Type*} [Finite α] (p : Equiv.Perm α)
    (x y : α) : p.SameCycle x y ↔ ∃ k : ℕ, (p ^ k) x = y := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨m, hm_pos, hm_eq⟩ := exists_pos_pow_apply_eq p x
    have hpow : ∀ n : ℕ, (p ^ (n * m)) x = x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hm_eq, ih]
    cases z with
    | ofNat k => exact ⟨k, rfl⟩
    | negSucc k =>
      let r : ℕ := k + 1
      refine ⟨r * m - r, ?_⟩
      have hle : r ≤ r * m := Nat.le_mul_of_pos_right r hm_pos
      have h1 : (p ^ (r : ℤ)) ((p ^ (r * m - r : ℕ)) x) = (p ^ (r * m)) x := by
        rw [zpow_natCast, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]
      rw [hpow r] at h1
      have h2 := congrArg (p ^ (-(r : ℤ))) h1
      have hneg : Int.negSucc k = -(r : ℤ) := rfl
      rw [hneg]
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
        Equiv.Perm.coe_one, id_eq] at h2
      exact h2
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℤ), by simp⟩

private lemma mul_swap_apply_of_ne {α : Type*} [DecidableEq α] (p : Equiv.Perm α)
    {a b x : α} (ha : x ≠ a) (hb : x ≠ b) :
    (p * Equiv.swap a b) x = p x := by
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha hb]

private lemma mul_swap_pow_eq_of_avoid {α : Type*} [DecidableEq α] (p : Equiv.Perm α)
    (a b x : α) : ∀ k : ℕ,
    (∀ j < k, (p ^ j) x ≠ a ∧ (p ^ j) x ≠ b) →
    ((p * Equiv.swap a b) ^ k) x = (p ^ k) x
  | 0, _ => rfl
  | k + 1, havoid => by
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply,
      mul_swap_pow_eq_of_avoid p a b x k (fun j hj ↦ havoid j (Nat.lt_succ_of_lt hj))]
    exact mul_swap_apply_of_ne p (havoid k (Nat.lt_succ_self k)).1 (havoid k (Nat.lt_succ_self k)).2

private lemma exists_min_pos_pow {α : Type*} (p : Equiv.Perm α)
    (x y : α) (h : ∃ k : ℕ, 0 < k ∧ (p ^ k) x = y) :
    ∃ k : ℕ, 0 < k ∧ (p ^ k) x = y ∧ ∀ j, 0 < j → j < k → (p ^ j) x ≠ y := by
  let P : ℕ → Prop := fun k ↦ 0 < k ∧ (p ^ k) x = y
  have hex : ∃ k, P k := h
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro j hj0 hjlt heq
  exact Nat.find_min hex hjlt ⟨hj0, heq⟩

/-- Multiplying by a transposition `(a, b)` between two distinct cycles merges them. -/
theorem sameCycle_mul_swap_iff_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hnot : ¬ p.SameCycle a b) (x y : α) :
    (p * Equiv.swap a b).SameCycle x y ↔
      p.SameCycle x y ∨ (p.SameCycle x a ∧ p.SameCycle y b) ∨
        (p.SameCycle x b ∧ p.SameCycle y a) := by
  let q := p * Equiv.swap a b
  have hqa : q a = p b := by simp [q]
  have hqb : q b = p a := by simp [q]
  have hba_not : ¬ p.SameCycle b a := fun h ↦ hnot h.symm
  have hq_ab : q.SameCycle a b := by
    obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := exists_min_pos_pow p b b (exists_pos_pow_apply_eq p b)
    have havoid : ∀ j < m - 1, (p ^ j) (p b) ≠ a ∧ (p ^ j) (p b) ≠ b := by
      intro j hj
      have hj1 : (p ^ j) (p b) = (p ^ (j + 1)) b := by
        rw [pow_succ, Equiv.Perm.mul_apply]
      rw [hj1]
      refine ⟨fun heq ↦ hba_not ((sameCycle_iff_exists_nat_pow p b a).mpr ⟨j + 1, heq⟩),
        hm_min (j + 1) (by omega) (by omega)⟩
    have hstep : (q ^ m) a = b := by
      have hm1 : m = (m - 1) + 1 := by omega
      rw [hm1, pow_succ, Equiv.Perm.mul_apply, hqa,
        mul_swap_pow_eq_of_avoid p a b (p b) (m - 1) havoid,
        ← Equiv.Perm.mul_apply, ← pow_succ, ← hm1]
      exact hm_eq
    exact (sameCycle_iff_exists_nat_pow q a b).mpr ⟨m, hstep⟩
  have hq_of_p : ∀ u v, p.SameCycle u v → q.SameCycle u v := by
    intro u v huv
    have hstep : ∀ z, q.SameCycle z (p z) := by
      intro z
      by_cases hza : z = a
      · rw [hza]
        exact hq_ab.trans ((sameCycle_iff_exists_nat_pow q b (p a)).mpr ⟨1, by simp [hqb]⟩)
      · by_cases hzb : z = b
        · rw [hzb]
          exact hq_ab.symm.trans ((sameCycle_iff_exists_nat_pow q a (p b)).mpr ⟨1, by simp [hqa]⟩)
        · exact (sameCycle_iff_exists_nat_pow q z (p z)).mpr
            ⟨1, by simp [q, mul_swap_apply_of_ne p hza hzb]⟩
    rcases (sameCycle_iff_exists_nat_pow p u v).mp huv with ⟨k, hk⟩
    rw [← hk]
    clear huv hk
    induction k with
    | zero => exact Equiv.Perm.SameCycle.refl q u
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hstep ((p ^ k) u))
  constructor
  · intro hqxy
    have hstep : ∀ z, p.SameCycle z (q z) ∨
        (p.SameCycle z a ∧ p.SameCycle (q z) b) ∨
        (p.SameCycle z b ∧ p.SameCycle (q z) a) := by
      intro z
      by_cases hza : z = a
      · rw [hza]
        exact Or.inr (Or.inl ⟨Equiv.Perm.SameCycle.refl p a,
          by rw [hqa]; exact ((sameCycle_iff_exists_nat_pow p b (p b)).mpr ⟨1, by simp⟩).symm⟩)
      · by_cases hzb : z = b
        · rw [hzb]
          exact Or.inr (Or.inr ⟨Equiv.Perm.SameCycle.refl p b,
            by rw [hqb]; exact ((sameCycle_iff_exists_nat_pow p a (p a)).mpr ⟨1, by simp⟩).symm⟩)
        · exact Or.inl ((sameCycle_iff_exists_nat_pow p z (q z)).mpr
            ⟨1, by simp [q, mul_swap_apply_of_ne p hza hzb]⟩)
    rcases (sameCycle_iff_exists_nat_pow q x y).mp hqxy with ⟨k, hk⟩
    rw [← hk]
    clear hqxy hk
    induction k with
    | zero => exact Or.inl (Equiv.Perm.SameCycle.refl p x)
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hs := hstep ((q ^ k) x)
      rcases ih with h1 | ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;> rcases hs with h2 | ⟨h2a, h2b⟩ | ⟨h2b, h2a⟩
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (Or.inl ⟨h1.trans h2a, h2b⟩)
      · exact Or.inr (Or.inr ⟨h1.trans h2b, h2a⟩)
      · exact Or.inr (Or.inl ⟨h1a, h2.symm.trans h1b⟩)
      · exact False.elim (hnot (h2a.symm.trans h1b))
      · exact Or.inl (h1a.trans h2a.symm)
      · exact Or.inr (Or.inr ⟨h1b, h2.symm.trans h1a⟩)
      · exact Or.inl (h1b.trans h2b.symm)
      · exact False.elim (hnot (h1a.symm.trans h2b))
  · rintro (h | ⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact hq_of_p x y h
    · exact (hq_of_p x a ha).trans (hq_ab.trans (hq_of_p y b hb).symm)
    · exact (hq_of_p x b hb).trans (hq_ab.symm.trans (hq_of_p y a ha).symm)

/-- Multiplying by a transposition `(a, b)` inside one cycle splits `a` and `b` apart. -/
theorem not_sameCycle_mul_swap_of_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hsame : p.SameCycle a b) (hne : a ≠ b) :
    ¬ (p * Equiv.swap a b).SameCycle a b := by
  let q := p * Equiv.swap a b
  have hqa : q a = p b := by simp [q]
  have hex_ba : ∃ k : ℕ, 0 < k ∧ (p ^ k) b = a := by
    rcases (sameCycle_iff_exists_nat_pow p b a).mp hsame.symm with ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact False.elim (hne hk.symm)
    · exact ⟨k, hpos, hk⟩
  obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := exists_min_pos_pow p b a hex_ba
  have havoid : ∀ j < m - 1, (p ^ j) (p b) ≠ a ∧ (p ^ j) (p b) ≠ b := by
    intro j hj
    have hj1 : (p ^ j) (p b) = (p ^ (j + 1)) b := by rw [pow_succ, Equiv.Perm.mul_apply]
    rw [hj1]
    refine ⟨hm_min (j + 1) (by omega) (by omega), fun heq ↦ ?_⟩
    have hrem : (p ^ (m - (j + 1))) b = a := by
      have h1 : (p ^ (m - (j + 1))) ((p ^ (j + 1)) b) = a := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
        exact hm_eq
      rwa [heq] at h1
    exact hm_min (m - (j + 1)) (by omega) (by omega) hrem
  have hpow_q : ∀ j, j ≤ m → j ≠ 0 → (q ^ j) a = (p ^ j) b := by
    intro j hj hj0
    have hj1 : j = (j - 1) + 1 := by omega
    rw [hj1, pow_succ, Equiv.Perm.mul_apply, hqa,
      mul_swap_pow_eq_of_avoid p a b (p b) (j - 1) (fun i hi ↦ havoid i (by omega)),
      ← Equiv.Perm.mul_apply, ← pow_succ, ← hj1]
  have hqm : (q ^ m) a = a := by rw [hpow_q m le_rfl (by omega), hm_eq]
  have hqmod : ∀ k : ℕ, (q ^ k) a = (q ^ (k % m)) a := by
    intro k
    have hdiv : (q ^ (m * (k / m))) a = a := by
      induction k / m with
      | zero => simp
      | succ t ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hqm, ih]
    conv_lhs => rw [← Nat.div_add_mod k m]
    rw [pow_add, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add,
      Equiv.Perm.mul_apply, hdiv]
  intro hqab
  rcases (sameCycle_iff_exists_nat_pow q a b).mp hqab with ⟨k, hk⟩
  rw [hqmod k] at hk
  have hlt : k % m < m := Nat.mod_lt k hm_pos
  rcases Nat.eq_zero_or_pos (k % m) with h0 | hpos
  · rw [h0] at hk
    exact hne hk
  · rw [hpow_q (k % m) (Nat.le_of_lt hlt) (by omega)] at hk
    have hj1 : (p ^ (k % m - 1)) (p b) = b := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hpos]
      exact hk
    exact (havoid (k % m - 1) (by omega)).2 hj1

/-- Merging two distinct cycles by a transposition decreases `numCycles` by `1`. -/
theorem numCycles_mul_swap_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hnot : ¬ p.SameCycle a b) :
    numCycles (p * Equiv.swap a b) + 1 = numCycles p := by
  let q := p * Equiv.swap a b
  let Qp := Quotient (orbitSetoid p)
  let Qq := Quotient (orbitSetoid q)
  classical
  let proj : Qp → Qq := Quotient.lift (fun x ↦ Quotient.mk (orbitSetoid q) x) fun x y hxy ↦
    Quotient.sound ((sameCycle_mul_swap_iff_of_not_sameCycle p hnot x y).mpr (Or.inl hxy))
  let qa : Qp := Quotient.mk (orbitSetoid p) a
  let qb : Qp := Quotient.mk (orbitSetoid p) b
  have hne : qa ≠ qb := fun h ↦ hnot (Quotient.exact h)
  have hsurj : Function.Surjective proj := fun y ↦
    Quotient.inductionOn y fun x ↦ ⟨Quotient.mk (orbitSetoid p) x, rfl⟩
  let e : Option Qq ≃ Qp :=
    { toFun := fun o ↦
        match o with
        | none => qb
        | some y =>
          if y = Quotient.mk (orbitSetoid q) a then qa
          else Classical.choose (hsurj y)
      invFun := fun z ↦ if z = qb then none else some (proj z)
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some y =>
          by_cases hya : y = Quotient.mk (orbitSetoid q) a
          · rw [hya]
            simp only [↓reduceIte, hne]
            rfl
          · simp only [hya, ↓reduceIte]
            have hspec : proj (Classical.choose (hsurj y)) = y := Classical.choose_spec (hsurj y)
            have hneb : Classical.choose (hsurj y) ≠ qb := by
              intro heq
              rw [heq] at hspec
              have hqb_proj : proj qb = Quotient.mk (orbitSetoid q) a :=
                Quotient.sound ((sameCycle_mul_swap_iff_of_not_sameCycle p hnot b a).mpr
                  (Or.inr (Or.inr ⟨Equiv.Perm.SameCycle.refl p b,
                    Equiv.Perm.SameCycle.refl p a⟩)))
              exact hya (hspec.symm.trans hqb_proj)
            simp [hneb, hspec]
      right_inv := fun z ↦ by
        by_cases hzb : z = qb
        · simp [hzb]
        · simp only [hzb, ↓reduceIte]
          by_cases hpa : proj z = Quotient.mk (orbitSetoid q) a
          · simp only [hpa, ↓reduceIte]
            refine Quotient.inductionOn z (fun x hzb' hpa' ↦ ?_) hzb hpa
            have hrel := (sameCycle_mul_swap_iff_of_not_sameCycle p hnot x a).mp
              (Quotient.exact hpa')
            rcases hrel with hx_a | ⟨hx_a, _⟩ | ⟨hx_b, _⟩
            · exact Quotient.sound hx_a.symm
            · exact Quotient.sound hx_a.symm
            · exact False.elim (hzb' (Quotient.sound hx_b))
          · simp only [hpa, ↓reduceIte]
            have hspec : proj (Classical.choose (hsurj (proj z))) = proj z :=
              Classical.choose_spec (hsurj (proj z))
            generalize Classical.choose (hsurj (proj z)) = w at hspec ⊢
            refine Quotient.inductionOn₂ w z (fun u v hpa' hspec' ↦ ?_) hpa hspec
            have hrel := (sameCycle_mul_swap_iff_of_not_sameCycle p hnot u v).mp
              (Quotient.exact hspec')
            rcases hrel with huv | ⟨hua, hvb⟩ | ⟨hub, hva⟩
            · exact Quotient.sound huv
            · exact False.elim (hpa' (Quotient.sound
                ((sameCycle_mul_swap_iff_of_not_sameCycle p hnot v a).mpr
                  (Or.inr (Or.inr ⟨hvb, Equiv.Perm.SameCycle.refl p a⟩)))))
            · exact False.elim (hpa' (Quotient.sound
                ((sameCycle_mul_swap_iff_of_not_sameCycle p hnot v a).mpr (Or.inl hva)))) }
  have hcard : Nat.card (Option Qq) = Nat.card Qp := Nat.card_congr e
  have hfinQq : Finite Qq := Quotient.finite _
  let instQq : Fintype Qq := Fintype.ofFinite Qq
  have hopt : Nat.card (Option Qq) = Nat.card Qq + 1 := by
    rw [@Nat.card_eq_fintype_card (Option Qq) (@instFintypeOption Qq instQq),
      @Nat.card_eq_fintype_card Qq instQq, @Fintype.card_option Qq instQq]
  exact hopt.symm.trans hcard

/-- Splitting one cycle by a transposition increases `numCycles` by `1`. -/
theorem numCycles_mul_swap_of_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) {a b : α} (hsame : p.SameCycle a b) (hne : a ≠ b) :
    numCycles (p * Equiv.swap a b) = numCycles p + 1 := by
  have hnot := not_sameCycle_mul_swap_of_sameCycle p hsame hne
  have h := numCycles_mul_swap_of_not_sameCycle (p * Equiv.swap a b) hnot
  have hcancel : (p * Equiv.swap a b) * Equiv.swap a b = p := by
    ext x
    simp
  rw [hcancel] at h
  exact h.symm

/-- Puncture a single element `a` out of a permutation `p` on `{x // x ≠ a}`. -/
def puncturePerm {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (a : α) :
    Equiv.Perm {x : α // x ≠ a} where
  toFun x := ⟨if p x.val = a then p a else p x.val, by
    by_cases h : p x.val = a
    · simp only [h, ↓reduceIte]
      intro hpa
      exact x.property (p.injective (h.trans hpa.symm))
    · simp only [h, ↓reduceIte]; exact h⟩
  invFun x := ⟨if p.symm x.val = a then p.symm a else p.symm x.val, by
    by_cases h : p.symm x.val = a
    · simp only [h, ↓reduceIte]
      intro hpa
      exact x.property (p.symm.injective (h.trans hpa.symm))
    · simp only [h, ↓reduceIte]; exact h⟩
  left_inv x := by
    ext
    dsimp only
    by_cases h : p x.val = a
    · simp only [h, ↓reduceIte]
      have h1 : p.symm (p a) = a := p.symm_apply_apply a
      simp only [h1, ↓reduceIte]
      exact p.symm_apply_eq.mpr h.symm
    · simp only [h, ↓reduceIte]
      have h1 : p.symm (p x.val) = x.val := p.symm_apply_apply x.val
      simp only [h1, x.property, ↓reduceIte]
  right_inv x := by
    ext
    dsimp only
    by_cases h : p.symm x.val = a
    · simp only [h, ↓reduceIte]
      have h1 : p (p.symm a) = a := p.apply_symm_apply a
      simp only [h1, ↓reduceIte]
      exact p.eq_symm_apply.mp h.symm
    · simp only [h, ↓reduceIte]
      have h1 : p (p.symm x.val) = x.val := p.apply_symm_apply x.val
      simp only [h1, x.property, ↓reduceIte]

theorem sameCycle_puncturePerm_iff {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) (a : α) (x y : {x : α // x ≠ a}) :
    (puncturePerm p a).SameCycle x y ↔ p.SameCycle x.val y.val := by
  let q := puncturePerm p a
  constructor
  · intro hq
    have hstep : ∀ z : {z : α // z ≠ a}, p.SameCycle z.val (q z).val := by
      intro z
      dsimp [q, puncturePerm]
      by_cases h : p z.val = a
      · simp only [h, ↓reduceIte]
        have h1 : p.SameCycle z.val a := (sameCycle_iff_exists_nat_pow p z.val a).mpr ⟨1, by simpa⟩
        have h2 : p.SameCycle a (p a) := (sameCycle_iff_exists_nat_pow p a (p a)).mpr ⟨1, by simp⟩
        exact h1.trans h2
      · simp only [h, ↓reduceIte]
        exact (sameCycle_iff_exists_nat_pow p z.val (p z.val)).mpr ⟨1, by simp⟩
    rcases (sameCycle_iff_exists_nat_pow q x y).mp hq with ⟨k, hk⟩
    rw [← hk]
    clear hq hk
    induction k with
    | zero => exact Equiv.Perm.SameCycle.refl p x.val
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (hstep ((q ^ k) x))
  · intro hp
    rcases (sameCycle_iff_exists_nat_pow p x.val y.val).mp hp with ⟨k, hk⟩
    suffices hgen : ∀ n : ℕ, ∀ u : {u : α // u ≠ a},
        (p ^ n) u.val = y.val → q.SameCycle u y from hgen k x hk
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu
      cases n with
      | zero =>
        have : u = y := Subtype.ext hu
        rw [this]
      | succ m =>
        rw [pow_succ, Equiv.Perm.mul_apply] at hu
        by_cases hpa : p u.val = a
        · cases m with
          | zero =>
            simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hu
            exact False.elim (y.property (hu.symm.trans hpa))
          | succ r =>
            rw [pow_succ, Equiv.Perm.mul_apply, hpa] at hu
            have hqu : (q u).val = p a := by simp [q, puncturePerm, hpa]
            have hstep : q.SameCycle u (q u) :=
              (sameCycle_iff_exists_nat_pow q u (q u)).mpr ⟨1, by simp⟩
            have hrest : q.SameCycle (q u) y := ih r (by omega) (q u) (by rwa [hqu])
            exact hstep.trans hrest
        · have hqu : (q u).val = p u.val := by simp [q, puncturePerm, hpa]
          have hstep : q.SameCycle u (q u) :=
            (sameCycle_iff_exists_nat_pow q u (q u)).mpr ⟨1, by simp⟩
          have hrest : q.SameCycle (q u) y := ih m (by omega) (q u) (by rwa [hqu])
          exact hstep.trans hrest

/-- Puncturing a non-fixed element preserves `numCycles`. -/
theorem numCycles_puncturePerm_of_ne {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) {a : α} (hne : p a ≠ a) :
    numCycles (puncturePerm p a) = numCycles p := by
  let q := puncturePerm p a
  let Qq := Quotient (orbitSetoid q)
  let Qp := Quotient (orbitSetoid p)
  let f : Qq → Qp := Quotient.lift (fun x ↦ Quotient.mk (orbitSetoid p) x.val) fun x y hxy ↦
    Quotient.sound ((sameCycle_puncturePerm_iff p a x y).mp hxy)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun u v huv ↦ ?_) hxy
      exact Quotient.sound ((sameCycle_puncturePerm_iff p a u v).mpr (Quotient.exact huv))
    · intro y
      refine Quotient.inductionOn y fun x ↦ ?_
      by_cases hxa : x = a
      · rw [hxa]
        refine ⟨Quotient.mk (orbitSetoid q) ⟨p a, hne⟩, Quotient.sound ?_⟩
        exact ((sameCycle_iff_exists_nat_pow p a (p a)).mpr ⟨1, by simp⟩).symm
      · exact ⟨Quotient.mk (orbitSetoid q) ⟨x, hxa⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hbij)

/-- Puncturing a fixed point decreases `numCycles` by `1`. -/
theorem numCycles_puncturePerm_of_eq {α : Type*} [Finite α] [DecidableEq α]
    (p : Equiv.Perm α) {a : α} (heq : p a = a) :
    numCycles (puncturePerm p a) + 1 = numCycles p := by
  let q := puncturePerm p a
  let Qq := Quotient (orbitSetoid q)
  let Qp := Quotient (orbitSetoid p)
  classical
  have hfix : ∀ x : α, p.SameCycle x a ↔ x = a := by
    intro x
    constructor
    · intro h
      rcases (sameCycle_iff_exists_nat_pow p a x).mp h.symm with ⟨k, hk⟩
      rw [← hk]
      clear h hk
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, heq]
    · intro hxa; rw [hxa]
  let f : Option Qq → Qp := fun o ↦
    match o with
    | none => Quotient.mk (orbitSetoid p) a
    | some y => Quotient.liftOn y (fun x ↦ Quotient.mk (orbitSetoid p) x.val) fun x y hxy ↦
        Quotient.sound ((sameCycle_puncturePerm_iff p a x y).mp hxy)
  have hbij : Function.Bijective f := by
    constructor
    · intro o₁ o₂ h
      cases o₁ with
      | none =>
        cases o₂ with
        | none => rfl
        | some y =>
          refine Quotient.inductionOn y (fun u hu ↦ ?_) h
          exact False.elim (u.property ((hfix u.val).mp (Quotient.exact hu).symm))
      | some x =>
        cases o₂ with
        | none =>
          refine Quotient.inductionOn x (fun u hu ↦ ?_) h
          exact False.elim (u.property ((hfix u.val).mp (Quotient.exact hu)))
        | some y =>
          congr 1
          refine Quotient.inductionOn₂ x y (fun u v huv ↦ ?_) h
          exact Quotient.sound ((sameCycle_puncturePerm_iff p a u v).mpr (Quotient.exact huv))
    · intro y
      refine Quotient.inductionOn y fun x ↦ ?_
      by_cases hxa : x = a
      · rw [hxa]; exact ⟨none, rfl⟩
      · exact ⟨some (Quotient.mk (orbitSetoid q) ⟨x, hxa⟩), rfl⟩
  have hcard : Nat.card (Option Qq) = Nat.card Qp := Nat.card_congr (Equiv.ofBijective f hbij)
  have hfinQq : Finite Qq := Quotient.finite _
  let instQq : Fintype Qq := Fintype.ofFinite Qq
  have hopt : Nat.card (Option Qq) = Nat.card Qq + 1 := by
    rw [@Nat.card_eq_fintype_card (Option Qq) (@instFintypeOption Qq instQq),
      @Nat.card_eq_fintype_card Qq instQq, @Fintype.card_option Qq instQq]
  exact hopt.symm.trans hcard

/-- Conjugation by an equivalence preserves `numCycles`. -/
theorem numCycles_conj {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (p : Equiv.Perm β) :
    numCycles (e.trans (p.trans e.symm)) = numCycles p := by
  let q : Equiv.Perm α := e.trans (p.trans e.symm)
  have hpow : ∀ k : ℕ, ∀ x : α, (q ^ k) x = e.symm ((p ^ k) (e x)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      simp [q]
  have hsc : ∀ x y : α, q.SameCycle x y ↔ p.SameCycle (e x) (e y) := by
    intro x y
    rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hpow] at hk
      exact e.symm.injective (hk.trans (e.symm_apply_apply y).symm)
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hpow, hk, e.symm_apply_apply]⟩
  let f : Quotient (orbitSetoid q) → Quotient (orbitSetoid p) :=
    Quotient.lift (fun x ↦ Quotient.mk (orbitSetoid p) (e x)) fun x y hxy ↦
      Quotient.sound ((hsc x y).mp hxy)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      refine Quotient.inductionOn₂ x y (fun u v huv ↦ ?_) hxy
      exact Quotient.sound ((hsc u v).mpr (Quotient.exact huv))
    · intro y
      refine Quotient.inductionOn y fun x ↦ ⟨Quotient.mk (orbitSetoid q) (e.symm x), by simp [f]⟩
  exact Nat.card_congr (Equiv.ofBijective f hbij)

/-- Definitional unfolding of `numCycles`. -/
theorem numCycles_def {α : Type*} (p : Equiv.Perm α) :
    numCycles p = Nat.card (Quotient (orbitSetoid p)) := rfl

/-- Underlying value of `puncturePerm p a x`. -/
theorem puncturePerm_val_apply {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (a : α)
    (x : {y : α // y ≠ a}) :
    (puncturePerm p a x).val = if p x.val = a then p a else p x.val := rfl

end PermCycles

end Group
