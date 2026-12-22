module

public import PaperLib.RingTheory.Nilpotent.PrimeRadical

import Mathlib.RingTheory.Artinian.Ring
import TauCeti.RingTheory.Ideal.Operations

/-!
# Locally Nilpotent Ideals, the Levitzki Radical, and Kőthe's Upper Nilradical

We develop locally nilpotent ideals, Kőthe's nil-sum property, Levitzki's locally nilpotent sum
theorem, the Levitzki locally nilpotent radical, Kőthe's upper nilradical, the four-tier
noncommutative radical chain, noncommutative Levitzki's theorem for left Noetherian rings, and
Artinian radical collapse:

1. **Locally nilpotent ideals and sum theorems (`Ideal.IsLocallyNilpotent`)**:
   - Definition, monotonicity, and bridges between nilpotent ideals, locally nilpotent ideals, and
     nil ideals (`Ideal.isLocallyNilpotent_bot`, `Ideal.IsLocallyNilpotent.mono`,
     `Ideal.IsLocallyNilpotent.isNilpotent_of_mem`, `Ideal.IsLocallyNilpotent.of_isNilpotent`).
   - Kőthe's nil-sum property `Ideal.isNilpotent_mem_sup` for the sum of a two-sided nil ideal and
     a nil left ideal, and Levitzki's locally nilpotent sum theorem `Ideal.IsLocallyNilpotent.sup`
     for the sum of a locally nilpotent two-sided ideal and a locally nilpotent left ideal.
2. **Levitzki radical, Kőthe upper nilradical, and the four-tier radical chain**:
   - `Ring.levitzkiRadical` and `Ring.upperNilradical` with their greatest-ideal characterizations
     (`Ring.le_levitzkiRadical_iff`, `Ring.le_upperNilradical_iff`), self-closure theorems
     (`Ring.isLocallyNilpotent_levitzkiRadical`, `Ring.isNilpotent_of_mem_upperNilradical`),
     and two-sided semiprimality `Ring.instIsTwoSidedSemiprimeLevitzkiRadical`.
   - The global four-tier chain `Ring.primeRadical R ≤ Ring.levitzkiRadical R ≤
     Ring.upperNilradical R ≤ Ring.jacobson R` (`Ring.primeRadical_le_levitzkiRadical`,
     `Ring.levitzkiRadical_le_upperNilradical`, `Ring.upperNilradical_le_jacobson`) and commutative
     collapses (`Ring.upperNilradical_eq_nilradical`, `Ring.levitzkiRadical_eq_nilradical`).
3. **Noncommutative Levitzki's theorem, Artinian collapse, and `[Nontrivial]` witnesses**:
   - Nilpotency of `Ring.upperNilradical R` and equality of the three nil radicals in any left
     Noetherian ring (`IsNoetherianRing.isNilpotent_upperNilradical`,
     `IsNoetherianRing.primeRadical_eq_upperNilradical`,
     `IsNoetherianRing.levitzkiRadical_eq_upperNilradical`,
     `IsNoetherianRing.isNilpotent_primeRadical`, `IsNoetherianRing.isNilpotent_levitzkiRadical`).
   - Collapse of all four radicals onto `Ring.jacobson R` in any left Artinian ring
     (`IsArtinianRing.primeRadical_eq_jacobson`, `IsArtinianRing.levitzkiRadical_eq_jacobson`,
     `IsArtinianRing.upperNilradical_eq_jacobson`).
   - Concrete `[Nontrivial]` evaluations and separation witnesses on `ℤ` and `ZMod 4`
     (`Ring.levitzkiRadical_int`, `Ring.upperNilradical_int`, `Ring.levitzkiRadical_zmod_four`,
     `Ring.upperNilradical_zmod_four`, `Ring.upperNilradical_zmod_four_ne_bot`,
     `Ideal.exists_isLocallyNilpotent_and_not_isLocallyNilpotent_zmod_four`).

## Main declarations

* `Ideal.IsLocallyNilpotent`, `Ideal.isLocallyNilpotent_bot`, `Ideal.IsLocallyNilpotent.mono`,
  `Ideal.IsLocallyNilpotent.isNilpotent_of_mem`, `Ideal.IsLocallyNilpotent.of_isNilpotent`: locally
  nilpotent ideals.
* `Ideal.isNilpotent_mem_sup`, `Ideal.IsLocallyNilpotent.sup`: Kőthe's nil-sum theorem and
  Levitzki's locally nilpotent sum theorem.
* `Ring.levitzkiRadical`, `Ring.upperNilradical`, `Ring.isLocallyNilpotent_levitzkiRadical`,
  `Ring.isNilpotent_of_mem_upperNilradical`, `Ring.le_levitzkiRadical_iff`,
  `Ring.le_upperNilradical_iff`, `Ring.instIsTwoSidedSemiprimeLevitzkiRadical`: the Levitzki
  locally nilpotent radical and Kőthe's upper nilradical.
* `Ring.primeRadical_le_levitzkiRadical`, `Ring.levitzkiRadical_le_upperNilradical`,
  `Ring.upperNilradical_le_jacobson`, `Ring.levitzkiRadical_eq_nilradical`,
  `Ring.upperNilradical_eq_nilradical`: the four-tier radical chain and commutative collapses.
* `IsNoetherianRing.isNilpotent_upperNilradical`,
  `IsNoetherianRing.primeRadical_eq_upperNilradical`,
  `IsNoetherianRing.levitzkiRadical_eq_upperNilradical`,
  `IsNoetherianRing.isNilpotent_primeRadical`, `IsNoetherianRing.isNilpotent_levitzkiRadical`:
  noncommutative Levitzki's theorem for left Noetherian rings.
* `IsArtinianRing.primeRadical_eq_jacobson`, `IsArtinianRing.levitzkiRadical_eq_jacobson`,
  `IsArtinianRing.upperNilradical_eq_jacobson`: Artinian radical collapse.
* `Ring.levitzkiRadical_int`, `Ring.upperNilradical_int`, `Ring.levitzkiRadical_zmod_four`,
  `Ring.upperNilradical_zmod_four`, `Ring.upperNilradical_zmod_four_ne_bot`,
  `Ideal.exists_isLocallyNilpotent_and_not_isLocallyNilpotent_zmod_four`: `[Nontrivial]` witnesses.

## References

* Jooyoung Shin, *Jacobson radicals of Ore extensions*, arXiv:2405.16342 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

/-! ### Locally Nilpotent Ideals, Kőthe's Sum Property, and Levitzki's Sum Property -/

namespace Ideal

private theorem split_first_true {α : Type*} :
    ∀ p : List (Bool × α), (∀ z ∈ p, z.1 = false) ∨
      ∃ (p₁ : List (Bool × α)) (a' : α) (p₂ : List (Bool × α)),
        p = p₁ ++ (true, a') :: p₂ ∧ ∀ z ∈ p₁, z.1 = false
  | [] => Or.inl (by simp)
  | (true, a') :: tl => Or.inr ⟨[], a', tl, rfl, by simp⟩
  | (false, b) :: tl =>
    (split_first_true tl).imp
      (fun hall z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ by simp [h]) (hall z))
      fun ⟨p₁, a', p₂, htl, hp₁⟩ ↦ ⟨(false, b) :: p₁, a', p₂, by simp [htl],
        fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ by simp [h]) (hp₁ z)⟩

section LocallyNilpotent
variable {R : Type*} [Semiring R]

/-- An ideal `I` of `R` is locally nilpotent if every finite subset `F ⊆ I` has a uniform product
vanishing length `n`. -/
def IsLocallyNilpotent (I : Ideal R) : Prop :=
  ∀ F : Finset R, (↑F : Set R) ⊆ I →
    ∃ n : ℕ, ∀ l : List R, l.length = n → (∀ x ∈ l, x ∈ F) → l.prod = 0

/-- Definitional unfolding of `Ideal.IsLocallyNilpotent`. -/
theorem isLocallyNilpotent_def (I : Ideal R) :
    I.IsLocallyNilpotent = (∀ F : Finset R, (↑F : Set R) ⊆ I →
      ∃ n : ℕ, ∀ l : List R, l.length = n → (∀ x ∈ l, x ∈ F) → l.prod = 0) := rfl

/-- Characterization of `Ideal.IsLocallyNilpotent I`: every finite subset `F ⊆ I` has a uniform
length `n` at which all products of length `n` from `F` vanish. -/
@[grind =] theorem isLocallyNilpotent_iff {I : Ideal R} :
    I.IsLocallyNilpotent ↔ ∀ F : Finset R, (↑F : Set R) ⊆ I →
      ∃ n : ℕ, ∀ l : List R, l.length = n → (∀ x ∈ l, x ∈ F) → l.prod = 0 := Iff.rfl

/-- The bottom ideal `⊥` is locally nilpotent. -/
theorem isLocallyNilpotent_bot : (⊥ : Ideal R).IsLocallyNilpotent := by
  refine fun F hF ↦ ⟨1, fun l hl hmem ↦ ?_⟩
  rcases l with _ | ⟨x, _ | _⟩
  · cases hl
  · simp [Ideal.mem_bot.mp (hF (hmem x List.mem_cons_self))]
  · cases hl

/-- Monotonicity of local nilpotence under ideal inclusion. -/
theorem IsLocallyNilpotent.mono {I J : Ideal R} (hIJ : I ≤ J) (hJ : J.IsLocallyNilpotent) :
    I.IsLocallyNilpotent := fun F hFI ↦ hJ F (hFI.trans hIJ)

/-- Every element of a locally nilpotent ideal is nilpotent. -/
theorem IsLocallyNilpotent.isNilpotent_of_mem {I : Ideal R} (hI : I.IsLocallyNilpotent) {a : R}
    (ha : a ∈ I) : IsNilpotent a := by
  have hsub : (↑({a} : Finset R) : Set R) ⊆ I := by
    rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact ha
  obtain ⟨n, hn⟩ := hI {a} hsub
  refine ⟨n, ?_⟩
  simpa only [List.prod_replicate] using hn (List.replicate n a) List.length_replicate fun x hx ↦
    Finset.mem_singleton.mpr (List.eq_of_mem_replicate hx)

/-- Every nilpotent ideal is locally nilpotent. -/
theorem IsLocallyNilpotent.of_isNilpotent {I : Ideal R} (hI : IsNilpotent I) :
    I.IsLocallyNilpotent := by
  obtain ⟨n, hn⟩ := hI
  refine fun F hFI ↦ ⟨n, fun l hlen hmem ↦ Ideal.mem_bot.mp ?_⟩
  rw [← Ideal.zero_eq_bot, ← hn, ← hlen]; exact list_prod_mem_pow fun x hx ↦ hFI (hmem x hx)

private theorem add_pow_mem_of_isTwoSided {I : Ideal R} [I.IsTwoSided] {a : R} (ha : a ∈ I)
    (b : R) : ∀ m : ℕ, ∃ u ∈ I, (a + b) ^ m = u + b ^ m
  | 0 => ⟨0, I.zero_mem, by simp⟩
  | m + 1 => by
    obtain ⟨u, hu, ih⟩ := add_pow_mem_of_isTwoSided ha b m
    exact ⟨u * (a + b) + b ^ m * a,
      I.add_mem (I.mul_mem_right (a + b) hu) (I.mul_mem_left (b ^ m) ha),
      by rw [pow_succ, ih, add_mul, mul_add (b ^ m) a b, ← pow_succ, add_assoc]⟩

/-- **Kőthe's Nil-Sum Property**: if `I` is a two-sided nil ideal and `J` is a nil left ideal,
then every element of `I ⊔ J` is nilpotent. -/
theorem isNilpotent_mem_sup {I J : Ideal R} [I.IsTwoSided] (hI : ∀ x ∈ I, IsNilpotent x)
    (hJ : ∀ x ∈ J, IsNilpotent x) {z : R} (hz : z ∈ I ⊔ J) : IsNilpotent z := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨m, hm⟩ := hJ b hb
  obtain ⟨u, hu, hpow⟩ := add_pow_mem_of_isTwoSided ha b m
  rw [hm, add_zero] at hpow; obtain ⟨k, hk⟩ := hI u hu
  exact ⟨m * k, by rw [pow_mul, hpow, hk]⟩

private theorem list_mul_sum (a : R) : ∀ l : List R, a * l.sum = (l.map (a * ·)).sum
  | [] => by simp
  | x :: tl => by simp [mul_add, list_mul_sum a tl]

private theorem exists_sum_tagged {A₀ B : Finset R} :
    ∀ L : List R, (∀ z ∈ L, ∃ a ∈ A₀, ∃ b ∈ B, a + b = z) →
      ∃ T : List (List (Bool × R)), L.prod = (T.map fun tl ↦ (tl.map Prod.snd).prod).sum ∧
        ∀ tl ∈ T, tl.length = L.length ∧
          ∀ p ∈ tl, (p.1 = true → p.2 ∈ A₀) ∧ (p.1 = false → p.2 ∈ B)
  | [], _ => ⟨[[]], by simp, by simp⟩
  | z :: rest, hL => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hL z List.mem_cons_self
    obtain ⟨T, hprod, hT⟩ := exists_sum_tagged rest fun w hw ↦ hL w (List.mem_cons_of_mem _ hw)
    refine ⟨T.map ((true, a) :: ·) ++ T.map ((false, b) :: ·), ?_, fun tl htl ↦ ?_⟩
    · rw [List.prod_cons, hprod, add_mul, list_mul_sum, list_mul_sum]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_cons,
        List.prod_cons]
    · simp only [List.mem_append, List.mem_map] at htl
      rcases htl with ⟨tl', htl', rfl⟩ | ⟨tl', htl', rfl⟩ <;> obtain ⟨hlen, hmem⟩ := hT tl' htl'
      · exact ⟨by simp [hlen], fun p hp ↦ (List.mem_cons.mp hp).elim
          (fun h ↦ ⟨fun _ ↦ h ▸ ha, fun hf ↦ by simp [h] at hf⟩) (hmem p)⟩
      · exact ⟨by simp [hlen], fun p hp ↦ (List.mem_cons.mp hp).elim
          (fun h ↦ ⟨fun ht ↦ by simp [h] at ht, fun _ ↦ h ▸ hb⟩) (hmem p)⟩

private def bProds (B : Finset R) [DecidableEq R] : ℕ → Finset R
  | 0 => ∅
  | k + 1 => insert 1 (B.biUnion fun b ↦ (bProds B k).image (b * ·))

private theorem prod_mem_bProds [DecidableEq R] {B : Finset R} :
    ∀ {k : ℕ} {w : List R}, w.length < k → (∀ x ∈ w, x ∈ B) → w.prod ∈ bProds B k
  | 0, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | _ + 1, [], _, _ => Finset.mem_insert_self 1 _
  | _ + 1, b :: _, hlt, hw => Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr
      ⟨b, hw b List.mem_cons_self, Finset.mem_image_of_mem (b * ·) <|
        prod_mem_bProds (Nat.lt_of_succ_lt_succ hlt) fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)⟩

private theorem split_tagged_prefix {A₀ B : Finset R} {n m_rem : ℕ}
    (hB_zero : ∀ w : List R, w.length = n → (∀ x ∈ w, x ∈ B) → w.prod = 0)
    {tl : List (Bool × R)} (hlen : n + m_rem ≤ tl.length)
    (hvalid : ∀ z ∈ tl, (z.1 = true → z.2 ∈ A₀) ∧ (z.1 = false → z.2 ∈ B)) :
    (tl.map Prod.snd).prod = 0 ∨
      ∃ (w : List R) (a' : R) (tl' : List (Bool × R)),
        w.length < n ∧ (∀ x ∈ w, x ∈ B) ∧ a' ∈ A₀ ∧ m_rem ≤ tl'.length ∧
          (∀ z ∈ tl', (z.1 = true → z.2 ∈ A₀) ∧ (z.1 = false → z.2 ∈ B)) ∧
          (tl.map Prod.snd).prod = w.prod * (a' * (tl'.map Prod.snd).prod) := by
  let p := tl.take n; let q := tl.drop n
  have hpq : p ++ q = tl := List.take_append_drop n tl
  have hp_len : p.length = n := List.length_take_of_le (by omega)
  have hq_len : m_rem ≤ q.length := by
    have hsum : tl.length = n + q.length := by
      simpa [hp_len, q] using congr_arg List.length hpq.symm
    omega
  rcases split_first_true p with hall | ⟨p₁, a', p₂, hp_split, hp₁_false⟩
  · left
    have hpB : ∀ x ∈ p.map Prod.snd, x ∈ B := fun x hx ↦ by
      obtain ⟨z, hzp, rfl⟩ := List.mem_map.mp hx
      exact (hvalid z (List.mem_of_mem_take hzp)).2 (hall z hzp)
    rw [← hpq, List.map_append, List.prod_append, hB_zero _ (by simp [hp_len]) hpB, zero_mul]
  · right
    refine ⟨p₁.map Prod.snd, a', p₂ ++ q, ?_, ?_, ?_, by simp only [List.length_append]; omega,
      fun z hz ↦ ?_, ?_⟩
    · have hs := congr_arg List.length hp_split
      simp only [hp_len, List.length_append, List.length_cons, List.length_map] at hs ⊢; omega
    · intro x hx; obtain ⟨z, hzp₁, rfl⟩ := List.mem_map.mp hx
      exact (hvalid z (List.mem_of_mem_take (hp_split ▸ List.mem_append_left _ hzp₁))).2
        (hp₁_false z hzp₁)
    · exact (hvalid (true, a')
        (List.mem_of_mem_take (hp_split ▸ List.mem_append_right _ List.mem_cons_self))).1 rfl
    · exact (List.mem_append.mp hz).elim
        (fun h ↦ hvalid z (List.mem_of_mem_take
          (hp_split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))))
        (fun h ↦ hvalid z (List.mem_of_mem_drop h))
    · have htl_eq : tl = p₁ ++ (true, a') :: (p₂ ++ q) := by
        rw [← hpq, hp_split, List.append_assoc, List.cons_append]
      rw [htl_eq, List.map_append, List.prod_append, List.map_cons, List.prod_cons]

private theorem levitzki_block_factor [DecidableEq R] {A₀ B : Finset R} {n : ℕ} (hn_pos : 0 < n)
    (hB_zero : ∀ w : List R, w.length = n → (∀ x ∈ w, x ∈ B) → w.prod = 0) :
    let A₁ : Finset R := A₀.biUnion fun a ↦ (bProds B n).image (a * ·)
    ∀ (k : ℕ) {a : R}, a ∈ A₀ → ∀ {tl : List (Bool × R)},
      k * n ≤ tl.length →
      (∀ z ∈ tl, (z.1 = true → z.2 ∈ A₀) ∧ (z.1 = false → z.2 ∈ B)) →
      a * (tl.map Prod.snd).prod = 0 ∨
        ∃ (u : List R) (sfx : R),
          u.length = k + 1 ∧ (∀ y ∈ u, y ∈ A₁) ∧ a * (tl.map Prod.snd).prod = u.prod * sfx := by
  intro A₁ k
  have mem_A₁ : ∀ {a : R} {w : List R}, a ∈ A₀ → w.length < n → (∀ x ∈ w, x ∈ B) →
      a * w.prod ∈ A₁ := fun ha hlen hw ↦
    Finset.mem_biUnion.mpr ⟨_, ha, Finset.mem_image_of_mem _ (prod_mem_bProds hlen hw)⟩
  induction k with
  | zero =>
    intro a ha tl _ _
    refine Or.inr ⟨[a], (tl.map Prod.snd).prod, rfl, fun y hy ↦ ?_, by simp⟩
    rw [List.mem_singleton.mp hy]; simpa using mem_A₁ (w := []) ha hn_pos (by simp)
  | succ k ih =>
    intro a ha tl hlen hvalid
    have hlen' : n + k * n ≤ tl.length := by rw [Nat.succ_mul] at hlen; omega
    rcases split_tagged_prefix hB_zero hlen' hvalid with
      h0 | ⟨w, a', tl', hw_lt, hwB, ha', htl'_len, htl'_valid, htl_eq⟩
    · left; rw [h0, mul_zero]
    · rcases ih ha' htl'_len htl'_valid with hzero | ⟨u, sfx, hu_len, hu_mem, hu_eq⟩
      · left; rw [htl_eq, hzero, mul_zero, mul_zero]
      · right
        refine ⟨(a * w.prod) :: u, sfx, by simp [hu_len], fun y hy ↦
          (List.mem_cons.mp hy).elim (fun h ↦ h ▸ mem_A₁ ha hw_lt hwB) (hu_mem y), ?_⟩
        simp only [htl_eq, hu_eq, List.prod_cons, mul_assoc]

/-- **Levitzki's Sum Property**: the supremum `I ⊔ J` of a locally nilpotent two-sided ideal `I`
and a locally nilpotent left ideal `J` in a unital semiring `R` is locally nilpotent. -/
theorem IsLocallyNilpotent.sup {I J : Ideal R} [I.IsTwoSided]
    (hI : I.IsLocallyNilpotent) (hJ : J.IsLocallyNilpotent) :
    (I ⊔ J).IsLocallyNilpotent := by
  classical
  intro F hFIJ
  have hex : ∀ z : R, ∃ p : R × R, z ∈ I ⊔ J → p.1 ∈ I ∧ p.2 ∈ J ∧ p.1 + p.2 = z := fun z ↦ by
    by_cases hz : z ∈ I ⊔ J
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hz; exact ⟨(a, b), fun _ ↦ ⟨ha, hb, hab⟩⟩
    · exact ⟨(0, 0), fun h ↦ False.elim (hz h)⟩
  let pairOf : R → R × R := fun z ↦ Classical.choose (hex z)
  have hpair_spec : ∀ {z : R}, z ∈ F →
      (pairOf z).1 ∈ I ∧ (pairOf z).2 ∈ J ∧ (pairOf z).1 + (pairOf z).2 = z :=
    fun hz ↦ Classical.choose_spec (hex _) (hFIJ hz)
  let A₀ : Finset R := F.image (fun z ↦ (pairOf z).1)
  let B : Finset R := F.image (fun z ↦ (pairOf z).2)
  have hA₀I : (↑A₀ : Set R) ⊆ I := fun _ hx ↦ by
    obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.mp hx; exact (hpair_spec hzF).1
  have hBJ : (↑B : Set R) ⊆ J := fun _ hy ↦ by
    obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.mp hy; exact (hpair_spec hzF).2.1
  obtain ⟨n₀, hn₀⟩ := hJ B hBJ
  have hB_zero : ∀ w : List R, w.length = n₀ + 1 → (∀ x ∈ w, x ∈ B) → w.prod = 0 := by
    rintro (_ | ⟨b, tl⟩) hlen hwB
    · cases hlen
    · rw [List.prod_cons, hn₀ tl (Nat.succ.inj hlen) fun x hx ↦ hwB x (List.mem_cons_of_mem _ hx),
        mul_zero]
  let A₁ : Finset R := A₀.biUnion fun a ↦ (bProds B (n₀ + 1)).image (a * ·)
  have hA₁I : (↑A₁ : Set R) ⊆ I := fun _ hy ↦ by
    obtain ⟨a, haA₀, hp_im⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hp_im
    exact I.mul_mem_right p (hA₀I haA₀)
  obtain ⟨m, hm⟩ := hI A₁ hA₁I
  refine ⟨m * (n₀ + 1), fun L hL_len hLF ↦ ?_⟩
  rcases m with _ | k
  · simp only [Nat.zero_mul, List.length_eq_zero_iff] at hL_len
    subst hL_len; exact hm [] rfl (by simp)
  · obtain ⟨T, hprod, hT⟩ := exists_sum_tagged L fun z hz ↦
      ⟨(pairOf z).1, Finset.mem_image_of_mem (fun w ↦ (pairOf w).1) (hLF z hz),
        (pairOf z).2, Finset.mem_image_of_mem (fun w ↦ (pairOf w).2) (hLF z hz),
        (hpair_spec (hLF z hz)).2.2⟩
    rw [hprod]; refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨tl, htl_mem, rfl⟩ := List.mem_map.mp hx
    obtain ⟨htl_len, hvalid⟩ := hT tl htl_mem
    have hlen' : (n₀ + 1) + k * (n₀ + 1) ≤ tl.length := by
      rw [htl_len, hL_len, Nat.succ_mul]; omega
    rcases split_tagged_prefix hB_zero hlen' hvalid with
      h0 | ⟨w, a₀, tl', _, _, ha₀, htl'_len, htl'_valid, htl_eq⟩
    · exact h0
    · rcases levitzki_block_factor (Nat.succ_pos n₀) hB_zero k ha₀ htl'_len htl'_valid with
        hzero | ⟨u, sfx, hu_len, hu_mem, hu_eq⟩
      · rw [htl_eq, hzero, mul_zero]
      · rw [htl_eq, hu_eq, hm u hu_len hu_mem, zero_mul, mul_zero]

end LocallyNilpotent
end Ideal

/-! ### Levitzki Radical, Kőthe Upper Nilradical, and the Four-Tier Radical Chain -/

namespace Ring

section SemiringRadicals
variable {R : Type*} [Semiring R]

variable (R) in
/-- The Levitzki locally nilpotent radical of `R`, the supremum of all two-sided locally nilpotent
ideals. -/
def levitzkiRadical : Ideal R := sSup {I : Ideal R | I.IsTwoSided ∧ I.IsLocallyNilpotent}

variable (R) in
/-- Definitional unfolding of `Ring.levitzkiRadical`. -/
theorem levitzkiRadical_def :
    Ring.levitzkiRadical R = sSup {I : Ideal R | I.IsTwoSided ∧ I.IsLocallyNilpotent} := rfl

variable (R) in
/-- `Ring.levitzkiRadical R` is a two-sided ideal of `R`. -/
instance instIsTwoSidedLevitzkiRadical : (Ring.levitzkiRadical R).IsTwoSided :=
  Ideal.isTwoSided_sSup fun _ hI ↦ hI.1

/-- Every locally nilpotent two-sided ideal is contained in `Ring.levitzkiRadical R`. -/
theorem le_levitzkiRadical_of_isLocallyNilpotent {I : Ideal R} [h2 : I.IsTwoSided]
    (hI : I.IsLocallyNilpotent) : I ≤ Ring.levitzkiRadical R := le_sSup ⟨h2, hI⟩

variable (R) in
/-- Kőthe's upper nilradical of `R`, the supremum of all two-sided nil ideals. -/
def upperNilradical : Ideal R := sSup {I : Ideal R | I.IsTwoSided ∧ ∀ x ∈ I, IsNilpotent x}

variable (R) in
/-- Definitional unfolding of `Ring.upperNilradical`. -/
theorem upperNilradical_def :
    Ring.upperNilradical R = sSup {I : Ideal R | I.IsTwoSided ∧ ∀ x ∈ I, IsNilpotent x} := rfl

variable (R) in
/-- `Ring.upperNilradical R` is a two-sided ideal of `R`. -/
instance instIsTwoSidedUpperNilradical : (Ring.upperNilradical R).IsTwoSided :=
  Ideal.isTwoSided_sSup fun _ hI ↦ hI.1

/-- Every two-sided nil ideal is contained in `Ring.upperNilradical R`. -/
theorem le_upperNilradical_of_forall_isNilpotent {I : Ideal R} [h2 : I.IsTwoSided]
    (hI : ∀ x ∈ I, IsNilpotent x) : I ≤ Ring.upperNilradical R := le_sSup ⟨h2, hI⟩

/-- Membership in Kőthe's upper nilradical holds if and only if `x` lies in some two-sided nil
ideal of `R`. -/
theorem mem_upperNilradical_iff {x : R} :
    x ∈ Ring.upperNilradical R ↔
      ∃ I : Ideal R, I.IsTwoSided ∧ (∀ y ∈ I, IsNilpotent y) ∧ x ∈ I := by
  let 𝒮 : Set (Ideal R) := {I : Ideal R | I.IsTwoSided ∧ ∀ y ∈ I, IsNilpotent y}
  have hbot : (⊥ : Ideal R) ∈ 𝒮 :=
    ⟨inferInstance, fun y hy ↦ Ideal.mem_bot.mp hy ▸ IsNilpotent.zero⟩
  have hdir : DirectedOn (· ≤ ·) 𝒮 := fun I hI J hJ ↦
    ⟨I ⊔ J, ⟨@Ideal.isTwoSided_sup R _ I J hI.1 hJ.1,
      fun z hz ↦ @Ideal.isNilpotent_mem_sup R _ I J hI.1 hI.2 hJ.2 z hz⟩, le_sup_left, le_sup_right⟩
  refine ⟨fun hx ↦ ?_, fun ⟨I, hI2, hInil, hxI⟩ ↦
    (@le_upperNilradical_of_forall_isNilpotent R _ I hI2 hInil) hxI⟩
  obtain ⟨I, hI, hxI⟩ := (Submodule.mem_sSup_of_directed ⟨⊥, hbot⟩ hdir).mp hx
  exact ⟨I, hI.1, hI.2, hxI⟩

/-- Every element of Kőthe's upper nilradical `Ring.upperNilradical R` is nilpotent. -/
theorem isNilpotent_of_mem_upperNilradical {x : R} (hx : x ∈ Ring.upperNilradical R) :
    IsNilpotent x := by
  obtain ⟨I, _, hInil, hxI⟩ := mem_upperNilradical_iff.mp hx
  exact hInil x hxI

/-- A two-sided ideal `I` of `R` is contained in `Ring.upperNilradical R` if and only if every
element of `I` is nilpotent. -/
@[grind =] theorem le_upperNilradical_iff {I : Ideal R} [I.IsTwoSided] :
    I ≤ Ring.upperNilradical R ↔ ∀ x ∈ I, IsNilpotent x :=
  ⟨fun hIJ _ hx ↦ isNilpotent_of_mem_upperNilradical (hIJ hx),
    le_upperNilradical_of_forall_isNilpotent⟩

/-- Membership in the Levitzki radical holds if and only if `x` lies in some locally nilpotent
two-sided ideal of `R`. -/
theorem mem_levitzkiRadical_iff {x : R} :
    x ∈ Ring.levitzkiRadical R ↔
      ∃ I : Ideal R, I.IsTwoSided ∧ I.IsLocallyNilpotent ∧ x ∈ I := by
  let ℒ : Set (Ideal R) := {I : Ideal R | I.IsTwoSided ∧ I.IsLocallyNilpotent}
  have hbot : (⊥ : Ideal R) ∈ ℒ := ⟨inferInstance, Ideal.isLocallyNilpotent_bot⟩
  have hdir : DirectedOn (· ≤ ·) ℒ := fun I hI J hJ ↦
    ⟨I ⊔ J, ⟨@Ideal.isTwoSided_sup R _ I J hI.1 hJ.1,
      @Ideal.IsLocallyNilpotent.sup R _ I J hI.1 hI.2 hJ.2⟩, le_sup_left, le_sup_right⟩
  refine ⟨fun hx ↦ ?_, fun ⟨I, hI2, hIloc, hxI⟩ ↦
    (@le_levitzkiRadical_of_isLocallyNilpotent R _ I hI2 hIloc) hxI⟩
  obtain ⟨I, hI, hxI⟩ := (Submodule.mem_sSup_of_directed ⟨⊥, hbot⟩ hdir).mp hx
  exact ⟨I, hI.1, hI.2, hxI⟩

variable (R) in
/-- Levitzki's locally nilpotent radical `Ring.levitzkiRadical R` is itself locally nilpotent. -/
theorem isLocallyNilpotent_levitzkiRadical : (Ring.levitzkiRadical R).IsLocallyNilpotent := by
  classical
  let ℒ : Set (Ideal R) := {I : Ideal R | I.IsTwoSided ∧ I.IsLocallyNilpotent}
  have hbot : (⊥ : Ideal R) ∈ ℒ := ⟨inferInstance, Ideal.isLocallyNilpotent_bot⟩
  have hsup : ∀ {I J : Ideal R}, I ∈ ℒ → J ∈ ℒ → I ⊔ J ∈ ℒ := fun {I J} hI hJ ↦
    ⟨@Ideal.isTwoSided_sup R _ I J hI.1 hJ.1,
      @Ideal.IsLocallyNilpotent.sup R _ I J hI.1 hI.2 hJ.2⟩
  have hfin : ∀ F : Finset R, (↑F : Set R) ⊆ Ring.levitzkiRadical R →
      ∃ I ∈ ℒ, (↑F : Set R) ⊆ I := by
    intro F; refine Finset.induction_on F (fun _ ↦ ⟨⊥, hbot, by simp⟩) fun x s _ ih hsub ↦ ?_
    have hx : x ∈ Ring.levitzkiRadical R := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self x s))
    obtain ⟨I₁, hI₁2, hI₁loc, hxI₁⟩ := mem_levitzkiRadical_iff.mp hx
    obtain ⟨I₂, hI₂, hsI₂⟩ := ih ((Finset.coe_subset.mpr (Finset.subset_insert x s)).trans hsub)
    refine ⟨I₁ ⊔ I₂, hsup ⟨hI₁2, hI₁loc⟩ hI₂, ?_⟩; rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨Ideal.mem_sup_left hxI₁, hsI₂.trans (SetLike.coe_subset_coe.mpr le_sup_right)⟩
  intro F hFL; obtain ⟨I, hI, hFI⟩ := hfin F hFL; exact hI.2 F hFI

/-- A two-sided ideal `I` of `R` is contained in `Ring.levitzkiRadical R` if and only if `I` is
locally nilpotent. -/
@[simp, grind =] theorem le_levitzkiRadical_iff {I : Ideal R} [I.IsTwoSided] :
    I ≤ Ring.levitzkiRadical R ↔ I.IsLocallyNilpotent :=
  ⟨fun hIL ↦ Ideal.IsLocallyNilpotent.mono hIL (isLocallyNilpotent_levitzkiRadical R),
    le_levitzkiRadical_of_isLocallyNilpotent⟩

private theorem pair_list_factor {F F₂ : Finset R} (hF₂ : ∀ x ∈ F, ∀ y ∈ F, x * y ∈ F₂) :
    ∀ {k : ℕ} {l : List R}, l.length = 2 * k → (∀ x ∈ l, x ∈ F) →
      ∃ l₂ : List R, l₂.length = k ∧ (∀ z ∈ l₂, z ∈ F₂) ∧ l₂.prod = l.prod
  | 0, l, hlen, _ => by
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at hlen
    exact ⟨[], by simp, by simp, by simp [hlen]⟩
  | k + 1, [], hlen, _ => by cases hlen
  | k + 1, [_], hlen, _ => by simp only [List.length_cons, List.length_nil] at hlen; omega
  | k + 1, x :: y :: tl, hlen, hmem => by
    have htl_len : tl.length = 2 * k := by simp only [List.length_cons] at hlen; omega
    obtain ⟨tl₂, htl₂_len, htl₂_mem, htl₂_prod⟩ := pair_list_factor hF₂ htl_len fun u hu ↦
      hmem u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
    refine ⟨(x * y) :: tl₂, by simp [htl₂_len], fun z hz ↦ (List.mem_cons.mp hz).elim
      (fun h ↦ h ▸ hF₂ x (hmem x List.mem_cons_self) y
        (hmem y (List.mem_cons_of_mem _ List.mem_cons_self))) (htl₂_mem z), ?_⟩
    rw [List.prod_cons, htl₂_prod, List.prod_cons, List.prod_cons, mul_assoc]

variable (R) in
/-- `Ring.levitzkiRadical R` is a two-sided semiprime ideal of `R`. -/
instance instIsTwoSidedSemiprimeLevitzkiRadical :
    (Ring.levitzkiRadical R).IsTwoSidedSemiprime where
  le_of_sq_le {J} _ hJJ := by
    classical
    refine le_levitzkiRadical_of_isLocallyNilpotent fun F hFJ ↦ ?_
    let F₂ : Finset R := F.biUnion fun x ↦ F.image (x * ·)
    have hF₂ : ∀ x ∈ F, ∀ y ∈ F, x * y ∈ F₂ := fun x hx y hy ↦
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem _ hy⟩
    have hF₂L : (↑F₂ : Set R) ⊆ Ring.levitzkiRadical R := fun z hz ↦ by
      obtain ⟨x, hxF, hy_im⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hy_im
      exact hJJ (Submodule.mul_mem_mul (hFJ hxF) (hFJ hyF))
    obtain ⟨m, hm⟩ := isLocallyNilpotent_levitzkiRadical R F₂ hF₂L
    refine ⟨2 * m, fun l hlen hmem ↦ ?_⟩
    obtain ⟨l₂, hl₂_len, hl₂_mem, hl₂_prod⟩ := pair_list_factor hF₂ hlen hmem
    rw [← hl₂_prod, hm l₂ hl₂_len hl₂_mem]

variable (R) in
/-- `Ring.primeRadical R ≤ Ring.levitzkiRadical R` in any unital semiring `R`. -/
theorem primeRadical_le_levitzkiRadical : Ring.primeRadical R ≤ Ring.levitzkiRadical R := by
  rw [Ring.primeRadical_def]
  exact (Ideal.primeRadical_mono bot_le).trans_eq
    (Ideal.isTwoSidedSemiprime_iff_primeRadical_eq_self.mp inferInstance)

variable (R) in
/-- `Ring.levitzkiRadical R ≤ Ring.upperNilradical R` in any unital semiring `R`. -/
theorem levitzkiRadical_le_upperNilradical : Ring.levitzkiRadical R ≤ Ring.upperNilradical R :=
  sSup_le_sSup fun _ hI ↦ ⟨hI.1, fun _ hx ↦ hI.2.isNilpotent_of_mem hx⟩

end SemiringRadicals

section CommSemiringCollapse
variable (R : Type*) [CommSemiring R]

/-- Over a commutative semiring, `Ring.upperNilradical R = nilradical R`. -/
theorem upperNilradical_eq_nilradical : Ring.upperNilradical R = nilradical R :=
  le_antisymm (fun _ hx ↦ mem_nilradical.mpr (isNilpotent_of_mem_upperNilradical hx))
    (le_upperNilradical_of_forall_isNilpotent fun _ hx ↦ mem_nilradical.mp hx)

/-- Over a commutative semiring, `Ring.levitzkiRadical R = nilradical R`. -/
theorem levitzkiRadical_eq_nilradical : Ring.levitzkiRadical R = nilradical R :=
  le_antisymm ((levitzkiRadical_le_upperNilradical R).trans (upperNilradical_eq_nilradical R).le)
    ((Ring.primeRadical_eq_nilradical R).symm.le.trans (primeRadical_le_levitzkiRadical R))

end CommSemiringCollapse

/-- In any unital ring `R`, `Ring.upperNilradical R ≤ Ring.jacobson R`. -/
theorem upperNilradical_le_jacobson (R : Type*) [Ring R] :
    Ring.upperNilradical R ≤ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot]; refine sSup_le fun I hI x hxI ↦ Ideal.mem_jacobson_iff.mpr fun y ↦ ?_
  have hnil : IsNilpotent (y * x) := hI.2 (y * x) (I.mul_mem_left y hxI)
  obtain ⟨z, hz⟩ :=
    (hnil.isUnit_add_right_of_commute isUnit_one (Commute.one_right _)).exists_left_inv
  refine ⟨z, Ideal.mem_bot.mpr ?_⟩; rw [mul_add, mul_one, ← mul_assoc] at hz; rw [hz, sub_self]

end Ring

/-! ### Noncommutative Levitzki's Theorem and Artinian Radical Collapse -/

namespace IsNoetherianRing

private def leftAnnihilatorIdeal {S : Type*} [Semiring S] (u : S) : Ideal S where
  carrier := {s : S | s * u = 0}
  zero_mem' := zero_mul u
  add_mem' {a b} ha hb := by change (a + b) * u = 0; rw [add_mul, ha, hb, add_zero]
  smul_mem' r {a} ha := by change (r • a) * u = 0; rw [smul_eq_mul, mul_assoc, ha, mul_zero]

private theorem pow_two_mul_le {S : Type*} [Semiring S] {K N : Ideal S} [K.IsTwoSided]
    (hKK : K * K ≤ N) : ∀ m : ℕ, K ^ (2 * m) ≤ N ^ m
  | 0 => le_rfl
  | m + 1 => by
    have hK2 : K ^ 2 ≤ N := by rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one]; exact hKK
    rw [Nat.mul_succ, Ideal.IsTwoSided.pow_add, Submodule.pow_succ]
    exact Ideal.mul_mono (pow_two_mul_le hKK m) hK2

section Noetherian
variable (R : Type*) [Ring R] [IsNoetherianRing R]

/-- **Noncommutative Levitzki's Theorem**: in a left Noetherian ring `R`, Kőthe's upper nilradical
`Ring.upperNilradical R` is a nilpotent ideal. -/
theorem isNilpotent_upperNilradical : IsNilpotent (Ring.upperNilradical R) := by
  classical
  let U : Ideal R := Ring.upperNilradical R
  let 𝒩 : Set (Ideal R) := {I : Ideal R | I.IsTwoSided ∧ IsNilpotent I}
  have hbot : (⊥ : Ideal R) ∈ 𝒩 :=
    ⟨inferInstance, 1, by rw [Submodule.pow_one, Ideal.zero_eq_bot]⟩
  obtain ⟨N : Ideal R, ⟨hN2, m₀, hm₀⟩, hN_max⟩ :=
    (set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R)) 𝒩 ⟨⊥, hbot⟩
  have hm₀_bot : N ^ m₀ = ⊥ := by rwa [← Ideal.zero_eq_bot]
  by_cases hUN : U ≤ N
  · refine ⟨m₀, ?_⟩
    rw [Ideal.zero_eq_bot, ← le_bot_iff, ← hm₀_bot]; exact Ideal.pow_right_mono hUN m₀
  · exfalso
    obtain ⟨r₀, hr₀U, hr₀N⟩ := Set.not_subset.mp hUN
    have : Ideal.IsTwoSided N := hN2
    let mk : R →+* R ⧸ N := Ideal.Quotient.mk N
    have hmk_surj : Function.Surjective mk := Ideal.Quotient.mk_surjective
    have : IsNoetherianRing (R ⧸ N) := isNoetherianRing_of_surjective R (R ⧸ N) mk hmk_surj
    have hbot_semiprime : (⊥ : Ideal (R ⧸ N)).IsTwoSidedSemiprime := by
      refine { le_of_sq_le := fun {J} _ hJJ ↦ ?_ }
      let K : Ideal R := Ideal.comap mk J
      have hNK : N ≤ K := fun x hx ↦ by
        simp only [K, Ideal.mem_comap, mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx, J.zero_mem]
      have hKK : K * K ≤ N := Ideal.mul_le.mpr fun a ha b hb ↦
        (Ideal.Quotient.eq_zero_iff_mem (I := N)).mp <| by
          change mk (a * b) = 0; rw [map_mul]
          exact Ideal.mem_bot.mp (hJJ (Submodule.mul_mem_mul ha hb))
      have hK_nil : IsNilpotent K :=
        ⟨2 * m₀, by rw [Ideal.zero_eq_bot, ← le_bot_iff, ← hm₀_bot]; exact pow_two_mul_le hKK m₀⟩
      have hKN : K = N := le_antisymm
        (by by_contra hnot; exact hN_max K ⟨inferInstance, hK_nil⟩ (lt_of_le_not_ge hNK hnot)) hNK
      intro s hsJ; obtain ⟨r, rfl⟩ := hmk_surj s
      exact Ideal.mem_bot.mpr ((Ideal.Quotient.eq_zero_iff_mem (I := N)).mpr (hKN ▸ hsJ))
    let W : Ideal (R ⧸ N) := Ideal.map mk U
    have hW_nil : ∀ w ∈ W, IsNilpotent w := fun w hw ↦ by
      obtain ⟨r, hrU, rfl⟩ := (Ideal.mem_map_iff_of_surjective mk hmk_surj).mp hw
      exact (Ring.isNilpotent_of_mem_upperNilradical hrU).map mk
    have hr₀_mk_ne : mk r₀ ≠ 0 := fun h0 ↦ hr₀N ((Ideal.Quotient.eq_zero_iff_mem (I := N)).mp h0)
    let 𝒜 : Set (Ideal (R ⧸ N)) :=
      {I : Ideal (R ⧸ N) | ∃ x ∈ W, x ≠ 0 ∧ I = leftAnnihilatorIdeal x}
    obtain ⟨_, ⟨x₀, hx₀W, hx₀_ne, rfl⟩, h𝒜_max⟩ :=
      (set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian (R ⧸ N) (R ⧸ N))) 𝒜
        ⟨leftAnnihilatorIdeal (mk r₀), mk r₀, Ideal.mem_map_of_mem mk hr₀U, hr₀_mk_ne, rfl⟩
    have hxyx : ∀ y : R ⧸ N, x₀ * y * x₀ = 0 := fun y ↦ by
      let z : R ⧸ N := y * x₀
      obtain ⟨n, hn⟩ := hW_nil z (W.mul_mem_left y hx₀W)
      have hex : ∃ k : ℕ, x₀ * z ^ k = 0 := ⟨n, by rw [hn, mul_zero]⟩
      let k := Nat.find hex
      have hk_spec : x₀ * z ^ k = 0 := Nat.find_spec hex
      have hk_ne_zero : k ≠ 0 := fun hk0 ↦ by
        rw [hk0, pow_zero, mul_one] at hk_spec; exact hx₀_ne hk_spec
      obtain ⟨i, hki⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
      let u : R ⧸ N := x₀ * z ^ i
      have hu_ne : u ≠ 0 := Nat.find_min hex (by change i < k; omega)
      have huW : u ∈ W := W.mul_mem_right (z ^ i) hx₀W
      have hlAnn_le : leftAnnihilatorIdeal x₀ ≤ leftAnnihilatorIdeal u := fun s hs ↦ by
        change s * (x₀ * z ^ i) = 0; have hs0 : s * x₀ = 0 := hs; rw [← mul_assoc, hs0, zero_mul]
      have hlAnn_eq : leftAnnihilatorIdeal u = leftAnnihilatorIdeal x₀ := le_antisymm
        (by
          by_contra hnot
          exact h𝒜_max (leftAnnihilatorIdeal u) ⟨u, huW, hu_ne, rfl⟩
            (lt_of_le_not_ge hlAnn_le hnot))
        hlAnn_le
      have hx₀y_u : x₀ * y ∈ leftAnnihilatorIdeal u := by
        change (x₀ * y) * (x₀ * z ^ i) = 0
        calc
          (x₀ * y) * (x₀ * z ^ i) = x₀ * ((y * x₀) * z ^ i) := by simp only [mul_assoc]
          _ = x₀ * z ^ (i + 1) := by rw [← pow_succ']
          _ = x₀ * z ^ k := congr_arg (fun t ↦ x₀ * z ^ t) hki.symm
          _ = 0 := hk_spec
      have hx₀y_x₀ : x₀ * y ∈ leftAnnihilatorIdeal x₀ := hlAnn_eq ▸ hx₀y_u
      exact hx₀y_x₀
    exact hx₀_ne <| Ideal.mem_bot.mp <|
      (Ideal.isTwoSidedSemiprime_iff_forall_mul_mem.mp hbot_semiprime).2 x₀ fun y ↦
        Ideal.mem_bot.mpr (hxyx y)

/-- In a left Noetherian ring `R`, `Ring.primeRadical R = Ring.upperNilradical R`. -/
theorem primeRadical_eq_upperNilradical : Ring.primeRadical R = Ring.upperNilradical R :=
  le_antisymm
    ((Ring.primeRadical_le_levitzkiRadical R).trans (Ring.levitzkiRadical_le_upperNilradical R))
    (Ring.le_primeRadical_of_isNilpotent (isNilpotent_upperNilradical R))

/-- In a left Noetherian ring `R`, `Ring.levitzkiRadical R = Ring.upperNilradical R`. -/
theorem levitzkiRadical_eq_upperNilradical : Ring.levitzkiRadical R = Ring.upperNilradical R :=
  le_antisymm (Ring.levitzkiRadical_le_upperNilradical R)
    ((primeRadical_eq_upperNilradical R).symm.le.trans (Ring.primeRadical_le_levitzkiRadical R))

/-- In a left Noetherian ring `R`, `Ring.primeRadical R` is nilpotent. -/
theorem isNilpotent_primeRadical : IsNilpotent (Ring.primeRadical R) :=
  (primeRadical_eq_upperNilradical R).symm ▸ isNilpotent_upperNilradical R

/-- In a left Noetherian ring `R`, `Ring.levitzkiRadical R` is nilpotent. -/
theorem isNilpotent_levitzkiRadical : IsNilpotent (Ring.levitzkiRadical R) :=
  (levitzkiRadical_eq_upperNilradical R).symm ▸ isNilpotent_upperNilradical R

end Noetherian
end IsNoetherianRing

namespace IsArtinianRing

section Artinian
variable (R : Type*) [Ring R] [IsArtinianRing R]

/-- In a left Artinian ring `R`, `Ring.primeRadical R = Ring.jacobson R`. -/
theorem primeRadical_eq_jacobson : Ring.primeRadical R = Ring.jacobson R :=
  le_antisymm
    (((Ring.primeRadical_le_levitzkiRadical R).trans
      (Ring.levitzkiRadical_le_upperNilradical R)).trans (Ring.upperNilradical_le_jacobson R))
    (Ring.le_primeRadical_of_isNilpotent (IsArtinianRing.isNilpotent_jacobson R))

/-- In a left Artinian ring `R`, `Ring.levitzkiRadical R = Ring.jacobson R`. -/
theorem levitzkiRadical_eq_jacobson : Ring.levitzkiRadical R = Ring.jacobson R :=
  le_antisymm
    ((Ring.levitzkiRadical_le_upperNilradical R).trans (Ring.upperNilradical_le_jacobson R))
    ((primeRadical_eq_jacobson R).symm.le.trans (Ring.primeRadical_le_levitzkiRadical R))

/-- In a left Artinian ring `R`, `Ring.upperNilradical R = Ring.jacobson R`. -/
theorem upperNilradical_eq_jacobson : Ring.upperNilradical R = Ring.jacobson R :=
  le_antisymm (Ring.upperNilradical_le_jacobson R)
    ((levitzkiRadical_eq_jacobson R).symm.le.trans (Ring.levitzkiRadical_le_upperNilradical R))

end Artinian
end IsArtinianRing

/-! ### `[Nontrivial]` Witnesses on `ℤ` and `ZMod 4` -/

section Witnesses

/-- The Levitzki locally nilpotent radical of `ℤ` is `⊥`. -/
theorem Ring.levitzkiRadical_int : Ring.levitzkiRadical ℤ = ⊥ := by
  rw [Ring.levitzkiRadical_eq_nilradical, nilradical_eq_zero, Ideal.zero_eq_bot]

/-- Kőthe's upper nilradical of `ℤ` is `⊥`. -/
theorem Ring.upperNilradical_int : Ring.upperNilradical ℤ = ⊥ := by
  rw [Ring.upperNilradical_eq_nilradical, nilradical_eq_zero, Ideal.zero_eq_bot]

/-- The Levitzki locally nilpotent radical of `ZMod 4` is `Ideal.span {(2 : ZMod 4)}`. -/
theorem Ring.levitzkiRadical_zmod_four :
    Ring.levitzkiRadical (ZMod 4) = Ideal.span {(2 : ZMod 4)} := by
  rw [Ring.levitzkiRadical_eq_nilradical, ← Ring.primeRadical_eq_nilradical,
    Ring.primeRadical_zmod_four]

/-- Kőthe's upper nilradical of `ZMod 4` is `Ideal.span {(2 : ZMod 4)}`. -/
theorem Ring.upperNilradical_zmod_four :
    Ring.upperNilradical (ZMod 4) = Ideal.span {(2 : ZMod 4)} := by
  rw [Ring.upperNilradical_eq_nilradical, ← Ring.primeRadical_eq_nilradical,
    Ring.primeRadical_zmod_four]

/-- Kőthe's upper nilradical of `ZMod 4` is nonzero (`≠ ⊥`). -/
theorem Ring.upperNilradical_zmod_four_ne_bot : Ring.upperNilradical (ZMod 4) ≠ ⊥ := by
  rw [Ring.upperNilradical_eq_nilradical, ← Ring.primeRadical_eq_nilradical]
  exact Ring.primeRadical_zmod_four_ne_bot

/-- Positive and negative `[Nontrivial]` witnesses for `Ideal.IsLocallyNilpotent` on `ZMod 4`. -/
theorem Ideal.exists_isLocallyNilpotent_and_not_isLocallyNilpotent_zmod_four :
    (∃ I : Ideal (ZMod 4), I ≠ ⊥ ∧ I.IsLocallyNilpotent) ∧
      ∃ J : Ideal (ZMod 4), ¬ J.IsLocallyNilpotent := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⟨Ring.levitzkiRadical (ZMod 4), ?_, Ring.isLocallyNilpotent_levitzkiRadical (ZMod 4)⟩,
    ⟨⊤, fun htop ↦ not_isNilpotent_one (htop.isNilpotent_of_mem Submodule.mem_top)⟩⟩
  rw [Ring.levitzkiRadical_eq_nilradical, ← Ring.primeRadical_eq_nilradical]
  exact Ring.primeRadical_zmod_four_ne_bot

end Witnesses

end
