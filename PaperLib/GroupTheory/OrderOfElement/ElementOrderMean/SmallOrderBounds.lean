module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import Mathlib.GroupTheory.IndexNormal
import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Permutation, $\mathrm{PSL}_2(\mathbb{F}_q)$, and $A_5$ Automorphism Order Bounds

Landau element-order upper bounds on symmetric groups of degree at most $18$ ($g(6) = 6$,
$g(7) = 12$, $g(18) = 210$), the uniform element-order upper bound $q + 1$ in
$\mathrm{PSL}_2(\mathbb{F}_q)$, and the identification $|\mathrm{Aut}(A_5)| = 120$ and
$S_5 \simeq* \mathrm{Aut}(A_5)$ under standard Lean axioms in
`namespace PaperLib.GroupTheory.OrderOfElement`.

## Main definitions

* `PaperLib.GroupTheory.OrderOfElement.mulAutAlternatingGroupFinFiveMulEquiv`: the
  conjugation isomorphism $S_5 \simeq* \mathrm{Aut}(A_5)$ (with application identity
  `PaperLib.GroupTheory.OrderOfElement.mulAutAlternatingGroupFinFiveMulEquiv_apply`).

## Main results

* `PaperLib.GroupTheory.OrderOfElement.perm_orderOf_le_of_card_le_eighteen`,
  `PaperLib.GroupTheory.OrderOfElement.perm_orderOf_fin_six_le`,
  `PaperLib.GroupTheory.OrderOfElement.perm_orderOf_fin_seven_le`: Landau symmetric-group
  element-order upper bounds for $|X| \le 18$, $S_6$, and $S_7$.
* `PaperLib.GroupTheory.OrderOfElement.pslTwo_orderOf_le_card_add_one`: uniform bound
  $\mathrm{ord}(x) \le q + 1$ in $\mathrm{PSL}_2(\mathbb{F}_q)$.
* `PaperLib.GroupTheory.OrderOfElement.natCard_mulAut_alternatingGroup_fin_five`:
  $|\mathrm{Aut}(A_5)| = 120$.

## References

* J.-P. Massias, J.-L. Nicolas, and G. Robin, *Effective bounds for the maximal order of an
  element in the symmetric group*, Math. Comp. **53** (1989), no. 188, 665–678,
  doi:10.1090/s0025-5718-1989-0979940-4.
* D. Gorenstein, *Finite Groups*, AMS Chelsea Publishing (2007; orig. 1968),
  ISBN 978-0-8218-4342-0.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics **163**,
  Springer, New York (1996), doi:10.1007/978-1-4612-0731-3.
* J. J. Rotman, *An Introduction to the Theory of Groups*, 4th ed., Graduate Texts in
  Mathematics **148**, Springer, New York (1995), doi:10.1007/978-1-4612-4176-8.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society (2008), doi:10.1090/gsm/092.
* Valentina Grazian, Carmine Monetta, Marialaura Noce, *On the structure of finite groups
  determined by the arithmetic and geometric means of element orders*, arXiv:2212.13770 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.GroupTheory.OrderOfElement

/-! ### Symmetric-Group Landau Order Bounds -/

section LandauOrderBounds

private lemma multiset_lcm_ne_zero {s : Multiset ℕ} (hs : ∀ c ∈ s, c ≠ 0) : s.lcm ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.lcm_cons]
    exact Nat.lcm_ne_zero (hs a (Multiset.mem_cons_self a t))
      (ih fun c hc ↦ hs c (Multiset.mem_cons_of_mem hc))

private lemma exists_mem_dvd_of_prime_pow_dvd_lcm {s : Multiset ℕ} (hs : ∀ c ∈ s, c ≠ 0)
    {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hdvd : p ^ k ∣ s.lcm) :
    ∃ c ∈ s, p ^ k ∣ c := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.lcm_zero] at hdvd
    have h1 : p ^ k = 1 := Nat.dvd_one.mp hdvd
    have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  | @cons a t ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ c ∈ t, c ≠ 0 := fun c hc ↦ hs c (Multiset.mem_cons_of_mem hc)
    have htl : t.lcm ≠ 0 := multiset_lcm_ne_zero ht
    rw [Multiset.lcm_cons] at hdvd
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha htl)).mp hdvd
    rw [Nat.factorization_lcm ha htl, Finsupp.sup_apply] at hle
    rcases le_max_iff.mp hle with hka | hkt
    · exact ⟨a, Multiset.mem_cons_self a t, (hp.pow_dvd_iff_le_factorization ha).mpr hka⟩
    · obtain ⟨c, hc, hcd⟩ := ih ht ((hp.pow_dvd_iff_le_factorization htl).mpr hkt)
      exact ⟨c, Multiset.mem_cons_of_mem hc, hcd⟩

private lemma finset_sum_le_prod_of_two_le (S : Finset ℕ) (hS : ∀ x ∈ S, 2 ≤ x) :
    ∑ x ∈ S, x ≤ ∏ x ∈ S, x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : 2 ≤ a := hS a (Finset.mem_insert_self a s)
    have hs : ∀ x ∈ s, 2 ≤ x := fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have hih := ih hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · have hb2 : 2 ≤ b := hs b hb
      have hprod : 2 ≤ ∏ x ∈ s, x := by
        calc 2 ≤ b := hb2
          _ ≤ b * ∏ x ∈ s.erase b, x := Nat.le_mul_of_pos_right b
              (Finset.prod_pos fun x hx ↦ by have := hs x (Finset.mem_of_mem_erase hx); omega)
          _ = ∏ x ∈ s, x := Finset.mul_prod_erase s id hb
      nlinarith

private lemma prod_dvd_of_pairwise_coprime_prime_pow {P : Finset ℕ} {e : ℕ → ℕ} {a : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ^ e p ∣ a) :
    (∏ p ∈ P, p ^ e p) ∣ a := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    have hps_cop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hne : p ≠ q := fun heq ↦ hps (heq ▸ hq)
      exact ((Nat.coprime_primes hp (hs q hq)).mpr hne).pow (e p) (e q)
    rw [Finset.prod_insert hps]
    exact hps_cop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih hs fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq))

private lemma sum_prime_pow_le_multiset_sum (s : Multiset ℕ) (hs : ∀ c ∈ s, 0 < c) :
    ∀ (P : Finset ℕ) (e : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ 1 ≤ e p) →
      (∀ p ∈ P, ∃ c ∈ s, p ^ e p ∣ c) →
      ∑ p ∈ P, p ^ e p ≤ s.sum := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    intro P e _ hmem
    have hP : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      obtain ⟨c, hc, _⟩ := hmem p hp
      exact Multiset.notMem_zero c hc
    subst hP
    simp
  | @cons a t ih =>
    intro P e hP hmem
    have ha : 0 < a := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ c ∈ t, 0 < c := fun c hc ↦ hs c (Multiset.mem_cons_of_mem hc)
    let P₁ := P.filter (fun p ↦ p ^ e p ∣ a)
    let P₂ := P.filter (fun p ↦ ¬ p ^ e p ∣ a)
    have hsplit : ∑ p ∈ P, p ^ e p = ∑ p ∈ P₁, p ^ e p + ∑ p ∈ P₂, p ^ e p :=
      (Finset.sum_filter_add_sum_filter_not P (fun p ↦ p ^ e p ∣ a) (fun p ↦ p ^ e p)).symm
    have hsum1 : ∑ p ∈ P₁, p ^ e p ≤ a := by
      have hge2 : ∀ x ∈ P₁.image (fun p ↦ p ^ e p), 2 ≤ x := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hp_prime, he_pos⟩ := hP p (Finset.mem_filter.mp hp).1
        exact le_trans hp_prime.two_le (Nat.le_self_pow (by omega) p)
      have hsum_img : ∑ p ∈ P₁, p ^ e p ≤ ∏ p ∈ P₁, p ^ e p := by
        have hinj : Set.InjOn (fun p ↦ p ^ e p) (P₁ : Set ℕ) := fun p hp q hq heq ↦ by
          obtain ⟨hp_prime, hpe⟩ := hP p (Finset.mem_filter.mp hp).1
          obtain ⟨hq_prime, _⟩ := hP q (Finset.mem_filter.mp hq).1
          dsimp only at heq
          have hpdvd : p ∣ q ^ e q := by
            rw [← heq]
            exact dvd_pow_self p (by omega)
          exact (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpdvd)
        calc ∑ p ∈ P₁, p ^ e p
            = ∑ x ∈ P₁.image (fun p ↦ p ^ e p), x :=
              (Finset.sum_image (f := id) (g := fun p ↦ p ^ e p) hinj).symm
          _ ≤ ∏ x ∈ P₁.image (fun p ↦ p ^ e p), x := finset_sum_le_prod_of_two_le _ hge2
          _ = ∏ p ∈ P₁, p ^ e p := Finset.prod_image (f := id) (g := fun p ↦ p ^ e p) hinj
      have hdvd1 : (∏ p ∈ P₁, p ^ e p) ∣ a :=
        prod_dvd_of_pairwise_coprime_prime_pow
          (fun p hp ↦ (hP p (Finset.mem_filter.mp hp).1).1)
          (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      exact le_trans hsum_img (Nat.le_of_dvd ha hdvd1)
    have hsum2 : ∑ p ∈ P₂, p ^ e p ≤ t.sum := by
      refine ih ht P₂ e (fun p hp ↦ hP p (Finset.mem_filter.mp hp).1) fun p hp ↦ ?_
      have hfp := Finset.mem_filter.mp hp
      obtain ⟨c, hc, hcd⟩ := hmem p hfp.1
      rcases Multiset.mem_cons.mp hc with rfl | hct
      · exact (hfp.2 hcd).elim
      · exact ⟨c, hct, hcd⟩
    rw [hsplit, Multiset.sum_cons]
    exact Nat.add_le_add hsum1 hsum2

private def landauCost (v : ℕ) : ℕ := if v ≤ 1 then 0 else v

private def landauBound : List (List ℕ) → ℕ → ℕ
  | [], _ => 1
  | xs :: rest, cap =>
    xs.foldl (fun acc v ↦
      if landauCost v ≤ cap then max acc (v * landauBound rest (cap - landauCost v))
      else acc) 0

private lemma le_foldl_max {α : Type*} (f : α → ℕ) (xs : List α) :
    ∀ (init : ℕ) {x : α}, x ∈ xs → f x ≤ xs.foldl (fun acc v ↦ max acc (f v)) init := by
  induction xs with
  | nil => intro _ _ hx; simp at hx
  | cons a t ih =>
    intro init x hx
    simp only [List.foldl_cons]
    have hinit : ∀ (l : List α) (b : ℕ), b ≤ l.foldl (fun acc v ↦ max acc (f v)) b := by
      intro l
      induction l with
      | nil => intro b; exact le_rfl
      | cons y ys ihl =>
        intro b
        simp only [List.foldl_cons]
        exact le_trans (le_max_left b (f y)) (ihl (max b (f y)))
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_trans (le_max_right init (f x)) (hinit t (max init (f x)))
    · exact ih (max init (f a)) hxt

private lemma prod_le_landauBound (f : ℕ → ℕ) (pairs : List (ℕ × List ℕ)) :
    ∀ (cap : ℕ),
      (∀ q ∈ pairs, f q.1 ∈ q.2) →
      (pairs.map (fun q ↦ landauCost (f q.1))).sum ≤ cap →
      (pairs.map (fun q ↦ f q.1)).prod ≤ landauBound (pairs.map Prod.snd) cap := by
  induction pairs with
  | nil => intro cap _ _; simp [landauBound]
  | @cons hd tl ih =>
    intro cap hmem hsum
    rcases hd with ⟨p, xs⟩
    simp only [List.map_cons, List.sum_cons, List.prod_cons, landauBound] at hsum ⊢
    have hp : f p ∈ xs := hmem (p, xs) List.mem_cons_self
    have hcost : landauCost (f p) ≤ cap := by omega
    have hih := ih (cap - landauCost (f p))
      (fun q hq ↦ hmem q (List.mem_cons_of_mem (p, xs) hq)) (by omega)
    have hmul : f p * (tl.map (fun q ↦ f q.1)).prod ≤
        f p * landauBound (tl.map Prod.snd) (cap - landauCost (f p)) :=
      Nat.mul_le_mul_left (f p) hih
    let g : ℕ → ℕ := fun v ↦
      if landauCost v ≤ cap then v * landauBound (tl.map Prod.snd) (cap - landauCost v) else 0
    have hfold : xs.foldl (fun acc v ↦ max acc (g v)) 0 =
        xs.foldl (fun acc v ↦
          if landauCost v ≤ cap then
            max acc (v * landauBound (tl.map Prod.snd) (cap - landauCost v))
          else acc) 0 := by
      have hgen : ∀ (l : List ℕ) (init : ℕ),
          l.foldl (fun acc v ↦ max acc (g v)) init =
          l.foldl (fun acc v ↦
            if landauCost v ≤ cap then
              max acc (v * landauBound (tl.map Prod.snd) (cap - landauCost v))
            else acc) init := by
        intro l
        induction l with
        | nil => intro init; rfl
        | cons v vs ihl =>
          intro init
          simp only [List.foldl_cons, g]
          split_ifs with hv
          · exact ihl _
          · simp only [Nat.max_zero]; exact ihl _
      exact hgen xs 0
    have hle := le_foldl_max g xs 0 hp
    dsimp only [g] at hle
    rw [ite_eq_left hcost] at hle
    rw [← hfold]
    exact le_trans hmul hle

private def landauPairs : List (ℕ × List ℕ) :=
  [(2, [1, 2, 4, 8, 16]), (3, [1, 3, 9]), (5, [1, 5]), (7, [1, 7]),
    (11, [1, 11]), (13, [1, 13]), (17, [1, 17])]

private lemma orderOf_perm_le_landauBound {α : Type*} [Fintype α] {cap : ℕ} (hcap : cap ≤ 18)
    (hcard : Fintype.card α ≤ cap) (σ : Equiv.Perm α) :
    orderOf σ ≤ landauBound (landauPairs.map Prod.snd) cap := by
  classical
  let m := orderOf σ
  have hm_pos : 0 < m := orderOf_pos σ
  have hm_ne : m ≠ 0 := hm_pos.ne'
  let P := m.primeFactors
  let e := m.factorization
  have hP : ∀ p ∈ P, p.Prime ∧ 1 ≤ e p := fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.Prime.factorization_pos_of_dvd
      (Nat.prime_of_mem_primeFactors hp) hm_ne (Nat.dvd_of_mem_primeFactors hp)⟩
  have hmem_lcm : ∀ p ∈ P, ∃ c ∈ σ.cycleType, p ^ e p ∣ c := fun p hp ↦ by
    refine exists_mem_dvd_of_prime_pow_dvd_lcm
      (fun c hc ↦ by have := Equiv.Perm.two_le_of_mem_cycleType hc; omega)
      (hP p hp).1 (hP p hp).2 ?_
    rw [Equiv.Perm.lcm_cycleType]
    exact Nat.ordProj_dvd m p
  have hsum_P : ∑ p ∈ P, p ^ e p ≤ cap := by
    calc ∑ p ∈ P, p ^ e p
        ≤ σ.cycleType.sum := sum_prime_pow_le_multiset_sum σ.cycleType
            (fun c hc ↦ by have := Equiv.Perm.two_le_of_mem_cycleType hc; omega) P e hP hmem_lcm
      _ ≤ Fintype.card α := σ.sum_cycleType_le
      _ ≤ cap := hcard
  have hprod_P : ∏ p ∈ P, p ^ e p = m := by
    have hsup : m.factorization.support = P := Nat.support_factorization m
    rw [← hsup]
    exact Nat.prod_factorization_pow_eq_self hm_ne
  let f : ℕ → ℕ := fun p ↦ if p ∈ P then p ^ e p else 1
  have hf_ge : ∀ p ∈ P, 2 ≤ f p := fun p hp ↦ by
    have he := (hP p hp).2
    simp only [f, ite_eq_left hp]
    exact le_trans (hP p hp).1.two_le (Nat.le_self_pow (by omega) p)
  have hf_le : ∀ p ∈ P, f p ≤ 18 := fun p hp ↦ by
    have hle : p ^ e p ≤ ∑ q ∈ P, q ^ e q :=
      Finset.single_le_sum (f := fun q ↦ q ^ e q) (fun _ _ ↦ Nat.zero_le _) hp
    simpa only [f, ite_eq_left hp] using le_trans hle (le_trans hsum_P hcap)
  have hP_sub : ∀ p ∈ P, p ∈ ([2, 3, 5, 7, 11, 13, 17] : List ℕ) := by
    intro p hp
    have hp_pr : p.Prime := (hP p hp).1
    have he : 1 ≤ e p := (hP p hp).2
    have hle : p ^ e p ≤ 18 := by simpa only [f, ite_eq_left hp] using hf_le p hp
    have hp_le : p ≤ 18 := le_trans (Nat.le_self_pow (by omega) p) hle
    interval_cases p <;> first | decide | exact absurd hp_pr (by decide)
  have hpairs_mem : ∀ q ∈ landauPairs, f q.1 ∈ q.2 := by
    have hbig : ∀ p : ℕ, 5 ≤ p → f p ∈ ([1, p] : List ℕ) := fun p hp5 ↦ by
      by_cases hp : p ∈ P
      · have hle : p ^ e p ≤ 18 := by simpa only [f, ite_eq_left hp] using hf_le p hp
        have he_le : e p ≤ 1 := by
          by_contra hgt
          have hpow : p ^ 2 ≤ p ^ e p := Nat.pow_le_pow_right (by omega) (by omega)
          have hsq : 25 ≤ p ^ 2 := by nlinarith
          omega
        have he1 : e p = 1 := le_antisymm he_le (hP p hp).2
        simp [f, ite_eq_left hp, he1]
      · simp [f, hp]
    intro q hq
    simp only [landauPairs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases h2 : 2 ∈ P
      · have hle : 2 ^ e 2 ≤ 18 := by simpa only [f, ite_eq_left h2] using hf_le 2 h2
        have he_le : e 2 ≤ 4 := by
          by_contra hgt
          have : 2 ^ 5 ≤ 2 ^ e 2 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [f, ite_eq_left h2]
        interval_cases e 2 <;> decide
      · simp [f, h2]
    · by_cases h3 : 3 ∈ P
      · have hle : 3 ^ e 3 ≤ 18 := by simpa only [f, ite_eq_left h3] using hf_le 3 h3
        have he_le : e 3 ≤ 2 := by
          by_contra hgt
          have : 3 ^ 3 ≤ 3 ^ e 3 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp only [f, ite_eq_left h3]
        interval_cases e 3 <;> decide
      · simp [f, h3]
    · exact hbig 5 (by decide)
    · exact hbig 7 (by decide)
    · exact hbig 11 (by decide)
    · exact hbig 13 (by decide)
    · exact hbig 17 (by decide)
  have hps_nodup : ([2, 3, 5, 7, 11, 13, 17] : List ℕ).Nodup := by decide
  have hsum_eq : (landauPairs.map (fun q ↦ landauCost (f q.1))).sum = ∑ p ∈ P, p ^ e p := by
    have hmap : landauPairs.map (fun q ↦ landauCost (f q.1)) =
        ([2, 3, 5, 7, 11, 13, 17] : List ℕ).map (fun p ↦ landauCost (f p)) := rfl
    rw [hmap, ← List.sum_toFinset _ hps_nodup]
    rw [← Finset.sum_subset (fun p hp ↦ List.mem_toFinset.mpr (hP_sub p hp))]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have h2 : 2 ≤ p ^ e p := by simpa [f, hp] using hf_ge p hp
      simp [landauCost, f, hp, show ¬ p ^ e p ≤ 1 by omega]
    · intro p _ hp
      simp [landauCost, f, hp]
  have hprod_eq : (landauPairs.map (fun q ↦ f q.1)).prod = ∏ p ∈ P, p ^ e p := by
    have hmap : landauPairs.map (fun q ↦ f q.1) =
        ([2, 3, 5, 7, 11, 13, 17] : List ℕ).map f := rfl
    rw [hmap, ← List.prod_toFinset _ hps_nodup]
    rw [← Finset.prod_subset (fun p hp ↦ List.mem_toFinset.mpr (hP_sub p hp))]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp [hp]
    · intro p _ hp
      simp [hp]
  calc orderOf σ = ∏ p ∈ P, p ^ e p := hprod_P.symm
    _ = (landauPairs.map (fun q ↦ f q.1)).prod := hprod_eq.symm
    _ ≤ landauBound (landauPairs.map Prod.snd) cap :=
      prod_le_landauBound f landauPairs cap hpairs_mem (hsum_eq ▸ hsum_P)

/-- Landau's symmetric-group element-order bound at $n \le 18$: every permutation on a finite set
of cardinality at most $18$ has order at most $210$. -/
theorem perm_orderOf_le_of_card_le_eighteen {α : Type*} [Fintype α]
    (hcard : Fintype.card α ≤ 18) (σ : Equiv.Perm α) : orderOf σ ≤ 210 :=
  le_trans (orderOf_perm_le_landauBound le_rfl hcard σ) (by decide)

/-- Every permutation in $S_6$ has order at most $6$. -/
theorem perm_orderOf_fin_six_le (σ : Equiv.Perm (Fin 6)) : orderOf σ ≤ 6 :=
  le_trans (orderOf_perm_le_landauBound (cap := 6) (by decide) (by simp) σ) (by decide)

/-- Every permutation in $S_7$ has order at most $12$. -/
theorem perm_orderOf_fin_seven_le (σ : Equiv.Perm (Fin 7)) : orderOf σ ≤ 12 :=
  le_trans (orderOf_perm_le_landauBound (cap := 7) (by decide) (by simp) σ) (by decide)

end LandauOrderBounds

/-! ### Element-Order Upper Bound in $\mathrm{PSL}_2(\mathbb{F}_q)$ -/

section PSL2OrderBound

private lemma sl2_cayley_hamilton {F : Type*} [Field F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    (g.val : Matrix (Fin 2) (Fin 2) F) ^ 2 -
        (g.val 0 0 + g.val 1 1) • (g.val : Matrix (Fin 2) (Fin 2) F) + 1 = 0 := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 :=
    Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma psl2_orderOf_le_of_pow_eq_scalar {F : Type*} [Field F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) {n : ℕ} (hn : 0 < n) (c : F)
    (hc : (g.val : Matrix (Fin 2) (Fin 2) F) ^ n = c • (1 : Matrix (Fin 2) (Fin 2) F)) :
    orderOf (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ≤ n := by
  have hcent : g ^ n ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) := by
    rw [Subgroup.mem_center_iff]
    intro h
    apply Subtype.ext
    change h.val * (g.val : Matrix (Fin 2) (Fin 2) F) ^ n =
      (g.val : Matrix (Fin 2) (Fin 2) F) ^ n * h.val
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hpow : (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) ^ n = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hcent
  exact Nat.le_of_dvd hn (orderOf_dvd_of_pow_eq_one hpow)

private lemma aeval_quadratic_eq_zero {F : Type*} [Field F]
    (g : Matrix.SpecialLinearGroup (Fin 2) F) :
    Polynomial.aeval (g.val : Matrix (Fin 2) (Fin 2) F)
      (Polynomial.X ^ 2 - Polynomial.C (g.val 0 0 + g.val 1 1) * Polynomial.X + 1 :
        Polynomial F) = 0 := by
  rw [Polynomial.aeval_add, map_sub, Polynomial.aeval_X_pow, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, map_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  exact sl2_cayley_hamilton g

private lemma quadratic_natDegree_eq_two {F : Type*} [Field F] (t : F) :
    (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1 : Polynomial F).natDegree = 2 := by
  rw [sub_add, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · have hmul : (Polynomial.C t * Polynomial.X : Polynomial F).natDegree < 2 := by
      have h1 : (Polynomial.C t * Polynomial.X : Polynomial F).natDegree ≤
          (Polynomial.C t).natDegree + (Polynomial.X : Polynomial F).natDegree :=
        Polynomial.natDegree_mul_le
      simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add] at h1
      omega
    calc (Polynomial.C t * Polynomial.X - 1 : Polynomial F).natDegree
        ≤ max (Polynomial.C t * Polynomial.X).natDegree (1 : Polynomial F).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ < (Polynomial.X ^ 2 : Polynomial F).natDegree := by
          rw [Polynomial.natDegree_X_pow]
          exact max_lt hmul (by simp)

private lemma quadratic_monic {F : Type*} [Field F] (t : F) :
    (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1 : Polynomial F).Monic := by
  rw [sub_add]
  refine Polynomial.monic_X_pow_sub ?_
  calc (Polynomial.C t * Polynomial.X - 1 : Polynomial F).degree
      ≤ max (Polynomial.C t * Polynomial.X).degree (1 : Polynomial F).degree :=
        Polynomial.degree_sub_le _ _
    _ < 2 := max_lt
        (lt_of_le_of_lt (Polynomial.degree_C_mul_X_le t) (by decide))
        (by simp)

private lemma pow_matrix_of_sub_mul_sub_eq_zero {F : Type*} [Field F]
    (A : Matrix (Fin 2) (Fin 2) F) (a₁ a₂ : F) (hne : a₁ ≠ a₂)
    (hfac : (A - a₁ • 1) * (A - a₂ • 1) = 0) :
    ∀ n : ℕ, A ^ n = (a₁ ^ n) • ((a₁ - a₂)⁻¹ • (A - a₂ • 1)) +
        (a₂ ^ n) • ((a₂ - a₁)⁻¹ • (A - a₁ • 1)) := by
  let e₁ : Matrix (Fin 2) (Fin 2) F := (a₁ - a₂)⁻¹ • (A - a₂ • 1)
  let e₂ : Matrix (Fin 2) (Fin 2) F := (a₂ - a₁)⁻¹ • (A - a₁ • 1)
  have h12 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsum : e₁ + e₂ = 1 := by
    simp only [e₁, e₂, show (a₂ - a₁)⁻¹ = -(a₁ - a₂)⁻¹ by rw [← inv_neg]; congr 1; ring]
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, sub_sub_sub_cancel_left, ← sub_smul,
      smul_smul, inv_mul_cancel₀ h12, one_smul]
  have hfac' : (A - a₂ • 1) * (A - a₁ • 1) = 0 := by
    have hcomm : (A - a₁ • 1) * (A - a₂ • 1) = (A - a₂ • 1) * (A - a₁ • 1) := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      abel_nf
      simp [mul_comm a₁ a₂]
    rwa [← hcomm]
  have he12 : e₁ * e₂ = 0 := by
    simp only [e₁, e₂, Matrix.smul_mul, Matrix.mul_smul, hfac', smul_zero]
  have he21 : e₂ * e₁ = 0 := by
    simp only [e₁, e₂, Matrix.smul_mul, Matrix.mul_smul, hfac, smul_zero]
  have he11 : e₁ * e₁ = e₁ := by
    have h := congrArg (fun M ↦ e₁ * M) hsum
    rw [mul_add, mul_one, he12, add_zero] at h
    exact h
  have he22 : e₂ * e₂ = e₂ := by
    have h := congrArg (fun M ↦ e₂ * M) hsum
    rw [mul_add, mul_one, he21, zero_add] at h
    exact h
  have hA : A = a₁ • e₁ + a₂ • e₂ := by
    have hsub : A - a₂ • 1 = (a₁ - a₂) • e₁ := by
      simp only [e₁, smul_smul, mul_inv_cancel₀ h12, one_smul]
    calc A = (A - a₂ • 1) + a₂ • 1 := (sub_add_cancel _ _).symm
      _ = (a₁ - a₂) • e₁ + a₂ • (e₁ + e₂) := by rw [hsub, hsum]
      _ = a₁ • e₁ + a₂ • e₂ := by rw [sub_smul, smul_add]; abel
  intro n
  induction n with
  | zero => simpa using hsum.symm
  | succ k ih =>
    rw [pow_succ, ih]
    calc ((a₁ ^ k) • e₁ + (a₂ ^ k) • e₂) * A
        = ((a₁ ^ k) • e₁ + (a₂ ^ k) • e₂) * (a₁ • e₁ + a₂ • e₂) := by rw [← hA]
      _ = (a₁ ^ (k + 1)) • e₁ + (a₂ ^ (k + 1)) • e₂ := by
          simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, he11, he12, he21, he22,
            smul_zero, add_zero, zero_add, smul_smul]
          rw [← pow_succ', ← pow_succ']

private lemma pow_matrix_of_sub_sq_eq_zero {F : Type*} [Field F]
    (A : Matrix (Fin 2) (Fin 2) F) (a : F) (hsq : (A - a • 1) ^ 2 = 0) :
    ∀ n : ℕ, 1 ≤ n →
      A ^ n = (a ^ n) • 1 + (n : F) • (a ^ (n - 1)) • (A - a • 1) := by
  let N : Matrix (Fin 2) (Fin 2) F := A - a • 1
  have hA : A = a • 1 + N := (add_sub_cancel _ _).symm
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pow_one, pow_one, Nat.sub_self, pow_zero, Nat.cast_one, one_smul, one_smul]
    exact hA
  | succ k hk ih =>
    have hN : A - a • 1 = N := rfl
    rw [pow_succ, ih, hN]
    change (a ^ k • 1 + (k : F) • a ^ (k - 1) • N) * A = _
    rw [hA]
    have hN2 : N * N = 0 := by simpa [pow_two] using hsq
    calc (a ^ k • 1 + (k : F) • a ^ (k - 1) • N) * (a • 1 + N)
        = (a ^ (k + 1)) • 1 + (a ^ k) • N + (k : F) • (a * a ^ (k - 1)) • N +
            (k : F) • a ^ (k - 1) • (N * N) := by
          simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, smul_smul]
          rw [pow_succ' a k, mul_left_comm a (k : F) (a ^ (k - 1)), mul_comm a (a ^ (k - 1))]
          abel
      _ = (a ^ (k + 1)) • 1 + ((k + 1 : ℕ) : F) • a ^ k • N := by
          rw [hN2, smul_zero, smul_zero, add_zero]
          have hak : a * a ^ (k - 1) = a ^ k := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
          rw [hak, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          abel

/-- Every element of $\mathrm{PSL}_2(\mathbb{F}_q)$ has order at most $q + 1$. -/
theorem pslTwo_orderOf_le_card_add_one
    {F : Type*} [Field F] [Fintype F]
    (x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) F) :
    orderOf x ≤ Fintype.card F + 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  let A : Matrix (Fin 2) (Fin 2) F := g.val
  let t : F := A 0 0 + A 1 1
  let P : Polynomial F := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1
  have hAe : Polynomial.aeval A P = 0 := aeval_quadratic_eq_zero g
  by_cases hIrr : Irreducible P
  · have : Fact (Irreducible P) := ⟨hIrr⟩
    let α : AdjoinRoot P := AdjoinRoot.root P
    have hno : ¬ ∃ r : F, r ^ 2 + (-t) * r + 1 = 0 := by
      rintro ⟨r, hr⟩
      have hroot : P.IsRoot r := by
        simp only [P, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_one]
        linear_combination hr
      have hdvd : Polynomial.X - Polynomial.C r ∣ P := Polynomial.dvd_iff_isRoot.mpr hroot
      obtain ⟨Q, hQ⟩ := hdvd
      rcases hIrr.isUnit_or_isUnit hQ with hU | hU
      · exact (Polynomial.not_isUnit_X_sub_C r) hU
      · have hdeg : P.natDegree = (Polynomial.X - Polynomial.C r).natDegree + Q.natDegree := by
          rw [hQ]
          exact Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r)
            (fun hQ0 ↦ hIrr.ne_zero (by rw [hQ, hQ0, mul_zero]))
        rw [quadratic_natDegree_eq_two, Polynomial.natDegree_X_sub_C] at hdeg
        have hQdeg : Q.natDegree = 1 := by omega
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree
          (fun hQ0 ↦ hIrr.ne_zero (by rw [hQ, hQ0, mul_zero])), hQdeg] at hU
        simp at hU
    have hα : α ^ 2 + algebraMap F (AdjoinRoot P) (-t) * α +
        algebraMap F (AdjoinRoot P) 1 = 0 := by
      have hev := AdjoinRoot.eval₂_root P
      simp only [P, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_one,
        ← AdjoinRoot.algebraMap_eq] at hev
      simpa only [map_neg, map_one, neg_mul, ← sub_eq_add_neg] using hev
    have hq := TauCeti.FiniteField.pow_card_eq_neg_sub_of_not_exists_root hno hα
    have hpow_one : α ^ (Fintype.card F + 1) = 1 := by
      rw [pow_succ, hq]
      simp only [map_neg, map_one] at hα ⊢
      linear_combination -hα
    have hmk : AdjoinRoot.mk P (Polynomial.X ^ (Fintype.card F + 1) - 1 : Polynomial F) = 0 := by
      simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_one, α, hpow_one, sub_self]
    obtain ⟨Q, hQ⟩ := AdjoinRoot.mk_eq_zero.mp hmk
    have hA_pow : A ^ (Fintype.card F + 1) = (1 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      have h0 :
          Polynomial.aeval A (Polynomial.X ^ (Fintype.card F + 1) - 1 : Polynomial F) = 0 := by
        rw [hQ, map_mul, hAe, zero_mul]
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] at h0
      simpa only [one_smul] using h0
    exact psl2_orderOf_le_of_pow_eq_scalar g (Nat.succ_pos _) 1 hA_pow
  · obtain ⟨r₁, r₂, hc0, hc1⟩ :=
      (quadratic_monic t).not_irreducible_iff_exists_add_mul_eq_coeff (quadratic_natDegree_eq_two t)
        |>.mp hIrr
    have hP0 : P.coeff 0 = 1 := by simp [P, Polynomial.coeff_X_pow]
    have hP1 : P.coeff 1 = -t := by simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    let a₁ : F := -r₁
    let a₂ : F := -r₂
    have ha_mul : a₁ * a₂ = 1 := by
      calc a₁ * a₂ = r₁ * r₂ := by ring
        _ = P.coeff 0 := hc0.symm
        _ = 1 := hP0
    have ha_add : a₁ + a₂ = t := by
      calc a₁ + a₂ = -(r₁ + r₂) := by ring
        _ = -(P.coeff 1) := by rw [hc1]
        _ = t := by rw [hP1, neg_neg]
    have ha₁_ne : a₁ ≠ 0 := left_ne_zero_of_mul_eq_one ha_mul
    have ha₂_ne : a₂ ≠ 0 := right_ne_zero_of_mul_eq_one ha_mul
    have hfac : (A - a₁ • 1) * (A - a₂ • 1) = 0 := by
      calc (A - a₁ • 1) * (A - a₂ • 1)
          = A ^ 2 - (a₁ + a₂) • A + (a₁ * a₂) • 1 := by
            simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
              Matrix.mul_one, smul_smul, pow_two, add_smul]
            rw [mul_comm a₂ a₁]
            abel
        _ = A ^ 2 - t • A + 1 := by rw [ha_add, ha_mul, one_smul]
        _ = 0 := sl2_cayley_hamilton g
    by_cases hne : a₁ = a₂
    · have hsq : (A - a₁ • 1) ^ 2 = 0 := by simpa [pow_two, hne] using hfac
      obtain ⟨p, hcp, ⟨k, hp, hcard⟩⟩ := FiniteField.card' (K := F)
      have hp_pos : 1 ≤ p := hp.one_le
      have hp_le : p ≤ Fintype.card F := by
        rw [hcard]
        exact Nat.le_self_pow k.pos.ne' p
      have hp_cast : (p : F) = 0 := CharP.cast_eq_zero F p
      have hAp : A ^ p = (a₁ ^ p) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        rw [pow_matrix_of_sub_sq_eq_zero A a₁ hsq p hp_pos, hp_cast, zero_smul, add_zero]
      exact le_trans (psl2_orderOf_le_of_pow_eq_scalar g hp.pos (a₁ ^ p) hAp)
        (le_trans hp_le (Nat.le_succ _))
    · have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
      have hqm1_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt hq_gt
      have hpow1 : a₁ ^ (Fintype.card F - 1) = 1 :=
        FiniteField.pow_card_sub_one_eq_one a₁ ha₁_ne
      have hpow2 : a₂ ^ (Fintype.card F - 1) = 1 :=
        FiniteField.pow_card_sub_one_eq_one a₂ ha₂_ne
      have hsum : (a₁ - a₂)⁻¹ • (A - a₂ • 1) + (a₂ - a₁)⁻¹ • (A - a₁ • 1) = 1 := by
        have h12 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
        have hinv : (a₂ - a₁)⁻¹ = -(a₁ - a₂)⁻¹ := by rw [← inv_neg]; congr 1; ring
        rw [hinv, neg_smul (a₁ - a₂)⁻¹, ← sub_eq_add_neg, ← smul_sub, sub_sub_sub_cancel_left,
          ← sub_smul, smul_smul, inv_mul_cancel₀ h12, one_smul]
      have hAq : A ^ (Fintype.card F - 1) = (1 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
        rw [pow_matrix_of_sub_mul_sub_eq_zero A a₁ a₂ hne hfac (Fintype.card F - 1), hpow1, hpow2,
          one_smul, one_smul, hsum, one_smul]
      exact le_trans (psl2_orderOf_le_of_pow_eq_scalar g hqm1_pos 1 hAq) (by omega)

end PSL2OrderBound

/-! ### Automorphism Group of $A_5$ -/

section AutomorphismA5

private def alt5GenA : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by simp)⟩

private def alt5GenB : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4,
    Equiv.Perm.mem_alternatingGroup.mpr (by simp)⟩

private def alt5GenC : alternatingGroup (Fin 5) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by simp)⟩

private lemma alt5GenA_sq : alt5GenA ^ 2 = 1 := by
  apply Subtype.ext; ext i; fin_cases i <;> decide

private lemma alt5GenA_ne_one : alt5GenA ≠ 1 := fun h ↦
  absurd (congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) h)
    (by decide)

private lemma alt5GenB_pow_five : alt5GenB ^ 5 = 1 := by
  apply Subtype.ext; ext i; fin_cases i <;> decide

private lemma alt5GenB_ne_one : alt5GenB ≠ 1 := fun h ↦
  absurd (congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) h)
    (by decide)

private lemma alt5GenAB_pow_three : (alt5GenA * alt5GenB) ^ 3 = 1 := by
  apply Subtype.ext; ext i; fin_cases i <;> decide

private lemma alt5GenAB_ne_one : alt5GenA * alt5GenB ≠ 1 := fun h ↦
  absurd (congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 1) h)
    (by decide)

private lemma closure_alt5GenA_alt5GenB_eq_top :
    Subgroup.closure ({alt5GenA, alt5GenB} : Set (alternatingGroup (Fin 5))) = ⊤ := by
  let H := Subgroup.closure ({alt5GenA, alt5GenB} : Set (alternatingGroup (Fin 5)))
  have haH : alt5GenA ∈ H := Subgroup.subset_closure (by simp)
  have hbH : alt5GenB ∈ H := Subgroup.subset_closure (by simp)
  have habH : alt5GenA * alt5GenB ∈ H := H.mul_mem haH hbH
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hoA : orderOf (⟨alt5GenA, haH⟩ : H) = 2 := by
    rw [Subgroup.orderOf_mk]
    exact orderOf_eq_prime alt5GenA_sq alt5GenA_ne_one
  have hoB : orderOf (⟨alt5GenB, hbH⟩ : H) = 5 := by
    rw [Subgroup.orderOf_mk]
    exact orderOf_eq_prime alt5GenB_pow_five alt5GenB_ne_one
  have hoAB : orderOf (⟨alt5GenA * alt5GenB, habH⟩ : H) = 3 := by
    rw [Subgroup.orderOf_mk]
    exact orderOf_eq_prime alt5GenAB_pow_three alt5GenAB_ne_one
  have hdvd2 : 2 ∣ Nat.card H := by simpa only [hoA] using orderOf_dvd_natCard (⟨alt5GenA, haH⟩ : H)
  have hdvd5 : 5 ∣ Nat.card H := by simpa only [hoB] using orderOf_dvd_natCard (⟨alt5GenB, hbH⟩ : H)
  have hdvd3 : 3 ∣ Nat.card H := by
    simpa only [hoAB] using orderOf_dvd_natCard (⟨alt5GenA * alt5GenB, habH⟩ : H)
  have hdvd6 : 6 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hdvd2 hdvd3
  have hdvd30 : 30 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hdvd6 hdvd5
  have hlag : Nat.card H * H.index = 60 := by
    rw [H.card_mul_index]
    have : Nontrivial (Fin 5) := Fin.nontrivial_iff_two_le.mpr (by decide)
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hidx : H.index = 1 ∨ H.index = 2 := by
    obtain ⟨k, hk⟩ := hdvd30
    rw [hk] at hlag
    have hki : k * H.index = 2 := by linarith
    have hidx_pos : 0 < H.index := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hki
    rcases (by omega : H.index = 1 ∨ H.index = 2 ∨ 3 ≤ H.index) with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · have hk0 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hki
      nlinarith
  rcases hidx with h1 | h2
  · exact Subgroup.index_eq_one.mp h1
  · have hnorm : H.Normal := Subgroup.normal_of_index_eq_two h2
    have hsimp : IsSimpleGroup (alternatingGroup (Fin 5)) := inferInstance
    refine (hnorm.eq_bot_or_eq_top).resolve_left fun hbot ↦ alt5GenA_ne_one ?_
    exact Subgroup.mem_bot.mp (hbot ▸ haH)

private def funA (i : Fin 5) : Fin 5 :=
  match i with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 4

private def funB (i : Fin 5) : Fin 5 :=
  match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0

private def funBInv (i : Fin 5) : Fin 5 :=
  match i with | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3

private def funC (i : Fin 5) : Fin 5 :=
  match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4

private def funCInv (i : Fin 5) : Fin 5 :=
  match i with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4

private def iter5 (f : Fin 5 → Fin 5) : ℕ → Fin 5 → Fin 5
  | 0, x => x
  | n + 1, x => f (iter5 f n x)

private lemma iter5_pow (σ : Equiv.Perm (Fin 5)) (f : Fin 5 → Fin 5)
    (hf : ∀ i, σ i = f i) (n : ℕ) (i : Fin 5) : (σ ^ n) i = iter5 f n i := by
  induction n with
  | zero => simp [iter5]
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih, iter5]

private lemma alt5GenA_apply (i : Fin 5) :
    (alt5GenA : Equiv.Perm (Fin 5)) i = funA i := by fin_cases i <;> rfl

private lemma alt5GenB_apply (i : Fin 5) :
    (alt5GenB : Equiv.Perm (Fin 5)) i = funB i := by fin_cases i <;> rfl

private lemma alt5GenC_apply (i : Fin 5) :
    (alt5GenC : Equiv.Perm (Fin 5)) i = funC i := by fin_cases i <;> rfl

private lemma alt5GenB_inv_apply (i : Fin 5) :
    ((alt5GenB⁻¹ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) i = funBInv i := by
  have h1 : (alt5GenB : Equiv.Perm (Fin 5)) (funBInv i) = i := by fin_cases i <;> rfl
  change ((alt5GenB : Equiv.Perm (Fin 5))⁻¹) i = funBInv i
  rw [Equiv.Perm.inv_eq_iff_eq, h1]

private lemma alt5GenC_inv_apply (i : Fin 5) :
    ((alt5GenC⁻¹ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) i = funCInv i := by
  have h1 : (alt5GenC : Equiv.Perm (Fin 5)) (funCInv i) = i := by fin_cases i <;> rfl
  change ((alt5GenC : Equiv.Perm (Fin 5))⁻¹) i = funCInv i
  rw [Equiv.Perm.inv_eq_iff_eq, h1]

private def funTuple5 (f : Fin 5 → Fin 5) :
    Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  (f 0, f 1, f 2, f 3, f 4)

private def permTuple5 (σ : Equiv.Perm (Fin 5)) :
    Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  funTuple5 σ

private lemma permTuple5_injective : Function.Injective permTuple5 := by
  intro σ τ h
  refine Equiv.ext fun i ↦ ?_
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun p ↦ p.2.1) h
  · exact congrArg (fun p ↦ p.2.2.1) h
  · exact congrArg (fun p ↦ p.2.2.2.1) h
  · exact congrArg (fun p ↦ p.2.2.2.2) h

private def alt5Conj15 (p : Fin 5 × Fin 3) : alternatingGroup (Fin 5) :=
  alt5GenB ^ p.1.val * alt5GenC ^ p.2.val

private def funConj15 (p : Fin 5 × Fin 3) (i : Fin 5) : Fin 5 :=
  iter5 funB p.1.val (iter5 funC p.2.val (funA (iter5 funCInv p.2.val (iter5 funBInv p.1.val i))))

private lemma alt5Conj15_conj_apply (p : Fin 5 × Fin 3) (i : Fin 5) :
    ((alt5Conj15 p * alt5GenA * (alt5Conj15 p)⁻¹ : alternatingGroup (Fin 5)) :
      Equiv.Perm (Fin 5)) i = funConj15 p i := by
  have h1 : (alt5Conj15 p : Equiv.Perm (Fin 5)) =
      (alt5GenB : Equiv.Perm (Fin 5)) ^ p.1.val * (alt5GenC : Equiv.Perm (Fin 5)) ^ p.2.val := by
    simp [alt5Conj15]
  have h2 : (((alt5Conj15 p)⁻¹ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) =
      ((alt5GenC⁻¹ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) ^ p.2.val *
        ((alt5GenB⁻¹ : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) ^ p.1.val := by
    simp [alt5Conj15, mul_inv_rev, inv_pow]
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, h1, h2, alt5GenA_apply,
    iter5_pow _ funB alt5GenB_apply, iter5_pow _ funC alt5GenC_apply,
    iter5_pow _ funCInv alt5GenC_inv_apply, iter5_pow _ funBInv alt5GenB_inv_apply, funConj15]

private def alt5Conj15List : List (Fin 5 × Fin 3) :=
  (List.finRange 5).flatMap fun i ↦ (List.finRange 3).map fun j ↦ (i, j)

private lemma alt5Conj15List_length : alt5Conj15List.length = 15 := by decide

private lemma alt5Conj15_tuple_nodup :
    (alt5Conj15List.map (fun p ↦ funTuple5 (funConj15 p))).Nodup := by
  decide

private lemma cycleType_eq_two_two_of_sq_eq_one (x : alternatingGroup (Fin 5))
    (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) : (x : Equiv.Perm (Fin 5)).cycleType = {2, 2} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hx_ord : orderOf (x : Equiv.Perm (Fin 5)) = 2 := by
    rw [Subgroup.orderOf_coe]
    exact orderOf_eq_prime hx2 hx1
  have hlcm : (x : Equiv.Perm (Fin 5)).cycleType.lcm = 2 := by
    rw [Equiv.Perm.lcm_cycleType, hx_ord]
  have hmem2 : ∀ c ∈ (x : Equiv.Perm (Fin 5)).cycleType, c = 2 := fun c hc ↦ by
    have hc2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have hcdvd : c ∣ 2 := hlcm ▸ Multiset.dvd_lcm hc
    exact ((Nat.prime_two).eq_one_or_self_of_dvd c hcdvd).resolve_left (by omega)
  have hcard : (x : Equiv.Perm (Fin 5)).cycleType.card = 2 := by
    have hne0 : (x : Equiv.Perm (Fin 5)).cycleType ≠ 0 := fun h0 ↦ by
      rw [h0, Multiset.lcm_zero] at hlcm
      omega
    have hpos : 0 < (x : Equiv.Perm (Fin 5)).cycleType.card :=
      Multiset.card_pos.mpr hne0
    have hsum : (x : Equiv.Perm (Fin 5)).cycleType.sum ≤ 5 := by
      simpa using (x : Equiv.Perm (Fin 5)).sum_cycleType_le
    have hsum_eq : (x : Equiv.Perm (Fin 5)).cycleType.sum =
        (x : Equiv.Perm (Fin 5)).cycleType.card * 2 := by
      have hrep : (x : Equiv.Perm (Fin 5)).cycleType =
          Multiset.replicate (x : Equiv.Perm (Fin 5)).cycleType.card 2 :=
        Multiset.eq_replicate.mpr ⟨rfl, hmem2⟩
      conv_lhs => rw [hrep]
      simp [Multiset.sum_replicate]
    have hle2 : (x : Equiv.Perm (Fin 5)).cycleType.card ≤ 2 := by omega
    have hsign : (-1 : ℤˣ) ^ ((x : Equiv.Perm (Fin 5)).cycleType.sum +
        (x : Equiv.Perm (Fin 5)).cycleType.card) = 1 := by
      rw [← Equiv.Perm.sign_of_cycleType, Equiv.Perm.mem_alternatingGroup.mp x.property]
    rcases (by omega : (x : Equiv.Perm (Fin 5)).cycleType.card = 1 ∨
        (x : Equiv.Perm (Fin 5)).cycleType.card = 2) with h1 | h2
    · rw [hsum_eq, h1] at hsign
      exact absurd hsign (by decide)
    · exact h2
  have hrep : (x : Equiv.Perm (Fin 5)).cycleType =
      Multiset.replicate (x : Equiv.Perm (Fin 5)).cycleType.card 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, hmem2⟩
  rw [hrep, hcard]
  decide

private lemma funConj15_tuple_injOn :
    ∀ p ∈ alt5Conj15List, ∀ q ∈ alt5Conj15List,
      funTuple5 (funConj15 p) = funTuple5 (funConj15 q) → p = q := by
  have hnd_all : alt5Conj15List.Nodup := by decide
  exact (List.nodup_map_iff_inj_on hnd_all).mp alt5Conj15_tuple_nodup

private lemma exists_alt5Conj15_of_sq_eq_one (x : alternatingGroup (Fin 5))
    (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) :
    ∃ p : Fin 5 × Fin 3, alt5Conj15 p * alt5GenA * (alt5Conj15 p)⁻¹ = x := by
  classical
  let g : (Fin 5 × Fin 3) → Equiv.Perm (Fin 5) := fun p ↦
    (alt5Conj15 p * alt5GenA * (alt5Conj15 p)⁻¹ : alternatingGroup (Fin 5))
  have hg_inj : Function.Injective g := by
    intro p q hpq
    have hmem_p : p ∈ alt5Conj15List := by
      simp [alt5Conj15List, List.mem_flatMap, List.mem_map, List.mem_finRange]
    have hmem_q : q ∈ alt5Conj15List := by
      simp [alt5Conj15List, List.mem_flatMap, List.mem_map, List.mem_finRange]
    have hfp : funTuple5 (funConj15 p) = funTuple5 (funConj15 q) := by
      have h1 : funTuple5 (funConj15 p) = permTuple5 (g p) := by
        simp only [permTuple5, funTuple5, g, alt5Conj15_conj_apply]
      have h2 : funTuple5 (funConj15 q) = permTuple5 (g q) := by
        simp only [permTuple5, funTuple5, g, alt5Conj15_conj_apply]
      rw [h1, h2, hpq]
    exact funConj15_tuple_injOn p hmem_p q hmem_q hfp
  let S_inv : Finset (Equiv.Perm (Fin 5)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) ↦ σ.cycleType = {2, 2})
  have hS_card : S_inv.card = 15 := by
    rw [show S_inv = {σ : Equiv.Perm (Fin 5) | σ.cycleType = {2, 2}}.toFinset by
      ext σ; simp [S_inv]]
    have hc := Equiv.Perm.card_of_cycleType (Fin 5) ({2, 2} : Multiset ℕ)
    simpa using hc.trans (by decide)
  let I15 : Finset (Equiv.Perm (Fin 5)) := Finset.univ.image g
  have hI_card : I15.card = 15 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hI_sub : I15 ⊆ S_inv := by
    intro σ hσ
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hσ
    simp only [S_inv, Finset.mem_filter, Finset.mem_univ, true_and, g,
      Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.cycleType_conj]
    exact cycleType_eq_two_two_of_sq_eq_one alt5GenA alt5GenA_sq alt5GenA_ne_one
  have hI_eq : I15 = S_inv := Finset.eq_of_subset_of_card_le hI_sub (by omega)
  have hx_mem : (x : Equiv.Perm (Fin 5)) ∈ I15 := by
    rw [hI_eq]
    simp only [S_inv, Finset.mem_filter, Finset.mem_univ, true_and]
    exact cycleType_eq_two_two_of_sq_eq_one x hx2 hx1
  obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hx_mem
  exact ⟨p, Subtype.ext hp⟩

private def alt5Perms1234 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [ (1, 2, 3, 4), (1, 2, 4, 3), (1, 3, 2, 4), (1, 3, 4, 2), (1, 4, 2, 3), (1, 4, 3, 2),
    (2, 1, 3, 4), (2, 1, 4, 3), (2, 3, 1, 4), (2, 3, 4, 1), (2, 4, 1, 3), (2, 4, 3, 1),
    (3, 1, 2, 4), (3, 1, 4, 2), (3, 2, 1, 4), (3, 2, 4, 1), (3, 4, 1, 2), (3, 4, 2, 1),
    (4, 1, 2, 3), (4, 1, 3, 2), (4, 2, 1, 3), (4, 2, 3, 1), (4, 3, 1, 2), (4, 3, 2, 1) ]

private def cyc5 (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 t.1 * Equiv.swap t.1 t.2.1 * Equiv.swap t.2.1 t.2.2.1 * Equiv.swap t.2.2.1 t.2.2.2

private def funCyc5 (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) (i : Fin 5) : Fin 5 :=
  if i = 0 then t.1
  else if i = t.1 then t.2.1
  else if i = t.2.1 then t.2.2.1
  else if i = t.2.2.1 then t.2.2.2
  else 0

private lemma alt5Perms1234_distinct_bool :
    alt5Perms1234.all (fun t ↦
      (0 != t.1) && (0 != t.2.1) && (0 != t.2.2.1) && (0 != t.2.2.2) &&
      (t.1 != t.2.1) && (t.1 != t.2.2.1) && (t.1 != t.2.2.2) &&
      (t.2.1 != t.2.2.1) && (t.2.1 != t.2.2.2) && (t.2.2.1 != t.2.2.2)) = true := by
  decide

private lemma alt5Perms1234_distinct :
    ∀ t ∈ alt5Perms1234,
      0 ≠ t.1 ∧ 0 ≠ t.2.1 ∧ 0 ≠ t.2.2.1 ∧ 0 ≠ t.2.2.2 ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 := by
  intro t ht
  have h := List.all_eq_true.mp alt5Perms1234_distinct_bool t ht
  simpa only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] using h

private lemma alt5Perms1234_cover_bool :
    alt5Perms1234.all (fun t ↦
      (List.finRange 5).all (fun i ↦
        (i == 0) || (i == t.1) || (i == t.2.1) || (i == t.2.2.1) || (i == t.2.2.2))) = true := by
  decide

private lemma alt5Perms1234_cover :
    ∀ t ∈ alt5Perms1234, ∀ i : Fin 5,
      i = 0 ∨ i = t.1 ∨ i = t.2.1 ∨ i = t.2.2.1 ∨ i = t.2.2.2 := by
  intro t ht i
  have h := List.all_eq_true.mp (List.all_eq_true.mp alt5Perms1234_cover_bool t ht) i
    (List.mem_finRange i)
  simpa only [Bool.or_eq_true, beq_iff_eq, or_assoc] using h

private lemma cyc5_apply {t : Fin 5 × Fin 5 × Fin 5 × Fin 5} (ht : t ∈ alt5Perms1234)
    (i : Fin 5) : cyc5 t i = funCyc5 t i := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := alt5Perms1234_distinct t ht
  rcases alt5Perms1234_cover t ht i with rfl | rfl | rfl | rfl | rfl <;>
    simp [cyc5, funCyc5, Equiv.swap_apply_def,
      h01, h01.symm, h02, h02.symm, h03, h03.symm, h04, h04.symm,
      h12, h12.symm, h13, h13.symm, h14, h14.symm,
      h23, h23.symm, h24, h24.symm, h34.symm]

private lemma alt5Perms1234_nodup :
    (alt5Perms1234.map (fun t ↦ funTuple5 (funCyc5 t))).Nodup := by
  decide

private lemma alt5Perms1234_raw_nodup : alt5Perms1234.Nodup := by decide

private lemma alt5Perms1234_length : alt5Perms1234.length = 24 := by decide

private lemma alt5Perms1234_pow_five_bool :
    alt5Perms1234.all (fun t ↦
      (List.finRange 5).all (fun i ↦ iter5 (funCyc5 t) 5 i == i)) = true := by
  decide

private lemma alt5Perms1234_pow_five :
    ∀ t ∈ alt5Perms1234, ∀ i : Fin 5, iter5 (funCyc5 t) 5 i = i := by
  intro t ht i
  have h := List.all_eq_true.mp (List.all_eq_true.mp alt5Perms1234_pow_five_bool t ht) i
    (List.mem_finRange i)
  simpa only [beq_iff_eq] using h

private lemma alt5Perms1234_zero_ne_bool :
    alt5Perms1234.all (fun t ↦ funCyc5 t 0 != 0) = true := by
  decide

private lemma alt5Perms1234_zero_ne :
    ∀ t ∈ alt5Perms1234, funCyc5 t 0 ≠ 0 := by
  intro t ht
  have h := List.all_eq_true.mp alt5Perms1234_zero_ne_bool t ht
  simpa only [bne_iff_ne, ne_eq] using h

private def alt5PartnerTuples : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  alt5Perms1234.filter (fun t ↦
    (List.finRange 5).all (fun i ↦ iter5 (fun x ↦ funA (funCyc5 t x)) 3 i == i))

private lemma alt5PartnerTuples_length : alt5PartnerTuples.length = 8 := by decide

private lemma cycleType_eq_five_of_pow_five {σ : Equiv.Perm (Fin 5)}
    (h5 : σ ^ 5 = 1) (h1 : σ ≠ 1) : σ.cycleType = {5} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hord : orderOf σ = 5 := orderOf_eq_prime h5 h1
  have hlcm : σ.cycleType.lcm = 5 := by rw [Equiv.Perm.lcm_cycleType, hord]
  have hmem5 : ∀ c ∈ σ.cycleType, c = 5 := fun c hc ↦ by
    have hc2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc
    have hcdvd : c ∣ 5 := hlcm ▸ Multiset.dvd_lcm hc
    exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd c hcdvd).resolve_left (by omega)
  have hne0 : σ.cycleType ≠ 0 := fun h0 ↦ by
    rw [h0, Multiset.lcm_zero] at hlcm
    omega
  have hpos : 0 < σ.cycleType.card := Multiset.card_pos.mpr hne0
  have hsum : σ.cycleType.sum ≤ 5 := by simpa using σ.sum_cycleType_le
  have hrep : σ.cycleType = Multiset.replicate σ.cycleType.card 5 :=
    Multiset.eq_replicate.mpr ⟨rfl, hmem5⟩
  have hsum_eq : σ.cycleType.sum = σ.cycleType.card * 5 := by
    conv_lhs => rw [hrep]
    simp [Multiset.sum_replicate]
  have hcard : σ.cycleType.card = 1 := by omega
  rw [hrep, hcard]
  decide

private lemma funCyc5_tuple_injOn :
    ∀ t₁ ∈ alt5Perms1234, ∀ t₂ ∈ alt5Perms1234,
      funTuple5 (funCyc5 t₁) = funTuple5 (funCyc5 t₂) → t₁ = t₂ :=
  (List.nodup_map_iff_inj_on alt5Perms1234_raw_nodup).mp alt5Perms1234_nodup

private lemma mem_alt5PartnerTuples_of_partner (y : alternatingGroup (Fin 5))
    (hy5 : y ^ 5 = 1) (hy1 : y ≠ 1) (hAy3 : (alt5GenA * y) ^ 3 = 1) :
    ∃ t ∈ alt5PartnerTuples, cyc5 t = (y : Equiv.Perm (Fin 5)) := by
  classical
  have hy5' : (y : Equiv.Perm (Fin 5)) ^ 5 = 1 := by
    rw [← Subgroup.coe_pow, hy5, Subgroup.coe_one]
  have hy1' : (y : Equiv.Perm (Fin 5)) ≠ 1 := fun h ↦ hy1 (Subtype.ext h)
  have hL_nodup : (alt5Perms1234.map cyc5).Nodup := by
    refine alt5Perms1234_raw_nodup.map_on fun t₁ ht₁ t₂ ht₂ hcyc ↦ ?_
    have hfp : funTuple5 (funCyc5 t₁) = funTuple5 (funCyc5 t₂) := by
      have h1 : funTuple5 (funCyc5 t₁) = permTuple5 (cyc5 t₁) := by
        simp only [permTuple5, funTuple5, cyc5_apply ht₁]
      have h2 : funTuple5 (funCyc5 t₂) = permTuple5 (cyc5 t₂) := by
        simp only [permTuple5, funTuple5, cyc5_apply ht₂]
      rw [h1, h2, hcyc]
    exact funCyc5_tuple_injOn t₁ ht₁ t₂ ht₂ hfp
  let L24 : Finset (Equiv.Perm (Fin 5)) := (alt5Perms1234.map cyc5).toFinset
  have hL_card : L24.card = 24 := by
    rw [List.toFinset_card_of_nodup hL_nodup, List.length_map, alt5Perms1234_length]
  let S5 : Finset (Equiv.Perm (Fin 5)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin 5) ↦ σ.cycleType = {5})
  have hS5_card : S5.card = 24 := by
    rw [show S5 = {σ : Equiv.Perm (Fin 5) | σ.cycleType = {5}}.toFinset by
      ext σ; simp [S5]]
    have hc := Equiv.Perm.card_of_cycleType (Fin 5) ({5} : Multiset ℕ)
    simpa using hc.trans (by decide)
  have hL_sub : L24 ⊆ S5 := by
    intro σ hσ
    rw [List.mem_toFinset, List.mem_map] at hσ
    obtain ⟨t, ht, rfl⟩ := hσ
    have hpow : cyc5 t ^ 5 = 1 := by
      refine Equiv.ext fun i ↦ ?_
      rw [iter5_pow (cyc5 t) (funCyc5 t) (cyc5_apply ht) 5 i]
      exact (alt5Perms1234_pow_five t ht i).trans (Equiv.Perm.one_apply i).symm
    have hne1 : cyc5 t ≠ 1 := fun h ↦
      alt5Perms1234_zero_ne t ht (by rw [← cyc5_apply ht 0, h]; rfl)
    simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and]
    exact cycleType_eq_five_of_pow_five hpow hne1
  have hL_eq : L24 = S5 := Finset.eq_of_subset_of_card_le hL_sub (by omega)
  have hy_mem : (y : Equiv.Perm (Fin 5)) ∈ L24 := by
    rw [hL_eq]
    simp only [S5, Finset.mem_filter, Finset.mem_univ, true_and]
    exact cycleType_eq_five_of_pow_five hy5' hy1'
  rw [List.mem_toFinset, List.mem_map] at hy_mem
  obtain ⟨t, ht, hty⟩ := hy_mem
  refine ⟨t, ?_, hty⟩
  simp only [alt5PartnerTuples, List.mem_filter, List.all_eq_true, List.mem_finRange,
    beq_iff_eq, true_implies]
  refine ⟨ht, fun i ↦ ?_⟩
  have hAy3' : ((alt5GenA : Equiv.Perm (Fin 5)) * (y : Equiv.Perm (Fin 5))) ^ 3 = 1 := by
    rw [← Subgroup.coe_mul, ← Subgroup.coe_pow, hAy3, Subgroup.coe_one]
  have hmul : ∀ j, ((alt5GenA : Equiv.Perm (Fin 5)) * cyc5 t) j = funA (funCyc5 t j) :=
    fun j ↦ by rw [Equiv.Perm.mul_apply, alt5GenA_apply, cyc5_apply ht]
  rw [← iter5_pow ((alt5GenA : Equiv.Perm (Fin 5)) * cyc5 t) (fun x ↦ funA (funCyc5 t x)) hmul 3 i,
    hty]
  exact (congrFun (congrArg DFunLike.coe hAy3') i).trans (Equiv.Perm.one_apply i)

private lemma mulAut_alternatingGroup_fin_five_injective_to_prod :
    ∃ f : MulAut (alternatingGroup (Fin 5)) →
      (Fin 5 × Fin 3) × {t : Fin 5 × Fin 5 × Fin 5 × Fin 5 // t ∈ alt5PartnerTuples},
      Function.Injective f := by
  let pOf : MulAut (alternatingGroup (Fin 5)) → Fin 5 × Fin 3 := fun φ ↦
    Classical.choose (exists_alt5Conj15_of_sq_eq_one (φ alt5GenA)
      (by rw [← map_pow, alt5GenA_sq, map_one])
      (fun h ↦ alt5GenA_ne_one (φ.injective (h.trans (map_one φ).symm))))
  have hpOf : ∀ φ : MulAut (alternatingGroup (Fin 5)),
      alt5Conj15 (pOf φ) * alt5GenA * (alt5Conj15 (pOf φ))⁻¹ = φ alt5GenA := fun φ ↦
    Classical.choose_spec (exists_alt5Conj15_of_sq_eq_one (φ alt5GenA)
      (by rw [← map_pow, alt5GenA_sq, map_one])
      (fun h ↦ alt5GenA_ne_one (φ.injective (h.trans (map_one φ).symm))))
  have htSpec : ∀ φ : MulAut (alternatingGroup (Fin 5)),
      ∃ t ∈ alt5PartnerTuples,
        cyc5 t = (((alt5Conj15 (pOf φ))⁻¹ * φ alt5GenB * alt5Conj15 (pOf φ) :
          alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) := fun φ ↦ by
    let c := alt5Conj15 (pOf φ)
    let y := c⁻¹ * φ alt5GenB * c
    have hconj : ∀ (g x : alternatingGroup (Fin 5)) (n : ℕ),
        (g⁻¹ * x * g) ^ n = g⁻¹ * x ^ n * g := fun g x n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        calc (g⁻¹ * x * g) ^ (k + 1) = (g⁻¹ * x * g) ^ k * (g⁻¹ * x * g) := pow_succ _ k
          _ = g⁻¹ * x ^ k * g * (g⁻¹ * x * g) := by rw [ih]
          _ = g⁻¹ * (x ^ k * x) * g := by group
          _ = g⁻¹ * x ^ (k + 1) * g := by rw [← pow_succ]
    have hy5 : y ^ 5 = 1 := by
      change (c⁻¹ * φ alt5GenB * c) ^ 5 = 1
      rw [hconj c (φ alt5GenB) 5, ← map_pow, alt5GenB_pow_five, map_one]
      group
    have hy1 : y ≠ 1 := fun h ↦ by
      have hB1 : φ alt5GenB = 1 := by
        calc φ alt5GenB = c * y * c⁻¹ := by simp only [y]; group
          _ = c * 1 * c⁻¹ := by rw [h]
          _ = 1 := by group
      exact alt5GenB_ne_one (φ.injective (hB1.trans (map_one φ).symm))
    have hAy_eq : alt5GenA * y = c⁻¹ * φ (alt5GenA * alt5GenB) * c := by
      calc alt5GenA * y = c⁻¹ * (c * alt5GenA * c⁻¹) * (φ alt5GenB) * c := by
            simp only [y]; group
        _ = c⁻¹ * (φ alt5GenA * φ alt5GenB) * c := by rw [hpOf φ]; group
        _ = c⁻¹ * φ (alt5GenA * alt5GenB) * c := by rw [map_mul]
    have hAy3 : (alt5GenA * y) ^ 3 = 1 := by
      rw [hAy_eq, hconj c _ 3, ← map_pow, alt5GenAB_pow_three, map_one]
      group
    exact mem_alt5PartnerTuples_of_partner y hy5 hy1 hAy3
  let tOf : MulAut (alternatingGroup (Fin 5)) →
      {t : Fin 5 × Fin 5 × Fin 5 × Fin 5 // t ∈ alt5PartnerTuples} := fun φ ↦
    ⟨Classical.choose (htSpec φ), (Classical.choose_spec (htSpec φ)).1⟩
  have htOf : ∀ φ : MulAut (alternatingGroup (Fin 5)),
      cyc5 (tOf φ).val =
        ((alt5Conj15 (pOf φ))⁻¹ * φ alt5GenB * alt5Conj15 (pOf φ) : alternatingGroup (Fin 5)) :=
    fun φ ↦ (Classical.choose_spec (htSpec φ)).2
  let f : MulAut (alternatingGroup (Fin 5)) →
      (Fin 5 × Fin 3) × {t : Fin 5 × Fin 5 × Fin 5 × Fin 5 // t ∈ alt5PartnerTuples} :=
    fun φ ↦ (pOf φ, tOf φ)
  refine ⟨f, fun φ₁ φ₂ h ↦ ?_⟩
  have hp : pOf φ₁ = pOf φ₂ := congrArg Prod.fst h
  have ht : tOf φ₁ = tOf φ₂ := congrArg Prod.snd h
  have hc : alt5Conj15 (pOf φ₁) = alt5Conj15 (pOf φ₂) := congrArg alt5Conj15 hp
  have hA : φ₁ alt5GenA = φ₂ alt5GenA := by
    rw [← hpOf φ₁, ← hpOf φ₂, hc]
  have hy_eq : (alt5Conj15 (pOf φ₁))⁻¹ * φ₁ alt5GenB * alt5Conj15 (pOf φ₁) =
      (alt5Conj15 (pOf φ₂))⁻¹ * φ₂ alt5GenB * alt5Conj15 (pOf φ₂) := by
    apply Subtype.ext
    rw [← htOf φ₁, ← htOf φ₂, ht]
  have hB : φ₁ alt5GenB = φ₂ alt5GenB := by
    rw [hc] at hy_eq
    calc φ₁ alt5GenB
        = alt5Conj15 (pOf φ₂) * ((alt5Conj15 (pOf φ₂))⁻¹ * φ₁ alt5GenB * alt5Conj15 (pOf φ₂)) *
            (alt5Conj15 (pOf φ₂))⁻¹ := by group
      _ = alt5Conj15 (pOf φ₂) * ((alt5Conj15 (pOf φ₂))⁻¹ * φ₂ alt5GenB * alt5Conj15 (pOf φ₂)) *
            (alt5Conj15 (pOf φ₂))⁻¹ := by rw [hy_eq]
      _ = φ₂ alt5GenB := by group
  refine DFunLike.ext φ₁ φ₂ fun x ↦ ?_
  have hx : x ∈ Subgroup.closure ({alt5GenA, alt5GenB} : Set (alternatingGroup (Fin 5))) := by
    rw [closure_alt5GenA_alt5GenB_eq_top]
    exact Subgroup.mem_top x
  exact Subgroup.closure_induction
    (fun z hz ↦ by
      rcases hz with rfl | rfl
      · exact hA
      · exact hB)
    (by simp)
    (fun z w _ _ hz hw ↦ by simp [map_mul, hz, hw])
    (fun z _ hz ↦ by simp [map_inv, hz]) hx

/-- The automorphism group of $A_5$ has order $120$. -/
theorem natCard_mulAut_alternatingGroup_fin_five :
    Nat.card (MulAut (alternatingGroup (Fin 5))) = 120 := by
  classical
  obtain ⟨f, hf⟩ := mulAut_alternatingGroup_fin_five_injective_to_prod
  have : Finite (MulAut (alternatingGroup (Fin 5))) := Finite.of_injective f hf
  have hnd : alt5PartnerTuples.Nodup := alt5Perms1234_raw_nodup.filter _
  have hle : Nat.card (MulAut (alternatingGroup (Fin 5))) ≤ 120 := by
    calc Nat.card (MulAut (alternatingGroup (Fin 5)))
        ≤ Nat.card ((Fin 5 × Fin 3) ×
            {t : Fin 5 × Fin 5 × Fin 5 × Fin 5 // t ∈ alt5PartnerTuples}) :=
          Nat.card_le_card_of_injective f hf
      _ = Nat.card (Fin 5 × Fin 3) *
            Nat.card {t : Fin 5 × Fin 5 × Fin 5 × Fin 5 // t ∈ alt5PartnerTuples} :=
          Nat.card_prod _ _
      _ = 15 * alt5PartnerTuples.toFinset.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          congr 1
          rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm),
            Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = 15 * alt5PartnerTuples.length := by
          rw [List.toFinset_card_of_nodup hnd]
      _ = 120 := by rw [alt5PartnerTuples_length]
  have hge : 120 ≤ Nat.card (MulAut (alternatingGroup (Fin 5))) := by
    have hinj := Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five.conjHom_injective
    calc 120 = Nat.card (Equiv.Perm (Fin 5)) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
            decide
      _ ≤ Nat.card (MulAut (alternatingGroup (Fin 5))) :=
            Nat.card_le_card_of_injective _ hinj
  exact le_antisymm hle hge

private lemma mulAut_conjHom_alternatingGroup_fin_five_bijective :
    Function.Bijective Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five.conjHom := by
  have : Finite (MulAut (alternatingGroup (Fin 5))) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_mulAut_alternatingGroup_fin_five]; decide)
  have hcard : Nat.card (Equiv.Perm (Fin 5)) =
      Nat.card (MulAut (alternatingGroup (Fin 5))) := by
    rw [natCard_mulAut_alternatingGroup_fin_five, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
    decide
  let _ := Fintype.ofFinite (MulAut (alternatingGroup (Fin 5)))
  refine (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five.conjHom_injective, ?_⟩
  simpa only [Nat.card_eq_fintype_card] using hcard

/-- Conjugation by $S_5$ on its normal subgroup $A_5$ yields an isomorphism
$S_5 \simeq* \mathrm{Aut}(A_5)$. -/
noncomputable def mulAutAlternatingGroupFinFiveMulEquiv :
    Equiv.Perm (Fin 5) ≃* MulAut (alternatingGroup (Fin 5)) :=
  MulEquiv.ofBijective
    (MulAut.conjNormal : Equiv.Perm (Fin 5) →* MulAut (alternatingGroup (Fin 5)))
    mulAut_conjHom_alternatingGroup_fin_five_bijective

/-- Application formula for `mulAutAlternatingGroupFinFiveMulEquiv`: it acts by conjugation on
`alternatingGroup (Fin 5)`. -/
theorem mulAutAlternatingGroupFinFiveMulEquiv_apply (σ : Equiv.Perm (Fin 5)) :
    mulAutAlternatingGroupFinFiveMulEquiv σ =
      (MulAut.conjNormal σ : MulAut (alternatingGroup (Fin 5))) :=
  MulEquiv.ofBijective_apply _ _ σ

end AutomorphismA5

end PaperLib.GroupTheory.OrderOfElement
