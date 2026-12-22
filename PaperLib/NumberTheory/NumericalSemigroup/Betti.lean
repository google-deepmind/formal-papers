module

public import PaperLib.NumberTheory.NumericalSemigroup.ExtremalFactorization
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Betti Elements in Embedding Dimension Three

This module develops the structural theory of Betti elements and minimal relation matrices for
numerical semigroups of embedding dimension three, following García-Sánchez–Llena–Moscariello
(2018).

## Main declarations

- `AddSubmonoid.minRelMult`, `AddSubmonoid.minRelFactorization`, `AddSubmonoid.minRelCoeff`,
  `AddSubmonoid.bettiRelMatrix`: minimal relation multiplicities `c_i`, chosen minimal relation
  factorizations `a^(i)`, coefficients `r_{ij}`, and the `e(S) × e(S)` relation matrix.
- `AddSubmonoid.minRelMult_mul_orderedMinGen_mem_factBettiElements`,
  `AddSubmonoid.factBettiElements_eq_of_embeddingDimension_eq_three`:
  `Betti(S) = {c_0 n_0, c_1 n_1, c_2 n_2}` in embedding dimension three.
- `AddSubmonoid.card_factBettiElements_le_two_iff`,
  `AddSubmonoid.card_factBettiElements_eq_three_of_pairwise_coprime`:
  classification of `|Betti(S)| ≤ 2` by `{a m_1, a m_2, b m_1 + c m_2}` and pairwise coprimality
  implies `|Betti(S)| = 3`.

## References

* P. A. García-Sánchez, D. Llena, and A. Moscariello, *Delta sets for nonsymmetric numerical
  semigroups with embedding dimension three*, Forum Math. 30 (2018), 15–30.
* Baian Liu, JiaYan Yap, *Longest and Shortest Factorizations in Embedding Dimension Three*,
  arXiv:2209.12113 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function

namespace AddSubmonoid

/-! ### Minimal relation multiplicities and relation coefficients -/

section MinRelMult

variable (S : AddSubmonoid ℕ)

/-- The minimal nontrivial relation multiplicity `c_i` of the `i`-th minimal generator
`S.orderedMinGen i`,
defined as the least `k > 0` admitting a factorization `a ∈ S.orderedFactorizations (k *
S.orderedMinGen i)`
with `a i = 0` (totalized to `0` if no such `k` exists). -/
noncomputable def minRelMult (i : Fin S.embeddingDimension) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ a ∈ S.orderedFactorizations (k * S.orderedMinGen i), a i = 0}

/-- Definitional unfolding of `AddSubmonoid.minRelMult`. -/
theorem minRelMult_def (i : Fin S.embeddingDimension) :
    S.minRelMult i =
      sInf {k : ℕ | 0 < k ∧ ∃ a ∈ S.orderedFactorizations (k * S.orderedMinGen i), a i = 0} := rfl

/-- Whenever `2 ≤ S.embeddingDimension`, the defining set of `S.minRelMult i` is nonempty. -/
theorem nonempty_minRelMult_set (h2 : 2 ≤ S.embeddingDimension) (i : Fin S.embeddingDimension) :
    {k : ℕ | 0 < k ∧ ∃ a ∈ S.orderedFactorizations (k * S.orderedMinGen i), a i = 0}.Nonempty := by
  have hex : ∃ j : Fin S.embeddingDimension, j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
  obtain ⟨j, hji⟩ := hex
  refine ⟨S.orderedMinGen j, orderedMinGen_pos S j, Pi.single j (S.orderedMinGen i), ?_,
    Pi.single_eq_of_ne (M := fun _ : Fin S.embeddingDimension ↦ ℕ) hji.symm _⟩
  rw [mem_orderedFactorizations_iff, Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- For `2 ≤ S.embeddingDimension`, `S.minRelMult i` attains the defining property. -/
theorem minRelMult_spec (h2 : 2 ≤ S.embeddingDimension) (i : Fin S.embeddingDimension) :
    0 < S.minRelMult i ∧
      ∃ a ∈ S.orderedFactorizations (S.minRelMult i * S.orderedMinGen i), a i = 0 :=
  Nat.sInf_mem (nonempty_minRelMult_set S h2 i)

/-- For `2 ≤ S.embeddingDimension`, `2 ≤ S.minRelMult i` (because minimal generators are not sums
of other generators). -/
theorem two_le_minRelMult (h2 : 2 ≤ S.embeddingDimension) (i : Fin S.embeddingDimension) :
    2 ≤ S.minRelMult i := by
  obtain ⟨hpos, a, ha, hai⟩ := minRelMult_spec S h2 i
  by_contra hlt
  have h1 : S.minRelMult i = 1 := by omega
  rw [h1, one_mul, mem_orderedFactorizations_iff] at ha
  have hmem : S.orderedMinGen i ∈ closure (Set.range S.orderedMinGen \ {S.orderedMinGen i}) := by
    have hsum_mem : (∑ j : Fin S.embeddingDimension, a j * S.orderedMinGen j) ∈
        closure (Set.range S.orderedMinGen \ {S.orderedMinGen i}) := by
      refine AddSubmonoid.sum_mem _ fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [hai]
      · rw [← smul_eq_mul]
        have hsub_mem : S.orderedMinGen j ∈ Set.range S.orderedMinGen \ {S.orderedMinGen i} :=
          ⟨⟨j, rfl⟩, fun heq ↦ hji (orderedMinGen_injective S heq)⟩
        exact nsmul_mem (subset_closure hsub_mem) (a j)
    rwa [ha] at hsum_mem
  have hgen : closure (Set.range S.orderedMinGen \ {S.orderedMinGen i}) = S := by
    apply le_antisymm
    · exact closure_le.mpr fun y hy ↦ by
        obtain ⟨j, rfl⟩ := hy.1
        exact orderedMinGen_mem S j
    · refine (closure_range_orderedMinGen S).symm.trans_le ?_
      refine closure_le.mpr ?_
      rintro y ⟨j, rfl⟩
      by_cases hji : j = i
      · subst hji; exact hmem
      · exact subset_closure ⟨⟨j, rfl⟩, fun h ↦ hji (orderedMinGen_injective S h)⟩
  have hsub := minimalGenerators_subset_of_closure_eq hgen
  exact (hsub (orderedMinGen_mem_minimalGenerators S i)).2 rfl

/-- Minimality of `S.minRelMult i`: any `k > 0` admitting a factorization of `k * S.orderedMinGen i`
with `i`-th coordinate `0` satisfies `S.minRelMult i ≤ k`. -/
theorem minRelMult_le {i : Fin S.embeddingDimension} {k : ℕ} (hk : 0 < k)
    {a : Fin S.embeddingDimension → ℕ} (ha : a ∈ S.orderedFactorizations (k * S.orderedMinGen i))
    (hai : a i = 0) :
    S.minRelMult i ≤ k :=
  Nat.sInf_le ⟨hk, a, ha, hai⟩

/-- A chosen factorization `a^(i) ∈ S.orderedFactorizations (S.minRelMult i * S.orderedMinGen i)`
with
`a^(i) i = 0` (totalized to `0` when `S.embeddingDimension < 2`). -/
noncomputable def minRelFactorization (i : Fin S.embeddingDimension) :
    Fin S.embeddingDimension → ℕ :=
  if h : 2 ≤ S.embeddingDimension then (minRelMult_spec S h i).2.choose else 0

/-- `S.minRelFactorization i` is a factorization of `S.minRelMult i * S.orderedMinGen i`. -/
theorem minRelFactorization_mem (h2 : 2 ≤ S.embeddingDimension) (i : Fin S.embeddingDimension) :
    S.minRelFactorization i ∈ S.orderedFactorizations (S.minRelMult i * S.orderedMinGen i) := by
  simp only [minRelFactorization, h2, ↓reduceDIte]
  exact (minRelMult_spec S h2 i).2.choose_spec.1

/-- The `i`-th coordinate of `S.minRelFactorization i` is `0`. -/
@[simp]
theorem minRelFactorization_self (i : Fin S.embeddingDimension) :
    S.minRelFactorization i i = 0 := by
  by_cases h2 : 2 ≤ S.embeddingDimension
  · simp only [minRelFactorization, h2, ↓reduceDIte]
    exact (minRelMult_spec S h2 i).2.choose_spec.2
  · simp [minRelFactorization, h2]

/-- The minimal relation coefficient `r_{ij} = (S.minRelFactorization i) j`. -/
noncomputable def minRelCoeff (i j : Fin S.embeddingDimension) : ℕ :=
  S.minRelFactorization i j

/-- Definitional formula for `S.minRelCoeff i j`. -/
theorem minRelCoeff_def (i j : Fin S.embeddingDimension) :
    S.minRelCoeff i j = S.minRelFactorization i j := rfl

/-- Diagonal minimal relation coefficients vanish: `r_{ii} = 0`. -/
@[simp]
theorem minRelCoeff_self (i : Fin S.embeddingDimension) : S.minRelCoeff i i = 0 :=
  minRelFactorization_self S i

/-- The minimal relation matrix `R(S) = (r_{ij})`. -/
noncomputable def bettiRelMatrix :
    Matrix (Fin S.embeddingDimension) (Fin S.embeddingDimension) ℕ :=
  Matrix.of fun i j ↦ S.minRelCoeff i j

/-- Entry formula for `S.bettiRelMatrix`. -/
@[simp]
theorem bettiRelMatrix_apply (i j : Fin S.embeddingDimension) :
    S.bettiRelMatrix i j = S.minRelCoeff i j := rfl

/-- Fundamental relation `c_i n_i = ∑ j, r_{ij} n_j`. -/
theorem minRelMult_mul_orderedMinGen_eq_sum (h2 : 2 ≤ S.embeddingDimension)
    (i : Fin S.embeddingDimension) :
    S.minRelMult i * S.orderedMinGen i =
      ∑ j : Fin S.embeddingDimension, S.minRelCoeff i j * S.orderedMinGen j :=
  ((mem_orderedFactorizations_iff S).mp (minRelFactorization_mem S h2 i)).symm

/-- For every `i`, `c_i * n_i` is a Betti element of `S` (its pure factorization `c_i e_i` is an
isolated vertex of `∇_{c_i n_i}`). -/
theorem minRelMult_mul_orderedMinGen_mem_factBettiElements (h2 : 2 ≤ S.embeddingDimension)
    (i : Fin S.embeddingDimension) :
    S.minRelMult i * S.orderedMinGen i ∈ S.factBettiElements := by
  have hmem : S.minRelMult i * S.orderedMinGen i ∈ S := by
    rw [← smul_eq_mul]; exact nsmul_mem (orderedMinGen_mem S i) _
  refine ⟨hmem, fun hconn ↦ ?_⟩
  let u : S.orderedFactorizations (S.minRelMult i * S.orderedMinGen i) :=
    ⟨Pi.single i (S.minRelMult i), by
      rw [mem_orderedFactorizations_iff, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi⟩
  let v : S.orderedFactorizations (S.minRelMult i * S.orderedMinGen i) :=
    ⟨S.minRelFactorization i, minRelFactorization_mem S h2 i⟩
  have hci_pos : 0 < S.minRelMult i := (minRelMult_spec S h2 i).1
  have huv : u ≠ v := fun h ↦ by
    have h0 := congrArg (fun z : S.orderedFactorizations _ ↦ z.val i) h
    simp [u, v] at h0
    omega
  have hno_adj : ∀ w : S.orderedFactorizations (S.minRelMult i * S.orderedMinGen i),
      ¬ (S.orderedFactGraph _).Adj u w := by
    rintro ⟨w, hw⟩ ⟨hne, j, hju, hjw⟩
    have hji : j = i := by
      by_contra h
      simp [u, Pi.single_eq_of_ne h] at hju
    rw [hji] at hjw
    dsimp only at hjw
    have hw_sum := (mem_orderedFactorizations_iff S).mp hw
    have hwi_le : w i ≤ S.minRelMult i := by
      have h1 : w i * S.orderedMinGen i ≤ ∑ l : Fin S.embeddingDimension, w l * S.orderedMinGen l :=
        Finset.single_le_sum (f := fun l ↦ w l * S.orderedMinGen l) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
      rw [hw_sum] at h1
      exact le_of_mul_le_mul_right h1 (orderedMinGen_pos S i)
    by_cases hwi_eq : w i = S.minRelMult i
    · apply hne
      ext l
      by_cases hli : l = i
      · subst hli; simp [u, hwi_eq]
      · simp only [u, Pi.single_eq_of_ne hli]
        have hsum_zero : ∑ m ∈ Finset.univ.erase i, w m * S.orderedMinGen m = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hwi_eq] at hw_sum
          omega
        have hl0 : w l * S.orderedMinGen l = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum_zero) l (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩)
        exact ((mul_eq_zero.mp hl0).resolve_right (orderedMinGen_pos S l).ne').symm
    · let w' : Fin S.embeddingDimension → ℕ := Function.update w i 0
      have hw'_mem : w' ∈ S.orderedFactorizations ((S.minRelMult i - w i) * S.orderedMinGen i) := by
        rw [mem_orderedFactorizations_iff, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [w', Function.update_self, zero_mul, zero_add]
        have hrest : ∑ l ∈ Finset.univ.erase i, Function.update w i 0 l * S.orderedMinGen l =
            ∑ l ∈ Finset.univ.erase i, w l * S.orderedMinGen l :=
          Finset.sum_congr rfl fun l hl ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        rw [hrest, Nat.sub_mul]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hw_sum
        omega
      have hle := minRelMult_le S (k := S.minRelMult i - w i) (by omega) hw'_mem
        (by simp [w'])
      omega
  have hwalk : ∀ {u' v' : S.orderedFactorizations (S.minRelMult i * S.orderedMinGen i)},
      (S.orderedFactGraph _).Walk u' v' → u' = u → v' = v → False := by
    intro u' v' p
    cases p with
    | nil => intro hu hv; exact huv (hu.symm.trans hv)
    | cons hadj _ => intro hu _; subst hu; exact hno_adj _ hadj
  exact hwalk (hconn.preconnected u v).some rfl rfl

end MinRelMult

/-! ### Embedding-dimension-three utilities and Betti element form -/

section EdimThreeBetti

private lemma fin3_sum_eq {S : AddSubmonoid ℕ} (h3 : S.embeddingDimension = 3)
    (f : Fin S.embeddingDimension → ℕ) :
    (∑ i : Fin S.embeddingDimension, f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr h3.symm), Fin.sum_univ_three]
  rfl

private lemma fin3_cases {n : ℕ} (h3 : n = 3) (i : Fin n) :
    i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
  have hi : i.val < 3 := h3 ▸ i.isLt
  by_cases h0 : i.val = 0
  · exact Or.inl (Fin.ext h0)
  · by_cases h1 : i.val = 1
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Fin.ext (show i.val = 2 by omega)))

private lemma fin3_other_two {n : ℕ} (h3 : n = 3) (i : Fin n) :
    ∃ j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ l : Fin n, l = i ∨ l = j ∨ l = k := by
  let e0 : Fin n := ⟨0, by omega⟩
  let e1 : Fin n := ⟨1, by omega⟩
  let e2 : Fin n := ⟨2, by omega⟩
  have h01 : e0 ≠ e1 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
  have h02 : e0 ≠ e2 := fun h ↦ by have := congrArg Fin.val h; dsimp [e0, e2] at this; omega
  have h12 : e1 ≠ e2 := fun h ↦ by have := congrArg Fin.val h; dsimp [e1, e2] at this; omega
  rcases fin3_cases h3 i with rfl | rfl | rfl
  · exact ⟨e1, e2, h01, h02, h12, fun l ↦ fin3_cases h3 l⟩
  · exact ⟨e0, e2, h01.symm, h12, h02, fun l ↦ by
      rcases fin3_cases h3 l with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)⟩
  · exact ⟨e0, e1, h02.symm, h12.symm, h01, fun l ↦ by
      rcases fin3_cases h3 l with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h⟩

private lemma fin3_sum_perm {n : ℕ} (h3 : n = 3) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (f : Fin n → ℕ) :
    (∑ l : Fin n, f l) = f i + f j + f k := by
  have huniv : (Finset.univ : Finset (Fin n)) = {i, j, k} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hlt : ∀ x : Fin n, x.val < 3 := fun x ↦ h3 ▸ x.isLt
    have hli := hlt l; have hii := hlt i; have hji := hlt j; have hki := hlt k
    have hij' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have hik' : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
    have hjk' : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
    by_cases h1 : l.val = i.val
    · exact Or.inl (Fin.ext h1)
    · by_cases h2 : l.val = j.val
      · exact Or.inr (Or.inl (Fin.ext h2))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  rw [huniv, Finset.sum_insert (by simp [hij, hik]), Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton]
  omega

private lemma reachable_of_share_coord {S : AddSubmonoid ℕ} {x : ℕ}
    {u v : S.orderedFactorizations x} (i : Fin S.embeddingDimension)
    (hu : u.val i ≠ 0) (hv : v.val i ≠ 0) :
    (S.orderedFactGraph x).Reachable u v := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ⟨huv, i, hu, hv⟩

/-- **García-Sánchez–Llena–Moscariello Proposition (Form of Betti elements, `e(S) = 3`)**:
For any additive submonoid `S ≤ ℕ` with `S.embeddingDimension = 3`,
`S.factBettiElements = Set.range (fun i ↦ S.minRelMult i * S.orderedMinGen i)`. -/
theorem factBettiElements_eq_of_embeddingDimension_eq_three {S : AddSubmonoid ℕ}
    (h3 : S.embeddingDimension = 3) :
    S.factBettiElements =
      {S.minRelMult ⟨0, by omega⟩ * S.orderedMinGen ⟨0, by omega⟩,
       S.minRelMult ⟨1, by omega⟩ * S.orderedMinGen ⟨1, by omega⟩,
       S.minRelMult ⟨2, by omega⟩ * S.orderedMinGen ⟨2, by omega⟩} := by
  have h2 : 2 ≤ S.embeddingDimension := by omega
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxS, hnotconn⟩
    have hx_ne : x ≠ 0 := by
      rintro rfl
      exact zero_notMem_factBettiElements S ⟨hxS, hnotconn⟩
    have hne_z : Nonempty (S.orderedFactorizations x) :=
      Set.nonempty_coe_sort.mpr ((nonempty_orderedFactorizations_iff S).mpr hxS)
    have hnotpre : ¬ (S.orderedFactGraph x).Preconnected := fun hpre ↦ hnotconn ⟨hpre⟩
    simp only [SimpleGraph.Preconnected, not_forall] at hnotpre
    obtain ⟨u, v, hnotreach⟩ := hnotpre
    have hdisj : ∀ l : Fin S.embeddingDimension, u.val l = 0 ∨ v.val l = 0 := by
      intro l
      by_contra h
      push Not at h
      exact hnotreach (reachable_of_share_coord l h.1 h.2)
    have hsupp_ne : ∀ w : S.orderedFactorizations x,
        ∃ l : Fin S.embeddingDimension, w.val l ≠ 0 := by
      intro w
      by_contra h
      push Not at h
      have h0 := (mem_orderedFactorizations_iff S).mp w.property
      have hzero : (∑ l : Fin S.embeddingDimension, w.val l * S.orderedMinGen l) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by simp [h l]
      omega
    have hsingle_or : (∃ i : Fin S.embeddingDimension, ∀ l, l ≠ i → u.val l = 0) ∨
        (∃ i : Fin S.embeddingDimension, ∀ l, l ≠ i → v.val l = 0) := by
      let e0 : Fin S.embeddingDimension := ⟨0, by omega⟩
      let e1 : Fin S.embeddingDimension := ⟨1, by omega⟩
      let e2 : Fin S.embeddingDimension := ⟨2, by omega⟩
      rcases hdisj e0 with hu0 | hv0 <;> rcases hdisj e1 with hu1 | hv1 <;>
        rcases hdisj e2 with hu2 | hv2
      · obtain ⟨l, hl⟩ := hsupp_ne u
        rcases fin3_cases h3 l with rfl | rfl | rfl <;> contradiction
      · exact Or.inl ⟨e2, fun l hl ↦ by
          rcases fin3_cases h3 l with rfl | rfl | rfl <;>
            [exact hu0; exact hu1; exact (hl rfl).elim]⟩
      · exact Or.inl ⟨e1, fun l hl ↦ by
          rcases fin3_cases h3 l with rfl | rfl | rfl <;>
            [exact hu0; exact (hl rfl).elim; exact hu2]⟩
      · exact Or.inr ⟨e0, fun l hl ↦ by
          rcases fin3_cases h3 l with rfl | rfl | rfl <;>
            [exact (hl rfl).elim; exact hv1; exact hv2]⟩
      · exact Or.inl ⟨e0, fun l hl ↦ by
          rcases fin3_cases h3 l with rfl | rfl | rfl <;>
            [exact (hl rfl).elim; exact hu1; exact hu2]⟩
      · exact Or.inr ⟨e1, fun l hl ↦ by
          rcases fin3_cases h3 l with rfl | rfl | rfl <;>
            [exact hv0; exact (hl rfl).elim; exact hv2]⟩
      · exact Or.inr ⟨e2, fun l hl ↦ by
          rcases fin3_cases h3 l with rfl | rfl | rfl <;>
            [exact hv0; exact hv1; exact (hl rfl).elim]⟩
      · obtain ⟨l, hl⟩ := hsupp_ne v
        rcases fin3_cases h3 l with rfl | rfl | rfl <;> contradiction
    have hcase : ∀ u₁ v₁ : S.orderedFactorizations x,
        ¬ (S.orderedFactGraph x).Reachable u₁ v₁ →
        (∃ i : Fin S.embeddingDimension, ∀ l, l ≠ i → u₁.val l = 0) →
        ∃ m : Fin S.embeddingDimension, x = S.minRelMult m * S.orderedMinGen m := by
      intro u₁ v₁ hnr ⟨i, hsupp⟩
      have hui_pos : 0 < u₁.val i := by
        obtain ⟨l, hl⟩ := hsupp_ne u₁
        by_cases hli : l = i
        · subst hli; exact Nat.pos_of_ne_zero hl
        · exact absurd (hsupp l hli) hl
      have hx_eq : x = u₁.val i * S.orderedMinGen i := by
        have hsum := (mem_orderedFactorizations_iff S).mp u₁.property
        rw [Finset.sum_eq_single i] at hsum
        · exact hsum.symm
        · intro l _ hli; simp [hsupp l hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hvi0 : v₁.val i = 0 := by
        by_contra h
        exact hnr (reachable_of_share_coord i hui_pos.ne' h)
      have hge_ci : S.minRelMult i ≤ u₁.val i :=
        minRelMult_le S hui_pos (hx_eq ▸ v₁.property) hvi0
      by_cases hci_eq : u₁.val i = S.minRelMult i
      · exact ⟨i, by rw [hx_eq, hci_eq]⟩
      · have hgt : S.minRelMult i < u₁.val i := by omega
        obtain ⟨j, k, hij, hik, hjk, hcov⟩ := fin3_other_two h3 i
        let u' : Fin S.embeddingDimension → ℕ :=
          Pi.single i (u₁.val i - S.minRelMult i) + S.minRelFactorization i
        have hu'_mem : u' ∈ S.orderedFactorizations x := by
          rw [mem_orderedFactorizations_iff]
          have h1 : (∑ l : Fin S.embeddingDimension,
              (Pi.single i (u₁.val i - S.minRelMult i) :
                Fin S.embeddingDimension → ℕ) l * S.orderedMinGen l) =
              (u₁.val i - S.minRelMult i) * S.orderedMinGen i := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hli; simp [Pi.single_eq_of_ne hli]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have h2' := (mem_orderedFactorizations_iff S).mp (minRelFactorization_mem S h2 i)
          simp only [u', Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2', hx_eq]
          rw [← add_mul, Nat.sub_add_cancel hge_ci]
        have hu'_i : u' i ≠ 0 := by simp [u']; omega
        have hreach_uu' : (S.orderedFactGraph x).Reachable u₁ ⟨u', hu'_mem⟩ :=
          reachable_of_share_coord i hui_pos.ne' hu'_i
        have hvj_or_vk : v₁.val j ≠ 0 ∨ v₁.val k ≠ 0 := by
          obtain ⟨l, hl⟩ := hsupp_ne v₁
          rcases hcov l with rfl | rfl | rfl
          · exact (hl hvi0).elim
          · exact Or.inl hl
          · exact Or.inr hl
        have hrel_nz : S.minRelCoeff i j ≠ 0 ∨ S.minRelCoeff i k ≠ 0 := by
          by_contra h
          push Not at h
          have hsum := minRelMult_mul_orderedMinGen_eq_sum S h2 i
          rw [fin3_sum_perm h3 hij hik hjk] at hsum
          simp only [minRelCoeff_self, h.1, h.2, zero_mul, add_zero] at hsum
          have hpos := Nat.mul_pos (minRelMult_spec S h2 i).1 (orderedMinGen_pos S i)
          omega
        have hno_share : ∀ l : Fin S.embeddingDimension, l ≠ i →
            ¬ (S.minRelCoeff i l ≠ 0 ∧ v₁.val l ≠ 0) := by
          rintro l hli ⟨h1, h2'⟩
          have hu'l : u' l ≠ 0 := by
            simp only [u', Pi.add_apply, Pi.single_eq_of_ne hli, zero_add]
            exact h1
          exact hnr (hreach_uu'.trans (reachable_of_share_coord l hu'l h2'))
        have hsingle_v : ∃ m : Fin S.embeddingDimension, m ≠ i ∧
            (∀ l, l ≠ m → v₁.val l = 0) := by
          rcases hrel_nz with hrj | hrk
          · have hvj0 : v₁.val j = 0 := by
              by_contra h; exact hno_share j hij.symm ⟨hrj, h⟩
            exact ⟨k, hik.symm, fun l hlk ↦ by
              rcases hcov l with rfl | rfl | rfl
              · exact hvi0
              · exact hvj0
              · exact (hlk rfl).elim⟩
          · have hvk0 : v₁.val k = 0 := by
              by_contra h; exact hno_share k hik.symm ⟨hrk, h⟩
            exact ⟨j, hij.symm, fun l hlj ↦ by
              rcases hcov l with rfl | rfl | rfl
              · exact hvi0
              · exact (hlj rfl).elim
              · exact hvk0⟩
        obtain ⟨m, hmi, hsupp_v⟩ := hsingle_v
        have hvm_pos : 0 < v₁.val m := by
          obtain ⟨l, hl⟩ := hsupp_ne v₁
          by_cases hlm : l = m
          · subst hlm; exact Nat.pos_of_ne_zero hl
          · exact absurd (hsupp_v l hlm) hl
        have hx_eq_v : x = v₁.val m * S.orderedMinGen m := by
          have hsum := (mem_orderedFactorizations_iff S).mp v₁.property
          rw [Finset.sum_eq_single m] at hsum
          · exact hsum.symm
          · intro l _ hlm; simp [hsupp_v l hlm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        have hge_cm : S.minRelMult m ≤ v₁.val m :=
          minRelMult_le S hvm_pos (hx_eq_v ▸ u₁.property) (hsupp m hmi)
        by_cases hcm_eq : v₁.val m = S.minRelMult m
        · exact ⟨m, by rw [hx_eq_v, hcm_eq]⟩
        · exfalso
          let v' : Fin S.embeddingDimension → ℕ :=
            Pi.single m (v₁.val m - S.minRelMult m) + S.minRelFactorization m
          have hv'_mem : v' ∈ S.orderedFactorizations x := by
            rw [mem_orderedFactorizations_iff]
            have h1 : (∑ l : Fin S.embeddingDimension,
                (Pi.single m (v₁.val m - S.minRelMult m) :
                  Fin S.embeddingDimension → ℕ) l * S.orderedMinGen l) =
                (v₁.val m - S.minRelMult m) * S.orderedMinGen m := by
              rw [Finset.sum_eq_single m]
              · simp
              · intro l _ hlm; simp [Pi.single_eq_of_ne hlm]
              · intro hm; exact absurd (Finset.mem_univ m) hm
            have h2' := (mem_orderedFactorizations_iff S).mp (minRelFactorization_mem S h2 m)
            simp only [v', Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2', hx_eq_v]
            rw [← add_mul, Nat.sub_add_cancel hge_cm]
          have hv'_m : v' m ≠ 0 := by simp [v']; omega
          have hreach_v'v : (S.orderedFactGraph x).Reachable ⟨v', hv'_mem⟩ v₁ :=
            reachable_of_share_coord m hv'_m hvm_pos.ne'
          obtain ⟨p, q, hmp, hmq, hpq, hcovm⟩ := fin3_other_two h3 m
          have hrel_m_nz : S.minRelCoeff m p ≠ 0 ∨ S.minRelCoeff m q ≠ 0 := by
            by_contra h
            push Not at h
            have hsum := minRelMult_mul_orderedMinGen_eq_sum S h2 m
            rw [fin3_sum_perm h3 hmp hmq hpq] at hsum
            simp only [minRelCoeff_self, h.1, h.2, zero_mul, add_zero] at hsum
            have hpos := Nat.mul_pos (minRelMult_spec S h2 m).1 (orderedMinGen_pos S m)
            omega
          have hu'm_zero : S.minRelCoeff i m = 0 := by
            by_contra h; exact hno_share m hmi ⟨h, hvm_pos.ne'⟩
          obtain ⟨t, hti, htm, hcov_im⟩ : ∃ t : Fin S.embeddingDimension,
              t ≠ i ∧ t ≠ m ∧ ∀ l : Fin S.embeddingDimension, l = i ∨ l = m ∨ l = t := by
            rcases hcov m with rfl | rfl | rfl
            · exact (hmi rfl).elim
            · exact ⟨k, hik.symm, hjk.symm, fun l ↦ by
                rcases hcov l with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h)⟩
            · exact ⟨j, hij.symm, hjk, fun l ↦ by
                rcases hcov l with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
                · exact Or.inr (Or.inl h)⟩
          have hu't : u' t ≠ 0 := by
            have hsum := minRelMult_mul_orderedMinGen_eq_sum S h2 i
            rw [fin3_sum_perm h3 hmi.symm hti.symm htm.symm] at hsum
            simp only [minRelCoeff_self, hu'm_zero, zero_mul, zero_add, add_zero] at hsum
            have hpos := Nat.mul_pos (minRelMult_spec S h2 i).1 (orderedMinGen_pos S i)
            have hrt : S.minRelCoeff i t ≠ 0 := fun h0 ↦ by
              rw [h0, zero_mul] at hsum; omega
            simp only [u', Pi.add_apply, Pi.single_eq_of_ne hti, zero_add]
            exact hrt
          have hv'i_or_t : v' i ≠ 0 ∨ v' t ≠ 0 := by
            have hsum := minRelMult_mul_orderedMinGen_eq_sum S h2 m
            rw [fin3_sum_perm h3 hmi htm.symm hti.symm] at hsum
            simp only [minRelCoeff_self, zero_mul, zero_add] at hsum
            have hpos := Nat.mul_pos (minRelMult_spec S h2 m).1 (orderedMinGen_pos S m)
            by_cases hri : S.minRelCoeff m i ≠ 0
            · left
              simp only [v', Pi.add_apply, Pi.single_eq_of_ne hmi.symm, zero_add]
              exact hri
            · right
              push Not at hri
              have hrt : S.minRelCoeff m t ≠ 0 := fun h0 ↦ by
                rw [hri, h0, zero_mul, zero_mul, add_zero] at hsum; omega
              simp only [v', Pi.add_apply, Pi.single_eq_of_ne htm, zero_add]; exact hrt
          rcases hv'i_or_t with hv'i | hv't
          · exact hnr ((reachable_of_share_coord i hui_pos.ne' hv'i).trans hreach_v'v)
          · exact hnr ((hreach_uu'.trans (reachable_of_share_coord t hu't hv't)).trans hreach_v'v)
    obtain ⟨m, rfl⟩ : ∃ m : Fin S.embeddingDimension, x = S.minRelMult m * S.orderedMinGen m := by
      rcases hsingle_or with hu | hv
      · exact hcase u v hnotreach hu
      · exact hcase v u (fun hr ↦ hnotreach hr.symm) hv
    rcases fin3_cases h3 m with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> exact minRelMult_mul_orderedMinGen_mem_factBettiElements S h2 _

end EdimThreeBetti

/-! ### Classification of at most two Betti elements (`e(S) = 3`) -/

section TwoBettiClass

private lemma mem_closure_two_iff_nat {m₁ m₂ x : ℕ} :
    x ∈ closure ({m₁, m₂} : Set ℕ) ↔ ∃ b c : ℕ, b * m₁ + c * m₂ = x := by
  simp only [mem_closure_pair, smul_eq_mul]

private lemma exists_shift_coprime {m₁ m₂ n : ℕ} (hm₂ : 1 < m₂)
    (hcop : m₁.Coprime m₂) (hn : 0 < n) (hnot : n ∉ closure ({m₁, m₂} : Set ℕ)) :
    ∃ y q : ℕ, 0 < y ∧ 0 < q ∧ q < m₂ ∧ n + y * m₂ = q * m₁ := by
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (m₁ : ℤ) * u + (m₂ : ℤ) * v = 1 :=
    ⟨Nat.gcdA m₁ m₂, Nat.gcdB m₁ m₂, by rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one]; simp⟩
  have hq0_mod : (n : ℤ) % (m₂ : ℤ) ≠ 0 := by
    intro h0
    have hdvd : m₂ ∣ n := by
      have : (m₂ : ℤ) ∣ (n : ℤ) := Int.dvd_of_emod_eq_zero h0
      exact_mod_cast this
    obtain ⟨k, rfl⟩ := hdvd
    exact hnot (mem_closure_two_iff_nat.mpr ⟨0, k, by ring⟩)
  let qz : ℤ := ((n : ℤ) * u) % (m₂ : ℤ)
  have hqz_nn : 0 ≤ qz := Int.emod_nonneg _ (by omega)
  have hqz_lt : qz < m₂ := Int.emod_lt_of_pos _ (by omega)
  have hqz_mod : (m₂ : ℤ) ∣ (qz * m₁ - n) := by
    have h1 : (qz * m₁ : ℤ) ≡ ((n : ℤ) * u) * m₁ [ZMOD (m₂ : ℤ)] :=
      (Int.mod_modEq _ _).mul_right _
    have h2 : ((n : ℤ) * u) * m₁ = (n : ℤ) - (n : ℤ) * v * m₂ := by
      have := congrArg (fun t : ℤ ↦ (n : ℤ) * t) huv
      linarith
    have h3 : (qz * m₁ : ℤ) ≡ (n : ℤ) [ZMOD (m₂ : ℤ)] := by
      refine h1.trans ?_
      rw [h2]
      exact Int.modEq_iff_dvd.mpr ⟨(n : ℤ) * v, by ring⟩
    exact Int.modEq_iff_dvd.mp h3.symm
  have hqz_ne : qz ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_sub, dvd_neg] at hqz_mod
    exact hq0_mod (Int.emod_eq_zero_of_dvd hqz_mod)
  let q : ℕ := qz.toNat
  have hq_pos : 0 < q := by omega
  have hq_lt : q < m₂ := by omega
  have hqm1_eq : (q : ℤ) * m₁ - n = (m₂ : ℤ) * ((qz * m₁ - n) / m₂) := by
    have h := Int.mul_ediv_cancel' hqz_mod
    have hq_coe : (q : ℤ) = qz := Int.toNat_of_nonneg hqz_nn
    rw [hq_coe]; linarith
  set yz : ℤ := (qz * m₁ - n) / m₂
  have hyz_pos : 0 < yz := by
    by_contra hle
    have hnn : 0 ≤ -yz := by omega
    have hmem : n ∈ closure ({m₁, m₂} : Set ℕ) := by
      refine mem_closure_two_iff_nat.mpr ⟨q, (-yz).toNat, ?_⟩
      zify
      rw [Int.toNat_of_nonneg hnn]
      linarith
    exact hnot hmem
  refine ⟨yz.toNat, q, by omega, hq_pos, hq_lt, ?_⟩
  zify
  rw [Int.toNat_of_nonneg (by omega)]
  linarith

/-- **García-Sánchez–Llena–Moscariello Theorem (`|Betti(S)| ≤ 2`)**:
For a numerical semigroup `S` of embedding dimension `3`, `S.factBettiElements.ncard ≤ 2` if and
only
if its minimal generating set `{n_0, n_1, n_2}` has the form `{a m_1, a m_2, b m_1 + c m_2}`
for some `a, b, c, m_1, m_2 : ℕ` with `1 < m_1 < m_2`, `m_1.Coprime m_2`, `2 ≤ a`, `2 ≤ b + c`,
and `a.Coprime (b * m_1 + c * m_2)`. -/
theorem card_factBettiElements_le_two_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (h3 : S.embeddingDimension = 3) :
    S.factBettiElements.ncard ≤ 2 ↔
      ∃ a b c m₁ m₂ : ℕ,
        1 < m₁ ∧ m₁ < m₂ ∧ m₁.Coprime m₂ ∧ 2 ≤ a ∧ 2 ≤ b + c ∧
        a.Coprime (b * m₁ + c * m₂) ∧
        S.minimalGenerators = {a * m₁, a * m₂, b * m₁ + c * m₂} := by
  have h2 : 2 ≤ S.embeddingDimension := by omega
  let e0 : Fin S.embeddingDimension := ⟨0, by omega⟩
  let e1 : Fin S.embeddingDimension := ⟨1, by omega⟩
  let e2 : Fin S.embeddingDimension := ⟨2, by omega⟩
  have hbetti := factBettiElements_eq_of_embeddingDimension_eq_three h3
  have hcard_le_iff : S.factBettiElements.ncard ≤ 2 ↔
      ∃ i j : Fin S.embeddingDimension, i ≠ j ∧
        S.minRelMult i * S.orderedMinGen i = S.minRelMult j * S.orderedMinGen j := by
    rw [hbetti]
    constructor
    · intro hle
      by_contra hall
      push Not at hall
      have h01 : S.minRelMult e0 * S.orderedMinGen e0 ≠ S.minRelMult e1 * S.orderedMinGen e1 :=
        hall e0 e1 (by intro h; have := congrArg Fin.val h; dsimp [e0, e1] at this; omega)
      have h02 : S.minRelMult e0 * S.orderedMinGen e0 ≠ S.minRelMult e2 * S.orderedMinGen e2 :=
        hall e0 e2 (by intro h; have := congrArg Fin.val h; dsimp [e0, e2] at this; omega)
      have h12 : S.minRelMult e1 * S.orderedMinGen e1 ≠ S.minRelMult e2 * S.orderedMinGen e2 :=
        hall e1 e2 (by intro h; have := congrArg Fin.val h; dsimp [e1, e2] at this; omega)
      have hfin : ({S.minRelMult e0 * S.orderedMinGen e0, S.minRelMult e1 * S.orderedMinGen e1,
          S.minRelMult e2 * S.orderedMinGen e2} : Set ℕ).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [h01, h02]),
          Set.ncard_insert_of_notMem (by simp [h12]), Set.ncard_singleton]
      dsimp only [e0, e1, e2] at hfin
      omega
    · rintro ⟨i, j, hij, heq⟩
      have hpair : ∃ x y : ℕ,
          ({S.minRelMult e0 * S.orderedMinGen e0, S.minRelMult e1 * S.orderedMinGen e1,
            S.minRelMult e2 * S.orderedMinGen e2} : Set ℕ) = {x, y} := by
        rcases fin3_cases h3 i with rfl | rfl | rfl <;>
          rcases fin3_cases h3 j with rfl | rfl | rfl
        · exact (hij rfl).elim
        · exact ⟨S.minRelMult e1 * S.orderedMinGen e1, S.minRelMult e2 * S.orderedMinGen e2, by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            dsimp [e0, e1, e2]; rw [heq]; tauto⟩
        · exact ⟨S.minRelMult e1 * S.orderedMinGen e1, S.minRelMult e2 * S.orderedMinGen e2, by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            dsimp [e0, e1, e2]; rw [heq]; tauto⟩
        · exact ⟨S.minRelMult e0 * S.orderedMinGen e0, S.minRelMult e2 * S.orderedMinGen e2, by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            dsimp [e0, e1, e2]; rw [heq]; tauto⟩
        · exact (hij rfl).elim
        · exact ⟨S.minRelMult e0 * S.orderedMinGen e0, S.minRelMult e2 * S.orderedMinGen e2, by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            dsimp [e0, e1, e2]; rw [heq]; tauto⟩
        · exact ⟨S.minRelMult e0 * S.orderedMinGen e0, S.minRelMult e1 * S.orderedMinGen e1, by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            dsimp [e0, e1, e2]; rw [heq]; tauto⟩
        · exact ⟨S.minRelMult e0 * S.orderedMinGen e0, S.minRelMult e1 * S.orderedMinGen e1, by
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
            dsimp [e0, e1, e2]; rw [heq]; tauto⟩
        · exact (hij rfl).elim
      obtain ⟨x, y, hxy⟩ := hpair
      rw [hxy]
      exact (Set.ncard_insert_le _ _).trans (by simp)
  rw [hcard_le_iff]
  constructor
  · rintro ⟨i, j, hij, hceq⟩
    wlog hij_lt : S.orderedMinGen i < S.orderedMinGen j generalizing i j
    · have hgt : S.orderedMinGen j < S.orderedMinGen i :=
        lt_of_le_of_ne (Nat.le_of_not_lt hij_lt) (fun h ↦ hij (orderedMinGen_injective S h.symm))
      exact this j i hij.symm hceq.symm hgt
    obtain ⟨k, hik, hjk, hcov⟩ : ∃ k : Fin S.embeddingDimension,
        i ≠ k ∧ j ≠ k ∧ ∀ l : Fin S.embeddingDimension, l = i ∨ l = j ∨ l = k := by
      obtain ⟨p, q, hip, hiq, hpq, hc⟩ := fin3_other_two h3 i
      rcases hc j with rfl | rfl | rfl
      · exact (hij rfl).elim
      · exact ⟨q, hiq, hpq, hc⟩
      · exact ⟨p, hip, hpq.symm, fun l ↦ by
          rcases hc l with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)⟩
    let a := (S.orderedMinGen i).gcd (S.orderedMinGen j)
    have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left _ (orderedMinGen_pos S i)
    let m₁ := S.orderedMinGen i / a
    let m₂ := S.orderedMinGen j / a
    have hni : S.orderedMinGen i = a * m₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have hnj : S.orderedMinGen j = a * m₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have hcop_m : m₁.Coprime m₂ := Nat.coprime_div_gcd_div_gcd ha_pos
    have hm1_lt_m2 : m₁ < m₂ := by
      by_contra hle
      have : a * m₂ ≤ a * m₁ := Nat.mul_le_mul_left a (Nat.le_of_not_lt hle)
      omega
    have hm1_gt1 : 1 < m₁ := by
      by_contra hle
      have hm1_pos : 0 < m₁ := by
        by_contra h0
        have hm1_zero : m₁ = 0 := Nat.eq_zero_of_not_pos h0
        have hpos_i := orderedMinGen_pos S i
        rw [hni, hm1_zero, mul_zero] at hpos_i
        omega
      have hm1_eq : m₁ = 1 := by omega
      have hdvd : S.orderedMinGen i ∣ S.orderedMinGen j := ⟨m₂, by rw [hni, hnj, hm1_eq, mul_one]⟩
      obtain ⟨q, hq⟩ := hdvd
      have hq_ge2 : 2 ≤ q := by
        have := orderedMinGen_pos S i
        nlinarith
      have hirr := ((isMinimalGenerator_iff S _).mp
        ((mem_minimalGenerators_iff S).mp (orderedMinGen_mem_minimalGenerators S j))).2.2
      exact hirr (S.orderedMinGen i) (orderedMinGen_mem S i) ((q - 1) * S.orderedMinGen i)
        (by rw [← smul_eq_mul]; exact nsmul_mem (orderedMinGen_mem S i) _)
        (orderedMinGen_pos S i) (Nat.mul_pos (by omega) (orderedMinGen_pos S i))
        (by rw [hq]; have : 1 + (q - 1) = q := by omega
            calc S.orderedMinGen i * q = q * S.orderedMinGen i := mul_comm _ _
            _ = (1 + (q - 1)) * S.orderedMinGen i := by rw [this]
            _ = S.orderedMinGen i + (q - 1) * S.orderedMinGen i := by ring)
    have hgcd_a_nk : a.Coprime (S.orderedMinGen k) := by
      have hset : Nat.setGcd S = 1 := (isNumericalSemigroup_iff_setGcd S).mp hS
      rw [← closure_range_orderedMinGen S, Nat.setGcd_closure] at hset
      have hd : a.gcd (S.orderedMinGen k) ∣ Nat.setGcd (Set.range S.orderedMinGen) := by
        refine Nat.dvd_setGcd_iff.mpr ?_
        rintro _ ⟨l, rfl⟩
        rcases hcov l with rfl | rfl | rfl
        · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
        · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
        · exact Nat.gcd_dvd_right _ _
      rw [hset] at hd
      exact Nat.dvd_one.mp hd
    have hci_ge : m₂ ≤ S.minRelMult i := by
      have hm_eq : S.minRelMult i * m₁ = S.minRelMult j * m₂ := by
        have : a * (S.minRelMult i * m₁) = a * (S.minRelMult j * m₂) := by
          calc a * (S.minRelMult i * m₁) = S.minRelMult i * (a * m₁) := by ring
          _ = S.minRelMult j * (a * m₂) := by rw [← hni, ← hnj, hceq]
          _ = a * (S.minRelMult j * m₂) := by ring
        exact Nat.eq_of_mul_eq_mul_left ha_pos this
      have hdvd : m₂ ∣ S.minRelMult i :=
        hcop_m.symm.dvd_of_dvd_mul_right ⟨S.minRelMult j, by linarith⟩
      exact Nat.le_of_dvd (minRelMult_spec S h2 i).1 hdvd
    have hnk_mem : S.orderedMinGen k ∈ closure ({m₁, m₂} : Set ℕ) := by
      by_contra hnot
      obtain ⟨y, q, -, hq_pos, hq_lt, hrel⟩ :=
        exists_shift_coprime (by omega) hcop_m (orderedMinGen_pos S k) hnot
      let f : Fin S.embeddingDimension → ℕ := Pi.single j y + Pi.single k a
      have hf_mem : f ∈ S.orderedFactorizations (q * S.orderedMinGen i) := by
        rw [mem_orderedFactorizations_iff, fin3_sum_perm h3 hij hik hjk]
        simp only [f, Pi.add_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik,
          Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk.symm, Pi.single_eq_same,
          zero_add, add_zero, zero_mul, hni, hnj]
        have := congrArg (a * ·) hrel
        linarith
      have hfi : f i = 0 := by
        simp [f, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik]
      have hle := minRelMult_le S hq_pos hf_mem hfi
      omega
    obtain ⟨b, c, hbc⟩ := mem_closure_two_iff_nat.mp hnk_mem
    have hnk : S.orderedMinGen k = b * m₁ + c * m₂ := hbc.symm
    have ha_ge2 : 2 ≤ a := by
      by_contra hlt
      have ha1 : a = 1 := by omega
      have hni' : S.orderedMinGen i = m₁ := by rw [hni, ha1, one_mul]
      have hnj' : S.orderedMinGen j = m₂ := by rw [hnj, ha1, one_mul]
      have hirr := ((isMinimalGenerator_iff S _).mp
        ((mem_minimalGenerators_iff S).mp (orderedMinGen_mem_minimalGenerators S k))).2.2
      have hnk_pos := orderedMinGen_pos S k
      by_cases hb0 : b = 0
      · subst hb0
        have hc_pos : 0 < c := by
          by_contra hc0
          have hcz : c = 0 := Nat.eq_zero_of_not_pos hc0
          rw [hnk, hcz, zero_mul, zero_mul, add_zero] at hnk_pos
          omega
        have hc2 : 2 ≤ c := by
          by_contra hc1
          have hc_eq : c = 1 := by omega
          have hkj : S.orderedMinGen k = S.orderedMinGen j := by rw [hnk, hnj', hc_eq]; ring
          exact hjk (orderedMinGen_injective S hkj.symm)
        exact hirr m₂ (hnj' ▸ orderedMinGen_mem S j) ((c - 1) * m₂)
          (by rw [← smul_eq_mul, ← hnj']; exact nsmul_mem (orderedMinGen_mem S j) _)
          (by omega) (Nat.mul_pos (by omega) (by omega))
          (by rw [hnk]; have : 1 + (c - 1) = c := by omega
              calc 0 * m₁ + c * m₂ = (1 + (c - 1)) * m₂ := by rw [this]; ring
              _ = m₂ + (c - 1) * m₂ := by ring)
      · by_cases hc0 : c = 0
        · subst hc0
          have hb2 : 2 ≤ b := by
            by_contra hb1
            have hb_eq : b = 1 := by omega
            have hki : S.orderedMinGen k = S.orderedMinGen i := by rw [hnk, hni', hb_eq]; ring
            exact hik (orderedMinGen_injective S hki.symm)
          exact hirr m₁ (hni' ▸ orderedMinGen_mem S i) ((b - 1) * m₁)
            (by rw [← smul_eq_mul, ← hni']; exact nsmul_mem (orderedMinGen_mem S i) _)
            (by omega) (Nat.mul_pos (by omega) (by omega))
            (by rw [hnk]; have : 1 + (b - 1) = b := by omega
                calc b * m₁ + 0 * m₂ = (1 + (b - 1)) * m₁ := by rw [this]; ring
                _ = m₁ + (b - 1) * m₁ := by ring)
        · exact hirr (b * m₁)
            (by rw [← smul_eq_mul, ← hni']; exact nsmul_mem (orderedMinGen_mem S i) _)
            (c * m₂)
            (by rw [← smul_eq_mul, ← hnj']; exact nsmul_mem (orderedMinGen_mem S j) _)
            (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)) hnk
    have hbc_ge2 : 2 ≤ b + c := by
      by_contra hlt
      have hnk_pos := orderedMinGen_pos S k
      have hcases : (b = 1 ∧ c = 0) ∨ (b = 0 ∧ c = 1) := by
        by_cases hb : b = 0
        · right
          have hc_pos : 0 < c := by
            by_contra hc0
            have hcz : c = 0 := Nat.eq_zero_of_not_pos hc0
            rw [hnk, hb, hcz, zero_mul, zero_mul, add_zero] at hnk_pos
            omega
          exact ⟨hb, by omega⟩
        · left; exact ⟨by omega, by omega⟩
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hirr := ((isMinimalGenerator_iff S _).mp
          ((mem_minimalGenerators_iff S).mp (orderedMinGen_mem_minimalGenerators S i))).2.2
        have hnk1 : S.orderedMinGen k = m₁ := by rw [hnk]; ring
        exact hirr m₁ (hnk1 ▸ orderedMinGen_mem S k) ((a - 1) * m₁)
          (by rw [← smul_eq_mul, ← hnk1]; exact nsmul_mem (orderedMinGen_mem S k) _)
          (by omega) (Nat.mul_pos (by omega) (by omega))
          (by rw [hni]; have : 1 + (a - 1) = a := by omega
              calc a * m₁ = (1 + (a - 1)) * m₁ := by rw [this]
              _ = m₁ + (a - 1) * m₁ := by ring)
      · have hirr := ((isMinimalGenerator_iff S _).mp
          ((mem_minimalGenerators_iff S).mp (orderedMinGen_mem_minimalGenerators S j))).2.2
        have hnk2 : S.orderedMinGen k = m₂ := by rw [hnk]; ring
        exact hirr m₂ (hnk2 ▸ orderedMinGen_mem S k) ((a - 1) * m₂)
          (by rw [← smul_eq_mul, ← hnk2]; exact nsmul_mem (orderedMinGen_mem S k) _)
          (by omega) (Nat.mul_pos (by omega) (by omega))
          (by rw [hnj]; have : 1 + (a - 1) = a := by omega
              calc a * m₂ = (1 + (a - 1)) * m₂ := by rw [this]
              _ = m₂ + (a - 1) * m₂ := by ring)
    refine ⟨a, b, c, m₁, m₂, hm1_gt1, hm1_lt_m2, hcop_m, ha_ge2, hbc_ge2,
      hnk ▸ hgcd_a_nk, ?_⟩
    ext x
    simp only [← range_orderedMinGen S, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, rfl⟩
      rcases hcov l with rfl | rfl | rfl
      · exact Or.inl hni
      · exact Or.inr (Or.inl hnj)
      · exact Or.inr (Or.inr hnk)
    · rintro (rfl | rfl | rfl)
      · exact ⟨i, hni⟩
      · exact ⟨j, hnj⟩
      · exact ⟨k, hnk⟩
  · rintro ⟨a, b, c, m₁, m₂, hm1, hm12, hcop_m, ha2, hbc2, hcop_a, hgens⟩
    have hmem_range : ∀ y ∈ ({a * m₁, a * m₂, b * m₁ + c * m₂} : Set ℕ),
        ∃ l : Fin S.embeddingDimension, S.orderedMinGen l = y := fun y hy ↦ by
      rw [← hgens] at hy
      exact (range_orderedMinGen S).symm.subset hy
    obtain ⟨i, hi⟩ := hmem_range (a * m₁) (by simp)
    obtain ⟨j, hj⟩ := hmem_range (a * m₂) (by simp)
    obtain ⟨k, hk⟩ := hmem_range (b * m₁ + c * m₂) (by simp)
    have hij : i ≠ j := fun h ↦ by
      have : a * m₁ = a * m₂ := by rw [← hi, ← hj, h]
      nlinarith
    have hik : i ≠ k := fun h ↦ by
      have h1 : a * m₁ = b * m₁ + c * m₂ := by rw [← hi, ← hk, h]
      have hdvd : a ∣ b * m₁ + c * m₂ := ⟨m₁, h1.symm⟩
      have h1' : a = 1 := Nat.dvd_one.mp (hcop_a ▸ Nat.dvd_gcd (dvd_refl a) hdvd)
      omega
    have hjk : j ≠ k := fun h ↦ by
      have h1 : a * m₂ = b * m₁ + c * m₂ := by rw [← hj, ← hk, h]
      have hdvd : a ∣ b * m₁ + c * m₂ := ⟨m₂, h1.symm⟩
      have h1' : a = 1 := Nat.dvd_one.mp (hcop_a ▸ Nat.dvd_gcd (dvd_refl a) hdvd)
      omega
    have hck_eq : S.minRelMult k = a := by
      apply le_antisymm
      · refine minRelMult_le S (k := a) (by omega)
          (a := Pi.single i b + Pi.single j c) ?_ ?_
        · rw [mem_orderedFactorizations_iff, fin3_sum_perm h3 hik.symm hjk.symm hij]
          simp only [Pi.add_apply, Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm,
            Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, Pi.single_eq_same,
            zero_add, add_zero, zero_mul, hi, hj, hk]
          ring
        · simp [Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm]
      · have hsum := minRelMult_mul_orderedMinGen_eq_sum S h2 k
        rw [fin3_sum_perm h3 hik.symm hjk.symm hij] at hsum
        simp only [minRelCoeff_self, zero_mul, zero_add, hi, hj, hk] at hsum
        have hdvd : a ∣ S.minRelMult k * (b * m₁ + c * m₂) :=
          ⟨S.minRelCoeff k i * m₁ + S.minRelCoeff k j * m₂, by linarith⟩
        have ha_dvd : a ∣ S.minRelMult k := hcop_a.dvd_of_dvd_mul_right hdvd
        exact Nat.le_of_dvd (minRelMult_spec S h2 k).1 ha_dvd
    have hci_le : S.minRelMult i ≤ m₂ := by
      refine minRelMult_le S (by omega) (a := Pi.single j m₁) ?_
        (Pi.single_eq_of_ne (M := fun _ : Fin S.embeddingDimension ↦ ℕ) hij _)
      rw [mem_orderedFactorizations_iff, fin3_sum_perm h3 hij hik hjk]
      simp only [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hjk.symm, Pi.single_eq_same,
        zero_mul, zero_add, add_zero, hi, hj]
      ring
    have hcj_le : S.minRelMult j ≤ m₁ := by
      refine minRelMult_le S (by omega) (a := Pi.single i m₂) ?_
        (Pi.single_eq_of_ne (M := fun _ : Fin S.embeddingDimension ↦ ℕ) hij.symm _)
      rw [mem_orderedFactorizations_iff, fin3_sum_perm h3 hij hik hjk]
      simp only [Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik.symm, Pi.single_eq_same,
        zero_mul, add_zero, hi, hj]
      ring
    have hsym_betti : ∀ {p q : Fin S.embeddingDimension} {m_p m_q u v : ℕ},
        p ≠ q → p ≠ k → q ≠ k →
        S.orderedMinGen p = a * m_p → S.orderedMinGen q = a * m_q →
          S.orderedMinGen k = u * m_p + v * m_q →
        0 < m_p → 0 < m_q → m_p.Coprime m_q → a.Coprime (u * m_p + v * m_q) →
        S.minRelMult p < m_q →
        S.minRelMult p * S.orderedMinGen p = S.minRelMult k * S.orderedMinGen k := by
      intro p q m_p m_q u v hpq hpk hqk hp hq hkp hmp hmq hcop_pq hcop_ak hcp_lt
      have hsum := minRelMult_mul_orderedMinGen_eq_sum S h2 p
      rw [fin3_sum_perm h3 hpq hpk hqk] at hsum
      simp only [minRelCoeff_self, zero_mul, zero_add, hp, hq, hkp] at hsum
      have hdvd_k : a ∣ S.minRelCoeff p k := by
        have hd : a ∣ S.minRelCoeff p k * (u * m_p + v * m_q) := by
          have h1 : S.minRelCoeff p k * (u * m_p + v * m_q) + S.minRelCoeff p q * (a * m_q) =
              S.minRelMult p * (a * m_p) := by linarith
          have hd1 : a ∣ S.minRelMult p * (a * m_p) := ⟨S.minRelMult p * m_p, by ring⟩
          have hd2 : a ∣ S.minRelCoeff p q * (a * m_q) := ⟨S.minRelCoeff p q * m_q, by ring⟩
          exact (Nat.dvd_add_left hd2).mp (h1 ▸ hd1)
        exact hcop_ak.dvd_of_dvd_mul_right hd
      obtain ⟨t, ht⟩ := hdvd_k
      have hdiv : S.minRelMult p * m_p = S.minRelCoeff p q * m_q + t * (u * m_p + v * m_q) := by
        have : a * (S.minRelMult p * m_p) =
            a * (S.minRelCoeff p q * m_q + t * (u * m_p + v * m_q)) := by
          rw [ht] at hsum; linarith
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      have ht_pos : 0 < t := by
        by_contra ht0
        have ht0' : t = 0 := by omega
        rw [ht0', zero_mul, add_zero] at hdiv
        have hmq_dvd : m_q ∣ S.minRelMult p :=
          hcop_pq.symm.dvd_of_dvd_mul_right ⟨S.minRelCoeff p q, by linarith⟩
        have hle := Nat.le_of_dvd (minRelMult_spec S h2 p).1 hmq_dvd
        omega
      have htu_le : t * u ≤ S.minRelMult p := by
        have : t * u * m_p ≤ S.minRelMult p * m_p := by
          have : t * (u * m_p + v * m_q) = t * u * m_p + t * v * m_q := by ring
          omega
        exact le_of_mul_le_mul_right this hmp
      have hsub_eq : (S.minRelMult p - t * u) * m_p = (S.minRelCoeff p q + t * v) * m_q := by
        rw [Nat.sub_mul]
        have h1 : t * u * m_p ≤ S.minRelMult p * m_p := Nat.mul_le_mul_right _ htu_le
        have h2' : t * (u * m_p + v * m_q) = t * u * m_p + t * v * m_q := by ring
        have h3' : (S.minRelCoeff p q + t * v) * m_q =
            S.minRelCoeff p q * m_q + t * v * m_q := by ring
        omega
      have hsub0 : S.minRelMult p - t * u = 0 := by
        by_contra hne0
        have hmq_dvd : m_q ∣ S.minRelMult p - t * u :=
          hcop_pq.symm.dvd_of_dvd_mul_right ⟨S.minRelCoeff p q + t * v, by linarith⟩
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hmq_dvd
        omega
      have hcp_eq_tu : S.minRelMult p = t * u := by omega
      rw [hsub0, zero_mul] at hsub_eq
      have htv0 : S.minRelCoeff p q + t * v = 0 :=
        (mul_eq_zero.mp hsub_eq.symm).resolve_right hmq.ne'
      have hv0 : v = 0 := (mul_eq_zero.mp (show t * v = 0 by omega)).resolve_left ht_pos.ne'
      have hu_pos : 0 < u := by
        have hcp_pos := (minRelMult_spec S h2 p).1
        by_contra hu0; have : u = 0 := by omega
        rw [this, mul_zero] at hcp_eq_tu; omega
      have hcp_le_u : S.minRelMult p ≤ u := by
        refine minRelMult_le S hu_pos (a := Pi.single k a) ?_
          (Pi.single_eq_of_ne (M := fun _ : Fin S.embeddingDimension ↦ ℕ) hpk _)
        rw [mem_orderedFactorizations_iff, fin3_sum_perm h3 hpq hpk hqk]
        simp only [Pi.single_eq_of_ne hpk, Pi.single_eq_of_ne hqk, Pi.single_eq_same,
          zero_mul, zero_add, hp, hkp, hv0]
        ring
      have ht1 : t = 1 := by
        by_contra hne1
        have ht2 : 2 ≤ t := by omega
        have : 2 * u ≤ t * u := Nat.mul_le_mul_right u ht2
        omega
      rw [hck_eq, hp, hkp, hcp_eq_tu, ht1, one_mul, hv0]
      ring
    by_cases hci_eq : S.minRelMult i = m₂
    · by_cases hcj_eq : S.minRelMult j = m₁
      · exact ⟨i, j, hij, by rw [hci_eq, hcj_eq, hi, hj]; ring⟩
      · exact ⟨j, k, hjk, hsym_betti (u := c) (v := b) hij.symm hjk hik hj hi
          (by rw [hk]; ring) (by omega) (by omega) hcop_m.symm
          (by simpa [add_comm] using hcop_a) (by omega)⟩
    · exact ⟨i, k, hik, hsym_betti (u := b) (v := c) hij hik hjk hi hj hk
        (by omega) (by omega) hcop_m hcop_a (by omega)⟩

/-- If the three minimal generators of a numerical semigroup `S` of embedding dimension `3` are
pairwise coprime, then `S` has exactly `3` Betti elements. -/
theorem card_factBettiElements_eq_three_of_pairwise_coprime {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (h3 : S.embeddingDimension = 3)
    (hcop : ∀ i j : Fin S.embeddingDimension, i ≠ j →
      (S.orderedMinGen i).Coprime (S.orderedMinGen j)) :
    S.factBettiElements.ncard = 3 := by
  have hle3 : S.factBettiElements.ncard ≤ 3 := by
    rw [factBettiElements_eq_of_embeddingDimension_eq_three h3]
    exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (by simp)) 1)
  by_contra hne3
  have hle2 : S.factBettiElements.ncard ≤ 2 := by omega
  obtain ⟨a, b, c, m₁, m₂, hm1, hm12, -, ha2, -, -, hgens⟩ :=
    (card_factBettiElements_le_two_iff hS h3).mp hle2
  have hmem : ∀ y ∈ ({a * m₁, a * m₂, b * m₁ + c * m₂} : Set ℕ),
      ∃ l : Fin S.embeddingDimension, S.orderedMinGen l = y := fun y hy ↦ by
    rw [← hgens] at hy; exact (range_orderedMinGen S).symm.subset hy
  obtain ⟨i, hi⟩ := hmem (a * m₁) (by simp)
  obtain ⟨j, hj⟩ := hmem (a * m₂) (by simp)
  have hij : i ≠ j := fun h ↦ by
    have : a * m₁ = a * m₂ := by rw [← hi, ← hj, h]
    nlinarith
  have hc := hcop i j hij
  rw [hi, hj] at hc
  have hdvd : a ∣ (a * m₁).gcd (a * m₂) := Nat.dvd_gcd (dvd_mul_right a m₁) (dvd_mul_right a m₂)
  rw [hc.gcd_eq_one] at hdvd
  have ha1 := Nat.dvd_one.mp hdvd
  omega

end TwoBettiClass

end AddSubmonoid
