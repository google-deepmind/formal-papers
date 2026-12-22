module

public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Int.MulPred

/-!
# Classification of Del Pezzo $(-1)$-Curves, ADE Roots, the $27$ Lines, and the Eichler Family

For $0 \le r \le 8$, this submodule constructs explicit finite sets `delPezzoMinusOneFinset r` and
`delPezzoRootFinset r` exhausting all Castelnuovo $(-1)$-classes $\mathcal{E}(r)$ and primitive ADE
$(-2)$-roots $\Phi(r)$ in the del Pezzo Lorentzian lattice $\mathbb{I}_{1, r}$, deriving closed-form
cardinality formulas and the exact counts $0, 1, 3, 6, 10, 16, 27, 56, 240$ for $\mathcal{E}(r)$ and
$0, 0, 2, 8, 20, 40, 72, 126, 240$ for $\Phi(r)$. At $r = 6$ we prove the $6 + 15 + 6 = 27$
decomposition, the anticanonical sum $\sum_{v \in \mathcal{E}(6)} v = -9 K_6$, binary intersections
$B_6(u, v) \in \{0, 1\}$, and $10$-regularity of the Schläfli incidence graph; at $r = 9$ we
construct the infinite Eichler transvection family of $(-1)$-classes.

## Main declarations

* `AlgebraicGeometry.delPezzoSupportSlice`, `AlgebraicGeometry.delPezzoPointedSlice`,
  `AlgebraicGeometry.delPezzoMinusOneSliceZero`, `AlgebraicGeometry.delPezzoMinusOneSliceOne`,
  `AlgebraicGeometry.delPezzoMinusOneSliceTwo`, `AlgebraicGeometry.delPezzoMinusOneFinset`,
  `AlgebraicGeometry.delPezzoRootFinset`, `AlgebraicGeometry.eichlerMinusOneNine`.
* `AlgebraicGeometry.coe_delPezzoMinusOneFinset`, `AlgebraicGeometry.finite_delPezzoMinusOneSet`,
  `AlgebraicGeometry.card_delPezzoMinusOneFinset`, `AlgebraicGeometry.ncard_delPezzoMinusOneSet_eq`,
  `AlgebraicGeometry.ncard_delPezzoMinusOneSet_table`, `AlgebraicGeometry.coe_delPezzoRootFinset`,
  `AlgebraicGeometry.finite_delPezzoRootSet`, `AlgebraicGeometry.card_delPezzoRootFinset`,
  `AlgebraicGeometry.ncard_delPezzoRootSet_eq`, `AlgebraicGeometry.ncard_delPezzoRootSet_table`.
* `AlgebraicGeometry.delPezzoMinusOneFinset_six_decomp`,
  `AlgebraicGeometry.delPezzoForm_eq_zero_or_one_of_mem_delPezzoMinusOneSet_six`,
  `AlgebraicGeometry.sum_delPezzoMinusOneFinset_six`,
  `AlgebraicGeometry.card_delPezzoMinusOneSet_six`,
  `AlgebraicGeometry.isRegularOfDegree_delPezzoIncidenceGraph_six`,
  `AlgebraicGeometry.isDelPezzoMinusOne_eichlerMinusOneNine`,
  `AlgebraicGeometry.injective_eichlerMinusOneNine`,
  `AlgebraicGeometry.infinite_delPezzoMinusOneSet_nine`,
  `AlgebraicGeometry.exists_isDelPezzoMinusOne_and_not_six`,
  `AlgebraicGeometry.exists_isDelPezzoRoot_and_not_six`,
  `AlgebraicGeometry.nontrivial_delPezzoMinusOneSet_six`,
  `AlgebraicGeometry.nontrivial_delPezzoRootSet_six`.
-/

@[expose] public section

namespace AlgebraicGeometry

section ClassificationAndCounts

private lemma mul_add_one_eq_zero_iff (z : ℤ) : z * (z + 1) = 0 ↔ z = 0 ∨ z = -1 := by
  rw [mul_eq_zero]; omega

private lemma exists_erase_eq_two_of_sum_eq_two {r : ℕ} {b : Fin r → ℤ}
    (hsum2 : ∑ i : Fin r, b i * (b i + 1) = 2) :
    ∃ j : Fin r, (b j = 1 ∨ b j = -2) ∧
      ∀ i ∈ Finset.univ.erase j, b i = 0 ∨ b i = -1 := by
  have hex : ∃ j : Fin r, b j * (b j + 1) ≠ 0 := by
    by_contra! hall0; have := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hall0 i; omega
  obtain ⟨j, hjne⟩ := hex
  have hj2 : 2 ≤ b j * (b j + 1) := by
    rcases le_or_gt (b j) (-2) with hz | hz; · nlinarith
    · have : b j ≠ 0 ∧ b j ≠ -1 :=
        ⟨fun h ↦ hjne (by simp [h]), fun h ↦ hjne (by simp [h])⟩
      have : 1 ≤ b j := by omega
      nlinarith
  have hrest : ∑ i ∈ Finset.univ.erase j, b i * (b i + 1) + b j * (b j + 1) = 2 := by
    simpa [Finset.sum_erase_add _ _ (Finset.mem_univ j)] using hsum2
  have hnonneg : ∀ i : Fin r, 0 ≤ b i * (b i + 1) := fun i ↦ by
    simpa using Int.zero_le_mul_sub_of_abs_le_one (δ := -1) (by decide) (b i)
  have hrest_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase j, b i * (b i + 1) :=
    Finset.sum_nonneg fun i _ ↦ hnonneg i
  have hjeq2 : b j * (b j + 1) = 2 := by omega
  have hrest0 : ∑ i ∈ Finset.univ.erase j, b i * (b i + 1) = 0 := by omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i).mp hrest0
  have hfac : (b j - 1) * (b j + 2) = 0 := by linear_combination hjeq2
  exact ⟨j, by rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega,
    fun i hi ↦ (mul_add_one_eq_zero_iff (b i)).mp (hall i hi)⟩

/-- Powerset-slice finset of classes $(d, c + \varepsilon \mathbf{1}_s)$ with $|s| = k$. -/
def delPezzoSupportSlice (r k : ℕ) (d c ε : ℤ) : Finset (ℤ × (Fin r → ℤ)) :=
  ((Finset.univ : Finset (Fin r)).powersetCard k).image fun s ↦
    (d, fun i ↦ c + if i ∈ s then ε else 0)

/-- Pointed powerset-slice finset of classes
$(d, \varepsilon \mathbf{1}_s + \varepsilon \mathbf{e}_j)$ with $|s| = k$ and $j \in s$. -/
def delPezzoPointedSlice (r k : ℕ) (d ε : ℤ) : Finset (ℤ × (Fin r → ℤ)) :=
  ((Finset.univ : Finset (Fin r)).powersetCard k).biUnion fun s ↦
    s.image fun j ↦ (d, fun i ↦ (if i ∈ s then ε else 0) + if i = j then ε else 0)

private def sliceGate8 {r : ℕ} (t : Finset (ℤ × (Fin r → ℤ))) :
    Finset (ℤ × (Fin r → ℤ)) :=
  ((Finset.univ : Finset (Fin r)).powersetCard 8).biUnion fun _ ↦ t

private lemma mem_sliceSupport_of_sum {r k : ℕ} {d c ε : ℤ} (hε : ε = -1 ∨ ε = 1)
    {a : Fin r → ℤ}
    (hs1 : ε * (∑ i : Fin r, a i + (r : ℤ) * c) = (k : ℤ))
    (hs2 : ∑ i : Fin r, a i ^ 2 + 2 * c * (∑ i : Fin r, a i) + (r : ℤ) * c ^ 2 = (k : ℤ)) :
    (d, a) ∈ delPezzoSupportSlice r k d (-c) ε := by
  let b : Fin r → ℤ := fun i ↦ -ε * (a i + c)
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hb1 : ∑ i : Fin r, b i = -(k : ℤ) := by
    rw [show ∑ i : Fin r, b i = -ε * (∑ i : Fin r, a i + (r : ℤ) * c) by
      simp only [b, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]]; linear_combination -hs1
  have hb2 : ∑ i : Fin r, b i ^ 2 = (k : ℤ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ show b i ^ 2 = a i ^ 2 + 2 * c * a i + c ^ 2 by
      dsimp [b]; linear_combination (a i + c) ^ 2 * hε2, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hs2]
  have hsum0 : ∑ i : Fin r, b i * (b i + 1) = 0 := by
    rw [show ∑ i : Fin r, b i * (b i + 1) = (∑ i : Fin r, b i ^ 2) + ∑ i : Fin r, b i by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, hb1, hb2]
    omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    show 0 ≤ b i * (b i + 1) by
      simpa using Int.zero_le_mul_sub_of_abs_le_one (δ := -1) (by decide) (b i)).mp hsum0
  let s : Finset (Fin r) := Finset.univ.filter fun i ↦ b i = -1
  have hb_eq : ∀ i : Fin r, b i = if i ∈ s then -1 else 0 := fun i ↦ by
    rcases (mul_add_one_eq_zero_iff (b i)).mp (hall i (Finset.mem_univ i)) with h0 | hm1 <;>
      simp [s, *]
  have hcard : s.card = k := by
    have : ∑ i : Fin r, b i = -(s.card : ℤ) := by
      conv_lhs => arg 2; ext i; rw [hb_eq i]
      simp
    omega
  refine Finset.mem_image.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hcard⟩,
    Prod.ext rfl (funext fun i ↦ ?_)⟩
  have hi := hb_eq i; dsimp [b] at hi
  rcases hε with rfl | rfl <;> (by_cases his : i ∈ s <;> simp [his] at hi ⊢ <;> omega)

private lemma mem_slicePointed_of_sum {r k : ℕ} (hr : r ≤ k + 2) {d ε : ℤ}
    (hε : ε = -1 ∨ ε = 1)
    {a : Fin r → ℤ} (hs1 : ε * ∑ i : Fin r, a i = (k : ℤ) + 2)
    (hs2 : ∑ i : Fin r, a i ^ 2 = (k : ℤ) + 4) :
    (d, a) ∈ delPezzoPointedSlice r (k + 1) d ε := by
  let b : Fin r → ℤ := fun i ↦ -ε * a i
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hb1 : ∑ i : Fin r, b i = -((k : ℤ) + 2) := by
    rw [show ∑ i : Fin r, b i = -ε * ∑ i : Fin r, a i by
      simp [b, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]]; linear_combination -hs1
  have hb2 : ∑ i : Fin r, b i ^ 2 = (k : ℤ) + 4 := by
    rw [Finset.sum_congr rfl fun i _ ↦ show b i ^ 2 = a i ^ 2 by
      dsimp [b]; linear_combination a i ^ 2 * hε2, hs2]
  obtain ⟨j, hbj_cases, hall_erase⟩ := exists_erase_eq_two_of_sum_eq_two (b := b) (by
    rw [show ∑ i : Fin r, b i * (b i + 1) = (∑ i : Fin r, b i ^ 2) + ∑ i : Fin r, b i by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, hb1, hb2]; omega)
  have hrest_sum : ∑ i ∈ Finset.univ.erase j, b i + b j = -((k : ℤ) + 2) := by
    simpa [Finset.sum_erase_add _ _ (Finset.mem_univ j)] using hb1
  rcases hbj_cases with hbj1 | hbjm2
  · exfalso
    have hlb : -(((Finset.univ.erase j).card : ℤ)) ≤ ∑ i ∈ Finset.univ.erase j, b i := by
      simpa using Finset.sum_le_sum fun i (hi : i ∈ Finset.univ.erase j) ↦
        show (-1 : ℤ) ≤ b i by
        rcases hall_erase i hi with h0 | hm1 <;> omega
    have hce : (Finset.univ.erase j).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have := Nat.succ_le_of_lt (Fin.pos j); omega
  · let s : Finset (Fin r) := insert j (Finset.univ.filter fun i ↦ b i = -1)
    have hjs : j ∈ s := Finset.mem_insert_self j _
    have hb_eq : ∀ i : Fin r,
        b i = (if i ∈ s then -1 else 0) + if i = j then -1 else 0 := fun i ↦ by
      by_cases hij : i = j; · subst hij; simp [hjs, hbjm2]
      · rcases hall_erase i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) with h0 | hm1
        · simp [s, hij, h0]
        · simp [s, hm1, hij]
    have hcard : s.card = k + 1 := by
      have : ∑ i : Fin r, b i = -((s.card : ℤ) + 1) := by
        conv_lhs => arg 2; ext i; rw [hb_eq i]
        rw [Finset.sum_add_distrib]; simp; omega
      omega
    refine Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hcard⟩,
      Finset.mem_image.mpr ⟨j, hjs, Prod.ext rfl (funext fun i ↦ ?_)⟩⟩
    have hi := hb_eq i; dsimp [b] at hi
    rcases hε with rfl | rfl <;>
      (by_cases h1 : i ∈ s <;> by_cases h2 : i = j
       · subst h2; simp [h1] at hi ⊢; omega
       · simp [h1, h2] at hi ⊢; omega
       · subst h2; simp [h1] at hi ⊢; omega
       · simp [h1, h2] at hi ⊢; omega)

private lemma tuple_zero_sum_sq_two {r : ℕ} {b : Fin r → ℤ}
    (hs1 : ∑ i : Fin r, b i = 0) (hs2 : ∑ i : Fin r, b i ^ 2 = 2) :
    ∃ i : Fin r, ∃ j ∈ Finset.univ.erase i, b = Pi.single i 1 - Pi.single j 1 := by
  obtain ⟨i, hbi_cases, hall_erase⟩ := exists_erase_eq_two_of_sum_eq_two (b := b) (by
    rw [show ∑ k : Fin r, b k * (b k + 1) = (∑ k : Fin r, b k ^ 2) + ∑ k : Fin r, b k by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, hs1, hs2]; omega)
  have hrest_sq : ∑ k ∈ Finset.univ.erase i, b k ^ 2 + b i ^ 2 = 2 := by
    simpa [Finset.sum_erase_add _ _ (Finset.mem_univ i)] using hs2
  rcases hbi_cases with hbi1 | hbim2
  · have hrest_sq1 : ∑ k ∈ Finset.univ.erase i, b k ^ 2 = 1 := by rw [hbi1] at hrest_sq; omega
    have hexj : ∃ j ∈ Finset.univ.erase i, b j ^ 2 ≠ 0 := by
      by_contra! hallj0; have := Finset.sum_eq_zero hallj0; omega
    obtain ⟨j, hjmem, hjne0⟩ := hexj
    have hbj : b j = -1 := (hall_erase j hjmem).resolve_left fun h0 ↦ hjne0 (by simp [h0])
    have hrest2 : ∑ k ∈ (Finset.univ.erase i).erase j, b k ^ 2 + b j ^ 2 = 1 := by
      simpa [Finset.sum_erase_add _ _ hjmem] using hrest_sq1
    have hrest2_0 : ∑ k ∈ (Finset.univ.erase i).erase j, b k ^ 2 = 0 := by
      rw [hbj] at hrest2; omega
    have hall0_rest := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (b k)).mp hrest2_0
    refine ⟨i, j, hjmem, funext fun k ↦ ?_⟩
    by_cases hki : k = i; · subst hki; simp [(Finset.mem_erase.mp hjmem).1.symm, hbi1]
    · by_cases hkj : k = j; · subst hkj; simp [hki, hbj]
      · simp [hki, hkj, sq_eq_zero_iff.mp (hall0_rest k
          (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩))]
  · exfalso
    have : 0 ≤ ∑ k ∈ Finset.univ.erase i, b k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg (b k)
    rw [hbim2] at hrest_sq; omega

private lemma pairings_of_mem_sliceSupport {r k : ℕ} {d c ε : ℤ} {v : ℤ × (Fin r → ℤ)}
    (hv : v ∈ delPezzoSupportSlice r k d c ε) :
    v.1 = d ∧
      delPezzoForm r v v = d ^ 2 - (r : ℤ) * c ^ 2 - (k : ℤ) * (2 * c * ε + ε ^ 2) ∧
      delPezzoForm r (delPezzoCanonical r) v = -3 * d - (r : ℤ) * c - (k : ℤ) * ε := by
  rcases Finset.mem_image.mp hv with ⟨s, hs, rfl⟩
  have hsc := (Finset.mem_powersetCard.mp hs).2
  have hterm : ∀ i : Fin r, (c + if i ∈ s then ε else 0) * (c + if i ∈ s then ε else 0) =
      c ^ 2 + if i ∈ s then 2 * c * ε + ε ^ 2 else 0 := fun _ ↦ by split_ifs <;> ring
  exact ⟨rfl, by simp only [delPezzoForm_apply, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_ite_mem,
    Finset.univ_inter, hsc]; ring,
    by simp only [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_ite_mem,
      Finset.univ_inter, hsc]; ring⟩

private lemma pairings_of_mem_slicePointed {r k : ℕ} {d ε : ℤ} {v : ℤ × (Fin r → ℤ)}
    (hv : v ∈ delPezzoPointedSlice r k d ε) :
    v.1 = d ∧ delPezzoForm r v v = d ^ 2 - ((k : ℤ) + 3) * ε ^ 2 ∧
      delPezzoForm r (delPezzoCanonical r) v = -3 * d - ((k : ℤ) + 1) * ε := by
  rcases Finset.mem_biUnion.mp hv with ⟨s, hs, hj_img⟩
  rcases Finset.mem_image.mp hj_img with ⟨j, hjs, rfl⟩
  have hsc := (Finset.mem_powersetCard.mp hs).2
  have hterm : ∀ i : Fin r, ((if i ∈ s then ε else 0) + if i = j then ε else 0) *
      ((if i ∈ s then ε else 0) + if i = j then ε else 0) =
      (if i ∈ s then ε ^ 2 else 0) + if i = j then 3 * ε ^ 2 else 0 := fun i ↦ by
    by_cases hij : i = j; · subst hij; simp [hjs]; ring
    · by_cases his : i ∈ s <;> simp [hij, his]; ring
  exact ⟨rfl, by simp only [delPezzoForm_apply, Finset.sum_congr rfl fun i _ ↦ hterm i,
    Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hsc,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring,
    by simp only [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul,
      Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hsc,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring⟩

private lemma card_union_seven {α : Type*} [DecidableEq α]
    (s₀ s₁ s₂ s₃ s₄ s₅ s₆ : Finset (ℤ × α)) (lo : ℤ)
    (h₀ : ∀ x ∈ s₀, x.1 = lo) (h₁ : ∀ x ∈ s₁, x.1 = lo + 1)
    (h₂ : ∀ x ∈ s₂, x.1 = lo + 2) (h₃ : ∀ x ∈ s₃, x.1 = lo + 3)
    (h₄ : ∀ x ∈ s₄, x.1 = lo + 4) (h₅ : ∀ x ∈ s₅, x.1 = lo + 5)
    (h₆ : ∀ x ∈ s₆, x.1 = lo + 6) :
    (s₀ ∪ s₁ ∪ s₂ ∪ s₃ ∪ s₄ ∪ s₅ ∪ s₆).card =
      s₀.card + s₁.card + s₂.card + s₃.card + s₄.card + s₅.card + s₆.card := by
  have hlt : ∀ {A B : Finset (ℤ × α)} {c : ℤ},
      (∀ x ∈ A, x.1 < c) → (∀ x ∈ B, x.1 = c) →
      (A ∪ B).card = A.card + B.card ∧ ∀ x ∈ A ∪ B, x.1 < c + 1 := fun hA hB ↦
    ⟨Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxA hxB ↦
      (hA x hxA).ne (hB x hxB)), fun x hx ↦ by
      rcases Finset.mem_union.mp hx with h | h
      · have := hA x h; omega
      · have := hB x h; omega⟩
  obtain ⟨c1, u1⟩ := hlt (fun x hx ↦ by have := h₀ x hx; omega) h₁
  obtain ⟨c2, u2⟩ := hlt u1 (fun x hx ↦ by have := h₂ x hx; omega)
  obtain ⟨c3, u3⟩ := hlt u2 (fun x hx ↦ by have := h₃ x hx; omega)
  obtain ⟨c4, u4⟩ := hlt u3 (fun x hx ↦ by have := h₄ x hx; omega)
  obtain ⟨c5, u5⟩ := hlt u4 (fun x hx ↦ by have := h₅ x hx; omega)
  obtain ⟨c6, _⟩ := hlt u5 (fun x hx ↦ by have := h₆ x hx; omega)
  omega

private lemma card_sliceSupport {r k : ℕ} (d c ε : ℤ) (hε : ε ≠ 0) :
    (delPezzoSupportSlice r k d c ε).card = r.choose k := by
  rw [delPezzoSupportSlice, Finset.card_image_of_injective]
  · simp [Finset.card_powersetCard]
  · intro s t hst; ext i
    have h : c + (if i ∈ s then ε else 0) = c + if i ∈ t then ε else 0 :=
      congr_fun (Prod.mk.inj hst).2 i
    by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp [his, hit, hε] at h ⊢

private lemma card_slicePointed {r k : ℕ} (d ε : ℤ) (hε : ε = -1 ∨ ε = 1) :
    (delPezzoPointedSlice r (k + 1) d ε).card = (k + 1) * r.choose (k + 1) := by
  rw [delPezzoPointedSlice, Finset.card_biUnion]
  · have hsub : ∀ s ∈ (Finset.univ : Finset (Fin r)).powersetCard (k + 1),
        (s.image fun j ↦
          (d, fun i ↦ (if i ∈ s then ε else 0) + if i = j then ε else 0)).card =
          k + 1 := fun s hs ↦ by
      rw [Finset.card_image_of_injective _ fun j₁ j₂ hj ↦ ?_,
        (Finset.mem_powersetCard.mp hs).2]
      have h : (if j₁ ∈ s then ε else 0) + (if j₁ = j₁ then ε else 0) =
          (if j₁ ∈ s then ε else 0) + if j₁ = j₂ then ε else 0 :=
        congr_fun (Prod.mk.inj hj).2 j₁
      by_contra hne; rcases hε with rfl | rfl <;> simp [hne] at h
    rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin,
      smul_eq_mul, mul_comm]
  · intro s₁ _ s₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨j₂, hj₂, hv⟩
    apply hne; ext i
    have hi : (if i ∈ s₂ then ε else 0) + (if i = j₂ then ε else 0) =
        (if i ∈ s₁ then ε else 0) + if i = j₁ then ε else 0 :=
      congr_fun (Prod.mk.inj hv).2 i
    constructor <;> intro his <;> by_contra hnot
    · by_cases h1 : i = j₁ <;> by_cases h2 : i = j₂
      · subst h2; exact hnot hj₂
      · subst h1; rcases hε with rfl | rfl <;> simp [hj₁, hnot, h2] at hi
      · subst h2; exact hnot hj₂
      · rcases hε with rfl | rfl <;> simp [his, hnot, h1, h2] at hi
    · by_cases h1 : i = j₁ <;> by_cases h2 : i = j₂
      · subst h1; exact hnot hj₁
      · subst h1; exact hnot hj₁
      · subst h2; rcases hε with rfl | rfl <;> simp [hj₂, hnot, h1] at hi
      · rcases hε with rfl | rfl <;> simp [his, hnot, h1, h2] at hi

private lemma card_sliceGate8 {r : ℕ} (hr : r ≤ 8) (t : Finset (ℤ × (Fin r → ℤ))) :
    (sliceGate8 t).card = r.choose 8 * t.card := by
  rcases lt_or_eq_of_le hr with hlt | rfl
  · simp [sliceGate8, Finset.powersetCard_eq_empty.mpr (by simp [hlt] :
      (Finset.univ : Finset (Fin r)).card < 8), Nat.choose_eq_zero_of_lt hlt]
  · have hp8 : ((Finset.univ : Finset (Fin 8)).powersetCard 8) = {Finset.univ} := by
      ext s; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hs ↦ Finset.eq_univ_of_card s (by simpa using hs),
        fun hs ↦ by subst hs; simp⟩
    simp [sliceGate8, hp8]

private lemma r_eq_eight_of_mem_sliceGate8 {r : ℕ} (hr : r ≤ 8)
    {t : Finset (ℤ × (Fin r → ℤ))}
    {v : ℤ × (Fin r → ℤ)} (hv : v ∈ sliceGate8 t) : r = 8 ∧ v ∈ t := by
  rcases Finset.mem_biUnion.mp hv with ⟨u, hu, hvt⟩
  have h1 := (Finset.mem_powersetCard.mp hu).2
  have h2 := Finset.card_le_univ u; rw [Fintype.card_fin] at h2; exact ⟨by omega, hvt⟩

private lemma mem_sliceGate8_of_eq_eight {r : ℕ} (hr8 : r = 8)
    {t : Finset (ℤ × (Fin r → ℤ))}
    {v : ℤ × (Fin r → ℤ)} (hvt : v ∈ t) : v ∈ sliceGate8 t :=
  Finset.mem_biUnion.mpr ⟨Finset.univ,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hr8]⟩, hvt⟩

/-- Degree-$0$ $(-1)$-classes: the $r$ exceptional generators $E_{r, i} = (0, \mathbf{e}_i)$. -/
def delPezzoMinusOneSliceZero (r : ℕ) : Finset (ℤ × (Fin r → ℤ)) :=
  (Finset.univ : Finset (Fin r)).image fun i ↦ delPezzoExceptional r i

/-- Degree-$1$ $(-1)$-classes: the $\binom{r}{2}$ line transforms $H_r - E_{r, i} - E_{r, j}$. -/
def delPezzoMinusOneSliceOne (r : ℕ) : Finset (ℤ × (Fin r → ℤ)) :=
  delPezzoSupportSlice r 2 1 0 (-1)

/-- Degree-$2$ $(-1)$-classes: the $\binom{r}{5}$ conic transforms through $5$ points. -/
def delPezzoMinusOneSliceTwo (r : ℕ) : Finset (ℤ × (Fin r → ℤ)) :=
  delPezzoSupportSlice r 5 2 0 (-1)

/-- Explicit finite set of Castelnuovo $(-1)$-classes in $\mathbb{I}_{1, r}$ for $0 \le r \le 8$. -/
def delPezzoMinusOneFinset (r : ℕ) : Finset (ℤ × (Fin r → ℤ)) :=
  delPezzoMinusOneSliceZero r ∪ delPezzoMinusOneSliceOne r ∪ delPezzoMinusOneSliceTwo r ∪
    delPezzoPointedSlice r 7 3 (-1) ∪
    (((Finset.univ : Finset (Fin r)).powersetCard 8).biUnion fun _ ↦
      delPezzoSupportSlice r 3 4 (-1) (-1)) ∪
    (((Finset.univ : Finset (Fin r)).powersetCard 8).biUnion fun _ ↦
      delPezzoSupportSlice r 6 5 (-1) (-1)) ∪
    (((Finset.univ : Finset (Fin r)).powersetCard 8).biUnion fun _ ↦
      delPezzoSupportSlice r 1 6 (-2) (-1))

/-- Definitional unfolding of `delPezzoMinusOneFinset r` into its seven degree slices. -/
theorem delPezzoMinusOneFinset_def (r : ℕ) :
    delPezzoMinusOneFinset r =
      delPezzoMinusOneSliceZero r ∪ delPezzoMinusOneSliceOne r ∪ delPezzoMinusOneSliceTwo r ∪
        delPezzoPointedSlice r 7 3 (-1) ∪
        (((Finset.univ : Finset (Fin r)).powersetCard 8).biUnion fun _ ↦
          delPezzoSupportSlice r 3 4 (-1) (-1)) ∪
        (((Finset.univ : Finset (Fin r)).powersetCard 8).biUnion fun _ ↦
          delPezzoSupportSlice r 6 5 (-1) (-1)) ∪
        (((Finset.univ : Finset (Fin r)).powersetCard 8).biUnion fun _ ↦
          delPezzoSupportSlice r 1 6 (-2) (-1)) := rfl

/-- For $0 \le r \le 8$, `(delPezzoMinusOneFinset r : Set _)` equals `delPezzoMinusOneSet r`. -/
@[simp, grind =] theorem coe_delPezzoMinusOneFinset {r : ℕ} (hr : r ≤ 8) :
    (delPezzoMinusOneFinset r : Set (ℤ × (Fin r → ℤ))) = delPezzoMinusOneSet r := by
  ext v; simp only [Finset.mem_coe, mem_delPezzoMinusOneSet_iff,
    show delPezzoMinusOneFinset r =
      delPezzoMinusOneSliceZero r ∪ delPezzoSupportSlice r 2 1 0 (-1) ∪
        delPezzoSupportSlice r 5 2 0 (-1) ∪ delPezzoPointedSlice r 7 3 (-1) ∪
        sliceGate8 (delPezzoSupportSlice r 3 4 (-1) (-1)) ∪
        sliceGate8 (delPezzoSupportSlice r 6 5 (-1) (-1)) ∪
        sliceGate8 (delPezzoSupportSlice r 1 6 (-2) (-1)) from rfl, Finset.mem_union]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6)
    · rcases Finset.mem_image.mp h0 with ⟨i, _, rfl⟩; exact isDelPezzoMinusOne_exceptional r i
    · obtain ⟨_, hs, hc⟩ := pairings_of_mem_sliceSupport h1; exact ⟨by omega, by omega⟩
    · obtain ⟨_, hs, hc⟩ := pairings_of_mem_sliceSupport h2; exact ⟨by omega, by omega⟩
    · obtain ⟨_, hs, hc⟩ := pairings_of_mem_slicePointed h3; exact ⟨by omega, by omega⟩
    · obtain ⟨hr8, hs⟩ := r_eq_eight_of_mem_sliceGate8 hr h4
      obtain ⟨_, h1, h2⟩ := pairings_of_mem_sliceSupport hs; exact ⟨by omega, by omega⟩
    · obtain ⟨hr8, hs⟩ := r_eq_eight_of_mem_sliceGate8 hr h5
      obtain ⟨_, h1, h2⟩ := pairings_of_mem_sliceSupport hs; exact ⟨by omega, by omega⟩
    · obtain ⟨hr8, hs⟩ := r_eq_eight_of_mem_sliceGate8 hr h6
      obtain ⟨_, h1, h2⟩ := pairings_of_mem_sliceSupport hs; exact ⟨by omega, by omega⟩
  · rcases v with ⟨d, a⟩
    obtain ⟨hd0, hd6⟩ := degree_bounds_of_isDelPezzoMinusOne hr hv
    obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne hv
    have hq := quadratic_le_zero_of_isDelPezzoMinusOne hv
    interval_cases d
    · left; left; left; left; left; left
      rcases Finset.mem_image.mp (mem_sliceSupport_of_sum (k := 1) (d := 0) (c := 0) (ε := 1)
        (Or.inr rfl) (a := a) (by omega) (by omega)) with ⟨s, hs, hv_eq⟩
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hs).2
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Prod.ext rfl (funext fun x ↦ ?_)⟩
      have hx := congr_fun (Prod.mk.inj hv_eq).2 x
      by_cases hxi : x = i <;> simp [hxi] at hx ⊢ <;> omega
    · left; left; left; left; left; right
      simpa using mem_sliceSupport_of_sum (k := 2) (d := 1) (c := 0) (ε := -1) (Or.inl rfl)
        (a := a) (by omega) (by omega)
    · left; left; left; left; right
      simpa using mem_sliceSupport_of_sum (k := 5) (d := 2) (c := 0) (ε := -1) (Or.inl rfl)
        (a := a) (by omega) (by omega)
    · left; left; left; right
      exact mem_slicePointed_of_sum (k := 6) hr (Or.inl rfl) (by omega) (by omega)
    · left; left; right; have hr8 : r = 8 := by omega
      exact mem_sliceGate8_of_eq_eight hr8 (mem_sliceSupport_of_sum (k := 3) (d := 4) (c := 1)
        (ε := -1) (Or.inl rfl) (by omega) (by omega))
    · left; right; have hr8 : r = 8 := by omega
      exact mem_sliceGate8_of_eq_eight hr8 (mem_sliceSupport_of_sum (k := 6) (d := 5) (c := 1)
        (ε := -1) (Or.inl rfl) (by omega) (by omega))
    · right; have hr8 : r = 8 := by omega
      exact mem_sliceGate8_of_eq_eight hr8 (mem_sliceSupport_of_sum (k := 1) (d := 6) (c := 2)
        (ε := -1) (Or.inl rfl) (by omega) (by omega))

/-- For $0 \le r \le 8$, membership in `delPezzoMinusOneFinset r` characterizes
`IsDelPezzoMinusOne r`. -/
@[simp, grind =] theorem mem_delPezzoMinusOneFinset_iff {r : ℕ} (hr : r ≤ 8)
    {v : ℤ × (Fin r → ℤ)} : v ∈ delPezzoMinusOneFinset r ↔ IsDelPezzoMinusOne r v := by
  rw [← Finset.mem_coe, coe_delPezzoMinusOneFinset hr, mem_delPezzoMinusOneSet_iff]

/-- For $0 \le r \le 8$, the set $\mathcal{E}(r)$ of Castelnuovo $(-1)$-classes is finite. -/
theorem finite_delPezzoMinusOneSet {r : ℕ} (hr : r ≤ 8) : (delPezzoMinusOneSet r).Finite := by
  rw [← coe_delPezzoMinusOneFinset hr]; exact Finset.finite_toSet _

private lemma card_sliceZero (r : ℕ) : (delPezzoMinusOneSliceZero r).card = r := by
  rw [delPezzoMinusOneSliceZero, Finset.card_image_of_injective _ fun i j hij ↦ by
    have h := congr_fun (Prod.mk.inj hij).2 i; by_contra hne; simp [hne] at h, Finset.card_fin]

/-- At $r = 6$, `delPezzoMinusOneFinset 6` splits into $6 + 15 + 6$ classes. -/
theorem delPezzoMinusOneFinset_six_decomp :
    delPezzoMinusOneFinset 6 =
      delPezzoMinusOneSliceZero 6 ∪ delPezzoMinusOneSliceOne 6 ∪ delPezzoMinusOneSliceTwo 6 ∧
    (delPezzoMinusOneSliceZero 6).card = 6 ∧
    (delPezzoMinusOneSliceOne 6).card = 15 ∧
    (delPezzoMinusOneSliceTwo 6).card = 6 := by
  have hp7 : ((Finset.univ : Finset (Fin 6)).powersetCard 7) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  have hp8 : ((Finset.univ : Finset (Fin 6)).powersetCard 8) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  exact ⟨by simp [delPezzoMinusOneFinset_def, delPezzoPointedSlice, hp7, hp8], card_sliceZero 6,
    by decide, by decide⟩

/-- Closed-form cardinality of `delPezzoMinusOneFinset r` for $0 \le r \le 8$. -/
theorem card_delPezzoMinusOneFinset {r : ℕ} (hr : r ≤ 8) :
    (delPezzoMinusOneFinset r).card =
      r + r.choose 2 + r.choose 5 + 7 * r.choose 7 +
        r.choose 8 * (r.choose 3 + r.choose 6 + r) := by
  change (delPezzoMinusOneSliceZero r ∪ delPezzoSupportSlice r 2 1 0 (-1) ∪
    delPezzoSupportSlice r 5 2 0 (-1) ∪ delPezzoPointedSlice r 7 3 (-1) ∪
    sliceGate8 (delPezzoSupportSlice r 3 4 (-1) (-1)) ∪
    sliceGate8 (delPezzoSupportSlice r 6 5 (-1) (-1)) ∪
    sliceGate8 (delPezzoSupportSlice r 1 6 (-2) (-1))).card = _
  rw [card_union_seven _ _ _ _ _ _ _ 0
    (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩; rfl)
    (fun _ h ↦ by simpa using (pairings_of_mem_sliceSupport h).1)
    (fun _ h ↦ by simpa using (pairings_of_mem_sliceSupport h).1)
    (fun _ h ↦ by simpa using (pairings_of_mem_slicePointed h).1)
    (fun _ hx ↦ by
      simpa using (pairings_of_mem_sliceSupport (r_eq_eight_of_mem_sliceGate8 hr hx).2).1)
    (fun _ hx ↦ by
      simpa using (pairings_of_mem_sliceSupport (r_eq_eight_of_mem_sliceGate8 hr hx).2).1)
    (fun _ hx ↦ by
      simpa using (pairings_of_mem_sliceSupport (r_eq_eight_of_mem_sliceGate8 hr hx).2).1),
    card_sliceZero, card_sliceSupport _ _ _ (by decide), card_sliceSupport _ _ _ (by decide),
    card_slicePointed 3 (-1) (Or.inl rfl), card_sliceGate8 hr, card_sliceGate8 hr,
    card_sliceGate8 hr, card_sliceSupport _ _ _ (by decide), card_sliceSupport _ _ _ (by decide),
    card_sliceSupport _ _ _ (by decide), Nat.choose_one_right]; ring

/-- Exact `Set.ncard` formula for $\mathcal{E}(r)$ across $0 \le r \le 8$. -/
theorem ncard_delPezzoMinusOneSet_eq {r : ℕ} (hr : r ≤ 8) :
    (delPezzoMinusOneSet r).ncard =
      r + r.choose 2 + r.choose 5 + 7 * r.choose 7 +
        r.choose 8 * (r.choose 3 + r.choose 6 + r) := by
  rw [← coe_delPezzoMinusOneFinset hr, Set.ncard_coe_finset, card_delPezzoMinusOneFinset hr]

/-- Exact $(-1)$-curve counts $0, 1, 3, 6, 10, 16, 27, 56, 240$ for $r = 0, \dots, 8$. -/
theorem ncard_delPezzoMinusOneSet_table :
    (delPezzoMinusOneSet 0).ncard = 0 ∧ (delPezzoMinusOneSet 1).ncard = 1 ∧
    (delPezzoMinusOneSet 2).ncard = 3 ∧ (delPezzoMinusOneSet 3).ncard = 6 ∧
    (delPezzoMinusOneSet 4).ncard = 10 ∧ (delPezzoMinusOneSet 5).ncard = 16 ∧
    (delPezzoMinusOneSet 6).ncard = 27 ∧ (delPezzoMinusOneSet 7).ncard = 56 ∧
    (delPezzoMinusOneSet 8).ncard = 240 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ncard_delPezzoMinusOneSet_eq (by decide)]; decide)

/-- Explicit finite set of primitive ADE $(-2)$-roots in $K_r^\perp \subseteq \mathbb{I}_{1, r}$. -/
def delPezzoRootFinset (r : ℕ) : Finset (ℤ × (Fin r → ℤ)) :=
  delPezzoPointedSlice r 8 (-3) 1 ∪ delPezzoSupportSlice r 6 (-2) 0 1 ∪
    delPezzoSupportSlice r 3 (-1) 0 1 ∪
    ((Finset.univ : Finset (Fin r)).biUnion fun i ↦
      (Finset.univ.erase i).image fun j ↦ (0, Pi.single i 1 - Pi.single j 1)) ∪
    delPezzoSupportSlice r 3 1 0 (-1) ∪ delPezzoSupportSlice r 6 2 0 (-1) ∪
    delPezzoPointedSlice r 8 3 (-1)

/-- Definitional unfolding of `delPezzoRootFinset r` into its seven degree slices. -/
theorem delPezzoRootFinset_def (r : ℕ) :
    delPezzoRootFinset r =
      delPezzoPointedSlice r 8 (-3) 1 ∪ delPezzoSupportSlice r 6 (-2) 0 1 ∪
        delPezzoSupportSlice r 3 (-1) 0 1 ∪
        ((Finset.univ : Finset (Fin r)).biUnion fun i ↦
          (Finset.univ.erase i).image fun j ↦ (0, Pi.single i 1 - Pi.single j 1)) ∪
        delPezzoSupportSlice r 3 1 0 (-1) ∪ delPezzoSupportSlice r 6 2 0 (-1) ∪
        delPezzoPointedSlice r 8 3 (-1) := rfl

/-- For $0 \le r \le 8$, `(delPezzoRootFinset r : Set _)` coincides with `delPezzoRootSet r`. -/
@[simp, grind =] theorem coe_delPezzoRootFinset {r : ℕ} (hr : r ≤ 8) :
    (delPezzoRootFinset r : Set (ℤ × (Fin r → ℤ))) = delPezzoRootSet r := by
  ext α; simp only [Finset.mem_coe, mem_delPezzoRootSet_iff, delPezzoRootFinset_def,
    Finset.mem_union]
  refine ⟨?_, fun hα ↦ ?_⟩
  · rintro ((((((hm3 | hm2) | hm1) | h0) | hp1) | hp2) | hp3)
    · obtain ⟨_, h1, h2⟩ := pairings_of_mem_slicePointed hm3; exact ⟨by omega, by omega⟩
    · obtain ⟨_, h1, h2⟩ := pairings_of_mem_sliceSupport hm2; exact ⟨by omega, by omega⟩
    · obtain ⟨_, h1, h2⟩ := pairings_of_mem_sliceSupport hm1; exact ⟨by omega, by omega⟩
    · rcases Finset.mem_biUnion.mp h0 with ⟨i, _, hj_img⟩
      rcases Finset.mem_image.mp hj_img with ⟨j, hjmem, rfl⟩
      have hij : i ≠ j := (Finset.mem_erase.mp hjmem).1.symm
      have hsq : ∑ x : Fin r, (Pi.single i (1 : ℤ) - Pi.single j 1 : Fin r → ℤ) x *
          (Pi.single i (1 : ℤ) - Pi.single j 1 : Fin r → ℤ) x = 2 := by
        rw [Finset.sum_congr rfl fun x _ ↦ show
          (Pi.single i (1 : ℤ) - Pi.single j 1 : Fin r → ℤ) x *
            (Pi.single i (1 : ℤ) - Pi.single j 1 : Fin r → ℤ) x =
            (if x = i then 1 else 0) + if x = j then 1 else 0 by
            by_cases hxi : x = i; · subst hxi; simp [hij]
            · by_cases hxj : x = j; · subst hxj; simp [hxi]
              · simp [hxi, hxj], Finset.sum_add_distrib]; simp
      have hlin : ∑ x : Fin r, (Pi.single i (1 : ℤ) - Pi.single j 1 : Fin r → ℤ) x = 0 := by
        simp [Finset.sum_sub_distrib]
      rw [isDelPezzoRoot_iff, delPezzoForm_apply, delPezzoForm_apply]
      simp only [delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul]
      rw [hsq, hlin]; decide
    · obtain ⟨_, h1, h2⟩ := pairings_of_mem_sliceSupport hp1; exact ⟨by omega, by omega⟩
    · obtain ⟨_, h1, h2⟩ := pairings_of_mem_sliceSupport hp2; exact ⟨by omega, by omega⟩
    · obtain ⟨_, h1, h2⟩ := pairings_of_mem_slicePointed hp3; exact ⟨by omega, by omega⟩
  · rcases α with ⟨d, a⟩
    obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp (abs_degree_le_three_of_isDelPezzoRoot hr hα)
    obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoRoot hα
    interval_cases d
    · left; left; left; left; left; left
      exact mem_slicePointed_of_sum (k := 7) (by omega) (Or.inr rfl) (by omega) (by omega)
    · left; left; left; left; left; right
      simpa using mem_sliceSupport_of_sum (k := 6) (d := -2) (c := 0) (ε := 1) (Or.inr rfl)
        (a := a) (by omega) (by omega)
    · left; left; left; left; right
      simpa using mem_sliceSupport_of_sum (k := 3) (d := -1) (c := 0) (ε := 1) (Or.inr rfl)
        (a := a) (by omega) (by omega)
    · left; left; left; right
      obtain ⟨i, j, hjmem, ha⟩ := tuple_zero_sum_sq_two (b := a) (by omega) (by omega)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image.mpr ⟨j, hjmem, by rw [ha]⟩⟩
    · left; left; right
      simpa using mem_sliceSupport_of_sum (k := 3) (d := 1) (c := 0) (ε := -1) (Or.inl rfl)
        (a := a) (by omega) (by omega)
    · left; right
      simpa using mem_sliceSupport_of_sum (k := 6) (d := 2) (c := 0) (ε := -1) (Or.inl rfl)
        (a := a) (by omega) (by omega)
    · right
      exact mem_slicePointed_of_sum (k := 7) (by omega) (Or.inl rfl) (by omega) (by omega)

/-- For $0 \le r \le 8$, membership in `delPezzoRootFinset r` characterizes `IsDelPezzoRoot r`. -/
@[simp, grind =] theorem mem_delPezzoRootFinset_iff {r : ℕ} (hr : r ≤ 8)
    {α : ℤ × (Fin r → ℤ)} : α ∈ delPezzoRootFinset r ↔ IsDelPezzoRoot r α := by
  rw [← Finset.mem_coe, coe_delPezzoRootFinset hr, mem_delPezzoRootSet_iff]

/-- For $0 \le r \le 8$, the set $\Phi(r)$ of primitive $(-2)$-roots is finite. -/
theorem finite_delPezzoRootSet {r : ℕ} (hr : r ≤ 8) : (delPezzoRootSet r).Finite := by
  rw [← coe_delPezzoRootFinset hr]; exact Finset.finite_toSet _

/-- Closed-form cardinality of `delPezzoRootFinset r` for all $r$. -/
theorem card_delPezzoRootFinset (r : ℕ) :
    (delPezzoRootFinset r).card =
      r * (r - 1) + 2 * r.choose 3 + 2 * r.choose 6 + 16 * r.choose 8 := by
  rw [delPezzoRootFinset_def, card_union_seven _ _ _ _ _ _ _ (-3)
    (fun _ h ↦ (pairings_of_mem_slicePointed h).1)
    (fun _ h ↦ by have := (pairings_of_mem_sliceSupport h).1; omega)
    (fun _ h ↦ by have := (pairings_of_mem_sliceSupport h).1; omega)
    (fun x hx ↦ by
      rcases Finset.mem_biUnion.mp hx with ⟨_, _, h⟩
      rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simp)
    (fun _ h ↦ by have := (pairings_of_mem_sliceSupport h).1; omega)
    (fun _ h ↦ by have := (pairings_of_mem_sliceSupport h).1; omega)
    (fun _ h ↦ by have := (pairings_of_mem_slicePointed h).1; omega)]
  have hc0 : ((Finset.univ : Finset (Fin r)).biUnion fun i ↦
      (Finset.univ.erase i).image fun j ↦
        ((0 : ℤ), (Pi.single i 1 - Pi.single j 1 : Fin r → ℤ))).card = r * (r - 1) := by
    rw [Finset.card_biUnion]
    · have hsub : ∀ i ∈ (Finset.univ : Finset (Fin r)),
          ((Finset.univ.erase i).image fun j ↦
            ((0 : ℤ), (Pi.single i 1 - Pi.single j 1 : Fin r → ℤ))).card =
              r - 1 := fun i _ ↦ by
        rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin]; intro j₁ hj₁ j₂ _ hj
        have h := congr_fun (Prod.mk.inj hj).2 j₁
        by_contra hne; simp [(Finset.mem_erase.mp hj₁).1, hne] at h
      rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    · intro i₁ _ i₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro v hv₁ hv₂
      rcases Finset.mem_image.mp hv₁ with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨j₂, _, hv⟩
      have h := congr_fun (Prod.mk.inj hv).2 i₁
      have hij₁ : i₁ ≠ j₁ := (Finset.mem_erase.mp hj₁).1.symm
      by_cases hij₂ : i₁ = j₂; · subst hij₂; simp [hij₁, hne] at h
      · simp [hij₁, hne, hij₂] at h
  rw [card_slicePointed (k := 7) (-3) 1 (Or.inr rfl),
    card_slicePointed (k := 7) 3 (-1) (Or.inl rfl),
    card_sliceSupport _ _ _ (by decide), card_sliceSupport _ _ _ (by decide),
    card_sliceSupport _ _ _ (by decide), card_sliceSupport _ _ _ (by decide), hc0]; ring

/-- Exact `Set.ncard` formula for $\Phi(r)$ across $0 \le r \le 8$. -/
theorem ncard_delPezzoRootSet_eq {r : ℕ} (hr : r ≤ 8) :
    (delPezzoRootSet r).ncard =
      r * (r - 1) + 2 * r.choose 3 + 2 * r.choose 6 + 16 * r.choose 8 := by
  rw [← coe_delPezzoRootFinset hr, Set.ncard_coe_finset, card_delPezzoRootFinset r]

/-- Exact ADE $(-2)$-root counts $0, 0, 2, 8, 20, 40, 72, 126, 240$ for $r = 0, \dots, 8$. -/
theorem ncard_delPezzoRootSet_table :
    (delPezzoRootSet 0).ncard = 0 ∧ (delPezzoRootSet 1).ncard = 0 ∧
    (delPezzoRootSet 2).ncard = 2 ∧ (delPezzoRootSet 3).ncard = 8 ∧
    (delPezzoRootSet 4).ncard = 20 ∧ (delPezzoRootSet 5).ncard = 40 ∧
    (delPezzoRootSet 6).ncard = 72 ∧ (delPezzoRootSet 7).ncard = 126 ∧
    (delPezzoRootSet 8).ncard = 240 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [ncard_delPezzoRootSet_eq (by decide)]; decide)

end ClassificationAndCounts

section SchlafliAndEichler

/-- Any two distinct $(-1)$-classes $u \ne v$ in $\mathcal{E}(6)$ satisfy
$B_6(u, v) = 0 \lor B_6(u, v) = 1$. -/
theorem delPezzoForm_eq_zero_or_one_of_mem_delPezzoMinusOneSet_six
    {u v : ℤ × (Fin 6 → ℤ)} (hu : u ∈ delPezzoMinusOneSet 6)
    (hv : v ∈ delPezzoMinusOneSet 6)
    (hne : u ≠ v) : delPezzoForm 6 u v = 0 ∨ delPezzoForm 6 u v = 1 := by
  rw [mem_delPezzoMinusOneSet_iff, isDelPezzoMinusOne_iff] at hu hv
  have hdiff_orth : u - v ∈ (delPezzoForm 6).orthogonal (ℤ ∙ delPezzoCanonical 6) := by
    rw [mem_orthogonal_span_canonical_iff, map_sub, hu.2, hv.2, sub_self]
  have hdiff_norm := delPezzoForm_self_le_neg_two_of_mem_orthogonal (by decide) hdiff_orth
    (sub_ne_zero.mpr hne)
  have hsymm := delPezzoForm_comm 6 v u
  have hexp_diff : delPezzoForm 6 (u - v) (u - v) = -2 - 2 * delPezzoForm 6 u v := by
    simp only [map_sub, LinearMap.sub_apply, hu.1, hv.1, hsymm]; ring
  let w : ℤ × (Fin 6 → ℤ) := (3 : ℤ) • (u + v) + (2 : ℤ) • delPezzoCanonical 6
  have hw_orth : w ∈ (delPezzoForm 6).orthogonal (ℤ ∙ delPezzoCanonical 6) := by
    rw [mem_orthogonal_span_canonical_iff]
    simp only [w, map_add, map_smul, hu.2, hv.2, delPezzoForm_canonical_self, smul_eq_mul]; norm_num
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have h0 : (w.2 (0 : Fin 6) : ℤ) = 0 := congr_fun (congrArg Prod.snd hw0) 0
    simp only [w, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      delPezzoCanonical_snd_apply, smul_eq_mul] at h0; omega
  have hw_norm := delPezzoForm_self_le_neg_two_of_mem_orthogonal (by decide) hw_orth hw_ne
  have hcan_u : delPezzoForm 6 u (delPezzoCanonical 6) = -1 := by rw [delPezzoForm_comm]; exact hu.2
  have hcan_v : delPezzoForm 6 v (delPezzoCanonical 6) = -1 := by rw [delPezzoForm_comm]; exact hv.2
  have hexp_w : delPezzoForm 6 w w = 18 * delPezzoForm 6 u v - 30 := by
    simp only [w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hu.1, hv.1, hu.2,
      hv.2, hcan_u, hcan_v, hsymm, delPezzoForm_canonical_self, smul_eq_mul]; ring
  omega

/-- The sum of the $27$ $(-1)$-classes in `delPezzoMinusOneFinset 6` equals $-9 K_6$. -/
theorem sum_delPezzoMinusOneFinset_six :
    ∑ v ∈ delPezzoMinusOneFinset 6, v = -(9 : ℤ) • delPezzoCanonical 6 := by
  rw [delPezzoMinusOneFinset_six_decomp.1]
  have hd01 : Disjoint (delPezzoMinusOneSliceZero 6) (delPezzoMinusOneSliceOne 6) := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    rcases Finset.mem_image.mp hx0 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx1 with ⟨_, _, h⟩; have hf := congrArg Prod.fst h; simp at hf
  have hd012 : Disjoint (delPezzoMinusOneSliceZero 6 ∪ delPezzoMinusOneSliceOne 6)
      (delPezzoMinusOneSliceTwo 6) := by
    rw [Finset.disjoint_left]; intro x hx01 hx2
    rcases Finset.mem_image.mp hx2 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp hx01 with hx0 | hx1 <;>
      rcases Finset.mem_image.mp ‹_› with ⟨_, _, h⟩ <;>
        (have hf := congrArg Prod.fst h; simp at hf)
  rw [Finset.sum_union hd012, Finset.sum_union hd01]
  have hs0 : (∑ v ∈ delPezzoMinusOneSliceZero 6, v).1 = 0 ∧
      ∀ k : Fin 6, (∑ v ∈ delPezzoMinusOneSliceZero 6, v).2 k = 1 := by decide
  have hs1 : (∑ v ∈ delPezzoMinusOneSliceOne 6, v).1 = 15 ∧
      ∀ k : Fin 6, (∑ v ∈ delPezzoMinusOneSliceOne 6, v).2 k = -5 := by decide
  have hs2 : (∑ v ∈ delPezzoMinusOneSliceTwo 6, v).1 = 12 ∧
      ∀ k : Fin 6, (∑ v ∈ delPezzoMinusOneSliceTwo 6, v).2 k = -5 := by decide
  ext; · simp [hs0.1, hs1.1, hs2.1]
  · rename_i k; simp [hs0.2 k, hs1.2 k, hs2.2 k]

/-- `Fintype` instance on `delPezzoMinusOneSet 6` induced by `delPezzoMinusOneFinset 6`. -/
noncomputable instance instFintypeDelPezzoMinusOneSetSix : Fintype (delPezzoMinusOneSet 6) :=
  Fintype.ofFinset (delPezzoMinusOneFinset 6) fun _ ↦
    (mem_delPezzoMinusOneFinset_iff (by decide)).trans mem_delPezzoMinusOneSet_iff.symm

/-- Local finiteness of the Schläfli incidence graph `delPezzoIncidenceGraph 6`. -/
noncomputable instance instLocallyFiniteDelPezzoIncidenceGraphSix :
    (delPezzoIncidenceGraph 6).LocallyFinite := fun _ ↦ Fintype.ofFinite _

/-- The vertex set `delPezzoMinusOneSet 6` of the Schläfli graph has exact cardinality $27$. -/
theorem card_delPezzoMinusOneSet_six : Fintype.card (delPezzoMinusOneSet 6) = 27 := by
  rw [Fintype.card_ofFinset, card_delPezzoMinusOneFinset (by decide)]; decide

/-- The Schläfli incidence graph $\Gamma_6$ on the $27$ lines of a smooth cubic surface is
regular of degree $10$. -/
theorem isRegularOfDegree_delPezzoIncidenceGraph_six :
    (delPezzoIncidenceGraph 6).IsRegularOfDegree 10 := by
  intro u; classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hu_mem : u.val ∈ delPezzoMinusOneFinset 6 :=
    (mem_delPezzoMinusOneFinset_iff (by decide)).mpr u.property
  let S := ((delPezzoMinusOneFinset 6).erase u.val).filter fun v ↦ 0 < delPezzoForm 6 u.val v
  have hbij : ((delPezzoIncidenceGraph 6).neighborFinset u).card = S.card := by
    refine Finset.card_bij (fun (v : delPezzoMinusOneSet 6) _ ↦ v.val) (fun v hv ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset, delPezzoIncidenceGraph_adj] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨Subtype.coe_ne_coe.mpr hv.1.symm,
          (mem_delPezzoMinusOneFinset_iff (by decide)).mpr v.property⟩, hv.2⟩
    · rcases Finset.mem_filter.mp hx with ⟨hx_er, hx_pos⟩
      rcases Finset.mem_erase.mp hx_er with ⟨hx_ne, hx_mem⟩
      refine ⟨⟨x, (mem_delPezzoMinusOneFinset_iff (by decide)).mp hx_mem⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, delPezzoIncidenceGraph_adj]
      exact ⟨fun h ↦ hx_ne (congrArg Subtype.val h).symm, hx_pos⟩
  rw [hbij]
  have htot : ∑ v ∈ (delPezzoMinusOneFinset 6).erase u.val, delPezzoForm 6 u.val v +
      delPezzoForm 6 u.val u.val = delPezzoForm 6 u.val (∑ v ∈ delPezzoMinusOneFinset 6, v) := by
    rw [map_sum, ← Finset.sum_erase_add _ _ hu_mem]
  have hu_can : delPezzoForm 6 u.val (delPezzoCanonical 6) = -1 := by
    rw [delPezzoForm_comm]; exact u.property.2
  rw [sum_delPezzoMinusOneFinset_six, map_smul, hu_can, u.property.1, smul_eq_mul] at htot
  have hsum_card : ∑ v ∈ (delPezzoMinusOneFinset 6).erase u.val, delPezzoForm 6 u.val v =
      (S.card : ℤ) := by
    rw [Finset.sum_congr rfl fun v hv ↦ show delPezzoForm 6 u.val v =
        if 0 < delPezzoForm 6 u.val v then 1 else 0 by
      rcases Finset.mem_erase.mp hv with ⟨hv_ne, hv_mem⟩
      rcases delPezzoForm_eq_zero_or_one_of_mem_delPezzoMinusOneSet_six u.property
        ((mem_delPezzoMinusOneFinset_iff (by decide)).mp hv_mem) hv_ne.symm with h0 | h1 <;>
        simp [*], ← Finset.sum_filter]; simp [S]
  omega

/-- Eichler transvection family $w_m := E_{9, 0} + m(E_{9, 0} - E_{9, 8}) - (m^2 + m) K_9$
in $\mathbb{I}_{1, 9}$ ($m \in \mathbb{Z}$). -/
def eichlerMinusOneNine (m : ℤ) : ℤ × (Fin 9 → ℤ) :=
  delPezzoExceptional 9 0 + m • (delPezzoExceptional 9 0 - delPezzoExceptional 9 8) -
    (m ^ 2 + m) • delPezzoCanonical 9

/-- Definitional unfolding of `eichlerMinusOneNine m`. -/
theorem eichlerMinusOneNine_def (m : ℤ) :
    eichlerMinusOneNine m =
      delPezzoExceptional 9 0 + m • (delPezzoExceptional 9 0 - delPezzoExceptional 9 8) -
        (m ^ 2 + m) • delPezzoCanonical 9 := rfl

/-- The degree coordinate of `eichlerMinusOneNine m` equals $3(m^2 + m)$. -/
@[simp, grind =] theorem eichlerMinusOneNine_fst (m : ℤ) :
    (eichlerMinusOneNine m).1 = 3 * (m ^ 2 + m) := by
  simp only [eichlerMinusOneNine_def, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
    delPezzoExceptional_fst, delPezzoCanonical_fst, smul_eq_mul]; ring

/-- Every Eichler vector $w_m$ is a Castelnuovo $(-1)$-class in $\mathcal{E}(9)$. -/
theorem isDelPezzoMinusOne_eichlerMinusOneNine (m : ℤ) :
    IsDelPezzoMinusOne 9 (eichlerMinusOneNine m) := by
  let e₀ := delPezzoExceptional 9 0
  let δ := delPezzoExceptional 9 0 - delPezzoExceptional 9 8
  let K := delPezzoCanonical 9
  have he₀ : delPezzoForm 9 e₀ e₀ = -1 := (isDelPezzoMinusOne_exceptional 9 0).1
  have hδ : delPezzoForm 9 δ δ = -2 := by
    simp only [δ, map_sub, LinearMap.sub_apply, delPezzoForm_exceptional_exceptional]; decide
  have he₀δ : delPezzoForm 9 e₀ δ = -1 := by
    simp only [e₀, δ, map_sub, delPezzoForm_exceptional_exceptional]; decide
  have hδe₀ : delPezzoForm 9 δ e₀ = -1 := by rw [delPezzoForm_comm]; exact he₀δ
  have hK : delPezzoForm 9 K K = 0 := by rw [delPezzoForm_canonical_self]; norm_num
  have hKe₀ : delPezzoForm 9 K e₀ = -1 := (isDelPezzoMinusOne_exceptional 9 0).2
  have he₀K : delPezzoForm 9 e₀ K = -1 := by rw [delPezzoForm_comm]; exact hKe₀
  have hKδ : delPezzoForm 9 K δ = 0 := by
    simp only [K, δ, map_sub, (isDelPezzoMinusOne_exceptional 9 0).2,
      (isDelPezzoMinusOne_exceptional 9 8).2]; ring
  have hδK : delPezzoForm 9 δ K = 0 := by rw [delPezzoForm_comm]; exact hKδ
  change delPezzoForm 9 (e₀ + m • δ - (m ^ 2 + m) • K)
      (e₀ + m • δ - (m ^ 2 + m) • K) = -1 ∧
    delPezzoForm 9 K (e₀ + m • δ - (m ^ 2 + m) • K) = -1
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, he₀, hδ, he₀δ, hδe₀, hK, hKe₀, he₀K, hKδ, hδK, smul_eq_mul]
  exact ⟨by ring, by ring⟩

/-- The Eichler family `eichlerMinusOneNine : ℤ → ℤ × (Fin 9 → ℤ)` is injective. -/
theorem injective_eichlerMinusOneNine : Function.Injective eichlerMinusOneNine := by
  intro m₁ m₂ hm
  have hdiff : ∀ m : ℤ,
      (eichlerMinusOneNine m).2 1 - (eichlerMinusOneNine m).2 8 = m := fun m ↦ by
    simp only [eichlerMinusOneNine_def, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, delPezzoExceptional_snd, delPezzoCanonical_snd_apply,
      smul_eq_mul]
    rw [show (Pi.single (0 : Fin 9) (1 : ℤ) : Fin 9 → ℤ) 1 = 0 by decide,
      show (Pi.single (8 : Fin 9) (1 : ℤ) : Fin 9 → ℤ) 1 = 0 by decide,
      show (Pi.single (0 : Fin 9) (1 : ℤ) : Fin 9 → ℤ) 8 = 0 by decide,
      show (Pi.single (8 : Fin 9) (1 : ℤ) : Fin 9 → ℤ) 8 = 1 by decide]; ring
  calc m₁ = (eichlerMinusOneNine m₁).2 1 - (eichlerMinusOneNine m₁).2 8 := (hdiff m₁).symm
    _ = (eichlerMinusOneNine m₂).2 1 - (eichlerMinusOneNine m₂).2 8 := by rw [hm]
    _ = m₂ := hdiff m₂

/-- At $r = 9$, the set $\mathcal{E}(9)$ of Castelnuovo $(-1)$-classes is infinite. -/
theorem infinite_delPezzoMinusOneSet_nine : (delPezzoMinusOneSet 9).Infinite :=
  Set.infinite_of_injective_forall_mem injective_eichlerMinusOneNine
    isDelPezzoMinusOne_eichlerMinusOneNine

/-- Positive and negative witnesses for `IsDelPezzoMinusOne 6` on
$\mathbb{Z} \times (\mathrm{Fin}\,6 \to \mathbb{Z})$. -/
theorem exists_isDelPezzoMinusOne_and_not_six :
    (∃ v : ℤ × (Fin 6 → ℤ), IsDelPezzoMinusOne 6 v) ∧
      (∃ v : ℤ × (Fin 6 → ℤ), ¬ IsDelPezzoMinusOne 6 v) :=
  ⟨⟨delPezzoExceptional 6 0, isDelPezzoMinusOne_exceptional 6 0⟩,
    ⟨delPezzoHyperplane 6, by simp [isDelPezzoMinusOne_iff]⟩⟩

/-- Positive and negative witnesses for `IsDelPezzoRoot 6` on
$\mathbb{Z} \times (\mathrm{Fin}\,6 \to \mathbb{Z})$. -/
theorem exists_isDelPezzoRoot_and_not_six :
    (∃ α : ℤ × (Fin 6 → ℤ), IsDelPezzoRoot 6 α) ∧
      (∃ α : ℤ × (Fin 6 → ℤ), ¬ IsDelPezzoRoot 6 α) :=
  ⟨⟨cremonaRoot 6 0 1 2, isDelPezzoRoot_cremonaRoot (by decide) (by decide) (by decide)⟩,
    ⟨delPezzoHyperplane 6, by simp [isDelPezzoRoot_iff]⟩⟩

/-- Non-vacuity witness: the set $\mathcal{E}(6)$ of $27$ Castelnuovo $(-1)$-classes on a smooth
cubic surface is nontrivial (witnessed by $E_{6, 0} \ne E_{6, 1}$). -/
theorem nontrivial_delPezzoMinusOneSet_six : Nontrivial (delPezzoMinusOneSet 6) :=
  ⟨⟨⟨delPezzoExceptional 6 0, isDelPezzoMinusOne_exceptional 6 0⟩,
    ⟨delPezzoExceptional 6 1, isDelPezzoMinusOne_exceptional 6 1⟩,
    fun h ↦ by
      have h0 := congr_fun (congrArg (fun x : delPezzoMinusOneSet 6 ↦ x.val.2) h) 0
      simp at h0⟩⟩

/-- Non-vacuity witness: the set $\Phi(6)$ of $72$ $E_6$ primitive $(-2)$-roots is nontrivial
(witnessed by $\alpha_{0, 1, 2} \ne \alpha_{0, 1, 3}$). -/
theorem nontrivial_delPezzoRootSet_six : Nontrivial (delPezzoRootSet 6) :=
  ⟨⟨⟨cremonaRoot 6 0 1 2, isDelPezzoRoot_cremonaRoot (by decide) (by decide) (by decide)⟩,
    ⟨cremonaRoot 6 0 1 3, isDelPezzoRoot_cremonaRoot (by decide) (by decide) (by decide)⟩,
    fun h ↦ by
      have h2 := congr_fun (congrArg (fun x : delPezzoRootSet 6 ↦ x.val.2) h) 2
      simp at h2⟩⟩

end SchlafliAndEichler

end AlgebraicGeometry
