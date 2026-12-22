module

public import PaperLib.Geometry.Euclidean.PointVisibility.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Planar Sub-Island Extraction, 3-Holes, and Visibility Ramsey Conjectures

Planar point-configuration theorems and canonical open conjectures on
`EuclideanSpace ℝ (Fin 2)` built on `PaperLib.Geometry.Euclidean.PointVisibility.Basic`:

* **Lexicographic sub-island extraction**: every finite planar point set `P` contains an island
  `Q` of every cardinality `m ≤ P.card` (`EuclideanGeometry.exists_isIslandIn_card_eq`).
* **Existence of 3-holes**: every non-collinear finite planar point set contains a `3`-hole
  (`EuclideanGeometry.exists_isKHoleIn_three_of_not_collinear`).
* **Big-line Big-clique Conjecture (Kára–Pór–Wood, 2005)**: parameterized predicate
  `EuclideanGeometry.BigLineBigCliqueConjectureAt` and global conjecture
  `EuclideanGeometry.BigLineBigCliqueConjecture`, together with unconditionally proved base-case
  theorems for `ℓ ≤ 3` and `k ≤ 3`
  (`EuclideanGeometry.exists_collinear_or_pairwiseVisible_of_ell_le_three`,
  `EuclideanGeometry.exists_collinear_or_pairwiseVisible_of_k_le_three`).
* **Neighborhood-Island Conjecture**: open conjecture
  `EuclideanGeometry.NeighborhoodIslandConjecture` asserting that every nonempty `n`-element planar
  point set with no four collinear points has a point whose open visibility neighborhood contains an
  island in `P` of size `f n` with `f n → ∞`.

## Main declarations

* `EuclideanGeometry.exists_isIslandIn_card_eq`.
* `EuclideanGeometry.exists_isKHoleIn_three_of_not_collinear`.
* `EuclideanGeometry.BigLineBigCliqueConjectureAt`,
  `EuclideanGeometry.BigLineBigCliqueConjecture`,
  `EuclideanGeometry.exists_collinear_or_pairwiseVisible_of_ell_le_three`,
  `EuclideanGeometry.exists_collinear_or_pairwiseVisible_of_k_le_three`.
* `EuclideanGeometry.NeighborhoodIslandConjecture`,
  `EuclideanGeometry.neighborhoodIslandConjecture_iff_le_card`.

## References

* Sophie Leuchtner, Carlos M. Nicolas, Andrew Suk, *A note on visible islands*, arXiv:2109.00022
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

/-! ### Lexicographic sub-island extraction in `ℝ²` -/

private def toLexPair (p : EuclideanSpace ℝ (Fin 2)) : ℝ ×ₗ ℝ :=
  toLex (p 0, p 1)

private theorem toLexPair_injective : Function.Injective toLexPair := by
  intro p q hpq
  have h01 : (p 0, p 1) = (q 0, q 1) := ofLex.injective (congrArg ofLex hpq)
  ext i
  fin_cases i
  · exact (Prod.mk.inj h01).1
  · exact (Prod.mk.inj h01).2

private theorem strict_lex_lt_of_le_of_ne {p q : EuclideanSpace ℝ (Fin 2)}
    (hle : toLexPair p ≤ toLexPair q) (hne : p ≠ q) :
    p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1) :=
  Prod.Lex.lt_iff.mp (lt_of_le_of_ne hle fun heq ↦ hne (toLexPair_injective heq))

private theorem isIslandIn_of_lex_downward {P Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hQP : Q ⊆ P) (hlex : ∀ q ∈ Q, ∀ r ∈ P, r ∉ Q → toLexPair q ≤ toLexPair r) :
    IsIslandIn P Q := by
  rw [isIslandIn_iff_subset]
  refine ⟨hQP, fun r hrP hrconv ↦ ?_⟩
  by_contra hrQ
  rw [Finset.mem_convexHull'] at hrconv
  obtain ⟨w, hw0, hw1, hwsum⟩ := hrconv
  have hlt_all : ∀ q ∈ Q, q 0 < r 0 ∨ (q 0 = r 0 ∧ q 1 < r 1) := fun q hqQ ↦
    strict_lex_lt_of_le_of_ne (hlex q hqQ r hrP hrQ) (by rintro rfl; exact hrQ hqQ)
  have hle0 : ∀ q ∈ Q, w q * q 0 ≤ w q * r 0 := fun q hqQ ↦ by
    have hq0 : q 0 ≤ r 0 := (hlt_all q hqQ).elim le_of_lt (fun h ↦ h.1.le)
    exact mul_le_mul_of_nonneg_left hq0 (hw0 q hqQ)
  have hsum0 : ∑ q ∈ Q, w q * q 0 = r 0 := by
    simpa [Finset.sum_apply, PiLp.smul_apply] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hwsum
  have hsum0_rhs : ∑ q ∈ Q, w q * r 0 = r 0 := by rw [← Finset.sum_mul, hw1, one_mul]
  have heq0_term : ∀ q ∈ Q, w q * q 0 = w q * r 0 :=
    (Finset.sum_eq_sum_iff_of_le hle0).mp (hsum0.trans hsum0_rhs.symm)
  have hlt1_pos : ∀ q ∈ Q, 0 < w q → q 1 < r 1 := fun q hqQ hwpos ↦ by
    have hq0_eq : q 0 = r 0 := mul_left_cancel₀ hwpos.ne' (heq0_term q hqQ)
    exact (hlt_all q hqQ).elim (fun hlt0 ↦ False.elim (hlt0.ne hq0_eq)) And.right
  have hle1 : ∀ q ∈ Q, w q * q 1 ≤ w q * r 1 := fun q hqQ ↦ by
    rcases (hw0 q hqQ).eq_or_lt with hwz | hwpos
    · simp [← hwz]
    · exact (mul_lt_mul_of_pos_left (hlt1_pos q hqQ hwpos) hwpos).le
  have hsum1 : ∑ q ∈ Q, w q * q 1 = r 1 := by
    simpa [Finset.sum_apply, PiLp.smul_apply] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hwsum
  have hsum1_rhs : ∑ q ∈ Q, w q * r 1 = r 1 := by rw [← Finset.sum_mul, hw1, one_mul]
  have heq1_term : ∀ q ∈ Q, w q * q 1 = w q * r 1 :=
    (Finset.sum_eq_sum_iff_of_le hle1).mp (hsum1.trans hsum1_rhs.symm)
  obtain ⟨q₀, hq₀Q, hq₀_ne⟩ : ∃ q₀ ∈ Q, w q₀ ≠ 0 := by
    by_contra hall0; push Not at hall0
    linarith [Finset.sum_eq_zero hall0]
  have hwpos : 0 < w q₀ := lt_of_le_of_ne (hw0 q₀ hq₀Q) hq₀_ne.symm
  exact (hlt1_pos q₀ hq₀Q hwpos).ne (mul_left_cancel₀ hwpos.ne' (heq1_term q₀ hq₀Q))

private theorem exists_lex_prefix_card_eq (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∀ m : ℕ, m ≤ P.card →
      ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
        Q ⊆ P ∧ Q.card = m ∧ ∀ q ∈ Q, ∀ r ∈ P, r ∉ Q → toLexPair q ≤ toLexPair r := by
  classical
  intro m
  induction m with
  | zero =>
    exact fun _ ↦ ⟨∅, Finset.empty_subset P, Finset.card_empty, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨Q, hQP, hQcard, hlex⟩ := ih (Nat.le_of_succ_le hm)
    have hdiff_nonempty : (P \ Q).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      have hle : P.card ≤ Q.card := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := (P \ Q).exists_min_image toLexPair hdiff_nonempty
    obtain ⟨hp₀P, hp₀Q⟩ := Finset.mem_sdiff.mp hp₀_mem
    refine ⟨insert p₀ Q, Finset.insert_subset hp₀P hQP, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp₀Q, hQcard]
    · intro q hq r hrP hr_not
      have hrQ : r ∉ Q := fun h ↦ hr_not (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp hq with rfl | hqQ
      · exact hp₀_min r (Finset.mem_sdiff.mpr ⟨hrP, hrQ⟩)
      · exact hlex q hqQ r hrP hrQ

/-- Every finite planar point set `P` contains an island `Q` of every cardinality `m ≤ P.card`. -/
theorem exists_isIslandIn_card_eq {P : Finset (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    (hm : m ≤ P.card) :
    ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q.card = m ∧ IsIslandIn P Q := by
  obtain ⟨Q, hQP, hQcard, hlex⟩ := exists_lex_prefix_card_eq P m hm
  exact ⟨Q, hQcard, isIslandIn_of_lex_downward hQP hlex⟩

/-! ### Existence of `3`-holes in non-collinear finite planar point sets -/

/-- Every non-collinear finite planar point set `P` contains a `3`-hole. -/
theorem exists_isKHoleIn_three_of_not_collinear {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)), IsKHoleIn 3 P Q := by
  classical
  have hex_tri : ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    by_contra hall; push Not at hall; refine hnc ?_
    rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · rw [Finset.coe_empty]
      exact collinear_empty ℝ (V := EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
    by_cases hsub : ∀ p ∈ P, p = p₀
    · exact (collinear_singleton ℝ p₀).subset fun p hp ↦
        Set.mem_singleton_iff.mpr (hsub p (Finset.mem_coe.mp hp))
    push Not at hsub
    obtain ⟨p₁, hp₁P, hp₁_ne⟩ := hsub
    rw [collinear_iff_of_mem (Finset.mem_coe.mpr hp₀)]
    refine ⟨p₁ - p₀, fun p hpP ↦ ?_⟩
    have hcol3 : Collinear ℝ ({p, p₀, p₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hall p (Finset.mem_coe.mp hpP) p₀ hp₀ p₁ hp₁P
    have hpline : p ∈ line[ℝ, p₀, p₁] :=
      hcol3.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hp₁_ne.symm
    obtain ⟨r, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpline
    exact ⟨r, by rw [AffineMap.lineMap_apply_module, vadd_eq_add]; module⟩
  suffices hrec : ∀ m : ℕ, ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
      ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) →
      (P.filter (fun z ↦ z ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))).card = m →
      ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)), IsKHoleIn 3 P Q by
    obtain ⟨a, ha, b, hb, c, hc, hnc3⟩ := hex_tri
    exact hrec _ a ha b hb c hc hnc3 rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a haP b hbP c hcP hQnc' hm
    have hab : a ≠ b := ne₁₂_of_not_collinear hQnc'
    have hac : a ≠ c := ne₁₃_of_not_collinear hQnc'
    have hbc : b ≠ c := ne₂₃_of_not_collinear hQnc'
    have hQP : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ P := by
      simp [Finset.insert_subset_iff, haP, hbP, hcP]
    by_cases hisl : IsIslandIn P {a, b, c}
    · have hQcard : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
        simp [hab, hac, hbc]
      refine ⟨{a, b, c}, isKHoleIn_iff.mpr ⟨hQP, hQcard, ?_, hisl⟩⟩
      rw [isInConvexPosition_iff]
      intro z hz hz_sdiff
      have hz_aff : z ∈ affineSpan ℝ (({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) \ {z}) :=
        convexHull_subset_affineSpan _ (by simpa using hz_sdiff)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · have hsub : ({z, b, c} : Set (EuclideanSpace ℝ (Fin 2))) \ {z} ⊆ {b, c} := by
          intro y hy; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy.1 with rfl | rfl | rfl
          · exact False.elim (hy.2 rfl)
          · left; rfl
          · right; rfl
        exact hQnc' (collinear_insert_of_mem_affineSpan_pair (affineSpan_mono ℝ hsub hz_aff))
      · have hsub : ({a, z, c} : Set (EuclideanSpace ℝ (Fin 2))) \ {z} ⊆ {a, c} := by
          intro y hy; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy.1 with rfl | rfl | rfl
          · left; rfl
          · exact False.elim (hy.2 rfl)
          · right; rfl
        have hcol_zac := collinear_insert_of_mem_affineSpan_pair (affineSpan_mono ℝ hsub hz_aff)
        exact hQnc' (hcol_zac.subset fun y hy ↦ by simp at hy ⊢; tauto)
      · have hsub : ({a, b, z} : Set (EuclideanSpace ℝ (Fin 2))) \ {z} ⊆ {a, b} := by
          intro y hy; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy.1 with rfl | rfl | rfl
          · left; rfl
          · right; rfl
          · exact False.elim (hy.2 rfl)
        have hcol_zab := collinear_insert_of_mem_affineSpan_pair (affineSpan_mono ℝ hsub hz_aff)
        exact hQnc' (hcol_zab.subset fun y hy ↦ by simp at hy ⊢; tauto)
    · rw [isIslandIn_iff_subset] at hisl
      have hnotall : ¬ ∀ p ∈ P,
          p ∈ convexHull ℝ (({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) :
            Set (EuclideanSpace ℝ (Fin 2))) → p ∈ ({a, b, c} : Finset _) :=
        fun hall ↦ hisl ⟨hQP, hall⟩
      push Not at hnotall
      obtain ⟨x, hxP, hxconv, hxQ⟩ := hnotall
      simp only [Finset.coe_insert, Finset.coe_singleton] at hxconv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxQ
      rcases hxQ with ⟨hxa, hxb, hxc⟩
      have hor_nc : ¬ Collinear ℝ ({x, a, b} : Set (EuclideanSpace ℝ (Fin 2))) ∨
          ¬ Collinear ℝ ({x, a, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
        by_contra hboth; push Not at hboth; rcases hboth with ⟨hcol1, hcol2⟩
        exact hQnc' (collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ a x)
          (hcol1.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (Ne.symm hxa))
          (hcol2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) (Ne.symm hxa)))
      have hQP_set : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
          (P : Set (EuclideanSpace ℝ (Fin 2))) := by simpa using Finset.coe_subset.mpr hQP
      have hstep : ∀ u v w : EuclideanSpace ℝ (Fin 2),
          ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, c} →
          ¬ Collinear ℝ ({x, u, v} : Set (EuclideanSpace ℝ (Fin 2))) →
          ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)), IsKHoleIn 3 P Q := by
        intro u v w hperm hnc_xuv
        have hxu : x ≠ u := ne₁₂_of_not_collinear hnc_xuv
        have hxv : x ≠ v := ne₁₃_of_not_collinear hnc_xuv
        have huv : u ≠ v := ne₂₃_of_not_collinear hnc_xuv
        have hu_abc : u ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := hperm ▸ by simp
        have hv_abc : v ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := hperm ▸ by simp
        have hw_abc : w ∈ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := hperm ▸ by simp
        have huP : u ∈ P := Finset.mem_coe.mp (hQP_set hu_abc)
        have hvP : v ∈ P := Finset.mem_coe.mp (hQP_set hv_abc)
        have hwP : w ∈ P := Finset.mem_coe.mp (hQP_set hw_abc)
        have hconv_sub : convexHull ℝ ({x, u, v} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
            convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
          refine convexHull_min (fun z hz ↦ ?_) (convex_convexHull ℝ _)
          rcases hz with rfl | rfl | rfl
          · exact hxconv
          · exact subset_convexHull ℝ _ hu_abc
          · exact subset_convexHull ℝ _ hv_abc
        have hfilter_sub :
            P.filter (fun z ↦ z ∈ convexHull ℝ ({x, u, v} : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
              P.filter (fun z ↦ z ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :=
          fun z hz ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hz).1, hconv_sub (Finset.mem_filter.mp hz).2⟩
        have hw_not : w ∉ convexHull ℝ ({x, u, v} : Set (EuclideanSpace ℝ (Fin 2))) := by
          intro hw_in
          have hx_uvw : x ∈ convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) :=
            hperm.symm ▸ hxconv
          have hnc_uvw : ¬ Collinear ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) :=
            hperm.symm ▸ hQnc'
          have haff : AffineIndependent ℝ ![u, v, w] :=
            affineIndependent_iff_not_collinear_set.mpr hnc_uvw
          have huw : u ≠ w := ne₁₃_of_not_collinear hnc_uvw
          have hvw : v ≠ w := ne₂₃_of_not_collinear hnc_uvw
          have hxw : x ≠ w := by
            intro hxw_eq; rcases hw_abc with rfl | rfl | rfl
            · exact hxa hxw_eq
            · exact hxb hxw_eq
            · exact hxc hxw_eq
          obtain ⟨wx, hwx0, hwx1, hwx_eq⟩ :=
            (Finset.mem_convexHull' (s := {u, v, w})).mp (by simpa using hx_uvw)
          obtain ⟨ww, hww0, hww1, hww_eq⟩ :=
            (Finset.mem_convexHull' (s := {x, u, v})).mp (by simpa using hw_in)
          simp only [Finset.sum_insert (by simp [huv, huw] : u ∉ ({v, w} : Finset _)),
            Finset.sum_insert (by simp [hvw] : v ∉ ({w} : Finset _)),
            Finset.sum_singleton] at hwx1 hwx_eq
          simp only [Finset.sum_insert (by simp [hxu, hxv] : x ∉ ({u, v} : Finset _)),
            Finset.sum_insert (by simp [huv] : u ∉ ({v} : Finset _)),
            Finset.sum_singleton] at hww1 hww_eq
          have hwx_u0 : 0 ≤ wx u := hwx0 u (by simp)
          have hwx_v0 : 0 ≤ wx v := hwx0 v (by simp)
          have hwx_w0 : 0 ≤ wx w := hwx0 w (by simp)
          have hww_x0 : 0 ≤ ww x := hww0 x (by simp)
          have hww_u0 : 0 ≤ ww u := hww0 u (by simp)
          have hww_v0 : 0 ≤ ww v := hww0 v (by simp)
          let f1 : Fin 3 → ℝ := ![ww x * wx u + ww u, ww x * wx v + ww v, ww x * wx w]
          let f2 : Fin 3 → ℝ := ![0, 0, 1]
          have hsum_f1 : ∑ i : Fin 3, f1 i = 1 := by simp [Fin.sum_univ_three, f1]; nlinarith
          have hsum_f2 : ∑ i : Fin 3, f2 i = 1 := by simp [Fin.sum_univ_three, f2]
          have hcomb :
              Finset.univ.affineCombination ℝ ![u, v, w] f1 =
                Finset.univ.affineCombination ℝ ![u, v, w] f2 := by
            rw [affineCombination_eq_centerMass hsum_f1,
              affineCombination_eq_centerMass hsum_f2,
              Finset.centerMass_eq_of_sum_1 _ _ hsum_f1,
              Finset.centerMass_eq_of_sum_1 _ _ hsum_f2]
            suffices (ww x * wx u + ww u) • u + (ww x * wx v + ww v) • v + (ww x * wx w) • w = w by
              simpa [Fin.sum_univ_three, f1, f2] using this
            calc
              (ww x * wx u + ww u) • u + (ww x * wx v + ww v) • v + (ww x * wx w) • w
                  = ww x • (wx u • u + (wx v • v + wx w • w)) + (ww u • u + ww v • v) := by module
              _ = ww x • x + (ww u • u + ww v • v) := by rw [hwx_eq]
              _ = w := hww_eq
          have hf_eq :=
            (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ ![u, v, w]).mp
              haff f1 f2 hsum_f1 hsum_f2 hcomb
          have hprod1 : ww x * wx w = 1 := by simpa [f1, f2] using congrFun hf_eq 2
          have hwx_w1 : wx w = 1 := by nlinarith
          have hwx_u_zero : wx u = 0 := by linarith
          have hwx_v_zero : wx v = 0 := by linarith
          exact hxw (by rw [← hwx_eq, hwx_u_zero, hwx_v_zero, hwx_w1]; simp)
        have hcard_lt :
            (P.filter (fun z ↦
              z ∈ convexHull ℝ ({x, u, v} : Set (EuclideanSpace ℝ (Fin 2))))).card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hfilter_sub, fun heq ↦ hw_not ?_⟩
          have hw_rhs :
              w ∈ P.filter
                (fun z ↦ z ∈ convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :=
            Finset.mem_filter.mpr ⟨hwP, subset_convexHull ℝ _ hw_abc⟩
          exact (Finset.mem_filter.mp (heq ▸ hw_rhs)).2
        exact ih _ hcard_lt x hxP u huP v hvP hnc_xuv rfl
      rcases hor_nc with hnc1 | hnc2
      · exact hstep a b c rfl hnc1
      · exact hstep a c b (by ext z; simp; tauto) hnc2

/-! ### Big-line Big-clique Conjecture, base cases, and Neighborhood-Island Conjecture -/

/-- **Big-line Big-clique Conjecture** at parameters `(k, ℓ)` (Kára, Pór, and Wood, *Discrete
Comput. Geom.* **34** (2005), 497–506): there exists `n : ℕ` such that every finite planar point
set `P` of size at least `n` contains either `ℓ` collinear points or `k` pairwise visible points in
`P`. -/
def BigLineBigCliqueConjectureAt (k ℓ : ℕ) : Prop :=
  ∃ n : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n ≤ P.card →
    HasCollinearSubset ℓ P ∨
      ∃ S ⊆ P, S.card = k ∧ IsPairwiseVisibleIn P S

theorem bigLineBigCliqueConjectureAt_def (k ℓ : ℕ) :
    BigLineBigCliqueConjectureAt k ℓ ↔
      ∃ n : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n ≤ P.card →
        HasCollinearSubset ℓ P ∨
          ∃ S ⊆ P, S.card = k ∧ IsPairwiseVisibleIn P S := by
  rfl

@[simp, grind =]
theorem bigLineBigCliqueConjectureAt_iff {k ℓ : ℕ} :
    BigLineBigCliqueConjectureAt k ℓ ↔
      ∃ n : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n ≤ P.card →
        HasCollinearSubset ℓ P ∨
          ∃ S ⊆ P, S.card = k ∧ IsPairwiseVisibleIn P S := by
  rfl

/-- Global **Big-line Big-clique Conjecture** (Kára, Pór, and Wood, *Discrete Comput. Geom.* **34**
(2005), 497–506): `BigLineBigCliqueConjectureAt k ℓ` holds for all `k ≥ 3` and `ℓ ≥ 3`. -/
def BigLineBigCliqueConjecture : Prop :=
  ∀ ⦃k ℓ : ℕ⦄, 3 ≤ k → 3 ≤ ℓ → BigLineBigCliqueConjectureAt k ℓ

theorem bigLineBigCliqueConjecture_def :
    BigLineBigCliqueConjecture ↔
      ∀ ⦃k ℓ : ℕ⦄, 3 ≤ k → 3 ≤ ℓ → BigLineBigCliqueConjectureAt k ℓ := by
  rfl

@[simp, grind =]
theorem bigLineBigCliqueConjecture_iff :
    BigLineBigCliqueConjecture ↔
      ∀ ⦃k ℓ : ℕ⦄, 3 ≤ k → 3 ≤ ℓ → BigLineBigCliqueConjectureAt k ℓ := by
  rfl

/-- Every finite planar point set `P` of cardinality at least `k` with `ℓ ≤ 3` contains either `ℓ`
collinear points or `k` pairwise visible points. -/
theorem exists_collinear_or_pairwiseVisible_of_ell_le_three {k ℓ : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ≤ 3) (hcard : k ≤ P.card) :
    HasCollinearSubset ℓ P ∨
      ∃ S ⊆ P, S.card = k ∧ IsPairwiseVisibleIn P S := by
  by_cases hℓ2 : ℓ ≤ 2
  · by_cases hℓP : ℓ ≤ P.card
    · exact Or.inl (hasCollinearSubset_of_le_two hℓ2 hℓP)
    · have hno3 : ¬ HasCollinearSubset 3 P := by
        rw [hasCollinearSubset_iff]
        rintro ⟨L, hLP, hLcard, _⟩
        have hle := Finset.card_le_card hLP
        omega
      obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hcard
      exact Or.inr ⟨S, hSP, hScard,
        (isPairwiseVisibleIn_self_of_not_hasCollinearSubset_three hno3).subset hSP⟩
  · have hℓ3 : ℓ = 3 := by omega
    subst hℓ3
    by_cases hcol : HasCollinearSubset 3 P
    · exact Or.inl hcol
    · obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hcard
      exact Or.inr ⟨S, hSP, hScard,
        (isPairwiseVisibleIn_self_of_not_hasCollinearSubset_three hcol).subset hSP⟩

/-- Unconditional validity of `BigLineBigCliqueConjectureAt k ℓ` for all `ℓ ≤ 3` (with threshold
`n = k`). -/
theorem bigLineBigCliqueConjectureAt_of_ell_le_three {k ℓ : ℕ} (hℓ : ℓ ≤ 3) :
    BigLineBigCliqueConjectureAt k ℓ :=
  bigLineBigCliqueConjectureAt_iff.mpr
    ⟨k, fun _ hcard ↦ exists_collinear_or_pairwiseVisible_of_ell_le_three hℓ hcard⟩

/-- Every finite planar point set `P` of cardinality at least `max k ℓ` (or `0` when `ℓ = 0`) with
`k ≤ 3` contains either `ℓ` collinear points or `k` pairwise visible points. -/
theorem exists_collinear_or_pairwiseVisible_of_k_le_three {k ℓ : ℕ} (hk : k ≤ 3) :
    ∃ n : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), n ≤ P.card →
      HasCollinearSubset ℓ P ∨
        ∃ S ⊆ P, S.card = k ∧ IsPairwiseVisibleIn P S := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | _
  · refine ⟨0, fun P _ ↦ Or.inl (hasCollinearSubset_iff.mpr
      ⟨∅, Finset.empty_subset P, Finset.card_empty, ?_⟩)⟩
    rw [Finset.coe_empty]
    exact collinear_empty ℝ (V := EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  refine ⟨max k ℓ, fun P hcard ↦ ?_⟩
  have hkP : k ≤ P.card := (le_max_left k ℓ).trans hcard
  have hℓP : ℓ ≤ P.card := (le_max_right k ℓ).trans hcard
  by_cases hcol_all : Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))
  · obtain ⟨L, hLP, hLcard⟩ := Finset.exists_subset_card_eq hℓP
    exact Or.inl (hasCollinearSubset_iff.mpr
      ⟨L, hLP, hLcard, hcol_all.subset (Finset.coe_subset.mpr hLP)⟩)
  · by_cases hk1 : k ≤ 1
    · obtain ⟨S, hSP, hScard⟩ := Finset.exists_subset_card_eq hkP
      exact Or.inr ⟨S, hSP, hScard, isPairwiseVisibleIn_of_card_le_one hSP (hScard ▸ hk1)⟩
    · obtain ⟨Q, hQ⟩ := exists_isKHoleIn_three_of_not_collinear hcol_all
      have hkQ : k ≤ Q.card := hQ.card_eq ▸ hk
      obtain ⟨S, hSQ, hScard⟩ := Finset.exists_subset_card_eq hkQ
      exact Or.inr ⟨S, hSQ.trans hQ.subset_ambient, hScard, hQ.isPairwiseVisibleIn.subset hSQ⟩

/-- Unconditional validity of `BigLineBigCliqueConjectureAt k ℓ` for all `k ≤ 3` and `ℓ : ℕ`. -/
theorem bigLineBigCliqueConjectureAt_of_k_le_three {k ℓ : ℕ} (hk : k ≤ 3) :
    BigLineBigCliqueConjectureAt k ℓ :=
  bigLineBigCliqueConjectureAt_iff.mpr (exists_collinear_or_pairwiseVisible_of_k_le_three hk)

/-- **Neighborhood-Island Conjecture** (Leuchtner, Nicolás, and Suk, 2021): there exists a function
`f : ℕ → ℕ` tending to infinity as `n → ∞` such that every nonempty `n`-element planar point set
`P` with no four collinear members contains a point `p ∈ P` whose open visibility neighborhood
`visibleNeighborhood P p` contains an island in `P` of size `f n`. -/
def NeighborhoodIslandConjecture : Prop :=
  ∃ f : ℕ → ℕ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
    ∀ n : ℕ, 1 ≤ n → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n → ¬ HasCollinearSubset 4 P →
        ∃ p ∈ P, ∃ Q ⊆ visibleNeighborhood P p, Q.card = f n ∧ IsIslandIn P Q

theorem neighborhoodIslandConjecture_def :
    NeighborhoodIslandConjecture ↔
      ∃ f : ℕ → ℕ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
        ∀ n : ℕ, 1 ≤ n → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
          P.card = n → ¬ HasCollinearSubset 4 P →
            ∃ p ∈ P, ∃ Q ⊆ visibleNeighborhood P p, Q.card = f n ∧ IsIslandIn P Q := by
  rfl

/-- Equivalence between the exact-size (`Q.card = f n`) and lower-bound (`f n ≤ Q.card`)
formulations of `NeighborhoodIslandConjecture`. -/
@[simp, grind =]
theorem neighborhoodIslandConjecture_iff_le_card :
    NeighborhoodIslandConjecture ↔
      ∃ f : ℕ → ℕ, Filter.Tendsto f Filter.atTop Filter.atTop ∧
        ∀ n : ℕ, 1 ≤ n → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
          P.card = n → ¬ HasCollinearSubset 4 P →
            ∃ p ∈ P, ∃ Q ⊆ visibleNeighborhood P p, f n ≤ Q.card ∧ IsIslandIn P Q := by
  rw [neighborhoodIslandConjecture_def]
  refine ⟨fun ⟨f, hf, h⟩ ↦ ⟨f, hf, fun n hn P hP hcol ↦ ?_⟩,
    fun ⟨f, hf, h⟩ ↦ ⟨f, hf, fun n hn P hP hcol ↦ ?_⟩⟩
  · obtain ⟨p, hp, Q, hQsub, hQcard, hQisl⟩ := h n hn P hP hcol
    exact ⟨p, hp, Q, hQsub, hQcard.ge, hQisl⟩
  · obtain ⟨p, hp, Q, hQsub, hQle, hQisl⟩ := h n hn P hP hcol
    obtain ⟨Q', hQ'card, hQ'isl⟩ := exists_isIslandIn_card_eq hQle
    exact ⟨p, hp, Q', hQ'isl.subset_ambient.trans hQsub, hQ'card, hQisl.trans hQ'isl⟩

end EuclideanGeometry
