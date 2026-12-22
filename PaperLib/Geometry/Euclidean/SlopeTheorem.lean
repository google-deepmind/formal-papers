module

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.Geometry.Euclidean.SlopeDirections
public import PaperLib.Geometry.Euclidean.UngarSweep
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ungar's Slope Theorem and Pinchasi's Parallel Cover Lower Bound

Formalization of Peter Ungar's theorem (1982) on the minimum number of distinct slope directions
determined by a finite non-collinear point configuration in `ℝ × ℝ`, together with Rom Pinchasi's
lower bound (2008) on the maximum nontrivial parallel cover cardinality.

## Main declarations

- `EuclideanGeometry.ungar_slope_theorem`: every finite non-collinear `Q : Finset (ℝ × ℝ)`
  determines at least `2 * (Q.card / 2)` directions (`Q.card - 1` via
  `EuclideanGeometry.ungar_slope_theorem_pred`).
- `EuclideanGeometry.pinchasi_parallel_cover_lower_bound`: for every finite non-collinear
  `Q : Finset (ℝ × ℝ)`, `parallelCoverCardinalities Q \ {Q.card}` is finite, nonempty, and its
  maximum is at least `(Q.card + 1) / 2`.
- Concrete witnesses `EuclideanGeometry.rightTriangle_slope_and_cover` and
  `EuclideanGeometry.unitSquare_slope_and_cover`.

## References

* Mateusz Kula, *Intersections of vertical lines with non-vertical lines*, arXiv:2207.06230
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace EuclideanGeometry

open Configuration

/-! ### Ungar's slope theorem and Pinchasi's parallel cover lower bound -/

/-- **Ungar's Slope Theorem**: every finite non-collinear configuration `Q : Finset (ℝ × ℝ)`
determines at least `2 * (Q.card / 2)` distinct slope directions. -/
theorem ungar_slope_theorem {Q : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) :
    2 * (Q.card / 2) ≤ (determinedSlopeDirections Q).ncard := by
  classical
  have hQ3 := three_le_card_of_not_collinear hnc
  have heven_case : ∀ Q' : Finset (ℝ × ℝ), ∀ m : ℕ, 2 ≤ m → Q'.card = 2 * m →
      ¬ Collinear ℝ (Q' : Set (ℝ × ℝ)) → 2 * m ≤ (determinedSlopeDirections Q').ncard := by
    intro Q' m hm hQ' hnc'
    obtain ⟨t, ht⟩ := exists_shear_injOn_fst Q'
    rw [← shear_preserves_ncard_directions Q' t]
    exact ungar_slope_even hm
      ((Finset.card_image_of_injective Q' (shearEquiv t).injective).trans hQ')
      ((shear_preserves_not_collinear t).mpr hnc') ht
  rcases Nat.even_or_odd Q.card with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm2 : 2 ≤ m := by omega
    rw [show Q.card = 2 * m by omega, show 2 * m / 2 = m by omega]
    exact heven_case Q m hm2 (by omega) hnc
  · rw [hm, show (2 * m + 1) / 2 = m by omega]
    by_cases hex : ∃ q ∈ Q, ¬ Collinear ℝ ((Q.erase q : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))
    · obtain ⟨q, hq, hncq⟩ := hex
      have hcardq : (Q.erase q).card = 2 * m := by rw [Finset.card_erase_of_mem hq]; omega
      have hm2 : 2 ≤ m := by have := three_le_card_of_not_collinear hncq; omega
      have hsub : determinedSlopeDirections (Q.erase q) ⊆ determinedSlopeDirections Q := by
        intro d hd
        obtain ⟨l, rfl, a, ha, b, hb, hab, hal, hbl⟩ := mem_determinedSlopeDirections_iff.mp hd
        exact mem_determinedSlopeDirections_iff.mpr
          ⟨l, rfl, a, Finset.mem_of_mem_erase ha, b, Finset.mem_of_mem_erase hb, hab, hal, hbl⟩
      exact (heven_case (Q.erase q) m hm2 hcardq hncq).trans
        (Set.ncard_le_ncard hsub (determinedSlopeDirections_finite Q))
    · push Not at hex
      obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      have hcardq : (Q.erase q₀).card = 2 * m := by rw [Finset.card_erase_of_mem hq₀]; omega
      obtain ⟨p₁, hp1⟩ := Finset.card_pos.mp (by omega : 0 < (Q.erase q₀).card)
      obtain ⟨p₂, hp2⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hp1]; omega : 0 < ((Q.erase q₀).erase p₁).card)
      have hp2' : p₂ ∈ Q.erase q₀ := Finset.mem_of_mem_erase hp2
      have hp12 : p₁ ≠ p₂ := (Finset.ne_of_mem_erase hp2).symm
      let l₀ := lineOfNe hp12
      have hl₀ := lineOfNe_spec hp12
      obtain ⟨u, hu, c, hmem⟩ := (collinear_iff_exists_normal _).mp (hex q₀ hq₀)
      have hl₀_eq : l₀ = lineOfNormal u hu c :=
        (lineOfNe_unique hp12 (mem_lineOfNormal.mpr (hmem p₁ (Finset.mem_coe.mpr hp1)))
          (mem_lineOfNormal.mpr (hmem p₂ (Finset.mem_coe.mpr hp2')))).symm
      have hl₀_mem : ∀ p ∈ Q.erase q₀, p ∈ l₀ := fun p hp ↦
        hl₀_eq ▸ mem_lineOfNormal.mpr (hmem p (Finset.mem_coe.mpr hp))
      have hq₀_nmem : q₀ ∉ l₀ := by
        intro hq0l; apply hnc; rw [collinear_iff_exists_normal]
        refine ⟨u, hu, c, fun p hp ↦ ?_⟩
        by_cases hpq : p = q₀
        · rw [hpq]; exact mem_lineOfNormal.mp (show q₀ ∈ lineOfNormal u hu c from hl₀_eq ▸ hq0l)
        · exact hmem p (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hpq, hp⟩))
      let φ : Option (Q.erase q₀) → determinedSlopeDirections Q
        | none => ⟨directionOf (ℝ × ℝ) l₀, mem_determinedSlopeDirections_iff.mpr
            ⟨l₀, rfl, p₁, Finset.mem_of_mem_erase hp1,
              p₂, Finset.mem_of_mem_erase hp2', hp12, hl₀.1, hl₀.2⟩⟩
        | some ⟨p, hp⟩ =>
            let hne : q₀ ≠ p := (Finset.ne_of_mem_erase hp).symm
            ⟨directionOf (ℝ × ℝ) (lineOfNe hne), mem_determinedSlopeDirections_iff.mpr
              ⟨lineOfNe hne, rfl, q₀, hq₀, p, Finset.mem_of_mem_erase hp, hne,
                (lineOfNe_spec hne).1, (lineOfNe_spec hne).2⟩⟩
      have hφ : Function.Injective φ := by
        rintro (a | ⟨p, hp⟩) (b | ⟨p', hp'⟩) heq
        · rfl
        · exfalso
          have hpar := directionOf_eq_iff.mp (Subtype.ext_iff.mp heq)
          have hl' := lineOfNe_spec (Finset.ne_of_mem_erase hp').symm
          exact hq₀_nmem ((hpar.eq_of_mem (hl₀_mem p' hp') hl'.2) ▸ hl'.1)
        · exfalso
          have hpar := directionOf_eq_iff.mp (Subtype.ext_iff.mp heq)
          have hl := lineOfNe_spec (Finset.ne_of_mem_erase hp).symm
          exact hq₀_nmem ((hpar.eq_of_mem hl.2 (hl₀_mem p hp)) ▸ hl.1)
        · have hpar := directionOf_eq_iff.mp (Subtype.ext_iff.mp heq)
          have hl := lineOfNe_spec (Finset.ne_of_mem_erase hp).symm
          have hl' := lineOfNe_spec (Finset.ne_of_mem_erase hp').symm
          have heql := hpar.eq_of_mem hl.1 hl'.1
          have hne_l0 : lineOfNe (Finset.ne_of_mem_erase hp).symm ≠ l₀ :=
            fun h ↦ hq₀_nmem (h ▸ hl.1)
          have hpp' : p = p' := (PartialLinear.eq_or_eq (P := ℝ × ℝ) (L := AffinePlaneLine ℝ)
            hl.2 (heql ▸ hl'.2) (hl₀_mem p hp) (hl₀_mem p' hp')).resolve_right hne_l0
          subst hpp'; rfl
      let hfin := (determinedSlopeDirections_finite Q).fintype
      have hcard_le := Fintype.card_le_of_injective φ hφ
      have hnc_eq : Fintype.card (determinedSlopeDirections Q) =
          (determinedSlopeDirections Q).ncard :=
        (Nat.card_eq_fintype_card).symm.trans (Nat.card_coe_set_eq _)
      rw [Fintype.card_option, Fintype.card_coe, hcardq, hnc_eq] at hcard_le
      omega

/-- Corollary of Ungar's slope theorem: every finite non-collinear configuration `Q` determines
at least `Q.card - 1` distinct slope directions. -/
theorem ungar_slope_theorem_pred {Q : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) :
    Q.card - 1 ≤ (determinedSlopeDirections Q).ncard := by
  have h := ungar_slope_theorem hnc
  omega

/-- **Pinchasi's Parallel Cover Lower Bound (2008)**: for every finite non-collinear
`Q : Finset (ℝ × ℝ)`, `parallelCoverCardinalities Q \ {Q.card}` is finite, nonempty, and its
maximum is at least `(Q.card + 1) / 2`. -/
theorem pinchasi_parallel_cover_lower_bound {Q : Finset (ℝ × ℝ)}
    (hnc : ¬ Collinear ℝ (Q : Set (ℝ × ℝ))) :
    ∃ k ∈ parallelCoverCardinalities Q \ {Q.card},
      (Q.card + 1) / 2 ≤ k ∧ ∀ m ∈ parallelCoverCardinalities Q \ {Q.card}, m ≤ k := by
  classical
  let I := parallelCoverCardinalities Q \ {Q.card}
  have hI_lt : ∀ k ∈ I, k < Q.card := by
    rintro k ⟨hk_cov, hk_ne⟩
    obtain ⟨G, hpar, _, hne, rfl⟩ := mem_parallelCoverCardinalities_iff.mp hk_cov
    have hcard_le : (G.attach.image (fun l ↦ (hne l.val l.property).choose)).card ≤ Q.card :=
      Finset.card_le_card fun x hx ↦ by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
        exact (hne l.val l.property).choose_spec.2
    have hcard_eq : (G.attach.image (fun l ↦ (hne l.val l.property).choose)).card = G.card := by
      refine (Finset.card_image_of_injective G.attach fun l₁ l₂ heq ↦ ?_).trans G.card_attach
      change (hne l₁.val l₁.property).choose = (hne l₂.val l₂.property).choose at heq
      exact Subtype.ext ((hpar l₁.val l₁.property l₂.val l₂.property).eq_of_mem
        (hne l₁.val l₁.property).choose_spec.1 (heq ▸ (hne l₂.val l₂.property).choose_spec.1))
    have hne' : G.card ≠ Q.card := hk_ne
    omega
  have hIFin : I.Finite := (Finset.range Q.card).finite_toSet.subset
    (fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (hI_lt k hk)))
  let coverOfDir : Direction (ℝ × ℝ) (AffinePlaneLine ℝ) → Finset (AffinePlaneLine ℝ) :=
    fun d ↦ Q.image (fun x ↦ parallelThrough x d)
  have hcover_mem : ∀ d ∈ determinedSlopeDirections Q, (coverOfDir d).card ∈ I := by
    intro d hd
    obtain ⟨l₀, rfl, p₀, hp₀, q₀, hq₀, hpq₀, hpl₀, hql₀⟩ := mem_determinedSlopeDirections_iff.mp hd
    refine ⟨mem_parallelCoverCardinalities_iff.mpr ⟨coverOfDir (directionOf (ℝ × ℝ) l₀),
      fun l₁ hl₁ l₂ hl₂ ↦ ?_, fun x hx ↦ ?_, fun l hl ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hl₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hl₂
      exact directionOf_eq_iff.mp (by simp)
    · exact ⟨parallelThrough x (directionOf (ℝ × ℝ) l₀),
        Finset.mem_image_of_mem _ hx, mem_parallelThrough x _⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
      exact ⟨x, mem_parallelThrough x (directionOf (ℝ × ℝ) l₀), hx⟩
    · intro hcard
      have hp_eq : parallelThrough p₀ (directionOf (ℝ × ℝ) l₀) = l₀ :=
        (eq_parallelThrough_iff.mpr ⟨hpl₀, rfl⟩).symm
      have hq_eq : parallelThrough q₀ (directionOf (ℝ × ℝ) l₀) = l₀ :=
        (eq_parallelThrough_iff.mpr ⟨hql₀, rfl⟩).symm
      exact hpq₀ ((Finset.card_image_iff.mp hcard) hp₀ hq₀ (hp_eq.trans hq_eq.symm))
  have hQ3 := three_le_card_of_not_collinear hnc
  obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp₁]; omega : 0 < (Q.erase p₁).card)
  have hp12 : p₁ ≠ p₂ := (Finset.ne_of_mem_erase hp₂).symm
  have hd₀ : directionOf (ℝ × ℝ) (lineOfNe hp12) ∈ determinedSlopeDirections Q :=
    mem_determinedSlopeDirections_iff.mpr ⟨lineOfNe hp12, rfl, p₁, hp₁,
      p₂, Finset.mem_of_mem_erase hp₂, hp12, (lineOfNe_spec hp12).1, (lineOfNe_spec hp12).2⟩
  let IFin := hIFin.toFinset
  have hIFin_ne : IFin.Nonempty :=
    ⟨(coverOfDir (directionOf (ℝ × ℝ) (lineOfNe hp12))).card,
      hIFin.mem_toFinset.mpr (hcover_mem _ hd₀)⟩
  let k := IFin.max' hIFin_ne
  have hk_mem : k ∈ I := hIFin.mem_toFinset.mp (IFin.max'_mem hIFin_ne)
  have hk_max : ∀ m ∈ I, m ≤ k := fun m hm ↦ IFin.le_max' m (hIFin.mem_toFinset.mpr hm)
  refine ⟨k, hk_mem, ?_, hk_max⟩
  by_contra hlt
  have hk_lt : 2 * k + 1 ≤ Q.card := by omega
  let D := (determinedSlopeDirections_finite Q).toFinset
  let h0 : ((0 : ℝ), (0 : ℝ)) ≠ (1, 0) := by simp
  let pairDir : ℝ × ℝ → ℝ × ℝ → Direction (ℝ × ℝ) (AffinePlaneLine ℝ) := fun p q ↦
    if h : p ≠ q then directionOf (ℝ × ℝ) (lineOfNe h) else directionOf (ℝ × ℝ) (lineOfNe h0)
  have hpairDir : ∀ {p q : ℝ × ℝ} (hpq : p ≠ q),
      pairDir p q = directionOf (ℝ × ℝ) (lineOfNe hpq) := fun hpq ↦
    dite_eq_left_of_eq_true (eq_true hpq)
  have hd_bound : ∀ d ∈ D, (4 : ℤ) * (Q.card : ℤ) - 6 * (k : ℤ) ≤
      ((Q.offDiag.filter (fun pq ↦ pairDir pq.1 pq.2 = d)).card : ℤ) := by
    intro d hdD
    have hd : d ∈ determinedSlopeDirections Q :=
      (determinedSlopeDirections_finite Q).mem_toFinset.mp hdD
    have hkd : (coverOfDir d).card ≤ k := hk_max _ (hcover_mem d hd)
    have hpar_d : ∀ l₁ ∈ coverOfDir d, ∀ l₂ ∈ coverOfDir d, Parallel (ℝ × ℝ) l₁ l₂ := by
      intro l₁ hl₁ l₂ hl₂
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hl₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hl₂
      exact directionOf_eq_iff.mp (by simp)
    have hn_eq : Q.card = ∑ l ∈ coverOfDir d, (Q.filter (fun x ↦ parallelThrough x d = l)).card :=
      Finset.card_eq_sum_card_fiberwise
        (fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    have hP_eq : (Q.offDiag.filter (fun pq ↦ pairDir pq.1 pq.2 = d)).card =
        ∑ l ∈ coverOfDir d,
          ((Q.offDiag.filter (fun pq ↦ pairDir pq.1 pq.2 = d)).filter
            (fun pq ↦ parallelThrough pq.1 d = l)).card :=
      Finset.card_eq_sum_card_fiberwise fun pq hpq ↦ by
        rcases Finset.mem_offDiag.mp (Finset.mem_filter.mp hpq).1 with ⟨hp, -, -⟩
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp)
    have hfiber_card : ∀ l ∈ coverOfDir d,
        ((Q.offDiag.filter (fun pq ↦ pairDir pq.1 pq.2 = d)).filter
          (fun pq ↦ parallelThrough pq.1 d = l)).card =
        (Q.filter (fun x ↦ parallelThrough x d = l)).offDiag.card := by
      intro l _
      congr 1; ext ⟨p, q⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨⟨hp, hq, hpq⟩, hdir⟩, rfl⟩
        rw [hpairDir hpq] at hdir
        have hl := lineOfNe_spec hpq
        have hline : parallelThrough p (directionOf (ℝ × ℝ) (lineOfNe hpq)) = lineOfNe hpq :=
          (eq_parallelThrough_iff.mpr ⟨hl.1, rfl⟩).symm
        refine ⟨⟨hp, rfl⟩, ⟨hq, ?_⟩, hpq⟩
        rw [← hdir, hline]
        exact (eq_parallelThrough_iff.mpr ⟨hl.2, rfl⟩).symm
      · rintro ⟨⟨hp, rfl⟩, ⟨hq, hq_eq⟩, hpq⟩
        have hq_mem : q ∈ parallelThrough p d := hq_eq ▸ mem_parallelThrough q d
        have hline : lineOfNe hpq = parallelThrough p d :=
          (lineOfNe_unique hpq (mem_parallelThrough p d) hq_mem).symm
        refine ⟨⟨⟨hp, hq, hpq⟩, ?_⟩, rfl⟩
        rw [hpairDir hpq, hline, directionOf_parallelThrough]
    have hsum_Z : ((Q.offDiag.filter (fun pq ↦ pairDir pq.1 pq.2 = d)).card : ℤ) =
        ∑ l ∈ coverOfDir d,
          ((Q.filter (fun x ↦ parallelThrough x d = l)).card : ℤ) *
            (((Q.filter (fun x ↦ parallelThrough x d = l)).card : ℤ) - 1) := by
      rw [hP_eq, Nat.cast_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hfiber_card l hl, Finset.offDiag_card]
      let s := (Q.filter (fun x ↦ parallelThrough x d = l)).card
      rw [Nat.cast_sub (Nat.le_mul_self s), Nat.cast_mul]; ring
    have hsum_lb : ∑ l ∈ coverOfDir d,
        ((4 : ℤ) * ((Q.filter (fun x ↦ parallelThrough x d = l)).card : ℤ) - 6) ≤
        ((Q.offDiag.filter (fun pq ↦ pairDir pq.1 pq.2 = d)).card : ℤ) := by
      rw [hsum_Z]
      exact Finset.sum_le_sum fun l _ ↦ by
        by_cases hs : ((Q.filter (fun x ↦ parallelThrough x d = l)).card : ℤ) ≤ 2 <;> nlinarith
    have hsum_eval : (∑ l ∈ coverOfDir d,
        ((4 : ℤ) * ((Q.filter (fun x ↦ parallelThrough x d = l)).card : ℤ) - 6)) =
        (4 : ℤ) * (Q.card : ℤ) - 6 * ((coverOfDir d).card : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
        ← Nat.cast_sum, ← hn_eq]; ring
    have hkdZ : ((coverOfDir d).card : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hkd
    linarith
  have hoff_card_eq : Q.offDiag.card =
      ∑ d ∈ D, (Q.offDiag.filter (fun pq ↦ pairDir pq.1 pq.2 = d)).card :=
    Finset.card_eq_sum_card_fiberwise fun pq hpq ↦ by
      obtain ⟨hp, hq, hpq'⟩ := Finset.mem_offDiag.mp hpq
      refine Finset.mem_coe.mpr ((determinedSlopeDirections_finite Q).mem_toFinset.mpr ?_)
      rw [hpairDir hpq']
      exact mem_determinedSlopeDirections_iff.mpr
        ⟨_, rfl, pq.1, hp, pq.2, hq, hpq', (lineOfNe_spec hpq').1, (lineOfNe_spec hpq').2⟩
  have hoff_card_Z : (Q.offDiag.card : ℤ) = (Q.card : ℤ) * ((Q.card : ℤ) - 1) := by
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self Q.card), Nat.cast_mul]; ring
  have htotal : (D.card : ℤ) * ((4 : ℤ) * (Q.card : ℤ) - 6 * (k : ℤ)) ≤
      (Q.card : ℤ) * ((Q.card : ℤ) - 1) := by
    rw [← hoff_card_Z, hoff_card_eq, Nat.cast_sum]
    have h1 := Finset.sum_le_sum hd_bound
    rwa [Finset.sum_const, nsmul_eq_mul] at h1
  have hD_lb : (Q.card : ℤ) - 1 ≤ (D.card : ℤ) := by
    have hU := ungar_slope_theorem_pred hnc
    rw [Set.ncard_eq_toFinset_card (determinedSlopeDirections Q)
      (determinedSlopeDirections_finite Q)] at hU
    change Q.card - 1 ≤ D.card at hU; omega
  have hpos : (0 : ℤ) < (4 : ℤ) * (Q.card : ℤ) - 6 * (k : ℤ) := by omega
  have hmul : ((Q.card : ℤ) - 1) * ((4 : ℤ) * (Q.card : ℤ) - 6 * (k : ℤ)) ≤
      (D.card : ℤ) * ((4 : ℤ) * (Q.card : ℤ) - 6 * (k : ℤ)) :=
    mul_le_mul_of_nonneg_right hD_lb hpos.le
  nlinarith

private lemma not_collinear_of_basis {Q : Finset (ℝ × ℝ)}
    (h00 : ((0 : ℝ), (0 : ℝ)) ∈ Q) (h10 : ((1 : ℝ), (0 : ℝ)) ∈ Q) (h01 : ((0 : ℝ), (1 : ℝ)) ∈ Q) :
    ¬ Collinear ℝ (Q : Set (ℝ × ℝ)) := by
  rw [collinear_iff_exists_normal]
  rintro ⟨u, hu, c, hmem⟩
  have h0 := hmem (0, 0) h00; have h1 := hmem (1, 0) h10; have h2 := hmem (0, 1) h01
  simp only [mul_zero, mul_one, add_zero, zero_add] at h0 h1 h2
  exact hu (Prod.ext (h1.trans h0.symm) (h2.trans h0.symm))

/-- Base witness: the right triangle `{(0, 0), (1, 0), (0, 1)}` is non-collinear, determines `3`
slope directions, and admits a parallel cover of cardinality `2 ≠ 3`. -/
theorem rightTriangle_slope_and_cover :
    let Q : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}
    ¬ Collinear ℝ (Q : Set (ℝ × ℝ)) ∧
      (determinedSlopeDirections Q).ncard = 3 ∧
      2 ∈ parallelCoverCardinalities Q \ {Q.card} := by
  classical
  intro Q
  have hcardQ : Q.card = 3 := by
    dsimp [Q]
    rw [Finset.card_insert_of_notMem (by norm_num [Prod.ext_iff]),
      Finset.card_insert_of_notMem (by norm_num [Prod.ext_iff]), Finset.card_singleton]
  refine ⟨not_collinear_of_basis (by simp [Q]) (by simp [Q]) (by simp [Q]), ?_, ?_⟩
  · rw [← shear_preserves_ncard_directions Q 2]
    let Q' : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (2, 1)}
    have hQ'eq : Q.image (shearEquiv 2) = Q' := by
      ext p; simp only [Q, Q', Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        shearEquiv_apply]
      constructor
      · rintro ⟨q, rfl | rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨(0, 0), Or.inl rfl, by simp⟩
        · exact ⟨(1, 0), Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨(0, 1), Or.inr (Or.inr rfl), by ext <;> norm_num⟩
    have hx' : Set.InjOn Prod.fst (Q' : Set (ℝ × ℝ)) := by
      intro p hp q hq hfst
      simp only [Q', Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | rfl | norm_num at hfst
    rw [hQ'eq, ncard_directions_eq_card_slopeFinset hx']
    have hS : slopeFinset Q' = {0, -1 / 2, -1} := by
      apply Finset.Subset.antisymm
      · refine slopeFinset_subset_of_forall fun p hp q hq hpq ↦ ?_
        simp only [Q', Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        all_goals first | exact False.elim (hpq rfl) | (simp only [ptSlope_apply]; norm_num)
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · have hpt : ptSlope (0, 0) (1, 0) = 0 := by simp only [ptSlope_apply]; norm_num
          exact hpt ▸ mem_slopeFinset_of_ne (by simp [Q']) (by simp [Q']) (by norm_num)
        · rcases Finset.mem_insert.mp hs with rfl | hs
          · have hpt : ptSlope (0, 0) (2, 1) = -1 / 2 := by simp only [ptSlope_apply]; norm_num
            exact hpt ▸ mem_slopeFinset_of_ne (by simp [Q']) (by simp [Q']) (by norm_num)
          · rw [Finset.mem_singleton.mp hs]
            have hpt : ptSlope (1, 0) (2, 1) = -1 := by simp only [ptSlope_apply]; norm_num
            exact hpt ▸ mem_slopeFinset_of_ne (by simp [Q']) (by simp [Q']) (by norm_num)
    rw [hS, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  · refine ⟨mem_parallelCoverCardinalities_iff_exists_normal.mpr ⟨(1, 0), by simp, ?_⟩, ?_⟩
    · have himg : Q.image (fun p : ℝ × ℝ ↦ 1 * p.1 + 0 * p.2) = {0, 1} := by
        ext x; simp only [Q, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨p, rfl | rfl | rfl, rfl⟩ <;> norm_num
        · rintro (rfl | rfl)
          · exact ⟨(0, 0), Or.inl rfl, by norm_num⟩
          · exact ⟨(1, 0), Or.inr (Or.inl rfl), by norm_num⟩
      rw [himg, Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
    · simp [hcardQ]

/-- Sharpness witness: the unit square `{(0, 0), (1, 0), (0, 1), (1, 1)}` is non-collinear,
determines `4 = 2 * (4 / 2)` slope directions (attaining Ungar's bound), and admits a parallel
cover of cardinality `3 ≠ 4`. -/
theorem unitSquare_slope_and_cover :
    let Q : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
    ¬ Collinear ℝ (Q : Set (ℝ × ℝ)) ∧
      (determinedSlopeDirections Q).ncard = 4 ∧
      (determinedSlopeDirections Q).ncard = 2 * (Q.card / 2) ∧
      3 ∈ parallelCoverCardinalities Q \ {Q.card} := by
  classical
  intro Q
  have hcardQ : Q.card = 4 := by
    dsimp [Q]
    rw [Finset.card_insert_of_notMem (by norm_num [Prod.ext_iff]),
      Finset.card_insert_of_notMem (by norm_num [Prod.ext_iff]),
      Finset.card_insert_of_notMem (by norm_num [Prod.ext_iff]), Finset.card_singleton]
  have hncard : (determinedSlopeDirections Q).ncard = 4 := by
    rw [← shear_preserves_ncard_directions Q 2]
    let Q' : Finset (ℝ × ℝ) := {(0, 0), (1, 0), (2, 1), (3, 1)}
    have hQ'eq : Q.image (shearEquiv 2) = Q' := by
      ext p; simp only [Q, Q', Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        shearEquiv_apply]
      constructor
      · rintro ⟨q, rfl | rfl | rfl | rfl, rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inl (by simp))
        · exact Or.inr (Or.inr (Or.inl (by ext <;> norm_num)))
        · exact Or.inr (Or.inr (Or.inr (by ext <;> norm_num)))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨(0, 0), Or.inl rfl, by simp⟩
        · exact ⟨(1, 0), Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨(0, 1), Or.inr (Or.inr (Or.inl rfl)), by ext <;> norm_num⟩
        · exact ⟨(1, 1), Or.inr (Or.inr (Or.inr rfl)), by ext <;> norm_num⟩
    have hx' : Set.InjOn Prod.fst (Q' : Set (ℝ × ℝ)) := by
      intro p hp q hq hfst
      simp only [Q', Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
        first | rfl | norm_num at hfst
    rw [hQ'eq, ncard_directions_eq_card_slopeFinset hx']
    have hS : slopeFinset Q' = {0, -1, -1 / 2, -1 / 3} := by
      apply Finset.Subset.antisymm
      · refine slopeFinset_subset_of_forall fun p hp q hq hpq ↦ ?_
        simp only [Q', Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
        all_goals first | exact False.elim (hpq rfl) | (simp only [ptSlope_apply]; norm_num)
      · intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hs
        · have hpt : ptSlope (0, 0) (1, 0) = 0 := by simp only [ptSlope_apply]; norm_num
          exact hpt ▸ mem_slopeFinset_of_ne (by simp [Q']) (by simp [Q']) (by norm_num)
        · rcases Finset.mem_insert.mp hs with rfl | hs
          · have hpt : ptSlope (1, 0) (2, 1) = -1 := by simp only [ptSlope_apply]; norm_num
            exact hpt ▸ mem_slopeFinset_of_ne (by simp [Q']) (by simp [Q']) (by norm_num)
          · rcases Finset.mem_insert.mp hs with rfl | hs
            · have hpt : ptSlope (0, 0) (2, 1) = -1 / 2 := by simp only [ptSlope_apply]; norm_num
              exact hpt ▸ mem_slopeFinset_of_ne (by simp [Q']) (by simp [Q']) (by norm_num)
            · rw [Finset.mem_singleton.mp hs]
              have hpt : ptSlope (0, 0) (3, 1) = -1 / 3 := by simp only [ptSlope_apply]; norm_num
              exact hpt ▸ mem_slopeFinset_of_ne (by simp [Q']) (by simp [Q']) (by norm_num)
    rw [hS, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  refine ⟨not_collinear_of_basis (by simp [Q]) (by simp [Q]) (by simp [Q]),
    hncard, by rw [hncard, hcardQ], ?_⟩
  refine ⟨mem_parallelCoverCardinalities_iff_exists_normal.mpr ⟨(1, 1), by simp, ?_⟩, ?_⟩
  · have himg : Q.image (fun p : ℝ × ℝ ↦ 1 * p.1 + 1 * p.2) = {0, 1, 2} := by
      ext x; simp only [Q, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩ <;> norm_num
      · rintro (rfl | rfl | rfl)
        · exact ⟨(0, 0), Or.inl rfl, by norm_num⟩
        · exact ⟨(1, 0), Or.inr (Or.inl rfl), by norm_num⟩
        · exact ⟨(1, 1), Or.inr (Or.inr (Or.inr rfl)), by norm_num⟩
    rw [himg, Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  · simp [hcardQ]

end EuclideanGeometry

end
