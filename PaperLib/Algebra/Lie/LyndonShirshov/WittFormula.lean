module

public import PaperLib.Algebra.Lie.LyndonShirshov.FreeBasis
public import PaperLib.GroupTheory.FreeGroup.WittFormula
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import TauCeti.Algebra.Lie.Free.LowerCentral

import Mathlib.Algebra.Lie.Solvable
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Witt's Dimension Formula for Free Lie Algebras

This module proves **Witt's dimension formula** for the homogeneous components and lower central
quotients of a free Lie algebra `FreeLieAlgebra R X` over a finite linearly ordered alphabet `X`,
connecting the non-associative Lyndon--Shirshov basis `FreeLieAlgebra.nlswBasis` with the
Necklace/Lyndon enumeration `List.lyndonWords` and `FreeGroup.wittNecklace`:

1. **Lyndon word count (`List.card_lyndonWords_eq_wittNecklace`)**: for any finite linearly ordered
   alphabet `α` of cardinality `n` and any positive length `d > 0`, the number of Lyndon words of
   length `d` equals `FreeGroup.wittNecklace n d = (1 / d) * ∑ r ∣ d, μ r * n^(d / r)`.
2. **Homogeneous basis and rank (`FreeLieAlgebra.homogeneousSubmoduleBasis`)**: restricting the
   non-associative Lyndon--Shirshov basis `FreeLieAlgebra.nlswBasis R X` to trees of length `d`
   yields an explicit `R`-module basis for `TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d` over
   any commutative ring `R`, proving `finrank R (homogeneousSubmodule R X d) = wittNecklace |X| d`.
3. **Lower central series quotients (`FreeLieAlgebra.lowerCentralQuotientEquivHomogeneous`,
   `FreeLieAlgebra.finrank_lowerCentralSeries_quotient`,
   `FreeLieAlgebra.finrank_derivedSeries_quot_lowerCentralSeries`)**: identifying each lower central
   quotient `γ_d(F) ⧸ γ_{d+1}(F)` with `homogeneousSubmodule R X d` and deducing the cumulative
   dimension formula `dim (F^2 ⧸ F^{c+2}) = ∑ j ∈ Icc 1 c, wittNecklace |X| (j + 1)` over a
   field `k`.

## Main declarations

* `FreeMagma.length_eq_yield_length`: equality `t.length = t.yield.toList.length`.
* `List.card_lyndonWords_eq_wittNecklace`, `List.cast_card_lyndonWords_eq_wittRat`: Witt's
  necklace/Möbius count of Lyndon words of positive length `d`.
* `FreeLieAlgebra.homogeneousSubmoduleBasis`, `FreeLieAlgebra.homogeneousSubmoduleBasis_apply`:
  explicit `R`-module basis of `TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d`.
* `FreeLieAlgebra.finrank_homogeneousSubmodule_eq_card_lyndonWords`,
  `FreeLieAlgebra.finrank_homogeneousSubmodule`: dimension of `homogeneousSubmodule R X d`.
* `FreeLieAlgebra.lowerCentralQuotientEquivHomogeneous`,
  `FreeLieAlgebra.finrank_lowerCentralSeries_quotient`,
  `FreeLieAlgebra.finrank_lowerCentralSeries_quotient_eq_wittRat`,
  `FreeLieAlgebra.finrank_derivedSeries_quot_lowerCentralSeries`: lower central quotient
  identifications and cumulative nilpotent Witt dimension sums.
* `FreeLieAlgebra.finrank_homogeneousSubmodule_fin_two_three`,
  `FreeLieAlgebra.finrank_lowerCentralSeries_quotient_fin_two_two`: concrete binary witnesses.

## References

* Peyman Niroomand, Francesco G. Russo, *Estimations of the low dimensional homology of Lie
  algebras with large abelian ideals*, arXiv:1302.6728 (2013) (source licensed under CC BY 3.0).
-/

public section

universe uR uX

namespace FreeMagma

/-- The magma leaf-count `t.length` coincides with the list length of its associative yield
`t.yield`. -/
theorem length_eq_yield_length {X : Type uX} (t : FreeMagma X) :
    t.length = t.yield.toList.length := by
  induction t using FreeMagma.recOnMul with
  | ih1 x => simp [FreeMagma.length, FreeMagma.yield_of]
  | ih2 u v ihu ihv => simp [FreeMagma.length, FreeMagma.yield_mul, ihu, ihv]

end FreeMagma

namespace List

section LyndonCount

private lemma isPrimitive_rotate {α : Type*} {l : List α} (hl : IsPrimitive l) (k : ℕ) :
    IsPrimitive (l.rotate k) := by
  rw [isPrimitive_iff] at hl ⊢
  refine ⟨by simp [hl.1], fun m hm0 hm hrot ↦ ?_⟩
  rw [List.length_rotate] at hm
  rw [List.rotate_rotate] at hrot
  have hback := congrArg (fun u : List α ↦ u.rotate (l.length - k % l.length)) hrot
  rw [List.rotate_rotate, List.rotate_rotate] at hback
  have hl_pos : 0 < l.length := List.length_pos_of_ne_nil hl.1
  have hdiv : l.length ∣ k + (l.length - k % l.length) := by
    refine ⟨k / l.length + 1, ?_⟩
    have hdm := Nat.div_add_mod k l.length
    have hlt := Nat.mod_lt k hl_pos
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h1 : l.rotate (k + m + (l.length - k % l.length)) = l.rotate m := by
    rw [← List.rotate_mod l (k + m + (l.length - k % l.length)), ← List.rotate_mod l m,
      Nat.add_right_comm k m, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add, Nat.mod_mod]
  have h2 : l.rotate (k + (l.length - k % l.length)) = l := by
    rw [← List.rotate_mod l (k + (l.length - k % l.length)),
      Nat.mod_eq_zero_of_dvd hdiv, List.rotate_zero]
  rw [h1, h2] at hback
  exact hl.2 m hm0 hm hback

private lemma list_ofFn_shiftWord {α : Type*} {d : ℕ} (hd : 0 < d) (k : ℕ) (w : Fin d → α) :
    List.ofFn (fun i : Fin d ↦ w ⟨(i.val + k) % d, Nat.mod_lt _ hd⟩) = (List.ofFn w).rotate k := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.length_ofFn] at hi1
    rw [List.getElem_ofFn, List.getElem_rotate, List.getElem_ofFn]
    congr 1
    ext
    simp [List.length_ofFn]

/-- **Witt's Lyndon word enumeration**: for every finite linearly ordered alphabet `α` and every
`d > 0`, `(List.lyndonWords α d).card = FreeGroup.wittNecklace (Fintype.card α) d`. -/
theorem card_lyndonWords_eq_wittNecklace (α : Type*) [Fintype α] [LinearOrder α]
    {d : ℕ} (hd : 0 < d) :
    (lyndonWords α d).card = FreeGroup.wittNecklace (Fintype.card α) d := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let S := lyndonWords α d ×ˢ (Finset.univ : Finset (Fin d))
  let T := FreeGroup.aperiodicWords (Fintype.card α) hd d
  let f : (p : List α × Fin d) → p ∈ S → (Fin d → Fin (Fintype.card α)) :=
    fun p hp j ↦
      have hlen : p.1.length = d := (mem_lyndonWords_iff.mp (Finset.mem_product.mp hp).1).1
      e ((p.1.rotate p.2.val)[j.val]'(by rw [List.length_rotate, hlen]; exact j.isLt))
  have hf_mem : ∀ p hp, f p hp ∈ T := by
    intro ⟨w, k⟩ hp
    have hmem := (Finset.mem_product.mp hp).1
    obtain ⟨hlen, hw⟩ := mem_lyndonWords_iff.mp hmem
    have hprim : IsPrimitive (w.rotate k.val) := isPrimitive_rotate hw.isPrimitive k.val
    rw [FreeGroup.mem_aperiodicWords]
    refine Nat.dvd_antisymm (FreeGroup.minPeriod_dvd_self hd _) ?_
    by_contra hnot
    have hle := Nat.le_of_dvd hd (FreeGroup.minPeriod_dvd_self hd (f (w, k) hp))
    have hlt : FreeGroup.minPeriod hd (f (w, k) hp) < d :=
      lt_of_le_of_ne hle fun heq ↦ hnot (by rw [heq])
    have hfix := FreeGroup.shiftWord_minPeriod hd (f (w, k) hp)
    set m := FreeGroup.minPeriod hd (f (w, k) hp)
    have hm0 : 0 < m := FreeGroup.minPeriod_pos hd _
    have hrot : (w.rotate k.val).rotate m = w.rotate k.val := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rw [List.length_rotate, List.length_rotate, hlen] at hi1
        have hpt := congrFun hfix ⟨i, hi1⟩
        rw [FreeGroup.shiftWord_apply] at hpt
        have hpt' := e.injective hpt
        simp only [List.getElem_rotate, List.length_rotate, hlen] at hpt' ⊢
        exact hpt'
    exact (isPrimitive_iff.mp hprim).2 m hm0 (by rw [List.length_rotate, hlen]; exact hlt) hrot
  have hf_inj : ∀ p₁ hp₁ p₂ hp₂, f p₁ hp₁ = f p₂ hp₂ → p₁ = p₂ := by
    intro ⟨w₁, k₁⟩ hp₁ ⟨w₂, k₂⟩ hp₂ hfeq
    obtain ⟨hlen₁, hw₁⟩ := mem_lyndonWords_iff.mp (Finset.mem_product.mp hp₁).1
    obtain ⟨hlen₂, hw₂⟩ := mem_lyndonWords_iff.mp (Finset.mem_product.mp hp₂).1
    have hrot_eq : w₁.rotate k₁.val = w₂.rotate k₂.val := by
      apply List.ext_getElem
      · simp [hlen₁, hlen₂]
      · intro i hi1 hi2
        rw [List.length_rotate, hlen₁] at hi1
        exact e.injective (congrFun hfeq ⟨i, hi1⟩)
    have hw_rot : ∀ (u v : List α) {a b : ℕ}, u.length = d → v.length = d →
        a < d → b < d → u.rotate a = v.rotate b →
        v ∈ (List.range u.length).map u.rotate := by
      intro u v a b hua hvb ha hb hro
      have hback := congrArg (fun l : List α ↦ l.rotate (d - b)) hro
      rw [List.rotate_rotate, List.rotate_rotate] at hback
      have hvb_eq : v.rotate (b + (d - b)) = v := by
        rw [Nat.add_sub_cancel' hb.le, ← hvb, List.rotate_length]
      rw [hvb_eq] at hback
      rw [← hback, ← List.rotate_mod, hua]
      refine List.mem_map.mpr ⟨(a + (d - b)) % d, ?_, rfl⟩
      rw [List.mem_range]
      exact Nat.mod_lt _ hd
    have hw₁₂ : w₁ = w₂ := by
      by_contra hne
      have h12 : w₁ < w₂ :=
        (isLyndon_iff_unique_min_rotation.mp hw₁).2.1 w₂
          (hw_rot w₁ w₂ hlen₁ hlen₂ k₁.isLt k₂.isLt hrot_eq) (Ne.symm hne)
      have h21 : w₂ < w₁ :=
        (isLyndon_iff_unique_min_rotation.mp hw₂).2.1 w₁
          (hw_rot w₂ w₁ hlen₂ hlen₁ k₂.isLt k₁.isLt hrot_eq.symm) hne
      exact lt_asymm h12 h21
    subst hw₁₂
    have hk_aux : ∀ (a b : Fin d), a.val < b.val → w₁.rotate a.val = w₁.rotate b.val → False := by
      intro a b hlt hro
      have hback := congrArg (fun l : List α ↦ l.rotate (d - a.val)) hro
      rw [List.rotate_rotate, List.rotate_rotate, Nat.add_sub_cancel' a.isLt.le] at hback
      have hrot_d : w₁.rotate d = w₁ := hlen₁ ▸ List.rotate_length w₁
      rw [hrot_d] at hback
      have hrot_m : w₁.rotate (b.val - a.val) = w₁ := by
        have hmod : (b.val + (d - a.val)) % w₁.length = b.val - a.val := by
          have : b.val + (d - a.val) = d + (b.val - a.val) := by omega
          rw [this, hlen₁, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [← List.rotate_mod w₁ (b.val + (d - a.val)), hmod] at hback
        exact hback.symm
      exact (isPrimitive_iff.mp hw₁.isPrimitive).2 (b.val - a.val)
        (Nat.sub_pos_of_lt hlt) (by omega) hrot_m
    have hk_eq : k₁ = k₂ := by
      apply Fin.ext
      rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
      · exact False.elim (hk_aux k₁ k₂ hlt hrot_eq)
      · exact heq
      · exact False.elim (hk_aux k₂ k₁ hgt hrot_eq.symm)
    exact Prod.ext rfl hk_eq
  have hf_surj : ∀ u ∈ T, ∃ p, ∃ hp : p ∈ S, f p hp = u := by
    intro u hu
    rw [FreeGroup.mem_aperiodicWords] at hu
    let l : List α := List.ofFn fun j : Fin d ↦ e.symm (u j)
    have hl_len : l.length = d := by simp [l]
    have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (hl_len ▸ hd)
    have hl_prim : IsPrimitive l := by
      rw [isPrimitive_iff]
      refine ⟨hl_ne, fun m hm0 hm hrot ↦ ?_⟩
      rw [hl_len] at hm
      have hfix : FreeGroup.shiftWord hd m u = u := by
        funext i
        have hget : (l.rotate m)[i.val]'(by rw [List.length_rotate, hl_len]; exact i.isLt) =
            l[i.val]'(by rw [hl_len]; exact i.isLt) := by
          simp only [hrot]
        rw [List.getElem_rotate] at hget
        dsimp only [l] at hget
        rw [List.getElem_ofFn, List.getElem_ofFn] at hget
        simp only [List.length_ofFn] at hget
        have hpt := e.symm.injective hget
        rw [FreeGroup.shiftWord_apply]
        exact hpt
      have hdvd : FreeGroup.minPeriod hd u ∣ m := (FreeGroup.minPeriod_dvd_iff hd u m).mpr hfix
      rw [hu] at hdvd
      exact absurd (Nat.le_of_dvd hm0 hdvd) (not_le_of_gt hm)
    let rots : Finset (List α) := (Finset.range d).image l.rotate
    have hrots_ne : rots.Nonempty := ⟨l.rotate 0, Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr hd, rfl⟩⟩
    let w : List α := rots.min' hrots_ne
    have hw_mem_rots : w ∈ rots := Finset.min'_mem rots hrots_ne
    obtain ⟨k, hk_range, hw_eq⟩ := Finset.mem_image.mp hw_mem_rots
    have hk_lt : k < d := Finset.mem_range.mp hk_range
    have hw_len : w.length = d := by rw [← hw_eq, List.length_rotate, hl_len]
    have hw_prim : IsPrimitive w := hw_eq ▸ isPrimitive_rotate hl_prim k
    have hw_lyndon : IsLyndon w := by
      refine isLyndon_iff_isPrimitive_and_lt_rotation.mpr ⟨hw_prim, fun y hy hne ↦ ?_⟩
      obtain ⟨r, hr, hy_eq⟩ := List.mem_map.mp hy
      have hy_rots : y ∈ rots := by
        rw [← hy_eq, ← hw_eq, List.rotate_rotate, ← List.rotate_mod l (k + r), hl_len]
        exact Finset.mem_image.mpr ⟨(k + r) % d, Finset.mem_range.mpr (Nat.mod_lt _ hd), rfl⟩
      exact lt_of_le_of_ne (Finset.min'_le rots y hy_rots) hne.symm
    let r : Fin d := ⟨(d - k) % d, Nat.mod_lt _ hd⟩
    have hp_mem : (w, r) ∈ S := Finset.mem_product.mpr
      ⟨mem_lyndonWords_iff.mpr ⟨hw_len, hw_lyndon⟩, Finset.mem_univ _⟩
    refine ⟨(w, r), hp_mem, funext fun j ↦ ?_⟩
    have hw_rot_r : w.rotate r.val = l := by
      rw [← hw_eq, List.rotate_rotate, ← List.rotate_mod l (k + r.val), hl_len]
      have hmod : (k + (d - k) % d) % d = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' hk_lt.le, Nat.mod_self]
      change l.rotate ((k + (d - k) % d) % d) = l
      rw [hmod, List.rotate_zero]
    have hget : (w.rotate r.val)[j.val]'(by rw [List.length_rotate, hw_len]; exact j.isLt) =
        e.symm (u j) := by
      have hget' : (w.rotate r.val)[j.val]'(by rw [List.length_rotate, hw_len]; exact j.isLt) =
          l[j.val]'(by rw [hl_len]; exact j.isLt) := by
        simp [hw_rot_r]
      rw [hget']
      dsimp only [l]
      rw [List.getElem_ofFn]
    exact (congrArg e hget).trans (e.apply_symm_apply (u j))
  have hcard : S.card = T.card := Finset.card_bij f hf_mem hf_inj hf_surj
  have hS : S.card = (lyndonWords α d).card * d := by
    simp [S, Finset.card_product]
  have hT_int : ((T.card : ℕ) : ℤ) = (d : ℤ) * (FreeGroup.wittNecklace (Fintype.card α) d : ℤ) := by
    rw [← FreeGroup.wittSum_eq_card_aperiodicWords (Fintype.card α) hd,
      FreeGroup.wittSum_eq_mul_wittNecklace]
  have hT : T.card = d * FreeGroup.wittNecklace (Fintype.card α) d := by exact_mod_cast hT_int
  have hmul : (lyndonWords α d).card * d = FreeGroup.wittNecklace (Fintype.card α) d * d := by
    rw [← hS, hcard, hT, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hd hmul

/-- Rational Möbius form of Witt's Lyndon word enumeration for `d > 0`. -/
theorem cast_card_lyndonWords_eq_wittRat (α : Type*) [Fintype α] [LinearOrder α]
    {d : ℕ} (hd : 0 < d) :
    ((lyndonWords α d).card : ℚ) = FreeGroup.wittRat (Fintype.card α) d := by
  rw [card_lyndonWords_eq_wittNecklace α hd, FreeGroup.cast_wittNecklace_eq_wittRat]

end LyndonCount

end List

namespace FreeLieAlgebra

section HomogeneousWitt

private lemma word_nlsw_mem_homogeneousSubmodule (R : Type uR) [CommRing R]
    {X : Type uX} [LinearOrder X] (d : ℕ)
    (t : {t : {t : FreeMagma X // t.IsNLSW} // t.val.length = d}) :
    TauCeti.FreeLieAlgebra.word R t.val.val ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d :=
        by
  simpa [t.property] using TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule R t.val.val

/-- **Explicit Lyndon--Shirshov homogeneous basis**: over any commutative ring `R` and linearly
ordered alphabet `X`, the non-associative Lyndon--Shirshov elements of degree `d` form an
`R`-module basis of `TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d`. -/
noncomputable def homogeneousSubmoduleBasis (R : Type uR) [CommRing R]
    (X : Type uX) [LinearOrder X] (d : ℕ) :
    Module.Basis {t : {t : FreeMagma X // t.IsNLSW} // t.val.length = d} R
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d) := by
  classical
  let v : {t : {t : FreeMagma X // t.IsNLSW} // t.val.length = d} →
      TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d :=
    fun t ↦ ⟨TauCeti.FreeLieAlgebra.word R t.val.val, word_nlsw_mem_homogeneousSubmodule R d t⟩
  have hli : LinearIndependent R v := by
    have hcomp : ((TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d).subtype ∘ v) =
        fun t : {t : {t : FreeMagma X // t.IsNLSW} // t.val.length = d} ↦
          nlswBasis R X t.val := by
      funext t
      exact (nlswBasis_apply t.val).symm
    have hli_nl : LinearIndependent R
        (fun t : {t : {t : FreeMagma X // t.IsNLSW} // t.val.length = d} ↦
          nlswBasis R X t.val) :=
      (nlswBasis R X).linearIndependent.comp Subtype.val Subtype.coe_injective
    rw [← hcomp] at hli_nl
    exact LinearIndependent.of_comp _ hli_nl
  have hsp : ⊤ ≤ Submodule.span R (Set.range v) := by
    rintro ⟨x, hx⟩ _
    let r := (nlswBasis R X).repr x
    let s := r.support
    have hx_sum : ∑ t ∈ s, r t • TauCeti.FreeLieAlgebra.word R t.val = x := by
      have hrepr := (nlswBasis R X).linearCombination_repr x
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, nlswBasis_apply] at hrepr
      exact hrepr
    let part : ℕ → FreeLieAlgebra R X :=
      fun n ↦ ∑ t ∈ s.filter (fun t ↦ t.val.length = n), r t • TauCeti.FreeLieAlgebra.word R t.val
    have hpart_mem : ∀ n, part n ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R X n := by
      intro n
      refine Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ ?_
      have hlen : t.val.length = n := (Finset.mem_filter.mp ht).2
      exact hlen ▸ TauCeti.FreeLieAlgebra.word_mem_homogeneousSubmodule R t.val
    let S' : Finset ℕ := insert d (s.image fun t ↦ t.val.length)
    let u : ℕ → FreeLieAlgebra R X := fun n ↦ if n = d then part d - x else part n
    have hu_mem : ∀ n ∈ S', u n ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R X n := by
      intro n _
      by_cases hnd : n = d
      · subst hnd; simpa [u] using Submodule.sub_mem _ (hpart_mem n) hx
      · simpa [u, hnd] using hpart_mem n
    have hsum_part : ∑ n ∈ S', part n = x := by
      have hfib : (∑ n ∈ s.image (fun t ↦ t.val.length), part n) =
          ∑ t ∈ s, r t • TauCeti.FreeLieAlgebra.word R t.val := by
        simpa [part] using (Finset.sum_fiberwise_of_maps_to
          (s := s) (t := s.image fun t : {t : FreeMagma X // t.IsNLSW} ↦ t.val.length)
          (g := fun t : {t : FreeMagma X // t.IsNLSW} ↦ t.val.length)
          (fun _ ht ↦ Finset.mem_image_of_mem _ ht)
          (fun t ↦ r t • TauCeti.FreeLieAlgebra.word R t.val))
      by_cases hd_mem : d ∈ s.image (fun t ↦ t.val.length)
      · dsimp only [S']; rw [Finset.insert_eq_of_mem hd_mem, hfib, hx_sum]
      · have hpart_d0 : part d = 0 := by
          have hempty : s.filter (fun t ↦ t.val.length = d) = ∅ := by
            ext t
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro ht hlen
            exact hd_mem (Finset.mem_image.mpr ⟨t, ht, hlen⟩)
          simp [part, hempty]
        dsimp only [S']; rw [Finset.sum_insert hd_mem, hpart_d0, zero_add, hfib, hx_sum]
    have hu_sum : ∑ n ∈ S', u n = 0 := by
      rw [← Finset.add_sum_erase S' u (Finset.mem_insert_self d _)]
      have hrest : ∑ n ∈ S'.erase d, u n = ∑ n ∈ S'.erase d, part n :=
        Finset.sum_congr rfl fun n hn ↦ by
          have hne : n ≠ d := (Finset.mem_erase.mp hn).1
          simp [u, hne]
      rw [hrest, show u d = part d - x from by simp [u], sub_add_eq_add_sub,
        Finset.add_sum_erase S' part (Finset.mem_insert_self d _), hsum_part, sub_self]
    have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule_iSupIndep R X) S' u hu_mem hu_sum
    have hud0 : u d = 0 := hind d (Finset.mem_insert_self d _)
    have hx_part : part d = x := sub_eq_zero.mp (by simpa [u] using hud0)
    have hsub_sum : (⟨x, hx⟩ : TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d) =
        ∑ t ∈ (s.filter (fun t ↦ t.val.length = d)).attach,
          r t.val • v ⟨t.val, (Finset.mem_filter.mp t.property).2⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, v]
      rw [← hx_part]
      exact (Finset.sum_attach (s.filter (fun t ↦ t.val.length = d))
        fun t ↦ r t • TauCeti.FreeLieAlgebra.word R t.val).symm
    rw [hsub_sum]
    exact Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t.val,
          (Finset.mem_filter.mp t.property).2⟩, rfl⟩)
  exact Module.Basis.mk hli hsp

/-- Evaluation of `FreeLieAlgebra.homogeneousSubmoduleBasis R X d` at an index `t`. -/
@[simp]
theorem homogeneousSubmoduleBasis_apply (R : Type uR) [CommRing R]
    (X : Type uX) [LinearOrder X] (d : ℕ)
    (t : {t : {t : FreeMagma X // t.IsNLSW} // t.val.length = d}) :
    (homogeneousSubmoduleBasis R X d t : FreeLieAlgebra R X) =
      TauCeti.FreeLieAlgebra.word R t.val.val := by
  simp [homogeneousSubmoduleBasis]

private def homogeneousBasisIndexEquivLyndon (X : Type uX) [Fintype X] [LinearOrder X] (d : ℕ) :
    {t : {t : FreeMagma X // t.IsNLSW} // t.val.length = d} ≃
      ↥(List.lyndonWords (OrderDual X) d : Finset (List (OrderDual X))) where
  toFun t :=
    ⟨(t.val.val.yield.toList).map OrderDual.toDual, List.mem_lyndonWords_iff.mpr
      ⟨by simp [← FreeMagma.length_eq_yield_length, t.property],
        FreeMonoid.isALSW_iff_list_isLyndon.mp t.val.property.isALSW⟩⟩
  invFun l :=
    let w : FreeMonoid X := FreeMonoid.ofList (l.val.map OrderDual.ofDual)
    have hly : List.IsLyndon l.val := (List.mem_lyndonWords_iff.mp l.property).2
    have hlen : l.val.length = d := (List.mem_lyndonWords_iff.mp l.property).1
    have hal : FreeMonoid.IsALSW w := FreeMonoid.isALSW_iff_list_isLyndon.mpr <| by
      simpa [w, List.map_map] using hly
    let t := (FreeMagma.nlswEquivAlsw X).symm ⟨w, hal⟩
    ⟨t, by
      have hy : t.val.yield = w := FreeMonoid.yield_stdBracket hal.ne_one
      rw [FreeMagma.length_eq_yield_length, hy]
      simpa [w] using hlen⟩
  left_inv t := by
    apply Subtype.ext
    apply (FreeMagma.nlswEquivAlsw X).injective
    rw [(FreeMagma.nlswEquivAlsw X).apply_symm_apply]
    apply Subtype.ext
    simp [List.map_map]
  right_inv l := by
    apply Subtype.ext
    have hal : FreeMonoid.IsALSW (FreeMonoid.ofList (l.val.map OrderDual.ofDual)) :=
      FreeMonoid.isALSW_iff_list_isLyndon.mpr <| by simpa [List.map_map] using
        (List.mem_lyndonWords_iff.mp l.property).2
    change ((((FreeMagma.nlswEquivAlsw X).symm ⟨FreeMonoid.ofList (l.val.map OrderDual.ofDual),
      hal⟩).val.yield).toList).map OrderDual.toDual = l.val
    rw [FreeMagma.nlswEquivAlsw_symm_apply, FreeMonoid.yield_stdBracket hal.ne_one]
    simp [List.map_map]

/-- Dimension of the homogeneous component `homogeneousSubmodule R X d` in terms of Lyndon
words over `OrderDual X`. -/
theorem finrank_homogeneousSubmodule_eq_card_lyndonWords (R : Type uR) [CommRing R]
    [StrongRankCondition R] (X : Type uX) [Fintype X] [LinearOrder X] (d : ℕ) :
    Module.finrank R (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d) =
      (List.lyndonWords (OrderDual X) d).card := by
  classical
  let e := homogeneousBasisIndexEquivLyndon X d
  let _ : Fintype {t : {t : FreeMagma X // t.IsNLSW} // t.val.length = d} :=
    Fintype.ofEquiv _ e.symm
  rw [Module.finrank_eq_card_basis (homogeneousSubmoduleBasis R X d), Fintype.card_congr e,
    Fintype.card_coe]

/-- **Witt's dimension formula for homogeneous pieces**: for any commutative ring `R` with strong
rank condition, finite linearly ordered alphabet `X`, and `d > 0`,
`dim (homogeneousSubmodule R X d) = FreeGroup.wittNecklace (Fintype.card X) d`. -/
theorem finrank_homogeneousSubmodule (R : Type uR) [CommRing R] [StrongRankCondition R]
    (X : Type uX) [Fintype X] [LinearOrder X] {d : ℕ} (hd : 0 < d) :
    Module.finrank R (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d) =
      FreeGroup.wittNecklace (Fintype.card X) d := by
  rw [finrank_homogeneousSubmodule_eq_card_lyndonWords R X d,
    List.card_lyndonWords_eq_wittNecklace (OrderDual X) hd, Fintype.card_orderDual]

/-- **Lower central quotient identification**: for any commutative ring `R`, alphabet `X`, and
`d > 0`, the lower central quotient `γ_d(F) ⧸ γ_{d+1}(F)` (in 0-based Mathlib indexing,
`lowerCentralSeries R F F (d - 1) ⧸ lowerCentralSeries R F F d`) is canonically `R`-linearly
isomorphic to `TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d`. -/
noncomputable def lowerCentralQuotientEquivHomogeneous (R : Type uR) [CommRing R]
    (X : Type uX) {d : ℕ} (hd : 0 < d) :
    (↥(LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
        (FreeLieAlgebra R X) (d - 1)).toSubmodule ⧸
        ((LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
            (FreeLieAlgebra R X) d).toSubmodule.comap
          (LieModule.lowerCentralSeries R (FreeLieAlgebra R X) (FreeLieAlgebra R X)
            (d - 1)).toSubmodule.subtype)) ≃ₗ[R]
      TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d := by
  let H := TauCeti.FreeLieAlgebra.homogeneousSubmodule R X
  let Lprev := (LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
    (FreeLieAlgebra R X) (d - 1)).toSubmodule
  let Lcurr := (LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
    (FreeLieAlgebra R X) d).toSubmodule
  have hsup : H d ⊔ Lcurr = Lprev := by
    change H d ⊔ (LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
        (FreeLieAlgebra R X) d).toSubmodule =
      (LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
        (FreeLieAlgebra R X) (d - 1)).toSubmodule
    rw [TauCeti.FreeLieAlgebra.lowerCentralSeries_toSubmodule_eq_iSup R d,
      TauCeti.FreeLieAlgebra.lowerCentralSeries_toSubmodule_eq_iSup R (d - 1)]
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · exact le_iSup_of_le d (le_iSup_of_le (Nat.sub_lt hd Nat.zero_lt_one) le_rfl)
      · exact iSup_le fun n ↦ iSup_le fun hn ↦
          le_iSup_of_le n (le_iSup_of_le (lt_of_le_of_lt (Nat.sub_le d 1) hn) le_rfl)
    · refine iSup_le fun n ↦ iSup_le fun hn ↦ ?_
      rcases eq_or_lt_of_le (show d ≤ n by omega) with rfl | hlt
      · exact le_sup_left
      · exact (le_iSup_of_le n (le_iSup_of_le hlt le_rfl : H n ≤ ⨆ (_ : d < n), H n)).trans
          le_sup_right
  have hdisj : Disjoint (H d) Lcurr := by
    change Disjoint (H d) (LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
      (FreeLieAlgebra R X) d).toSubmodule
    rw [TauCeti.FreeLieAlgebra.lowerCentralSeries_toSubmodule_eq_iSup R d]
    have hd_not : d ∉ ({n : ℕ | d < n} : Set ℕ) := lt_irrefl d
    simpa only [Set.mem_ofPred_eq] using
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule_iSupIndep R X).disjoint_biSup hd_not
  have hinf : (Submodule.comap (H d).subtype (H d) ⊓
      Submodule.comap (H d).subtype Lcurr) = ⊥ := by
    rw [Submodule.comap_subtype_self, top_inf_eq, eq_bot_iff]
    intro ⟨x, hx⟩ hxc
    simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_bot,
      Subtype.ext_iff, ZeroMemClass.coe_zero] at hxc ⊢
    exact (Submodule.disjoint_def.mp hdisj) x hx hxc
  have hq : (↥Lprev ⧸ Lcurr.comap Lprev.subtype) ≃ₗ[R]
      (↥(H d ⊔ Lcurr) ⧸ Lcurr.comap (H d ⊔ Lcurr).subtype) :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hsup.symm) <| by
      ext ⟨x, hx⟩
      simp
  exact hq.trans ((LinearMap.quotientInfEquivSupQuotient (H d) Lcurr).symm.trans
    (Submodule.quotEquivOfEqBot _ hinf))

/-- **Witt's dimension formula for lower central quotients**: for any commutative ring `R` with
strong rank condition, finite linearly ordered alphabet `X`, and `d > 0`,
`dim (F^d ⧸ F^{d+1}) = FreeGroup.wittNecklace (Fintype.card X) d`. -/
theorem finrank_lowerCentralSeries_quotient (R : Type uR) [CommRing R] [StrongRankCondition R]
    (X : Type uX) [Fintype X] [LinearOrder X] {d : ℕ} (hd : 0 < d) :
    Module.finrank R
        (↥(LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
            (FreeLieAlgebra R X) (d - 1)).toSubmodule ⧸
          ((LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
              (FreeLieAlgebra R X) d).toSubmodule.comap
            (LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
              (FreeLieAlgebra R X) (d - 1)).toSubmodule.subtype)) =
      FreeGroup.wittNecklace (Fintype.card X) d := by
  rw [(lowerCentralQuotientEquivHomogeneous R X hd).finrank_eq,
    finrank_homogeneousSubmodule R X hd]

/-- Rational Möbius form of Witt's formula for lower central quotients `F^d ⧸ F^{d+1}` (`d > 0`):
`dim (F^d ⧸ F^{d+1}) = (1 / d) * ∑ r ∣ d, μ r * n^(d / r)`. -/
theorem finrank_lowerCentralSeries_quotient_eq_wittRat (R : Type uR) [CommRing R]
    [StrongRankCondition R] (X : Type uX) [Fintype X] [LinearOrder X] {d : ℕ} (hd : 0 < d) :
    (Module.finrank R
        (↥(LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
            (FreeLieAlgebra R X) (d - 1)).toSubmodule ⧸
          ((LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
              (FreeLieAlgebra R X) d).toSubmodule.comap
            (LieModule.lowerCentralSeries R (FreeLieAlgebra R X)
              (FreeLieAlgebra R X) (d - 1)).toSubmodule.subtype)) : ℚ) =
      (1 / (d : ℚ)) * ∑ r ∈ d.divisors,
        (ArithmeticFunction.moebius r : ℚ) * (Fintype.card X : ℚ) ^ (d / r) := by
  rw [finrank_lowerCentralSeries_quotient R X hd, FreeGroup.cast_wittNecklace_eq_wittRat,
    FreeGroup.wittRat_def]

private lemma finite_and_finrank_quot_lowerCentralSeries_free (k : Type uR) [Field k]
    (X : Type uX) [Fintype X] [LinearOrder X] (c : ℕ) :
    Module.Finite k
        (↥(LieModule.lowerCentralSeries k (FreeLieAlgebra k X)
            (FreeLieAlgebra k X) 1).toSubmodule ⧸
          ((LieModule.lowerCentralSeries k (FreeLieAlgebra k X)
              (FreeLieAlgebra k X) (c + 1)).toSubmodule.comap
            (LieModule.lowerCentralSeries k (FreeLieAlgebra k X)
              (FreeLieAlgebra k X) 1).toSubmodule.subtype)) ∧
      Module.finrank k
          (↥(LieModule.lowerCentralSeries k (FreeLieAlgebra k X)
              (FreeLieAlgebra k X) 1).toSubmodule ⧸
            ((LieModule.lowerCentralSeries k (FreeLieAlgebra k X)
                (FreeLieAlgebra k X) (c + 1)).toSubmodule.comap
              (LieModule.lowerCentralSeries k (FreeLieAlgebra k X)
                (FreeLieAlgebra k X) 1).toSubmodule.subtype)) =
        ∑ j ∈ Finset.Icc 1 c, FreeGroup.wittNecklace (Fintype.card X) (j + 1) := by
  classical
  let F := FreeLieAlgebra k X
  let L : ℕ → Submodule k F := fun m ↦ (LieModule.lowerCentralSeries k F F m).toSubmodule
  have hL_anti : Antitone L := fun m n hmn ↦
    LieModule.antitone_lowerCentralSeries k F F hmn
  induction c with
  | zero =>
    have htop : (L 1).comap (L 1).subtype = ⊤ := Submodule.comap_subtype_self (L 1)
    have hsub : Subsingleton (↥(L 1) ⧸ (L 1).comap (L 1).subtype) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    refine ⟨Module.Finite.of_finite, ?_⟩
    have h0 : Module.finrank k (↥(L 1) ⧸ (L 1).comap (L 1).subtype) = 0 :=
      Module.finrank_zero_of_subsingleton
    simpa [L, h0]
  | succ c ih =>
    rcases ih with ⟨hfin_c, hrank_c⟩
    let S' : Submodule k ↥(L 1) := (L (c + 2)).comap (L 1).subtype
    let T' : Submodule k ↥(L 1) := (L (c + 1)).comap (L 1).subtype
    have hST : S' ≤ T' := Submodule.comap_mono (hL_anti (Nat.le_succ _))
    let qIso : ((↥(L 1) ⧸ S') ⧸ T'.map S'.mkQ) ≃ₗ[k] (↥(L 1) ⧸ T') :=
      Submodule.quotientQuotientEquivQuotient S' T' hST
    let incl : ↥(L (c + 1)) →ₗ[k] ↥(L 1) :=
      Submodule.inclusion (hL_anti (by omega : 1 ≤ c + 1))
    let φ : ↥(L (c + 1)) →ₗ[k] (↥(L 1) ⧸ S') := S'.mkQ.comp incl
    have hrange_φ : LinearMap.range φ = T'.map S'.mkQ := by
      ext q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective S' q
      rw [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨⟨y, hy⟩, hyq⟩
        exact ⟨⟨y, hL_anti (by omega : 1 ≤ c + 1) hy⟩, hy, hyq⟩
      · rintro ⟨⟨y, hy⟩, hyT, hyq⟩
        exact ⟨⟨y, hyT⟩, hyq⟩
    have hker_φ : LinearMap.ker φ = (L (c + 2)).comap (L (c + 1)).subtype := by
      ext ⟨y, hy⟩
      simp [φ, incl, S']
    let eSub : (↥(L (c + 1)) ⧸ (L (c + 2)).comap (L (c + 1)).subtype) ≃ₗ[k]
        T'.map S'.mkQ :=
      (Submodule.quotEquivOfEq _ _ hker_φ.symm).trans
        (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange_φ))
    let _ : Fintype {t : {t : FreeMagma X // t.IsNLSW} // t.val.length = c + 2} :=
      Fintype.ofEquiv _ (homogeneousBasisIndexEquivLyndon X (c + 2)).symm
    let bHom : Module.Basis {t : {t : FreeMagma X // t.IsNLSW} // t.val.length = c + 2} k
        (↥(L (c + 1)) ⧸ (L (c + 2)).comap (L (c + 1)).subtype) :=
      (homogeneousSubmoduleBasis k X (c + 2)).map
        (lowerCentralQuotientEquivHomogeneous k X (Nat.succ_pos (c + 1))).symm
    let _ : Module.Finite k (↥(L (c + 1)) ⧸ (L (c + 2)).comap (L (c + 1)).subtype) :=
      Module.Finite.of_basis bHom
    let _ : Module.Finite k (T'.map S'.mkQ) := Module.Finite.equiv eSub
    let _ : Module.Finite k ((↥(L 1) ⧸ S') ⧸ T'.map S'.mkQ) :=
      Module.Finite.equiv qIso.symm
    let _ : Module.Finite k (↥(L 1) ⧸ S') :=
      Module.Finite.of_submodule_quotient (T'.map S'.mkQ)
    have hadd := Submodule.finrank_quotient_add_finrank (T'.map S'.mkQ)
    have hstep : Module.finrank k (↥(L (c + 1)) ⧸ (L (c + 2)).comap (L (c + 1)).subtype) =
        FreeGroup.wittNecklace (Fintype.card X) (c + 2) := by
      have h := finrank_lowerCentralSeries_quotient k X (d := c + 2) (by omega)
      rw [show (c + 2 - 1 : ℕ) = c + 1 from rfl] at h
      exact h
    rw [qIso.finrank_eq, hrank_c, ← eSub.finrank_eq, hstep] at hadd
    refine ⟨inferInstance, ?_⟩
    rw [← hadd, Finset.sum_Icc_succ_top (by omega : 1 ≤ c + 1)]

/-- **Cumulative lower central Witt sum**: for any field `k`, finite linearly ordered alphabet
`X`, and `c : ℕ`,
`dim (F^2 ⧸ F^{c+2}) = ∑ j ∈ Finset.Icc 1 c, FreeGroup.wittNecklace (Fintype.card X) (j + 1)`. -/
theorem finrank_derivedSeries_quot_lowerCentralSeries (k : Type uR) [Field k]
    (X : Type uX) [Fintype X] [LinearOrder X] (c : ℕ) :
    Module.finrank k
        (↥(LieAlgebra.derivedSeries k (FreeLieAlgebra k X) 1).toSubmodule ⧸
          ((LieModule.lowerCentralSeries k (FreeLieAlgebra k X)
              (FreeLieAlgebra k X) (c + 1)).toSubmodule.comap
            (LieAlgebra.derivedSeries k (FreeLieAlgebra k X) 1).toSubmodule.subtype)) =
      ∑ j ∈ Finset.Icc 1 c, FreeGroup.wittNecklace (Fintype.card X) (j + 1) := by
  have hder : LieAlgebra.derivedSeries k (FreeLieAlgebra k X) 1 =
      LieModule.lowerCentralSeries k (FreeLieAlgebra k X) (FreeLieAlgebra k X) 1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero]
  rw [hder]
  exact (finite_and_finrank_quot_lowerCentralSeries_free k X c).2

end HomogeneousWitt

section WittWitnesses

/-- Concrete Witt dimension witness: on `2` generators over any field `k`, the degree-`3`
homogeneous piece of `FreeLieAlgebra k (Fin 2)` has dimension `2`. -/
theorem finrank_homogeneousSubmodule_fin_two_three (k : Type uR) [Field k] :
    Module.finrank k (TauCeti.FreeLieAlgebra.homogeneousSubmodule k (Fin 2) 3) = 2 := by
  rw [finrank_homogeneousSubmodule k (Fin 2) (by decide), Fintype.card_fin,
    FreeGroup.wittNecklace_two_three]

/-- Concrete Witt lower central quotient witness: on `2` generators over any field `k`, the
second lower central quotient `F^2 ⧸ F^3` has dimension `1`. -/
theorem finrank_lowerCentralSeries_quotient_fin_two_two (k : Type uR) [Field k] :
    Module.finrank k
        (↥(LieModule.lowerCentralSeries k (FreeLieAlgebra k (Fin 2))
            (FreeLieAlgebra k (Fin 2)) 1).toSubmodule ⧸
          ((LieModule.lowerCentralSeries k (FreeLieAlgebra k (Fin 2))
              (FreeLieAlgebra k (Fin 2)) 2).toSubmodule.comap
            (LieModule.lowerCentralSeries k (FreeLieAlgebra k (Fin 2))
              (FreeLieAlgebra k (Fin 2)) 1).toSubmodule.subtype)) = 1 := by
  have h := finrank_lowerCentralSeries_quotient k (Fin 2) (d := 2) (by decide)
  rw [Fintype.card_fin, FreeGroup.wittNecklace_two] at h
  simpa using h

end WittWitnesses

end FreeLieAlgebra
