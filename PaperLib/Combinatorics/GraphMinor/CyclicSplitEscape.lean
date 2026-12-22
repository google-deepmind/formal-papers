module

public import PaperLib.Combinatorics.GraphMinor.LinkCyclePeripheral
public import PaperLib.Combinatorics.HypergraphRegularity.BlowUpApplications
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Cyclic Split Combinatorics and Terminal Degree-Four Escape

This module establishes the finite cyclic-order escape dichotomy (`cyclic_escape_dichotomy`) for
non-planar 4-splits along a facial link cycle and the local neighborhood non-edge escape lemmas
for cycle squares `cyclePowerGraph n 2` (`7 ≤ n`) and triangle-free cubic line graphs `R.lineGraph`.

## References

* Linsong Wei, Yuqi Xu, Weihua Yang, Yunxia Zhang, *A characterization of 4-connected graphs
  with no $K_{3,3}+v$-minor*, arXiv:2310.12283 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.GraphMinor

open _root_.SimpleGraph

section CyclicEscapeCombinatorics

/-- Normalized alternating quadruple `(u₀, u₁, u₂, u₃)` on `Fin d` starting at `u₀ ∈ P`. -/
@[expose] def IsAltQuad {d : ℕ} (P Q : Finset (Fin d)) (u₀ u₁ u₂ u₃ : Fin d) : Prop :=
  u₀ ∈ P ∧ u₁ ∈ Q ∧ u₂ ∈ P ∧ u₃ ∈ Q ∧
    0 < cycDist u₀ u₁ ∧ cycDist u₀ u₁ < cycDist u₀ u₂ ∧ cycDist u₀ u₂ < cycDist u₀ u₃

/-- Arc-confined normal escape configuration for `(P, Q)` at pivot `u₀`. -/
@[expose] def HasArcConfinedEscape {d : ℕ} (P Q : Finset (Fin d)) : Prop :=
  ∃ u₀ u₁ u₂ u₃ : Fin d,
    IsAltQuad P Q u₀ u₁ u₂ u₃ ∧
    3 ≤ (Q.erase u₀).card ∧
    ∀ p ∈ P, p ∉ Q → p ≠ u₀ →
      cycDist u₀ u₁ ≤ cycDist u₀ p ∧ cycDist u₀ p ≤ cycDist u₀ u₃

/-- Eight-point strict alternation between `X = sA \ sB` and `Y = sB \ sA` on `Fin d`. -/
@[expose] def HasEightPointAlternation {d : ℕ} (sA sB : Finset (Fin d)) : Prop :=
  ∃ a₁ a₂ b₁ b₂ a₃ a₄ b₃ b₄ : Fin d,
    a₁ ∈ sA \ sB ∧ a₂ ∈ sA \ sB ∧ a₃ ∈ sA \ sB ∧ a₄ ∈ sA \ sB ∧
    b₁ ∈ sB \ sA ∧ b₂ ∈ sB \ sA ∧ b₃ ∈ sB \ sA ∧ b₄ ∈ sB \ sA ∧
    0 < cycDist a₁ a₂ ∧ cycDist a₁ a₂ < cycDist a₁ b₁ ∧
    cycDist a₁ b₁ < cycDist a₁ b₂ ∧ cycDist a₁ b₂ < cycDist a₁ a₃ ∧
    cycDist a₁ a₃ < cycDist a₁ a₄ ∧ cycDist a₁ a₄ < cycDist a₁ b₃ ∧
    cycDist a₁ b₃ < cycDist a₁ b₄

lemma cycDist_strictMono_map {d m : ℕ} {f : Fin d → Fin m} (hf : StrictMono f)
    {a x y : Fin d} (hxy : cycDist a x < cycDist a y) :
    cycDist (f a) (f x) < cycDist (f a) (f y) := by
  have hle_iff : ∀ u v : Fin d, u.val ≤ v.val ↔ (f u).val ≤ (f v).val := fun u v ↦ hf.le_iff_le.symm
  have hlt_iff : ∀ u v : Fin d, u.val < v.val ↔ (f u).val < (f v).val := fun u v ↦ hf.lt_iff_lt.symm
  by_cases hax : a.val ≤ x.val <;> by_cases hay : a.val ≤ y.val
  · rw [cycDist_eq_sub_of_le hax, cycDist_eq_sub_of_le hay] at hxy
    have hfax : (f a).val ≤ (f x).val := (hle_iff a x).mp hax
    have hfay : (f a).val ≤ (f y).val := (hle_iff a y).mp hay
    have hxy' : (f x).val < (f y).val := (hlt_iff x y).mp (by omega)
    rw [cycDist_eq_sub_of_le hfax, cycDist_eq_sub_of_le hfay]
    omega
  · have hfax : (f a).val ≤ (f x).val := (hle_iff a x).mp hax
    have hfya : (f y).val < (f a).val := (hlt_iff y a).mp (by omega)
    rw [cycDist_eq_sub_of_le hfax, cycDist_eq_add_sub_of_lt hfya]
    have := (f x).isLt; omega
  · rw [cycDist_eq_add_sub_of_lt (by omega), cycDist_eq_sub_of_le hay] at hxy
    omega
  · rw [cycDist_eq_add_sub_of_lt (by omega), cycDist_eq_add_sub_of_lt (by omega)] at hxy
    have hfxa : (f x).val < (f a).val := (hlt_iff x a).mp (by omega)
    have hfya : (f y).val < (f a).val := (hlt_iff y a).mp (by omega)
    have hxy' : (f x).val < (f y).val := (hlt_iff x y).mp (by omega)
    rw [cycDist_eq_add_sub_of_lt hfxa, cycDist_eq_add_sub_of_lt hfya]
    omega

private lemma cycDist_add_cycDist {d : ℕ} (a b c : Fin d) :
    cycDist a c = (cycDist a b + cycDist b c) % d := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hb := shift_cycDist_val a b
  have hc := shift_cycDist_val b c
  have hsum : (a.val + (cycDist a b + cycDist b c) % d) % d = c.val := by
    rw [Nat.add_mod a.val, Nat.mod_mod, ← Nat.add_mod, ← add_assoc,
      Nat.add_mod (a.val + cycDist a b), hb, Nat.mod_eq_of_lt (cycDist_lt b c), hc]
  have hsh := cycDist_shift a (Nat.mod_lt (cycDist a b + cycDist b c) hd)
  have hfin : (⟨(a.val + (cycDist a b + cycDist b c) % d) % d,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩ : Fin d) = c := Fin.ext hsum
  rw [← hsh, hfin]

lemma cycDist_inj_right {d : ℕ} (o : Fin d) : Function.Injective (cycDist o) := by
  intro x y hxy
  have hx := shift_cycDist_val o x
  have hy := shift_cycDist_val o y
  exact Fin.ext (hx.symm.trans ((congrArg (fun k ↦ (o.val + k) % d) hxy).trans hy))

private lemma not_isAltQuad_of_arc_sep {d : ℕ} {P Q : Finset (Fin d)} (r : Fin d) {L : ℕ}
    (hLd : L < d)
    (hP : ∀ a ∈ P, cycDist r a ≤ L)
    (hQ : ∀ b ∈ Q, cycDist r b = 0 ∨ L ≤ cycDist r b) :
    ¬ ∃ u₀ u₁ u₂ u₃ : Fin d, IsAltQuad P Q u₀ u₁ u₂ u₃ := by
  rintro ⟨u₀, u₁, u₂, u₃, hu₀P, hu₁Q, hu₂P, hu₃Q, hd01, hd12, hd23⟩
  have h0 := hP u₀ hu₀P
  have h2 := hP u₂ hu₂P
  have h1 := hQ u₁ hu₁Q
  have h3 := hQ u₃ hu₃Q
  have hlt1 := cycDist_lt r u₁
  have hlt3 := cycDist_lt r u₃
  rw [cycDist_rel r u₀ u₁] at hd01 hd12
  rw [cycDist_rel r u₀ u₂] at hd12 hd23
  rw [cycDist_rel r u₀ u₃] at hd23
  by_cases h02 : cycDist r u₀ ≤ cycDist r u₂
  · have hm2 : (cycDist r u₂ + d - cycDist r u₀) % d = cycDist r u₂ - cycDist r u₀ := by
      rw [show cycDist r u₂ + d - cycDist r u₀ = d + (cycDist r u₂ - cycDist r u₀) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm2] at hd12 hd23
    rcases h1 with h1z | h1ge
    · rw [h1z, zero_add] at hd01 hd12
      by_cases hu0z : cycDist r u₀ = 0
      · rw [hu0z, Nat.sub_zero, Nat.mod_self] at hd01; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hd12; omega
    · have hm1 : (cycDist r u₁ + d - cycDist r u₀) % d = cycDist r u₁ - cycDist r u₀ := by
        rw [show cycDist r u₁ + d - cycDist r u₀ = d + (cycDist r u₁ - cycDist r u₀) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hm1] at hd01 hd12; omega
  · have hm2 : (cycDist r u₂ + d - cycDist r u₀) % d = cycDist r u₂ + d - cycDist r u₀ :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm2] at hd12 hd23
    rcases h3 with h3z | h3ge
    · rw [h3z, zero_add, Nat.mod_eq_of_lt (by omega)] at hd23; omega
    · have hm3 : (cycDist r u₃ + d - cycDist r u₀) % d = cycDist r u₃ - cycDist r u₀ := by
        rw [show cycDist r u₃ + d - cycDist r u₀ = d + (cycDist r u₃ - cycDist r u₀) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hm3] at hd23; omega

private lemma exists_altQuad_of_sorted_alt {d : ℕ} {P Q : Finset (Fin d)}
    {i₁ j₁ i₂ j₂ : Fin d} (h1 : i₁ < j₁) (h2 : j₁ < i₂) (h3 : i₂ < j₂)
    (hor : (i₁ ∈ P ∧ j₁ ∈ Q ∧ i₂ ∈ P ∧ j₂ ∈ Q) ∨
      (i₁ ∈ Q ∧ j₁ ∈ P ∧ i₂ ∈ Q ∧ j₂ ∈ P)) :
    ∃ u₀ u₁ u₂ u₃ : Fin d, IsAltQuad P Q u₀ u₁ u₂ u₃ := by
  rcases hor with ⟨h1P, h1Q, h2P, h2Q⟩ | ⟨h1Q, h1P, h2Q, h2P⟩
  · refine ⟨i₁, j₁, i₂, j₂, h1P, h1Q, h2P, h2Q, ?_, ?_, ?_⟩
    · rw [cycDist_eq_sub_of_le h1.le]; exact Nat.sub_pos_of_lt h1
    · rw [cycDist_eq_sub_of_le h1.le, cycDist_eq_sub_of_le (h1.trans h2).le]; omega
    · rw [cycDist_eq_sub_of_le (h1.trans h2).le,
        cycDist_eq_sub_of_le ((h1.trans h2).trans h3).le]; omega
  · refine ⟨j₁, i₂, j₂, i₁, h1P, h2Q, h2P, h1Q, ?_, ?_, ?_⟩
    · rw [cycDist_eq_sub_of_le h2.le]; exact Nat.sub_pos_of_lt h2
    · rw [cycDist_eq_sub_of_le h2.le, cycDist_eq_sub_of_le (h2.trans h3).le]; omega
    · rw [cycDist_eq_sub_of_le (h2.trans h3).le, cycDist_eq_add_sub_of_lt h1]
      have := j₂.isLt; omega

lemma exists_altQuad_of_not_separated {d : ℕ} (hd : 4 ≤ d)
    {sA sB : Finset (Fin d)} (hAB : sA ∪ sB = Finset.univ)
    (hA2 : 2 ≤ sA.card) (hB2 : 2 ≤ sB.card)
    (hnot_sep : ¬ ∃ p q : Fin d, p ≠ q ∧
      (∀ a ∈ sA, InCyclicArc d p q a) ∧ (∀ b ∈ sB, InCyclicArc d q p b)) :
    ∃ u₀ u₁ u₂ u₃ : Fin d, IsAltQuad sA sB u₀ u₁ u₂ u₃ := by
  rcases cyclic_split_or_obstruction sA sB hA2 hB2 with
    ⟨x₀, x₁, x₂, hx01, hx12, hx0, hx1, hx2⟩ | halt | hsep
  · have hlt_univ : ({x₀, x₁, x₂} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
      rw [Finset.card_insert_of_notMem (by simp [hx01.ne, (hx01.trans hx12).ne]),
        Finset.card_pair hx12.ne, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
    have hwAB : w ∈ sA ∨ w ∈ sB := Finset.mem_union.mp (hAB ▸ Finset.mem_univ w)
    have hx0A := (Finset.mem_inter.mp hx0).1; have hx0B := (Finset.mem_inter.mp hx0).2
    have hx1A := (Finset.mem_inter.mp hx1).1; have hx1B := (Finset.mem_inter.mp hx1).2
    have hx2A := (Finset.mem_inter.mp hx2).1; have hx2B := (Finset.mem_inter.mp hx2).2
    rcases lt_or_gt_of_ne hw_not.1 with hw0 | hw0
    · refine exists_altQuad_of_sorted_alt hw0 hx01 hx12 ?_
      exact hwAB.elim (fun h ↦ Or.inl ⟨h, hx0B, hx1A, hx2B⟩)
        (fun h ↦ Or.inr ⟨h, hx0A, hx1B, hx2A⟩)
    · rcases lt_or_gt_of_ne hw_not.2.1 with hw1 | hw1
      · refine exists_altQuad_of_sorted_alt hw0 hw1 hx12 ?_
        exact hwAB.elim (fun h ↦ Or.inr ⟨hx0B, h, hx1B, hx2A⟩)
          (fun h ↦ Or.inl ⟨hx0A, h, hx1A, hx2B⟩)
      · rcases lt_or_gt_of_ne hw_not.2.2 with hw2 | hw2
        · refine exists_altQuad_of_sorted_alt hx01 hw1 hw2 ?_
          exact hwAB.elim (fun h ↦ Or.inl ⟨hx0A, hx1B, h, hx2B⟩)
            (fun h ↦ Or.inr ⟨hx0B, hx1A, h, hx2A⟩)
        · refine exists_altQuad_of_sorted_alt hx01 hx12 hw2 ?_
          exact hwAB.elim (fun h ↦ Or.inr ⟨hx0B, hx1A, hx2B, h⟩)
            (fun h ↦ Or.inl ⟨hx0A, hx1B, hx2A, h⟩)
  · obtain ⟨i₁, j₁, i₂, j₂, h1, h2, h3_, hor⟩ := halt
    exact exists_altQuad_of_sorted_alt h1 h2 h3_ hor
  · exact (hnot_sep hsep).elim

private lemma hasArcConfinedEscape_of_sdiff_le_one {d : ℕ} (hd : 4 ≤ d)
    {P Q : Finset (Fin d)} (hPQ : P ∪ Q = Finset.univ)
    (_hP3 : 3 ≤ P.card) (hQ3 : 3 ≤ Q.card)
    (hdiff : (P \ Q).card ≤ 1)
    (halt : ∃ u₀ u₁ u₂ u₃ : Fin d, IsAltQuad P Q u₀ u₁ u₂ u₃) :
    HasArcConfinedEscape P Q := by
  by_cases hemp : (P \ Q) = ∅
  · have hsub : P ⊆ Q := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hQuniv : Q = Finset.univ := by
      rw [← hPQ, Finset.union_eq_right.mpr hsub]
    obtain ⟨u₀, u₁, u₂, u₃, hq⟩ := halt
    refine ⟨u₀, u₁, u₂, u₃, hq, ?_, fun p hpP hpQ _ ↦ (hpQ (hsub hpP)).elim⟩
    rw [Finset.card_erase_of_mem (hQuniv ▸ Finset.mem_univ u₀), hQuniv, Finset.card_univ,
      Fintype.card_fin]
    omega
  · have h1 : (P \ Q).card = 1 := by
      have hpos : 0 < (P \ Q).card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hemp)
      omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
    have hx_mem : x ∈ P \ Q := hx_eq ▸ Finset.mem_singleton_self x
    have hxP : x ∈ P := (Finset.mem_sdiff.mp hx_mem).1
    have hxQ : x ∉ Q := (Finset.mem_sdiff.mp hx_mem).2
    have hQ_all : ∀ y : Fin d, y ≠ x → y ∈ Q := fun y hyx ↦ by
      rcases Finset.mem_union.mp (hPQ ▸ Finset.mem_univ y) with hyP | hyQ
      · by_contra hyQ
        have hy_diff : y ∈ P \ Q := Finset.mem_sdiff.mpr ⟨hyP, hyQ⟩
        rw [hx_eq, Finset.mem_singleton] at hy_diff
        exact hyx hy_diff
      · exact hyQ
    have hex_mid : ∃ a ∈ P, 2 ≤ cycDist x a ∧ cycDist x a ≤ d - 2 := by
      by_contra hno
      push Not at hno
      let r : Fin d := ⟨(x.val + (d - 1)) % d, Nat.mod_lt _ (by omega)⟩
      have hr_d : cycDist x r = d - 1 := cycDist_shift x (by omega)
      refine not_isAltQuad_of_arc_sep r (L := 2) (by omega) (fun p hp ↦ ?_) (fun q hq ↦ ?_) halt
      · have hlt := cycDist_lt x p
        rw [cycDist_rel x r p, hr_d]
        by_cases hxp2 : 2 ≤ cycDist x p
        · have hp_last : cycDist x p = d - 1 := by have := hno p hp hxp2; omega
          rw [hp_last, show d - 1 + d - (d - 1) = d by omega, Nat.mod_self]; omega
        · rw [show cycDist x p + d - (d - 1) = cycDist x p + 1 by omega,
            Nat.mod_eq_of_lt (by omega)]; omega
      · have hlt := cycDist_lt x q
        have hne0 : cycDist x q ≠ 0 := fun h0 ↦ hxQ ((cycDist_eq_zero_iff x q).mp h0 ▸ hq)
        rw [cycDist_rel x r q, hr_d]
        by_cases hqlast : cycDist x q = d - 1
        · left; rw [hqlast, show d - 1 + d - (d - 1) = d by omega, Nat.mod_self]
        · right
          rw [show cycDist x q + d - (d - 1) = cycDist x q + 1 by omega,
            Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨a, haP, ha2, had⟩ := hex_mid
    let q₁ : Fin d := ⟨(x.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    let q₂ : Fin d := ⟨(x.val + (d - 1)) % d, Nat.mod_lt _ (by omega)⟩
    have hq₁_dist : cycDist x q₁ = 1 := cycDist_shift x (by omega)
    have hq₂_dist : cycDist x q₂ = d - 1 := cycDist_shift x (by omega)
    have hq₁_ne : q₁ ≠ x := fun h ↦ by rw [h, cycDist_self] at hq₁_dist; omega
    have hq₂_ne : q₂ ≠ x := fun h ↦ by rw [h, cycDist_self] at hq₂_dist; omega
    refine ⟨x, q₁, a, q₂,
      ⟨hxP, hQ_all q₁ hq₁_ne, haP, hQ_all q₂ hq₂_ne, by omega, by omega, by omega⟩, ?_, ?_⟩
    · rw [Finset.erase_eq_of_notMem hxQ]; exact hQ3
    · intro p hpP hpQ hpx
      have hp_mem : p ∈ P \ Q := Finset.mem_sdiff.mpr ⟨hpP, hpQ⟩
      rw [hx_eq, Finset.mem_singleton] at hp_mem
      exact (hpx hp_mem).elim

/-- Extremal pair / isolated singleton lemma inside `(y_prev, y_next)` for `P \ Q` vs `Q \ P`. -/
private lemma extremal_pair_or_isolated {d : ℕ} {P Q : Finset (Fin d)}
    (hQ3 : 3 ≤ Q.card)
    {y_prev x_in y_next x_out : Fin d}
    (hyp : y_prev ∈ Q \ P) (hyn : y_next ∈ Q \ P)
    (hxi : x_in ∈ P \ Q) (hxo : x_out ∈ P \ Q)
    (_h1 : 0 < cycDist y_prev x_in)
    (h2 : cycDist y_prev x_in < cycDist y_prev y_next)
    (h3 : cycDist y_prev y_next < cycDist y_prev x_out) :
    HasArcConfinedEscape P Q ∨
      ∃ u₁ u₂ : Fin d, u₁ ∈ P \ Q ∧ u₂ ∈ P \ Q ∧
        0 < cycDist y_prev u₁ ∧ cycDist y_prev u₁ < cycDist y_prev u₂ ∧
        cycDist y_prev u₂ < cycDist y_prev y_next := by
  let F := (P \ Q).filter fun x ↦ cycDist y_prev x < cycDist y_prev y_next
  let S := F.image (cycDist y_prev)
  have hxi_F : x_in ∈ F := Finset.mem_filter.mpr ⟨hxi, h2⟩
  have hSne : S.Nonempty := ⟨cycDist y_prev x_in, Finset.mem_image_of_mem _ hxi_F⟩
  let d₁ := S.min' hSne
  let d₂ := S.max' hSne
  obtain ⟨u₁, hu₁F, hd₁⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
  obtain ⟨u₂, hu₂F, hd₂⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
  have hu₁X : u₁ ∈ P \ Q := (Finset.mem_filter.mp hu₁F).1
  have hu₂X : u₂ ∈ P \ Q := (Finset.mem_filter.mp hu₂F).1
  have hd₁_pos : 0 < d₁ := by
    have _hlt := (Finset.mem_filter.mp hu₁F).2
    have hne0 : cycDist y_prev u₁ ≠ 0 := fun h0 ↦ by
      have heq := (cycDist_eq_zero_iff y_prev u₁).mp h0
      exact (Finset.mem_sdiff.mp hyp).2 (heq ▸ (Finset.mem_sdiff.mp hu₁X).1)
    omega
  have hd₂_lt : d₂ < cycDist y_prev y_next := by
    have hlt := (Finset.mem_filter.mp hu₂F).2
    change S.max' hSne < _; omega
  by_cases heq12 : d₁ = d₂
  · left
    have hu₁P : u₁ ∈ P := (Finset.mem_sdiff.mp hu₁X).1
    have hu₁Q : u₁ ∉ Q := (Finset.mem_sdiff.mp hu₁X).2
    have hynQ : y_next ∈ Q := (Finset.mem_sdiff.mp hyn).1
    have hypQ : y_prev ∈ Q := (Finset.mem_sdiff.mp hyp).1
    have hxoP : x_out ∈ P := (Finset.mem_sdiff.mp hxo).1
    have hxo_lt : cycDist y_prev x_out < d := cycDist_lt y_prev x_out
    have hc1 : cycDist u₁ y_next = cycDist y_prev y_next - d₁ := by
      rw [cycDist_rel y_prev u₁ y_next, hd₁,
        show cycDist y_prev y_next + d - d₁ = d + (cycDist y_prev y_next - d₁) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hc2 : cycDist u₁ x_out = cycDist y_prev x_out - d₁ := by
      rw [cycDist_rel y_prev u₁ x_out, hd₁,
        show cycDist y_prev x_out + d - d₁ = d + (cycDist y_prev x_out - d₁) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hc3 : cycDist u₁ y_prev = d - d₁ := by
      rw [cycDist_rel y_prev u₁ y_prev, cycDist_self, zero_add, hd₁, Nat.mod_eq_of_lt (by omega)]
    refine ⟨u₁, y_next, x_out, y_prev,
      ⟨hu₁P, hynQ, hxoP, hypQ, by omega, by omega, by omega⟩,
      by rw [Finset.erase_eq_of_notMem hu₁Q]; exact hQ3, ?_⟩
    intro p hpP hpQ hpu₁
    have hpX : p ∈ P \ Q := Finset.mem_sdiff.mpr ⟨hpP, hpQ⟩
    have hp_not_lt : ¬ cycDist y_prev p < cycDist y_prev y_next := fun hlt ↦ by
      have hpS : cycDist y_prev p ∈ S :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpX, hlt⟩)
      have hmin : d₁ ≤ cycDist y_prev p := Finset.min'_le S _ hpS
      have hmax : cycDist y_prev p ≤ d₂ := Finset.le_max' S _ hpS
      have hdist_eq : cycDist y_prev p = cycDist y_prev u₁ := by omega
      exact hpu₁ (cycDist_inj_right y_prev hdist_eq)
    have hp_ne_yn : cycDist y_prev p ≠ cycDist y_prev y_next := fun hdist ↦
      hpQ (cycDist_inj_right y_prev hdist ▸ hynQ)
    have hp_lt_d : cycDist y_prev p < d := cycDist_lt y_prev p
    have hcp : cycDist u₁ p = cycDist y_prev p - d₁ := by
      rw [cycDist_rel y_prev u₁ p, hd₁,
        show cycDist y_prev p + d - d₁ = d + (cycDist y_prev p - d₁) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    have hle12 : d₁ ≤ d₂ := Finset.min'_le S d₂ (Finset.max'_mem S hSne)
    exact ⟨u₁, u₂, hu₁X, hu₂X, by omega, by omega, by omega⟩

/-- Separated-`X`/`Y` subcase of `cyclic_escape_dichotomy`. -/
private lemma cyclic_escape_of_sdiff_sep {d : ℕ} (hd : 4 ≤ d)
    {sA sB : Finset (Fin d)} (hAB : sA ∪ sB = Finset.univ)
    (hA3 : 3 ≤ sA.card) (hB3 : 3 ≤ sB.card)
    (hY2 : 2 ≤ (sB \ sA).card)
    (halt : ∃ u₀ u₁ u₂ u₃ : Fin d, IsAltQuad sA sB u₀ u₁ u₂ u₃)
    {p : Fin d} {s : ℕ} (hs0 : 0 < s) (hsd : s < d)
    (hpX : p ∈ sA \ sB)
    (hxlX : (⟨(p.val + s) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) ∈ sA \ sB)
    (hX_le : ∀ x ∈ sA \ sB, cycDist p x ≤ s)
    (hY_out : ∀ y ∈ sB \ sA, cycDist p y = 0 ∨ s ≤ cycDist p y) :
    HasArcConfinedEscape sA sB ∨ HasArcConfinedEscape sB sA := by
  let X := sA \ sB
  let Y := sB \ sA
  have hXY_disj : Disjoint X Y :=
    Finset.disjoint_left.mpr fun x hxX hxY ↦ (Finset.mem_sdiff.mp hxX).2 (Finset.mem_sdiff.mp hxY).1
  let xl : Fin d := ⟨(p.val + s) % d, Nat.mod_lt _ (by omega)⟩
  have hxlX' : xl ∈ X := hxlX
  have hxl_dist : cycDist p xl = s := cycDist_shift p hsd
  have hY_gt : ∀ y ∈ Y, s < cycDist p y := fun y hy ↦ by
    rcases hY_out y hy with h0 | hge
    · have heq := (cycDist_eq_zero_iff p y).mp h0
      exact (Finset.disjoint_left.mp hXY_disj hpX (heq ▸ hy)).elim
    · have hne_s : cycDist p y ≠ s := fun hs_eq ↦ by
        have heq : y = xl := cycDist_inj_right p (hs_eq.trans hxl_dist.symm)
        exact Finset.disjoint_left.mp hXY_disj hxlX' (heq ▸ hy)
      omega
  let SY := Y.image (cycDist p)
  have hSY_card : 2 ≤ SY.card := by
    rw [Finset.card_image_of_injective _ (cycDist_inj_right p)]; exact hY2
  have hSY_ne : SY.Nonempty := Finset.card_pos.mp (by omega)
  let yMin := SY.min' hSY_ne
  let yMax := SY.max' hSY_ne
  obtain ⟨yf, hyfY, hyf_d⟩ := Finset.mem_image.mp (Finset.min'_mem SY hSY_ne)
  obtain ⟨yl, hylY, hyl_d⟩ := Finset.mem_image.mp (Finset.max'_mem SY hSY_ne)
  have hyMin_gt : s < yMin := by have := hY_gt yf hyfY; change s < SY.min' hSY_ne; omega
  have hyMax_lt : yMax < d := by have := cycDist_lt p yl; change SY.max' hSY_ne < d; omega
  have hyMin_lt_yMax : yMin < yMax := by
    have hle : yMin ≤ yMax := Finset.min'_le SY yMax (Finset.max'_mem SY hSY_ne)
    by_contra hge
    have hsub : SY ⊆ {yMin} := fun k hk ↦ Finset.mem_singleton.mpr (by
      have h1 : yMin ≤ k := Finset.min'_le SY k hk
      have h2 : k ≤ yMax := Finset.le_max' SY k hk
      omega)
    have hc := Finset.card_le_card hsub
    simp at hc; omega
  have hmem_sA_of_notY : ∀ z : Fin d, z ∉ Y → z ∈ sA := fun z hzY ↦ by
    rcases Finset.mem_union.mp (hAB ▸ Finset.mem_univ z) with hzA | hzB
    · exact hzA
    · by_contra hzA; exact hzY (Finset.mem_sdiff.mpr ⟨hzB, hzA⟩)
  have hmem_sB_of_notX : ∀ z : Fin d, z ∉ X → z ∈ sB := fun z hzX ↦ by
    rcases Finset.mem_union.mp (hAB ▸ Finset.mem_univ z) with hzA | hzB
    · by_contra hzB; exact hzX (Finset.mem_sdiff.mpr ⟨hzA, hzB⟩)
    · exact hzB
  by_cases hq_in : ∃ q ∈ sB, 0 < cycDist p q ∧ cycDist p q < s
  · obtain ⟨q, hqB, hq0, hqs⟩ := hq_in
    have hqA : q ∈ sA := hmem_sA_of_notY q fun hqY ↦ by have := hY_gt q hqY; omega
    by_cases hA4 : 4 ≤ sA.card
    · right
      have hcq_xl : cycDist q xl = s - cycDist p q := by
        rw [cycDist_rel p q xl, hxl_dist,
          show s + d - cycDist p q = d + (s - cycDist p q) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hcq_yf : cycDist q yf = yMin - cycDist p q := by
        rw [cycDist_rel p q yf, hyf_d,
          show yMin + d - cycDist p q = d + (yMin - cycDist p q) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hcq_p : cycDist q p = d - cycDist p q := by
        rw [cycDist_rel p q p, cycDist_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      refine ⟨q, xl, yf, p,
        ⟨hqB, (Finset.mem_sdiff.mp hxlX').1, (Finset.mem_sdiff.mp hyfY).1,
          (Finset.mem_sdiff.mp hpX).1, by omega, by omega, by omega⟩,
        by rw [Finset.card_erase_of_mem hqA]; omega, ?_⟩
      intro y hyB hyA _
      have hyY : y ∈ Y := Finset.mem_sdiff.mpr ⟨hyB, hyA⟩
      have hy_min : yMin ≤ cycDist p y := Finset.min'_le SY _ (Finset.mem_image_of_mem _ hyY)
      have hy_max : cycDist p y ≤ yMax := Finset.le_max' SY _ (Finset.mem_image_of_mem _ hyY)
      have hcq_y : cycDist q y = cycDist p y - cycDist p q := by
        rw [cycDist_rel p q y,
          show cycDist p y + d - cycDist p q = d + (cycDist p y - cycDist p q) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · left
      have hpq_ne : p ≠ q := fun h ↦ by rw [← h, cycDist_self] at hq0; omega
      have hqxl_ne : q ≠ xl := fun h ↦ by rw [h, hxl_dist] at hqs; omega
      have hpxl_ne : p ≠ xl := fun h ↦ by rw [← h, cycDist_self] at hxl_dist; omega
      have hsub3 : ({p, q, xl} : Finset (Fin d)) ⊆ sA := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp hpX).1
        · exact hqA
        · exact (Finset.mem_sdiff.mp hxlX').1
      have hcard3 : ({p, q, xl} : Finset (Fin d)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hpq_ne, hpxl_ne]), Finset.card_pair hqxl_ne]
      have hsA_eq : sA = {p, q, xl} :=
        (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
      refine ⟨p, q, xl, yf,
        ⟨(Finset.mem_sdiff.mp hpX).1, hqB, (Finset.mem_sdiff.mp hxlX').1,
          (Finset.mem_sdiff.mp hyfY).1, hq0,
          by rw [hxl_dist]; exact hqs, by rw [hxl_dist, hyf_d]; exact hyMin_gt⟩,
        by rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hpX).2]; exact hB3, ?_⟩
      intro x hxA hxB hxp
      rw [hsA_eq] at hxA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl
      · exact (hxp rfl).elim
      · exact (hxB hqB).elim
      · rw [hxl_dist, hyf_d]; omega
  · by_cases ha_in : ∃ a ∈ sA, yMin < cycDist p a ∧ cycDist p a < yMax
    · obtain ⟨a, haA, hay1, hay2⟩ := ha_in
      have haB : a ∈ sB := hmem_sB_of_notX a fun haX ↦ by have := hX_le a haX; omega
      by_cases hB4 : 4 ≤ sB.card
      · left
        have hca_yl : cycDist a yl = yMax - cycDist p a := by
          rw [cycDist_rel p a yl, hyl_d,
            show yMax + d - cycDist p a = d + (yMax - cycDist p a) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hca_p : cycDist a p = d - cycDist p a := by
          rw [cycDist_rel p a p, cycDist_self, zero_add, Nat.mod_eq_of_lt (by omega)]
        have hca_yf : cycDist a yf = yMin + d - cycDist p a := by
          rw [cycDist_rel p a yf, hyf_d, Nat.mod_eq_of_lt (by omega)]
        refine ⟨a, yl, p, yf,
          ⟨haA, (Finset.mem_sdiff.mp hylY).1, (Finset.mem_sdiff.mp hpX).1,
            (Finset.mem_sdiff.mp hyfY).1, by omega, by omega, by omega⟩,
          by rw [Finset.card_erase_of_mem haB]; omega, ?_⟩
        intro x hxA hxB _
        have hx_le := hX_le x (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
        have hca_x : cycDist a x = cycDist p x + d - cycDist p a := by
          rw [cycDist_rel p a x, Nat.mod_eq_of_lt (by omega)]
        omega
      · right
        have hyfa_ne : yf ≠ a := fun h ↦ by rw [← h, hyf_d] at hay1; omega
        have hayl_ne : a ≠ yl := fun h ↦ by rw [h, hyl_d] at hay2; omega
        have hyfyl_ne : yf ≠ yl := fun h ↦ by rw [← h, hyf_d] at hyl_d; omega
        have hsub3 : ({yf, a, yl} : Finset (Fin d)) ⊆ sB := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact (Finset.mem_sdiff.mp hyfY).1
          · exact haB
          · exact (Finset.mem_sdiff.mp hylY).1
        have hcard3 : ({yf, a, yl} : Finset (Fin d)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hyfa_ne, hyfyl_ne]), Finset.card_pair hayl_ne]
        have hsB_eq : sB = {yf, a, yl} :=
          (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
        have hcyf_a : cycDist yf a = cycDist p a - yMin := by
          rw [cycDist_rel p yf a, hyf_d,
            show cycDist p a + d - yMin = d + (cycDist p a - yMin) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hcyf_yl : cycDist yf yl = yMax - yMin := by
          rw [cycDist_rel p yf yl, hyf_d, hyl_d,
            show yMax + d - yMin = d + (yMax - yMin) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hcyf_p : cycDist yf p = d - yMin := by
          rw [cycDist_rel p yf p, cycDist_self, zero_add, hyf_d, Nat.mod_eq_of_lt (by omega)]
        refine ⟨yf, a, yl, p,
          ⟨(Finset.mem_sdiff.mp hyfY).1, haA, (Finset.mem_sdiff.mp hylY).1,
            (Finset.mem_sdiff.mp hpX).1, by omega, by omega, by omega⟩,
          by rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hyfY).2]; exact hA3, ?_⟩
        intro y hyB hyA hy_ne
        rw [hsB_eq] at hyB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyB
        rcases hyB with rfl | rfl | rfl
        · exact (hy_ne rfl).elim
        · exact (hyA haA).elim
        · omega
    · push Not at hq_in ha_in
      have hsB_ge : ∀ b ∈ sB, s + 1 ≤ cycDist p b := fun b hb ↦ by
        have hne0 : cycDist p b ≠ 0 := fun h0 ↦
          (Finset.mem_sdiff.mp hpX).2 ((cycDist_eq_zero_iff p b).mp h0 ▸ hb)
        have hne_s : cycDist p b ≠ s := fun hs_eq ↦ by
          have heq : b = xl := cycDist_inj_right p (hs_eq.trans hxl_dist.symm)
          exact (Finset.mem_sdiff.mp hxlX').2 (heq ▸ hb)
        by_cases hgt0 : 0 < cycDist p b
        · have := hq_in b hb hgt0; omega
        · omega
      have hsA_out : ∀ a ∈ sA, cycDist p a ≤ yMin - 1 ∨ yMax + 1 ≤ cycDist p a := fun a ha ↦ by
        have hne_y1 : cycDist p a ≠ yMin := fun h ↦
          (Finset.mem_sdiff.mp hyfY).2 (cycDist_inj_right p (h.trans hyf_d.symm) ▸ ha)
        have hne_y2 : cycDist p a ≠ yMax := fun h ↦
          (Finset.mem_sdiff.mp hylY).2 (cycDist_inj_right p (h.trans hyl_d.symm) ▸ ha)
        by_cases hlt : yMin < cycDist p a
        · have := ha_in a ha hlt; omega
        · omega
      by_cases hg1 : s + 3 ≤ yMin
      · right
        let c₁ : Fin d := ⟨(p.val + (s + 1)) % d, Nat.mod_lt _ (by omega)⟩
        let c₂ : Fin d := ⟨(p.val + (s + 2)) % d, Nat.mod_lt _ (by omega)⟩
        have hc1_d : cycDist p c₁ = s + 1 := cycDist_shift p (by omega)
        have hc2_d : cycDist p c₂ = s + 2 := cycDist_shift p (by omega)
        have hc1_notX : c₁ ∉ X := fun h ↦ by have := hX_le c₁ h; omega
        have hc1_notY : c₁ ∉ Y := fun h ↦ by
          have : yMin ≤ cycDist p c₁ := Finset.min'_le SY _ (Finset.mem_image_of_mem _ h); omega
        have hc2_notY : c₂ ∉ Y := fun h ↦ by
          have : yMin ≤ cycDist p c₂ := Finset.min'_le SY _ (Finset.mem_image_of_mem _ h); omega
        have hc1A : c₁ ∈ sA := hmem_sA_of_notY c₁ hc1_notY
        have hc1B : c₁ ∈ sB := hmem_sB_of_notX c₁ hc1_notX
        have hc2A : c₂ ∈ sA := hmem_sA_of_notY c₂ hc2_notY
        have hA4 : 4 ≤ sA.card := by
          have hsub4 : ({p, xl, c₁, c₂} : Finset (Fin d)) ⊆ sA := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact (Finset.mem_sdiff.mp hpX).1
            · exact (Finset.mem_sdiff.mp hxlX').1
            · exact hc1A
            · exact hc2A
          have hp_d : cycDist p p = 0 := cycDist_self p
          have hne_pxl : p ≠ xl := fun h ↦ by rw [← h, hp_d] at hxl_dist; omega
          have hne_pc1 : p ≠ c₁ := fun h ↦ by rw [← h, hp_d] at hc1_d; omega
          have hne_pc2 : p ≠ c₂ := fun h ↦ by rw [← h, hp_d] at hc2_d; omega
          have hne_xlc1 : xl ≠ c₁ := fun h ↦ by rw [← h, hxl_dist] at hc1_d; omega
          have hne_xlc2 : xl ≠ c₂ := fun h ↦ by rw [← h, hxl_dist] at hc2_d; omega
          have hne_c1c2 : c₁ ≠ c₂ := fun h ↦ by rw [← h, hc1_d] at hc2_d; omega
          have hc4 : ({p, xl, c₁, c₂} : Finset (Fin d)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hne_pxl, hne_pc1, hne_pc2]),
              Finset.card_insert_of_notMem (by simp [hne_xlc1, hne_xlc2]),
              Finset.card_pair hne_c1c2]
          exact hc4 ▸ Finset.card_le_card hsub4
        have hcc1_c2 : cycDist c₁ c₂ = 1 := by
          rw [cycDist_rel p c₁ c₂, hc1_d, hc2_d,
            show s + 2 + d - (s + 1) = d + 1 by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
        have hcc1_yf : cycDist c₁ yf = yMin - (s + 1) := by
          rw [cycDist_rel p c₁ yf, hc1_d, hyf_d,
            show yMin + d - (s + 1) = d + (yMin - (s + 1)) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hcc1_p : cycDist c₁ p = d - (s + 1) := by
          rw [cycDist_rel p c₁ p, cycDist_self, zero_add, hc1_d, Nat.mod_eq_of_lt (by omega)]
        refine ⟨c₁, c₂, yf, p,
          ⟨hc1B, hc2A, (Finset.mem_sdiff.mp hyfY).1, (Finset.mem_sdiff.mp hpX).1,
            by omega, by omega, by omega⟩,
          by rw [Finset.card_erase_of_mem hc1A]; omega, ?_⟩
        intro y hyB hyA _
        have hyY : y ∈ Y := Finset.mem_sdiff.mpr ⟨hyB, hyA⟩
        have hy_min : yMin ≤ cycDist p y := Finset.min'_le SY _ (Finset.mem_image_of_mem _ hyY)
        have hy_max : cycDist p y ≤ yMax := Finset.le_max' SY _ (Finset.mem_image_of_mem _ hyY)
        have hcc1_y : cycDist c₁ y = cycDist p y - (s + 1) := by
          rw [cycDist_rel p c₁ y, hc1_d,
            show cycDist p y + d - (s + 1) = d + (cycDist p y - (s + 1)) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · by_cases hg2 : yMax + 3 ≤ d
        · left
          let c₁ : Fin d := ⟨(p.val + (yMax + 1)) % d, Nat.mod_lt _ (by omega)⟩
          let c₂ : Fin d := ⟨(p.val + (yMax + 2)) % d, Nat.mod_lt _ (by omega)⟩
          have hc1_d : cycDist p c₁ = yMax + 1 := cycDist_shift p (by omega)
          have hc2_d : cycDist p c₂ = yMax + 2 := cycDist_shift p (by omega)
          have hc1_notX : c₁ ∉ X := fun h ↦ by have := hX_le c₁ h; omega
          have hc2_notX : c₂ ∉ X := fun h ↦ by have := hX_le c₂ h; omega
          have hc1_notY : c₁ ∉ Y := fun h ↦ by
            have : cycDist p c₁ ≤ yMax := Finset.le_max' SY _ (Finset.mem_image_of_mem _ h); omega
          have hc1A : c₁ ∈ sA := hmem_sA_of_notY c₁ hc1_notY
          have hc1B : c₁ ∈ sB := hmem_sB_of_notX c₁ hc1_notX
          have hc2B : c₂ ∈ sB := hmem_sB_of_notX c₂ hc2_notX
          have hB4 : 4 ≤ sB.card := by
            have hsub4 : ({yf, yl, c₁, c₂} : Finset (Fin d)) ⊆ sB := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl
              · exact (Finset.mem_sdiff.mp hyfY).1
              · exact (Finset.mem_sdiff.mp hylY).1
              · exact hc1B
              · exact hc2B
            have hne_12 : yf ≠ yl := fun h ↦ by rw [← h, hyf_d] at hyl_d; omega
            have hne_1c1 : yf ≠ c₁ := fun h ↦ by rw [← h, hyf_d] at hc1_d; omega
            have hne_1c2 : yf ≠ c₂ := fun h ↦ by rw [← h, hyf_d] at hc2_d; omega
            have hne_2c1 : yl ≠ c₁ := fun h ↦ by rw [← h, hyl_d] at hc1_d; omega
            have hne_2c2 : yl ≠ c₂ := fun h ↦ by rw [← h, hyl_d] at hc2_d; omega
            have hne_c1c2 : c₁ ≠ c₂ := fun h ↦ by rw [← h, hc1_d] at hc2_d; omega
            have hc4 : ({yf, yl, c₁, c₂} : Finset (Fin d)).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [hne_12, hne_1c1, hne_1c2]),
                Finset.card_insert_of_notMem (by simp [hne_2c1, hne_2c2]),
                Finset.card_pair hne_c1c2]
            exact hc4 ▸ Finset.card_le_card hsub4
          have hcc1_c2 : cycDist c₁ c₂ = 1 := by
            rw [cycDist_rel p c₁ c₂, hc1_d, hc2_d,
              show yMax + 2 + d - (yMax + 1) = d + 1 by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          have hcc1_p : cycDist c₁ p = d - (yMax + 1) := by
            rw [cycDist_rel p c₁ p, cycDist_self, zero_add, hc1_d, Nat.mod_eq_of_lt (by omega)]
          have hcc1_yf : cycDist c₁ yf = yMin + d - (yMax + 1) := by
            rw [cycDist_rel p c₁ yf, hc1_d, hyf_d, Nat.mod_eq_of_lt (by omega)]
          refine ⟨c₁, c₂, p, yf,
            ⟨hc1A, hc2B, (Finset.mem_sdiff.mp hpX).1, (Finset.mem_sdiff.mp hyfY).1,
              by omega, by omega, by omega⟩,
            by rw [Finset.card_erase_of_mem hc1B]; omega, ?_⟩
          intro x hxA hxB _
          have hx_le := hX_le x (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
          have hcc1_x : cycDist c₁ x = cycDist p x + d - (yMax + 1) := by
            rw [cycDist_rel p c₁ x, hc1_d, Nat.mod_eq_of_lt (by omega)]
          omega
        · exfalso
          by_cases hy2 : d = yMax + 2
          · let r : Fin d := ⟨(p.val + (d - 1)) % d, Nat.mod_lt _ (by omega)⟩
            have hr_d : cycDist p r = d - 1 := cycDist_shift p (by omega)
            refine not_isAltQuad_of_arc_sep r (L := yMin) (by omega)
              (fun a ha ↦ ?_) (fun b hb ↦ ?_) halt
            · have hlt_a := cycDist_lt p a
              rcases hsA_out a ha with hle | hge
              · rw [cycDist_rel p r a, hr_d,
                  show cycDist p a + d - (d - 1) = cycDist p a + 1 by omega,
                  Nat.mod_eq_of_lt (by omega)]; omega
              · have ha_eq : cycDist p a = d - 1 := by omega
                rw [cycDist_rel p r a, hr_d, ha_eq,
                  show d - 1 + d - (d - 1) = d by omega, Nat.mod_self]; omega
            · have hge := hsB_ge b hb
              have hlt_b := cycDist_lt p b
              by_cases hlast : cycDist p b = d - 1
              · left
                rw [cycDist_rel p r b, hr_d, hlast,
                  show d - 1 + d - (d - 1) = d by omega, Nat.mod_self]
              · right
                rw [cycDist_rel p r b, hr_d,
                  show cycDist p b + d - (d - 1) = cycDist p b + 1 by omega,
                  Nat.mod_eq_of_lt (by omega)]; omega
          · refine not_isAltQuad_of_arc_sep p (L := yMin - 1) (by omega)
              (fun a ha ↦ ?_) (fun b hb ↦ ?_) halt
            · have hlt_a := cycDist_lt p a
              rcases hsA_out a ha with hle | hge
              · exact hle
              · omega
            · right; have hge := hsB_ge b hb; omega

/-- Main cyclic escape trichotomy on `Fin d` (`4 ≤ d`). -/
lemma cyclic_escape_dichotomy {d : ℕ} (hd : 4 ≤ d)
    {sA sB : Finset (Fin d)} (hAB : sA ∪ sB = Finset.univ)
    (hA3 : 3 ≤ sA.card) (hB3 : 3 ≤ sB.card)
    (halt : ∃ u₀ u₁ u₂ u₃ : Fin d, IsAltQuad sA sB u₀ u₁ u₂ u₃) :
    HasArcConfinedEscape sA sB ∨ HasArcConfinedEscape sB sA ∨ HasEightPointAlternation sA sB := by
  have haltBA : ∃ u₀ u₁ u₂ u₃ : Fin d, IsAltQuad sB sA u₀ u₁ u₂ u₃ := by
    obtain ⟨u₀, u₁, u₂, u₃, hu₀A, hu₁B, hu₂A, hu₃B, h01, h12, h23⟩ := halt
    have hlt3 : cycDist u₀ u₃ < d := cycDist_lt u₀ u₃
    refine ⟨u₁, u₂, u₃, u₀, hu₁B, hu₂A, hu₃B, hu₀A, ?_, ?_, ?_⟩
    · rw [cycDist_rel u₀ u₁ u₂, show cycDist u₀ u₂ + d - cycDist u₀ u₁ =
        d + (cycDist u₀ u₂ - cycDist u₀ u₁) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [cycDist_rel u₀ u₁ u₂, cycDist_rel u₀ u₁ u₃,
        show cycDist u₀ u₂ + d - cycDist u₀ u₁ = d + (cycDist u₀ u₂ - cycDist u₀ u₁) by omega,
        show cycDist u₀ u₃ + d - cycDist u₀ u₁ = d + (cycDist u₀ u₃ - cycDist u₀ u₁) by omega,
        Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [cycDist_rel u₀ u₁ u₃, cycDist_rel u₀ u₁ u₀, cycDist_self, zero_add,
        show cycDist u₀ u₃ + d - cycDist u₀ u₁ = d + (cycDist u₀ u₃ - cycDist u₀ u₁) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  by_cases hAB1 : (sA \ sB).card ≤ 1
  · exact Or.inl (hasArcConfinedEscape_of_sdiff_le_one hd hAB hA3 hB3 hAB1 halt)
  · by_cases hBA1 : (sB \ sA).card ≤ 1
    · exact Or.inr (Or.inl (hasArcConfinedEscape_of_sdiff_le_one hd
        (Finset.union_comm sA sB ▸ hAB) hB3 hA3 hBA1 haltBA))
    · have hX2 : 2 ≤ (sA \ sB).card := by omega
      have hY2 : 2 ≤ (sB \ sA).card := by omega
      have hXY_disj : Disjoint (sA \ sB) (sB \ sA) :=
        Finset.disjoint_left.mpr fun x hxX hxY ↦
          (Finset.mem_sdiff.mp hxX).2 (Finset.mem_sdiff.mp hxY).1
      rcases cyclic_split_or_obstruction (sA \ sB) (sB \ sA) hX2 hY2 with
        ⟨x₀, _, _, _, _, hx0, _, _⟩ | haltXY | ⟨p₀, q₀, hpq₀, hX_arc, hY_arc⟩
      · exact (Finset.disjoint_left.mp hXY_disj (Finset.mem_inter.mp hx0).1
          (Finset.mem_inter.mp hx0).2).elim
      · obtain ⟨i₁, j₁, i₂, j₂, h1, h2, h3_, hor⟩ := haltXY
        obtain ⟨x₀, y₀, x₁, y₁, hx₀X, hy₀Y, hx₁X, hy₁Y, hd01, hd12, hd23⟩ :=
          exists_altQuad_of_sorted_alt h1 h2 h3_ hor
        have hlt_x0 : cycDist x₀ y₁ < d := cycDist_lt x₀ y₁
        have hy1_x0 : cycDist y₁ x₀ = d - cycDist x₀ y₁ := by
          rw [cycDist_rel x₀ y₁ x₀, cycDist_self, zero_add, Nat.mod_eq_of_lt (by omega)]
        have hy1_y0 : cycDist y₁ y₀ = cycDist x₀ y₀ + d - cycDist x₀ y₁ := by
          rw [cycDist_rel x₀ y₁ y₀, Nat.mod_eq_of_lt (by omega)]
        have hy1_x1 : cycDist y₁ x₁ = cycDist x₀ x₁ + d - cycDist x₀ y₁ := by
          rw [cycDist_rel x₀ y₁ x₁, Nat.mod_eq_of_lt (by omega)]
        rcases extremal_pair_or_isolated hB3 hy₁Y hy₀Y hx₀X hx₁X
            (by omega) (by omega) (by omega) with hesc1 | ⟨a₁, a₂, ha₁, ha₂, ha1_pos, ha12, ha2_y0⟩
        · exact Or.inl hesc1
        have ha2_lt_d : cycDist y₁ a₂ < d := cycDist_lt y₁ a₂
        have ha2_y0' : cycDist a₂ y₀ = cycDist y₁ y₀ - cycDist y₁ a₂ := by
          rw [cycDist_rel y₁ a₂ y₀,
            show cycDist y₁ y₀ + d - cycDist y₁ a₂ = d + (cycDist y₁ y₀ - cycDist y₁ a₂) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have ha2_x1' : cycDist a₂ x₁ = cycDist y₁ x₁ - cycDist y₁ a₂ := by
          rw [cycDist_rel y₁ a₂ x₁,
            show cycDist y₁ x₁ + d - cycDist y₁ a₂ = d + (cycDist y₁ x₁ - cycDist y₁ a₂) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have ha2_y1' : cycDist a₂ y₁ = d - cycDist y₁ a₂ := by
          rw [cycDist_rel y₁ a₂ y₁, cycDist_self, zero_add, Nat.mod_eq_of_lt (by omega)]
        have ha2_a1' : cycDist a₂ a₁ = cycDist y₁ a₁ + d - cycDist y₁ a₂ := by
          rw [cycDist_rel y₁ a₂ a₁, Nat.mod_eq_of_lt (by omega)]
        rcases extremal_pair_or_isolated hA3 ha₂ hx₁X hy₀Y hy₁Y
            (by omega) (by omega) (by omega) with hesc2 | ⟨b₁, b₂, hb₁, hb₂, hb1_pos, hb12, hb2_x1⟩
        · exact Or.inr (Or.inl hesc2)
        have hb2_lt_d : cycDist a₂ b₂ < d := cycDist_lt a₂ b₂
        have hb2_x1' : cycDist b₂ x₁ = cycDist a₂ x₁ - cycDist a₂ b₂ := by
          rw [cycDist_rel a₂ b₂ x₁,
            show cycDist a₂ x₁ + d - cycDist a₂ b₂ = d + (cycDist a₂ x₁ - cycDist a₂ b₂) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hb2_y1' : cycDist b₂ y₁ = cycDist a₂ y₁ - cycDist a₂ b₂ := by
          rw [cycDist_rel a₂ b₂ y₁,
            show cycDist a₂ y₁ + d - cycDist a₂ b₂ = d + (cycDist a₂ y₁ - cycDist a₂ b₂) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hb2_a1' : cycDist b₂ a₁ = cycDist a₂ a₁ - cycDist a₂ b₂ := by
          rw [cycDist_rel a₂ b₂ a₁,
            show cycDist a₂ a₁ + d - cycDist a₂ b₂ = d + (cycDist a₂ a₁ - cycDist a₂ b₂) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hb2_b1' : cycDist b₂ b₁ = cycDist a₂ b₁ + d - cycDist a₂ b₂ := by
          rw [cycDist_rel a₂ b₂ b₁, Nat.mod_eq_of_lt (by omega)]
        rcases extremal_pair_or_isolated hB3 hb₂ hy₁Y hx₁X ha₁
            (by omega) (by omega) (by omega) with hesc3 | ⟨a₃, a₄, ha₃, ha₄, ha3_pos, ha34, ha4_y1⟩
        · exact Or.inl hesc3
        have ha4_lt_d : cycDist b₂ a₄ < d := cycDist_lt b₂ a₄
        have ha4_y1' : cycDist a₄ y₁ = cycDist b₂ y₁ - cycDist b₂ a₄ := by
          rw [cycDist_rel b₂ a₄ y₁,
            show cycDist b₂ y₁ + d - cycDist b₂ a₄ = d + (cycDist b₂ y₁ - cycDist b₂ a₄) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have ha4_a1' : cycDist a₄ a₁ = cycDist b₂ a₁ - cycDist b₂ a₄ := by
          rw [cycDist_rel b₂ a₄ a₁,
            show cycDist b₂ a₁ + d - cycDist b₂ a₄ = d + (cycDist b₂ a₁ - cycDist b₂ a₄) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have ha4_b1' : cycDist a₄ b₁ = cycDist b₂ b₁ - cycDist b₂ a₄ := by
          rw [cycDist_rel b₂ a₄ b₁,
            show cycDist b₂ b₁ + d - cycDist b₂ a₄ = d + (cycDist b₂ b₁ - cycDist b₂ a₄) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rcases extremal_pair_or_isolated hA3 ha₄ ha₁ hy₁Y hb₁
            (by omega) (by omega) (by omega) with hesc4 | ⟨b₃, b₄, hb₃, hb₄, hb3_pos, hb34, hb4_a1⟩
        · exact Or.inr (Or.inl hesc4)
        right; right
        have ha1_a2 : cycDist a₁ a₂ = cycDist y₁ a₂ - cycDist y₁ a₁ := by
          rw [cycDist_rel y₁ a₁ a₂,
            show cycDist y₁ a₂ + d - cycDist y₁ a₁ = d + (cycDist y₁ a₂ - cycDist y₁ a₁) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have ha1_b1 : cycDist a₁ b₁ = cycDist a₂ b₁ + cycDist a₁ a₂ := by
          rw [cycDist_rel a₂ a₁ b₁, ha2_a1',
            show cycDist a₂ b₁ + d - (cycDist y₁ a₁ + d - cycDist y₁ a₂) =
              cycDist a₂ b₁ + (cycDist y₁ a₂ - cycDist y₁ a₁) by omega,
            Nat.mod_eq_of_lt (by omega), ha1_a2]
        have ha1_b2 : cycDist a₁ b₂ = cycDist a₂ b₂ + cycDist a₁ a₂ := by
          rw [cycDist_rel a₂ a₁ b₂, ha2_a1',
            show cycDist a₂ b₂ + d - (cycDist y₁ a₁ + d - cycDist y₁ a₂) =
              cycDist a₂ b₂ + (cycDist y₁ a₂ - cycDist y₁ a₁) by omega,
            Nat.mod_eq_of_lt (by omega), ha1_a2]
        have ha1_a3 : cycDist a₁ a₃ = cycDist b₂ a₃ + cycDist a₁ b₂ := by
          rw [cycDist_rel b₂ a₁ a₃, hb2_a1', ha2_a1', ha1_b2, ha1_a2,
            show cycDist b₂ a₃ + d - (cycDist y₁ a₁ + d - cycDist y₁ a₂ - cycDist a₂ b₂) =
              cycDist b₂ a₃ + (cycDist a₂ b₂ + (cycDist y₁ a₂ - cycDist y₁ a₁)) by omega,
            Nat.mod_eq_of_lt (by omega)]
        have ha1_a4 : cycDist a₁ a₄ = cycDist b₂ a₄ + cycDist a₁ b₂ := by
          rw [cycDist_rel b₂ a₁ a₄, hb2_a1', ha2_a1', ha1_b2, ha1_a2,
            show cycDist b₂ a₄ + d - (cycDist y₁ a₁ + d - cycDist y₁ a₂ - cycDist a₂ b₂) =
              cycDist b₂ a₄ + (cycDist a₂ b₂ + (cycDist y₁ a₂ - cycDist y₁ a₁)) by omega,
            Nat.mod_eq_of_lt (by omega)]
        have ha1_b3 : cycDist a₁ b₃ = cycDist a₄ b₃ + cycDist a₁ a₄ := by
          rw [cycDist_rel a₄ a₁ b₃, ha4_a1', hb2_a1', ha2_a1', ha1_a4, ha1_b2, ha1_a2,
            show cycDist a₄ b₃ + d -
                (cycDist y₁ a₁ + d - cycDist y₁ a₂ - cycDist a₂ b₂ - cycDist b₂ a₄) =
              cycDist a₄ b₃ +
                (cycDist b₂ a₄ + (cycDist a₂ b₂ + (cycDist y₁ a₂ - cycDist y₁ a₁))) by omega,
            Nat.mod_eq_of_lt (by omega)]
        have ha1_b4 : cycDist a₁ b₄ = cycDist a₄ b₄ + cycDist a₁ a₄ := by
          rw [cycDist_rel a₄ a₁ b₄, ha4_a1', hb2_a1', ha2_a1', ha1_a4, ha1_b2, ha1_a2,
            show cycDist a₄ b₄ + d -
                (cycDist y₁ a₁ + d - cycDist y₁ a₂ - cycDist a₂ b₂ - cycDist b₂ a₄) =
              cycDist a₄ b₄ +
                (cycDist b₂ a₄ + (cycDist a₂ b₂ + (cycDist y₁ a₂ - cycDist y₁ a₁))) by omega,
            Nat.mod_eq_of_lt (by omega)]
        exact ⟨a₁, a₂, b₁, b₂, a₃, a₄, b₃, b₄, ha₁, ha₂, ha₃, ha₄, hb₁, hb₂, hb₃, hb₄,
          by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · -- Tighten `InCyclicArc d p₀ q₀` on disjoint `X = sA \ sB` and `Y = sB \ sA`
        let s₀ := cycDist p₀ q₀
        have hs₀_pos : 0 < s₀ := by
          by_contra h0; exact hpq₀ ((cycDist_eq_zero_iff p₀ q₀).mp (by omega)).symm
        have hs₀_lt : s₀ < d := cycDist_lt p₀ q₀
        let IX := (sA \ sB).image (cycDist p₀)
        have hIX_card : 2 ≤ IX.card := by
          rw [Finset.card_image_of_injective _ (cycDist_inj_right p₀)]; exact hX2
        have hIX_ne : IX.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨p, hpX, hp_min⟩ := Finset.mem_image.mp (Finset.min'_mem IX hIX_ne)
        obtain ⟨xl, hxlX, hxl_max⟩ := Finset.mem_image.mp (Finset.max'_mem IX hIX_ne)
        have hp_lt_xl : cycDist p₀ p < cycDist p₀ xl := by
          have hle : cycDist p₀ p ≤ cycDist p₀ xl := by
            rw [hp_min, hxl_max]; exact Finset.min'_le IX _ (Finset.max'_mem IX hIX_ne)
          by_contra hge
          have heq : IX.min' hIX_ne = IX.max' hIX_ne := by omega
          have hsub1 : IX ⊆ {IX.min' hIX_ne} := fun k hk ↦ Finset.mem_singleton.mpr
            (le_antisymm (heq ▸ Finset.le_max' IX k hk) (Finset.min'_le IX k hk))
          have := (Finset.card_le_card hsub1).trans (Finset.card_singleton _).le
          omega
        have hxl_le_s0 : cycDist p₀ xl ≤ s₀ := inCyclicArc_iff_cycDist.mp (hX_arc xl hxlX)
        let s := cycDist p₀ xl - cycDist p₀ p
        have hs0 : 0 < s := by dsimp only [s]; omega
        have hsd : s < d := by dsimp only [s]; omega
        have hxl_eq : (⟨(p.val + s) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = xl := by
          have hpxl : cycDist p xl = s := by
            rw [cycDist_rel p₀ p xl,
              show cycDist p₀ xl + d - cycDist p₀ p = d + (cycDist p₀ xl - cycDist p₀ p) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt hsd]
          apply Fin.ext; dsimp only; rw [← hpxl, shift_cycDist_val]
        have hX_le : ∀ x ∈ sA \ sB, cycDist p x ≤ s := fun x hx ↦ by
          have hmin_x : cycDist p₀ p ≤ cycDist p₀ x := by
            rw [hp_min]; exact Finset.min'_le IX _ (Finset.mem_image_of_mem _ hx)
          have hmax_x : cycDist p₀ x ≤ cycDist p₀ xl := by
            rw [hxl_max]; exact Finset.le_max' IX _ (Finset.mem_image_of_mem _ hx)
          rw [cycDist_rel p₀ p x,
            show cycDist p₀ x + d - cycDist p₀ p = d + (cycDist p₀ x - cycDist p₀ p) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          dsimp only [s]; omega
        have hY_out : ∀ y ∈ sB \ sA, cycDist p y = 0 ∨ s ≤ cycDist p y := fun y hy ↦ by
          right
          have hqy : cycDist q₀ y ≤ cycDist q₀ p₀ := inCyclicArc_iff_cycDist.mp (hY_arc y hy)
          have hqp₀ : cycDist q₀ p₀ = d - s₀ := by
            rw [cycDist_rel p₀ q₀ p₀, cycDist_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [hqp₀, cycDist_rel p₀ q₀ y] at hqy
          have hy_ne_p : y ≠ p := fun h ↦ Finset.disjoint_left.mp hXY_disj hpX (h ▸ hy)
          have hy_lt : cycDist p₀ y < d := cycDist_lt p₀ y
          by_cases hy0 : cycDist p₀ y = 0
          · have hp_pos : 0 < cycDist p₀ p := by
              by_contra hp0_z
              have hpy : p = y :=
                (cycDist_eq_zero_iff p₀ p).mp (by omega) |>.trans
                  ((cycDist_eq_zero_iff p₀ y).mp hy0).symm
              exact hy_ne_p hpy.symm
            rw [cycDist_rel p₀ p y, hy0, zero_add, Nat.mod_eq_of_lt (by omega)]
            dsimp only [s]; omega
          · have hs0_le_y : s₀ ≤ cycDist p₀ y := by
              by_contra hlt_s0
              rw [Nat.mod_eq_of_lt (by omega)] at hqy; omega
            rw [cycDist_rel p₀ p y,
              show cycDist p₀ y + d - cycDist p₀ p = d + (cycDist p₀ y - cycDist p₀ p) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            dsimp only [s]; omega
        rcases cyclic_escape_of_sdiff_sep hd hAB hA3 hB3 hY2 halt hs0 hsd hpX
            (hxl_eq.symm ▸ hxlX) hX_le hY_out with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)

lemma four_le_sdiff_of_hasEightPointAlternation {d : ℕ} {sA sB : Finset (Fin d)}
    (h8 : HasEightPointAlternation sA sB) :
    4 ≤ (sA \ sB).card ∧ 4 ≤ (sB \ sA).card := by
  obtain ⟨a₁, a₂, b₁, b₂, a₃, a₄, b₃, b₄, ha₁, ha₂, ha₃, ha₄, hb₁, hb₂, hb₃, hb₄,
    h01, h12, h23, h34, h45, h56, h67⟩ := h8
  have ha0 : cycDist a₁ a₁ = 0 := cycDist_self a₁
  have hmk4 : ∀ {S : Finset (Fin d)} (u₁ u₂ u₃ u₄ : Fin d),
      u₁ ∈ S → u₂ ∈ S → u₃ ∈ S → u₄ ∈ S →
      cycDist a₁ u₁ < cycDist a₁ u₂ → cycDist a₁ u₂ < cycDist a₁ u₃ →
      cycDist a₁ u₃ < cycDist a₁ u₄ → 4 ≤ S.card := by
    intro S u₁ u₂ u₃ u₄ m1 m2 m3 m4 l12 l23 l34
    have n12 : u₁ ≠ u₂ := fun h ↦ by rw [h] at l12; omega
    have n13 : u₁ ≠ u₃ := fun h ↦ by rw [h] at l12; omega
    have n14 : u₁ ≠ u₄ := fun h ↦ by rw [h] at l12; omega
    have n23 : u₂ ≠ u₃ := fun h ↦ by rw [h] at l23; omega
    have n24 : u₂ ≠ u₄ := fun h ↦ by rw [h] at l23; omega
    have n34 : u₃ ≠ u₄ := fun h ↦ by rw [h] at l34; omega
    have hsub : ({u₁, u₂, u₃, u₄} : Finset (Fin d)) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({u₁, u₂, u₃, u₄} : Finset (Fin d)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
        Finset.card_insert_of_notMem (by simp [n23, n24]), Finset.card_pair n34]
    exact hc4 ▸ Finset.card_le_card hsub
  exact ⟨hmk4 a₁ a₂ a₃ a₄ ha₁ ha₂ ha₃ ha₄ (by omega) (by omega) (by omega),
    hmk4 b₁ b₂ b₃ b₄ hb₁ hb₂ hb₃ hb₄ (by omega) (by omega) (by omega)⟩

lemma hasEightPointAlternation_symm {d : ℕ} {sA sB : Finset (Fin d)}
    (h8 : HasEightPointAlternation sA sB) :
    HasEightPointAlternation sB sA := by
  obtain ⟨a₁, a₂, b₁, b₂, a₃, a₄, b₃, b₄, ha₁, ha₂, ha₃, ha₄, hb₁, hb₂, hb₃, hb₄,
    h01, h12, h23, h34, h45, h56, h67⟩ := h8
  have hlt : cycDist a₁ b₄ < d := cycDist_lt a₁ b₄
  have hsub : ∀ z : Fin d, cycDist a₁ b₁ ≤ cycDist a₁ z →
      cycDist b₁ z = cycDist a₁ z - cycDist a₁ b₁ := fun z hz ↦ by
    have := cycDist_lt a₁ z
    rw [cycDist_rel a₁ b₁ z,
      show cycDist a₁ z + d - cycDist a₁ b₁ = d + (cycDist a₁ z - cycDist a₁ b₁) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hb1_b2 := hsub b₂ (by omega)
  have hb1_a3 := hsub a₃ (by omega)
  have hb1_a4 := hsub a₄ (by omega)
  have hb1_b3 := hsub b₃ (by omega)
  have hb1_b4 := hsub b₄ (by omega)
  have hb1_a1 : cycDist b₁ a₁ = d - cycDist a₁ b₁ := by
    rw [cycDist_rel a₁ b₁ a₁, cycDist_self, zero_add, Nat.mod_eq_of_lt (by omega)]
  have hb1_a2 : cycDist b₁ a₂ = cycDist a₁ a₂ + d - cycDist a₁ b₁ := by
    rw [cycDist_rel a₁ b₁ a₂, Nat.mod_eq_of_lt (by omega)]
  exact ⟨b₁, b₂, a₃, a₄, b₃, b₄, a₁, a₂, hb₁, hb₂, hb₃, hb₄, ha₃, ha₄, ha₁, ha₂,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma exists_altQuad_of_eightPointAlternation {d : ℕ} {sA sB : Finset (Fin d)}
    (h8 : HasEightPointAlternation sA sB) {i₀ : Fin d} (hi₀ : i₀ ∈ sA) :
    ∃ u₁ u₂ u₃ : Fin d, IsAltQuad sA sB i₀ u₁ u₂ u₃ := by
  obtain ⟨a₁, _, b₁, _, a₃, _, b₃, b₄, ha₁, _, ha₃, _, hb₁, _, hb₃, _,
    h01, h12, h23, h34, h45, h56, h67⟩ := h8
  have hlt_b4 : cycDist a₁ b₄ < d := cycDist_lt a₁ b₄
  have hlt_i0 : cycDist a₁ i₀ < d := cycDist_lt a₁ i₀
  have hi₀_ne_b1 : cycDist a₁ i₀ ≠ cycDist a₁ b₁ := fun h ↦
    (Finset.mem_sdiff.mp hb₁).2 (cycDist_inj_right a₁ h ▸ hi₀)
  have hi₀_ne_b3 : cycDist a₁ i₀ ≠ cycDist a₁ b₃ := fun h ↦
    (Finset.mem_sdiff.mp hb₃).2 (cycDist_inj_right a₁ h ▸ hi₀)
  by_cases hc1 : cycDist a₁ i₀ < cycDist a₁ b₁
  · have hd1 : cycDist i₀ b₁ = cycDist a₁ b₁ - cycDist a₁ i₀ := by
      rw [cycDist_rel a₁ i₀ b₁,
        show cycDist a₁ b₁ + d - cycDist a₁ i₀ = d + (cycDist a₁ b₁ - cycDist a₁ i₀) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hd2 : cycDist i₀ a₃ = cycDist a₁ a₃ - cycDist a₁ i₀ := by
      rw [cycDist_rel a₁ i₀ a₃,
        show cycDist a₁ a₃ + d - cycDist a₁ i₀ = d + (cycDist a₁ a₃ - cycDist a₁ i₀) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hd3 : cycDist i₀ b₃ = cycDist a₁ b₃ - cycDist a₁ i₀ := by
      rw [cycDist_rel a₁ i₀ b₃,
        show cycDist a₁ b₃ + d - cycDist a₁ i₀ = d + (cycDist a₁ b₃ - cycDist a₁ i₀) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨b₁, a₃, b₃, hi₀, (Finset.mem_sdiff.mp hb₁).1, (Finset.mem_sdiff.mp ha₃).1,
      (Finset.mem_sdiff.mp hb₃).1, by omega, by omega, by omega⟩
  · by_cases hc3 : cycDist a₁ i₀ < cycDist a₁ b₃
    · have hd1 : cycDist i₀ b₃ = cycDist a₁ b₃ - cycDist a₁ i₀ := by
        rw [cycDist_rel a₁ i₀ b₃,
          show cycDist a₁ b₃ + d - cycDist a₁ i₀ = d + (cycDist a₁ b₃ - cycDist a₁ i₀) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hd2 : cycDist i₀ a₁ = d - cycDist a₁ i₀ := by
        rw [cycDist_rel a₁ i₀ a₁, cycDist_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      have hd3 : cycDist i₀ b₁ = cycDist a₁ b₁ + d - cycDist a₁ i₀ := by
        rw [cycDist_rel a₁ i₀ b₁, Nat.mod_eq_of_lt (by omega)]
      exact ⟨b₃, a₁, b₁, hi₀, (Finset.mem_sdiff.mp hb₃).1, (Finset.mem_sdiff.mp ha₁).1,
        (Finset.mem_sdiff.mp hb₁).1, by omega, by omega, by omega⟩
    · have hd1 : cycDist i₀ b₁ = cycDist a₁ b₁ + d - cycDist a₁ i₀ := by
        rw [cycDist_rel a₁ i₀ b₁, Nat.mod_eq_of_lt (by omega)]
      have hd2 : cycDist i₀ a₃ = cycDist a₁ a₃ + d - cycDist a₁ i₀ := by
        rw [cycDist_rel a₁ i₀ a₃, Nat.mod_eq_of_lt (by omega)]
      have hd3 : cycDist i₀ b₃ = cycDist a₁ b₃ + d - cycDist a₁ i₀ := by
        rw [cycDist_rel a₁ i₀ b₃, Nat.mod_eq_of_lt (by omega)]
      exact ⟨b₁, a₃, b₃, hi₀, (Finset.mem_sdiff.mp hb₁).1, (Finset.mem_sdiff.mp ha₃).1,
        (Finset.mem_sdiff.mp hb₃).1, by omega, by omega, by omega⟩

end CyclicEscapeCombinatorics

section TerminalEscapeHelpers

/-- Non-adjacency indicator on `Fin 4` for the 4-vertex path induced by a cycle-square
neighborhood. -/
def p4NonAdj (i j : Fin 4) : Bool :=
  (i == 0 && j == 2) || (i == 2 && j == 0) ||
  (i == 0 && j == 3) || (i == 3 && j == 0) ||
  (i == 1 && j == 3) || (i == 3 && j == 1)

@[simp] lemma p4NonAdj_self (i : Fin 4) : p4NonAdj i i = false := by
  fin_cases i <;> decide

lemma exists_p4_split_escape (sA sB : Finset (Fin 4))
    (hA : 3 ≤ sA.card) (hB : 3 ≤ sB.card) (hAB : sA ∪ sB = Finset.univ) :
    (∃ i ∈ sA, ∃ a ∈ sA, p4NonAdj i a = true ∧ ∀ k ∈ sA, k ∉ sB → k = i) ∨
      (∃ i ∈ sB, ∃ a ∈ sB, p4NonAdj i a = true ∧ ∀ k ∈ sB, k ∉ sA → k = i) := by
  revert sA sB hA hB hAB
  decide

private def cyclePowerNbhdVal {n : ℕ} (v₀ : Fin n) (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => (v₀.val + n - 2) % n
  | 1 => (v₀.val + n - 1) % n
  | 2 => (v₀.val + 1) % n
  | _ => (v₀.val + 2) % n

/-- Indexing `(v₀ - 2, v₀ - 1, v₀ + 1, v₀ + 2)` of the four neighbors of `v₀` in
`cyclePowerGraph n 2`. -/
def cyclePowerNbhdEquiv {n : ℕ} (v₀ : Fin n) (i : Fin 4) : Fin n :=
  ⟨cyclePowerNbhdVal v₀ i, by
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact v₀.elim0)
    fin_cases i <;> exact Nat.mod_lt _ hn0⟩

private lemma mod_shift_eq_val {n a k : ℕ} (ha : a < n) (hk : k < n) :
    ((a + n - k) % n + k) % n = a := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show a + n - k + k = a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma not_mod_add_self {n a d : ℕ} (ha : a < n) (hd1 : 1 ≤ d) (hdn : d < n) :
    (a + d) % n ≠ a := by
  intro hmod
  have h0 : (a + d) % n = a % n := hmod.trans (Nat.mod_eq_of_lt ha).symm
  have hdvd : n ∣ d := by
    have h1 := (Nat.modEq_iff_dvd' (by omega : a ≤ a + d)).mp h0.symm
    simpa [Nat.add_sub_cancel_left] using h1
  have := Nat.le_of_dvd (by omega) hdvd
  omega

lemma cyclePowerNbhd_inj {n : ℕ} (hn : 7 ≤ n) (v₀ : Fin n) :
    Function.Injective (cyclePowerNbhdEquiv v₀) := by
  have hv := v₀.isLt
  have hstep : ∀ {a b d : ℕ}, a < n → 1 ≤ d → d < n → (a + d) % n = b → a ≠ b :=
    fun {a b d} ha hd1 hdn hmod hab ↦ not_mod_add_self ha hd1 hdn (hab ▸ hmod)
  have h01 : cyclePowerNbhdVal v₀ 0 ≠ cyclePowerNbhdVal v₀ 1 :=
    hstep (Nat.mod_lt _ (by omega)) (d := 1) (by omega) (by omega) (by
      change ((v₀.val + n - 2) % n + 1) % n = (v₀.val + n - 1) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show v₀.val + n - 2 + 1 =
          v₀.val + n - 1 by omega])
  have h02 : cyclePowerNbhdVal v₀ 0 ≠ cyclePowerNbhdVal v₀ 2 :=
    hstep (Nat.mod_lt _ (by omega)) (d := 3) (by omega) (by omega) (by
      change ((v₀.val + n - 2) % n + 3) % n = (v₀.val + 1) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show v₀.val + n - 2 + 3 = (v₀.val + 1) + n by omega, Nat.add_mod_right])
  have h03 : cyclePowerNbhdVal v₀ 0 ≠ cyclePowerNbhdVal v₀ 3 :=
    hstep (Nat.mod_lt _ (by omega)) (d := 4) (by omega) (by omega) (by
      change ((v₀.val + n - 2) % n + 4) % n = (v₀.val + 2) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show v₀.val + n - 2 + 4 = (v₀.val + 2) + n by omega, Nat.add_mod_right])
  have h12 : cyclePowerNbhdVal v₀ 1 ≠ cyclePowerNbhdVal v₀ 2 :=
    hstep (Nat.mod_lt _ (by omega)) (d := 2) (by omega) (by omega) (by
      change ((v₀.val + n - 1) % n + 2) % n = (v₀.val + 1) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show v₀.val + n - 1 + 2 = (v₀.val + 1) + n by omega, Nat.add_mod_right])
  have h13 : cyclePowerNbhdVal v₀ 1 ≠ cyclePowerNbhdVal v₀ 3 :=
    hstep (Nat.mod_lt _ (by omega)) (d := 3) (by omega) (by omega) (by
      change ((v₀.val + n - 1) % n + 3) % n = (v₀.val + 2) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show v₀.val + n - 1 + 3 = (v₀.val + 2) + n by omega, Nat.add_mod_right])
  have h23 : cyclePowerNbhdVal v₀ 2 ≠ cyclePowerNbhdVal v₀ 3 :=
    hstep (Nat.mod_lt _ (by omega)) (d := 1) (by omega) (by omega) (by
      change ((v₀.val + 1) % n + 1) % n = (v₀.val + 2) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show v₀.val + 1 + 1 = v₀.val + 2 by omega])
  intro i j hij
  have hval : cyclePowerNbhdVal v₀ i = cyclePowerNbhdVal v₀ j := congrArg Fin.val hij
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (h01 hval).elim | exact (h01 hval.symm).elim
    | exact (h02 hval).elim | exact (h02 hval.symm).elim
    | exact (h03 hval).elim | exact (h03 hval.symm).elim
    | exact (h12 hval).elim | exact (h12 hval.symm).elim
    | exact (h13 hval).elim | exact (h13 hval.symm).elim
    | exact (h23 hval).elim | exact (h23 hval.symm).elim

lemma cyclePowerNbhd_range {n : ℕ} (hn : 7 ≤ n) (v₀ : Fin n) :
    Set.range (cyclePowerNbhdEquiv v₀) = (cyclePowerGraph n 2).neighborSet v₀ := by
  ext y
  rw [Set.mem_range, mem_neighborSet, cyclePowerGraph_adj]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · refine ⟨fun h ↦ not_mod_add_self v₀.isLt (d := n - 2) (by omega) (by omega) ?_,
        2, by simp, Or.inr ?_⟩
      · rw [show v₀.val + (n - 2) = v₀.val + n - 2 by omega]
        exact (congrArg Fin.val h).symm
      · change v₀.val % n = ((v₀.val + n - 2) % n + 2) % n
        rw [Nat.mod_eq_of_lt v₀.isLt, mod_shift_eq_val v₀.isLt (by omega)]
    · refine ⟨fun h ↦ not_mod_add_self v₀.isLt (d := n - 1) (by omega) (by omega) ?_,
        1, by simp, Or.inr ?_⟩
      · rw [show v₀.val + (n - 1) = v₀.val + n - 1 by omega]
        exact (congrArg Fin.val h).symm
      · change v₀.val % n = ((v₀.val + n - 1) % n + 1) % n
        rw [Nat.mod_eq_of_lt v₀.isLt, mod_shift_eq_val v₀.isLt (by omega)]
    · refine ⟨fun h ↦ not_mod_add_self v₀.isLt (d := 1) (by omega) (by omega)
        (congrArg Fin.val h.symm), 1, by simp, Or.inl (Nat.mod_mod _ _)⟩
    · refine ⟨fun h ↦ not_mod_add_self v₀.isLt (d := 2) (by omega) (by omega)
        (congrArg Fin.val h.symm), 2, by simp, Or.inl (Nat.mod_mod _ _)⟩
  · rintro ⟨_, s, hs, hmod⟩
    have hs12 : s = 1 ∨ s = 2 := by rw [Finset.mem_Icc] at hs; omega
    rcases hs12 with rfl | rfl
    · rcases hmod with h1 | h1
      · refine ⟨2, Fin.ext ?_⟩
        change (v₀.val + 1) % n = y.val
        have hm : y.val % n = (v₀.val + 1) % n := h1
        rw [← hm, Nat.mod_eq_of_lt y.isLt]
      · refine ⟨1, Fin.ext ?_⟩
        change (v₀.val + n - 1) % n = y.val
        have hv : v₀.val = (y.val + 1) % n := by rw [← Nat.mod_eq_of_lt v₀.isLt]; exact h1
        rw [hv]
        by_cases hy1 : y.val + 1 < n
        · rw [Nat.mod_eq_of_lt hy1, show y.val + 1 + n - 1 = y.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
        · have hy_eq : y.val + 1 = n := by have := y.isLt; omega
          rw [hy_eq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rcases hmod with h2 | h2
      · refine ⟨3, Fin.ext ?_⟩
        change (v₀.val + 2) % n = y.val
        have hm : y.val % n = (v₀.val + 2) % n := h2
        rw [← hm, Nat.mod_eq_of_lt y.isLt]
      · refine ⟨0, Fin.ext ?_⟩
        change (v₀.val + n - 2) % n = y.val
        have hv : v₀.val = (y.val + 2) % n := by rw [← Nat.mod_eq_of_lt v₀.isLt]; exact h2
        rw [hv]
        by_cases hy2 : y.val + 2 < n
        · rw [Nat.mod_eq_of_lt hy2, show y.val + 2 + n - 2 = y.val + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
        · have _hy_lt := y.isLt
          have hmod' : (y.val + 2) % n = y.val + 2 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod', show (y.val + 2 - n) + n - 2 = y.val by omega, Nat.mod_eq_of_lt y.isLt]

lemma not_adj_cyclePowerNbhd_of_p4NonAdj {n : ℕ} (hn : 7 ≤ n) (v₀ : Fin n)
    {i j : Fin 4} (hnon : p4NonAdj i j = true) :
    ¬ (cyclePowerGraph n 2).Adj (cyclePowerNbhdEquiv v₀ i) (cyclePowerNbhdEquiv v₀ j) := by
  have hstep_not_adj : ∀ {a b : Fin n} {d : ℕ}, 3 ≤ d → d ≤ n - 3 →
      (a.val + d) % n = b.val → ¬ (cyclePowerGraph n 2).Adj a b := by
    intro a b d hd3 hdn hmod hadj
    rw [cyclePowerGraph_adj] at hadj
    obtain ⟨_, s, hs, hm⟩ := hadj
    have hs_le : 1 ≤ s ∧ s ≤ 2 := Finset.mem_Icc.mp hs
    rcases hm with hm | hm
    · have hm' : b.val % n = (a.val + s) % n := hm
      have h1 : (a.val + d) % n = (a.val + s) % n := by
        rw [hmod, ← Nat.mod_eq_of_lt b.isLt, hm']
      have hdvd : n ∣ (a.val + d - (a.val + s)) :=
        (Nat.modEq_iff_dvd' (by omega)).mp h1.symm
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hm' : a.val % n = (b.val + s) % n := hm
      have h1 : (b.val + s) % n = ((a.val + d) % n + s) % n := by rw [← hmod]
      rw [Nat.add_mod ((a.val + d) % n), Nat.mod_mod, ← Nat.add_mod, add_assoc] at h1
      have h2 : a.val % n = (a.val + (d + s)) % n := hm'.trans h1
      have hdvd : n ∣ (a.val + (d + s) - a.val) := (Nat.modEq_iff_dvd' (by omega)).mp h2
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have hv := v₀.isLt
  have h02 : ¬ (cyclePowerGraph n 2).Adj (cyclePowerNbhdEquiv v₀ 0) (cyclePowerNbhdEquiv v₀ 2) :=
    hstep_not_adj (d := 3) (by omega) (by omega) (by
      change ((v₀.val + n - 2) % n + 3) % n = (v₀.val + 1) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show v₀.val + n - 2 + 3 = (v₀.val + 1) + n by omega, Nat.add_mod_right])
  have h03 : ¬ (cyclePowerGraph n 2).Adj (cyclePowerNbhdEquiv v₀ 0) (cyclePowerNbhdEquiv v₀ 3) :=
    hstep_not_adj (d := 4) (by omega) (by omega) (by
      change ((v₀.val + n - 2) % n + 4) % n = (v₀.val + 2) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show v₀.val + n - 2 + 4 = (v₀.val + 2) + n by omega, Nat.add_mod_right])
  have h13 : ¬ (cyclePowerGraph n 2).Adj (cyclePowerNbhdEquiv v₀ 1) (cyclePowerNbhdEquiv v₀ 3) :=
    hstep_not_adj (d := 3) (by omega) (by omega) (by
      change ((v₀.val + n - 1) % n + 3) % n = (v₀.val + 2) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show v₀.val + n - 1 + 3 = (v₀.val + 2) + n by omega, Nat.add_mod_right])
  fin_cases i <;> fin_cases j <;> first
    | (exfalso; revert hnon; decide)
    | exact h02
    | exact h03
    | exact h13
    | exact fun h ↦ h02 h.symm
    | exact fun h ↦ h03 h.symm
    | exact fun h ↦ h13 h.symm

lemma lineGraph_cubic_cliqueFree_escape {W : Type*} [Finite W] {R : SimpleGraph W}
    (hreg : ∀ w : W, (R.neighborSet w).ncard = 3) (hcf : R.CliqueFree 3)
    (v₀ : R.edgeSet) {A B : Set R.edgeSet}
    (hA : A ⊆ R.lineGraph.neighborSet v₀) (_hB : B ⊆ R.lineGraph.neighborSet v₀)
    (hAB : A ∪ B = R.lineGraph.neighborSet v₀) (hA3 : 3 ≤ A.ncard) (hB3 : 3 ≤ B.ncard) :
    4 ≤ (R.lineGraph.neighborSet v₀).ncard ∧
      ∃ x ∈ A, A \ B ⊆ {x} ∧ 4 ≤ (R.lineGraph.neighborSet x).ncard ∧
        ∃ a ∈ A, a ≠ x ∧ ¬ R.lineGraph.Adj x a := by
  have hdeg_eq4 : ∀ e : R.edgeSet, (R.lineGraph.neighborSet e).ncard = 4 := by
    intro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      have huv : R.Adj u v := R.mem_edgeSet.mp hs
      let f_u : ↑(R.neighborSet u \ {v}) → R.edgeSet :=
        fun ⟨z, hz, _⟩ ↦ ⟨s(u, z), R.mem_edgeSet.mpr hz⟩
      let f_v : ↑(R.neighborSet v \ {u}) → R.edgeSet :=
        fun ⟨z, hz, _⟩ ↦ ⟨s(v, z), R.mem_edgeSet.mpr hz⟩
      have hfu_inj : Function.Injective f_u := fun ⟨z₁, _, _⟩ ⟨z₂, _, _⟩ h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hfv_inj : Function.Injective f_v := fun ⟨z₁, _, _⟩ ⟨z₂, _, _⟩ h ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      have hdisj : Disjoint (Set.range f_u) (Set.range f_v) := by
        rw [Set.disjoint_left]
        rintro _ ⟨⟨z₁, _, hzv⟩, rfl⟩ ⟨⟨z₂, _, _⟩, heq⟩
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq.symm) with ⟨huv', _⟩ | ⟨_, hv1⟩
        · exact huv.ne huv'
        · exact hzv (Set.mem_singleton_iff.mpr hv1)
      have heq_nbhd : R.lineGraph.neighborSet ⟨s(u, v), hs⟩ = Set.range f_u ∪ Set.range f_v := by
        ext ⟨e', he'⟩
        rw [mem_neighborSet, lineGraph_adj_iff_exists]
        constructor
        · rintro ⟨hne, w, hw1, hw2⟩
          have hne_val : e' ≠ s(u, v) := fun h ↦ hne (Subtype.ext h.symm)
          induction e' using Sym2.ind with
          | _ a b =>
            have hab : R.Adj a b := R.mem_edgeSet.mp he'
            rcases Sym2.mem_iff.mp hw1 with rfl | rfl
            · rcases Sym2.mem_iff.mp hw2 with rfl | rfl
              · exact Or.inl ⟨⟨b, hab, fun hbv ↦ hne_val (hbv ▸ rfl)⟩, rfl⟩
              · exact Or.inl ⟨⟨a, hab.symm, fun hav ↦ hne_val (hav ▸ Sym2.eq_swap)⟩,
                  Subtype.ext Sym2.eq_swap⟩
            · rcases Sym2.mem_iff.mp hw2 with rfl | rfl
              · exact Or.inr ⟨⟨b, hab, fun hbu ↦ hne_val (hbu ▸ Sym2.eq_swap)⟩, rfl⟩
              · exact Or.inr ⟨⟨a, hab.symm, fun hau ↦ hne_val (hau ▸ rfl)⟩,
                  Subtype.ext Sym2.eq_swap⟩
        · rintro (⟨⟨z, hz, hzv⟩, hfz⟩ | ⟨⟨z, hz, hzu⟩, hfz⟩)
          · rw [← hfz]
            refine ⟨fun h ↦ hzv ?_, u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
            rcases Sym2.eq_iff.mp (congrArg Subtype.val h.symm) with ⟨_, hzv'⟩ | ⟨huv', _⟩
            · exact Set.mem_singleton_iff.mpr hzv'
            · exact (huv.ne huv').elim
          · rw [← hfz]
            refine ⟨fun h ↦ hzu ?_, v, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
            rcases Sym2.eq_iff.mp (congrArg Subtype.val h.symm) with ⟨huv', _⟩ | ⟨_, hzu'⟩
            · exact (huv.ne huv'.symm).elim
            · exact Set.mem_singleton_iff.mpr hzu'
      rw [heq_nbhd, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_range_of_injective hfu_inj, Set.ncard_range_of_injective hfv_inj,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq,
        Set.ncard_sdiff_singleton_of_mem (show v ∈ R.neighborSet u from huv),
        Set.ncard_sdiff_singleton_of_mem (show u ∈ R.neighborSet v from huv.symm), hreg u, hreg v]
  have hmax1 : ∀ x ∈ R.lineGraph.neighborSet v₀,
      (R.lineGraph.neighborSet x ∩ R.lineGraph.neighborSet v₀).ncard ≤ 1 := by
    intro x hxv₀
    rcases v₀ with ⟨sv₀, hsv₀⟩
    induction sv₀ using Sym2.ind with
    | _ u v =>
      have huv : R.Adj u v := R.mem_edgeSet.mp hsv₀
      rcases x with ⟨sx, hsx⟩
      obtain ⟨hne_xv, w, hwx, hwv⟩ := lineGraph_adj_iff_exists.mp hxv₀.symm
      have hcommon_uniq : ∀ {p q : W}, R.Adj p q → p ∈ sx → q ∉ sx →
          ∀ y₁ y₂ : R.edgeSet,
            y₁ ∈ R.lineGraph.neighborSet ⟨sx, hsx⟩ ∩ R.lineGraph.neighborSet ⟨s(u, v), hsv₀⟩ →
            y₂ ∈ R.lineGraph.neighborSet ⟨sx, hsx⟩ ∩ R.lineGraph.neighborSet ⟨s(u, v), hsv₀⟩ →
            s(p, q) = s(u, v) → y₁ = y₂ := by
        intro p q hpq hp_in hq_not y₁ y₂ hy₁ hy₂ hpq_eq
        induction sx using Sym2.ind with
        | _ a b =>
          have hab : R.Adj a b := R.mem_edgeSet.mp hsx
          obtain ⟨z, hzp, hzq, hpz, hsx_eq⟩ :
              ∃ z, z ≠ p ∧ z ≠ q ∧ R.Adj p z ∧ s(a, b) = s(p, z) := by
            rcases Sym2.mem_iff.mp hp_in with rfl | rfl
            · exact ⟨b, hab.ne.symm, fun hbq ↦ hq_not (hbq ▸ Sym2.mem_mk_right _ _), hab, rfl⟩
            · exact ⟨a, hab.ne, fun haq ↦ hq_not (haq ▸ Sym2.mem_mk_left _ _), hab.symm,
                Sym2.eq_swap⟩
          have hy_p : ∀ y : R.edgeSet,
              y ∈ R.lineGraph.neighborSet ⟨s(a, b), hsx⟩ ∩
                R.lineGraph.neighborSet ⟨s(u, v), hsv₀⟩ →
              p ∈ y.val ∧ y.val ≠ s(p, q) ∧ y.val ≠ s(p, z) := by
            rintro ⟨sy, hsy⟩ ⟨hyx, hyv⟩
            rw [mem_neighborSet, lineGraph_adj_iff_exists] at hyx hyv
            obtain ⟨hyx_ne, wx, hwx1, hwx2⟩ := hyx
            obtain ⟨hyv_ne, wv, hwv1, hwv2⟩ := hyv
            change wx ∈ s(a, b) at hwx1
            change wv ∈ s(u, v) at hwv1
            rw [hsx_eq] at hwx1
            rw [← hpq_eq] at hwv1
            have hy_neq_pq : sy ≠ s(p, q) := fun h ↦ hyv_ne (Subtype.ext (h.trans hpq_eq).symm)
            have hy_neq_pz : sy ≠ s(p, z) :=
              fun h ↦ hyx_ne (Subtype.ext (h.trans hsx_eq.symm).symm)
            refine ⟨?_, hy_neq_pq, hy_neq_pz⟩
            by_contra hp_not_y
            have hwx_z : wx = z := (Sym2.mem_iff.mp hwx1).resolve_left fun h ↦ hp_not_y (h ▸ hwx2)
            have hwv_q : wv = q := (Sym2.mem_iff.mp hwv1).resolve_left fun h ↦ hp_not_y (h ▸ hwv2)
            rw [hwx_z] at hwx2
            rw [hwv_q] at hwv2
            induction sy using Sym2.ind with
            | _ c d =>
              have hcd : R.Adj c d := R.mem_edgeSet.mp hsy
              have hzq_adj : R.Adj z q := by
                rcases Sym2.mem_iff.mp hwx2 with rfl | rfl <;>
                  rcases Sym2.mem_iff.mp hwv2 with h2 | h2
                · exact (hzq h2.symm).elim
                · exact h2 ▸ hcd
                · exact h2 ▸ hcd.symm
                · exact (hzq h2.symm).elim
              classical
              let K : Finset W := {p, q, z}
              have hK_card : K.card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_pair hzq.symm]
                simp [hpq.ne, hzp.symm]
              have hK_clq : R.IsClique (K : Set W) := by
                intro x₁ hx₁ x₂ hx₂ hne
                have hx₁' : x₁ = p ∨ x₁ = q ∨ x₁ = z := by simpa [K] using hx₁
                have hx₂' : x₂ = p ∨ x₂ = q ∨ x₂ = z := by simpa [K] using hx₂
                rcases hx₁' with rfl | rfl | rfl <;> rcases hx₂' with rfl | rfl | rfl
                · exact (hne rfl).elim
                · exact hpq
                · exact hpz
                · exact hpq.symm
                · exact (hne rfl).elim
                · exact hzq_adj.symm
                · exact hpz.symm
                · exact hzq_adj
                · exact (hne rfl).elim
              exact hcf K ⟨hK_clq, hK_card⟩
          obtain ⟨hp1, h1pq, h1pz⟩ := hy_p y₁ hy₁
          obtain ⟨hp2, h2pq, h2pz⟩ := hy_p y₂ hy₂
          have hex_other : ∀ y : R.edgeSet, p ∈ y.val → y.val ≠ s(p, q) → y.val ≠ s(p, z) →
              ∃ t ∈ R.neighborSet p \ {q, z}, y.val = s(p, t) := by
            rintro ⟨sy, hsy⟩ hpy hne1 hne2
            induction sy using Sym2.ind with
            | _ c d =>
              have hcd : R.Adj c d := R.mem_edgeSet.mp hsy
              rcases Sym2.mem_iff.mp hpy with rfl | rfl
              · exact ⟨d, ⟨hcd, fun hd ↦ hd.elim (fun h ↦ hne1 (h ▸ rfl))
                  (fun h ↦ hne2 (h ▸ rfl))⟩, rfl⟩
              · exact ⟨c, ⟨hcd.symm, fun hc ↦ hc.elim (fun h ↦ hne1 (h ▸ Sym2.eq_swap))
                  (fun h ↦ hne2 (h ▸ Sym2.eq_swap))⟩, Sym2.eq_swap⟩
          obtain ⟨t₁, ht₁, hy₁_eq⟩ := hex_other y₁ hp1 h1pq h1pz
          obtain ⟨t₂, ht₂, hy₂_eq⟩ := hex_other y₂ hp2 h2pq h2pz
          have hrem1 : (R.neighborSet p \ {q, z}).ncard = 1 := by
            have h1 : (R.neighborSet p \ {q}).ncard = 2 := by
              rw [Set.ncard_sdiff_singleton_of_mem (show q ∈ R.neighborSet p from hpq), hreg p]
            have hz_mem : z ∈ R.neighborSet p \ {q} := ⟨hpz, hzq⟩
            have hdiff_eq : R.neighborSet p \ {q, z} = (R.neighborSet p \ {q}) \ {z} := by
              ext t; simp [and_assoc]
            rw [hdiff_eq, Set.ncard_sdiff_singleton_of_mem hz_mem, h1]
          obtain ⟨t₀, ht₀⟩ := Set.ncard_eq_one.mp hrem1
          have ht10 : t₁ = t₀ := Set.mem_singleton_iff.mp (ht₀ ▸ ht₁)
          have ht20 : t₂ = t₀ := Set.mem_singleton_iff.mp (ht₀ ▸ ht₂)
          exact Subtype.ext (hy₁_eq.trans (by rw [ht10, ← ht20]; exact hy₂_eq.symm))
      have hsubsing : (R.lineGraph.neighborSet ⟨sx, hsx⟩ ∩
          R.lineGraph.neighborSet ⟨s(u, v), hsv₀⟩).Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦ by
        have hnot_both : ¬ (u ∈ sx ∧ v ∈ sx) := by
          rintro ⟨hu_sx, hv_sx⟩
          induction sx using Sym2.ind with
          | _ a b =>
            have hsx_uv : s(a, b) = s(u, v) := by
              rcases Sym2.mem_iff.mp hu_sx with rfl | rfl <;>
                rcases Sym2.mem_iff.mp hv_sx with h2 | h2
              · exact (huv.ne h2.symm).elim
              · exact h2 ▸ rfl
              · exact h2 ▸ Sym2.eq_swap
              · exact (huv.ne h2.symm).elim
            exact hne_xv (Subtype.ext hsx_uv)
        rcases Sym2.mem_iff.mp hwv with rfl | rfl
        · exact hcommon_uniq huv hwx (fun hv ↦ hnot_both ⟨hwx, hv⟩) y₁ y₂ hy₁ hy₂ rfl
        · exact hcommon_uniq huv.symm hwx (fun hu ↦ hnot_both ⟨hu, hwx⟩) y₁ y₂ hy₁ hy₂ Sym2.eq_swap
      by_contra! hgt1
      obtain ⟨y₁, hy₁, y₂, hy₂, hne_y⟩ :=
        (Set.one_lt_ncard (Set.toFinite _)).mp hgt1
      exact hne_y (hsubsing hy₁ hy₂)
  have hv₀4 : (R.lineGraph.neighborSet v₀).ncard = 4 := hdeg_eq4 v₀
  have hdiff_le1 : (A \ B).ncard ≤ 1 := by
    have hunion : (A \ B) ∪ B = R.lineGraph.neighborSet v₀ := by
      rw [Set.sdiff_union_self, hAB]
    have hcard := Set.ncard_union_eq disjoint_sdiff_self_left (Set.toFinite (A \ B))
      (Set.toFinite B)
    rw [hunion, hv₀4] at hcard
    omega
  obtain ⟨x, hxA, hx_sub⟩ : ∃ x ∈ A, A \ B ⊆ {x} := by
    by_cases hemp : (A \ B).Nonempty
    · obtain ⟨x, hx⟩ := hemp
      refine ⟨x, hx.1, fun y hy ↦ Set.mem_singleton_iff.mpr ?_⟩
      by_contra hyx
      have h2 : 2 ≤ (A \ B).ncard := by
        have hpair : ({y, x} : Set R.edgeSet) ⊆ A \ B := by
          rintro z (rfl | rfl) <;> assumption
        have hc := Set.ncard_le_ncard hpair (Set.toFinite (A \ B))
        rw [Set.ncard_pair hyx] at hc
        exact hc
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨x, hxA⟩ := (Set.ncard_pos (Set.toFinite A)).mp (by omega)
      exact ⟨x, hxA, hemp ▸ Set.empty_subset _⟩
  refine ⟨by omega, x, hxA, hx_sub, by rw [hdeg_eq4 x], ?_⟩
  have hAx2 : 2 ≤ (A \ {x}).ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hxA]; omega
  have hNx1 : (R.lineGraph.neighborSet x ∩ R.lineGraph.neighborSet v₀).ncard ≤ 1 :=
    hmax1 x (hA hxA)
  obtain ⟨a, ha_mem, ha_not⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := R.lineGraph.neighborSet x ∩ R.lineGraph.neighborSet v₀) (t := A \ {x}) (by omega)
  exact ⟨a, ha_mem.1, ha_mem.2, fun hadj ↦ ha_not ⟨hadj, hA ha_mem.1⟩⟩

end TerminalEscapeHelpers

end PaperLib.Combinatorics.GraphMinor
