module

public import PaperLib.Combinatorics.Additive.IntegerSumset.Affine

import PaperLib.Combinatorics.Additive.NathansonSarkozy
import Mathlib.Algebra.BigOperators.Fin

/-!
# Lev's Lower Bound on Integer Sumset Growth

This module formalizes Lev's lower bound on the growth of iterated integer sumsets `h • A` for
normalized finite sets `A : Finset ℤ`: for every `h ≥ 2`,
`#((h - 1) • A) + min (A.max' hA.nonempty).natAbs (h * (#A - 2) + 1) ≤ #(h • A)`,
together with the integer-valued formulation `PaperLib.Finset.lev_sumset_lower_bound_int` and
concrete tightness and sharpness witnesses.

The proof projects `A` modulo `a := (A.max' hA.nonempty).natAbs` to a generating subset `B` of
`ZMod a` of cardinality `#A - 1`, lifts residues of `h • B` to distinct elements of
`(h • A) \ ((h - 1) • A)`, and when the additive stabilizer `H` of `h • B` is proper, passes to
the quotient `(ZMod a) ⧸ H` to combine the iterated Kneser inequality
`Finset.card_nsmul_addStabilizer_le` (from `PaperLib.Combinatorics.Additive.NathansonSarkozy`)
with fiberwise integer sumset growth `PaperLib.Finset.card_sum_fin_ge_of_nonempty` (from
`PaperLib.Combinatorics.Additive.IntegerSumset.Affine`).

## Main declarations

* `PaperLib.Finset.lev_sumset_lower_bound`: Lev's lower bound on `#(h • A) - #((h - 1) • A)` for
  normalized `A : Finset ℤ` and `h ≥ 2` in `ℕ`.
* `PaperLib.Finset.lev_sumset_lower_bound_int`: integer-cast version of Lev's lower bound.

## References

* Melvyn B. Nathanson, *Inverse problems for sumset sizes of finite sets of integers*,
  arXiv:2412.16154 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace PaperLib.Finset

open _root_.Finset

section Helpers

private lemma nsmul_image_addMonoidHom {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [DecidableEq M] [DecidableEq N] (f : M →+ N) (S : Finset M) :
    ∀ t : ℕ, t • (S.image f) = (t • S).image f
  | 0 => by
    rw [zero_nsmul, zero_nsmul]
    ext x
    simp [mem_zero]
  | t + 1 => by
    rw [succ_nsmul, succ_nsmul, nsmul_image_addMonoidHom f S t, ← image_add f]

private lemma zero_mem_nsmul_of_mem {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {S : Finset M} (h0 : (0 : M) ∈ S) : ∀ t : ℕ, (0 : M) ∈ t • S
  | 0 => by
    rw [zero_nsmul]
    exact mem_zero.mpr rfl
  | t + 1 => by
    rw [succ_nsmul]
    simpa only [add_zero] using add_mem_add (zero_mem_nsmul_of_mem h0 t) h0

private lemma nsmul_sub_one_subset {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {S : Finset M} (h0 : (0 : M) ∈ S) {h : ℕ} (hh : 1 ≤ h) :
    (h - 1) • S ⊆ h • S := by
  have hh1 : (h - 1) + 1 = h := Nat.sub_add_cancel hh
  rw [← hh1, succ_nsmul]
  intro x hx
  exact mem_add.mpr ⟨x, hx, 0, h0, add_zero x⟩

private lemma exists_fin_sum_eq_of_mem_nsmul {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {S : Finset M} {t : ℕ} {z : M} (hz : z ∈ t • S) :
    ∃ f : Fin t → M, (∀ i, f i ∈ S) ∧ ∑ i, f i = z := by
  induction t generalizing z with
  | zero =>
    rw [zero_nsmul, mem_zero] at hz
    subst hz
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, sum_empty⟩
  | succ k ih =>
    rw [succ_nsmul, mem_add] at hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    obtain ⟨f, hfS, hfu⟩ := ih hu
    refine ⟨fun i ↦ if h : i.val < k then f ⟨i.val, h⟩ else v, fun i ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      · exact hfS ⟨i.val, hi⟩
      · exact hv
    · rw [Fin.sum_univ_castSucc]
      have hpref : ∑ i : Fin k, (if h : (i.castSucc : Fin (k + 1)).val < k
          then f ⟨(i.castSucc : Fin (k + 1)).val, h⟩ else v) = ∑ i : Fin k, f i := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp [i.isLt]
      have hlast : (if h : (Fin.last k).val < k then f ⟨(Fin.last k).val, h⟩ else v) = v := by
        simp
      rw [hpref, hlast, hfu]

private lemma sum_fin_mem_nsmul {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {S : Finset M} : ∀ {t : ℕ} {f : Fin t → M}, (∀ i, f i ∈ S) → ∑ i, f i ∈ t • S
  | 0, _, _ => by
    rw [zero_nsmul, mem_zero]
    exact Fin.sum_univ_zero _
  | k + 1, f, hf => by
    rw [Fin.sum_univ_castSucc, succ_nsmul]
    exact add_mem_add (sum_fin_mem_nsmul fun i ↦ hf i.castSucc) (hf (Fin.last k))

private lemma exists_fin_mem_of_mem_sum {M : Type*} [AddCommMonoid M] [DecidableEq M] :
    ∀ {t : ℕ} {F : Fin t → Finset M} {z : M},
      z ∈ ∑ i, F i → ∃ f : Fin t → M, (∀ i, f i ∈ F i) ∧ ∑ i, f i = z
  | 0, _, z, hz => by
    rw [Fin.sum_univ_zero, mem_zero] at hz
    subst hz
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, Fin.sum_univ_zero _⟩
  | k + 1, F, z, hz => by
    rw [Fin.sum_univ_castSucc, mem_add] at hz
    obtain ⟨u, hu, v, hv, rfl⟩ := hz
    obtain ⟨f, hf, hfu⟩ := exists_fin_mem_of_mem_sum hu
    refine ⟨fun i ↦ if h : i.val < k then f ⟨i.val, h⟩ else v, fun i ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      · have hi_eq : (⟨i.val, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
        have hF_eq : F (Fin.castSucc (⟨i.val, hi⟩ : Fin k)) = F i := congrArg F hi_eq
        exact hF_eq ▸ hf ⟨i.val, hi⟩
      · have hi_eq : i = Fin.last k := by
          ext
          have := i.isLt
          rw [Fin.val_last]
          omega
        rw [hi_eq]
        exact hv
    · rw [Fin.sum_univ_castSucc]
      have hpref : ∑ i : Fin k, (if h : (i.castSucc : Fin (k + 1)).val < k
          then f ⟨(i.castSucc : Fin (k + 1)).val, h⟩ else v) = ∑ i : Fin k, f i := by
        refine sum_congr rfl fun i _ ↦ ?_
        simp [i.isLt]
      have hlast : (if h : (Fin.last k).val < k then f ⟨(Fin.last k).val, h⟩ else v) = v := by
        simp
      rw [hpref, hlast, hfu]

private lemma addSubgroup_closure_int_zmod_eq_top {a : ℕ} [NeZero a] {A : Finset ℤ}
    (hgcd : A.gcd Int.natAbs = 1) :
    AddSubgroup.closure ((A.image (Int.castAddHom (ZMod a)) : Finset (ZMod a)) : Set (ZMod a)) =
      ⊤ := by
  classical
  let π : ℤ →+ ZMod a := Int.castAddHom (ZMod a)
  let S := AddSubgroup.closure ((A.image π : Finset (ZMod a)) : Set (ZMod a))
  have h_mem : ∀ s : Finset ℤ, (∀ x ∈ s, π x ∈ S) →
      ((s.gcd Int.natAbs : ℕ) : ZMod a) ∈ S := by
    intro s hs
    induction s using _root_.Finset.induction with
    | empty =>
      simp only [gcd_empty, Nat.cast_zero]
      exact S.zero_mem
    | @insert x s _ ih =>
      rw [gcd_insert]
      change ((Nat.gcd x.natAbs (s.gcd Int.natAbs) : ℕ) : ZMod a) ∈ S
      have hxS : π x ∈ S := hs x (mem_insert_self x s)
      have hxs_abs : ((x.natAbs : ℕ) : ZMod a) ∈ S := by
        rcases Int.natAbs_eq x with hx | hx
        · have hcast : ((x.natAbs : ℕ) : ZMod a) = π x := by
            simpa [π] using (congrArg (Int.cast : ℤ → ZMod a) hx).symm
          rw [hcast]
          exact hxS
        · have hcast : ((x.natAbs : ℕ) : ZMod a) = -π x := by
            simpa [π] using (congrArg (fun t : ℤ ↦ -(t : ZMod a)) hx).symm
          rw [hcast]
          exact S.neg_mem hxS
      have hsS : ((s.gcd Int.natAbs : ℕ) : ZMod a) ∈ S :=
        ih fun y hy ↦ hs y (mem_insert_of_mem hy)
      have hbez : ((Nat.gcd x.natAbs (s.gcd Int.natAbs) : ℕ) : ℤ) =
          (x.natAbs : ℤ) * Nat.gcdA x.natAbs (s.gcd Int.natAbs) +
            ((s.gcd Int.natAbs : ℕ) : ℤ) * Nat.gcdB x.natAbs (s.gcd Int.natAbs) :=
        Nat.gcd_eq_gcd_ab x.natAbs (s.gcd Int.natAbs)
      have hcast : ((Nat.gcd x.natAbs (s.gcd Int.natAbs) : ℕ) : ZMod a) =
          Nat.gcdA x.natAbs (s.gcd Int.natAbs) • ((x.natAbs : ℕ) : ZMod a) +
            Nat.gcdB x.natAbs (s.gcd Int.natAbs) • ((s.gcd Int.natAbs : ℕ) : ZMod a) := by
        have h1 := congrArg (Int.cast : ℤ → ZMod a) hbez
        simpa [zsmul_eq_mul, mul_comm] using h1
      change ((Nat.gcd x.natAbs (s.gcd Int.natAbs) : ℕ) : ZMod a) ∈ S
      rw [hcast]
      exact S.add_mem (S.zsmul_mem hxs_abs _) (S.zsmul_mem hsS _)
  have h1 : (1 : ZMod a) ∈ S := by
    simpa [hgcd] using h_mem A fun x hx ↦
      AddSubgroup.subset_closure (by simp only [mem_coe, mem_image]; exact ⟨x, hx, rfl⟩)
  rw [eq_top_iff]
  intro r _
  have hr : r = (r.val : ℤ) • (1 : ZMod a) := by
    simp only [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one]
  rw [hr]
  exact S.zsmul_mem h1 _

private lemma card_image_intCast_zmod_of_isNormalized {A : Finset ℤ} (hA : IsNormalized A) :
    #(A.image (Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs))) = #A - 1 := by
  let a := (A.max' hA.nonempty).natAbs
  let π : ℤ →+ ZMod a := Int.castAddHom (ZMod a)
  have ha_pos_int : 0 < A.max' hA.nonempty := hA.max'_pos
  have ha_cast : (a : ℤ) = A.max' hA.nonempty := Int.natAbs_of_nonneg ha_pos_int.le
  have ha_mem : (a : ℤ) ∈ A := ha_cast ▸ max'_mem A hA.nonempty
  have h0_ne_a : (0 : ℤ) ≠ (a : ℤ) := by omega
  have himg : A.image π = (A.erase (a : ℤ)).image π := by
    ext r
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxa : x = (a : ℤ)
      · subst hxa
        refine ⟨0, ⟨h0_ne_a, hA.zero_mem⟩, ?_⟩
        simp [π]
      · exact ⟨x, ⟨hxa, hx⟩, rfl⟩
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg, card_image_of_injOn, card_erase_of_mem ha_mem]
  intro x hx y hy hxy
  rw [mem_coe, mem_erase] at hx hy
  have hx_lt : x < (a : ℤ) := lt_of_le_of_ne (ha_cast ▸ le_max' A x hx.2) hx.1
  have hy_lt : y < (a : ℤ) := lt_of_le_of_ne (ha_cast ▸ le_max' A y hy.2) hy.1
  have hx_nn : 0 ≤ x := hA.nonneg hx.2
  have hy_nn : 0 ≤ y := hA.nonneg hy.2
  have hdvd : (a : ℤ) ∣ y - x := (ZMod.intCast_eq_intCast_iff_dvd_sub x y a).mp hxy
  obtain ⟨k, hk⟩ := hdvd
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · exfalso
    nlinarith
  · omega
  · exfalso
    nlinarith

private lemma lev_fiber_lift {A : Finset ℤ} (hA : IsNormalized A) {h : ℕ} (hh : 1 ≤ h)
    {r : ZMod (A.max' hA.nonempty).natAbs}
    (hr : r ∈ (h • A).image (Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs))) :
    ∃ y ∈ (h • A) \ ((h - 1) • A),
      (Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs)) y = r := by
  classical
  let a := (A.max' hA.nonempty).natAbs
  let π : ℤ →+ ZMod a := Int.castAddHom (ZMod a)
  have ha_pos_int : 0 < A.max' hA.nonempty := hA.max'_pos
  have ha_cast : (a : ℤ) = A.max' hA.nonempty := Int.natAbs_of_nonneg ha_pos_int.le
  have ha_mem : (a : ℤ) ∈ A := ha_cast ▸ max'_mem A hA.nonempty
  by_cases hprev : r ∈ ((h - 1) • A).image π
  · let F := ((h - 1) • A).filter fun x ↦ π x = r
    have hF_ne : F.Nonempty := by
      obtain ⟨x, hx, hxr⟩ := mem_image.mp hprev
      exact ⟨x, mem_filter.mpr ⟨hx, hxr⟩⟩
    let M := F.max' hF_ne
    have hM_mem : M ∈ F := max'_mem F hF_ne
    have hM_prev : M ∈ (h - 1) • A := (mem_filter.mp hM_mem).1
    have hM_eq : π M = r := (mem_filter.mp hM_mem).2
    have hMa_mem : M + (a : ℤ) ∈ h • A := by
      have hh1 : (h - 1) + 1 = h := Nat.sub_add_cancel hh
      rw [← hh1, succ_nsmul]
      exact add_mem_add hM_prev ha_mem
    have hMa_pi : π (M + (a : ℤ)) = r := by
      rw [map_add, hM_eq]
      change r + ((a : ℤ) : ZMod a) = r
      simp
    have hMa_not : M + (a : ℤ) ∉ (h - 1) • A := by
      intro hmem
      have hF_mem : M + (a : ℤ) ∈ F := mem_filter.mpr ⟨hmem, hMa_pi⟩
      have hle : M + (a : ℤ) ≤ M := le_max' F (M + (a : ℤ)) hF_mem
      omega
    exact ⟨M + (a : ℤ), mem_sdiff.mpr ⟨hMa_mem, hMa_not⟩, hMa_pi⟩
  · obtain ⟨y, hy, hyr⟩ := mem_image.mp hr
    have hy_not : y ∉ (h - 1) • A := fun hmem ↦ hprev (mem_image.mpr ⟨y, hmem, hyr⟩)
    exact ⟨y, mem_sdiff.mpr ⟨hy, hy_not⟩, hyr⟩

private lemma exists_mem_sdiff_nsmul_quotient {a : ℕ} [NeZero a]
    {B : Finset (ZMod a)} (h0 : (0 : ZMod a) ∈ B)
    (hgen : AddSubgroup.closure (B : Set (ZMod a)) = ⊤) {h : ℕ} (hh : 1 ≤ h)
    (hHsub : AddAction.stabilizer (ZMod a) (h • B) ≠ ⊤) :
    let Hsub := AddAction.stabilizer (ZMod a) (h • B)
    let qbar := QuotientAddGroup.mk' Hsub
    let Bbar := B.image qbar
    ∃ s₀, s₀ ∈ (h • Bbar) \ ((h - 1) • Bbar) := by
  classical
  let Hsub := AddAction.stabilizer (ZMod a) (h • B)
  let qbar := QuotientAddGroup.mk' Hsub
  let Bbar := B.image qbar
  have hx₀ : ∃ x₀ : ZMod a, x₀ ∉ Hsub := by
    by_contra hall
    push Not at hall
    apply hHsub
    rw [eq_top_iff]
    intro x _
    exact hall x
  obtain ⟨x₀, hx₀_not⟩ := hx₀
  have hvadd_ne : x₀ +ᵥ (h • B) ≠ h • B := by
    intro heq
    exact hx₀_not (AddAction.mem_stabilizer_iff.mpr heq)
  have hvadd_not_sub : ¬ (x₀ +ᵥ (h • B) ⊆ h • B) := by
    intro hsub
    exact hvadd_ne (eq_of_subset_of_card_le hsub (le_of_eq (card_vadd_finset x₀ (h • B)).symm))
  rw [not_subset] at hvadd_not_sub
  obtain ⟨z, hz_vadd, hz_not⟩ := hvadd_not_sub
  obtain ⟨r₀, _, rfl⟩ := mem_vadd_finset.mp hz_vadd
  have hy₀_not_img : qbar (x₀ +ᵥ r₀) ∉ h • Bbar := by
    rw [nsmul_image_addMonoidHom]
    intro hmem
    obtain ⟨u, hu, hu_eq⟩ := mem_image.mp hmem
    have hdiff_mem : (x₀ +ᵥ r₀) - u ∈ Hsub := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change qbar ((x₀ +ᵥ r₀) - u) = 0
      rw [map_sub, hu_eq, sub_self]
    have hstab : ((x₀ +ᵥ r₀) - u) +ᵥ (h • B) = h • B :=
      AddAction.mem_stabilizer_iff.mp hdiff_mem
    have hmem_vadd : x₀ +ᵥ r₀ ∈ ((x₀ +ᵥ r₀) - u) +ᵥ (h • B) := by
      refine mem_vadd_finset.mpr ⟨u, hu, ?_⟩
      simp [vadd_eq_add]
    rw [hstab] at hmem_vadd
    exact hz_not hmem_vadd
  have hgen_bar : AddSubgroup.closure (Bbar : Set (ZMod a ⧸ Hsub)) = ⊤ := by
    have hcoe : (Bbar : Set (ZMod a ⧸ Hsub)) = qbar '' (B : Set (ZMod a)) := by
      simp [Bbar]
    rw [hcoe, ← AddMonoidHom.map_closure, hgen]
    exact AddSubgroup.map_top_of_surjective qbar (QuotientAddGroup.mk'_surjective Hsub)
  have h0_bar : (0 : ZMod a ⧸ Hsub) ∈ Bbar := mem_image.mpr ⟨0, h0, map_zero qbar⟩
  have hsub_bar : (h - 1) • Bbar ⊆ h • Bbar := nsmul_sub_one_subset h0_bar hh
  have hne_bar : (h - 1) • Bbar ≠ h • Bbar := by
    intro heq
    have hstab_le : AddSubgroup.closure (Bbar : Set (ZMod a ⧸ Hsub)) ≤
        AddAction.stabilizer (ZMod a ⧸ Hsub) ((h - 1) • Bbar) := by
      rw [AddSubgroup.closure_le]
      intro b hb
      have hb_vadd_sub : b +ᵥ ((h - 1) • Bbar) ⊆ (h - 1) • Bbar := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_vadd_finset.mp hz
        have hadd : b +ᵥ w ∈ (h - 1) • Bbar + Bbar := by
          rw [vadd_eq_add, add_comm b w]
          exact add_mem_add hw hb
        have hsucc : (h - 1) • Bbar + Bbar = h • Bbar := by
          have hh1 : (h - 1) + 1 = h := Nat.sub_add_cancel hh
          rw [← succ_nsmul, hh1]
        rwa [hsucc, ← heq] at hadd
      exact AddAction.mem_stabilizer_iff.mpr
        (eq_of_subset_of_card_le hb_vadd_sub (le_of_eq (card_vadd_finset b _).symm))
    rw [hgen_bar, top_le_iff] at hstab_le
    have hmem_stab : qbar (x₀ +ᵥ r₀) ∈ AddAction.stabilizer (ZMod a ⧸ Hsub) ((h - 1) • Bbar) := by
      rw [hstab_le]
      exact trivial
    have h0_prev : (0 : ZMod a ⧸ Hsub) ∈ (h - 1) • Bbar := zero_mem_nsmul_of_mem h0_bar (h - 1)
    have hmem_prev : qbar (x₀ +ᵥ r₀) ∈ (h - 1) • Bbar := by
      rw [← AddAction.mem_stabilizer_iff.mp hmem_stab]
      exact mem_vadd_finset.mpr ⟨0, h0_prev, by simp [vadd_eq_add]⟩
    rw [heq] at hmem_prev
    exact hy₀_not_img hmem_prev
  have hsdiff_ne : ((h • Bbar) \ ((h - 1) • Bbar)).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hempty
    exact hne_bar (Subset.antisymm hsub_bar hempty)
  obtain ⟨s₀, hs₀⟩ := hsdiff_ne
  exact ⟨s₀, hs₀⟩

private lemma card_filter_qbar_eq_of_mem_nsmul {a : ℕ}
    {B : Finset (ZMod a)} {h : ℕ} (hhB_ne : (h • B).Nonempty)
    {s : ZMod a ⧸ AddAction.stabilizer (ZMod a) (h • B)}
    (hs : s ∈ (h • B).image (QuotientAddGroup.mk' (AddAction.stabilizer (ZMod a) (h • B)))) :
    #((h • B).filter fun r ↦
      QuotientAddGroup.mk' (AddAction.stabilizer (ZMod a) (h • B)) r = s) =
      #(h • B).addStabilizer := by
  classical
  let Hsub := AddAction.stabilizer (ZMod a) (h • B)
  let H := (h • B).addStabilizer
  let qbar := QuotientAddGroup.mk' Hsub
  obtain ⟨r₁, hr₁, rfl⟩ := mem_image.mp hs
  have hfilter_eq : (h • B).filter (fun r ↦ qbar r = qbar r₁) = r₁ +ᵥ H := by
    ext r
    simp only [mem_filter, mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨_, hq⟩
      have hdiff : r - r₁ ∈ Hsub := by
        rw [← QuotientAddGroup.eq_zero_iff]
        change qbar (r - r₁) = 0
        rw [map_sub, hq, sub_self]
      exact ⟨r - r₁, (mem_addStabilizer_iff_mem_stabilizer hhB_ne).mpr hdiff, add_sub_cancel r₁ r⟩
    · rintro ⟨k, hk, rfl⟩
      have hk_sub : k ∈ Hsub := (mem_addStabilizer_iff_mem_stabilizer hhB_ne).mp hk
      have hq_k : qbar k = 0 := (QuotientAddGroup.eq_zero_iff k).mpr hk_sub
      refine ⟨?_, ?_⟩
      · rw [← add_addStabilizer_eq_self hhB_ne]
        exact add_mem_add hr₁ hk
      · rw [map_add, hq_k, add_zero]
  rw [hfilter_eq, card_vadd_finset]

private lemma card_filter_qbar_le {a : ℕ}
    {B : Finset (ZMod a)} {h : ℕ} (hhB_ne : (h • B).Nonempty)
    {u : ZMod a ⧸ AddAction.stabilizer (ZMod a) (h • B)}
    (hu : u ∈ B.image (QuotientAddGroup.mk' (AddAction.stabilizer (ZMod a) (h • B)))) :
    #(B.filter fun b ↦
      QuotientAddGroup.mk' (AddAction.stabilizer (ZMod a) (h • B)) b = u) ≤
      #(h • B).addStabilizer := by
  classical
  let Hsub := AddAction.stabilizer (ZMod a) (h • B)
  let H := (h • B).addStabilizer
  let qbar := QuotientAddGroup.mk' Hsub
  obtain ⟨b₀, _, rfl⟩ := mem_image.mp hu
  have hsub : B.filter (fun b ↦ qbar b = qbar b₀) ⊆ b₀ +ᵥ H := by
    intro b hb
    obtain ⟨_, hq⟩ := mem_filter.mp hb
    have hdiff : b - b₀ ∈ Hsub := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change qbar (b - b₀) = 0
      rw [map_sub, hq, sub_self]
    exact mem_vadd_finset.mpr
      ⟨b - b₀, (mem_addStabilizer_iff_mem_stabilizer hhB_ne).mpr hdiff, add_sub_cancel b₀ b⟩
  calc #(B.filter fun b ↦ qbar b = qbar b₀)
      ≤ #(b₀ +ᵥ H) := card_le_card hsub
    _ = #H := card_vadd_finset b₀ H

private lemma neZero_max'_natAbs {A : Finset ℤ} (hA : IsNormalized A) :
    NeZero (A.max' hA.nonempty).natAbs :=
  ⟨Nat.ne_of_gt (Int.natAbs_pos.mpr hA.max'_pos.ne')⟩

private lemma image_quotient_comp_eq {a : ℕ} (A : Finset ℤ)
    (Hsub : AddSubgroup (ZMod a)) [DecidableEq (ZMod a ⧸ Hsub)] :
    (A.image (Int.castAddHom (ZMod a))).image (QuotientAddGroup.mk' Hsub) =
      A.image ((QuotientAddGroup.mk' Hsub).comp (Int.castAddHom (ZMod a))) := by
  ext z
  simp only [mem_image]
  constructor
  · rintro ⟨r, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Int.castAddHom (ZMod a) x, ⟨x, hx, rfl⟩, rfl⟩

private lemma lev_sdiff_ge_of_stabilizer_eq_top {A : Finset ℤ} (hA : IsNormalized A)
    [NeZero (A.max' hA.nonempty).natAbs] {h : ℕ} (hh : 1 ≤ h)
    (hH_top : AddAction.stabilizer (ZMod (A.max' hA.nonempty).natAbs)
      (h • A.image (Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs))) = ⊤) :
    (A.max' hA.nonempty).natAbs ≤ #((h • A) \ ((h - 1) • A)) := by
  let π := Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs)
  let B := A.image π
  have hB_ne : B.Nonempty := ⟨0, mem_image.mpr ⟨0, hA.zero_mem, map_zero π⟩⟩
  have hhB_ne : (h • B).Nonempty := hB_ne.nsmul
  have hB_univ : h • B = univ := by
    ext r
    simp only [mem_univ, iff_true]
    obtain ⟨r₀, hr₀⟩ := hhB_ne
    have hstab : r - r₀ ∈ AddAction.stabilizer (ZMod (A.max' hA.nonempty).natAbs) (h • B) := by
      rw [hH_top]
      trivial
    have hvadd : (r - r₀) +ᵥ (h • B) = h • B := AddAction.mem_stabilizer_iff.mp hstab
    rw [← hvadd]
    exact mem_vadd_finset.mpr ⟨r₀, hr₀, by simp [vadd_eq_add]⟩
  have hcard_hB : #(h • B) = (A.max' hA.nonempty).natAbs := by
    rw [hB_univ, card_univ, ZMod.card]
  have hsub_lift : h • B ⊆ ((h • A) \ ((h - 1) • A)).image π := by
    intro r hr
    have hr' : r ∈ (h • A).image π := by
      rwa [← nsmul_image_addMonoidHom π A h]
    obtain ⟨y, hyE, hy_eq⟩ := lev_fiber_lift hA hh hr'
    exact mem_image.mpr ⟨y, hyE, hy_eq⟩
  calc (A.max' hA.nonempty).natAbs = #(h • B) := hcard_hB.symm
    _ ≤ #(((h • A) \ ((h - 1) • A)).image π) := card_le_card hsub_lift
    _ ≤ #((h • A) \ ((h - 1) • A)) := card_image_le

private lemma lev_sdiff_filter_s₀_le {A : Finset ℤ} (hA : IsNormalized A)
    {h : ℕ} (hh : 1 ≤ h)
    {s₀ : ZMod (A.max' hA.nonempty).natAbs ⧸
      AddAction.stabilizer (ZMod (A.max' hA.nonempty).natAbs)
        (h • A.image (Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs)))}
    (hs₀ : s₀ ∈ (h • (A.image (Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs))).image
        (QuotientAddGroup.mk' (AddAction.stabilizer (ZMod (A.max' hA.nonempty).natAbs)
          (h • A.image (Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs)))))) \
      ((h - 1) • (A.image (Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs))).image
        (QuotientAddGroup.mk' (AddAction.stabilizer (ZMod (A.max' hA.nonempty).natAbs)
          (h • A.image (Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs))))))) :
    let a := (A.max' hA.nonempty).natAbs
    let π : ℤ →+ ZMod a := Int.castAddHom (ZMod a)
    let B := A.image π
    let Hsub := AddAction.stabilizer (ZMod a) (h • B)
    let qbar := QuotientAddGroup.mk' Hsub
    let q : ℤ →+ (ZMod a ⧸ Hsub) := qbar.comp π
    let Bbar := B.image qbar
    let d := #(h • B).addStabilizer
    let Δ := ∑ u ∈ Bbar, (d - #(B.filter fun b ↦ qbar b = u))
    h * d ≤ #(((h • A) \ ((h - 1) • A)).filter fun x ↦ q x = s₀) + (h - 1) + h * Δ := by
  classical
  let a := (A.max' hA.nonempty).natAbs
  let π : ℤ →+ ZMod a := Int.castAddHom (ZMod a)
  let B := A.image π
  have hB_ne : B.Nonempty := ⟨0, mem_image.mpr ⟨0, hA.zero_mem, map_zero π⟩⟩
  have hhB_ne : (h • B).Nonempty := hB_ne.nsmul
  let Hsub := AddAction.stabilizer (ZMod a) (h • B)
  let qbar := QuotientAddGroup.mk' Hsub
  let q : ℤ →+ (ZMod a ⧸ Hsub) := qbar.comp π
  let Bbar := B.image qbar
  let d := #(h • B).addStabilizer
  have hBbar_eq_A : Bbar = A.image q := image_quotient_comp_eq A Hsub
  have hprevBbar_eq_A : (h - 1) • Bbar = ((h - 1) • A).image q := by
    rw [hBbar_eq_A, nsmul_image_addMonoidHom q A (h - 1)]
  obtain ⟨hs₀_mem, hs₀_not⟩ := mem_sdiff.mp hs₀
  obtain ⟨r_fn, hr_mem, hr_sum⟩ := exists_fin_sum_eq_of_mem_nsmul hs₀_mem
  let F : (ZMod a ⧸ Hsub) → Finset ℤ := fun u ↦ A.filter fun x ↦ q x = u
  let Bfib : (ZMod a ⧸ Hsub) → Finset (ZMod a) := fun u ↦ B.filter fun b ↦ qbar b = u
  have hF_ne : ∀ i : Fin h, (F (r_fn i)).Nonempty := by
    intro i
    have hri : r_fn i ∈ A.image q := hBbar_eq_A ▸ hr_mem i
    obtain ⟨x, hxA, hqx⟩ := mem_image.mp hri
    exact ⟨x, mem_filter.mpr ⟨hxA, hqx⟩⟩
  have hBfib_le_F : ∀ u : ZMod a ⧸ Hsub, #(Bfib u) ≤ #(F u) := by
    intro u
    have hsub : Bfib u ⊆ (F u).image π := by
      intro b hb
      obtain ⟨hbB, hqb⟩ := mem_filter.mp hb
      obtain ⟨x, hxA, hpx⟩ := mem_image.mp hbB
      refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hxA, ?_⟩, hpx⟩
      change qbar (π x) = u
      rw [hpx, hqb]
    exact (card_le_card hsub).trans card_image_le
  have hsum_F_sub : (∑ i : Fin h, F (r_fn i)) ⊆
      ((h • A) \ ((h - 1) • A)).filter fun x ↦ q x = s₀ := by
    intro z hz
    obtain ⟨g, hgF, hgz⟩ := exists_fin_mem_of_mem_sum hz
    have hgA : ∀ i : Fin h, g i ∈ A := fun i ↦ (mem_filter.mp (hgF i)).1
    have hqg : ∀ i : Fin h, q (g i) = r_fn i := fun i ↦ (mem_filter.mp (hgF i)).2
    have hz_hA : z ∈ h • A := by
      rw [← hgz]
      exact sum_fin_mem_nsmul hgA
    have hqz : q z = s₀ := by
      rw [← hgz, map_sum]
      calc ∑ i : Fin h, q (g i) = ∑ i : Fin h, r_fn i := sum_congr rfl fun i _ ↦ hqg i
        _ = s₀ := hr_sum
    have hz_not : z ∉ (h - 1) • A := by
      intro hz_prev
      have hmem_prev : q z ∈ ((h - 1) • A).image q := mem_image_of_mem q hz_prev
      rw [hqz, ← hprevBbar_eq_A] at hmem_prev
      exact hs₀_not hmem_prev
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz_hA, hz_not⟩, hqz⟩
  have hsum_F_card := card_sum_fin_ge_of_nonempty hh hF_ne
  have hs₀_lower : ∑ i : Fin h, #(F (r_fn i)) ≤
      #(((h • A) \ ((h - 1) • A)).filter fun x ↦ q x = s₀) + (h - 1) := by
    have hle := card_le_card hsum_F_sub
    omega
  let δ : (ZMod a ⧸ Hsub) → ℕ := fun u ↦ d - #(Bfib u)
  let Δ := ∑ u ∈ Bbar, δ u
  have hBfib_le_d : ∀ u ∈ Bbar, #(Bfib u) ≤ d := fun u hu ↦ card_filter_qbar_le hhB_ne hu
  have hdelta_le_Delta : ∀ i : Fin h, δ (r_fn i) ≤ Δ := fun i ↦
    single_le_sum (fun _ _ ↦ Nat.zero_le _) (hr_mem i)
  have hd_le_F_delta : ∀ i : Fin h, d ≤ #(F (r_fn i)) + δ (r_fn i) := by
    intro i
    have h1 : #(Bfib (r_fn i)) + δ (r_fn i) = d :=
      Nat.add_sub_of_le (hBfib_le_d (r_fn i) (hr_mem i))
    have h2 := hBfib_le_F (r_fn i)
    omega
  have hsum_d : h * d = ∑ _ : Fin h, d := by
    rw [sum_const, card_fin, smul_eq_mul]
  have hsum_delta : ∑ i : Fin h, δ (r_fn i) ≤ h * Δ := by
    calc ∑ i : Fin h, δ (r_fn i) ≤ ∑ _ : Fin h, Δ := sum_le_sum fun i _ ↦ hdelta_le_Delta i
      _ = h * Δ := by rw [sum_const, card_fin, smul_eq_mul]
  calc h * d = ∑ _ : Fin h, d := hsum_d
    _ ≤ ∑ i : Fin h, (#(F (r_fn i)) + δ (r_fn i)) := sum_le_sum fun i _ ↦ hd_le_F_delta i
    _ = (∑ i : Fin h, #(F (r_fn i))) + ∑ i : Fin h, δ (r_fn i) := sum_add_distrib
    _ ≤ (#(((h • A) \ ((h - 1) • A)).filter fun x ↦ q x = s₀) + (h - 1)) + h * Δ :=
        add_le_add hs₀_lower hsum_delta

private lemma lev_sdiff_ge_of_stabilizer_ne_top {A : Finset ℤ} (hA : IsNormalized A)
    [NeZero (A.max' hA.nonempty).natAbs] {h : ℕ} (hh : 2 ≤ h)
    (hH_top : AddAction.stabilizer (ZMod (A.max' hA.nonempty).natAbs)
      (h • A.image (Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs))) ≠ ⊤) :
    h * (#A - 2) + 1 ≤ #((h • A) \ ((h - 1) • A)) := by
  classical
  let a := (A.max' hA.nonempty).natAbs
  let π : ℤ →+ ZMod a := Int.castAddHom (ZMod a)
  let B := A.image π
  have h0_B : (0 : ZMod a) ∈ B := mem_image.mpr ⟨0, hA.zero_mem, map_zero π⟩
  have hB_ne : B.Nonempty := ⟨0, h0_B⟩
  have hhB_ne : (h • B).Nonempty := hB_ne.nsmul
  have hB_card : #B = #A - 1 := card_image_intCast_zmod_of_isNormalized hA
  have hgen : AddSubgroup.closure (B : Set (ZMod a)) = ⊤ :=
    addSubgroup_closure_int_zmod_eq_top hA.gcd_eq_one
  let E := (h • A) \ ((h - 1) • A)
  let Hsub := AddAction.stabilizer (ZMod a) (h • B)
  let H := (h • B).addStabilizer
  let d := #H
  let qbar := QuotientAddGroup.mk' Hsub
  let q : ℤ →+ (ZMod a ⧸ Hsub) := qbar.comp π
  let Bbar := B.image qbar
  let c := #Bbar
  have hBbar_ne : Bbar.Nonempty := hB_ne.image qbar
  have hhBbar_eq : h • Bbar = (h • B).image qbar := nsmul_image_addMonoidHom qbar B h
  have hBbar_eq_A : Bbar = A.image q := image_quotient_comp_eq A Hsub
  have hhBbar_eq_A : h • Bbar = (h • A).image q := by
    rw [hBbar_eq_A, nsmul_image_addMonoidHom q A h]
  obtain ⟨s₀, hs₀⟩ := exists_mem_sdiff_nsmul_quotient h0_B hgen (by omega : 1 ≤ h) hH_top
  obtain ⟨hs₀_mem, _⟩ := mem_sdiff.mp hs₀
  have hstab_card_bar : #(h • Bbar).addStabilizer = 1 := by
    rw [hhBbar_eq]
    exact card_addStabilizer_image_quotient hhB_ne
  have hstab_eq_zero : (h • Bbar).addStabilizer = {0} := by
    rw [card_eq_one] at hstab_card_bar
    obtain ⟨z, hz⟩ := hstab_card_bar
    have h0_mem : (0 : ZMod a ⧸ Hsub) ∈ (h • Bbar).addStabilizer :=
      zero_mem_addStabilizer hBbar_ne.nsmul
    rw [hz, mem_singleton] at h0_mem
    rwa [← h0_mem] at hz
  have hkneser := card_nsmul_addStabilizer_le hBbar_ne h
  change h * #(Bbar + (h • Bbar).addStabilizer) ≤
    #(h • Bbar) + (h - 1) * #(h • Bbar).addStabilizer at hkneser
  rw [hstab_card_bar, hstab_eq_zero, mul_one] at hkneser
  have hBbar_add_zero : Bbar + ({0} : Finset (ZMod a ⧸ Hsub)) = Bbar := by
    ext z
    simp [mem_add]
  rw [hBbar_add_zero] at hkneser
  have hcard_hBbar : #(h • Bbar) = #((h • Bbar).erase s₀) + 1 :=
    (card_erase_add_one hs₀_mem).symm
  have hc_bound : h * c ≤ #((h • Bbar).erase s₀) + h := by
    change h * c ≤ #(h • Bbar) + (h - 1) at hkneser
    omega
  have hE_maps : (E : Set ℤ).MapsTo q (↑(h • Bbar) : Set (ZMod a ⧸ Hsub)) := by
    intro x hx
    rw [mem_coe, hhBbar_eq_A]
    exact mem_image_of_mem q (mem_sdiff.mp (mem_coe.mp hx)).1
  have hE_sum : #E = ∑ s ∈ h • Bbar, #(E.filter fun x ↦ q x = s) :=
    card_eq_sum_card_fiberwise hE_maps
  have hE_split : #E = #(E.filter fun x ↦ q x = s₀) +
      ∑ s ∈ (h • Bbar).erase s₀, #(E.filter fun x ↦ q x = s) := by
    rw [hE_sum, add_sum_erase (h • Bbar) (fun s ↦ #(E.filter fun x ↦ q x = s)) hs₀_mem]
  have hother_fibers : ∀ s ∈ (h • Bbar).erase s₀, d ≤ #(E.filter fun x ↦ q x = s) := by
    intro s hs
    have hs_mem : s ∈ h • Bbar := mem_of_mem_erase hs
    have hsub_lift : (h • B).filter (fun r ↦ qbar r = s) ⊆
        (E.filter fun x ↦ q x = s).image π := by
      intro r hr
      obtain ⟨hrB, hqr⟩ := mem_filter.mp hr
      have hr' : r ∈ (h • A).image π := by
        rwa [← nsmul_image_addMonoidHom π A h]
      obtain ⟨y, hyE, hy_eq⟩ := lev_fiber_lift hA (by omega : 1 ≤ h) hr'
      refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hyE, ?_⟩, hy_eq⟩
      change qbar (π y) = s
      rw [hy_eq, hqr]
    have hcard_fib : #((h • B).filter fun r ↦ qbar r = s) = d := by
      rw [hhBbar_eq] at hs_mem
      exact card_filter_qbar_eq_of_mem_nsmul hhB_ne hs_mem
    calc d = #((h • B).filter fun r ↦ qbar r = s) := hcard_fib.symm
      _ ≤ #((E.filter fun x ↦ q x = s).image π) := card_le_card hsub_lift
      _ ≤ #(E.filter fun x ↦ q x = s) := card_image_le
  have hother_sum : #((h • Bbar).erase s₀) * d ≤
      ∑ s ∈ (h • Bbar).erase s₀, #(E.filter fun x ↦ q x = s) := by
    calc #((h • Bbar).erase s₀) * d
        = ∑ _ ∈ (h • Bbar).erase s₀, d := (sum_const_nat fun _ _ ↦ rfl).symm
      _ ≤ ∑ s ∈ (h • Bbar).erase s₀, #(E.filter fun x ↦ q x = s) := sum_le_sum hother_fibers
  let Bfib : (ZMod a ⧸ Hsub) → Finset (ZMod a) := fun u ↦ B.filter fun b ↦ qbar b = u
  let δ : (ZMod a ⧸ Hsub) → ℕ := fun u ↦ d - #(Bfib u)
  let Δ := ∑ u ∈ Bbar, δ u
  have hBfib_le_d : ∀ u ∈ Bbar, #(Bfib u) ≤ d := fun u hu ↦ card_filter_qbar_le hhB_ne hu
  have hB_sum : ∑ u ∈ Bbar, #(Bfib u) = #B := (card_eq_sum_card_image qbar B).symm
  have hDelta_eq : #B + Δ = c * d := by
    calc #B + Δ = ∑ u ∈ Bbar, #(Bfib u) + ∑ u ∈ Bbar, δ u := by rw [hB_sum]
      _ = ∑ u ∈ Bbar, (#(Bfib u) + δ u) := sum_add_distrib.symm
      _ = ∑ _ ∈ Bbar, d := sum_congr rfl fun _ hu ↦ Nat.add_sub_of_le (hBfib_le_d _ hu)
      _ = c * d := sum_const_nat fun _ _ ↦ rfl
  have hhd_bound : h * d ≤ #(E.filter fun x ↦ q x = s₀) + (h - 1) + h * Δ :=
    lev_sdiff_filter_s₀_le hA (by omega : 1 ≤ h) hs₀
  have hcd_le : h * (c * d) ≤ #E + (h - 1) + h * Δ := by
    calc h * (c * d) = h * c * d := by ring
      _ ≤ (#((h • Bbar).erase s₀) + h) * d := Nat.mul_le_mul_right d hc_bound
      _ = #((h • Bbar).erase s₀) * d + h * d := by ring
      _ ≤ (∑ s ∈ (h • Bbar).erase s₀, #(E.filter fun x ↦ q x = s)) +
          (#(E.filter fun x ↦ q x = s₀) + (h - 1) + h * Δ) :=
          add_le_add hother_sum hhd_bound
      _ = #E + (h - 1) + h * Δ := by rw [hE_split]; ring
  have hA_ge2 : 2 ≤ #A := hA.two_le_card
  have hA_sub_eq : #A - 1 = (#A - 2) + 1 := by omega
  have hcd_expand : h * (c * d) = h * (#A - 2) + h + h * Δ := by
    rw [← hDelta_eq, hB_card, hA_sub_eq]
    ring
  rw [hcd_expand] at hcd_le
  change h * (#A - 2) + 1 ≤ #E
  omega

end Helpers

/-! ### Lev's Lower Bound and Witnesses -/

/-- **Lev's sumset growth theorem**: for a normalized finite set `A : Finset ℤ` and any `h ≥ 2`,
`#((h - 1) • A) + min (A.max' hA.nonempty).natAbs (h * (#A - 2) + 1) ≤ #(h • A)`. -/
theorem lev_sumset_lower_bound {A : Finset ℤ} (hA : IsNormalized A) {h : ℕ} (hh : 2 ≤ h) :
    #((h - 1) • A) + min (A.max' hA.nonempty).natAbs (h * (#A - 2) + 1) ≤ #(h • A) := by
  have : NeZero (A.max' hA.nonempty).natAbs := neZero_max'_natAbs hA
  have hprev_sub : (h - 1) • A ⊆ h • A := nsmul_sub_one_subset hA.zero_mem (by omega)
  let E := (h • A) \ ((h - 1) • A)
  have hcard_split : #E + #((h - 1) • A) = #(h • A) := card_sdiff_add_card_eq_card hprev_sub
  suffices hgoal : min (A.max' hA.nonempty).natAbs (h * (#A - 2) + 1) ≤ #E by
    omega
  rw [min_le_iff]
  by_cases hH_top : AddAction.stabilizer (ZMod (A.max' hA.nonempty).natAbs)
      (h • A.image (Int.castAddHom (ZMod (A.max' hA.nonempty).natAbs))) = ⊤
  · exact Or.inl (lev_sdiff_ge_of_stabilizer_eq_top hA (by omega : 1 ≤ h) hH_top)
  · exact Or.inr (lev_sdiff_ge_of_stabilizer_ne_top hA hh hH_top)

/-- Integer-cast version of Lev's sumset growth theorem: for a normalized finite set
`A : Finset ℤ` and any `h ≥ 2`,
`(#((h - 1) • A) : ℤ) + min (A.max' hA.nonempty) ((h : ℤ) * ((#A : ℤ) - 2) + 1) ≤ (#(h • A) : ℤ)`.
-/
theorem lev_sumset_lower_bound_int {A : Finset ℤ} (hA : IsNormalized A) {h : ℕ} (hh : 2 ≤ h) :
    (#((h - 1) • A) : ℤ) + min (A.max' hA.nonempty) ((h : ℤ) * ((#A : ℤ) - 2) + 1) ≤
      (#(h • A) : ℤ) := by
  have hnat := lev_sumset_lower_bound hA hh
  have hcast : ((#((h - 1) • A) + min (A.max' hA.nonempty).natAbs (h * (#A - 2) + 1) : ℕ) : ℤ) ≤
      (#(h • A) : ℤ) := Int.ofNat_le.mpr hnat
  have hA_ge2 : 2 ≤ #A := hA.two_le_card
  have hsub_cast : ((#A - 2 : ℕ) : ℤ) = (#A : ℤ) - 2 := Nat.cast_sub hA_ge2
  push_cast at hcast
  rw [abs_of_pos hA.max'_pos, hsub_cast] at hcast
  exact hcast

/-- Tightness witness for `PaperLib.Finset.lev_sumset_lower_bound` in the gap branch:
for `A = {0, 2, 7}` and `h = 2`, `A` is normalized with `A.max' = 7`, `2 * (#A - 2) + 1 = 3`,
and `#((2 - 1) • A) + min 7 3 = 3 + 3 = 6 = #(2 • A)`. -/
private theorem lev_sumset_lower_bound_tight_gap_witness :
    IsNormalized ({0, 2, 7} : Finset ℤ) ∧
      (({0, 2, 7} : Finset ℤ).max' (by simp)).natAbs = 7 ∧
      2 * (#({0, 2, 7} : Finset ℤ) - 2) + 1 = 3 ∧
      #((2 - 1) • ({0, 2, 7} : Finset ℤ)) +
          min (({0, 2, 7} : Finset ℤ).max' (by simp)).natAbs
            (2 * (#({0, 2, 7} : Finset ℤ) - 2) + 1) =
        #(2 • ({0, 2, 7} : Finset ℤ)) ∧
      #(2 • ({0, 2, 7} : Finset ℤ)) = 6 := by
  have hnorm : IsNormalized ({0, 2, 7} : Finset ℤ) := by
    refine ⟨by simp, fun x hx ↦ ?_, ?_⟩
    · simp only [mem_insert, mem_singleton] at hx
      omega
    · simp only [gcd_insert, gcd_singleton, normalize_eq]
      decide
  refine ⟨hnorm, by decide, by decide, ?_, by decide⟩
  decide

/-- Tightness witness for `PaperLib.Finset.lev_sumset_lower_bound` in the maximum-element branch:
for `A = {0, 1, 3}` and `h = 3`, `A` is normalized with `A.max' = 3`, `3 * (#A - 2) + 1 = 4`,
and `#(2 • A) + min 3 4 = 6 + 3 = 9 = #(3 • A)`. -/
private theorem lev_sumset_lower_bound_tight_max_witness :
    IsNormalized ({0, 1, 3} : Finset ℤ) ∧
      (({0, 1, 3} : Finset ℤ).max' (by simp)).natAbs = 3 ∧
      3 * (#({0, 1, 3} : Finset ℤ) - 2) + 1 = 4 ∧
      #((3 - 1) • ({0, 1, 3} : Finset ℤ)) +
          min (({0, 1, 3} : Finset ℤ).max' (by simp)).natAbs
            (3 * (#({0, 1, 3} : Finset ℤ) - 2) + 1) =
        #(3 • ({0, 1, 3} : Finset ℤ)) ∧
      #(3 • ({0, 1, 3} : Finset ℤ)) = 9 := by
  have hnorm : IsNormalized ({0, 1, 3} : Finset ℤ) := by
    refine ⟨by simp, fun x hx ↦ ?_, ?_⟩
    · simp only [mem_insert, mem_singleton] at hx
      omega
    · simp only [gcd_insert, gcd_singleton, normalize_eq]
      decide
  refine ⟨hnorm, by decide, by decide, ?_, by decide⟩
  decide

/-- Sharpness witness for the `gcd(A) = 1` normalization hypothesis in
`PaperLib.Finset.lev_sumset_lower_bound`: for `A = {0, 2, 4}` and `h = 3`, `0 ∈ A`, all elements
of `A` are nonnegative, `¬ IsNormalized A`, and
`#(3 • A) < #((3 - 1) • A) + min (A.max' (by simp)).natAbs (3 * (#A - 2) + 1)`. -/
private theorem lev_sumset_lower_bound_sharp_gcd_witness :
    (0 : ℤ) ∈ ({0, 2, 4} : Finset ℤ) ∧
      (∀ x ∈ ({0, 2, 4} : Finset ℤ), 0 ≤ x) ∧
      ¬ IsNormalized ({0, 2, 4} : Finset ℤ) ∧
      #(3 • ({0, 2, 4} : Finset ℤ)) <
        #((3 - 1) • ({0, 2, 4} : Finset ℤ)) +
          min (({0, 2, 4} : Finset ℤ).max' (by simp)).natAbs
            (3 * (#({0, 2, 4} : Finset ℤ) - 2) + 1) := by
  refine ⟨by simp, fun x hx ↦ ?_, ?_, ?_⟩
  · simp only [mem_insert, mem_singleton] at hx
    omega
  · intro h
    have hgcd := h.gcd_eq_one
    simp only [gcd_insert, gcd_singleton, normalize_eq] at hgcd
    exact absurd hgcd (by decide)
  · decide

end PaperLib.Finset
