module

public import PaperLib.Combinatorics.Additive.Kneser
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nathanson–Sárközy Arithmetic Progression Theorem and Interval Sumsets

This module formalizes two additive-combinatorial results on finite integer sumsets:

1. **Iterated Kneser lower bound and the Nathanson–Sárközy theorem**:
   Using `Finset.kneser_add` from `PaperLib.Combinatorics.Additive.Kneser`, we establish the
   iterated Kneser inequality
   `t * #(S + (t • S).addStabilizer) ≤ #(t • S) + (t - 1) * #(t • S).addStabilizer`
   for any nonempty finite subset `S` of an additive commutative group `G`. When `0 ∈ S` and
   `S` generates a finite group `G`, this yields
   `#(t • S) = Fintype.card G ∨ (t + 1) * #S ≤ 2 * #(t • S)`.
   Combined with Lev's fiber bound in `ZMod M` and pigeonhole
   in `(2 * r) • A₁ + (2 * r) • A₁`, this proves the Nathanson–Sárközy theorem:
   for `1 ≤ r` and `A ⊆ Finset.Icc 1 X` with `(1 : ℝ) + X / r ≤ #A`, `(4 * r) • A`
   contains an arithmetic progression of length at least `X / (2 * r ^ 2)` and common
   difference `d` satisfying `1 ≤ d ≤ r - 1`.
2. **Repeated sumsets of discrete intervals**:
   Exact formulas for sumsets and iterated sumsets of discrete intervals in `ℕ`, and the
   covering lemma showing that for `1 ≤ X`, `2 ≤ L`, `x₀ + L - 1 < X`, `4 ≤ K`, and
   `η := L / X`, the union `⋃ j ≤ ⌈2 * K / η ^ 2⌉, j • Finset.Icc x₀ (x₀ + L - 1)`
   covers every natural number `m` satisfying `(4 / η) * X ≤ m ≤ (K / η) * X`.

## Main declarations

* `Finset.card_nsmul_addStabilizer_le`: iterated Kneser inequality in an additive commutative group.
* `Finset.card_nsmul_ge_of_addSubgroup_closure_eq_top`: iterated Kneser growth bound for
  generating subsets containing `0` in a finite additive commutative group.
* `Finset.exists_arithProg_subset_four_mul_nsmul`: the Nathanson–Sárközy theorem on arithmetic
  progressions in `(4 * r) • A`.
* `Finset.Icc_add_Icc_nat`, `Finset.nsmul_Icc_nat`: exact sumset and iterated sumset formulas for
  discrete intervals in `ℕ`.
* `Finset.mem_biUnion_nsmul_Icc_of_le`, `Finset.Icc_subset_biUnion_nsmul_Icc`: covering of
  `[(4 / η) * X, (K / η) * X]` by iterated sumsets of `Finset.Icc x₀ (x₀ + L - 1)`.
* `Finset.exists_arithProg_subset_four_mul_nsmul_witness`,
  `Finset.mem_biUnion_nsmul_Icc_of_le_witness`: concrete non-vacuity witnesses.

## References

* Ben Green, *Waring's problem with restricted digits*, arXiv:2309.09383 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Finset

/-! ### Iterated Kneser theorem -/

section IteratedKneser

private lemma vadd_addStabilizer_eq_self {G : Type*} [AddCommGroup G] [DecidableEq G]
    {T : Finset G} (hT : T.Nonempty) {g : G} (hg : g ∈ T.addStabilizer) :
    g +ᵥ T.addStabilizer = T.addStabilizer := by
  ext x
  simp only [mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact add_mem_addStabilizer hT hg hk
  · intro hx
    refine ⟨-g + x, add_mem_addStabilizer hT (neg_mem_addStabilizer hT hg) hx, ?_⟩
    abel

private lemma nsmul_addStabilizer_self {G : Type*} [AddCommGroup G] [DecidableEq G]
    {T : Finset G} (hT : T.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    t • T.addStabilizer = T.addStabilizer := by
  induction t, ht using Nat.le_induction with
  | base => exact one_nsmul T.addStabilizer
  | succ k _ ih => rw [succ_nsmul, ih, addStabilizer_add_self hT]

private lemma addStabilizer_nsmul_add_stabilizer {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    let K := ((t + 1) • S).addStabilizer
    t • (S + K) = t • S + K ∧ (t • (S + K)).addStabilizer = K := by
  intro K
  have hT : ((t + 1) • S).Nonempty := hS.nsmul
  have h_nsmul : t • (S + K) = t • S + K := by
    rw [nsmul_add, nsmul_addStabilizer_self hT ht]
  refine ⟨h_nsmul, ?_⟩
  have hSK_ne : (t • (S + K)).Nonempty := (hS.add (addStabilizer_nonempty hT)).nsmul
  ext g
  rw [mem_addStabilizer_iff hSK_ne, mem_addStabilizer_iff hT, h_nsmul]
  constructor
  · intro hg
    have h_rewrite : (t + 1) • S = (t • S + K) + S := by
      calc (t + 1) • S = (t + 1) • S + K := (add_addStabilizer_eq_self hT).symm
        _ = (t • S + S) + K := by rw [succ_nsmul]
        _ = (t • S + K) + S := by ac_rfl
    rw [h_rewrite, ← vadd_add_assoc, hg]
  · intro hg
    have hgK : g ∈ K := (mem_addStabilizer_iff hT).mpr hg
    rw [add_comm (t • S) K, ← vadd_add_assoc, vadd_addStabilizer_eq_self hT hgK, add_comm]

/-- Iterated Kneser addition inequality: for any nonempty finite subset `S` of an additive
commutative group `G` and any `t : ℕ`,
`t * #(S + (t • S).addStabilizer) ≤ #(t • S) + (t - 1) * #(t • S).addStabilizer`. -/
theorem card_nsmul_addStabilizer_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {S : Finset G} (hS : S.Nonempty) (t : ℕ) :
    t * #(S + (t • S).addStabilizer) ≤ #(t • S) + (t - 1) * #(t • S).addStabilizer := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · induction t, ht using Nat.le_induction generalizing S with
    | base =>
      simp only [Nat.succ_eq_add_one, Nat.zero_add, one_nsmul, one_mul, Nat.sub_self,
        zero_mul, add_zero]
      rw [add_addStabilizer_eq_self hS]
    | succ k hk ih =>
      set K := ((k + 1) • S).addStabilizer
      have hK_ne : K.Nonempty := addStabilizer_nonempty (hS.nsmul (n := k + 1))
      have hk_kne : (k • S).Nonempty := hS.nsmul
      have hkneser := card_add_stabilizer_add_le hk_kne hS
      have hsucc : k • S + S = (k + 1) • S := (succ_nsmul S k).symm
      change #(k • S + K) + #(S + K) ≤ #(k • S + S) + #K at hkneser
      rw [hsucc] at hkneser
      have h_ih := ih (hS.add hK_ne)
      obtain ⟨h_nsmul, h_stab⟩ := addStabilizer_nsmul_add_stabilizer hS hk
      rw [h_stab, h_nsmul, add_assoc, addStabilizer_add_self (hS.nsmul (n := k + 1))] at h_ih
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hmul : (k + 1) * #(S + K) = k * #(S + K) + #(S + K) := by ring
      have hmulK : k * #K = (k - 1) * #K + #K := by
        calc k * #K = (k - 1 + 1) * #K := by rw [hk1]
          _ = (k - 1) * #K + #K := by ring
      rw [hmul, Nat.add_sub_cancel, hmulK]
      linarith

/-- Iterated Kneser growth bound for generating subsets containing `0`: if `S` is a finite subset
of a finite additive commutative group `G` with `0 ∈ S` and
`AddSubgroup.closure (S : Set G) = ⊤`, then for every `t ≥ 1`, either `t • S = univ`
(so `#(t • S) = Fintype.card G`) or `(t + 1) * #S ≤ 2 * #(t • S)`. -/
theorem card_nsmul_ge_of_addSubgroup_closure_eq_top {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Fintype G] {S : Finset G} (h0 : (0 : G) ∈ S)
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) {t : ℕ} (ht : 1 ≤ t) :
    #(t • S) = Fintype.card G ∨ (t + 1) * #S ≤ 2 * #(t • S) := by
  by_cases hfull : #(t • S) = Fintype.card G
  · exact Or.inl hfull
  right
  have hlt_univ : #(t • S) < Fintype.card G := lt_of_le_of_ne (card_le_univ _) hfull
  have hS : S.Nonempty := ⟨0, h0⟩
  have htS : (t • S).Nonempty := hS.nsmul
  set H := (t • S).addStabilizer
  set Hsub := AddAction.stabilizer G (t • S)
  have hH_le : #H ≤ #(t • S) := by
    have ⟨a, ha⟩ := htS
    calc #H = #(a +ᵥ H) := (card_vadd_finset a H).symm
      _ ≤ #(t • S) := card_le_card fun z hz ↦ by
        obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp hz
        rw [← add_addStabilizer_eq_self htS]
        exact add_mem_add ha hh
  have hH_lt : #H < Fintype.card G := lt_of_le_of_lt hH_le hlt_univ
  have hHsub_ne_top : Hsub ≠ ⊤ := by
    intro htop
    have hcard_eq : #H = Fintype.card G := by
      rw [card_addStabilizer_eq_natCard htS]
      change Nat.card Hsub = Fintype.card G
      rw [htop]
      exact (Nat.card_congr (AddSubgroup.topEquiv (G := G)).toEquiv).trans
        Nat.card_eq_fintype_card
    omega
  have hs_exists : ∃ s ∈ S, s ∉ Hsub := by
    by_contra h_all
    push Not at h_all
    have hle : AddSubgroup.closure (S : Set G) ≤ Hsub :=
      (AddSubgroup.closure_le Hsub).mpr fun s hs ↦ h_all s hs
    rw [hgen] at hle
    exact hHsub_ne_top (top_le_iff.mp hle)
  obtain ⟨s, hsS, hs_not⟩ := hs_exists
  classical
  set π := QuotientAddGroup.mk' Hsub
  set c := #(S.image π)
  have hc_ge : 2 ≤ c := by
    have h0_mem : (0 : G ⧸ Hsub) ∈ S.image π :=
      mem_image.mpr ⟨0, h0, map_zero π⟩
    have hs_mem : π s ∈ S.image π := mem_image_of_mem π hsS
    have hne : (0 : G ⧸ Hsub) ≠ π s := by
      intro heq
      apply hs_not
      rw [← QuotientAddGroup.eq_zero_iff]
      exact heq.symm
    exact one_lt_card.mpr ⟨0, h0_mem, π s, hs_mem, hne⟩
  have hS_le_SH : #S ≤ #(S + H) := by
    refine card_le_card fun x hx ↦ ?_
    exact mem_add.mpr ⟨x, hx, 0, zero_mem_addStabilizer htS, add_zero x⟩
  have hSH_eq : #(S + H) = c * #H :=
    card_add_addSubgroup_eq_card_image_add_card Hsub
      (fun _ ↦ mem_addStabilizer_iff_mem_stabilizer htS) S
  have h_iter := card_nsmul_addStabilizer_le hS t
  change t * #(S + H) ≤ #(t • S) + (t - 1) * #H at h_iter
  rw [hSH_eq] at h_iter
  have h_alg : (t + 1) * c + 2 * (t - 1) ≤ 2 * (t * c) := by
    zify [ht]
    nlinarith
  have h_mul_H : ((t + 1) * c + 2 * (t - 1)) * #H ≤ 2 * (t * c) * #H :=
    Nat.mul_le_mul_right #H h_alg
  have h_step1 : (t + 1) * #S ≤ (t + 1) * (c * #H) :=
    Nat.mul_le_mul_left (t + 1) (hSH_eq ▸ hS_le_SH)
  have h_step2 : (t + 1) * (c * #H) + 2 * (t - 1) * #H ≤ 2 * (t * (c * #H)) := by
    calc (t + 1) * (c * #H) + 2 * (t - 1) * #H
        = ((t + 1) * c + 2 * (t - 1)) * #H := by ring
      _ ≤ 2 * (t * c) * #H := h_mul_H
      _ = 2 * (t * (c * #H)) := by ring
  have h_step3 : 2 * (t * (c * #H)) ≤ 2 * #(t • S) + 2 * (t - 1) * #H := by
    calc 2 * (t * (c * #H)) ≤ 2 * (#(t • S) + (t - 1) * #H) := Nat.mul_le_mul_left 2 h_iter
      _ = 2 * #(t • S) + 2 * (t - 1) * #H := by ring
  omega

end IteratedKneser

/-! ### Nathanson–Sárközy theorem -/

section NathansonSarkozy

private lemma addSubgroup_closure_eq_top_of_gcd_eq_one {M : ℕ} [NeZero M] {A : Finset ℕ}
    (hgcd : A.gcd id = 1) :
    AddSubgroup.closure ((A.image (Nat.cast : ℕ → ZMod M) : Finset (ZMod M)) : Set (ZMod M)) =
      ⊤ := by
  classical
  set S := AddSubgroup.closure
    ((A.image (Nat.cast : ℕ → ZMod M) : Finset (ZMod M)) : Set (ZMod M))
  have h_mem : ∀ s : Finset ℕ, (∀ a ∈ s, (a : ZMod M) ∈ S) →
      ((s.gcd id : ℕ) : ZMod M) ∈ S := by
    intro s hs
    induction s using Finset.induction with
    | empty =>
      simp only [gcd_empty, Nat.cast_zero]
      exact S.zero_mem
    | @insert a s _ ih =>
      rw [gcd_insert, id_eq]
      have haS : (a : ZMod M) ∈ S := hs a (mem_insert_self a s)
      have hsS : ((s.gcd id : ℕ) : ZMod M) ∈ S := ih fun x hx ↦ hs x (mem_insert_of_mem hx)
      have hbez : ((Nat.gcd a (s.gcd id) : ℕ) : ℤ) =
          (a : ℤ) * Nat.gcdA a (s.gcd id) + ((s.gcd id : ℕ) : ℤ) * Nat.gcdB a (s.gcd id) :=
        Nat.gcd_eq_gcd_ab a (s.gcd id)
      have hcast : ((Nat.gcd a (s.gcd id) : ℕ) : ZMod M) =
          Nat.gcdA a (s.gcd id) • (a : ZMod M) +
            Nat.gcdB a (s.gcd id) • ((s.gcd id : ℕ) : ZMod M) := by
        have h1 := congrArg (Int.cast : ℤ → ZMod M) hbez
        simpa [zsmul_eq_mul, mul_comm] using h1
      change ((Nat.gcd a (s.gcd id) : ℕ) : ZMod M) ∈ S
      rw [hcast]
      exact S.add_mem (S.zsmul_mem haS _) (S.zsmul_mem hsS _)
  have h1 : (1 : ZMod M) ∈ S := by
    simpa [hgcd] using h_mem A fun a ha ↦
      AddSubgroup.subset_closure (by simp only [mem_coe, mem_image]; exact ⟨a, ha, rfl⟩)
  rw [eq_top_iff]
  intro x _
  have hx : x = (x.val : ℤ) • (1 : ZMod M) := by
    simp only [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one]
  rw [hx]
  exact S.zsmul_mem h1 _

private lemma card_image_zmod_of_subset_Icc {M : ℕ} (hM : 1 ≤ M) {A : Finset ℕ}
    (h0 : 0 ∈ A) (hM_mem : M ∈ A) (hsub : A ⊆ Icc 0 M) :
    #(A.image (Nat.cast : ℕ → ZMod M)) = #A - 1 := by
  classical
  have hM_ne : M ≠ 0 := by omega
  have himg :
      A.image (Nat.cast : ℕ → ZMod M) = (A.erase M).image (Nat.cast : ℕ → ZMod M) := by
    ext x
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨a, ha, rfl⟩
      by_cases haM : a = M
      · subst haM
        refine ⟨0, ⟨hM_ne.symm, h0⟩, ?_⟩
        simp
      · exact ⟨a, ⟨haM, ha⟩, rfl⟩
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
  rw [himg, card_image_of_injOn, card_erase_of_mem hM_mem]
  intro a ha b hb hab
  rw [mem_coe, mem_erase] at ha hb
  have ha_lt : a < M := lt_of_le_of_ne (mem_Icc.mp (hsub ha.2)).2 ha.1
  have hb_lt : b < M := lt_of_le_of_ne (mem_Icc.mp (hsub hb.2)).2 hb.1
  have hab_mod := (ZMod.natCast_eq_natCast_iff' a b M).mp hab
  rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hab_mod

private lemma nsmul_image_natCast_zmod {M : ℕ} (A : Finset ℕ) (t : ℕ) :
    t • (A.image (Nat.cast : ℕ → ZMod M)) = (t • A).image (Nat.cast : ℕ → ZMod M) := by
  induction t with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    ext x
    simp [Finset.mem_zero]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul, ih]
    change (k • A).image (Nat.castAddMonoidHom (ZMod M)) +
        A.image (Nat.castAddMonoidHom (ZMod M)) =
      (k • A + A).image (Nat.castAddMonoidHom (ZMod M))
    rw [← image_add (Nat.castAddMonoidHom (ZMod M))]

private lemma mul_mem_nsmul_nat {A : Finset ℕ} {a : ℕ} (ha : a ∈ A) (k : ℕ) :
    k * a ∈ k • A := by
  induction k with
  | zero =>
    rw [zero_mul, zero_nsmul]
    exact mem_singleton_self 0
  | succ k ih =>
    rw [succ_nsmul, add_mul, one_mul]
    exact add_mem_add ih ha

private lemma lev_fiber_bound {M : ℕ} [NeZero M] {A : Finset ℕ} (hM : 1 ≤ M)
    (h0 : 0 ∈ A) (hM_mem : M ∈ A) (h : ℕ) :
    1 + ∑ t ∈ Icc 1 h, #(t • A.image (Nat.cast : ℕ → ZMod M)) ≤ #(h • A) := by
  classical
  set Ā := A.image (Nat.cast : ℕ → ZMod M)
  have hsum_range : ∑ t ∈ range (h + 1), #(t • Ā) =
      1 + ∑ t ∈ Icc 1 h, #(t • Ā) := by
    rw [sum_range_eq_add_Ico _ (Nat.succ_pos h), zero_nsmul]
    have hcard0 : #(0 : Finset (ZMod M)) = 1 := card_singleton 0
    rw [hcard0, Nat.succ_eq_add_one, Ico_add_one_right_eq_Icc]
  rw [← hsum_range]
  have hcard_ind : ∀ s : Finset (ZMod M), #s = ∑ x : ZMod M, if x ∈ s then 1 else 0 := by
    intro s
    rw [← card_filter]
    simp
  have h_swap : ∑ t ∈ range (h + 1), #(t • Ā) =
      ∑ x : ZMod M, #{t ∈ range (h + 1) | x ∈ t • Ā} := by
    calc ∑ t ∈ range (h + 1), #(t • Ā)
        = ∑ t ∈ range (h + 1), ∑ x : ZMod M, if x ∈ t • Ā then 1 else 0 :=
          sum_congr rfl fun t _ ↦ hcard_ind (t • Ā)
      _ = ∑ x : ZMod M, ∑ t ∈ range (h + 1), if x ∈ t • Ā then 1 else 0 := sum_comm
      _ = ∑ x : ZMod M, #{t ∈ range (h + 1) | x ∈ t • Ā} :=
          sum_congr rfl fun x _ ↦ (card_filter _ _).symm
  have h_fib : #(h • A) = ∑ x : ZMod M, #{u ∈ h • A | (Nat.cast u : ZMod M) = x} :=
    card_eq_sum_card_fiberwise (s := h • A) (t := univ)
      (f := fun u : ℕ ↦ (Nat.cast u : ZMod M)) fun _ _ ↦ mem_univ _
  rw [h_swap, h_fib]
  refine sum_le_sum fun x _ ↦ ?_
  set Sx := {t ∈ range (h + 1) | x ∈ t • Ā}
  by_cases hSx : Sx.Nonempty
  · set t₀ := Sx.min' hSx
    have ht₀_mem : t₀ ∈ Sx := min'_mem Sx hSx
    have ht₀_le : t₀ ≤ h := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ht₀_mem).1)
    have hx_t₀ : x ∈ t₀ • Ā := (mem_filter.mp ht₀_mem).2
    have hSx_sub : Sx ⊆ Icc t₀ h := fun t ht ↦ mem_Icc.mpr
      ⟨min'_le Sx t ht, Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ht).1)⟩
    have hSx_card : #Sx ≤ h + 1 - t₀ := by
      calc #Sx ≤ #(Icc t₀ h) := card_le_card hSx_sub
        _ = h + 1 - t₀ := by rw [Nat.card_Icc]
    rw [nsmul_image_natCast_zmod] at hx_t₀
    obtain ⟨u, hu, hux⟩ := mem_image.mp hx_t₀
    set f : ℕ → ℕ := fun j ↦ u + j * M
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hj
      dsimp only [f] at hj
      have hmul : j₁ * M = j₂ * M := Nat.add_left_cancel hj
      exact Nat.mul_right_cancel hM hmul
    have hf_sub : (range (h + 1 - t₀)).image f ⊆
        {u ∈ h • A | (Nat.cast u : ZMod M) = x} := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      have hj_le : j ≤ h - t₀ := by
        have := mem_range.mp hj
        omega
      refine mem_filter.mpr ⟨?_, ?_⟩
      · have hj_mem : j * M ∈ j • A := mul_mem_nsmul_nat hM_mem j
        have hrem_mem : (h - t₀ - j) * 0 ∈ (h - t₀ - j) • A := mul_mem_nsmul_nat h0 _
        rw [mul_zero] at hrem_mem
        have hsum_mem : u + j * M + 0 ∈ t₀ • A + j • A + (h - t₀ - j) • A :=
          add_mem_add (add_mem_add hu hj_mem) hrem_mem
        have h_idx : t₀ + j + (h - t₀ - j) = h := by omega
        rw [add_zero, ← add_nsmul, ← add_nsmul, h_idx] at hsum_mem
        exact hsum_mem
      · dsimp only [f]
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, hux]
    calc #Sx ≤ h + 1 - t₀ := hSx_card
      _ = #(range (h + 1 - t₀)) := (card_range _).symm
      _ = #((range (h + 1 - t₀)).image f) := (card_image_of_injective _ hf_inj).symm
      _ ≤ #{u ∈ h • A | (Nat.cast u : ZMod M) = x} := card_le_card hf_sub
  · rw [not_nonempty_iff_eq_empty] at hSx
    rw [hSx, card_empty]
    exact Nat.zero_le _

private lemma sum_Icc_succ_nat (m : ℕ) :
    2 * ∑ t ∈ Icc 1 m, (t + 1) = (m + 1) * (m + 2) - 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega),
      Ico_add_one_right_eq_Icc, mul_add, ih]
    have hge1 : 2 ≤ (k + 1) * (k + 2) := by nlinarith
    have hge2 : 2 ≤ (k + 1 + 1) * (k + 1 + 2) := by nlinarith
    zify [hge1, hge2]
    ring

private lemma card_two_mul_nsmul_ge_of_gcd_eq_one {r M : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M)
    {A : Finset ℕ} (h0 : 0 ∈ A) (hM_mem : M ∈ A) (hsub : A ⊆ Icc 0 M) (hgcd : A.gcd id = 1)
    (hcard : (M : ℝ) / r ≤ (#A : ℝ) - 1) :
    (1 : ℝ) + ((r : ℝ) + 5 / 4) * M ≤ (#((2 * r) • A) : ℝ) := by
  have : NeZero M := ⟨by omega⟩
  set Ā := A.image (Nat.cast : ℕ → ZMod M)
  have h0_bar : (0 : ZMod M) ∈ Ā := mem_image.mpr ⟨0, h0, Nat.cast_zero⟩
  have hgen : AddSubgroup.closure (Ā : Set (ZMod M)) = ⊤ :=
    addSubgroup_closure_eq_top_of_gcd_eq_one hgcd
  have hĀ_card : #Ā = #A - 1 := card_image_zmod_of_subset_Icc hM h0 hM_mem hsub
  have hA_ge1 : 1 ≤ #A := card_pos.mpr ⟨0, h0⟩
  have hĀ_real : (M : ℝ) / r ≤ (#Ā : ℝ) := by
    rw [hĀ_card, Nat.cast_sub hA_ge1, Nat.cast_one]
    exact hcard
  have hlev := lev_fiber_bound hM h0 hM_mem (2 * r)
  have hlev_r :
      (1 : ℝ) + ∑ t ∈ Icc 1 (2 * r), (#(t • Ā) : ℝ) ≤ (#((2 * r) • A) : ℝ) := by
    have hcast := Nat.cast_le (α := ℝ).mpr hlev
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sum] using hcast
  have hM_pos : (0 : ℝ) < M := by positivity
  have hr_pos : (0 : ℝ) < r := by positivity
  have ht_bound : ∀ t ∈ Icc 1 (2 * r - 1),
      ((t + 1 : ℝ) / (2 * r)) * M ≤ (#(t • Ā) : ℝ) := by
    intro t ht
    rw [mem_Icc] at ht
    have hkneser := card_nsmul_ge_of_addSubgroup_closure_eq_top h0_bar hgen ht.1
    rcases hkneser with hfull | hgrow
    · rw [hfull, ZMod.card]
      have hle1 : (t + 1 : ℝ) / (2 * r) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : t + 1 ≤ 2 * r := by omega
        exact_mod_cast this
      nlinarith
    · have hgrow_r : ((t : ℝ) + 1) * (#Ā : ℝ) ≤ 2 * (#(t • Ā) : ℝ) := by
        exact_mod_cast hgrow
      have h1 : ((t + 1 : ℝ) / (2 * r)) * M = (((t : ℝ) + 1) / 2) * ((M : ℝ) / r) := by
        ring
      rw [h1]
      have h2 : (((t : ℝ) + 1) / 2) * ((M : ℝ) / r) ≤
          (((t : ℝ) + 1) / 2) * (#Ā : ℝ) := by
        gcongr
      linarith
  have htop_bound : (M : ℝ) ≤ (#((2 * r) • Ā) : ℝ) := by
    have hkneser := card_nsmul_ge_of_addSubgroup_closure_eq_top h0_bar hgen (t := 2 * r) (by omega)
    rcases hkneser with hfull | hgrow
    · rw [hfull, ZMod.card]
    · have hgrow_r : ((2 * (r : ℝ)) + 1) * (#Ā : ℝ) ≤ 2 * (#((2 * r) • Ā) : ℝ) := by
        exact_mod_cast hgrow
      have h1 : (2 * (r : ℝ) + 1) * ((M : ℝ) / r) ≤ (2 * (r : ℝ) + 1) * (#Ā : ℝ) := by
        gcongr
      have h2 : 2 * (M : ℝ) ≤ (2 * (r : ℝ) + 1) * ((M : ℝ) / r) := by
        have hdiff : (2 * (r : ℝ) + 1) * ((M : ℝ) / r) - 2 * M = M / r := by
          field_simp
          ring
        have hnn : 0 ≤ (M : ℝ) / r := by positivity
        linarith
      linarith
  have hsplit : ∑ t ∈ Icc 1 (2 * r), (#(t • Ā) : ℝ) =
      (∑ t ∈ Icc 1 (2 * r - 1), (#(t • Ā) : ℝ)) + (#((2 * r) • Ā) : ℝ) := by
    have h2r : 2 * r - 1 + 1 = 2 * r := by omega
    rw [← h2r, ← Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega),
      Ico_add_one_right_eq_Icc, h2r]
  have hsum_lo : ∑ t ∈ Icc 1 (2 * r - 1), ((t + 1 : ℝ) / (2 * r)) * M ≤
      ∑ t ∈ Icc 1 (2 * r - 1), (#(t • Ā) : ℝ) :=
    sum_le_sum ht_bound
  have hsum_eval : ∑ t ∈ Icc 1 (2 * r - 1), ((t + 1 : ℝ) / (2 * r)) * M =
      ((2 * (r : ℝ) ^ 2 + r - 1) / (2 * r)) * M := by
    have hsum_nat := sum_Icc_succ_nat (2 * r - 1)
    have h2r1 : 2 * r - 1 + 1 = 2 * r := by omega
    have h2r2 : 2 * r - 1 + 2 = 2 * r + 1 := by omega
    rw [h2r1, h2r2] at hsum_nat
    have hsum_r : 2 * ∑ t ∈ Icc 1 (2 * r - 1), ((t : ℝ) + 1) =
        (2 * (r : ℝ)) * (2 * r + 1) - 2 := by
      have hge : 2 ≤ 2 * r * (2 * r + 1) := by nlinarith
      have h2 := congrArg (Nat.cast : ℕ → ℝ) hsum_nat
      rw [Nat.cast_sub hge] at h2
      simpa [Nat.cast_sum] using h2
    calc ∑ t ∈ Icc 1 (2 * r - 1), ((t + 1 : ℝ) / (2 * r)) * M
        = (∑ t ∈ Icc 1 (2 * r - 1), ((t : ℝ) + 1)) * (M / (2 * r)) := by
          rw [Finset.sum_mul]
          refine sum_congr rfl fun t _ ↦ ?_
          ring
      _ = ((2 * (r : ℝ) * (2 * r + 1) - 2) / 2) * (M / (2 * r)) := by
          have : ∑ t ∈ Icc 1 (2 * r - 1), ((t : ℝ) + 1) =
              (2 * (r : ℝ) * (2 * r + 1) - 2) / 2 := by linarith
          rw [this]
      _ = ((2 * (r : ℝ) ^ 2 + r - 1) / (2 * r)) * M := by
          field_simp
  have hcoeff : (r : ℝ) + 5 / 4 ≤ (2 * (r : ℝ) ^ 2 + r - 1) / (2 * r) + 1 := by
    have hr_real : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have h1 : (r : ℝ) + 1 / 4 ≤ (2 * (r : ℝ) ^ 2 + r - 1) / (2 * r) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hcomb : (r + 5 / 4 : ℝ) * M ≤ ∑ t ∈ Icc 1 (2 * r), (#(t • Ā) : ℝ) := by
    calc ((r : ℝ) + 5 / 4) * M ≤ ((2 * (r : ℝ) ^ 2 + r - 1) / (2 * r) + 1) * M := by gcongr
      _ = ((2 * (r : ℝ) ^ 2 + r - 1) / (2 * r)) * M + M := by ring
      _ ≤ (∑ t ∈ Icc 1 (2 * r - 1), (#(t • Ā) : ℝ)) + (#((2 * r) • Ā) : ℝ) := by
          rw [← hsum_eval]
          exact add_le_add hsum_lo htop_bound
      _ = ∑ t ∈ Icc 1 (2 * r), (#(t • Ā) : ℝ) := hsplit.symm
  linarith

private lemma mem_nsmul_le_mul_of_subset_Icc {M t : ℕ} {A : Finset ℕ} (hsub : A ⊆ Icc 0 M) :
    t • A ⊆ Icc 0 (t * M) := by
  induction t with
  | zero =>
    rw [zero_nsmul, zero_mul]
    intro x hx
    rw [mem_singleton.mp hx]
    exact mem_Icc.mpr ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    intro x hx
    rw [succ_nsmul, mem_add] at hx
    obtain ⟨y, hy, a, ha, rfl⟩ := hx
    have hyM := (mem_Icc.mp (ih hy)).2
    have haM := (mem_Icc.mp (hsub ha)).2
    refine mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    rw [add_mul, one_mul]
    exact Nat.add_le_add hyM haM

private lemma interval_subset_four_mul_nsmul_of_dense {r M : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M)
    {A : Finset ℕ} (hsub : A ⊆ Icc 0 M)
    (hcard : (1 : ℝ) + ((r : ℝ) + 5 / 4) * M ≤ (#((2 * r) • A) : ℝ)) :
    ∀ j < M, (2 * r * M - M / 2) + j ∈ (4 * r) • A := by
  classical
  set B := (2 * r) • A
  set N := 2 * r * M
  have hB_sub : B ⊆ Icc 0 N := mem_nsmul_le_mul_of_subset_Icc hsub
  have hBB : B + B = (4 * r) • A := by
    rw [← add_nsmul]
    congr 1
    ring
  intro j hj
  set s : ℕ := (N - M / 2) + j
  have hM2_le_M : M / 2 ≤ M := Nat.div_le_self M 2
  have hM_le_N : M ≤ N := Nat.le_mul_of_pos_left M (by positivity)
  have hs_ge_M2 : M / 2 ≤ N := le_trans hM2_le_M hM_le_N
  set Bz : Finset ℤ := B.image (Nat.cast : ℕ → ℤ)
  set Sz : Finset ℤ := Bz.image fun x ↦ (s : ℤ) - x
  set U : Finset ℤ := Icc (-(M / 2 : ℕ) : ℤ) ((N + M / 2 : ℕ) : ℤ)
  have hBz_sub : Bz ⊆ U := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    have hbN : b ≤ N := (mem_Icc.mp (hB_sub hb)).2
    refine mem_Icc.mpr ⟨?_, ?_⟩ <;> omega
  have hSz_sub : Sz ⊆ U := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    have hbN : b ≤ N := (mem_Icc.mp (hB_sub hb)).2
    refine mem_Icc.mpr ⟨?_, ?_⟩ <;> omega
  have hBz_card : #Bz = #B := card_image_of_injective B Nat.cast_injective
  have hSz_card : #Sz = #B := by
    rw [← hBz_card]
    exact card_image_of_injective Bz fun x y hxy ↦ by omega
  have hU_card : #U ≤ N + M + 1 := by
    rw [Int.card_Icc]
    omega
  have h_gt : #U < #Bz + #Sz := by
    have hM_real : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h_real : (#U : ℝ) < (#Bz : ℝ) + (#Sz : ℝ) := by
      have hU_r : (#U : ℝ) ≤ N + M + 1 := by exact_mod_cast hU_card
      have hN_r : (N : ℝ) = 2 * (r : ℝ) * M := by push_cast [N]; ring
      rw [hBz_card, hSz_card]
      linarith
    exact_mod_cast h_real
  have hinter : (Bz ∩ Sz).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hempty
    have hle := card_le_card (union_subset hBz_sub hSz_sub)
    rw [card_union_of_disjoint hempty] at hle
    omega
  obtain ⟨z, hz⟩ := hinter
  obtain ⟨hzB, hzS⟩ := mem_inter.mp hz
  obtain ⟨b₁, hb₁, rfl⟩ := mem_image.mp hzB
  obtain ⟨x, hx, hx_eq⟩ := mem_image.mp hzS
  obtain ⟨b₂, hb₂, rfl⟩ := mem_image.mp hx
  have hsum : b₁ + b₂ = s := by omega
  rw [← hBB, ← hsum]
  exact add_mem_add hb₁ hb₂

/-- **Nathanson–Sárközy Theorem**: if `1 ≤ r` and `A ⊆ Finset.Icc 1 X` satisfies
`(1 : ℝ) + X / r ≤ #A`, then `(4 * r) • A` contains an arithmetic progression
`{a + j * d | j < X / (2 * r ^ 2)}` of common difference `d` satisfying `1 ≤ d ≤ r - 1`. -/
theorem exists_arithProg_subset_four_mul_nsmul {X r : ℕ} (hr : 1 ≤ r) {A : Finset ℕ}
    (hA_sub : A ⊆ Icc 1 X) (hA_card : (1 : ℝ) + (X : ℝ) / (r : ℝ) ≤ (#A : ℝ)) :
    ∃ a d : ℕ,
      1 ≤ d ∧ d ≤ r - 1 ∧ ∀ j < X / (2 * r ^ 2), a + j * d ∈ (4 * r) • A := by
  have hA_le_X : #A ≤ X := by
    calc #A ≤ #(Icc 1 X) := card_le_card hA_sub
      _ = X := by simp
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    subst hr1
    have h1 : (1 : ℝ) + (X : ℝ) / ((1 : ℕ) : ℝ) ≤ (#A : ℝ) := hA_card
    have h2 : (#A : ℝ) ≤ X := by exact_mod_cast hA_le_X
    rw [Nat.cast_one, div_one] at h1
    linarith
  by_cases hX_small : X < 2 * r ^ 2
  · refine ⟨0, 1, le_rfl, by omega, fun j hj ↦ ?_⟩
    rw [Nat.div_eq_of_lt hX_small] at hj
    exact absurd hj (Nat.not_lt_zero j)
  push Not at hX_small
  have hX8 : 8 ≤ X := by nlinarith
  have hA_ge5 : 5 ≤ #A := by
    have hr_real : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    have hX_real : (2 : ℝ) * (r : ℝ) ^ 2 ≤ X := by exact_mod_cast hX_small
    have hXr : (2 : ℝ) * r ≤ (X : ℝ) / r := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h5 : (5 : ℝ) ≤ (#A : ℝ) := by linarith
    exact_mod_cast h5
  have hA_ne : A.Nonempty := card_pos.mp (by omega)
  set a₀ := A.min' hA_ne
  have ha₀_mem : a₀ ∈ A := min'_mem A hA_ne
  have ha₀_ge1 : 1 ≤ a₀ := (mem_Icc.mp (hA_sub ha₀_mem)).1
  have ha₀_le : ∀ a ∈ A, a₀ ≤ a := fun a ha ↦ min'_le A a ha
  set A₀ := A.image (· - a₀)
  have h0_A₀ : 0 ∈ A₀ := mem_image.mpr ⟨a₀, ha₀_mem, Nat.sub_self a₀⟩
  have hA₀_card : #A₀ = #A := by
    refine card_image_of_injOn fun a ha b hb hab ↦ ?_
    have ha0 := ha₀_le a ha
    have hb0 := ha₀_le b hb
    omega
  have hA₀_sub : A₀ ⊆ Icc 0 (X - 1) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    have haX := (mem_Icc.mp (hA_sub ha)).2
    exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
  have hA₀_nz : ∃ y ∈ A₀, y ≠ 0 := by
    have h1 : 1 < #A₀ := by omega
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := one_lt_card.mp h1
    by_cases hy₁0 : y₁ = 0
    · exact ⟨y₂, hy₂, fun h ↦ hne (hy₁0.trans h.symm)⟩
    · exact ⟨y₁, hy₁, hy₁0⟩
  set d := A₀.gcd id
  have hd_ge1 : 1 ≤ d := by
    have hd_ne : d ≠ 0 := gcd_ne_zero_iff.mpr hA₀_nz
    omega
  have hd_dvd : ∀ y ∈ A₀, d ∣ y := fun y hy ↦ gcd_dvd hy
  set A₁ := A₀.image (· / d)
  have hdiv_inj : (A₀ : Set ℕ).InjOn (· / d) := by
    intro y₁ hy₁ y₂ hy₂ hy
    dsimp only at hy
    have h1 := Nat.mul_div_cancel' (hd_dvd y₁ hy₁)
    have h2 := Nat.mul_div_cancel' (hd_dvd y₂ hy₂)
    rw [← h1, ← h2, hy]
  have hA₁_card : #A₁ = #A := by rw [card_image_of_injOn hdiv_inj, hA₀_card]
  have hA₁_sub_div : A₁ ⊆ Icc 0 ((X - 1) / d) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    have hyX := (mem_Icc.mp (hA₀_sub hy)).2
    exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hyX⟩
  have hA₁_le_div : #A₁ ≤ (X - 1) / d + 1 := by
    calc #A₁ ≤ #(Icc 0 ((X - 1) / d)) := card_le_card hA₁_sub_div
      _ = (X - 1) / d + 1 := by rw [Nat.card_Icc, Nat.sub_zero]
  have hd_le : d ≤ r - 1 := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd_ge1
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    have h1 : (X : ℝ) / r ≤ ((X - 1) / d : ℕ) := by
      have hcast : (#A₁ : ℝ) ≤ ((X - 1) / d : ℕ) + 1 := by exact_mod_cast hA₁_le_div
      rw [hA₁_card] at hcast
      linarith
    have h2 : (((X - 1) / d : ℕ) : ℝ) ≤ (X - 1 : ℝ) / d := by
      rw [le_div_iff₀ hd_pos]
      have hmul : d * ((X - 1) / d) ≤ X - 1 := Nat.mul_div_le (X - 1) d
      have hmul_r : (d : ℝ) * (((X - 1) / d : ℕ) : ℝ) ≤ ((X - 1 : ℕ) : ℝ) := by
        exact_mod_cast hmul
      rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_one] at hmul_r
      linarith
    have h3 : (X - 1 : ℝ) / d < (X : ℝ) / d := by gcongr; linarith
    have h4 : (X : ℝ) / r < (X : ℝ) / d := lt_of_le_of_lt (le_trans h1 h2) h3
    have hdr_real : (d : ℝ) < r := by
      rw [div_lt_div_iff₀ hr_pos hd_pos] at h4
      nlinarith
    have hdr : d < r := by exact_mod_cast hdr_real
    omega
  have h0_A₁ : 0 ∈ A₁ := mem_image.mpr ⟨0, h0_A₀, Nat.zero_div d⟩
  have hA₁_ne : A₁.Nonempty := ⟨0, h0_A₁⟩
  have hA₁_gcd : A₁.gcd id = 1 := by
    rw [gcd_image]
    refine extract_gcd' id (· / d) hA₀_nz fun y hy ↦ ?_
    exact (Nat.mul_div_cancel' (hd_dvd y hy)).symm
  set M := A₁.max' hA₁_ne
  have hM_mem : M ∈ A₁ := max'_mem A₁ hA₁_ne
  have hA₁_sub : A₁ ⊆ Icc 0 M :=
    fun z hz ↦ mem_Icc.mpr ⟨Nat.zero_le _, le_max' A₁ z hz⟩
  have hA₁_le_M1 : #A₁ ≤ M + 1 := by
    calc #A₁ ≤ #(Icc 0 M) := card_le_card hA₁_sub
      _ = M + 1 := by rw [Nat.card_Icc, Nat.sub_zero]
  have hM_ge1 : 1 ≤ M := by omega
  have hM_lt_X : M < X := by
    obtain ⟨y, hy, hy_eq⟩ := mem_image.mp hM_mem
    have hyX := (mem_Icc.mp (hA₀_sub hy)).2
    have hdy : d * M = y := by rw [← hy_eq, Nat.mul_div_cancel' (hd_dvd y hy)]
    have hM_le_dM : M ≤ d * M := Nat.le_mul_of_pos_left M hd_ge1
    omega
  have hcard_A₁ : (M : ℝ) / r ≤ (#A₁ : ℝ) - 1 := by
    have hMX : (M : ℝ) ≤ X := by exact_mod_cast le_of_lt hM_lt_X
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hMXr : (M : ℝ) / r ≤ (X : ℝ) / r := div_le_div_of_nonneg_right hMX hr_pos.le
    rw [hA₁_card]
    linarith
  have hB_card : (1 : ℝ) + ((r : ℝ) + 5 / 4) * M ≤ (#((2 * r) • A₁) : ℝ) :=
    card_two_mul_nsmul_ge_of_gcd_eq_one hr2 hM_ge1 h0_A₁ hM_mem hA₁_sub hA₁_gcd hcard_A₁
  have h_ap := interval_subset_four_mul_nsmul_of_dense hr2 hM_ge1 hA₁_sub hB_card
  have hlen_le_M : X / (2 * r ^ 2) ≤ M := by
    have h_div : ((X / (2 * r ^ 2) : ℕ) : ℝ) ≤ (X : ℝ) / (2 * (r : ℝ) ^ 2) := by
      have hmul : 2 * r ^ 2 * (X / (2 * r ^ 2)) ≤ X := Nat.mul_div_le X (2 * r ^ 2)
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (by linarith : (X / (2 * r ^ 2)) * (2 * r ^ 2) ≤ X)
    have h_cmp : (X : ℝ) / (2 * (r : ℝ) ^ 2) ≤ (X : ℝ) / r := by
      have hr_real : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      gcongr
      nlinarith
    have h_XM : (X : ℝ) / r ≤ M := by
      have h1 : (#A₁ : ℝ) ≤ M + 1 := by exact_mod_cast hA₁_le_M1
      rw [hA₁_card] at h1
      linarith
    exact_mod_cast le_trans h_div (le_trans h_cmp h_XM)
  have hA₀_eq : A₀ = A₁.image (d * ·) := by
    ext y
    simp only [A₁, mem_image]
    constructor
    · intro hy
      exact ⟨y / d, ⟨y, hy, rfl⟩, Nat.mul_div_cancel' (hd_dvd y hy)⟩
    · rintro ⟨z, ⟨y₀, hy₀, rfl⟩, rfl⟩
      rwa [Nat.mul_div_cancel' (hd_dvd y₀ hy₀)]
  have hA_eq : A = {a₀} + A₀ := by
    ext a
    simp only [A₀, mem_add, mem_singleton, mem_image, exists_eq_left]
    constructor
    · intro ha
      exact ⟨a - a₀, ⟨a, ha, rfl⟩, Nat.add_sub_cancel' (ha₀_le a ha)⟩
    · rintro ⟨y, ⟨a', ha', rfl⟩, rfl⟩
      rwa [Nat.add_sub_cancel' (ha₀_le a' ha')]
  have h_nsmul_A₀ : (4 * r) • A₀ = ((4 * r) • A₁).image (d * ·) := by
    rw [hA₀_eq]
    change (4 * r) • (A₁.image (AddMonoidHom.mulLeft d)) =
      ((4 * r) • A₁).image (AddMonoidHom.mulLeft d)
    induction (4 * r) with
    | zero =>
      rw [zero_nsmul, zero_nsmul]
      rfl
    | succ k ih => rw [succ_nsmul, succ_nsmul, ih, image_add (AddMonoidHom.mulLeft d)]
  have h_nsmul_A : (4 * r) • A = {4 * r * a₀} + (4 * r) • A₀ := by
    rw [hA_eq, nsmul_add, nsmul_singleton, smul_eq_mul]
  set s₀ := 2 * r * M - M / 2
  refine ⟨4 * r * a₀ + d * s₀, d, hd_ge1, hd_le, fun j hj ↦ ?_⟩
  have hjM : j < M := lt_of_lt_of_le hj hlen_le_M
  have hsj_mem : s₀ + j ∈ (4 * r) • A₁ := h_ap j hjM
  have hdsj_mem : d * (s₀ + j) ∈ (4 * r) • A₀ := by
    rw [h_nsmul_A₀]
    exact mem_image_of_mem (d * ·) hsj_mem
  have h_eq_elt : 4 * r * a₀ + d * s₀ + j * d = 4 * r * a₀ + d * (s₀ + j) := by ring
  rw [h_eq_elt, h_nsmul_A]
  exact add_mem_add (mem_singleton_self _) hdsj_mem

end NathansonSarkozy

/-! ### Repeated sumsets of discrete intervals -/

section IntervalSum

/-- Exact formula for the pointwise sumset of two nonempty discrete intervals in `ℕ`. -/
theorem Icc_add_Icc_nat {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b + Icc c d = Icc (a + c) (b + d) := by
  ext z
  simp only [mem_add, mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, y, ⟨hcy, hyd⟩, rfl⟩
    omega
  · rintro ⟨hac, hbd⟩
    by_cases hbc : z ≤ b + c
    · refine ⟨z - c, ⟨by omega, by omega⟩, c, ⟨le_rfl, hcd⟩, by omega⟩
    · refine ⟨b, ⟨hab, le_rfl⟩, z - b, ⟨by omega, by omega⟩, by omega⟩

/-- Exact formula for the `j`-fold pointwise sumset of a discrete interval `Finset.Icc a b`
in `ℕ` when `a ≤ b`. -/
theorem nsmul_Icc_nat {a b : ℕ} (hab : a ≤ b) (j : ℕ) :
    j • Icc a b = Icc (j * a) (j * b) := by
  induction j with
  | zero =>
    rw [zero_nsmul, zero_mul, zero_mul]
    rfl
  | succ k ih =>
    rw [succ_nsmul, ih, Icc_add_Icc_nat (Nat.mul_le_mul_left k hab) hab,
      add_mul, add_mul, one_mul, one_mul]

private lemma nsmul_Icc_add_sub_nat {x₀ L : ℕ} (hL : 1 ≤ L) (j : ℕ) :
    j • Icc x₀ (x₀ + L - 1) = Icc (j * x₀) (j * x₀ + j * (L - 1)) := by
  have hle : x₀ ≤ x₀ + L - 1 := by omega
  rw [nsmul_Icc_nat hle j]
  congr 1
  have h_eq : x₀ + L - 1 = x₀ + (L - 1) := by omega
  rw [h_eq, mul_add]

private lemma mem_biUnion_nsmul_Icc_range {x₀ L j₀ j₁ : ℕ} (hL : 1 ≤ L)
    (hj₀ : x₀ ≤ j₀ * (L - 1)) (hj : j₀ ≤ j₁) {m : ℕ} (hm_lo : j₀ * x₀ ≤ m)
    (hm_hi : m ≤ j₁ * x₀ + j₁ * (L - 1)) :
    ∃ j ∈ Icc j₀ j₁, m ∈ j • Icc x₀ (x₀ + L - 1) := by
  induction j₁, hj using Nat.le_induction generalizing m with
  | base =>
    refine ⟨j₀, left_mem_Icc.mpr le_rfl, ?_⟩
    rw [nsmul_Icc_add_sub_nat hL j₀]
    exact mem_Icc.mpr ⟨hm_lo, hm_hi⟩
  | succ k hk ih =>
    by_cases hmk : m ≤ k * x₀ + k * (L - 1)
    · obtain ⟨j, hj_mem, hm_mem⟩ := ih hm_lo hmk
      exact ⟨j, Icc_subset_Icc_right (Nat.le_succ k) hj_mem, hm_mem⟩
    · refine ⟨k + 1, right_mem_Icc.mpr (Nat.le_trans hk (Nat.le_succ k)), ?_⟩
      rw [nsmul_Icc_add_sub_nat hL (k + 1)]
      have hk_gap : (k + 1) * x₀ ≤ k * x₀ + k * (L - 1) := by
        have h1 : x₀ ≤ k * (L - 1) := le_trans hj₀ (Nat.mul_le_mul_right (L - 1) hk)
        rw [add_mul, one_mul]
        exact Nat.add_le_add_left h1 (k * x₀)
      exact mem_Icc.mpr ⟨by omega, hm_hi⟩

/-- **Interval sumset covering lemma**: for `1 ≤ X`, `2 ≤ L`, `x₀ + L - 1 < X`, `4 ≤ K`, and
`η := (L : ℝ) / X`, every `m : ℕ` satisfying `(4 / η) * X ≤ (m : ℝ) ≤ (K / η) * X`
belongs to `j • Finset.Icc x₀ (x₀ + L - 1)` for some `j ≤ Nat.ceil (2 * K / η ^ 2)`. -/
theorem mem_biUnion_nsmul_Icc_of_le {X K : ℝ} (hX : 1 ≤ X) {x₀ L : ℕ} (hL : 2 ≤ L)
    (hxL : (x₀ + L - 1 : ℝ) < X) (hK : 4 ≤ K) {m : ℕ}
    (hm_lo : (4 / ((L : ℝ) / X)) * X ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ (K / ((L : ℝ) / X)) * X) :
    m ∈ (Icc 0 (Nat.ceil (2 * K / ((L : ℝ) / X) ^ 2))).biUnion
      fun j ↦ j • Icc x₀ (x₀ + L - 1) := by
  set η : ℝ := (L : ℝ) / X
  have hX_pos : 0 < X := by linarith
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1_pos : (0 : ℝ) < ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 1)
  have hη_pos : 0 < η := div_pos hL_pos hX_pos
  have hx₀_lt_X : (x₀ : ℝ) < X := by
    have hL_ge2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hL_lt_2X : (L : ℝ) < 2 * X := by
    have hx₀_nn : (0 : ℝ) ≤ x₀ := Nat.cast_nonneg x₀
    linarith
  have hL_half : (L : ℝ) / 2 ≤ ((L - 1 : ℕ) : ℝ) := by
    have hL_ge2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    linarith
  set j₀ : ℕ := Nat.ceil ((x₀ : ℝ) / ((L - 1 : ℕ) : ℝ))
  set j₁ : ℕ := Nat.ceil (2 * K / η ^ 2)
  have hj₀_spec : x₀ ≤ j₀ * (L - 1) := by
    have hceil : (x₀ : ℝ) / ((L - 1 : ℕ) : ℝ) ≤ j₀ := Nat.le_ceil _
    rw [div_le_iff₀ hL1_pos] at hceil
    exact_mod_cast hceil
  have hj₀_le_ceil : j₀ ≤ Nat.ceil (2 * X / L) := by
    apply Nat.ceil_mono
    calc (x₀ : ℝ) / ((L - 1 : ℕ) : ℝ) ≤ X / ((L - 1 : ℕ) : ℝ) := by gcongr
      _ ≤ X / (L / 2) := by gcongr
      _ = 2 * X / L := by ring
  have hj₀_le_j₁ : j₀ ≤ j₁ := by
    apply hj₀_le_ceil.trans
    apply Nat.ceil_mono
    have h2X : 2 * X / (L : ℝ) = 2 / η := by
      simp only [η]
      field_simp
    rw [h2X, div_le_div_iff₀ hη_pos (pow_pos hη_pos 2)]
    have hη_lt2 : η < 2 := by
      rw [show η = L / X from rfl, div_lt_iff₀ hX_pos]
      exact hL_lt_2X
    nlinarith
  have hm_lo_nat : j₀ * x₀ ≤ m := by
    have h1_lt : 1 < 2 * X / (L : ℝ) := by
      rw [one_lt_div hL_pos]
      exact hL_lt_2X
    have hj₀_real : (j₀ : ℝ) ≤ 2 * (2 * X / L) := by
      have hceil_lt : (Nat.ceil (2 * X / (L : ℝ)) : ℝ) < 2 * X / L + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hj₀_le_r : (j₀ : ℝ) ≤ Nat.ceil (2 * X / (L : ℝ)) := by
        exact_mod_cast hj₀_le_ceil
      linarith
    have hj₀x₀ : ((j₀ * x₀ : ℕ) : ℝ) ≤ (4 / η) * X := by
      rw [Nat.cast_mul]
      calc (j₀ : ℝ) * x₀ ≤ (2 * (2 * X / L)) * X := by
            gcongr
        _ = (4 / η) * X := by
            simp only [η]
            field_simp
            norm_num
    exact_mod_cast le_trans hj₀x₀ hm_lo
  have hm_hi_nat : m ≤ j₁ * x₀ + j₁ * (L - 1) := by
    have hj₁_ge : 2 * K / η ^ 2 ≤ j₁ := Nat.le_ceil _
    have hj₁_L : (K / η) * X ≤ (j₁ : ℝ) * ((L - 1 : ℕ) : ℝ) := by
      calc (K / η) * X = (2 * K / η ^ 2) * (L / 2) := by
            simp only [η]
            field_simp
        _ ≤ (j₁ : ℝ) * ((L - 1 : ℕ) : ℝ) := by
            gcongr
    have h_rhs : (m : ℝ) ≤ ((j₁ * x₀ + j₁ * (L - 1) : ℕ) : ℝ) := by
      have hx₀_nn : (0 : ℝ) ≤ (j₁ : ℝ) * x₀ := by positivity
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      linarith
    exact_mod_cast h_rhs
  obtain ⟨j, hj_mem, hm_mem⟩ :=
    mem_biUnion_nsmul_Icc_range (by omega : 1 ≤ L) hj₀_spec hj₀_le_j₁ hm_lo_nat hm_hi_nat
  refine mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨Nat.zero_le j, (mem_Icc.mp hj_mem).2⟩, hm_mem⟩

/-- **Interval sumset covering (interval inclusion form)**: for `1 ≤ X`, `2 ≤ L`,
`x₀ + L - 1 < X`, `4 ≤ K`, and `η := (L : ℝ) / X`, the discrete interval
`Finset.Icc ⌈(4 / η) * X⌉₊ ⌊(K / η) * X⌋₊` is contained in
`⋃ j ≤ ⌈2 * K / η ^ 2⌉, j • Finset.Icc x₀ (x₀ + L - 1)`. -/
theorem Icc_subset_biUnion_nsmul_Icc {X K : ℝ} (hX : 1 ≤ X) {x₀ L : ℕ} (hL : 2 ≤ L)
    (hxL : (x₀ + L - 1 : ℝ) < X) (hK : 4 ≤ K) :
    Icc (Nat.ceil ((4 / ((L : ℝ) / X)) * X)) (Nat.floor ((K / ((L : ℝ) / X)) * X)) ⊆
      (Icc 0 (Nat.ceil (2 * K / ((L : ℝ) / X) ^ 2))).biUnion
        fun j ↦ j • Icc x₀ (x₀ + L - 1) := by
  intro m hm
  rw [mem_Icc] at hm
  have hX_pos : 0 < X := by linarith
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hη_pos : 0 < (L : ℝ) / X := div_pos hL_pos hX_pos
  have hK_nn : 0 ≤ (K / ((L : ℝ) / X)) * X := by positivity
  refine mem_biUnion_nsmul_Icc_of_le hX hL hxL hK ?_ ?_
  · exact Nat.ceil_le.mp hm.1
  · exact (Nat.le_floor_iff hK_nn).mp hm.2

end IntervalSum

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `Finset.exists_arithProg_subset_four_mul_nsmul`:
taking `X = 16`, `r = 2`, and `A = Finset.Icc 1 9` gives an arithmetic progression of length `2`
and step `d = 1` inside `8 • A`. -/
theorem exists_arithProg_subset_four_mul_nsmul_witness :
    let X : ℕ := 16
    let r : ℕ := 2
    let A : Finset ℕ := Icc 1 9
    1 ≤ r ∧ A ⊆ Icc 1 X ∧ (1 : ℝ) + (X : ℝ) / (r : ℝ) ≤ (#A : ℝ) ∧
      ∃ a d : ℕ,
        1 ≤ d ∧ d ≤ r - 1 ∧ ∀ j < X / (2 * r ^ 2), a + j * d ∈ (4 * r) • A := by
  refine ⟨by omega, Icc_subset_Icc_right (by omega), ?_, 8, 1, le_rfl, by omega, ?_⟩
  · simp only [Nat.card_Icc, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat]
    norm_num
  · intro j hj
    rw [show 4 * 2 = 8 by norm_num, nsmul_Icc_nat (by omega)]
    rw [mem_Icc]
    have hj2 : j < 2 := by simpa using hj
    omega

/-- Concrete non-vacuity witness for `Finset.mem_biUnion_nsmul_Icc_of_le`:
for `X = 4`, `x₀ = 1`, `L = 2`, `K = 5` (so `η = 1 / 2`), the interval `Finset.Icc 32 40`
is covered by `⋃ j ≤ 40, j • Finset.Icc 1 2`. -/
theorem mem_biUnion_nsmul_Icc_of_le_witness :
    let X : ℝ := 4
    let x₀ : ℕ := 1
    let L : ℕ := 2
    let K : ℝ := 5
    1 ≤ X ∧ 2 ≤ L ∧ (x₀ + L - 1 : ℝ) < X ∧ 4 ≤ K ∧
      ∀ m : ℕ, (4 / ((L : ℝ) / X)) * X ≤ (m : ℝ) →
        (m : ℝ) ≤ (K / ((L : ℝ) / X)) * X →
        m ∈ (Icc 0 (Nat.ceil (2 * K / ((L : ℝ) / X) ^ 2))).biUnion
          fun j ↦ j • Icc x₀ (x₀ + L - 1) := by
  refine ⟨by norm_num, le_rfl, by norm_num, by norm_num, fun m hlo hhi ↦ ?_⟩
  exact mem_biUnion_nsmul_Icc_of_le (by norm_num) le_rfl (by norm_num) (by norm_num) hlo hhi

end Witnesses

end Finset
