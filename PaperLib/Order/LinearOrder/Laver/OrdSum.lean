/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.Codes.Embed
public import Mathlib.Order.WellQuasiOrder

/-!
# Ordinal and reverse-ordinal sums of finite sums of members of `𝒦(Q)`

Cases 1 and 2 of the proof of Laver's Theorem 4.7: a sum over an ordinal (resp. a reverse
ordinal) of finite sums of members of `𝒦(Q)` is again a finite sum of members of `𝒦(Q)`.

Laver's argument choosing a least counterexample ordinal becomes a strong induction on the
ordinal `o`, split into the zero, successor, singular limit (`toType_split_cof`) and regular
(`κ.ord`) cases. In the regular case the flattened summands are codes, which are
well-quasi-ordered by hypothesis (`hK`); this yields a tail on which the sum is an unbounded sum,
i.e. a member of `𝒦(Q)` realized by an `a`-node, and the head is handled by the induction
hypothesis.

The well-quasi-ordering of realized codes is an explicit hypothesis `hK`, so this module does not
depend on the better-quasi-order theory of trees.

## Main declarations

- `PaperLib.Order.Laver.finSumK_wsum`, `PaperLib.Order.Laver.finSumK_wellOrder`,
  `PaperLib.Order.Laver.finSumK_revWellOrder`.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
-/

public section

universe u v w

namespace PaperLib.Order.Laver

open BQO Cardinal Ordinal QLO

section Aux

variable {Q : Type w} [Preorder Q]

private theorem finSumK_of_reindex {I J : Type u} [LinearOrder I] [LinearOrder J] (e : I ≃o J)
    (A : J → QLO.{u} Q) (h : FinSumK (QLO.sum I (A ∘ e))) : FinSumK (QLO.sum J A) :=
  h.of_lequiv (sum_reindex e A).lequiv

omit [Preorder Q] in
private theorem liso_dual_sum_dual (W : Type u) [LinearOrder W] (A : W → QLO.{u} Q) :
    LIso (QLO.dual (QLO.sum Wᵒᵈ (fun i ↦ QLO.dual (A (OrderDual.ofDual i))))) (QLO.sum W A) := by
  refine ⟨StrictMono.orderIsoOfSurjective (β := (QLO.sum W A).carrier)
    (fun x ↦ toLex ⟨OrderDual.ofDual (ofLex (OrderDual.ofDual x)).1,
      OrderDual.ofDual (ofLex (OrderDual.ofDual x)).2⟩) ?_ ?_, fun _ ↦ rfl⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    rcases h with ⟨_, _, h2⟩ | ⟨_, _, h2⟩
    · exact Sigma.Lex.left _ _ h2
    · exact Sigma.Lex.right _ _ h2
  · rintro ⟨i, a⟩
    exact ⟨OrderDual.toDual (toLex ⟨OrderDual.toDual i, OrderDual.toDual a⟩), rfl⟩

end Aux

section

variable {Q : Type w} [Preorder Q] (hK : WellQuasiOrdered (α := RCode.{u} Q) (· ≤ ·))
include hK

/-- Laver's (*): there is `v₀` such that every summand at `v ≥ v₀` embeds into cofinally many
summands. Otherwise the codes along a suitable sequence form a bad sequence. -/
private theorem exists_tail_unbounded {V : Type u} [LinearOrder V] [Nonempty V]
    (C : V → QLO.{u} Q) (hC : ∀ v, InK (C v)) :
    ∃ v₀ : V, ∀ v, v₀ ≤ v → ∀ x₀, ∃ y, x₀ ≤ y ∧ C v ≤ C y := by
  by_contra hcon
  push Not at hcon
  choose f hf b hb using hcon
  choose c hc using hC
  let s : ℕ → V := fun n ↦ Nat.rec (Classical.arbitrary V) (fun _ t ↦ max t (b t)) n
  have hs_succ : ∀ n, s (n + 1) = max (s n) (b (s n)) := fun n ↦ rfl
  have hs_mono : Monotone s :=
    monotone_nat_of_le_succ (fun n ↦ by rw [hs_succ]; exact le_max_left _ _)
  let g : ℕ → RCode.{u} Q := fun n ↦ ⟨c (f (s n)), C (f (s n)), hc _⟩
  obtain ⟨m, n, hmn, hle⟩ := hK g
  have h1 : C (f (s m)) ≤ C (f (s n)) := realizes_mono hle (hc _) (hc _)
  refine hb (s m) (f (s n)) ?_ h1
  calc b (s m) ≤ s (m + 1) := by rw [hs_succ]; exact le_max_right _ _
    _ ≤ s n := hs_mono hmn
    _ ≤ f (s n) := hf (s n)

/-- The regular case with all summands in `𝒦`: split off the unbounded tail (an `a`-node). -/
private theorem finSumK_regular_inK {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (IH : ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], typeLT W < κ.ord →
      ∀ A : W → QLO.{u} Q, (∀ x, FinSumK (A x)) → FinSumK (QLO.sum W A))
    (C : κ.ord.ToType → QLO.{u} Q) (hC : ∀ v, InK (C v)) : FinSumK (QLO.sum _ C) := by
  have hne : #κ.ord.ToType ≠ 0 := by
    rw [mk_ord_toType]; exact (aleph0_pos.trans_le hκ.aleph0_le).ne'
  have : Nonempty κ.ord.ToType := Cardinal.mk_ne_zero_iff.1 hne
  obtain ⟨v₀, hv₀⟩ := exists_tail_unbounded hK C hC
  refine (FinSumK.add ?_ ?_).of_lequiv (sum_split C v₀).symm.lequiv
  · refine IH (Set.Iio v₀) ?_ _ (fun x ↦ (hC x).finSumK)
    rw [type_Iio_lt]
    exact (typein_lt_type _ _).trans_eq (type_toType _)
  · obtain ⟨e⟩ := toType_ord_tail hκ.aleph0_le v₀
    choose c hc using hC
    refine InK.finSumK ⟨.node (.a κ) (Set.Ici v₀) (fun i ↦ c i.val), hκ, fun i ↦ C i.val,
      fun i ↦ hc i.val, e.symm, e.symm.surjective, ?_, ?_⟩
    · intro x x₀
      obtain ⟨y, hy, hle⟩ := hv₀ (e.symm x).val (e.symm x).property (e.symm x₀).val
      have hyI : v₀ ≤ y := (e.symm x₀).property.trans hy
      refine ⟨e ⟨y, hyI⟩, ?_, ?_⟩
      · rw [← e.symm.le_iff_le, e.symm_apply_apply]
        exact hy
      · rw [e.symm_apply_apply]
        exact hle
    · exact (sum_reindex e.symm (fun i : Set.Ici v₀ ↦ C i.val)).symm.lequiv

/-- The regular case `o = κ.ord` (Laver 4.7, Case 1, `λ` regular). -/
private theorem finSumK_regular {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (IH : ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], typeLT W < κ.ord →
      ∀ A : W → QLO.{u} Q, (∀ x, FinSumK (A x)) → FinSumK (QLO.sum W A))
    (A : κ.ord.ToType → QLO.{u} Q) (hA : ∀ x, FinSumK (A x)) : FinSumK (QLO.sum _ A) := by
  choose l hl using hA
  let B : κ.ord.ToType → QLO.{u} Q := fun x ↦ lsum ((l x).map RCode.real)
  refine FinSumK.of_lequiv ?_ (sum_lequiv hl).symm
  have hempty : ∀ x, l x = [] → IsEmpty (B x).carrier := by
    intro x hx
    change IsEmpty (lsum ((l x).map RCode.real)).carrier
    rw [hx]
    exact inferInstanceAs (IsEmpty PEmpty)
  rcases bounded_or_cofinal hκ {x | l x ≠ []} with ⟨y, hy⟩ | hW
  · refine FinSumK.of_lequiv ?_ (sum_restrict_index B (Set.Iio y) ?_).symm.lequiv
    · refine IH (Set.Iio y) ?_ _ (fun x ↦ ⟨l x, LEquiv.refl _⟩)
      rw [type_Iio_lt]
      exact (typein_lt_type _ _).trans_eq (type_toType _)
    · intro x hx
      refine hempty x ?_
      by_contra h
      exact hx (hy x h)
  · refine FinSumK.of_lequiv ?_
      (sum_restrict_index B {x | l x ≠ []} (fun x hx ↦ hempty x (not_not.1 hx))).symm.lequiv
    refine FinSumK.of_lequiv ?_
      (sum_lsum (fun x : {x | l x ≠ []} ↦ (l x.val).map RCode.real)).symm.lequiv
    have hV := typeLT_sigma_fin_regular hκ {x | l x ≠ []} hW
      (fun x : {x | l x ≠ []} ↦ ((l x.val).map RCode.real).length)
      (fun x ↦ by rw [List.length_map]; exact List.length_pos_iff.2 x.property)
    obtain ⟨e⟩ := wellOrder_iso_toType
      (Σₗ x : {x | l x ≠ []}, ULift.{u} (Fin ((l x.val).map RCode.real).length))
    rw [hV] at e
    refine finSumK_of_reindex e.symm _ ?_
    refine finSumK_regular_inK hK hκ IH _ (fun v ↦ ?_)
    have hmem : ∀ (L : List (RCode.{u} Q)), ∀ Φ ∈ L.map RCode.real, InK Φ := by
      intro L Φ hΦ
      obtain ⟨T, -, rfl⟩ := List.mem_map.1 hΦ
      exact ⟨T.val, T.realizes⟩
    exact hmem _ _ (List.get_mem _ _)

/-- Laver 4.7, Case 1, by induction on the order type. -/
private theorem finSumK_wellOrder_aux (o : Ordinal.{u}) :
    ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], typeLT W = o →
      ∀ A : W → QLO.{u} Q, (∀ x, FinSumK (A x)) → FinSumK (QLO.sum W A) := by
  induction o using WellFoundedLT.induction with
  | _ o IH =>
  intro W _ _ hWo A hA
  have IH' : ∀ (V : Type u) [LinearOrder V] [WellFoundedLT V], typeLT V < o →
      ∀ A : V → QLO.{u} Q, (∀ x, FinSumK (A x)) → FinSumK (QLO.sum V A) :=
    fun V _ _ h ↦ IH _ h V rfl
  by_cases hmax : ∃ m : W, ∀ x, x ≤ m
  · obtain ⟨m, hm⟩ := hmax
    have : Subsingleton (Set.Ici m) :=
      ⟨fun a b ↦ Subtype.ext (le_antisymm ((hm a).trans b.property) ((hm b).trans a.property))⟩
    refine (FinSumK.add ?_ ?_).of_lequiv (sum_split A m).symm.lequiv
    · refine IH' (Set.Iio m) ?_ _ (fun x ↦ hA x)
      rw [type_Iio_lt, ← hWo]
      exact typein_lt_type _ _
    · exact (hA m).of_lequiv
        (sum_subsingleton (⟨m, le_rfl⟩ : Set.Ici m) (fun i : Set.Ici m ↦ A i)).symm.lequiv
  by_cases hne : IsEmpty W
  · exact finSumK_empty.of_lequiv (sum_isEmpty A).symm.lequiv
  rw [not_isEmpty_iff] at hne
  push Not at hmax
  have : NoMaxOrder W := ⟨fun a ↦ by
    obtain ⟨x, hx⟩ := hmax a
    exact ⟨x, hx⟩⟩
  have hlim : Order.IsSuccLimit o := by
    rw [← hWo, Ordinal.isSuccLimit_iff]
    exact ⟨type_ne_zero_iff_nonempty.2 hne, isSuccPrelimit_type_lt_iff.2 inferInstance⟩
  rcases (ord_cof_le o).lt_or_eq with hcof | hcof
  · obtain ⟨s, hs, ⟨E⟩⟩ := toType_split_cof o hlim hcof
    obtain ⟨F⟩ := wellOrder_iso_toType W
    rw [hWo] at F
    let G := F.trans E
    refine finSumK_of_reindex G.symm A ?_
    refine FinSumK.of_lequiv ?_
      (sum_assoc (fun ξ (j : (s ξ).ToType) ↦ A (G.symm (toLex ⟨ξ, j⟩)))).symm.lequiv
    refine IH' _ ?_ _ (fun ξ ↦ IH' _ ?_ _ (fun j ↦ hA _))
    · rw [type_toType]; exact hcof
    · rw [type_toType]; exact hs ξ
  · have hreg := isRegular_cof hlim
    obtain ⟨F⟩ := wellOrder_iso_toType W
    rw [hWo, ← hcof] at F
    refine finSumK_of_reindex F.symm A ?_
    exact finSumK_regular hK hreg (fun V _ _ hV ↦ IH' V (hV.trans_eq hcof)) _ (fun x ↦ hA _)

end

section

variable {Q : Type w} [Preorder Q] (hK : WellQuasiOrdered (α := RCode.{u} Q) (· ≤ ·))
include hK


/-- Laver Thm 4.7, Case 1: sums over an ordinal of finite sums of `𝒦`. -/
theorem finSumK_wsum (o : Ordinal.{u}) (A : o.ToType → QLO.{u} Q) (hA : ∀ x, FinSumK (A x)) :
    FinSumK (QLO.sum _ A) := by
  exact finSumK_wellOrder_aux hK _ o.ToType rfl A hA

/-- Laver Thm 4.7, Case 1, for an arbitrary well-order as index. -/
theorem finSumK_wellOrder (W : Type u) [LinearOrder W] [WellFoundedLT W] (A : W → QLO.{u} Q)
    (hA : ∀ x, FinSumK (A x)) : FinSumK (QLO.sum W A) := by
  exact finSumK_wellOrder_aux hK _ W rfl A hA

/-- Laver Thm 4.7, Case 2: sums over a reverse well-order of finite sums of `𝒦`. -/
theorem finSumK_revWellOrder (W : Type u) [LinearOrder W] [WellFoundedGT W] (A : W → QLO.{u} Q)
    (hA : ∀ x, FinSumK (A x)) : FinSumK (QLO.sum W A) := by
  have h := finSumK_wellOrder_aux hK _ Wᵒᵈ rfl
    (fun i ↦ QLO.dual (A (OrderDual.ofDual i))) (fun i ↦ (hA _).dual)
  exact h.dual.of_lequiv (liso_dual_sum_dual W A).lequiv

end

end PaperLib.Order.Laver
