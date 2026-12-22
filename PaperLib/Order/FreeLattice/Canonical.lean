module

public import PaperLib.Order.FreeLattice.Basic
public import PaperLib.Order.FreeLattice.Bounded
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Antichain

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Canonical Decompositions, Free Distributive Lattices, and Preimage Bounds

This module develops canonical join and meet decompositions, free distributive lattices `FD(α)`,
and `[ν_d, μ_d]` preimage interval bounds in `FreeLattice α`:

1. Canonical join and meet decompositions (`Lattice.IsCanonicalJoin`, `Lattice.IsCanonicalMeet`),
   existence/uniqueness via `(W)`, and the `≤ 3` `SupIrred` decomposition
   (`FreeLattice.exists_supIrred_finset_card_le_three`).
2. `FreeDistribLattice α` (`FD(α)`), its `Fintype` instance for finite `α`, universal property
   (`FreeDistribLattice.lift`), and canonical surjection `FreeLattice.toFreeDistrib`.
3. Preimage bounds `[ν_d, μ_d]` (`FreeLattice.lowerBoundFD`, `FreeLattice.upperBoundFD`) and
   `FreeLattice.toFreeDistrib_eq_iff`.

## Main declarations

- Canonical join/meet decompositions: `Lattice.IsCanonicalJoin`, `Lattice.IsCanonicalMeet`,
  `FreeLattice.exists_canonicalJoin_with_factors`, `FreeLattice.exists_canonicalMeet_with_factors`,
  `FreeLattice.exists_supIrred_finset_card_le_three`.
- Free distributive lattices `FD(α)`: `FreeDistribLattice`, `FreeDistribLattice.of`,
  `FreeDistribLattice.lift`, `FreeLattice.toFreeDistrib`.
- Preimage interval bounds `[ν_d, μ_d]`: `FreeLattice.lowerBoundFD`, `FreeLattice.upperBoundFD`,
  `FreeLattice.toFreeDistrib_eq_iff`.

## References

* J. B. Nation, Gianluca Paolini, *Elementary properties of free lattices II: Decidability of
  the universal theory*, arXiv:2504.09128 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### Canonical Join and Meet Decompositions -/

section CanonicalDecompositions

namespace Lattice

variable {L : Type*} [Lattice L]

/-- `J` is a canonical join decomposition of `w` if `J` is a nonempty antichain with join `w` that
join-refines every nonempty finite join decomposition of `w`. -/
def IsCanonicalJoin (w : L) (J : Finset L) : Prop :=
  ∃ hJ : J.Nonempty, J.sup' hJ id = w ∧ IsAntichain (· ≤ ·) (J : Set L) ∧
    ∀ (B : Finset L) (hB : B.Nonempty), B.sup' hB id = w → JoinCoverRefines J B

lemma isCanonicalJoin_def (w : L) (J : Finset L) : IsCanonicalJoin w J ↔
    ∃ hJ : J.Nonempty, J.sup' hJ id = w ∧ IsAntichain (· ≤ ·) (J : Set L) ∧
      ∀ (B : Finset L) (hB : B.Nonempty), B.sup' hB id = w → JoinCoverRefines J B := Iff.rfl

/-- `M` is a canonical meet decomposition of `w` if `M` is a nonempty antichain with meet `w` that
meet-refines every nonempty finite meet decomposition of `w`. -/
def IsCanonicalMeet (w : L) (M : Finset L) : Prop :=
  ∃ hM : M.Nonempty, M.inf' hM id = w ∧ IsAntichain (· ≤ ·) (M : Set L) ∧
    ∀ (B : Finset L) (hB : B.Nonempty), B.inf' hB id = w → MeetCoverRefines M B

lemma isCanonicalMeet_def (w : L) (M : Finset L) : IsCanonicalMeet w M ↔
    ∃ hM : M.Nonempty, M.inf' hM id = w ∧ IsAntichain (· ≤ ·) (M : Set L) ∧
      ∀ (B : Finset L) (hB : B.Nonempty), B.inf' hB id = w → MeetCoverRefines M B := Iff.rfl

private lemma toDual_sup'_image_id [DecidableEq Lᵒᵈ] {T : Finset L} (hT : T.Nonempty) :
    (T.image OrderDual.toDual).sup' (hT.image _) id = OrderDual.toDual (T.inf' hT id) := by
  rw [Finset.sup'_image]; induction hT using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s _ hs ih => rw [Finset.sup'_cons hs, Finset.inf'_cons hs]; exact congrArg (_ ⊔ ·) ih

private lemma IsCanonicalMeet.toDual_join [DecidableEq Lᵒᵈ]
    {w : L} {M : Finset L} (hM : IsCanonicalMeet w M) :
    IsCanonicalJoin (OrderDual.toDual w) (M.image OrderDual.toDual) := by
  classical
  obtain ⟨hMne, hinf, hanti, href⟩ := hM
  refine ⟨hMne.image _, (toDual_sup'_image_id hMne).trans (congrArg OrderDual.toDual hinf),
    fun x hx y hy hxy hle ↦ ?_, fun B hB hBsup x hx ↦ ?_⟩
  · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    exact hanti hy₀ hx₀ (fun heq ↦ hxy (by subst heq; rfl)) hle
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    have hBinf : (B.image OrderDual.ofDual).inf' (hB.image _) id = w := by
      have h1 := toDual_sup'_image_id (hB.image OrderDual.ofDual)
      have h2 : (B.image OrderDual.ofDual).image OrderDual.toDual = B :=
        Finset.image_image.trans (by simp [Function.comp_def])
      exact OrderDual.toDual.injective (h1.symm.trans (by simpa [h2] using hBsup))
    obtain ⟨b, hb, hbm⟩ := href (B.image OrderDual.ofDual) (hB.image _) hBinf m hm
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb; exact ⟨b', hb', hbm⟩

/-- Canonical join decompositions are unique. -/
theorem IsCanonicalJoin.unique {w : L} {J₁ J₂ : Finset L}
    (h₁ : IsCanonicalJoin w J₁) (h₂ : IsCanonicalJoin w J₂) : J₁ = J₂ := by
  have hsub : ∀ A B, IsCanonicalJoin w A → IsCanonicalJoin w B → A ⊆ B :=
    fun A B ⟨hA, hAsup, hAanti, hAref⟩ ⟨hB, hBsup, _, hBref⟩ x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := hAref B hB hBsup x hx
      obtain ⟨z, hz, hyz⟩ := hBref A hA hAsup y hy
      exact (le_antisymm hxy ((hAanti.eq hx hz (hxy.trans hyz)) ▸ hyz)) ▸ hy
  exact Finset.Subset.antisymm (hsub J₁ J₂ h₁ h₂) (hsub J₂ J₁ h₂ h₁)

/-- Canonical meet decompositions are unique. -/
theorem IsCanonicalMeet.unique {w : L} {M₁ M₂ : Finset L}
    (h₁ : IsCanonicalMeet w M₁) (h₂ : IsCanonicalMeet w M₂) : M₁ = M₂ := by
  classical
  simpa [Finset.image_image, Function.comp_def] using
    congrArg (Finset.image OrderDual.ofDual) (h₁.toDual_join.unique h₂.toDual_join)

/-- Every element of a canonical join decomposition of a non-minimal element is `SupIrred`. -/
theorem IsCanonicalJoin.supIrred_of_mem {w : L} {J : Finset L}
    (hJ : IsCanonicalJoin w J) (hw : ¬ IsMin w) {p : L} (hp : p ∈ J) : SupIrred p := by
  classical
  obtain ⟨hJne, hsup, hanti, href⟩ := hJ
  refine ⟨fun hmin ↦ ?_, fun a b hab ↦ ?_⟩
  · by_cases hsingle : J = {p}
    · subst hsingle; simp only [Finset.sup'_singleton, id_eq] at hsup; exact hw (hsup ▸ hmin)
    · obtain ⟨q, hq⟩ : (J.erase p).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦
        hsingle (Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨p, hp⟩, fun x hx ↦
          by_contra fun hn ↦
            Finset.notMem_empty x (hemp ▸ Finset.mem_erase.mpr ⟨hn, hx⟩)⟩)
      have hqp := Finset.mem_erase.mp hq
      exact hanti hp hqp.2 hqp.1.symm ((hmin inf_le_right).trans inf_le_left)
  · let B := insert a (insert b (J.erase p)); have hB : B.Nonempty := ⟨a, by simp [B]⟩
    have hBsup : B.sup' hB id = w := le_antisymm (Finset.sup'_le hB id fun x hx ↦ by
      simp only [B, Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨_, hx''⟩
      · exact (le_sup_left.trans hab.le).trans (hsup ▸ Finset.le_sup' id hp)
      · exact (le_sup_right.trans hab.le).trans (hsup ▸ Finset.le_sup' id hp)
      · exact hsup ▸ Finset.le_sup' id hx'')
      (hsup ▸ Finset.sup'_le hJne id fun x hx ↦ if hxp : x = p then hxp ▸ hab ▸ sup_le
        (Finset.le_sup' id (by simp [B])) (Finset.le_sup' id (by simp [B]))
        else Finset.le_sup' id (by simp [B, hxp, hx]))
    obtain ⟨x, hxB, hpx⟩ := href B hB hBsup p hp
    simp only [B, Finset.mem_insert, Finset.mem_erase] at hxB
    rcases hxB with rfl | rfl | ⟨hne, hxJ⟩ <;> first
      | exact Or.inl (le_antisymm (hab ▸ le_sup_left) hpx)
      | exact Or.inr (le_antisymm (hab ▸ le_sup_right) hpx)
      | exact (hanti hp hxJ hne.symm hpx).elim

/-- Every element of a canonical meet decomposition of a non-maximal element is `InfIrred`. -/
theorem IsCanonicalMeet.infIrred_of_mem {w : L} {M : Finset L}
    (hM : IsCanonicalMeet w M) (hw : ¬ IsMax w) {m : L} (hm : m ∈ M) : InfIrred m := by
  classical
  have h := hM.toDual_join.supIrred_of_mem hw (Finset.mem_image_of_mem OrderDual.toDual hm)
  exact ⟨h.1, fun a b hab ↦ h.2 (congrArg OrderDual.toDual hab)⟩

/-- In a canonical join decomposition, no element lies below the join of a subset of the
remaining elements. -/
theorem IsCanonicalJoin.not_le_sup'_subset {w : L} {J K : Finset L}
    (hJ : IsCanonicalJoin w J) {p : L} (hp : p ∈ J) (hK : K.Nonempty) (hpK : p ∉ K)
    (hKJ : K ⊆ J) : ¬ p ≤ K.sup' hK id := by
  classical
  intro hle; obtain ⟨hJne, hsup, hanti, href⟩ := hJ
  have hsub : K ⊆ J.erase p :=
    fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦ hpK (h ▸ hy), hKJ hy⟩
  have hJe : (J.erase p).Nonempty := hK.mono hsub
  have hBsup : (J.erase p).sup' hJe id = w := le_antisymm
    (Finset.sup'_le hJe id fun x hx ↦ hsup ▸ Finset.le_sup' id (Finset.erase_subset p J hx))
    (hsup ▸ Finset.sup'_le hJne id fun x hx ↦ if hxp : x = p then
      hxp ▸ hle.trans (Finset.sup'_mono id hsub hK)
      else Finset.le_sup' id (Finset.mem_erase.mpr ⟨hxp, hx⟩))
  obtain ⟨q, hq, hpq⟩ := href (J.erase p) hJe hBsup p hp
  rcases Finset.mem_erase.mp hq with ⟨hqp, hqJ⟩; exact hanti hp hqJ hqp.symm hpq

end Lattice

namespace FreeLattice

variable {α : Type*}

private lemma finset_sum_insert_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι)
    (f : ι → ℕ) : (∑ x ∈ insert a s, f x) ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]; exact Nat.le_add_left _ _
  · rw [Finset.sum_insert ha]

lemma lift_toDual_invol (x : FreeLattice α) :
    OrderDual.ofDual (lift (OrderDual.toDual ∘ of)
      (OrderDual.ofDual (lift (OrderDual.toDual ∘ of) x))) = x := by
  refine ind (fun t ↦ ?_) x
  induction t with
  | var _ => rfl
  | sup s t ihs iht =>
    rw [mk_sup, map_sup]
    change OrderDual.ofDual (lift (OrderDual.toDual ∘ of)
      (OrderDual.ofDual (lift (OrderDual.toDual ∘ of) (mk s)) ⊓
        OrderDual.ofDual (lift (OrderDual.toDual ∘ of) (mk t)))) = _
    rw [map_inf]
    exact congrArg₂ (· ⊔ ·) ihs iht
  | inf s t ihs iht =>
    rw [mk_inf, map_inf]
    change OrderDual.ofDual (lift (OrderDual.toDual ∘ of)
      (OrderDual.ofDual (lift (OrderDual.toDual ∘ of) (mk s)) ⊔
        OrderDual.ofDual (lift (OrderDual.toDual ∘ of) (mk t)))) = _
    rw [map_sup]
    exact congrArg₂ (· ⊓ ·) ihs iht

/-- Canonical order isomorphism `FreeLattice α ≃o (FreeLattice α)ᵒᵈ` sending
`of a ↦ toDual (of a)` and swapping `⊔` and `⊓`. -/
def dualOrderIso : FreeLattice α ≃o (FreeLattice α)ᵒᵈ where
  toFun := lift (OrderDual.toDual ∘ of)
  invFun x := OrderDual.ofDual (lift (OrderDual.toDual ∘ of) (OrderDual.ofDual x))
  left_inv := lift_toDual_invol
  right_inv x := OrderDual.ofDual_inj.mp (lift_toDual_invol (OrderDual.ofDual x))
  map_rel_iff' {x y} := ⟨fun h ↦ by
    change lift (OrderDual.toDual ∘ of) x ≤ lift (OrderDual.toDual ∘ of) y at h
    have h1 := OrderDual.ofDual_le_ofDual.mpr (OrderHomClass.mono
      (lift (OrderDual.toDual ∘ of)) (OrderDual.ofDual_le_ofDual.mpr h))
    rwa [lift_toDual_invol x, lift_toDual_invol y] at h1,
    fun h ↦ OrderHomClass.mono (lift (OrderDual.toDual ∘ of)) h⟩

@[simp, grind =] lemma dualOrderIso_of (a : α) :
    dualOrderIso (of a) = OrderDual.toDual (of a) := rfl

@[simp, grind =] lemma dualOrderIso_symm_toDual_of (a : α) :
    dualOrderIso.symm (OrderDual.toDual (of a)) = of a := rfl

private lemma var_le_sup' {x : α} {B : Finset (FreeLattice α)} (hB : B.Nonempty)
    (h : of x ≤ B.sup' hB id) : ∃ b ∈ B, of x ≤ b := by
  classical
  induction hB using Finset.Nonempty.cons_induction with
  | singleton b => exact ⟨b, Finset.mem_singleton_self b, by simpa using h⟩
  | cons b s _ hs ih =>
    rw [Finset.sup'_cons hs, id_eq] at h
    rcases (of_le_sup_iff x b (s.sup' hs id)).mp h with hxb | hxs <;>
      [exact ⟨b, Finset.mem_cons_self b s, hxb⟩;
       exact let ⟨c, hc, hxc⟩ := ih hxs; ⟨c, Finset.mem_cons_of_mem hc, hxc⟩]

/-- Existence of a canonical join decomposition for every element of `FreeLattice α`, together
with a term-level witness showing every non-generator component is a meet `p₁ ⊓ p₂` with
`¬ p₁ ≤ w` and `¬ p₂ ≤ w`. -/
theorem exists_canonicalJoin_with_factors (w : FreeLattice α) :
    ∃ J : Finset (FreeLattice α), Lattice.IsCanonicalJoin w J ∧
      ∀ p ∈ J, (∃ a : α, p = of a) ∨
        (∃ p₁ p₂ : FreeLattice α, p = p₁ ⊓ p₂ ∧ ¬ p₁ ≤ w ∧ ¬ p₂ ≤ w) := by
  classical
  obtain ⟨t₀, ht₀⟩ := Quotient.exists_rep w; have hw : w = mk t₀ := ht₀.symm; subst hw
  let P : Finset (LatticeTerm α) → Prop := fun S ↦ ∃ hS : S.Nonempty, S.sup' hS mk = mk t₀
  have hex : ∃ n : ℕ, ∃ S : Finset (LatticeTerm α), P S ∧ (∑ x ∈ S, x.size) = n :=
    ⟨t₀.size, {t₀}, ⟨⟨t₀, Finset.mem_singleton_self _⟩, by simp⟩, by simp⟩
  obtain ⟨S, ⟨hS, hSsup⟩, hSsum⟩ := Nat.find_spec hex
  have hmin : ∀ T, P T → (∑ x ∈ S, x.size) ≤ ∑ x ∈ T, x.size :=
    fun T hT ↦ hSsum ▸ Nat.find_min' hex ⟨T, hT, rfl⟩
  have hsup_eq : ∀ {S' : Finset (LatticeTerm α)} (hS' : S'.Nonempty),
      (∀ u ∈ S', mk u ≤ mk t₀) → (∀ s ∈ S, mk s ≤ S'.sup' hS' mk) →
      S'.sup' hS' mk = mk t₀ :=
    fun hS' h1 h2 ↦ le_antisymm (Finset.sup'_le hS' mk h1) (hSsup ▸ Finset.sup'_le hS mk h2)
  have hno_sup : ∀ s ∈ S, ∀ s₁ s₂, s ≠ LatticeTerm.sup s₁ s₂ :=
    fun s hs s₁ s₂ heq ↦ by
      subst heq; let S' := insert s₁ (insert s₂ (S.erase (.sup s₁ s₂)))
      have hS' : S'.Nonempty := ⟨s₁, Finset.mem_insert_self _ _⟩
      have hsle : mk s₁ ⊔ mk s₂ ≤ mk t₀ :=
        (mk_sup s₁ s₂).symm ▸ hSsup ▸ Finset.le_sup' mk hs
      have hS'sup : S'.sup' hS' mk = mk t₀ := hsup_eq hS' (fun u hu ↦ by
        simp only [S', Finset.mem_insert, Finset.mem_erase] at hu
        rcases hu with rfl | rfl | ⟨_, hu''⟩
        · exact le_sup_left.trans hsle
        · exact le_sup_right.trans hsle
        · exact hSsup ▸ Finset.le_sup' mk hu'') fun u hu ↦
        if hus : u = .sup s₁ s₂ then hus ▸ (mk_sup s₁ s₂).symm ▸ sup_le
          (Finset.le_sup' mk (by simp [S'])) (Finset.le_sup' mk (by simp [S']))
        else Finset.le_sup' mk (by simp [S', hus, hu])
      have := finset_sum_insert_le (insert s₂ (S.erase (.sup s₁ s₂))) s₁ LatticeTerm.size
      have := finset_sum_insert_le (S.erase (.sup s₁ s₂)) s₂ LatticeTerm.size
      have := Finset.sum_erase_add S LatticeTerm.size hs
      have := hmin S' ⟨hS', hS'sup⟩; rw [LatticeTerm.size_sup] at *; dsimp [S'] at *; omega
  have hnot_inf : ∀ s r : LatticeTerm α, s ∈ S → r.size < s.size →
      mk s ≤ mk r → ¬ mk r ≤ mk t₀ := fun s r hs hlt hsr hrle ↦ by
    let S' := insert r (S.erase s); have hS' : S'.Nonempty := ⟨r, Finset.mem_insert_self _ _⟩
    have hS'sup := hsup_eq hS' (fun u hu ↦ Finset.mem_insert.mp hu |>.elim (fun h ↦ h ▸ hrle)
      fun hu' ↦ hSsup ▸ Finset.le_sup' mk (Finset.erase_subset s S hu')) fun u hu ↦
      if hus : u = s then hus ▸ hsr.trans (Finset.le_sup' mk (Finset.mem_insert_self _ _))
      else Finset.le_sup' mk (by simp [S', hus, hu])
    have := finset_sum_insert_le (S.erase s) r LatticeTerm.size
    have := Finset.sum_erase_add S LatticeTerm.size hs
    have := hmin S' ⟨hS', hS'sup⟩; dsimp [S'] at *; omega
  have hno_inf_le : ∀ s ∈ S, ∀ s₁ s₂, s = .inf s₁ s₂ →
      ¬ mk s₁ ≤ mk t₀ ∧ ¬ mk s₂ ≤ mk t₀ := fun s hs s₁ s₂ heq ↦
    ⟨hnot_inf s s₁ hs (by subst heq; rw [LatticeTerm.size_inf]; have := s₂.size_pos; omega)
      (heq ▸ mk_inf _ _ ▸ inf_le_left),
     hnot_inf s s₂ hs (by subst heq; rw [LatticeTerm.size_inf]; have := s₁.size_pos; omega)
      (heq ▸ mk_inf _ _ ▸ inf_le_right)⟩
  have hirred : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → ¬ mk s₁ ≤ mk s₂ :=
    fun s₁ hs₁ s₂ hs₂ hne hle ↦ by
      have hSe : (S.erase s₁).Nonempty := ⟨s₂, Finset.mem_erase.mpr ⟨hne.symm, hs₂⟩⟩
      have hS'sup := hsup_eq hSe
        (fun u hu ↦ hSsup ▸ Finset.le_sup' mk (Finset.erase_subset s₁ S hu)) fun u hu ↦
          if hu1 : u = s₁ then
            hu1 ▸ hle.trans (Finset.le_sup' mk (Finset.mem_erase.mpr ⟨hne.symm, hs₂⟩))
          else Finset.le_sup' mk (Finset.mem_erase.mpr ⟨hu1, hu⟩)
      have := Finset.sum_erase_add S LatticeTerm.size hs₁
      have := s₁.size_pos; have := hmin (S.erase s₁) ⟨hSe, hS'sup⟩; omega
  let J := S.image mk; have hJ : J.Nonempty := hS.image mk
  have hJsup : J.sup' hJ id = mk t₀ := by dsimp [J]; rw [Finset.sup'_image]; exact hSsup
  refine ⟨J, ⟨hJ, hJsup, fun x hx y hy hxy hle ↦ ?_, fun B hB hBsup x hx ↦ ?_⟩,
    fun p hp ↦ ?_⟩
  · obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hy
    exact hirred s₁ hs₁ s₂ hs₂ (fun heq ↦ hxy (by subst heq; rfl)) hle
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    have hleB : mk s ≤ B.sup' hB id :=
      hBsup.symm ▸ hJsup ▸ Finset.le_sup' id (Finset.mem_image_of_mem mk hs)
    cases s with
    | var a => exact var_le_sup' hB hleB
    | sup s₁ s₂ => exact (hno_sup _ hs s₁ s₂ rfl).elim
    | inf s₁ s₂ =>
      obtain ⟨h1, h2⟩ := hno_inf_le _ hs s₁ s₂ rfl
      have hpair : (({mk s₁, mk s₂} : Finset (FreeLattice α)).inf'
          ⟨mk s₁, Finset.mem_insert_self _ _⟩ id) ≤ B.sup' hB id :=
        by simpa [mk_inf] using hleB
      rcases (freeLattice_satisfiesWhitman α).inf'_le_sup'
          ⟨mk s₁, Finset.mem_insert_self _ _⟩ hB id id hpair with
          ⟨p, hp, hple⟩ | ⟨b, hb, hble⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp' <;>
          [exact (h1 (hBsup ▸ hple)).elim;
           exact (h2 (hBsup ▸ (Finset.mem_singleton.mp hp' ▸ hple))).elim]
      · exact ⟨b, hb, by simpa using hble⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
    cases s with
    | var a => exact Or.inl ⟨a, rfl⟩
    | sup s₁ s₂ => exact (hno_sup _ hs s₁ s₂ rfl).elim
    | inf s₁ s₂ => exact Or.inr ⟨mk s₁, mk s₂, rfl, hno_inf_le _ hs s₁ s₂ rfl⟩

/-- Every element of `FreeLattice α` admits a unique canonical join decomposition. -/
theorem exists_canonicalJoin (w : FreeLattice α) :
    ∃! J : Finset (FreeLattice α), Lattice.IsCanonicalJoin w J :=
  let ⟨J, hJ, _⟩ := exists_canonicalJoin_with_factors w
  ⟨J, hJ, fun _ hJ' ↦ hJ'.unique hJ⟩

/-- Existence of a canonical meet decomposition for every element of `FreeLattice α`, together
with a factor witness showing every non-generator component is a join `m₁ ⊔ m₂` with
`¬ w ≤ m₁` and `¬ w ≤ m₂`. -/
theorem exists_canonicalMeet_with_factors (w : FreeLattice α) :
    ∃ M : Finset (FreeLattice α), Lattice.IsCanonicalMeet w M ∧
      ∀ m ∈ M, (∃ a : α, m = of a) ∨
        (∃ m₁ m₂ : FreeLattice α, m = m₁ ⊔ m₂ ∧ ¬ w ≤ m₁ ∧ ¬ w ≤ m₂) := by
  classical
  let φ : FreeLattice α → FreeLattice α := fun x ↦ OrderDual.ofDual (dualOrderIso x)
  have hφ_anti : ∀ x y, φ x ≤ φ y ↔ y ≤ x :=
    fun x y ↦ by simp [φ, OrderDual.ofDual_le_ofDual]
  have hφ_invol : ∀ x, φ (φ x) = x := dualOrderIso.left_inv
  have hφ_sup : ∀ x y, φ (x ⊔ y) = φ x ⊓ φ y :=
    fun x y ↦ congrArg OrderDual.ofDual (map_sup _ x y)
  have hφ_inf : ∀ x y, φ (x ⊓ y) = φ x ⊔ φ y :=
    fun x y ↦ congrArg OrderDual.ofDual (map_inf _ x y)
  have hsup_map : ∀ (T : Finset (FreeLattice α)) (hT : T.Nonempty),
      (T.image φ).inf' (hT.image φ) id = φ (T.sup' hT id) := fun T hT ↦ by
    rw [Finset.inf'_image]; induction hT using Finset.Nonempty.cons_induction with
    | singleton _ => simp | cons a s _ hs ih =>
      rw [Finset.inf'_cons hs, Finset.sup'_cons hs, id_eq, hφ_sup]; exact congrArg (φ a ⊓ ·) ih
  have hinf_map : ∀ (T : Finset (FreeLattice α)) (hT : T.Nonempty),
      (T.image φ).sup' (hT.image φ) id = φ (T.inf' hT id) := fun T hT ↦ by
    rw [Finset.sup'_image]; induction hT using Finset.Nonempty.cons_induction with
    | singleton _ => simp | cons a s _ hs ih =>
      rw [Finset.sup'_cons hs, Finset.inf'_cons hs, id_eq, hφ_inf]; exact congrArg (φ a ⊔ ·) ih
  obtain ⟨J, ⟨hJ, hJsup, hJanti, hJref⟩, hJfac⟩ := exists_canonicalJoin_with_factors (φ w)
  refine ⟨J.image φ, ⟨hJ.image φ, by rw [hsup_map J hJ, hJsup, hφ_invol],
    fun x hx y hy hxy hle ↦ ?_, fun B hB hBinf m hm ↦ ?_⟩, fun m hm ↦ ?_⟩
  · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
    exact hJanti hy₀ hx₀ (fun heq ↦ hxy (by subst heq; rfl)) ((hφ_anti x₀ y₀).mp hle)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨y, hy, hpy⟩ := hJref (B.image φ) (hB.image φ) (by rw [hinf_map B hB, hBinf]) p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨b, hb, by simpa only [hφ_invol] using (hφ_anti (φ b) p).mpr hpy⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    rcases hJfac p hp with ⟨a, rfl⟩ | ⟨p₁, p₂, rfl, h1, h2⟩
    · exact Or.inl ⟨a, rfl⟩
    · refine Or.inr ⟨φ p₁, φ p₂, hφ_inf p₁ p₂, ?_, ?_⟩ <;>
        · intro hle; rw [← hφ_invol w, hφ_anti] at hle; first | exact h1 hle | exact h2 hle

/-- Every element of `FreeLattice α` admits a unique canonical meet decomposition. -/
theorem exists_canonicalMeet (w : FreeLattice α) :
    ∃! M : Finset (FreeLattice α), Lattice.IsCanonicalMeet w M :=
  let ⟨M, hM, _⟩ := exists_canonicalMeet_with_factors w
  ⟨M, hM, fun _ hM' ↦ hM'.unique hM⟩

/-- Every non-minimal element of `FreeLattice α` is a nonempty join of at most `3` `SupIrred`
elements. -/
theorem exists_supIrred_finset_card_le_three_of_not_isMin {w : FreeLattice α} (hw : ¬ IsMin w) :
    ∃ (S : Finset (FreeLattice α)) (hS : S.Nonempty),
      S.card ≤ 3 ∧ S.sup' hS id = w ∧ ∀ u ∈ S, SupIrred u := by
  classical
  obtain ⟨J, hJcan, _⟩ := exists_canonicalJoin_with_factors w
  have ⟨hJne, hJsup, hJanti, _⟩ := hJcan
  by_cases hcard : J.card ≤ 3
  · exact ⟨J, hJne, hcard, hJsup, fun u hu ↦ hJcan.supIrred_of_mem hw hu⟩
  · obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    obtain ⟨w₂, hw₂, h21⟩ := Finset.exists_mem_ne (by omega : 1 < J.card) w₁
    let J₂ := (J.erase w₁).erase w₂
    have hJ₂card : 2 ≤ J₂.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h21, hw₂⟩),
        Finset.card_erase_of_mem hw₁]; omega
    obtain ⟨w₃, hw₃e⟩ := Finset.card_pos.mp (by omega : 0 < J₂.card)
    obtain ⟨w₄, hw₄e, h43⟩ := Finset.exists_mem_ne (by omega : 1 < J₂.card) w₃
    have hJ₂sub : J₂ ⊆ J := (Finset.erase_subset w₂ _).trans (Finset.erase_subset w₁ J)
    have hw₃ : w₃ ∈ J := hJ₂sub hw₃e; have hw₄ : w₄ ∈ J := hJ₂sub hw₄e
    obtain ⟨h32, h31, -⟩ := Finset.mem_erase.mp hw₃e |>.imp_right Finset.mem_erase.mp
    obtain ⟨h42, h41, -⟩ := Finset.mem_erase.mp hw₄e |>.imp_right Finset.mem_erase.mp
    have hw₁J₂ : w₁ ∉ J₂ :=
      fun h ↦ (Finset.mem_erase.mp (Finset.erase_subset w₂ _ h)).1 rfl
    have hw₂J₂ : w₂ ∉ J₂ := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    let a := w₁ ⊔ w₂; let a' := (a ⊔ w₃) ⊓ (a ⊔ w₄)
    let b := J₂.sup' ⟨w₃, hw₃e⟩ id; let b' := (b ⊔ w₁) ⊓ (b ⊔ w₂)
    have hnot3 : ∀ z t, z ∈ J → t ∈ J → w₁ ≠ z → w₂ ≠ z → t ≠ z →
        ¬ a ⊔ z ≤ a ⊔ t := fun z t hz ht h1z h2z htz hle ↦
      hJcan.not_le_sup'_subset (K := {w₁, w₂, t}) hz ⟨w₁, Finset.mem_insert_self _ _⟩
        (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨h1z.symm, h2z.symm, htz.symm⟩)
        (fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption)
        (by simpa [a, sup_assoc, Finset.sup'_insert] using (le_sup_right : z ≤ a ⊔ z).trans hle)
    have hnot_b : ∀ x y, x ∈ J → y ∈ J → x ≠ y → x ∉ J₂ →
        ¬ b ⊔ x ≤ b ⊔ y := fun x y hx hy hxy hxJ₂ hle ↦
      hJcan.not_le_sup'_subset (K := insert y J₂) hx ⟨y, Finset.mem_insert_self _ _⟩
        (by simp only [Finset.mem_insert]; rintro (rfl | h) <;> [exact hxy rfl; exact hxJ₂ h])
        (Finset.insert_subset_iff.mpr ⟨hy, hJ₂sub⟩)
        (by rw [Finset.sup'_insert ⟨w₃, hw₃e⟩, id_eq, sup_comm]
            exact (le_sup_right : x ≤ b ⊔ x).trans hle)
    have ha'_irr : SupIrred a' := (freeLattice_satisfiesWhitman α).supIrred_inf
      (hnot3 w₃ w₄ hw₃ hw₄ h31.symm h32.symm h43)
      (hnot3 w₄ w₃ hw₄ hw₃ h41.symm h42.symm h43.symm) fun hm ↦ hJanti hw₂ hw₁ h21
        ((le_inf (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_left)).trans
          (hm (le_inf (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_left))))
    have hb'_irr : SupIrred b' := (freeLattice_satisfiesWhitman α).supIrred_inf
      (hnot_b w₁ w₂ hw₁ hw₂ h21.symm hw₁J₂)
      (hnot_b w₂ w₁ hw₂ hw₁ h21 hw₂J₂) fun hm ↦
        hJanti hw₄ hw₃ h43 ((le_inf ((Finset.le_sup' id hw₄e).trans le_sup_left)
          ((Finset.le_sup' id hw₄e).trans le_sup_left)).trans (hm (le_inf
          ((Finset.le_sup' id hw₃e).trans le_sup_left)
          ((Finset.le_sup' id hw₃e).trans le_sup_left))))
    have hwJ : ∀ u ∈ J, u ≤ w := fun u hu ↦ hJsup ▸ Finset.le_sup' id hu
    have hab_eq : a' ⊔ b' = w := le_antisymm (sup_le (inf_le_left.trans (sup_le
      (sup_le (hwJ w₁ hw₁) (hwJ w₂ hw₂)) (hwJ w₃ hw₃))) (inf_le_left.trans (sup_le
      (Finset.sup'_le ⟨w₃, hw₃e⟩ id fun z hz ↦ hwJ z (hJ₂sub hz)) (hwJ w₁ hw₁))))
      (hJsup ▸ Finset.sup'_le hJne id fun z hz ↦
        if hz1 : z = w₁ then hz1 ▸ le_sup_left.trans
          ((le_inf le_sup_left le_sup_left : a ≤ a').trans le_sup_left)
        else if hz2 : z = w₂ then hz2 ▸ le_sup_right.trans
          ((le_inf le_sup_left le_sup_left : a ≤ a').trans le_sup_left)
        else (Finset.le_sup' id (Finset.mem_erase.mpr
          ⟨hz2, Finset.mem_erase.mpr ⟨hz1, hz⟩⟩) : z ≤ b).trans
          ((le_inf le_sup_left le_sup_left : b ≤ b').trans le_sup_right))
    refine ⟨{a', b'}, ⟨a', Finset.mem_insert_self _ _⟩,
      (Finset.card_insert_le _ _).trans (by simp), by simpa [Finset.sup'_insert] using hab_eq,
      fun u hu ↦ by rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        [exact ha'_irr; exact (Finset.mem_singleton.mp hu') ▸ hb'_irr]⟩

/-- For finite nonempty generator types, every element of `FreeLattice α` is the join of at most
`3` `SupIrred` elements (with `⊥` realized as the empty join). -/
theorem exists_supIrred_finset_card_le_three [Fintype α] [Nonempty α] (w : FreeLattice α) :
    ∃ S : Finset (FreeLattice α), S.card ≤ 3 ∧ S.sup id = w ∧ ∀ u ∈ S, SupIrred u := by
  by_cases hbot : w = ⊥
  · exact ⟨∅, by simp, by simp [hbot], fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  · have hmin : ¬ IsMin w := fun h ↦ hbot (le_antisymm (h bot_le) bot_le)
    obtain ⟨S, hS, hcard, hsup, hirr⟩ := exists_supIrred_finset_card_le_three_of_not_isMin hmin
    exact ⟨S, hcard, by rw [← Finset.sup'_eq_sup hS, hsup], hirr⟩

end FreeLattice

end CanonicalDecompositions

/-! ### Free Distributive Lattices -/

section FreeDistribLatticeSection

/-- The free distributive lattice `FD(α)` on a generator type `α`, realized canonically as the
sublattice of `(α → Bool) → Bool` generated by the coordinate projections `fun v ↦ v a`. -/
def FreeDistribLattice (α : Type*) : Type _ :=
  {g : (α → Bool) → Bool // ∃ t : LatticeTerm α, g = fun v ↦ t.eval v}

namespace FreeDistribLattice

variable {α : Type*}

private lemma eval_bool_mono {t : LatticeTerm α} {v₁ v₂ : α → Bool}
    (h : ∀ a, v₁ a ≤ v₂ a) : t.eval v₁ ≤ t.eval v₂ := by
  induction t with
  | var a => exact h a
  | sup _ _ i₁ i₂ => exact sup_le_sup i₁ i₂
  | inf _ _ i₁ i₂ => exact inf_le_inf i₁ i₂

private lemma eval_const (t : LatticeTerm α) (b : Bool) : t.eval (fun _ ↦ b) = b := by
  induction t with
  | var _ => rfl | sup _ _ i₁ i₂ => simp [i₁, i₂] | inf _ _ i₁ i₂ => simp [i₁, i₂]

/-- Distributive lattice structure on `FreeDistribLattice α` inherited pointwise from
`(α → Bool) → Bool`. -/
instance instDistribLattice : DistribLattice (FreeDistribLattice α) where
  le x y := x.val ≤ y.val; le_refl _ := le_rfl; le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  sup x y := ⟨x.val ⊔ y.val, let ⟨s, hs⟩ := x.property; let ⟨t, ht⟩ := y.property
    ⟨s.sup t, funext fun v ↦ by simp [hs, ht]⟩⟩
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right; sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val, let ⟨s, hs⟩ := x.property; let ⟨t, ht⟩ := y.property
    ⟨s.inf t, funext fun v ↦ by simp [hs, ht]⟩⟩
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right; le_inf _ _ _ := le_inf
  le_sup_inf x y z := le_sup_inf (x := x.val) (y := y.val) (z := z.val)

@[simp, grind =] lemma coe_le_coe {x y : FreeDistribLattice α} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp, grind =] lemma coe_sup (x y : FreeDistribLattice α) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp, grind =] lemma coe_inf (x y : FreeDistribLattice α) : (x ⊓ y).val = x.val ⊓ y.val := rfl

@[ext] lemma ext {x y : FreeDistribLattice α} (h : ∀ v, x.val v = y.val v) : x = y :=
  Subtype.ext (funext h)

/-- Canonical inclusion of generators `α` into `FreeDistribLattice α`. -/
def of (a : α) : FreeDistribLattice α := ⟨fun v ↦ v a, ⟨.var a, rfl⟩⟩

lemma of_def (a : α) : of a = ⟨fun v ↦ v a, ⟨.var a, rfl⟩⟩ := rfl

@[simp, grind =] lemma of_apply (a : α) (v : α → Bool) : (of a).val v = v a := rfl

/-- The generator inclusion `FreeDistribLattice.of` is injective. -/
theorem of_injective : Function.Injective (of (α := α)) := by
  classical
  intro a b h
  have h1 := congrArg (fun x : FreeDistribLattice α ↦ x.val (fun c ↦ decide (c = a))) h.symm
  exact (by simpa using h1 : b = a).symm

@[simp, grind =] lemma of_inj {a b : α} : of a = of b ↔ a = b := of_injective.eq_iff

/-- `FreeDistribLattice α` is nontrivial whenever `α` is nontrivial. -/
instance instNontrivial [Nontrivial α] : Nontrivial (FreeDistribLattice α) :=
  of_injective.nontrivial

/-- `FreeDistribLattice α` is finite whenever `α` is finite. -/
instance instFinite [Finite α] : Finite (FreeDistribLattice α) := by
  let _ := Fintype.ofFinite α; exact Subtype.finite

/-- Finite type structure on `FreeDistribLattice α` when `α` is finite. -/
noncomputable instance instFintype [Fintype α] : Fintype (FreeDistribLattice α) :=
  Fintype.ofFinite _

/-- Decidable equality on `FreeDistribLattice α` via extensionality on `α → Bool`. -/
instance instDecidableEq [Fintype α] [DecidableEq α] : DecidableEq (FreeDistribLattice α) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) Subtype.ext_iff.symm

private lemma mk_eval_of (t : LatticeTerm α) :
    (⟨fun v ↦ t.eval v, t, rfl⟩ : FreeDistribLattice α) = t.eval of := by
  induction t with
  | var a => rfl
  | sup _ _ i₁ i₂ =>
    ext v; simp only [coe_sup, LatticeTerm.eval_sup]; rw [← i₁, ← i₂]; rfl
  | inf _ _ i₁ i₂ =>
    ext v; simp only [coe_inf, LatticeTerm.eval_inf]; rw [← i₁, ← i₂]; rfl

/-- Bottom element of `FreeDistribLattice α` for finite nonempty `α`. -/
instance instOrderBot [Fintype α] [Nonempty α] : OrderBot (FreeDistribLattice α) where
  bot := Finset.univ.inf' Finset.univ_nonempty of
  bot_le x := by
    classical
    rcases x.property with ⟨t, ht⟩
    exact ((Subtype.ext ht).trans (mk_eval_of t)) ▸
      (Finset.inf'_mono (of (α := α)) (Finset.subset_univ t.vars) t.vars_nonempty).trans
        (LatticeTerm.inf'_vars_le_eval of t)

/-- Top element of `FreeDistribLattice α` for finite nonempty `α`. -/
instance instOrderTop [Fintype α] [Nonempty α] : OrderTop (FreeDistribLattice α) where
  top := Finset.univ.sup' Finset.univ_nonempty of
  le_top x := by
    classical
    rcases x.property with ⟨t, ht⟩
    exact ((Subtype.ext ht).trans (mk_eval_of t)) ▸ (LatticeTerm.eval_le_sup'_vars of t).trans
      (Finset.sup'_mono (of (α := α)) (Finset.subset_univ t.vars) t.vars_nonempty)

/-- Bounded order structure on `FreeDistribLattice α` for finite nonempty `α`. -/
instance instBoundedOrder [Fintype α] [Nonempty α] : BoundedOrder (FreeDistribLattice α) where
  __ := instOrderBot; __ := instOrderTop

private def dnfFinsets [DecidableEq α] : LatticeTerm α → Finset (Finset α)
  | .var a => {{a}} | .sup s t => dnfFinsets s ∪ dnfFinsets t
  | .inf s t => (dnfFinsets s ×ˢ dnfFinsets t).image fun p ↦ p.1 ∪ p.2

private def cnfFinsets [DecidableEq α] : LatticeTerm α → Finset (Finset α)
  | .var a => {{a}} | .inf s t => cnfFinsets s ∪ cnfFinsets t
  | .sup s t => (cnfFinsets s ×ˢ cnfFinsets t).image fun p ↦ p.1 ∪ p.2

private lemma mem_dnfFinsets_prop [DecidableEq α] {t : LatticeTerm α} {I : Finset α}
    (hI : I ∈ dnfFinsets t) : I.Nonempty ∧ t.eval (fun a ↦ decide (a ∈ I)) = true := by
  induction t generalizing I with
  | var a =>
    simp only [dnfFinsets, Finset.mem_singleton] at hI; subst hI
    exact ⟨⟨a, by simp⟩, by simp⟩
  | sup s t ihs iht => rcases Finset.mem_union.mp hI with h | h <;>
      [obtain ⟨h1, h2⟩ := ihs h; obtain ⟨h1, h2⟩ := iht h] <;> exact ⟨h1, by simp [h2]⟩
  | inf s t ihs iht =>
    obtain ⟨⟨I₁, I₂⟩, hp, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨⟨hne₁, h1⟩, ⟨_, h2⟩⟩ := And.imp ihs iht (Finset.mem_product.mp hp)
    have hm : ∀ (r : LatticeTerm α) (S T : Finset α),
        r.eval (fun a ↦ decide (a ∈ S)) = true →
        S ⊆ T → r.eval (fun a ↦ decide (a ∈ T)) = true := fun r S T hr hST ↦
      Bool.eq_true_of_true_le (hr ▸ eval_bool_mono fun a ↦ by
        by_cases ha : a ∈ S
        · simp [ha, hST ha]
        · simp [ha])
    exact ⟨hne₁.mono Finset.subset_union_left, by
      rw [LatticeTerm.eval_inf, hm s _ _ h1 Finset.subset_union_left,
        hm t _ _ h2 Finset.subset_union_right]; rfl⟩

private lemma mem_cnfFinsets_prop [DecidableEq α] {t : LatticeTerm α} {J : Finset α}
    (hJ : J ∈ cnfFinsets t) : J.Nonempty ∧ t.eval (fun a ↦ !decide (a ∈ J)) = false := by
  induction t generalizing J with
  | var a =>
    simp only [cnfFinsets, Finset.mem_singleton] at hJ; subst hJ
    exact ⟨⟨a, by simp⟩, by simp⟩
  | inf s t ihs iht => rcases Finset.mem_union.mp hJ with h | h <;>
      [obtain ⟨h1, h2⟩ := ihs h; obtain ⟨h1, h2⟩ := iht h] <;> exact ⟨h1, by simp [h2]⟩
  | sup s t ihs iht =>
    obtain ⟨⟨J₁, J₂⟩, hp, rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨⟨hne₁, h1⟩, ⟨_, h2⟩⟩ := And.imp ihs iht (Finset.mem_product.mp hp)
    have hm : ∀ (r : LatticeTerm α) (S T : Finset α),
        r.eval (fun a ↦ !decide (a ∈ S)) = false →
        S ⊆ T → r.eval (fun a ↦ !decide (a ∈ T)) = false := fun r S T hr hST ↦
      Bool.eq_false_of_le_false (hr ▸ eval_bool_mono fun a ↦ by
        by_cases ha : a ∈ S
        · simp [ha, hST ha]
        · simp [ha])
    exact ⟨hne₁.mono Finset.subset_union_left, by
      rw [LatticeTerm.eval_sup, hm s _ _ h1 Finset.subset_union_left,
        hm t _ _ h2 Finset.subset_union_right]; rfl⟩

private lemma eval_inf_le_of_dnf [DecidableEq α] {D : Type*} [DistribLattice D] (f : α → D)
    (s : LatticeTerm α) : ∀ y x : D, (∀ I ∈ dnfFinsets s, ∀ hI : I.Nonempty,
      I.inf' hI f ⊓ y ≤ x) → s.eval f ⊓ y ≤ x := by
  induction s with
  | var a => intro y x h; simpa using h {a} (Finset.mem_singleton_self _) ⟨a, by simp⟩
  | sup _ _ ih₁ ih₂ =>
    intro y x h; rw [LatticeTerm.eval_sup, inf_sup_right]
    exact sup_le (ih₁ y x fun I hI ↦ h I (Finset.mem_union_left _ hI))
      (ih₂ y x fun I hI ↦ h I (Finset.mem_union_right _ hI))
  | inf _ _ ih₁ ih₂ =>
    intro y x h; rw [LatticeTerm.eval_inf, inf_assoc]
    refine ih₁ _ x fun I₁ hI₁ h₁ ↦ ?_; rw [inf_left_comm]
    refine ih₂ _ x fun I₂ hI₂ h₂ ↦ ?_
    have hU := h (I₁ ∪ I₂)
      (Finset.mem_image.mpr ⟨(I₁, I₂), Finset.mem_product.mpr ⟨hI₁, hI₂⟩, rfl⟩)
      (h₁.mono Finset.subset_union_left)
    rw [Finset.inf'_union h₁ h₂] at hU; simpa [inf_comm, inf_assoc, inf_left_comm] using hU

private lemma le_sup_eval_of_cnf [DecidableEq α] {D : Type*} [DistribLattice D] (f : α → D)
    (t : LatticeTerm α) : ∀ y x : D, (∀ J ∈ cnfFinsets t, ∀ hJ : J.Nonempty,
      x ≤ J.sup' hJ f ⊔ y) → x ≤ t.eval f ⊔ y := by
  induction t with
  | var a => intro y x h; simpa using h {a} (Finset.mem_singleton_self _) ⟨a, by simp⟩
  | inf _ _ ih₁ ih₂ =>
    intro y x h; rw [LatticeTerm.eval_inf, sup_inf_right]
    exact le_inf (ih₁ y x fun J hJ ↦ h J (Finset.mem_union_left _ hJ))
      (ih₂ y x fun J hJ ↦ h J (Finset.mem_union_right _ hJ))
  | sup _ _ ih₁ ih₂ =>
    intro y x h; rw [LatticeTerm.eval_sup, sup_assoc]
    refine ih₁ _ x fun J₁ hJ₁ h₁ ↦ ?_; rw [sup_left_comm]
    refine ih₂ _ x fun J₂ hJ₂ h₂ ↦ ?_
    have hU := h (J₁ ∪ J₂)
      (Finset.mem_image.mpr ⟨(J₁, J₂), Finset.mem_product.mpr ⟨hJ₁, hJ₂⟩, rfl⟩)
      (h₁.mono Finset.subset_union_left)
    rw [Finset.sup'_union h₁ h₂] at hU; simpa [sup_comm, sup_assoc, sup_left_comm] using hU

lemma eval_le_eval_of_bool_le {D : Type*} [DistribLattice D] (f : α → D) {s t : LatticeTerm α}
    (h : ∀ v : α → Bool, s.eval v ≤ t.eval v) : s.eval f ≤ t.eval f := by
  classical
  rw [← inf_idem (s.eval f)]
  refine eval_inf_le_of_dnf f s _ _ fun I hI _ ↦ inf_le_left.trans ?_
  rw [← sup_idem (t.eval f)]
  refine le_sup_eval_of_cnf f t _ _ fun J hJ _ ↦ le_trans ?_ le_sup_left
  obtain ⟨c, hc⟩ : (I ∩ J).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle_f : t.eval (fun a ↦ decide (a ∈ I)) ≤ t.eval (fun a ↦ !decide (a ∈ J)) :=
      eval_bool_mono fun a ↦ by
        simp only [Bool.le_iff_imp, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        intro haI haJ; exact Finset.notMem_empty a (hemp ▸ Finset.mem_inter.mpr ⟨haI, haJ⟩)
    have ht := Bool.eq_false_of_le_false (hle_f.trans (le_of_eq (mem_cnfFinsets_prop hJ).2))
    have hst := h (fun a ↦ decide (a ∈ I)); rw [(mem_dnfFinsets_prop hI).2, ht] at hst
    exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hst)
  exact (Finset.inf'_le f (Finset.mem_inter.mp hc).1).trans
    (Finset.le_sup' f (Finset.mem_inter.mp hc).2)

lemma eval_eq_eval_of_bool_eq {D : Type*} [DistribLattice D] (f : α → D)
    {s t : LatticeTerm α} (h : ∀ v : α → Bool, s.eval v = t.eval v) : s.eval f = t.eval f :=
  le_antisymm (eval_le_eval_of_bool_le f fun v ↦ le_of_eq (h v))
    (eval_le_eval_of_bool_le f fun v ↦ le_of_eq (h v).symm)

private def termMk (t : LatticeTerm α) : FreeDistribLattice α := ⟨fun v ↦ t.eval v, t, rfl⟩

/-- Universal property of `FreeDistribLattice α`: functions `α → D` into a distributive lattice
`D` correspond bijectively to lattice homomorphisms `FreeDistribLattice α → D`. -/
noncomputable def lift {D : Type*} [DistribLattice D] :
    (α → D) ≃ LatticeHom (FreeDistribLattice α) D where
  toFun f :=
    { toFun := fun x ↦ (Classical.choose x.property).eval f
      map_sup' := fun x y ↦ (LatticeTerm.eval_sup f _ _).symm ▸
        eval_eq_eval_of_bool_eq f fun v ↦ by
          rw [← congrFun (Classical.choose_spec (x ⊔ y).property) v, LatticeTerm.eval_sup,
            ← congrFun (Classical.choose_spec x.property) v,
            ← congrFun (Classical.choose_spec y.property) v]; rfl
      map_inf' := fun x y ↦ (LatticeTerm.eval_inf f _ _).symm ▸
        eval_eq_eval_of_bool_eq f fun v ↦ by
          rw [← congrFun (Classical.choose_spec (x ⊓ y).property) v, LatticeTerm.eval_inf,
            ← congrFun (Classical.choose_spec x.property) v,
            ← congrFun (Classical.choose_spec y.property) v]; rfl }
  invFun φ := fun a ↦ φ (of a)
  left_inv f := funext fun a ↦ by
    change (Classical.choose (of a).property).eval f = (LatticeTerm.var a).eval f
    exact eval_eq_eval_of_bool_eq f fun v ↦
      (congrFun (Classical.choose_spec (of a).property) v).symm
  right_inv φ := by
    ext x; rcases x with ⟨g, t, rfl⟩
    change (Classical.choose (termMk t).property).eval (fun a ↦ φ (of a)) = φ (termMk t)
    rw [eval_eq_eval_of_bool_eq (fun a ↦ φ (of a)) fun v ↦
      (congrFun (Classical.choose_spec (termMk t).property) v).symm]
    induction t with
    | var a => rfl
    | sup s₁ s₂ ih₁ ih₂ =>
      change s₁.eval _ ⊔ s₂.eval _ = φ (termMk s₁ ⊔ termMk s₂)
      rw [map_sup, ih₁, ih₂]
    | inf s₁ s₂ ih₁ ih₂ =>
      change s₁.eval _ ⊓ s₂.eval _ = φ (termMk s₁ ⊓ termMk s₂)
      rw [map_inf, ih₁, ih₂]

@[simp, grind =] lemma lift_of {D : Type*} [DistribLattice D] (f : α → D) (a : α) :
    lift f (of a) = f a := congrFun (lift.left_inv f) a

@[simp, grind =] lemma lift_symm_apply {D : Type*} [DistribLattice D]
    (φ : LatticeHom (FreeDistribLattice α) D) (a : α) : lift.symm φ a = φ (of a) := rfl

/-- Two lattice homomorphisms out of `FreeDistribLattice α` coincide if they agree on
generators. -/
@[ext] theorem hom_ext {D : Type*} [DistribLattice D] {φ ψ : LatticeHom (FreeDistribLattice α) D}
    (h : ∀ a : α, φ (of a) = ψ (of a)) : φ = ψ := lift.symm.injective (funext h)

end FreeDistribLattice

namespace FreeLattice

variable {α : Type*}

/-- Canonical lattice homomorphism `FreeLattice α → FreeDistribLattice α` sending `of a` to
`FreeDistribLattice.of a`. -/
def toFreeDistrib : LatticeHom (FreeLattice α) (FreeDistribLattice α) :=
  lift FreeDistribLattice.of

lemma toFreeDistrib_def :
    (toFreeDistrib : LatticeHom (FreeLattice α) (FreeDistribLattice α)) =
      lift FreeDistribLattice.of := rfl

@[simp, grind =] lemma toFreeDistrib_of (a : α) :
    toFreeDistrib (of a) = FreeDistribLattice.of a := rfl

@[simp, grind =] lemma toFreeDistrib_mk (t : LatticeTerm α) (v : α → Bool) :
    (toFreeDistrib (mk t)).val v = t.eval v := by
  induction t with
  | var a => rfl
  | sup _ _ ih₁ ih₂ => simp [map_sup, ih₁, ih₂]
  | inf _ _ ih₁ ih₂ => simp [map_inf, ih₁, ih₂]

/-- The canonical homomorphism `FreeLattice.toFreeDistrib` is surjective. -/
theorem toFreeDistrib_surjective : Function.Surjective (toFreeDistrib (α := α)) := by
  rintro ⟨g, t, ht⟩; exact ⟨mk t, FreeDistribLattice.ext fun v ↦ by simp [ht]⟩

end FreeLattice

end FreeDistribLatticeSection

/-! ### Splitting Lemma and Preimage Bounds `[ν_d, μ_d]` -/

section PreimageBounds

namespace FreeLattice

/-- Splitting lemma: if all variables of `t` lie in `A ∪ B`, then either `⨅ A ≤ mk t` or
`mk t ≤ ⨆ B`. -/
theorem inf'_le_or_le_sup'_of_vars_subset {α : Type*} [DecidableEq α]
    {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty) {t : LatticeTerm α}
    (ht : t.vars ⊆ A ∪ B) : A.inf' hA of ≤ mk t ∨ mk t ≤ B.sup' hB of := by
  induction t with
  | var a => rcases Finset.mem_union.mp (ht (Finset.mem_singleton_self a)) with ha | ha <;>
      [exact Or.inl (Finset.inf'_le of ha); exact Or.inr (Finset.le_sup' of ha)]
  | sup s t ihs iht =>
    rw [LatticeTerm.vars_sup, Finset.union_subset_iff] at ht; rw [mk_sup]
    rcases ihs ht.1 with hs | hs
    · exact Or.inl (hs.trans le_sup_left)
    · rcases iht ht.2 with ht' | ht' <;>
        [exact Or.inl (ht'.trans le_sup_right); exact Or.inr (sup_le hs ht')]
  | inf s t ihs iht =>
    rw [LatticeTerm.vars_inf, Finset.union_subset_iff] at ht; rw [mk_inf]
    rcases ihs ht.1 with hs | hs
    · rcases iht ht.2 with ht' | ht' <;>
        [exact Or.inl (le_inf hs ht'); exact Or.inr (inf_le_right.trans ht')]
    · exact Or.inr (inf_le_left.trans hs)

private lemma inf_true_le_mk_of_eval {α : Type*} [Fintype α] [Nonempty α]
    {t : LatticeTerm α} {v : α → Bool} (ht : t.eval v = true) :
    (Finset.univ.filter fun a : α ↦ v a = true).inf of ≤ mk t := by
  induction t with
  | var a => exact Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ht⟩)
  | sup s t ihs iht =>
    rw [mk_sup]; rcases (by cases hs : s.eval v <;> cases ht' : t.eval v <;> simp_all :
        s.eval v = true ∨ t.eval v = true) with h | h <;>
      [exact (ihs h).trans le_sup_left; exact (iht h).trans le_sup_right]
  | inf s t ihs iht =>
    rw [mk_inf]; have hst : s.eval v = true ∧ t.eval v = true := by
      cases hs : s.eval v <;> cases ht' : t.eval v <;> simp_all
    exact le_inf (ihs hst.1) (iht hst.2)

private lemma mk_le_sup_false_of_eval {α : Type*} [Fintype α] [Nonempty α]
    {t : LatticeTerm α} {v : α → Bool} (ht : t.eval v = false) :
    mk t ≤ (Finset.univ.filter fun a : α ↦ v a = false).sup of := by
  induction t with
  | var a => exact Finset.le_sup (f := of) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ht⟩)
  | sup s t ihs iht =>
    rw [mk_sup]; have hst : s.eval v = false ∧ t.eval v = false := by
      cases hs : s.eval v <;> cases ht' : t.eval v <;> simp_all
    exact sup_le (ihs hst.1) (iht hst.2)
  | inf s t ihs iht =>
    rw [mk_inf]; rcases (by cases hs : s.eval v <;> cases ht' : t.eval v <;> simp_all :
        s.eval v = false ∨ t.eval v = false) with h | h <;>
      [exact inf_le_left.trans (ihs h); exact inf_le_right.trans (iht h)]

lemma toFreeDistrib_inf'_eq_true {α : Type*} {T : Finset α} (hT : T.Nonempty)
    {v : α → Bool} (hv : ∀ a ∈ T, v a = true) :
    (toFreeDistrib (T.inf' hT of)).val v = true := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hv a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    rw [Finset.inf'_cons hs, map_inf]; simp only [FreeDistribLattice.coe_inf, Pi.inf_apply,
      toFreeDistrib_of, FreeDistribLattice.of_apply, hv a (Finset.mem_cons_self a s),
      ih fun b hb ↦ hv b (Finset.mem_cons_of_mem hb), inf_idem]

lemma toFreeDistrib_sup'_eq_false {α : Type*} {T : Finset α} (hT : T.Nonempty)
    {v : α → Bool} (hv : ∀ a ∈ T, v a = false) :
    (toFreeDistrib (T.sup' hT of)).val v = false := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hv a (Finset.mem_singleton_self a)
  | cons a s _ hs ih =>
    rw [Finset.sup'_cons hs, map_sup]; simp only [FreeDistribLattice.coe_sup, Pi.sup_apply,
      toFreeDistrib_of, FreeDistribLattice.of_apply, hv a (Finset.mem_cons_self a s),
      ih fun b hb ↦ hv b (Finset.mem_cons_of_mem hb), sup_idem]

private lemma filter_eval_nonempty {α : Type*} [Fintype α]
    {t : LatticeTerm α} {v : α → Bool} {b : Bool} (hb : t.eval v = b) :
    (Finset.univ.filter fun a : α ↦ v a = b).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hvb : v = fun _ ↦ !b := funext fun a ↦ by
    cases hva : v a <;> cases b <;> simp_all [Finset.eq_empty_iff_forall_notMem]
  rw [hvb, FreeDistribLattice.eval_const] at hb; cases b <;> simp_all

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- Lower bound `ν_d` of the `toFreeDistrib`-preimage of `d : FreeDistribLattice α` (join normal
form). -/
def lowerBoundFD (d : FreeDistribLattice α) : FreeLattice α :=
  (Finset.univ.filter fun v : α → Bool ↦ d.val v = true).sup fun v ↦
    (Finset.univ.filter fun a : α ↦ v a = true).inf of

/-- Upper bound `μ_d` of the `toFreeDistrib`-preimage of `d : FreeDistribLattice α` (meet normal
form). -/
def upperBoundFD (d : FreeDistribLattice α) : FreeLattice α :=
  (Finset.univ.filter fun v : α → Bool ↦ d.val v = false).inf fun v ↦
    (Finset.univ.filter fun a : α ↦ v a = false).sup of

lemma lowerBoundFD_def (d : FreeDistribLattice α) :
    lowerBoundFD d = (Finset.univ.filter fun v : α → Bool ↦ d.val v = true).sup fun v ↦
      (Finset.univ.filter fun a : α ↦ v a = true).inf of := rfl

lemma upperBoundFD_def (d : FreeDistribLattice α) :
    upperBoundFD d = (Finset.univ.filter fun v : α → Bool ↦ d.val v = false).inf fun v ↦
      (Finset.univ.filter fun a : α ↦ v a = false).sup of := rfl

/-- `toFreeDistrib` maps `lowerBoundFD d` back to `d`. -/
@[simp, grind =] theorem toFreeDistrib_lowerBoundFD (d : FreeDistribLattice α) :
    toFreeDistrib (lowerBoundFD d) = d := by
  obtain ⟨t₀, ht₀⟩ := d.property
  have hd : ∀ v : α → Bool, d.val v = t₀.eval v := congrFun ht₀
  refine le_antisymm (le_trans (OrderHomClass.mono toFreeDistrib (Finset.sup_le fun v hv ↦
    inf_true_le_mk_of_eval ((hd v).symm.trans (Finset.mem_filter.mp hv).2)))
    (le_of_eq (FreeDistribLattice.ext fun v ↦ by simp [hd v]))) fun v ↦ ?_
  by_cases hv : d.val v = true
  · have hTv := filter_eval_nonempty ((hd v).symm.trans hv)
    have hvm : v ∈ Finset.univ.filter fun u : α → Bool ↦ d.val u = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    have hm := (OrderHomClass.mono toFreeDistrib (Finset.le_sup (f := fun u : α → Bool ↦
      (Finset.univ.filter fun a : α ↦ u a = true).inf of) hvm)) v
    rw [← Finset.inf'_eq_inf hTv, toFreeDistrib_inf'_eq_true hTv fun _ ha ↦
      (Finset.mem_filter.mp ha).2] at hm
    simpa [lowerBoundFD, hv] using hm
  · simp [Bool.eq_false_of_not_eq_true hv]

/-- `toFreeDistrib` maps `upperBoundFD d` back to `d`. -/
@[simp, grind =] theorem toFreeDistrib_upperBoundFD (d : FreeDistribLattice α) :
    toFreeDistrib (upperBoundFD d) = d := by
  obtain ⟨t₀, ht₀⟩ := d.property
  have hd : ∀ v : α → Bool, d.val v = t₀.eval v := congrFun ht₀
  refine le_antisymm (fun v ↦ ?_) (le_trans (le_of_eq (FreeDistribLattice.ext fun v ↦ by
    simp [hd v])) (OrderHomClass.mono toFreeDistrib (Finset.le_inf fun v hv ↦
    mk_le_sup_false_of_eval ((hd v).symm.trans (Finset.mem_filter.mp hv).2))))
  by_cases hv : d.val v = false
  · have hTv := filter_eval_nonempty ((hd v).symm.trans hv)
    have hvm : v ∈ Finset.univ.filter fun u : α → Bool ↦ d.val u = false :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    have hm := (OrderHomClass.mono toFreeDistrib (Finset.inf_le (f := fun u : α → Bool ↦
      (Finset.univ.filter fun a : α ↦ u a = false).sup of) hvm)) v
    rw [← Finset.sup'_eq_sup hTv, toFreeDistrib_sup'_eq_false hTv fun _ ha ↦
      (Finset.mem_filter.mp ha).2] at hm
    simpa [upperBoundFD, hv] using hm
  · simp [Bool.eq_true_of_not_eq_false hv]

/-- Lower bound characterization of `d ≤ toFreeDistrib w`. -/
theorem le_toFreeDistrib_iff_lowerBoundFD_le {d : FreeDistribLattice α} {w : FreeLattice α} :
    d ≤ toFreeDistrib w ↔ lowerBoundFD d ≤ w := by
  refine ⟨fun h ↦ ind (fun t ht ↦ Finset.sup_le fun v hv ↦ inf_true_le_mk_of_eval ?_) w h,
    fun h ↦ (toFreeDistrib_lowerBoundFD d) ▸ OrderHomClass.mono toFreeDistrib h⟩
  have htv := ht v; simp only [toFreeDistrib_mk] at htv
  exact Bool.eq_true_of_true_le ((Finset.mem_filter.mp hv).2 ▸ htv)

/-- Upper bound characterization of `toFreeDistrib w ≤ d`. -/
theorem toFreeDistrib_le_iff_le_upperBoundFD {d : FreeDistribLattice α} {w : FreeLattice α} :
    toFreeDistrib w ≤ d ↔ w ≤ upperBoundFD d := by
  refine ⟨fun h ↦ ind (fun t ht ↦ Finset.le_inf fun v hv ↦ mk_le_sup_false_of_eval ?_) w h,
    fun h ↦ (toFreeDistrib_upperBoundFD d) ▸ OrderHomClass.mono toFreeDistrib h⟩
  have htv := ht v; simp only [toFreeDistrib_mk] at htv
  exact Bool.eq_false_of_le_false (htv.trans (le_of_eq (Finset.mem_filter.mp hv).2))

/-- Interval characterization `[ν_d, μ_d]` of the `toFreeDistrib`-preimage of `d`. -/
theorem toFreeDistrib_eq_iff {d : FreeDistribLattice α} {w : FreeLattice α} :
    toFreeDistrib w = d ↔ lowerBoundFD d ≤ w ∧ w ≤ upperBoundFD d := by
  rw [le_antisymm_iff, and_comm, le_toFreeDistrib_iff_lowerBoundFD_le,
    toFreeDistrib_le_iff_le_upperBoundFD]

end FreeLattice

end PreimageBounds


/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: `{false}` is a canonical join decomposition of `false` in `Bool`. -/
theorem Lattice.exists_isCanonicalJoin :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L) (w : L) (J : Finset L),
      Lattice.IsCanonicalJoin w J :=
  ⟨Bool, inferInstance, inferInstance, false, {false},
    ⟨false, Finset.mem_singleton_self _⟩, rfl, by simp,
    fun _ ⟨b, hb⟩ _ _ hx ↦ ⟨b, hb, Finset.mem_singleton.mp hx ▸ by simp⟩⟩

/-- Non-tautology witness: `{false, true}` is not a canonical join decomposition of `true` in
`Bool`. -/
theorem Lattice.exists_not_isCanonicalJoin :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L) (w : L) (J : Finset L),
      ¬ Lattice.IsCanonicalJoin w J :=
  ⟨Bool, inferInstance, inferInstance, true, {false, true}, fun ⟨_, _, hanti, _⟩ ↦
    hanti (Finset.mem_insert_self false _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      Bool.false_ne_true (Bool.false_le true)⟩

/-- Non-vacuity and sharpness witness for `[ν_d, μ_d]`: in `FreeDistribLattice (Fin 3)`,
`d = of 0 ⊔ (of 1 ⊓ of 2)` has strictly separated preimage bounds
`lowerBoundFD d < upperBoundFD d` in `FreeLattice (Fin 3)`. -/
theorem FreeLattice.exists_lowerBoundFD_lt_upperBoundFD :
    ∃ d : FreeDistribLattice (Fin 3), lowerBoundFD d < upperBoundFD d := by
  let d : FreeDistribLattice (Fin 3) :=
    FreeDistribLattice.of 0 ⊔ (FreeDistribLattice.of 1 ⊓ FreeDistribLattice.of 2)
  refine ⟨d, lt_of_le_of_ne (by rw [← toFreeDistrib_le_iff_le_upperBoundFD,
    toFreeDistrib_lowerBoundFD]) fun heq ↦ ?_⟩
  have h1 : lowerBoundFD d ≤ of (0 : Fin 3) ⊔ (of 1 ⊓ of 2) := by
    rw [← le_toFreeDistrib_iff_lowerBoundFD_le]; simp [d, map_sup, map_inf]
  have h2 : (of (0 : Fin 3) ⊔ of 1) ⊓ (of 0 ⊔ of 2) ≤ upperBoundFD d := by
    rw [← toFreeDistrib_le_iff_le_upperBoundFD]; intro v
    simp only [d, map_inf, map_sup, toFreeDistrib_of]
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> simp [h0, h1, h2]
  exact (by decide : ¬ (of (0 : Fin 3) ⊔ of 1) ⊓
    (of 0 ⊔ of 2) ≤ of 0 ⊔ (of 1 ⊓ of 2)) ((h2.trans heq.ge).trans h1)

end Witnesses
